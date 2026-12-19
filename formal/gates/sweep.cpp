// SPDX-License-Identifier: Apache-2.0
// Untrusted certificate search. Expose a new combinational cone, refute
// its mismatch and reuse the resulting unit for later cones. The final
// empty clause may use only the original miter and checked resolutions.
#include "cadical.hpp"
#include "tracer.hpp"
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Clause = vector<int>;
using Line = vector<unsigned>;
static void check(bool ok, const string &why) {
    if (!ok) throw runtime_error(why);
}

struct Trace : CaDiCaL::Tracer {
    unsigned original = 0, original_count = 0, last_core = 0, empty = 0;
    vector<unsigned> id;
    vector<Clause> clauses;
    vector<Line> proof;
    vector<unsigned> marker;
    vector<unsigned> used;
    unsigned epoch = 0;
    uint64_t resolutions = 0;
    int vars = 0;
    explicit Trace(istream &input) {
        string p, cnf;
        input >> p >> cnf >> vars >> original_count;
        check(p == "p" && cnf == "cnf" && vars > 642 &&
              original_count == 3U * (vars - 642) + 1, "CNF header");
        clauses.resize(original_count + 1);
        for (unsigned i = 1; i <= original_count; ++i) {
            int lit;
            while (input >> lit && lit) {
                check(abs(lit) <= vars, "CNF literal");
                clauses[i].push_back(lit);
            }
        }
        check(input.good(), "short CNF");
        id.resize(original_count + 2);
        marker.resize(2 * vars + 1);
        used.resize(2 * vars + 1);
    }
    void bind(uint64_t n, unsigned ref) {
        if (n >= id.size()) id.resize(n + 1);
        id[n] = ref;
    }
    void add_original_clause(uint64_t n, bool, const Clause &c, bool restore) override {
        check(!restore && original && c == clauses[original], "unexpected original clause");
        bind(n, original);
    }
    // RUP chains can include unnecessary propagation and weakened clauses.
    // Replay with the actual (possibly stronger) clauses and trim backwards.
    unsigned derive(uint64_t n, const Clause &claim, const vector<uint64_t> &chain) {
        ++epoch;
        for (int lit : claim) marker[vars + lit] = epoch;
        vector<pair<int, unsigned>> assigned;
        unsigned conflict = 0;
        for (uint64_t ref : chain) {
            unsigned i = id.at(ref);
            check(i, "unmapped antecedent");
            int unit = 0;
            for (int lit : clauses[i]) {
                if (marker[vars + lit] == epoch) continue;
                check(!unit, "nonunit antecedent");
                unit = lit;
            }
            if (!unit) {
                conflict = i;
                break;
            }
            marker[vars - unit] = epoch;
            assigned.emplace_back(unit, i);
        }
        check(conflict, "no conflict for " + to_string(n));
        Line parents{conflict};
        for (int lit : clauses[conflict]) used[vars + lit] = epoch;
        for (auto it = assigned.rbegin(); it != assigned.rend(); ++it) {
            auto [x, i] = *it;
            if (used[vars - x] != epoch) continue;
            for (int lit : clauses[i]) used[vars + lit] = epoch;
            used[vars + x] = used[vars - x] = 0;
            parents.push_back(i);
        }
        unsigned no = conflict;
        if (parents.size() > 1) {
            Clause result;
            for (int lit : claim) if (used[vars + lit] == epoch) result.push_back(lit);
            no = clauses.size();
            resolutions += parents.size() - 1;
            proof.push_back(std::move(parents));
            clauses.push_back(std::move(result));
        }
        bind(n, no);
        if (clauses[no].empty()) empty = no;
        return no;
    }
    void add_derived_clause(uint64_t n, bool, const Clause &c,
                            const vector<uint64_t> &a) override {
        derive(n, c, a);
    }
    void add_assumption_clause(uint64_t n, const Clause &c,
                               const vector<uint64_t> &a) override {
        last_core = derive(n, c, a);
    }
    void feed(CaDiCaL::Solver &solver, unsigned k) {
        original = k;
        // A callback can reallocate the vector on adding the clause.
        Clause c = clauses.at(k);
        for (int x : c) solver.add(x);
        solver.add(0);
        original = 0;
    }
    void save(const string &root) {
        check(empty, "proof does not end in conflict");
        vector<unsigned> rename(clauses.size());
        rename[empty] = 1;
        for (unsigned i = empty; i > original_count; --i)
            if (rename[i]) for (unsigned p : proof[i-original_count-1]) rename[p] = 1;
        ofstream cert(root + "/resolution.bin", ios::binary);
        unsigned total = original_count;
        uint64_t packed = 0, count = 0;
        auto emit = [&](uint64_t i) {
            check(i < (1U << 21), "clause id overflow");
            packed |= i << (21 * (count % 3));
            if (++count % 3 == 0) {
                for (int j = 0; j < 8; ++j) cert.put(char(packed >> (j * 8)));
                packed = 0;
            }
        };
        for (unsigned i = original_count + 1; i <= empty; ++i) {
            if (!rename[i]) continue;
            rename[i] = ++total;
            for (unsigned p : proof[i-original_count-1]) emit(p <= original_count ? p : rename[p]);
            emit(0);
        }
        while (count % 3) emit(0);
        cert.close();
        check(cert.good(), "certificate write failure");
        ofstream out(root + "/conflict");
        out << total << '\n';
        out.close();
        check(out.good(), "index write failure");
        cout << "Refuted " << original_count << " clauses using " << total-original_count
             << " learned clauses and " << count/3 << " packed words." << endl;
    }
};

int main(int argc, char **argv) {
    check(argc == 2, "usage: sweep DIRECTORY");
    const string root(argv[1]);
    ifstream file(root + "/miter.cnf");
    Trace proof(file);
    CaDiCaL::Solver solver;
    check(solver.configure("plain"), "CaDiCaL configuration");
    solver.set("quiet", 1);
    solver.connect_proof_tracer(&proof, true);
    vector<bool> inserted(proof.vars + 1);
    auto cone = [&](auto &&self, int x) -> void {
        int v = abs(x);
        if (v <= 642 || inserted[v]) return;
        inserted[v] = true;
        unsigned k = 3 * (v - 643) + 1;
        self(self, proof.clauses[k][0]);
        self(self, proof.clauses[k + 1][0]);
        for (unsigned i = k; i < k + 3; ++i) proof.feed(solver, i);
    };
    ifstream goals(root + "/goals");
    int x;
    string label;
    size_t i = 0;
    while (goals >> x >> label) {
        cone(cone, x);
        proof.last_core = 0;
        solver.assume(x);
        if (solver.solve() != 20) {
            cerr << "Satisfiable mismatch at " << label << endl;
            solver.disconnect_proof_tracer(&proof);
            return 1;
        }
        solver.conclude();
        check(proof.last_core && proof.clauses.at(proof.last_core) == Clause{-x}, "expected negated unit");
        proof.feed(solver, proof.last_core);
        if (++i <= 5 || i % 20 == 0)
            cout << i << " through " << label << ", " << proof.proof.size() << " learned, "
                 << proof.resolutions << " resolutions, " << double(clock())/CLOCKS_PER_SEC << " CPU s" << endl;
    }
    check(i, "missing goals");
    cone(cone, proof.clauses[proof.original_count].front());
    proof.feed(solver, proof.original_count);
    check(solver.solve() == 20, "miter not refuted");
    solver.conclude();
    solver.disconnect_proof_tracer(&proof);
    proof.save(root);
}
