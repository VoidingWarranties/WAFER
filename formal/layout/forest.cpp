// SPDX-License-Identifier: Apache-2.0
// Untrusted search. The Rocq checker recomputes contacts and never relies on
// this spatial index, union-find, naming or tree order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;

struct Rect {
    unsigned l, b, r, t, low, high, owner, label;
    bool metal() const { return low == high; }
};
struct Edge { int to, next; };
vector<Rect> rect;
vector<int> groups, heads;
vector<Edge> edges;

void show(int i) {
    const Rect &a = rect.at(i);
    fprintf(stderr, "shape #%d [%d %d %d %d] layers %u..%u owner %u tag %u\n",
        i, int(a.l)-4096, int(a.b)-4096, int(a.r)-4096, int(a.t)-4096,
        a.low, a.high, a.owner, a.label);
}
[[noreturn]] void fail(const char *error, int p, int q = -1) {
    show(p);
    if (q != -1) show(q);
    throw runtime_error(error);
}
int root(int i) {
    if (groups[i] < 0) return i;
    return groups[i] = root(groups[i]);
}
void edge(int p, int q) {
    edges.push_back({q,heads[p]});
    heads[p] = int(edges.size()) - 1;
}
void connect(int p, int q) {
    int x = root(p), y = root(q);
    if (x == y) return;
    if (groups[x] > groups[y]) swap(x,y);
    groups[x] += groups[y];
    groups[y] = x;
    edge(p,q); edge(q,p);
}
constexpr int bits = 10, side = 512;
vector<int> tiles[side * side];
vector<pair<int,int>> uncertain;

void contact(int i, int j) {
    const Rect &a = rect[i], &b = rect[j];
    if (a.high < b.low || b.high < a.low) return;
    const auto l = max(a.l,b.l), r = min(a.r,b.r);
    const auto d = max(a.b,b.b), u = min(a.t,b.t);
    if (r < l || u < d) return;
    if ((a.metal() && b.metal()) ? (r > l || u > d) :
            ((a.metal() || b.metal()) && r > l && u > d)) connect(i,j);
    else uncertain.emplace_back(i,j);
}
int load() {
    array<unsigned char,32> data;
    while (size_t n = fread(data.data(), 1, data.size(), stdin)) {
        if (n != data.size() || rect.size() >= 4194303) throw runtime_error("bad input size");
        auto word = [&](int k) {
            const auto *p = data.data() + 4*k;
            return (unsigned(p[0])<<24) | (p[1]<<16) | (p[2]<<8) | p[3];
        };
        Rect a {word(0),word(1),word(2),word(3),word(4),word(5),word(6),word(7)};
        rect.push_back(a);
        if (a.l >= a.r || a.b >= a.t || a.low > a.high ||
            (a.r >> bits) >= side || (a.t >> bits) >= side ||
            a.owner >= 4194304 || a.label >= 4194304)
            fail("bad rectangle", int(rect.size())-1);
    }
    if (ferror(stdin) || rect.empty()) throw runtime_error("input unavailable");
    return int(rect.size());
}
void partition(int n) {
    vector<int> owners(4194304,-1);
    groups.assign(n,-1); heads.assign(n,-1);
    edges.reserve(2*n);
    for (int i = 0; i < n; ++i) {
        const auto &a = rect[i];
        if (a.owner && a.label) {
            int &prev = owners[a.owner];
            if (prev == -1) prev = i;
            else if (rect[prev].label == a.label) connect(i,prev);
            else fail("instance label conflict",i,prev);
        }
        for (unsigned x = a.l>>bits; x <= a.r>>bits; ++x)
            for (unsigned y = a.b>>bits; y <= a.t>>bits; ++y) {
                auto &bucket = tiles[side*x+y];
                for (int j : bucket) contact(i,j);
                bucket.push_back(i);
            }
    }
    for (auto [i,j] : uncertain)
        if (root(i) != root(j)) fail("possible short",i,j);
}
void solve(int n) {
    vector<int> tagged(4194304,-1), representative(n,-1);
    vector<int> todo;
    vector<uint64_t> answer(n,0);
    for (int i = 0; i < n; ++i) {
        unsigned label = rect[i].label;
        if (!label) continue;
        int c = root(i);
        int &p = tagged[label], &q = representative[c];
        if (p != -1 && root(p) != c) fail("open", i, p);
        if (q != -1 && rect[q].label != label) fail("short", i, q);
        if (q == -1 || (!rect[q].metal() && rect[i].metal())) q = p = i;
    }
    for (int i = 0; i < n; ++i) {
        if (groups[i] >= 0) continue;
        int anchor = representative[i];
        if (anchor == -1) fail("unanchored component", i);
        todo.push_back(anchor);
        answer[anchor] = (uint64_t(rect[anchor].label)<<22) | anchor;
    }
    size_t nets = todo.size();
    uint64_t longest = 0;
    for (size_t p = 0; p < todo.size(); ++p) {
        int i = todo[p];
        for (int k = heads[i]; k != -1; k = edges[k].next) {
            int j = edges[k].to;
            if (answer[j]) continue;
            uint64_t d = (answer[i]>>45)+1;
            if (d >= (1u<<18)) fail("path too long",j);
            longest = max(longest,d);
            answer[j] = (d<<45) | (answer[i] & (uint64_t(8388607)<<22)) | i;
            todo.push_back(j);
        }
    }
    if (todo.size() != size_t(n)) throw runtime_error("missing vertices");
    for (auto word : answer)
        for (int k = 0; k < 8; ++k)
            if (putchar(int((word>>(k*8))&255)) == EOF) throw runtime_error("write error");
    if (fflush(stdout)) throw runtime_error("write error");
    fprintf(stderr,"%d rectangles, %zu components, maximum depth %llu\n",
        n,nets,(unsigned long long)longest);
}
} // namespace
int main() {
    try { int n = load(); partition(n); solve(n); }
    catch (const std::exception &e) { fprintf(stderr,"%s\n",e.what()); return 1; }
    return 0;
}
