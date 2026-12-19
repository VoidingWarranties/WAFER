// SPDX-License-Identifier: Apache-2.0
// Immutable binary trees, one reference stack and one return stack.
// This service never reads a Wasm opcode, a type or a module section.
// See formal/theories/TreeStore.v for the complete instruction contract.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

namespace {
using ref = std::uint32_t;
using byte = std::uint8_t;

struct pair_node { ref left, right; };
struct fault {};
struct capacity {};

struct storage {
    std::vector<pair_node> heap{{0, 0}};
    std::vector<ref> data;
    std::vector<byte> words;
    const ref limit;
    ref threshold;
    std::uint64_t operations = 0;
    std::size_t max_depth = 2, peak = 0, collections = 0;
    bool failed = false;

    ref pair(ref x, ref y) {
        if (heap.size() >= limit) throw capacity{};
        heap.push_back({x, y});
        return static_cast<ref>(heap.size() - 1);
    }
    ref positive(ref n) {
        if (n == 1) return 0;
        const ref child = positive(n >> 1);
        return pair((n & 1) ? pair(0, 0) : 0, child);
    }
    ref natural(ref n) { return n ? pair(0, positive(n)) : 0; }

    // The initial roots are TreeImage.initial. All pointers, including
    // those created at runtime, refer strictly backwards.
    storage(const byte* rom, ref size, const byte* xs, ref len, ref count,
            const byte* ys, ref width, ref budget)
        : limit(budget), threshold(0) {
        if (!size || size % 8 || size / 8 > 65535) throw fault{};
        if (len > (1u << 20) || width > (1u << 20)) throw capacity{};
        auto word = [](const byte* p) -> ref {
            return ref(p[0]) | (ref(p[1]) << 8) | (ref(p[2]) << 16) | (ref(p[3]) << 24);
        };
        for (ref i = 0; i < size; i += 8) {
            const ref x = word(rom + i), y = word(rom + i + 4);
            if (x >= heap.size() || y >= heap.size()) throw fault{};
            pair(x, y);
        }
        const ref program = static_cast<ref>(heap.size() - 1);
        std::array<ref, 256> octets{};
        for (ref i = 0; i < 256; ++i) octets[i] = natural(i);
        auto list = [&](const byte* p, ref n) {
            ref r = 0;
            while (n) r = pair(octets[p[--n]], r);
            return r;
        };
        const ref candidate = list(xs, len);
        const ref catalog = list(ys, width);
        data = {pair(pair(candidate, natural(count)), catalog), program};
        advance();
    }

    void advance() {
        peak = std::max(peak, heap.size());
        threshold = static_cast<ref>(std::min<std::size_t>(limit, heap.size() * 2 + 4096));
    }
    // Mark backwards and copy forwards. Children have already been
    // relocated when their parents move. No traversal uses the C stack.
    void compact() {
        ++collections;
        peak = std::max(peak, heap.size());
        std::vector<ref> map(heap.size(), 0);
        for (ref i : data) map[i] = 1;
        for (ref i = static_cast<ref>(heap.size() - 1); i; --i)
            if (map[i]) map[heap[i].left] = map[heap[i].right] = 1;
        map[0] = 0;
        ref next = 1;
        for (ref i = 1; i < heap.size(); ++i) {
            if (!map[i]) continue;
            const auto old = heap[i];
            heap[next] = {map[old.left], map[old.right]};
            map[i] = next++;
        }
        heap.resize(next);
        for (ref& i : data) i = map[i];
        advance();
    }

    byte step(ref op) {
        if (failed) throw fault{};
        ++operations;
        const auto n = data.size();
        max_depth = std::max(max_depth, n + words.size());
        auto top = [&](std::size_t offset = 1) -> ref {
            if (offset > n) throw fault{};
            return data[n - offset];
        };
        if (op >= 128 && op < 256) {
            if (n + words.size() >= limit) throw capacity{};
            words.push_back(static_cast<byte>(op - 128));
            return 0;
        }
        if (((2 <= op && op <= 4) || op == 9) && n + words.size() >= limit)
            throw capacity{};
        switch (op) {
        case 0: {
            const auto x = top();
            data.pop_back();
            return x != 0;
        }
        case 1:
            if (n < 2) throw fault{};
            data[n-2] = top();
            data.pop_back();
            break;
        case 2: case 3: case 4: data.push_back(top(op - 1)); break;
        case 5:
            if (n < 2) throw fault{};
            std::swap(data[n-1], data[n-2]);
            break;
        case 6:
            if (n < 3) throw fault{};
            std::rotate(data.end()-3, data.end()-1, data.end());
            break;
        case 7: { const ref x = top(); data.back() = heap[x].left; break; }
        case 8: { const ref x = top(); data.back() = heap[x].right; break; }
        case 9: case 11: {
            const auto x = top();
            if (!x) throw fault{};
            data.back() = heap[x].right;
            if (op == 11) return heap[x].left != 0;
            data.push_back(heap[x].left);
            break;
        }
        case 10:
            if (n < 2) throw fault{};
            if (heap.size() >= threshold) compact();
            data[n-2] = pair(top(), top(2));
            data.pop_back();
            break;
        case 12: {
            if (words.empty()) throw fault{};
            const byte w = words.back();
            words.pop_back();
            return w;
        }
        default: throw fault{};
        }
        return 0;
    }

    ref decode(ref x) const {
        if (!x) return 0;
        if (heap[x].left) throw fault{};
        ref value = 0;
        unsigned i = 0;
        for (ref a = heap[x].right; a; a = heap[a].right, ++i) {
            if (i >= 31) throw fault{};
            const ref b = heap[a].left;
            if (b) {
                if (heap[b].left || heap[b].right) throw fault{};
                value |= ref(1) << i;
            }
        }
        return value | (ref(1) << i);
    }

    int result(ref* out, ref size) const {
        if (failed || data.size() != 1 || !words.empty()) throw fault{};
        ref used = 0;
        for (ref t = data.front(); t; t = heap[t].right) {
            if (used >= size) throw capacity{};
            out[used++] = decode(heap[t].left);
        }
        return static_cast<int>(used);
    }
};

template<typename F> int run(storage* s, F f) noexcept {
    try {
        return f();
    } catch (const fault&) {
        s->failed = true;
        return -1;
    } catch (...) {
        s->failed = true;
        return -2;
    }
}
} // namespace

extern "C" {
int tree_open(storage** out, const byte* rom, ref size, const byte* xs, ref len,
              ref count, const byte* ys, ref width, ref budget) noexcept {
    *out = nullptr;
    try {
        *out = new storage(rom, size, xs, len, count, ys, width, budget);
        return 0;
    } catch (const fault&) { return -1; }
    catch (...) { return -2; }
}
void tree_close(storage* s) noexcept { delete s; }
int tree_move(storage* s, ref op) noexcept {
    return run(s, [&] { return s->step(op); });
}
int tree_result(storage* s, ref* out, ref size) noexcept {
    return run(s, [&] { return s->result(out, size); });
}
void tree_stats(storage* s, std::uint64_t* out) noexcept {
    out[0] = s->operations;
    out[1] = s->max_depth;
    out[2] = std::max(s->peak, s->heap.size());
    out[3] = s->collections;
}

// Profiling only. The pin-driven path calls tree_move once per
// transaction. This faster control-table walk never runs the CPU.
int tree_profile(storage* s, const byte* memory, ref size, std::uint64_t fuel) noexcept {
    return run(s, [&] {
        ref pc = 0;
        do {
            if (!fuel--) return -3;
            if (size < 256 || pc >= size - 256) throw fault{};
            const auto z = s->step(memory[pc + 256]);
            if (pc + z >= size) throw fault{};
            pc = memory[pc + z];
        } while (pc);
        return 0;
    });
}
}
