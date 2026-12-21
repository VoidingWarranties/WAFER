// SPDX-License-Identifier: Apache-2.0
// WAFER's freestanding Wasm 1.0 boot program. No libc, allocator or imports.
// The host snapshots candidate and catalog before entering prepare and protects
// both ranges. Only a normal return with a sealed journal authorizes handoff.
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long long u64;
_Static_assert(sizeof(u32) == 4 && sizeof(u64) == 8, "wasm32 ABI");

enum {
    BYTES = 1 << 20, LIMIT = 16384, EVENTS = 65536, SLOTS = 65536, FRAMES = 32768,
    UNKNOWN = 0, VOID = 0x40, I32 = 0x7f, I64 = 0x7e, F32 = 0x7d, F64 = 0x7c,
    FUNC = 0, TABLE = 1, MEM = 2, GLOBAL = 3,
    BAD_BYTES = 1, INVALID = 2, UNLINKED = 3, SEGMENT = 4, EXHAUSTED = 5, STORE = 6,
    TYPE_REC = 1, FUNC_REC, TABLE_REC, MEM_REC, GLOBAL_REC, EXPORT_REC,
    BLOCK_REC, DATA_REC, ELEM_REC,
    SEAL = 0x314c4253
};
#define NONE 0xffffffffu

// Offsets in the journal refer to candidate bytes, never to scratch pointers.
u8 candidate[BYTES], catalog[BYTES];
u32 journal[EVENTS][6];
volatile u32 report[5];

typedef struct { u32 off, len; } Slice;
typedef struct { Slice params; u32 result, id; } Type;
typedef struct { u32 type, pc, locals, host; } Func;
typedef struct { u32 low, bounded, high, host; } Limit;
typedef struct { u64 bits; u32 ref; } Init;
typedef struct { Init init; u32 type, mut, host; } Global;
typedef struct { Slice mod, name; u32 kind, index; } Import;
typedef struct { Slice name; u32 kind, index; } Export;
typedef struct { Init at; Slice payload; u32 table; } Segment;
typedef struct { u32 op, pc, alt, height, result, dead; } Frame;
typedef struct { u32 end, type; } Group;

static Type types[LIMIT];
static Func funcs[LIMIT];
static Global globals[LIMIT];
static Limit table, memory;
static Import imports[LIMIT];
static Export exports[LIMIT];
static Segment segments[LIMIT];
static u32 elements[EVENTS];
static Frame ctrl[FRAMES];
static Group locals[LIMIT];
static u8 stack[SLOTS];

static u32 pos, end, checking, nevents, ntypes, nfuncs, nglobals, nimports, nexports;
static u32 nsegments, nelements, firstfunc, firstglobal, nbodies, ntable, nmemory, start;
static u32 nlocals, ngroups, depth, height, capacity, nids;
static Type *current;

__attribute__((noreturn)) static void reject(u32 reason) {
    report[1] = pos;
    report[0] = reason;
    __builtin_trap();
}
static void require(u32 b) { if (!b) reject(BAD_BYTES); }
static void valid(u32 b) { if (!b) reject(INVALID); }
static void room(u32 b) { if (!b) reject(EXHAUSTED); }
static void record(u32 tag, u32 a, u32 b, u32 c, u32 d, u32 e) {
    room(nevents < EVENTS);
    u32 *p = journal[nevents++];
    p[0] = tag; p[1] = a; p[2] = b; p[3] = c; p[4] = d; p[5] = e;
}

static u32 take(u32 n) {
    require(n <= end - pos);
    u32 off = pos;
    pos += n;
    return off;
}
static u32 byte(void) { return candidate[take(1)]; }
static void expect(u32 x) { require(byte() == x); }

// The last group has 4 payload bits for 32 bits and 1 for 64 bits.
// Padding is legal. Beyond the width all bits must be the sign extension.
static u32 index32(void) {
    u32 n = 0;
    for (u32 s = 0; ; s += 7) {
        u32 b = byte();
        if (s == 28) require(b < 16);
        n |= (b & 127) << s;
        if (b < 128) return n;
    }
}
static u64 signed_leb(u32 width) {
    u64 n = 0;
    for (u32 s = 0; ; s += 7) {
        u32 b = byte();
        if (s + 7 >= width) {
            u32 sign = 1u << (width - s - 1);
            require(b < sign || (b < 128 && b >= 128 - sign));
        }
        n |= (u64)(b & 127) << s;
        if (b < 128) {
            if ((b & 64) && s + 7 < 64) n |= ~(u64)0 << (s + 7);
            return width == 32 ? (u32)n : n;
        }
    }
}
static u64 ieee(u32 n) {
    u32 off = take(n);
    u64 x = 0;
    for (u32 i = 0; i < n; ++i) x |= (u64)candidate[off+i] << (8*i);
    return x;
}
static Slice blob(void) {
    u32 len = index32();
    return (Slice){take(len), len};
}
static Slice name(void) {
    Slice s = blob();
    for (u32 i = s.off; i < pos;) {
        u32 b = candidate[i++];
        if (b < 128) continue;
        require(b >= 0xc2 && b <= 0xf4);
        u32 count = b < 0xe0 ? 1 : b < 0xf0 ? 2 : 3;
        require(count <= pos - i);
        u32 second = candidate[i];
        if (b == 0xe0) require(second >= 0xa0);
        if (b == 0xed) require(second < 0xa0);
        if (b == 0xf0) require(second >= 0x90);
        if (b == 0xf4) require(second < 0x90);
        while (count--) require((candidate[i++] & 0xc0) == 0x80);
    }
    return s;
}
static u32 equal(Slice a, const u8 *base, Slice b) {
    if (a.len != b.len) return 0;
    for (u32 i = 0; i < a.len; ++i)
        if (candidate[a.off+i] != base[b.off+i]) return 0;
    return 1;
}
static u32 value_type(u32 t) { return t >= F64 && t <= I32; }
static u32 valtype(void) {
    u32 t = byte();
    require(value_type(t));
    return t;
}
static u32 flag(void) {
    u32 f = byte();
    require(f < 2);
    return f;
}
static u32 kind(void) {
    u32 k = byte();
    require(k <= GLOBAL);
    return k;
}
static u32 cardinality(u32 k) {
    return k == FUNC ? nfuncs : k == TABLE ? ntable : k == MEM ? nmemory : nglobals;
}

static void signature(void) {
    expect(0x60);
    Slice params = blob();
    for (u32 i = 0; i < params.len; ++i) require(value_type(candidate[params.off+i]));
    u32 n = index32(), result = VOID;
    for (u32 i = 0; i < n; ++i) result = valtype();
    if (!checking) return;
    valid(n < 2);
    room(ntypes < LIMIT);
    u32 id = nids;
    for (u32 i = 0; i < ntypes; ++i) {
        if (result == types[i].result && equal(params, candidate, types[i].params)) {
            id = types[i].id;
            break;
        }
    }
    if (id == nids) ++nids;
    types[ntypes++] = (Type){params, result, id};
    record(TYPE_REC, params.off, params.len, result, id, 0);
}
static void function(void) {
    u32 index = index32();
    if (!checking) return;
    valid(index < ntypes);
    room(nfuncs < LIMIT);
    if (types[index].params.len > 65535) capacity = 1;
    funcs[nfuncs++] = (Func){index, 0, 0, NONE};
}
static void limits(u32 k) {
    if (k == TABLE) expect(0x70);
    u32 bounded = flag();
    u32 lo = index32();
    u32 hi = bounded ? index32() : 0;
    if (!checking) return;
    valid(!bounded || lo <= hi);
    if (k == TABLE) {
        valid(!ntable);
        ntable = 1;
        table = (Limit){lo, bounded, hi, NONE};
    } else {
        valid(!nmemory && lo <= 65536 && hi <= 65536);
        nmemory = 1;
        memory = (Limit){lo, bounded, hi, NONE};
    }
}

// Operand polymorphism belongs only to the current unreachable frame.
static Frame *frame(void) { return &ctrl[depth-1]; }
static void push(u32 t) {
    if (t == VOID) return;
    room(height < SLOTS);
    stack[height++] = t;
}
static u32 pop(u32 want) {
    if (want == VOID) return VOID;
    if (height == frame()->height) {
        valid(frame()->dead);
        return UNKNOWN;
    }
    u32 t = stack[--height];
    valid(!want || !t || want == t);
    return t;
}
static void unreachable(void) {
    height = frame()->height;
    frame()->dead = 1;
}
static void enter(u32 op, u32 pc, u32 result) {
    room(depth < FRAMES);
    ctrl[depth++] = (Frame){op, pc, 0, height, result, 0};
}
static u32 label(u32 index) {
    valid(index < depth);
    Frame *f = &ctrl[depth-1-index];
    return f->op == 3 ? VOID : f->result;
}
static void branch(u32 target, u32 conditional) {
    if (conditional) pop(I32);
    pop(target);
    if (conditional) push(target);
    else unreachable();
}
static u32 local_type(u32 index) {
    Slice p = current->params;
    if (index < p.len) return candidate[p.off+index];
    index -= p.len;
    valid(index < nlocals);
    u32 lo = 0, hi = ngroups;
    while (lo != hi) {
        u32 mid = (lo+hi)/2;
        if (index < locals[mid].end) hi = mid;
        else lo = mid+1;
    }
    return locals[lo].type;
}
static void call(u32 index) {
    valid(index < ntypes);
    Type *t = &types[index];
    for (u32 i = t->params.len; i; --i) pop(candidate[t->params.off+i-1]);
    push(t->result);
}
static void memory_op(u32 op, u32 align) {
    static const u8 widths[] = {2,3,2,3,0,0,1,1,0,0,1,1,2,2,2,3,2,3,0,1,0,1,2};
    static const u8 kinds[] = {
        I32,I64,F32,F64,I32,I32,I32,I32,I64,I64,I64,I64,I64,I64,
        I32,I64,F32,F64,I32,I32,I64,I64,I64
    };
    u32 at = op-0x28, t = kinds[at];
    valid(nmemory && align <= widths[at]);
    if (op >= 0x36) pop(t);
    pop(I32);
    if (op < 0x36) push(t);
}
static void numeric(u32 op) {
    static const u8 from[] = {
        I64,F32,F32,F64,F64,I32,I32,F32,F32,F64,F64,I32,I32,I64,I64,F64,
        I32,I32,I64,I64,F32,F32,F64,I32,I64
    };
    static const u8 to[] = {
        I32,I32,I32,I32,I32,I64,I64,I64,I64,I64,I64,F32,F32,F32,F32,F32,
        F64,F64,F64,F64,F64,I32,I64,F32,F64
    };
    if (op >= 0xa7) {
        pop(from[op-0xa7]);
        push(to[op-0xa7]);
        return;
    }
    u32 t, binary;
    if (op < 0x67) {
        t = op < 0x50 ? I32 : op < 0x5b ? I64 : op < 0x61 ? F32 : F64;
        binary = op != 0x45 && op != 0x50;
    } else if (op < 0x8b) {
        t = op < 0x79 ? I32 : I64;
        binary = op >= (t == I32 ? 0x6a : 0x7c);
    } else {
        t = op < 0x99 ? F32 : F64;
        binary = op >= (t == F32 ? 0x92 : 0xa0);
    }
    pop(t);
    if (binary) pop(t);
    push(op < 0x67 ? I32 : t);
}

// Decode even nonconstant expressions in the syntax pass. In the typing
// pass an initializer must be exactly one permitted constant instruction.
static Init expression(u32 expected, u32 constant) {
    Init init = {0, NONE};
    u32 count = 0;
    depth = height = 0;
    enter(0xff, pos, expected);
    while (depth) {
        u32 pc = pos;
        u32 op = byte();
        if (checking && constant && op != 11) {
            valid(!count && (op == 0x23 || (op >= 0x41 && op <= 0x44)));
            ++count;
        }
        if (op >= 2 && op <= 4) {
            u32 t = byte();
            require(t == VOID || value_type(t));
            if (checking && op == 4) pop(I32);
            enter(op, pc, t);
        } else if (op == 5 || op == 11) {
            Frame *f = frame();
            if (op == 5) require(f->op == 4 && !f->alt);
            if (checking) {
                pop(f->result);
                valid(height == f->height);
            }
            if (op == 5) {
                f->dead = 0;
                f->alt = pos;
            } else {
                --depth;
                if (checking) {
                    if (f->op == 4 && !f->alt) valid(f->result == VOID);
                    if (depth) {
                        record(BLOCK_REC, f->pc, pos, f->alt ? f->alt : pc, 0, 0);
                        push(f->result);
                    }
                }
            }
        } else if (op == 12 || op == 13) {
            u32 d = index32();
            if (checking) branch(label(d), op == 13);
        } else if (op == 14) {
            u32 n = index32(), t = UNKNOWN;
            require(n < end - pos);
            for (u32 i = 0; i <= n; ++i) {
                u32 d = index32();
                if (checking) {
                    u32 other = label(d);
                    valid(!i || t == other);
                    t = other;
                }
            }
            if (checking) {
                pop(I32);
                branch(t, 0);
            }
        } else if (op == 16 || op == 17) {
            u32 i = index32();
            if (op == 17) expect(0);
            if (checking) {
                if (op == 17) {
                    valid(ntable);
                    pop(I32);
                    call(i);
                } else {
                    valid(i < nfuncs);
                    call(funcs[i].type);
                }
            }
        } else if (op >= 0x20 && op <= 0x24) {
            u32 i = index32();
            if (!checking) continue;
            if (op < 0x23) {
                u32 t = local_type(i);
                if (op != 0x20) pop(t);
                if (op != 0x21) push(t);
            } else {
                valid(i < nglobals);
                Global *g = &globals[i];
                if (constant) {
                    valid(i < firstglobal && !g->mut);
                    init.ref = i;
                }
                if (op == 0x23) push(g->type);
                else {
                    valid(g->mut);
                    pop(g->type);
                }
            }
        } else if (op >= 0x28 && op <= 0x3e) {
            u32 align = index32();
            index32();
            if (checking) memory_op(op, align);
        } else if (op == 0x3f || op == 0x40) {
            expect(0);
            if (checking) {
                valid(nmemory);
                if (op == 0x40) pop(I32);
                push(I32);
            }
        } else if (op >= 0x41 && op <= 0x44) {
            init.bits = op == 0x41 ? signed_leb(32) : op == 0x42 ? signed_leb(64)
                      : op == 0x43 ? ieee(4) : ieee(8);
            if (checking) push(I32 - (op-0x41));
        } else if (op >= 0x45 && op <= 0xbf) {
            if (checking) numeric(op);
        } else if (op == 0 || op == 1 || op == 15 || op == 26 || op == 27) {
            if (!checking) continue;
            if (op == 0) unreachable();
            if (op == 15) branch(ctrl[0].result, 0);
            if (op == 26) pop(UNKNOWN);
            if (op == 27) {
                pop(I32);
                u32 a = pop(UNKNOWN);
                u32 b = pop(a);
                push(a ? a : b);
            }
        } else reject(BAD_BYTES);
    }
    return init;
}
static void global(u32 imported) {
    u32 t = valtype();
    u32 mut = flag();
    Init init = {0, NONE};
    if (!imported) init = expression(t, 1);
    if (checking) {
        room(nglobals < LIMIT);
        globals[nglobals++] = (Global){init, t, mut, NONE};
    }
}
static void ext(void) {
    Slice mod = name();
    Slice field = name();
    u32 k = kind();
    if (checking) {
        room(nimports < LIMIT);
        imports[nimports++] = (Import){mod, field, k, cardinality(k)};
    }
    if (k == FUNC) function();
    else if (k == GLOBAL) global(1);
    else limits(k);
    firstfunc = nfuncs;
    firstglobal = nglobals;
}
static void publish(void) {
    Slice s = name();
    u32 k = kind();
    u32 index = index32();
    if (!checking) return;
    valid(index < cardinality(k));
    for (u32 i = 0; i < nexports; ++i) valid(!equal(s, candidate, exports[i].name));
    room(nexports < LIMIT);
    exports[nexports++] = (Export){s, k, index};
}
static void segment(u32 is_table) {
    u32 index = index32();
    if (checking) valid(index < (is_table ? ntable : nmemory));
    Init at = expression(I32, 1);
    Slice values;
    if (is_table) {
        u32 n = index32();
        values = (Slice){nelements, n};
        for (u32 i = 0; i < n; ++i) {
            u32 f = index32();
            if (checking) {
                valid(f < nfuncs);
                room(nelements < EVENTS);
                elements[nelements++] = f;
            }
        }
    } else values = blob();
    if (checking) {
        room(nsegments < LIMIT);
        segments[nsegments++] = (Segment){at, values, is_table};
    }
}
static void body(void) {
    u32 len = index32();
    require(len <= end-pos);
    u32 outer = end;
    end = pos + len;
    ngroups = index32();
    nlocals = 0;
    for (u32 i = 0; i < ngroups; ++i) {
        u32 n = index32();
        u32 t = valtype();
        require(n <= NONE - nlocals);
        nlocals += n;
        if (checking) {
            room(i < LIMIT);
            locals[i] = (Group){nlocals, t};
        }
    }
    u32 result = VOID;
    if (checking) {
        Func *f = &funcs[firstfunc + nbodies];
        current = &types[f->type];
        result = current->result;
        f->pc = pos;
        f->locals = nlocals;
        if (nlocals > 32767) capacity = 1;
    }
    ++nbodies;
    expression(result, 0);
    require(pos == end);
    end = outer;
}

// The first pass consumes the complete grammar before reporting type or
// linking failures. Function/code length agreement is a decoding constraint.
static void parse(u32 len, u32 typed) {
    pos = 0; end = len; checking = typed;
    ntypes = nids = nfuncs = nglobals = nimports = nexports = 0;
    nsegments = nelements = firstfunc = firstglobal = nbodies = 0;
    ntable = nmemory = nevents = capacity = 0;
    start = NONE;
    require(ieee(4) == 0x6d736100);
    require(ieee(4) == 1);
    u32 last = 0, declared = 0;
    while (pos < len) {
        u32 s = byte();
        require(!s || (s > last && s <= 11));
        if (s) last = s;
        u32 size = index32();
        require(size <= len - pos);
        end = pos + size;
        if (!s) {
            name();
            pos = end;
        } else if (s == 8) {
            start = index32();
            if (checking) {
                valid(start < nfuncs);
                Type *t = &types[funcs[start].type];
                valid(!t->params.len && t->result == VOID);
            }
        } else {
            u32 n = index32();
            if (s == 3) declared = n;
            if (s == 10) require(n == declared);
            for (u32 i = 0; i < n; ++i) {
                switch (s) {
                    case 1: signature(); break;
                    case 2: ext(); break;
                    case 3: function(); break;
                    case 4: limits(TABLE); break;
                    case 5: limits(MEM); break;
                    case 6: global(0); break;
                    case 7: publish(); break;
                    case 9: segment(1); break;
                    case 10: body(); break;
                    case 11: segment(0); break;
                }
            }
        }
        require(pos == end);
        end = len;
    }
    require(nbodies == declared);
    room(!capacity);
}

// Each catalog row is nine little-endian words. Its first four describe
// two UTF-8 names, followed by an external kind and four type/value words.
static u32 word(u32 at) {
    const u8 *p = &catalog[at];
    return p[0] | (u32)p[1]<<8 | (u32)p[2]<<16 | (u32)p[3]<<24;
}
static Slice field(u32 at, u32 len) {
    u32 off = word(at), n = word(at+4);
    if (off > len || n > len-off) reject(STORE);
    return (Slice){off, n};
}
static void link(u32 count, u32 len) {
    if (len > BYTES || count > len/36) reject(STORE);
    for (u32 i = 0; i < nimports; ++i) {
        Import *req = &imports[i];
        u32 slot = 0;
        for (; slot < count; ++slot) {
            u32 off = slot*36;
            if (equal(req->mod, catalog, field(off, len)) &&
                equal(req->name, catalog, field(off+8, len))) break;
        }
        if (slot == count) reject(UNLINKED);
        u32 at = slot*36+16;
        if (word(at) != req->kind) reject(UNLINKED);
        u32 a = word(at+4), b = word(at+8), c = word(at+12), d = word(at+16);
        if (req->kind == FUNC) {
            Func *f = &funcs[req->index];
            Type *t = &types[f->type];
            if (t->result != c || !equal(t->params, catalog, field(at+4, len)))
                reject(UNLINKED);
            f->host = slot;
        } else if (req->kind == GLOBAL) {
            Global *g = &globals[req->index];
            if (g->type != a || g->mut != b) reject(UNLINKED);
            g->init.bits = c | (u64)d << 32;
            g->host = slot;
        } else {
            Limit *l = req->kind == TABLE ? &table : &memory;
            if (a < l->low || (l->bounded && (!b || c > l->high))) reject(UNLINKED);
            *l = (Limit){a, b, c, slot};
        }
    }
}
static u64 initial(Init x) {
    return x.ref == NONE ? x.bits : globals[x.ref].init.bits;
}
static void instantiate(void) {
    for (u32 i = 0; i < nfuncs; ++i) {
        Func *f = &funcs[i];
        record(FUNC_REC, f->type, f->pc, f->locals, f->host, 0);
    }
    if (ntable) record(TABLE_REC, table.low, table.bounded, table.high, table.host, 0);
    if (nmemory) record(MEM_REC, memory.low, memory.bounded, memory.high, memory.host, 0);
    for (u32 i = 0; i < nglobals; ++i) {
        Global *g = &globals[i];
        u64 bits = initial(g->init);
        record(GLOBAL_REC, g->type, g->mut, (u32)bits, (u32)(bits>>32), g->host);
    }
    for (u32 i = 0; i < nexports; ++i) {
        Export *e = &exports[i];
        record(EXPORT_REC, e->name.off, e->name.len, e->kind, e->index, 0);
    }
    for (u32 i = 0; i < nsegments; ++i) {
        Segment *s = &segments[i];
        u32 at = (u32)initial(s->at);
        u64 bound = s->table ? table.low : (u64)memory.low << 16;
        if ((u64)at + s->payload.len > bound) reject(SEGMENT);
        if (s->table) {
            for (u32 j = 0; j < s->payload.len; ++j)
                record(ELEM_REC, at+j, elements[s->payload.off+j], 0, 0, 0);
        } else record(DATA_REC, at, s->payload.off, s->payload.len, 0, 0);
    }
}

__attribute__((export_name("prepare")))
u32 prepare(u32 len, u32 count, u32 envlen) {
    report[0] = 0;
    pos = 0;
    room(len <= BYTES);
    parse(len, 0);
    parse(len, 1);
    link(count, envlen);
    instantiate();
    report[2] = nevents;
    report[3] = start;
    report[4] = len;
    report[0] = SEAL;
    return nevents;
}
