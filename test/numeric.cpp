// SPDX-License-Identifier: Apache-2.0
// Differential tests. Compile as C++20 on an IEEE-754 machine without fast-math.
#include "Vwasm_numeric.h"
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <random>
#include <type_traits>

Vwasm_numeric alu;
using U = uint64_t;
using W = uint32_t;
using std::bit_cast;
uint64_t tests;
void tick() {
    alu.clk = 0; alu.eval();
    alu.clk = 1; alu.eval();
}
void check(U expected, int fault = 0) {
    ++tests;
    if (alu.fault != fault || (!fault && alu.result != expected)) {
        fprintf(stderr, "op %02x x=%016llx y=%016llx got %016llx/%d want %016llx/%d\n",
            alu.op, (unsigned long long)alu.x, (unsigned long long)alu.y,
            (unsigned long long)alu.result, alu.fault, (unsigned long long)expected, fault);
        exit(1);
    }
}
template<class F> void fp(F f, bool exact = false) {
    using I = std::conditional_t<sizeof(F)==4,W,U>;
    if (!exact && std::isnan(f)) f = std::numeric_limits<F>::quiet_NaN();
    check(bit_cast<I>(f));
}
template<class F> F as_fp(U v) {
    using I = std::conditional_t<sizeof(F)==4,W,U>;
    return bit_cast<F>(I(v));
}
template<class F> void floating(int op, F a, F b) {
    switch (op) {
        case 0: return fp(std::abs(a),true);
        case 1: return fp(-a,true);
        case 2: return fp(std::ceil(a));
        case 3: return fp(std::floor(a));
        case 4: return fp(std::trunc(a));
        case 5: return fp(std::nearbyint(a));
        case 6: return fp(std::sqrt(a));
        case 7: return fp(a+b);
        case 8: return fp(a-b);
        case 9: return fp(a*b);
        case 10: return fp(a/b);
        case 11: case 12:
            if (std::isnan(a) || std::isnan(b)) return fp(std::numeric_limits<F>::quiet_NaN());
            if (a == 0 && b == 0) return fp(std::copysign(F(0), F((op == 11 ?
                std::signbit(a) || std::signbit(b) : std::signbit(a) && std::signbit(b)) ? -1 : 1)));
            return fp(op == 11 ? std::min(a,b) : std::max(a,b));
        case 13: return fp(std::copysign(a,b),true);
        case 14: return check(a==b);
        case 15: return check(a!=b);
        case 16: return check(a<b);
        case 17: return check(a>b);
        case 18: return check(a<=b);
        case 19: return check(a>=b);
    }
    abort();
}
template<class T> void integer(int op, T a, T b) {
    using S = std::make_signed_t<T>;
    switch (op) {
        case 0: return check(std::countl_zero(a));
        case 1: return check(std::countr_zero(a));
        case 2: return check(std::popcount(a));
        case 3: return check(T(a+b));
        case 4: return check(T(a-b));
        case 5: return check(T(a*b));
        case 6: case 7: case 8: case 9:
            if (!b) return check(0,1);
            if (op == 7) return check(a/b);
            if (op == 9) return check(a%b);
            if (S(a)==std::numeric_limits<S>::min() && S(b)==-1)
                return check(0,op == 6 ? 2 : 0);
            return check(T(op == 6 ? S(a)/S(b) : S(a)%S(b)));
        case 10: return check(a&b);
        case 11: return check(a|b);
        case 12: return check(a^b);
        case 13: return check(T(a<<(b%(8*sizeof(T)))));
        case 14: return check(T(S(a)>>(b%(8*sizeof(T)))));
        case 15: return check(a>>(b%(8*sizeof(T))));
        case 16: return check(std::rotl(a,int(b&63)));
        case 17: return check(std::rotr(a,int(b&63)));
        case 18: return check(!a);
        case 19: return check(a==b);
        case 20: return check(a!=b);
        case 21: return check(S(a)<S(b));
        case 22: return check(a<b);
        case 23: return check(S(a)>S(b));
        case 24: return check(a>b);
        case 25: return check(S(a)<=S(b));
        case 26: return check(a<=b);
        case 27: return check(S(a)>=S(b));
        case 28: return check(a>=b);
    }
    abort();
}
template<class T> void trunc_int(long double f) {
    f = std::trunc(f);
    long double bound = std::ldexp(1.L,std::numeric_limits<T>::digits);
    if (!(f >= (std::is_signed_v<T> ? -bound : 0) && f < bound)) return check(0,3);
    check(std::make_unsigned_t<T>(T(f)));
}
void issue(int op, U x, U y) {
    alu.op = op; alu.x = x; alu.y = y;
    alu.start = 1; tick(); alu.start = 0;
    for (int i=0; i<500 && !alu.done; ++i) tick();
    if (!alu.done) { fprintf(stderr,"timeout op %x\n",op); abort(); }
}
void run(int op, U x, U y) {
    issue(op,x,y);
    float f = as_fp<float>(x), g = as_fp<float>(y);
    double d = as_fp<double>(x), e = as_fp<double>(y);
    if (op <= 0x4f) return integer(op-0x45+18,W(x),W(y));
    if (op <= 0x5a) return integer(op-0x50+18,x,y);
    if (op <= 0x60) return floating(op-0x5b+14,f,g);
    if (op <= 0x66) return floating(op-0x61+14,d,e);
    if (op <= 0x78) return integer(op-0x67,W(x),W(y));
    if (op <= 0x8a) return integer(op-0x79,x,y);
    if (op <= 0x98) return floating(op-0x8b,f,g);
    if (op <= 0xa6) return floating(op-0x99,d,e);
    switch (op) {
        case 0xa7: case 0xad: case 0xbc: case 0xbe: return check(W(x));
        case 0xac: return check(U(int32_t(x)));
        case 0xa8: return trunc_int<int32_t>(f);
        case 0xa9: return trunc_int<W>(f);
        case 0xaa: return trunc_int<int32_t>(d);
        case 0xab: return trunc_int<W>(d);
        case 0xae: return trunc_int<int64_t>(f);
        case 0xaf: return trunc_int<U>(f);
        case 0xb0: return trunc_int<int64_t>(d);
        case 0xb1: return trunc_int<U>(d);
        case 0xb2: return fp(float(int32_t(x)));
        case 0xb3: return fp(float(W(x)));
        case 0xb4: return fp(float(int64_t(x)));
        case 0xb5: return fp(float(x));
        case 0xb6: return fp(float(d));
        case 0xb7: return fp(double(int32_t(x)));
        case 0xb8: return fp(double(W(x)));
        case 0xb9: return fp(double(int64_t(x)));
        case 0xba: return fp(double(x));
        case 0xbb: return fp(double(f));
        case 0xbd: case 0xbf: return check(x);
    }
    abort();
}

// Stream unmodified testfloat_gen records. The flags field matters only
// for float-to-int conversions, where "invalid" maps to a Wasm trap.
int testfloat(int op, int operands, const char *type) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    U x, y = 0, expected;
    unsigned flags;
    if (operands != 1 && operands != 2) return 2;
    while (std::cin >> std::hex >> x) {
        if (operands == 2) std::cin >> y;
        if (!(std::cin >> expected >> flags)) return 2;
        issue(op,x,y);
        if (!std::strcmp(type,"f32")) fp(as_fp<float>(expected));
        else if (!std::strcmp(type,"f64")) fp(as_fp<double>(expected));
        else if (!std::strcmp(type,"int")) check(expected, flags & 0x10 ? 3 : 0);
        else if (!std::strcmp(type,"bool")) check(expected);
        else return 2;
    }
    if (!tests || !std::cin.eof()) return 2;
    printf("%llu\n", (unsigned long long)tests);
    return 0;
}

int main(int argc, char **argv) {
    alu.reset = 1; tick(); alu.reset = 0;
    if (argc == 5 && !std::strcmp(argv[1],"--testfloat"))
        return testfloat(atoi(argv[2]),atoi(argv[3]),argv[4]);
    U edges[] = {0,1,2,3,7,31,32,63,64,~U(0),~U(1),0x80000000,0x8000000000000000,
      0x7fffffff,0x7fffffffffffffff,0x7f800000,0xff800000,0x7f800001,0x7f7fffff,
      0x00800000,0x007fffff,0x3f800000,0x3f000000,0xbf000000,0xcf000000,0x5f800000,
      0x7ff0000000000000,0xfff0000000000000,0x7ff0000000000001,0x7fefffffffffffff,
      0x10000000000000,0xfffffffffffff,0x3ff0000000000000,0x3fe0000000000000,
      0xbfe0000000000000,0xc3e0000000000000,0x43f0000000000000,0x43efffffffffffff};
    std::mt19937_64 rng(12345);
    for (int op=0x45; op<=0xbf; ++op) {
        for (U x: edges) for (U y: edges) run(op,x,y);
        int n = argc>1 ? atoi(argv[1]) : 5000;
        for (int i=0;i<n;++i) {
            U x = rng(), y = rng();
            if (i%4==0) y = (x & 0xfff000007f800000ULL) | (y & ~0xfff000007f800000ULL);
            if (i%4==1) x &= ~0x7ff000007f800000ULL;
            run(op,x,y);
        }
    }
    printf("PASS %llu differential numeric cases\n",(unsigned long long)tests);
}
