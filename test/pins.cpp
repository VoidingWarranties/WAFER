// SPDX-License-Identifier: Apache-2.0
// Drive only the public pins. Python services external transactions.
#include "Vtt_um_wasm1_sable.h"
#include <cstdint>
#ifdef SABLE_GATE_COMPARE
#include "Vsable_cells.h"
#include <cstdio>
#endif
using U = uint64_t;
using W = uint32_t;
using Transaction = int (*)(int, W, U*, int);

extern "C" int invoke(Transaction access, U *cycles, U limit, W random) {
#ifdef SABLE_GATE_COMPARE
    // The independently compiled netlist drives the transaction layer.
    // Step the RTL on the same inputs and compare every sampled output.
    Vsable_cells top("sky130");
    Vtt_um_wasm1_sable rtl("rtl");
#else
    Vtt_um_wasm1_sable top;
#endif
    auto tick = [&]() {
        top.clk = 0; top.eval();
        top.clk = 1; top.eval();
        ++*cycles;
#ifdef SABLE_GATE_COMPARE
        rtl.ena = top.ena; rtl.rst_n = top.rst_n;
        rtl.ui_in = top.ui_in; rtl.uio_in = top.uio_in;
        rtl.clk = 0; rtl.eval();
        rtl.clk = 1; rtl.eval();
        if (rtl.uo_out != top.uo_out || rtl.uio_out != top.uio_out || rtl.uio_oe != top.uio_oe) {
            std::fprintf(stderr, "Mismatch at clock %llu, uo/uio/oe: "
                         "gate %02x/%02x/%02x RTL %02x/%02x/%02x\n",
                         static_cast<unsigned long long>(*cycles),
                         top.uo_out, top.uio_out, top.uio_oe, rtl.uo_out, rtl.uio_out, rtl.uio_oe);
            return false;
        }
#endif
        return true;
    };
    top.ena = 1; top.rst_n = 0; top.uio_in = 0; top.ui_in = 0;
    if (!tick() || !tick()) return -8;
    top.rst_n = 1;
    int header = 0, phase = 0, first_flags = 0;
    W addr = 0;
    U value = 0;
    bool stalled = false;
    int old_flags = 0, old_data = 0;
    while (*cycles < limit) {
        int flags = top.uio_out, tx = top.uo_out;
        if (top.uio_oe != 0xfc) return -1;
        if (stalled && (flags != old_flags || tx != old_data)) return -2;
        if (flags & 32) {
            if (bool(flags & 64) != bool(tx) || (flags & 4)) return -3;
            return tx;
        }
        top.ui_in = 0; top.uio_in = 0;
        stalled = false;
        if (flags & 4) {
            random ^= random << 13; random ^= random >> 17; random ^= random << 5;
            if ((random & 3) == 1) {
                stalled = true; old_flags = flags; old_data = tx;
                top.ui_in = random >> 8; top.uio_in = 2;
                if (!tick()) return -8;
                continue;
            }
            top.uio_in = 1;
            if (bool(flags & 8) != (phase == 0)) return -4;
            if (bool(flags & 16) != (phase >= 5 && !(header & 128))) return -5;
            if (!phase) {
                first_flags = flags; header = tx; addr = 0; value = 0;
            } else if (phase < 5) {
                addr |= W(tx) << (8*(phase-1));
            } else {
                bool write = header & 128;
                bool final = phase == 5 + ((header>>4)&7);
                if (write) value |= U(tx) << (8*(phase-5));
                if ((!write && phase == 5) || (write && final)) {
                    if (access(header,addr,&value,first_flags)) top.uio_in = 3;
                }
                if (!write) top.ui_in = value >> (8*(phase-5));
                if (final) phase = -1;
            }
            ++phase;
        } else if (phase) return -6;
        if (!tick()) return -8;
    }
    return -7;
}

#ifndef SABLE_GATE_COMPARE
// Single-step adapter used to test the exact MicroPython board driver.
using Project = Vtt_um_wasm1_sable;
extern "C" Project *new_project() { return new Project; }
extern "C" void free_project(Project *p) { delete p; }
extern "C" int step_project(Project *p, int reset, int ui, int uio) {
    p->ena = 1;
    p->rst_n = !reset;
    p->ui_in = ui;
    p->uio_in = uio;
    p->clk = 0; p->eval();
    p->clk = 1; p->eval();
    return p->uo_out | (p->uio_out << 8);
}
#else
// Reject a stale or misconfigured shared library in the gate test.
extern "C" int compared_pins() { return 24; }
#endif
