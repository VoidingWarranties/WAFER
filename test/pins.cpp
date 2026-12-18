// SPDX-License-Identifier: Apache-2.0
// Drive only the public pins. Python services external transactions.
#include "Vtt_um_wasm1_sable.h"
#include <cstdint>
using U = uint64_t;
using W = uint32_t;
using Transaction = int (*)(int, W, U*, int);

extern "C" int invoke(Transaction access, U *cycles, U limit, W random) {
    Vtt_um_wasm1_sable top;
    auto tick = [&]() {
        top.clk = 0; top.eval();
        top.clk = 1; top.eval();
        ++*cycles;
    };
    top.ena = 1; top.rst_n = 0; top.uio_in = 0; top.ui_in = 0;
    tick(); tick(); top.rst_n = 1;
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
                tick(); continue;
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
        tick();
    }
    return -7;
}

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
