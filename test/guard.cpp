// SPDX-License-Identifier: Apache-2.0
#include "Vguard_top.h"
#include <cstdint>
using U = uint64_t;
using W = uint32_t;
using Service = int (*)(int, int, W, U*);

// The host sees only a bank, a complete store request, and handoff events.
extern "C" int drive(Service service, U *counts, U limit, W random) {
    // A single core needs one thread. Avoid reserving one stack per
    // machine CPU when the caller enforces an address-space budget.
    VerilatedContext context;
    context.threads(1);
    Vguard_top top(&context);
    U &cycles = counts[0], &boot = counts[1], &start = counts[2], &guest = counts[3];
    U &stalls = counts[4], &transfers = counts[5];
    bool waiting = false;
    bool fetch = false;
    W addr = 0;
    int header = 0;
    U data = 0;
    while (cycles < limit) {
        random ^= random << 13; random ^= random >> 17; random ^= random << 5;
        top.clk = 0;
        top.cold_n = cycles >= 2; top.sealed = cycles >= 4;
        top.prepared = 0; top.prepare_ok = 0; top.has_start = 0; top.launch = 0;
        top.req_fault = 0; top.req_ready = 0; top.resp_data = 0;
        top.eval();
        if (top.cold_n) {
            if (top.oe != 0xfc) return -1;
            if (top.aborted) return 0x100 + top.status;
            if (top.boot_bank && (top.start_bank || top.published)) return -2;
            if (top.core_rst_n) {
                if (top.boot_bank) ++boot;
                else if (top.start_bank) ++start;
                else if (top.published) ++guest;
                else return -3;
            }
            if (top.preparing) {
                if (top.core_rst_n || top.published) return -4;
                int code = service(3, 0, 0, nullptr);
                if (code < 0) return -5;
                top.prepared = 1; top.prepare_ok = code != 0;
                top.has_start = code == 2;
            }
            if (top.ready) {
                if (top.core_rst_n || !top.published) return -6;
                int code = service(4, top.done, top.status, nullptr);
                if (code < 0) return -7;
                if (!code) return 0;
                top.launch = 1;
            }
            if (waiting && (!top.req_valid || top.req_header != header || top.req_fetch != fetch ||
                            top.req_addr != addr || top.req_data != data)) return -8;
            waiting = false;
            if (top.req_valid) {
                if (!top.core_rst_n) return -9;
                data = top.req_data; header = top.req_header; addr = top.req_addr; fetch = top.req_fetch;
                if ((random & 3) == 1) {
                    // Noise on the response and fault pins must be ignored.
                    top.resp_data = random; top.req_fault = 1;
                    waiting = true; ++stalls;
                } else {
                    top.req_ready = 1;
                    int bank = top.boot_bank ? 0 : top.start_bank ? 1 : 2;
                    int status = service(bank, header | (int(fetch) << 8), addr, &data);
                    if (status < 0) return -10;
                    top.req_fault = status != 0;
                    top.resp_data = data;
                    ++transfers;
                }
            }
        }
        top.eval();
        top.clk = 1; top.eval(); ++cycles;
    }
    // Revoke the seal before another rising edge, even when the last
    // pending byte has a ready response. The interface must go quiet
    // immediately and stay aborted across attempted reactivation.
    top.clk = 0; top.cold_n = 1; top.sealed = 0;
    top.prepared = 0; top.prepare_ok = 0; top.has_start = 0; top.launch = 0;
    top.req_ready = 1; top.req_fault = 1; top.resp_data = ~U{0};
    top.eval();
    if (top.core_rst_n || top.published || top.req_valid || top.preparing ||
        top.boot_bank || top.start_bank || top.ready) return -12;
    top.clk = 1; top.eval();
    // Before clock 5 the seal has never been sampled and mode can be IDLE.
    if (limit >= 5) {
        top.clk = 0; top.sealed = 1; top.prepared = top.prepare_ok = top.launch = 1;
        top.eval(); top.clk = 1; top.eval();
        if (!top.aborted || top.req_valid || top.core_rst_n || top.published) return -13;
    }
    return -11;
}
