// SPDX-License-Identifier: Apache-2.0
// Single-threaded OCaml bridge to test/guard.cpp. The service can see
// only ready record requests, boot status and publication handshakes.
#include <caml/alloc.h>
#include <caml/callback.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <stdint.h>
#include <string.h>

typedef int (*service_fn)(int, int, uint32_t, uint64_t *);
extern int drive(service_fn, uint64_t *, uint64_t, uint32_t);

// Point into the CAMLparam/CAMLlocal frame, so a collection during any
// callback updates these values. Exceptions cross C++ only after return.
static value *service_root;
static value *exception_root;
static const uint64_t *counters;

static int transfer(int bank, int header, uint32_t address, uint64_t *data) {
    CAMLparam0();
    CAMLlocal1(result);
    CAMLlocalN(args, 4);
    int64_t bits = 0;
    if (data) memcpy(&bits, data, sizeof bits);
    // The supervisor events have no record payload. Attach the cumulative
    // number of active clocks at this boundary for optional proof hints.
    else if (bank == 3 || bank == 4)
        bits = (int64_t)(counters[1] + counters[2] + counters[3] - counters[4]);
    args[0] = Val_int(bank);
    args[1] = Val_int(header);
    args[2] = Val_long(address);
    args[3] = caml_copy_int64(bits);
    result = caml_callbackN_exn(*service_root, 4, args);
    if (Is_exception_result(result)) {
        *exception_root = Extract_exception(result);
        CAMLreturnT(int, -1);
    }
    if (data) *data = (uint64_t) Int64_val(Field(result, 1));
    CAMLreturnT(int, Int_val(Field(result, 0)));
}

CAMLprim value wafer_drive(value fn, value limit, value seed) {
    CAMLparam3(fn, limit, seed);
    CAMLlocal3(exn, counts, out);
    uint64_t clocks[6] = {0};
    if (sizeof(value) != 8) caml_failwith("64-bit OCaml runtime required");
    if (service_root != NULL) caml_failwith("nested invocation");
    exn = Val_unit;
    service_root = &fn;
    exception_root = &exn;
    counters = clocks;
    int code = drive(transfer, clocks, (uint64_t) Long_val(limit),
                     (uint32_t) Long_val(seed));
    service_root = exception_root = NULL;
    counters = NULL;
    if (exn != Val_unit) caml_raise(exn);
    counts = caml_alloc_tuple(6);
    for (int j = 0; j < 6; ++j) Store_field(counts, j, Val_long(clocks[j]));
    out = caml_alloc_tuple(2);
    Store_field(out, 0, Val_int(code));
    Store_field(out, 1, counts);
    CAMLreturn(out);
}
