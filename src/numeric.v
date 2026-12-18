// SPDX-License-Identifier: Apache-2.0
`default_nettype none
module wasm_numeric(
    input wire clk, reset, start,
    input wire [7:0] op,
    input wire [63:0] x, y,
    output wire [63:0] result,
    output wire done,
    output wire [1:0] fault
);
    wire fp = (op >= 8'h5b && op <= 8'h66) ||
              (op >= 8'h8b && op <= 8'ha6) ||
              (op >= 8'ha8 && op <= 8'hab) ||
              (op >= 8'hae && op <= 8'hbb);
    wire [63:0] ir, fr;
    wire idone, fdone, invalid;
    wire [1:0] ifault;
    wasm_integer integers(clk, reset, start && !fp, op, x, y, ir, idone, ifault);
    wasm_float floats(clk, reset, start && fp, op, x, y, fr, fdone, invalid);
    assign done = idone || fdone;
    assign result = fp ? fr : ir;
    assign fault = fp ? {2{invalid}} : ifault;
endmodule
