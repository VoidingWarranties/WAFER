// SPDX-License-Identifier: Apache-2.0
// Differential check against the installed foundry models. Only the
// low-bit stage is replaced in the second circuit.
`timescale 1ns/1ps
module pilot_tb;
    reg [31:0] x, y;
    wire [32:0] carry, badcarry;
    wire [31:0] sum, corrupt;
    assign carry[0] = 0;
    assign badcarry[0] = 0;
    genvar i;
    generate for (i = 0; i < 32; i = i+1) begin : column
        slice good(x[i], y[i], carry[i], sum[i], carry[i+1]);
        if (i == 0)
            mutated broken(x[i], y[i], badcarry[i], corrupt[i], badcarry[i+1]);
        else
            slice unchanged(x[i], y[i], badcarry[i], corrupt[i], badcarry[i+1]);
    end endgenerate
    integer n;
    initial begin
        for (n = 0; n < 4096; n = n+1) begin
            x = $random; y = $random; #1;
            if ({carry[32],sum} !== {1'b0,x} + {1'b0,y}) $fatal(1, "wrong sum");
            if (corrupt !== (sum ^ 32'h1)) $fatal(1, "undetected corruption");
        end
        x = 40; y = 2; #1;
        if (sum !== 42 || corrupt !== 43) $fatal(1, "missing witness");
        $display("SKY130 pilot passed, 40 + 2 = %0d, inverted bit gives %0d", sum, corrupt);
    end
endmodule
