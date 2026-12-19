// SPDX-License-Identifier: Apache-2.0
// Pin-level reference for the 61 fixed-latency numeric instructions, plus
// the early trap decisions for signed and unsigned division and remainder.
`default_nettype none
module fast_numeric(input wire clk);
    (* anyconst *) reg [7:0] op;
    (* anyconst *) reg [63:0] x, y;
    reg [2:0] phase = 0;
    always @(posedge clk) phase <= phase + 1'b1;
    wire [63:0] result;
    wire done;
    wire [1:0] fault;
    wasm_numeric dut(clk,phase == 0,phase == 1,op,x,y,result,done,fault);

    wire [31:0] a = x[31:0], b = y[31:0];

    // Use monotonic keys for IEEE values. Negative values sort before
    // positive values and reverse the ordering of their magnitude.
    // Treat the two zeros as equal for relations, distinct for min/max.
    wire single_precision = (op >= 8'h5b && op <= 8'h60) ||
                            (op >= 8'h8b && op <= 8'h98);
    wire [63:0] fx = single_precision ? {a,32'b0} : x;
    wire [63:0] fy = single_precision ? {b,32'b0} : y;
    wire [63:0] inf = single_precision ? 64'h7f80000000000000 : 64'h7ff0000000000000;
    wire [63:0] nan = single_precision ? 64'h7fc0000000000000 : 64'h7ff8000000000000;
    wire unordered = fx[62:0] > inf[62:0] || fy[62:0] > inf[62:0];
    wire [63:0] kx = fx[63] ? ~fx : fx ^ (64'd1 << 63);
    wire [63:0] ky = fy[63] ? ~fy : fy ^ (64'd1 << 63);
    wire both_zero = (fx[62:0] | fy[62:0]) == 0;
    wire same = fx == fy || both_zero;
    wire [63:0] smaller = unordered ? nan : (kx < ky ? fx : fy);
    wire [63:0] larger = unordered ? nan : (kx > ky ? fx : fy);

    reg [63:0] reference;
    reg checked, extra_cycle;
    always @* begin
        reference = 0;
        checked = 1;
        extra_cycle = (op >= 8'h46 && op <= 8'h4f) ||
                      (op >= 8'h51 && op <= 8'h5a) ||
                      op == 8'h6a || op == 8'h6b || op == 8'h7c || op == 8'h7d;
        case (op)
            8'h45: reference = a == 0;
            8'h46: reference = a == b;
            8'h47: reference = a != b;
            8'h48: reference = $signed(a) <  $signed(b);
            8'h49: reference = a < b;
            8'h4a: reference = $signed(a) >  $signed(b);
            8'h4b: reference = a > b;
            8'h4c: reference = $signed(a) <= $signed(b);
            8'h4d: reference = a <= b;
            8'h4e: reference = $signed(a) >= $signed(b);
            8'h4f: reference = a >= b;
            8'h50: reference = x == 0;
            8'h51: reference = x == y;
            8'h52: reference = x != y;
            8'h53: reference = $signed(x) <  $signed(y);
            8'h54: reference = x < y;
            8'h55: reference = $signed(x) >  $signed(y);
            8'h56: reference = x > y;
            8'h57: reference = $signed(x) <= $signed(y);
            8'h58: reference = x <= y;
            8'h59: reference = $signed(x) >= $signed(y);
            8'h5a: reference = x >= y;
            8'h5b,8'h61: reference = !unordered && same;
            8'h5c,8'h62: reference = unordered || !same;
            8'h5d,8'h63: reference = !unordered && !both_zero && kx < ky;
            8'h5e,8'h64: reference = !unordered && !both_zero && kx > ky;
            8'h5f,8'h65: reference = !unordered && (both_zero || kx <= ky);
            8'h60,8'h66: reference = !unordered && (both_zero || kx >= ky);
            8'h6a: reference = {32'b0,a + b};
            8'h6b: reference = {32'b0,a - b};
            8'h71: reference = a & b;
            8'h72: reference = a | b;
            8'h73: reference = a ^ b;
            8'h7c: reference = x + y;
            8'h7d: reference = x - y;
            8'h83: reference = x & y;
            8'h84: reference = x | y;
            8'h85: reference = x ^ y;
            8'h8b: reference = {33'b0,a[30:0]};
            8'h8c: reference = {32'b0,!a[31],a[30:0]};
            8'h96: reference = {32'b0,smaller[63:32]};
            8'h97: reference = {32'b0,larger[63:32]};
            8'h98: reference = {32'b0,b[31],a[30:0]};
            8'h99: reference = {1'b0,x[62:0]};
            8'h9a: reference = {!x[63],x[62:0]};
            8'ha4: reference = smaller;
            8'ha5: reference = larger;
            8'ha6: reference = {y[63],x[62:0]};
            8'ha7,8'had,8'hbc,8'hbe: reference = {32'b0,a};
            8'hac: reference = {{32{a[31]}},a};
            8'hbd,8'hbf: reference = x;
            default: checked = 0;
        endcase
    end

    wire divides = (op >= 8'h6d && op <= 8'h70) || (op >= 8'h7f && op <= 8'h82);
    wire divisor_zero = op < 8'h7f ? b == 0 : y == 0;
    wire overflow = (op == 8'h6d && a == 32'h80000000 && b == 32'hffffffff) ||
                    (op == 8'h7f && x == 64'h8000000000000000 && &y);
    always @* begin
        if (phase == 2) assert(!done);
        if (phase == 3 && divides) begin
            assert(done == (divisor_zero || overflow));
            assert(fault == (divisor_zero ? 1 : overflow ? 2 : 0));
        end
        if (checked && (phase == 3 || phase == 4)) begin
            assert(done == ((phase == 4) == extra_cycle));
            if (done) assert(!fault && result == reference);
        end
    end
endmodule
