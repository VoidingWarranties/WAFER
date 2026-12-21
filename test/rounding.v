// SPDX-License-Identifier: Apache-2.0
// Independent binary32/binary64 nearest-even rounding for the common
// result path. A direct calculation replaces the serial normalization,
// sticky shifts and carry handling of the implementation.
`default_nettype none
module rounding(input wire clk, reset, start);
    (* anyconst *) reg [7:0] op;
    (* anyconst *) reg [63:0] x,y;
    wire [4:0] state;
    wire [63:0] a,result;
    wire signed [12:0] ea;
    wire sign,done;
    wire [1:0] fault;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .num_state(state),.num_a(a),.num_ea(ea),.num_sign(sign),
                     .result(result),.done(done),.fault(fault));

    localparam IDLE=0, NORMAL=8, DENORM=9, ROUND=10, PACK=11, FINISH=15;
    wire applies = (op >= 8'h8d && op <= 8'h95) || (op >= 8'h9b && op <= 8'ha3) ||
                   (op >= 8'hb2 && op <= 8'hbb);
    wire wide = (op >= 8'h9b && op <= 8'ha3) || op >= 8'hb7;
    wire signed [13:0] bias = wide ? 14'sd1023 : 14'sd127;
    wire signed [13:0] minimum = 14'sd1 - bias;
    wire signed [13:0] e = ea;

    // Magnitude = a times 2^(e-62). Determine the weight of the least
    // significant output bit from the highest one, clamped for subnormals.
    integer i;
    reg [5:0] high;
    always @* begin
        high = 0;
        for (i = 0; i < 64; i = i+1)
            if (a[i]) high = i;
    end
    wire signed [13:0] leading = e + $signed({8'b0,high}) - 14'sd62;
    wire signed [13:0] binade = leading > minimum ? leading : minimum;
    wire signed [13:0] shift = binade - e + (wide ? 14'sd10 : 14'sd39);
    wire [127:0] scaled = shift < 0 ? {a,64'b0} << -shift : {a,64'b0} >> shift;
    wire [63:0] units = scaled[127:64], fraction = scaled[63:0];
    wire [63:0] half = 64'h8000000000000000;
    // PACK has already been rounded. A second rounding there would be wrong.
    wire increment = state != PACK && (fraction > half || (fraction == half && units[0]));

    // Add the entire retained significand including the hidden bit. This
    // increments the exponent on a carry or on crossing into normal numbers.
    wire [63:0] base = (binade + bias - 14'sd1);
    wire [63:0] raw = (base << (wide ? 52 : 23)) + units + increment;
    wire [63:0] infinity = wide ? 64'h7ff0000000000000 : 64'h7f800000;
    wire [63:0] magnitude = !a ? 0 : leading > bias ? infinity : raw;
    wire [63:0] answer = magnitude | ({63'b0,sign} << (wide ? 63 : 31));

    // All input products and quotients fit within this exponent range.
    // A rounding carry may increase the packed exponent by one.
    // State-specific conditions allow arbitrary low bits, including sticky.
    wire in_range = !a || (leading >= -3000 && leading <= (state == PACK ? 3001 : 3000));
    wire valid = !fault && in_range && (
        state == NORMAL ||
        (state == DENORM && !a[63] && (a[62] || e <= minimum)) ||
        ((state == ROUND || state == PACK) && !a[63] && e >= minimum &&
            (a[62] || e == minimum)));

    reg history = 0;
    reg was_reset,was_valid;
    reg [1:0] was_fault;
    reg [4:0] prev;
    reg [63:0] was_result,was_answer;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_valid <= valid;
        was_fault <= fault;
        was_answer <= answer;
        was_result <= result;
        prev <= state;
    end

    always @* if (history && !was_reset && applies) begin
        if (was_valid) begin
            assert(!done && !fault);
            if (state == FINISH) assert(result == was_answer);
            else assert(valid && answer == was_answer);
        end
        if (prev == FINISH)
            assert(state == IDLE && done && fault == was_fault && result == was_result);
    end
endmodule
