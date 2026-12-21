// SPDX-License-Identifier: Apache-2.0
// Check all eight Wasm 1.0 trapping conversions from f32/f64 to i32/i64.
// The value of the unprocessed fraction is rounded toward zero in one
// variable shift in this monitor. The implementation takes one bit per step.
`default_nettype none
module trunc(input wire clk, reset, start);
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

    localparam IDLE=0, TO_INT=13, LIMIT=14, FINISH=15;
    wire applies = (op >= 8'ha8 && op <= 8'hab) || (op >= 8'hae && op <= 8'hb1);
    wire wide = op >= 8'hae;
    wire from_double = op == 8'haa || op == 8'hab || op == 8'hb0 || op == 8'hb1;
    wire is_signed = op == 8'ha8 || op == 8'haa || op == 8'hae || op == 8'hb0;

    wire negative = from_double ? x[63] : x[31];
    wire [10:0] biased = from_double ? x[62:52] : x[30:23];
    wire special = from_double ? &x[62:52] : &x[30:23];
    wire signed [12:0] exponent = $signed({2'b00,biased}) - (from_double ? 13'sd1023 : 13'sd127);
    wire [63:0] significand = from_double ? {2'b01,x[51:0],10'b0} : {2'b01,x[22:0],39'b0};

    // For TO_INT the value has magnitude a * 2^(ea - 62). A negative
    // exponent truncates to zero. Above 63 the leading one implies overflow.
    wire valid = !a[63] && (ea <= 63 || a[62]);
    wire [63:0] magnitude = state == LIMIT ? a : ea < 0 ? 64'b0 :
                            {a[62:0],1'b0} >> (6'd63 - ea[5:0]);
    wire [63:0] mask = wide ? 64'hffffffffffffffff : 64'hffffffff;
    wire [63:0] pos_limit = is_signed ? mask >> 1 : mask;
    wire [63:0] neg_limit = is_signed ? pos_limit + 1'b1 : 64'b0;
    wire invalid = (state == TO_INT && ea > 63) ||
                   magnitude > (sign ? neg_limit : pos_limit);
    wire [63:0] answer = (sign ? -magnitude : magnitude) & mask;

    reg history = 0;
    reg was_reset,was_start,was_valid,was_invalid;
    reg [1:0] was_fault;
    reg [4:0] prev;
    reg [63:0] was_answer,was_result;
    reg signed [12:0] e;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_start <= start;
        was_valid <= valid;
        was_invalid <= invalid;
        was_fault <= fault;
        was_answer <= answer;
        was_result <= result;
        e <= ea;
        prev <= state;
    end

    always @* if (history && !was_reset && applies) begin
        if (prev == IDLE && was_start) begin
            assert(!done);
            if (special) assert(state == FINISH && fault == 3);
            else begin
                assert(state == TO_INT && valid && !fault);
                if (exponent < 0) assert(ea < 0 && !invalid && answer == 0);
                else assert(sign == negative && ea == exponent && a == significand);
            end
        end
        if (!was_fault && ((prev == TO_INT && was_valid) || prev == LIMIT)) begin
            assert(!done);
            if (state == FINISH) begin
                assert(fault == (was_invalid ? 3 : 0));
                if (!was_invalid) assert(result == was_answer);
            end else begin
                assert(!fault && prev == TO_INT);
                assert(state == LIMIT || (state == TO_INT && valid && ea > e));
                assert(invalid == was_invalid);
                if (!invalid) assert(answer == was_answer);
            end
        end
        if (prev == FINISH)
            assert(state == IDLE && done && fault == was_fault && result == was_result);
    end
endmodule
