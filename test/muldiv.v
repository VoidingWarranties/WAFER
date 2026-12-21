// SPDX-License-Identifier: Apache-2.0
// Inductive step checks for the serial integer multiplier and divider.
// The algebra connecting the local recurrences to Wasm is in verification.md.
`default_nettype none
module muldiv(input wire clk, reset, start);
    (* anyconst *) reg [7:0] op;
    (* anyconst *) reg [63:0] x,y;
    wire [4:0] state;
    wire [63:0] a,b,c,result;
    wire [6:0] count;
    wire [1:0] fault;
    wire done,sign;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .num_state(state),.num_a(a),.num_b(b),.num_c(c),.num_count(count),.num_sign(sign),
                     .result(result),.done(done),.fault(fault));

    localparam IDLE=0, PRODUCT=5, FINISH=15, NEG_A=19, NEG_B=20,
               PRE_DIV=21, DIV=22, SIGN=23;
    wire multiply = op == 8'h6c || op == 8'h7e;
    wire divide = (op >= 8'h6d && op <= 8'h70) || (op >= 8'h7f && op <= 8'h82);
    wire is_signed = op == 8'h6d || op == 8'h6f || op == 8'h7f || op == 8'h81;
    wire modulo = op == 8'h6f || op == 8'h70 || op == 8'h81 || op == 8'h82;
    wire wide = op >= 8'h7e;
    wire [6:0] width = wide ? 64 : 32;
    wire [63:0] mask = wide ? 64'hffffffffffffffff : 64'hffffffff;
    wire [63:0] left = x & mask, right = y & mask;
    wire nx = is_signed && (wide ? x[63] : x[31]);
    wire ny = is_signed && (wide ? y[63] : y[31]);
    wire negate = modulo ? nx : nx != ny;
    wire [63:0] magnitude_x = (nx ? -left : left) & mask;
    wire [63:0] magnitude_y = (ny ? -right : right) & mask;
    wire overflow = is_signed && !modulo && right == mask &&
                    left == (wide ? (64'd1 << 63) : (64'd1 << 31));
    wire [1:0] error = right == 0 ? 1 : overflow ? 2 : 0;

    wire live_count = count > 0 && count <= width;
    wire mul_ok = live_count && !fault && (b >> count) == 0;
    // At the start of step k, at most k numerator bits have been consumed.
    // The unsigned remainder cannot exceed their value or reach the divisor.
    wire div_ok = live_count && !fault && a < b && (b & ~mask) == 0 &&
                  (a >> (width - count)) == 0;

    reg history = 0;
    reg was_reset, was_start, was_mul_ok, was_div_ok, prev_sign;
    reg [4:0] prev;
    reg [6:0] n;
    reg [1:0] trap;
    reg [63:0] p,q,r,prev_result;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_start <= start;
        prev <= state;
        p <= a; q <= b; r <= c;
        n <= count;
        prev_sign <= sign;
        prev_result <= result;
        trap <= fault;
        was_mul_ok <= mul_ok;
        was_div_ok <= div_ok;
    end

    // Reference expressions deliberately use a widened unsigned compare
    // and remainder instead of the implementation's carry-out predicate.
    wire [63:0] accumulated = r + (q[0] ? p : 0);
    wire [64:0] trial = {p,wide ? r[63] : r[31]};
    wire take = trial >= {1'b0,q};
    wire [64:0] residual = take ? trial - {1'b0,q} : trial;
    wire [63:0] quotient = ((r << 1) | take) & mask;

    always @* if (history && !was_reset && (multiply || divide)) begin
        if (prev == IDLE && was_start) begin
            assert(!done);
            if (multiply) begin
                assert(state == PRODUCT && mul_ok && count == width);
                assert(a == left && b == right && c == 0);
            end else if (error) begin
                assert(state == FINISH && fault == error);
            end else begin
                assert(!fault && count == width && sign == negate);
                assert(state == (nx ? NEG_A : ny ? NEG_B : PRE_DIV));
                assert(a == left && b == right);
            end
        end

        if (multiply && prev == PRODUCT && was_mul_ok) begin
            assert(!done && !fault && count == n-1);
            assert(a == (p << 1) && b == (q >> 1) && c == accumulated);
            if (n == 1) assert(state == FINISH && result == (accumulated & mask));
            else assert(state == PRODUCT && mul_ok);
        end

        // Magnitudes are prepared separately, preserving the requested sign.
        if (divide && !error && !trap && n == width && prev_sign == negate) begin
            if (prev == NEG_A && nx && p == left && q == right) begin
                assert(!done && !fault && count == width && sign == negate);
                assert(state == (ny ? NEG_B : PRE_DIV));
                assert((a & mask) == magnitude_x && b == right);
            end
            if (prev == NEG_B && ny && (p & mask) == magnitude_x && q == right) begin
                assert(!done && !fault && count == width && sign == negate);
                assert(state == PRE_DIV && (a & mask) == magnitude_x && b == magnitude_y);
            end
            if (prev == PRE_DIV && (p & mask) == magnitude_x && q == magnitude_y) begin
                assert(!done && state == DIV && count == width && div_ok);
                assert(sign == negate && a == 0 && b == magnitude_y && (c & mask) == magnitude_x);
            end
        end
        if (divide && prev == DIV && was_div_ok) begin
            assert(!done && !fault && prev_sign == sign);
            assert(!trial[64] && residual < {1'b0,q});
            if (n == 1) begin
                assert(state == SIGN);
                assert((a & mask) == (modulo ? residual[63:0] : quotient));
            end else begin
                assert(state == DIV && count == n-1 && div_ok && b == q);
                assert(a == residual[63:0] && (c & mask) == quotient);
            end
        end
        if (divide && prev == SIGN && !trap) begin
            assert(state == FINISH && !done && !fault);
            assert(result == ((prev_sign ? -p : p) & mask));
        end
        if (prev == FINISH) begin
            assert(state == IDLE && done && result == prev_result && fault == trap);
        end
    end
endmodule
