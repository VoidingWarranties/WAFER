// SPDX-License-Identifier: Apache-2.0
// Shared Wasm integer and IEEE-754 arithmetic. Inputs stay stable through
// done. Floating-point magnitudes use Q2.62 times 2^e, with bit 0 sticky.
`default_nettype none
module wasm_numeric(
    input wire clk, reset, start,
    input wire [7:0] op,
    input wire [63:0] x, y,
    output wire [63:0] result,
    output reg done,
    output reg [1:0] fault
);
    localparam IDLE=0, UNPACK=1, ORDER=2, ALIGN=3, ADD=4, PRODUCT=5,
        QUOTIENT=6, ROOT=7, NORMAL=8, DENORM=9, ROUND=10, PACK=11,
        INTEGRAL=12, TO_INT=13, LIMIT=14, FINISH=15, INTEGER_MAG=16,
        COUNT=17, SHIFT=18, NEG_A=19, NEG_B=20, PRE_DIV=21, DIV=22, SIGN=23;
    reg [4:0] state;
    reg [63:0] a, b, c;
    reg signed [12:0] ea, eb;
    reg sign, subtract, sticky;
    reg [6:0] count, hits;
    wire [64:0] total;
    wire fp = (op >= 8'h5b && op <= 8'h66) ||
              (op >= 8'h8b && op <= 8'ha6) ||
              (op >= 8'ha8 && op <= 8'hab) ||
              (op >= 8'hae && op <= 8'hbb);

    wire cmp, wide, negate_x, negate_y, negate_result, predicate;
    wire [4:0] ifn;
    wire [1:0] div_fault;
    wire [63:0] lhs, rhs, i_direct;
    wasm_integer integers(
        .op(op), .x(x), .y(y), .total(total), .cmp(cmp), .wide(wide),
        .negate_x(negate_x), .negate_y(negate_y), .negate_result(negate_result),
        .fncode(ifn), .div_fault(div_fault), .lhs(lhs), .rhs(rhs),
        .direct(i_direct), .predicate(predicate));
    wire [3:0] fncode;
    wire dst64, word64, unsigned_int, larger_y, y_sign;
    wire to_int, from_int, resize, negative, f_sub, invalid, fast;
    wire [63:0] mant_x, mant_y, f_direct;
    wire signed [12:0] exp_x, exp_y;
    wasm_float floats(
        .op(op), .x(x), .y(y), .fncode(fncode), .dst64(dst64), .word64(word64),
        .unsigned_int(unsigned_int), .larger_y(larger_y), .y_sign(y_sign),
        .to_int(to_int), .from_int(from_int), .resize(resize),
        .negative(negative), .subtract(f_sub), .invalid(invalid),
        .mant_x(mant_x), .mant_y(mant_y), .exp_x(exp_x), .exp_y(exp_y),
        .fast(fast), .direct(f_direct));

    // c holds the accumulator, quotient or square root, then the result.
    assign result = fp || wide ? c : {32'b0,c[31:0]};
    wire hi = wide ? a[63] : a[31];
    wire left_dir = ifn == 13 || ifn == 16;
    wire fill = ifn == 14 ? hi : (ifn == 17 && a[0]);
    wire signed [12:0] max_exp = dst64 ? 13'sd1023 : 13'sd127;
    wire signed [12:0] min_exp = dst64 ? -13'sd1022 : -13'sd126;
    wire signed [12:0] biased = ea + max_exp;

    function [63:0] infinity(input s);
        infinity = dst64 ? {s,11'h7ff,52'b0} : {32'b0,s,8'hff,23'b0};
    endfunction
    function [63:0] zero(input s);
        zero = dst64 ? {s,63'b0} : {32'b0,s,31'b0};
    endfunction
    function [63:0] jam(input [63:0] v);
        jam = {1'b0,v[63:2],|v[1:0]};
    endfunction

    wire inc_round = dst64 ? (a[9] && (a[10] || |a[8:0]))
                           : (a[38] && (a[39] || |a[37:0]));
    wire inc_whole = fncode == 2 ? (!sign && |a[1:0]) :
                     fncode == 3 ? (sign && |a[1:0]) :
                     fncode == 5 && a[1] && (a[2] || a[0]);
    // The low rounding bits disappear on packing. Increment the retained
    // significand directly using the same carry chain as add, multiply,
    // division, square root and signed integer conversion.
    wire [63:0] increment = state == INTEGRAL ? {61'b0,inc_whole,2'b0} :
                            dst64 ? {53'b0,inc_round,10'b0} : {24'b0,inc_round,39'b0};
    // The adder also serves integer compares and division. Carry is one
    // on a successful trial subtraction. Bring down one bit for integer
    // division or a pair for square root, subtracting 4*root+1.
    wire negating = state == INTEGER_MAG || state == LIMIT ||
                    state == NEG_A || state == NEG_B || state == SIGN;
    wire [63:0] partial = state == ROOT ? {b[61:0],a[63:62]} :
                          state == DIV ? {a[62:0],wide ? c[63] : c[31]} :
                          state == PRODUCT ? c : negating ? 64'b0 : a;
    wire [63:0] term = state == ROOT ? {c[61:0],2'b01} :
                       state == PRODUCT ? (b[0] ? a : 64'b0) :
                       negating && state != NEG_B ? a :
                       (state == INTEGRAL || state == ROUND) ? increment : b;
    wire do_sub = negating || state == ROOT || state == QUOTIENT ||
                  state == DIV || (state == ADD && subtract);
    assign total = {1'b0,partial} + {1'b0,term ^ {64{do_sub}}} + {64'b0,do_sub};
    wire [63:0] sum = total[63:0];
    wire [63:0] remainder = total[64] ? sum : partial;
    wire [63:0] digit = {c[62:0],total[64]};
    wire signed_overflow = word64 ? a[63] && (!sign || |a[62:0])
                                  : a[31] && (!sign || |a[30:0]);
    wire [63:0] int_out = sign ? sum : a;

    always @(posedge clk) begin
        done <= 0;
        if (reset) begin
            state <= IDLE;
            a <= 0; b <= 0; c <= 0; ea <= 0; eb <= 0;
            count <= 0; sign <= 0; subtract <= 0; sticky <= 0;
            hits <= 0; fault <= 0;
        end else case (state)
            IDLE: if (start) begin
                fault <= 0;
                state <= FINISH;
                sticky <= 0;
                if (fp) begin
                    a <= mant_x; b <= mant_y; c <= f_direct;
                    ea <= exp_x; eb <= exp_y; sign <= negative; subtract <= f_sub;
                    if (invalid) fault <= 3;
                    else if (!fast) begin
                        if (to_int) state <= TO_INT;
                        else if (from_int) state <= INTEGER_MAG;
                        else if (resize) state <= NORMAL;
                        else if (fncode <= 5) state <= INTEGRAL;
                        else if (fncode == 7 || fncode == 8) state <= ORDER;
                        else state <= UNPACK;
                    end
                end else begin
                    a <= lhs; b <= rhs; c <= i_direct;
                    sign <= negate_result;
                    subtract <= cmp || ifn == 4;
                    count <= wide ? 64 : 32;
                    hits <= 0;
                    if (op >= 8'ha7) state <= FINISH;
                    else if (cmp) state <= ifn == 0 ? FINISH : ADD;
                    else case (ifn)
                        0,1,2: state <= COUNT;
                        3,4: state <= ADD;
                        5: begin c <= 0; state <= PRODUCT; end
                        6,7,8,9: begin
                            if (div_fault != 0) fault <= div_fault;
                            else if (negate_x) state <= NEG_A;
                            else if (negate_y) state <= NEG_B;
                            else state <= PRE_DIV;
                        end
                        10,11,12: state <= FINISH;
                        default: begin
                            count <= {1'b0,wide & y[5],y[4:0]};
                            state <= SHIFT;
                        end
                    endcase
                end
            end
            COUNT: begin
                if (count == 0 || (ifn == 0 && hi) || (ifn == 1 && a[0])) begin
                    c <= {57'b0,hits};
                    state <= FINISH;
                end else begin
                    count <= count - 1'b1;
                    a <= ifn == 0 ? a << 1 : a >> 1;
                    if (ifn != 2 || a[0]) hits <= hits + 1'b1;
                end
            end
            SHIFT: begin
                if (count == 0) begin c <= a; state <= FINISH; end
                else begin
                    count <= count - 1'b1;
                    if (left_dir) a <= {a[62:0],ifn == 16 && hi};
                    else a <= wide ? {fill,a[63:1]} : {32'b0,fill,a[31:1]};
                end
            end
            NEG_A: begin a <= sum; state <= negate_y ? NEG_B : PRE_DIV; end
            NEG_B: begin b <= wide ? sum : {32'b0,sum[31:0]}; state <= PRE_DIV; end
            PRE_DIV: begin c <= a; a <= 0; state <= DIV; end
            DIV: begin
                // The partial remainder fits in 63 bits before the last bit
                // comes down. Consumed dividend bits are replaced in c.
                if (count == 1) begin
                    a <= ifn >= 8 ? remainder : digit;
                    state <= SIGN;
                end else begin
                    c <= digit;
                    a <= remainder;
                    count <= count - 1'b1;
                end
            end
            SIGN: begin c <= int_out; state <= FINISH; end
            INTEGER_MAG: begin
                if (sign) a <= word64 ? sum : {32'b0,sum[31:0]};
                state <= NORMAL;
            end
            ORDER: begin
                if (larger_y) begin
                    a <= b; b <= a; ea <= eb; eb <= ea; sign <= y_sign;
                end
                state <= ALIGN;
            end
            ALIGN: begin
                if (ea == eb || b <= 1) state <= ADD;
                else begin b <= jam(b); eb <= eb + 1'b1; end
            end
            ADD: begin
                if (fp) begin a <= sum; state <= NORMAL; end
                else begin c <= cmp ? {63'b0,predicate} : sum; state <= FINISH; end
            end
            UNPACK: begin
                c <= 0;
                // Both nonzero significands need a leading one for digit recurrence.
                if (!a[62]) begin a <= a << 1; ea <= ea - 1'b1; end
                else if (fncode == 6) begin
                    if (ea[0]) a <= a << 1;
                    ea <= ea >>> 1;
                    b <= 0;
                    count <= 61;
                    state <= ROOT;
                end else if (!b[62]) begin b <= b << 1; eb <= eb - 1'b1; end
                else begin
                    count <= 63;
                    ea <= fncode == 9 ? ea + eb : ea - eb;
                    state <= fncode == 9 ? PRODUCT : QUOTIENT;
                end
            end
            PRODUCT: begin
                if (!fp) begin
                    c <= sum;
                    a <= a << 1;
                    b <= b >> 1;
                    count <= count - 1'b1;
                    if (count == 1) state <= FINISH;
                end else if (count == 1) begin
                    a <= {total[63:1],sticky | total[0]};
                    state <= NORMAL;
                end else begin
                    c <= total[64:1];
                    sticky <= sticky | total[0];
                    b <= b >> 1;
                    count <= count - 1'b1;
                end
            end
            QUOTIENT: begin
                if (count == 1) begin
                    a <= {digit[63:1],digit[0] | (|remainder)};
                    state <= NORMAL;
                end else begin
                    a <= remainder << 1;
                    c <= digit;
                    count <= count - 1'b1;
                end
            end
            ROOT: begin
                if (count == 1) begin
                    a <= {digit[61:0],1'b0,|remainder};
                    state <= ROUND;
                end else begin
                    a <= a << 2;
                    b <= remainder;
                    c <= digit;
                    count <= count - 1'b1;
                end
            end
            INTEGRAL: begin
                // Units in bit 2, half in bit 1, sticky in bit 0.
                if (ea < 60 && a > 1) begin
                    a <= jam(a); ea <= ea + 1'b1;
                end else begin
                    a <= {sum[63:2],2'b0}; ea <= 60; state <= NORMAL;
                end
            end
            TO_INT: begin
                if (ea > 63) begin fault <= 3; state <= FINISH; end
                else if (ea < 0) begin c <= 0; state <= FINISH; end
                else if (ea < 62) begin a <= a >> 1; ea <= ea + 1'b1; end
                else begin
                    if (ea == 63) a <= a << 1;
                    state <= LIMIT;
                end
            end
            LIMIT: begin
                if ((!word64 && |a[63:32]) || (unsigned_int ? sign && (|a) : signed_overflow))
                    fault <= 3;
                c <= word64 ? int_out : {32'b0,int_out[31:0]};
                state <= FINISH;
            end
            NORMAL: begin
                if (a == 0) begin c <= zero(sign); state <= FINISH; end
                else if (a[63]) begin a <= jam(a); ea <= ea + 1'b1; end
                else if (!a[62]) begin a <= a << 1; ea <= ea - 1'b1; end
                else state <= DENORM;
            end
            DENORM: begin
                if (ea >= min_exp) state <= ROUND;
                else if (a <= 1) begin c <= zero(sign); state <= FINISH; end
                else begin a <= jam(a); ea <= ea + 1'b1; end
            end
            ROUND: begin
                if (sum[63]) begin a <= sum >> 1; ea <= ea + 1'b1; end
                else a <= sum;
                state <= PACK;
            end
            PACK: begin
                if (ea > max_exp) c <= infinity(sign);
                else if (dst64) c <= {sign,a[62] ? biased[10:0] : 11'b0,a[61:10]};
                else c <= {32'b0,sign,a[62] ? biased[7:0] : 8'b0,a[61:39]};
                state <= FINISH;
            end
            default: begin state <= IDLE; done <= 1; end
        endcase
    end
    wire _unused = &{1'b0,biased[12:11]};
endmodule
