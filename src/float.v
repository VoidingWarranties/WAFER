// SPDX-License-Identifier: Apache-2.0
// WebAssembly 1.0 binary32/binary64. No native HDL float primitives.
// Stable operands/opcode required until done. Round to nearest, ties to even.
// Finite magnitudes are Q2.62 times 2^e. Bit 0 accumulates discarded bits.
`default_nettype none
module wasm_float(
    input wire clk, reset, start,
    input wire [7:0] op,
    input wire [63:0] x, y,
    output reg [63:0] result,
    output reg done, invalid
);
    localparam IDLE=0, UNPACK=1, ORDER=2, ALIGN=3, ADD=4, PRODUCT=5,
        QUOTIENT=6, ROOT=7, NORMAL=8, DENORM=9, ROUND=10, PACK=11,
        INTEGRAL=12, TO_INT=13, LIMIT=14, FINISH=15, INTEGER_MAG=16;
    reg [4:0] state;
    reg [63:0] a, b, c;
    reg signed [12:0] ea, eb;
    reg sign, subtract, sticky;
    reg [6:0] count;

    wire compare = op <= 8'h66;
    wire to_int = (op >= 8'ha8 && op <= 8'hab) || (op >= 8'hae && op <= 8'hb1);
    wire from_int = (op >= 8'hb2 && op <= 8'hb5) || (op >= 8'hb7 && op <= 8'hba);
    wire resize = op == 8'hb6 || op == 8'hbb;
    wire word64 = to_int ? op >= 8'hae : ((op >= 8'hb4 && op <= 8'hb5) || op >= 8'hb9);
    wire unsigned_int = to_int ? op[0] : op[0] ^ (op >= 8'hb7);
    wire src64 = compare ? op >= 8'h61 :
                 to_int ? (op == 8'haa || op == 8'hab || op >= 8'hb0) :
                 resize ? op == 8'hb6 : op >= 8'h99;
    wire dst64 = op >= 8'hb2 ? op >= 8'hb7 : src64;
    wire [7:0] fn_offset = op - (compare ? (src64 ? 8'h61 : 8'h5b)
                                         : (src64 ? 8'h99 : 8'h8b));
    wire [3:0] fncode = fn_offset[3:0];
    wire sx = src64 ? x[63] : x[31];
    wire sy = src64 ? y[63] : y[31];
    wire [62:0] mx = src64 ? x[62:0] : {32'b0,x[30:0]};
    wire [62:0] my = src64 ? y[62:0] : {32'b0,y[30:0]};
    wire [10:0] ex = src64 ? x[62:52] : {3'b0,x[30:23]};
    wire [10:0] ey = src64 ? y[62:52] : {3'b0,y[30:23]};
    wire [51:0] fx = src64 ? x[51:0] : {x[22:0],29'b0};
    wire [51:0] fy = src64 ? y[51:0] : {y[22:0],29'b0};
    wire zx = mx == 0;
    wire zy = my == 0;
    wire special_x = ex == (src64 ? 2047 : 255);
    wire special_y = ey == (src64 ? 2047 : 255);
    wire nx = special_x && |fx;
    wire ny = special_y && |fy;
    wire unordered = nx || ny;
    wire equal = (zx && zy) || ((sx == sy) && mx == my);
    wire less = !equal && (sx != sy ? sx : ((mx < my) ^ sx));
    wire larger_y = my > mx;
    wire [63:0] raw_x = src64 ? x : {32'b0,x[31:0]};
    wire [63:0] raw_y = src64 ? y : {32'b0,y[31:0]};
    wire [63:0] sign_mask = src64 ? 64'h8000000000000000 : 64'h80000000;
    wire [63:0] qnan = dst64 ? 64'h7ff8000000000000 : 64'h7fc00000;
    wire signed [12:0] bias = src64 ? 13'sd1023 : 13'sd127;
    wire signed [12:0] max_exp = dst64 ? 13'sd1023 : 13'sd127;
    wire signed [12:0] min_exp = dst64 ? -13'sd1022 : -13'sd126;
    wire signed [12:0] biased = ea + max_exp;
    wire int_sign = !unsigned_int && (word64 ? x[63] : x[31]);
    wire [63:0] int_bits = word64 ? x : {32'b0,x[31:0]};
    wire y_sign = sy ^ (fncode == 8);
    wire product_sign = sx ^ sy;

    function [63:0] infinity(input s);
        infinity = dst64 ? {s,11'h7ff,52'b0} : {32'b0,s,8'hff,23'b0};
    endfunction
    function [63:0] zero(input s);
        zero = dst64 ? {s,63'b0} : {32'b0,s,31'b0};
    endfunction
    function [63:0] jam(input [63:0] v);
        jam = {1'b0,v[63:2],|v[1:0]};
    endfunction

    reg predicate;
    always @* begin
        case (fncode)
            0: predicate = equal;
            1: predicate = !equal;
            2: predicate = less;
            3: predicate = !less && !equal;
            4: predicate = less || equal;
            default: predicate = !less;
        endcase
        if (unordered) predicate = fncode == 1;
    end

    // One carry chain for the three long operations. For square root,
    // bring down a pair of radicand bits and subtract 4*root+1.
    wire [63:0] partial = state == ROOT ? {b[61:0],a[63:62]} :
                          state == PRODUCT ? c : a;
    wire [63:0] term = state == ROOT ? {c[61:0],2'b01} :
                       state == PRODUCT ? (b[0] ? a : 64'b0) : b;
    wire do_sub = state == ROOT || state == QUOTIENT || (state == ADD && subtract);
    wire [64:0] total = {1'b0,partial} + {1'b0,term ^ {64{do_sub}}} + {64'b0,do_sub};
    wire [63:0] remainder = total[64] ? total[63:0] : partial;
    wire [63:0] digit = {c[62:0],total[64]};
    wire inc_round = dst64 ? (a[9] && (a[10] || |a[8:0]))
                           : (a[38] && (a[39] || |a[37:0]));
    wire inc_whole = fncode == 2 ? (!sign && |a[1:0]) :
                     fncode == 3 ? (sign && |a[1:0]) :
                     fncode == 5 && a[1] && (a[2] || a[0]);
    wire [63:0] rounded = (state == INTEGRAL ? {a[63:2],2'b0} :
                           dst64 ? {a[63:10],10'b0} : {a[63:39],39'b0}) +
                          (state == INTEGRAL ? {61'b0,inc_whole,2'b0} :
                           dst64 ? {53'b0,inc_round,10'b0} : {24'b0,inc_round,39'b0});
    wire [63:0] signed_limit = word64 ? 64'h8000000000000000 : 64'h80000000;
    wire [63:0] int_out = sign ? -a : a;

    always @(posedge clk) begin
        done <= 0;
        if (reset) begin
            state <= IDLE;
            a <= 0; b <= 0; c <= 0; ea <= 0; eb <= 0;
            count <= 0; sign <= 0; subtract <= 0; sticky <= 0;
            result <= 0;
            invalid <= 0;
        end else case (state)
            IDLE: if (start) begin
                invalid <= 0;
                sign <= sx;
                subtract <= sx ^ y_sign;
                a <= {1'b0,|ex,fx,10'b0};
                b <= {1'b0,|ey,fy,10'b0};
                c <= 0;
                ea <= (ex == 0 ? 13'sd1 : $signed({2'b0,ex})) - bias;
                eb <= (ey == 0 ? 13'sd1 : $signed({2'b0,ey})) - bias;
                sticky <= 0;
                state <= FINISH;
                result <= qnan;
                if (compare) result <= {63'b0,predicate};
                else if (to_int) begin
                    if (special_x) invalid <= 1;
                    else state <= TO_INT;
                end else if (from_int) begin
                    sign <= int_sign;
                    a <= int_bits;
                    ea <= 62;
                    state <= INTEGER_MAG;
                end else if (resize) begin
                    if (nx) result <= qnan;
                    else if (special_x) result <= infinity(sx);
                    else state <= NORMAL;
                end else case (fncode)
                    0: result <= raw_x & ~sign_mask;
                    1: result <= raw_x ^ sign_mask;
                    2,3,4,5: begin
                        if (nx) result <= qnan;
                        else if (special_x || zx) result <= raw_x;
                        else if (($signed({2'b0,ex}) - bias) >= (src64 ? 52 : 23)) result <= raw_x;
                        else state <= INTEGRAL;
                    end
                    6: begin
                        if (nx || (sx && !zx)) result <= qnan;
                        else if (special_x || zx) result <= raw_x;
                        else state <= UNPACK;
                    end
                    7,8: begin
                        if (unordered || (special_x && special_y && (sx != y_sign)))
                            result <= qnan;
                        else if (special_x) result <= infinity(sx);
                        else if (special_y) result <= infinity(y_sign);
                        else if (zx && zy) result <= zero(sx & y_sign);
                        else if (zx) result <= raw_y ^ (fncode == 8 ? sign_mask : 0);
                        else if (zy) result <= raw_x;
                        else if (mx == my && sx != y_sign) result <= 0;
                        else state <= ORDER;
                    end
                    9,10: begin
                        sign <= product_sign;
                        if (unordered || (fncode == 9 ? ((special_x && zy) || (special_y && zx))
                                                      : ((zx && zy) || (special_x && special_y))))
                            result <= qnan;
                        else if (special_x || (fncode == 9 ? special_y : zy))
                            result <= infinity(product_sign);
                        else if (zx || (fncode == 9 ? zy : special_y))
                            result <= zero(product_sign);
                        else state <= UNPACK;
                    end
                    11,12: begin
                        if (unordered) result <= qnan;
                        else if (zx && zy) result <= zero(fncode == 11 ? sx | sy : sx & sy);
                        else result <= (less ^ (fncode == 12)) ? raw_x : raw_y;
                    end
                    default: result <= (raw_x & ~sign_mask) | (raw_y & sign_mask);
                endcase
            end
            INTEGER_MAG: begin
                if (sign) a <= word64 ? -a : {32'b0,-a[31:0]};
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
            ADD: begin a <= total[63:0]; state <= NORMAL; end
            UNPACK: begin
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
                if (count == 1) begin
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
                    a <= rounded; ea <= 60; state <= NORMAL;
                end
            end
            TO_INT: begin
                if (ea > 63) begin invalid <= 1; state <= FINISH; end
                else if (ea < 0) begin result <= 0; state <= FINISH; end
                else if (ea < 62) begin a <= a >> 1; ea <= ea + 1'b1; end
                else begin
                    if (ea == 63) a <= a << 1;
                    state <= LIMIT;
                end
            end
            LIMIT: begin
                if (unsigned_int ? ((sign && |a) || (!word64 && |a[63:32]))
                                 : ((a > signed_limit) || (!sign && a == signed_limit)))
                    invalid <= 1;
                result <= word64 ? int_out : {32'b0,int_out[31:0]};
                state <= FINISH;
            end
            NORMAL: begin
                if (a == 0) begin result <= zero(sign); state <= FINISH; end
                else if (a[63]) begin a <= jam(a); ea <= ea + 1'b1; end
                else if (!a[62]) begin a <= a << 1; ea <= ea - 1'b1; end
                else state <= DENORM;
            end
            DENORM: begin
                if (ea >= min_exp) state <= ROUND;
                else if (a <= 1) begin result <= zero(sign); state <= FINISH; end
                else begin a <= jam(a); ea <= ea + 1'b1; end
            end
            ROUND: begin
                if (rounded[63]) begin a <= rounded >> 1; ea <= ea + 1'b1; end
                else a <= rounded;
                state <= PACK;
            end
            PACK: begin
                if (ea > max_exp) result <= infinity(sign);
                else if (dst64) result <= {sign,a[62] ? biased[10:0] : 11'b0,a[61:10]};
                else result <= {32'b0,sign,a[62] ? biased[7:0] : 8'b0,a[61:39]};
                state <= FINISH;
            end
            default: begin state <= IDLE; done <= 1; end
        endcase
    end
    wire _unused = &{1'b0,fn_offset[7:4],biased[12:11]};
endmodule
