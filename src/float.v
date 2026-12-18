// SPDX-License-Identifier: Apache-2.0
// Decode and classify Wasm binary32/64 operations. Handle signed zeros,
// infinities, NaNs and exact bit operations before entering numeric.v.
`default_nettype none
module wasm_float(
    input wire [7:0] op,
    input wire [63:0] x, y,
    output wire [3:0] fncode,
    output wire dst64, word64, unsigned_int, larger_y, y_sign,
    output wire to_int, from_int, resize, negative, subtract, invalid,
    output wire [63:0] mant_x, mant_y,
    output wire signed [12:0] exp_x, exp_y,
    output reg fast,
    output reg [63:0] direct
);
    wire compare = op <= 8'h66;
    assign to_int = (op >= 8'ha8 && op <= 8'hab) || (op >= 8'hae && op <= 8'hb1);
    assign from_int = (op >= 8'hb2 && op <= 8'hb5) || (op >= 8'hb7 && op <= 8'hba);
    assign resize = op == 8'hb6 || op == 8'hbb;
    assign word64 = to_int ? op >= 8'hae : ((op >= 8'hb4 && op <= 8'hb5) || op >= 8'hb9);
    assign unsigned_int = to_int ? op[0] : op[0] ^ (op >= 8'hb7);
    wire src64 = compare ? op >= 8'h61 :
                 to_int ? (op == 8'haa || op == 8'hab || op >= 8'hb0) :
                 resize ? op == 8'hb6 : op >= 8'h99;
    assign dst64 = op >= 8'hb2 ? op >= 8'hb7 : src64;
    wire [7:0] fn_offset = op - (compare ? (src64 ? 8'h61 : 8'h5b)
                                         : (src64 ? 8'h99 : 8'h8b));
    assign fncode = fn_offset[3:0];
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
    assign larger_y = mx < my;
    wire less = !equal && (sx != sy ? sx : larger_y ^ sx);
    wire [63:0] raw_x = src64 ? x : {32'b0,x[31:0]};
    wire [63:0] raw_y = src64 ? y : {32'b0,y[31:0]};
    wire [63:0] sign_mask = src64 ? 64'h8000000000000000 : 64'h80000000;
    wire [63:0] qnan = dst64 ? 64'h7ff8000000000000 : 64'h7fc00000;
    wire signed [12:0] bias = src64 ? 13'sd1023 : 13'sd127;
    wire int_sign = !unsigned_int && (word64 ? x[63] : x[31]);
    wire [63:0] int_bits = word64 ? x : {32'b0,x[31:0]};
    assign y_sign = sy ^ (fncode == 8);
    wire product_sign = sx ^ sy;

    function [63:0] infinity(input s);
        infinity = dst64 ? {s,11'h7ff,52'b0} : {32'b0,s,8'hff,23'b0};
    endfunction
    function [63:0] zero(input s);
        zero = dst64 ? {s,63'b0} : {32'b0,s,31'b0};
    endfunction

    assign invalid = to_int && special_x;
    assign mant_x = from_int ? int_bits : {1'b0,|ex,fx,10'b0};
    assign mant_y = {1'b0,|ey,fy,10'b0};
    assign exp_x = from_int ? 13'sd62 : (ex == 0 ? 13'sd1 : $signed({2'b0,ex})) - bias;
    assign exp_y = (ey == 0 ? 13'sd1 : $signed({2'b0,ey})) - bias;
    assign negative = from_int ? int_sign :
                      !to_int && !resize && (fncode == 9 || fncode == 10) ? product_sign : sx;
    assign subtract = sx ^ y_sign;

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

    always @* begin
        fast = 1;
        direct = qnan;
        if (compare) direct = {63'b0,predicate};
        else if (to_int) fast = special_x;
        else if (from_int) fast = 0;
        else if (resize) begin
            if (nx) direct = qnan;
            else if (special_x) direct = infinity(sx);
            else fast = 0;
        end else case (fncode)
            0: direct = raw_x & ~sign_mask;
            1: direct = raw_x ^ sign_mask;
            2,3,4,5: begin
                if (nx) direct = qnan;
                else if (special_x || zx) direct = raw_x;
                else if (($signed({2'b0,ex}) - bias) >= (src64 ? 52 : 23)) direct = raw_x;
                else fast = 0;
            end
            6: begin
                if (nx || (sx && !zx)) direct = qnan;
                else if (special_x || zx) direct = raw_x;
                else fast = 0;
            end
            7,8: begin
                if (unordered || (special_x && special_y && (sx != y_sign)))
                    direct = qnan;
                else if (special_x) direct = infinity(sx);
                else if (special_y) direct = infinity(y_sign);
                else if (zx && zy) direct = zero(sx & y_sign);
                else if (zx) direct = raw_y ^ (fncode == 8 ? sign_mask : 0);
                else if (zy) direct = raw_x;
                else if (mx == my && sx != y_sign) direct = 0;
                else fast = 0;
            end
            9,10: begin
                if (unordered || (fncode == 9 ? ((special_x && zy) || (special_y && zx))
                                              : ((zx && zy) || (special_x && special_y))))
                    direct = qnan;
                else if (special_x || (fncode == 9 ? special_y : zy))
                    direct = infinity(product_sign);
                else if (zx || (fncode == 9 ? zy : special_y))
                    direct = zero(product_sign);
                else fast = 0;
            end
            11,12: begin
                if (unordered) direct = qnan;
                else if (zx && zy) direct = zero(fncode == 11 ? sx | sy : sx & sy);
                else direct = (less ^ (fncode == 12)) ? raw_x : raw_y;
            end
            default: direct = (raw_x & ~sign_mask) | (raw_y & sign_mask);
        endcase
    end
    wire _unused = &{1'b0,fn_offset[7:4]};
endmodule
