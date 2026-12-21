// SPDX-License-Identifier: Apache-2.0
// Entry into the rounding and floating arithmetic pipelines. Use raw
// IEEE encodings and mathematical identities to test the special cases.
`default_nettype none
module fp_setup(input wire clk, reset, start);
    (* anyconst *) reg [7:0] op;
    (* anyconst *) reg [63:0] x,y;
    wire [4:0] state;
    wire [63:0] a,b,result;
    wire signed [12:0] ea,eb;
    wire sign,subtract,sticky,done;
    wire [1:0] fault;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .num_state(state),.num_a(a),.num_b(b),.num_ea(ea),.num_eb(eb),.num_sign(sign),
                     .num_subtract(subtract),.num_sticky(sticky),
                     .result(result),.done(done),.fault(fault));

    localparam IDLE=0, UNPACK=1, ORDER=2, NORMAL=8,
               INTEGRAL=12, FINISH=15, INTEGER_MAG=16;
    wire arithmetic = (op >= 8'h8d && op <= 8'h95) || (op >= 8'h9b && op <= 8'ha3);
    wire conversion = op >= 8'hb2 && op <= 8'hbb;
    wire resize = op == 8'hb6 || op == 8'hbb;
    wire from_int = conversion && !resize;
    wire word = op == 8'hb4 || op == 8'hb5 || op == 8'hb9 || op == 8'hba;
    wire signed_op = op == 8'hb2 || op == 8'hb4 || op == 8'hb7 || op == 8'hb9;
    wire [63:0] integer_bits = word ? x : {32'd0,x[31:0]};
    wire neg = signed_op && (word ? x[63] : x[31]);
    wire [63:0] absolute = neg ? (word ? -x : {32'd0,-x[31:0]}) : integer_bits;

    wire src64 = op == 8'hb6 || (arithmetic && op >= 8'h9b);
    wire dst64 = conversion ? op >= 8'hb7 : src64;
    wire integral = op <= 8'h90 || (op >= 8'h9b && op <= 8'h9e);
    wire root = op == 8'h91 || op == 8'h9f;
    wire add = op == 8'h92 || op == 8'ha0;
    wire sub = op == 8'h93 || op == 8'ha1;
    wire mul = op == 8'h94 || op == 8'ha2;
    wire binary = arithmetic && !integral && !root;

    wire [63:0] raw_x = src64 ? x : {32'b0,x[31:0]};
    wire [63:0] raw_y = src64 ? y : {32'b0,y[31:0]};
    wire sx = src64 ? x[63] : x[31];
    wire sy = (src64 ? y[63] : y[31]) ^ sub;
    wire [63:0] source_sign = src64 ? (64'b1 << 63) : (64'b1 << 31);
    wire [63:0] ax = raw_x & ~source_sign, ay = raw_y & ~source_sign;
    wire [63:0] src_inf = src64 ? 64'h7ff0000000000000 : 64'h7f800000;
    wire [63:0] inf = dst64 ? 64'h7ff0000000000000 : 64'h7f800000;
    wire [63:0] nan = dst64 ? 64'h7ff8000000000000 : 64'h7fc00000;
    wire [63:0] sign_bit = dst64 ? (64'b1 << 63) : (64'b1 << 31);
    wire [63:0] product_sign = (sx == sy) ? 0 : sign_bit;
    wire [63:0] integral_limit = src64 ? 64'h4330000000000000 : 64'h4b000000;
    wire inf_x = ax == src_inf, inf_y = ay == src_inf;
    wire [10:0] ex = src64 ? x[62:52] : x[30:23];
    wire [10:0] ey = src64 ? y[62:52] : y[30:23];
    wire signed [12:0] bias = src64 ? 13'sd1023 : 13'sd127;
    wire signed [12:0] px = $signed({2'b0,ex}) - bias + (ex ? 13'sd0 : 13'sd1);
    wire signed [12:0] py = $signed({2'b0,ey}) - bias + (ey ? 13'sd0 : 13'sd1);
    wire [63:0] mx = src64 ? {1'b0,|ex,x[51:0],10'b0} : {1'b0,|ex,x[22:0],39'b0};
    wire [63:0] my = src64 ? {1'b0,|ey,y[51:0],10'b0} : {1'b0,|ey,y[22:0],39'b0};

    reg [4:0] next;
    reg [63:0] answer;
    always @* begin
        next = FINISH;
        answer = nan;
        if (from_int) next = INTEGER_MAG;
        else if (ax > src_inf || (binary && ay > src_inf)) answer = nan;
        else if (resize) begin
            if (inf_x) answer = inf | (sx ? sign_bit : 0);
            else next = NORMAL;
        end else if (integral) begin
            if (ax == 0 || ax >= integral_limit) answer = raw_x;
            else next = INTEGRAL;
        end else if (root) begin
            if (sx && ax != 0) answer = nan;
            else if (!ax || inf_x) answer = raw_x;
            else next = UNPACK;
        end else if (add || sub) begin
            if (ax == ay && (sx != sy)) answer = inf_x ? nan : 0;
            else if (inf_x || !ay) answer = raw_x;
            else if (inf_y || !ax) answer = ay | (sy ? sign_bit : 0);
            else next = ORDER;
        end else if (mul) begin
            if ((inf_x && !ay) || (inf_y && !ax)) answer = nan;
            else if (!ax || !ay) answer = product_sign;
            else if (inf_x || inf_y) answer = product_sign | inf;
            else next = UNPACK;
        end else begin
            if ((!ax && !ay) || (inf_x && inf_y)) answer = nan;
            else if (!ax || inf_y) answer = product_sign;
            else if (!ay || inf_x) answer = product_sign | inf;
            else next = UNPACK;
        end
    end

    reg history = 0;
    reg was_reset,was_start,was_integer;
    reg [4:0] prev;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_start <= start;
        was_integer <= !fault && a == integer_bits && sign == neg && ea == 62;
        prev <= state;
    end

    always @* if (history && !was_reset && (arithmetic || conversion)) begin
        if (prev == IDLE && was_start) begin
            assert(!fault && !done && state == next);
            if (next == FINISH) assert(result == answer);
            else if (from_int) assert(sign == neg && a == integer_bits && ea == 62);
            else begin
                assert(a == mx && ea == px && !sticky);
                assert(sign == ((binary && !add && !sub) ? sx ^ sy : sx));
                if (binary) assert(b == my && eb == py);
                if (add || sub) assert(subtract == (sx != sy));
            end
        end
        if (from_int && prev == INTEGER_MAG && was_integer) begin
            assert(!done && !fault && state == NORMAL);
            assert(a == absolute && sign == neg && ea == 62);
        end
    end
endmodule
