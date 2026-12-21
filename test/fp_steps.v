// SPDX-License-Identifier: Apache-2.0
// Local recurrence checks for the two precisions of add, sub, mul, div
// and sqrt. See verification.md for the numerical invariants and limits.
`default_nettype none
module fp_steps(input wire clk, reset, start);
    (* anyconst *) reg [7:0] op;
    (* anyconst *) reg [63:0] x,y;
    wire [4:0] state;
    wire [63:0] a,b,c;
    wire signed [12:0] ea,eb;
    wire [6:0] count;
    wire sign,subtract,sticky,done;
    wire [1:0] fault;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .num_state(state),.num_a(a),.num_b(b),.num_c(c),.num_ea(ea),.num_eb(eb),.num_count(count),
                     .num_sign(sign),.num_subtract(subtract),.num_sticky(sticky),
                     .done(done),.fault(fault));

    localparam UNPACK=1, ORDER=2, ALIGN=3, ADD=4, PRODUCT=5,
               QUOTIENT=6, ROOT=7, NORMAL=8, ROUND=10;
    wire sqrt_op = op == 8'h91 || op == 8'h9f;
    wire add_op = op == 8'h92 || op == 8'ha0;
    wire sub_op = op == 8'h93 || op == 8'ha1;
    wire mul_op = op == 8'h94 || op == 8'ha2;
    wire div_op = op == 8'h95 || op == 8'ha3;
    wire wide = op >= 8'h9f;
    wire [62:0] left = wide ? x[62:0] : x[30:0];
    wire [62:0] right = wide ? y[62:0] : y[30:0];
    wire flip = right > left;
    wire new_sign = (wide ? y[63] : y[31]) ^ sub_op;

    // Product and quotient retain 63 significant bits. The root consumes
    // 61 pairs of input bits. The live partial root has 61-count bits.
    wire digits = count >= 1 && count <= 63;
    wire mul_ok = digits && a[63:62] == 1 && c < a && (b >> count) == 0;
    wire div_ok = digits && b[63:62] == 1 && {1'b0,a} < {b,1'b0} &&
                  (c >> (7'd63-count)) == 0;
    wire root_ok = count >= 1 && count <= 61 && {1'b0,b} <= {c,1'b0} &&
                   (count == 61 ? (c == 0 && |a[63:62]) :
                                    (c >> (7'd60-count)) == 1);

    reg history = 0;
    reg was_reset,was_mul,was_div,was_root,old_sign,diff,jam;
    reg [1:0] trap;
    reg [4:0] prev;
    reg [6:0] n;
    reg signed [12:0] u,v;
    reg [63:0] p,q,r;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_mul <= mul_ok;
        was_div <= div_ok;
        was_root <= root_ok;
        trap <= fault;
        old_sign <= sign;
        diff <= subtract;
        jam <= sticky;
        prev <= state;
        p <= a; q <= b; r <= c;
        n <= count;
        u <= ea; v <= eb;
    end

    // Use extra-width arithmetic in the independent expressions to detect
    // lost carry and borrow bits. Keep all discarded nonzero bits sticky.
    wire [64:0] product = {1'b0,r} + (q[0] ? {1'b0,p} : 65'd0);
    wire [65:0] dividend = sqrt_op ? {q,p[63:62]} : {2'b0,p};
    wire [65:0] divisor = sqrt_op ? {r,2'b01} : {2'b0,q};
    wire take = dividend >= divisor;
    wire [65:0] remainder = take ? dividend - divisor : dividend;
    wire [64:0] digit = {r,take};
    wire [63:0] aligned = (q >> 1) | q[0];
    wire [64:0] summed = diff ? {1'b0,p} - q : {1'b0,p} + q;

    always @* if (history && !was_reset && !trap) begin
        if (add_op || sub_op) begin
            if (prev == ORDER) begin
                assert(!fault && !done && state == ALIGN && subtract == diff);
                assert(a == (flip ? q : p) && b == (flip ? p : q));
                assert(ea == (flip ? v : u) && eb == (flip ? u : v));
                assert(sign == (flip ? new_sign : old_sign));
            end
            if (prev == ALIGN && u >= v) begin
                assert(!fault && !done && sign == old_sign && subtract == diff);
                assert(ea == u && a == p);
                if (u == v || q < 2) assert(state == ADD && b == q);
                else assert(state == ALIGN && b == aligned && eb == v + 1);
            end
            if (prev == ADD && !p[63] && !q[63] && p >= q) begin
                assert(!fault && !done && state == NORMAL);
                assert(ea == u && sign == old_sign && {1'b0,a} == summed);
            end
        end

        if (prev == UNPACK && (mul_op || div_op || sqrt_op) && !jam &&
            !p[63] && p && (sqrt_op || (!q[63] && q)) &&
            u >= -1100 && u <= 1100 && v >= -1100 && v <= 1100) begin
            assert(!fault && !done && sign == old_sign && !sticky && c == 0);
            if (!p[62]) begin
                assert(state == UNPACK && a == 2*p && b == q && ea == u-1 && eb == v);
            end else if (sqrt_op) begin
                assert(state == ROOT && ea == (u >>> 1) && root_ok && count == 61);
                assert(a == (u[0] ? 2*p : p) && b == 0);
            end else if (!q[62]) begin
                assert(state == UNPACK && a == p && b == 2*q && ea == u && eb == v-1);
            end else begin
                assert(a == p && b == q && count == 63);
                if (mul_op) assert(state == PRODUCT && ea == u+v && mul_ok);
                if (div_op) assert(state == QUOTIENT && ea == u-v && div_ok);
            end
        end
        if (mul_op && prev == PRODUCT && was_mul) begin
            assert(!fault && !done && sign == old_sign && ea == u && !product[64]);
            if (n == 1) begin
                assert(state == NORMAL && a == (product[63:0] | jam));
            end else begin
                assert(state == PRODUCT && mul_ok && count == n-1);
                assert(a == p && b == q/2 && c == product/2 && sticky == (jam || product[0]));
            end
        end
        if ((div_op && prev == QUOTIENT && was_div) || (sqrt_op && prev == ROOT && was_root)) begin
            assert(!fault && !done && sign == old_sign && ea == u);
            assert(!digit[64] && !remainder[65:63]);
            if (div_op) assert(remainder < q);
            else assert(remainder <= (digit << 1));
            if (n == 1) begin
                if (div_op) assert(state == NORMAL && a == (digit | (remainder != 0)));
                else begin
                    assert(state == ROUND && a[63:62] == 1);
                    assert(a == ((digit << 2) | (remainder != 0)));
                end
            end else begin
                assert(state == prev && c == digit && count == n-1);
                if (div_op) assert(div_ok && a == 2*remainder && b == q);
                else assert(root_ok && a == (p << 2) && b == remainder);
            end
        end
    end
endmodule
