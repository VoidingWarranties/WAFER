// SPDX-License-Identifier: Apache-2.0
// Proof-only monitor. The Yosys script exposes existing internal wires.
// Rank is an upper bound, in remaining rising edges, until done goes high.
`default_nettype none
module progress(input wire clk, reset, start, input wire [7:0] op,
                input wire [63:0] x, y);
    wire done;
    wire [4:0] state;
    wire [63:0] a, b;
    wire [6:0] count;
    wire signed [12:0] ea;
    wire [3:0] fncode;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .done(done),.state(state),.a(a),.b(b),.count(count),
                     .ea(ea),.fncode(fncode));

    localparam IDLE=0, UNPACK=1, ORDER=2, ALIGN=3, ADD=4, PRODUCT=5,
        QUOTIENT=6, ROOT=7, NORMAL=8, DENORM=9, ROUND=10, PACK=11,
        INTEGRAL=12, TO_INT=13, LIMIT=14, FINISH=15, INTEGER_MAG=16,
        COUNT=17, SHIFT=18, NEG_A=19, NEG_B=20, PRE_DIV=21, DIV=22, SIGN=23;

    // Right shifts with a sticky bit decrease top_bit until the value
    // reaches zero or one. Left normalization counts distance to bit 62.
    function [5:0] top_bit(input [63:0] n);
        integer i;
        begin
            top_bit = 0;
            for (i = 1; i < 64; i = i + 1)
                if (n[i]) top_bit = i[5:0];
        end
    endfunction
    wire [8:0] ma = {3'b0,top_bit(a)}, mb = {3'b0,top_bit(b)};
    wire [8:0] steps = {2'b0,count};
    wire [8:0] left_a = 9'd62 - ma, left_b = 9'd62 - mb;
    wire sqrt_op = fncode == 6;
    reg [8:0] rank;
    reg legal;
    always @* begin
        legal = 1;
        case (state)
            IDLE: rank = 0;
            FINISH: rank = 1;
            PACK, LIMIT, SIGN: rank = 2;
            ROUND: rank = 3;
            DENORM: rank = 4 + ma;
            NORMAL: rank = 68 + (a[63] ? 9'd1 : left_a);
            ADD, INTEGER_MAG: rank = 131;
            ALIGN: rank = 132 + mb;
            ORDER: rank = 196;
            INTEGRAL: rank = 131 + ma;
            TO_INT: rank = 3 + (ea >= 0 && ea < 62 ? 9'd62 - ea[8:0] : 9'd0);
            UNPACK: begin
                // Nonzero finite mantissas have a bit in positions 10..62.
                // A square root never needs to normalize operand b.
                legal = !a[63] && (|a[62:10]) &&
                        (sqrt_op || (!b[63] && (|b[62:10])));
                rank = 195 + left_a + (sqrt_op ? 9'd0 : left_b);
            end
            COUNT, SHIFT: begin
                legal = count <= 64;
                rank = 2 + steps;
            end
            PRODUCT, QUOTIENT, ROOT, DIV: begin
                legal = count >= 1 && count <= 64;
                rank = 130 + steps;
            end
            NEG_A, NEG_B, PRE_DIV: begin
                legal = count == 32 || count == 64;
                rank = state == NEG_A ? 197 : state == NEG_B ? 196 : 195;
            end
            default: begin legal = 0; rank = 0; end
        endcase
    end

    reg history = 0;
    reg was_reset, was_legal, was_start;
    reg [7:0] was_op;
    reg [4:0] was_state;
    reg [8:0] was_rank;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_legal <= legal;
        was_start <= start;
        was_op <= op;
        was_state <= state;
        was_rank <= rank;
    end

    // The reset case establishes the base. The remaining cases are the
    // inductive step for an arbitrary legal state, with no operand limits.
    always @* if (history) begin
        if (was_reset) assert(state == IDLE && !done);
        else if (was_legal && was_op == op && op >= 8'h45 && op <= 8'hbf) begin
            assert(legal && rank <= 299);
            if (was_state == IDLE) begin
                assert(!done && ((state != IDLE) == was_start));
            end else if (was_state == FINISH) begin
                assert(done && state == IDLE);
            end else begin
                assert(!done && state != IDLE && rank < was_rank);
            end
            if (state != IDLE) assert(rank != 0);
        end
    end
endmodule
