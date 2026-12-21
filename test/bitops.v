// SPDX-License-Identifier: Apache-2.0
// Inductive result and progress proof for Wasm integer bit operations.
// The 16 target instructions are clz, ctz, popcnt, shl, shr_s, shr_u,
// rotl and rotr, each in i32 and i64. Results must be zero-extended.
`default_nettype none
module bitops(input wire clk, reset, start, input wire [63:0] x,y);
    (* anyconst *) reg [7:0] op;
    wire [4:0] state;
    wire [63:0] a, result;
    wire [6:0] count, hits;
    wire [1:0] fault;
    wire done;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .num_state(state),.num_a(a),.num_count(count),.num_hits(hits),
                     .result(result),.done(done),.fault(fault));

    localparam IDLE=0, FINISH=15, COUNT=17, SHIFT=18;
    wire count_op = (op >= 8'h67 && op <= 8'h69) || (op >= 8'h79 && op <= 8'h7b);
    wire shift_op = (op >= 8'h74 && op <= 8'h78) || (op >= 8'h86 && op <= 8'h8a);
    wire wide = op >= 8'h79;
    wire [6:0] width = wide ? 64 : 32;
    wire [63:0] mask = wide ? 64'hffffffffffffffff : 64'hffffffff;
    wire [63:0] word = a & mask;
    wire signed [63:0] signed_word = wide ? a : {{32{a[31]}},a[31:0]};
    wire [63:0] arithmetic = signed_word >>> count;

    // Reversing bits turns a leading-zero count into a trailing-zero
    // count. Ignore all positions outside the unprocessed part of a.
    wire [63:0] reversed;
    genvar k;
    generate for (k=0; k<64; k=k+1) begin: reverse
        assign reversed[k] = a[63-k];
    end endgenerate
    wire leading = op == 8'h67 || op == 8'h79;
    wire [63:0] ordered = leading ? (wide ? reversed : reversed >> 32) : word;
    wire [63:0] pending = ordered & ((64'd1 << count) - 1'b1);
    reg [6:0] population, zeros;
    integer i;
    always @* begin
        population = 0;
        zeros = count;
        for (i = 63; i >= 0; i = i-1) begin
            population = population + pending[i];
            if (pending[i]) zeros = i[6:0];
        end
    end

    // Evaluate the entire remaining operation combinationally. One
    // iteration must leave this value unchanged or deliver it as result.
    reg [63:0] answer;
    always @* case (op)
        8'h69,8'h7b: answer = {57'b0,hits + population};
        8'h74,8'h86: answer = (word << count) & mask;
        8'h75,8'h87: answer = arithmetic & mask;
        8'h76,8'h88: answer = word >> count;
        8'h77,8'h89: answer = ((word << count) | (word >> (width-count))) & mask;
        8'h78,8'h8a: answer = ((word >> count) | (word << (width-count))) & mask;
        default: answer = {57'b0,hits + zeros};
    endcase

    wire active = count_op ? state == COUNT : state == SHIFT;
    wire legal = !fault && (count_op ? count <= width && hits <= width-count : count < width);
    reg history = 0;
    reg was_reset, was_start, was_active;
    reg [4:0] was_state;
    reg [6:0] was_count;
    reg [1:0] was_fault;
    reg [63:0] was_answer, was_result, initial_word;
    reg [6:0] amount;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_start <= start;
        was_active <= active && legal;
        was_state <= state;
        was_count <= count;
        was_fault <= fault;
        was_result <= result;
        was_answer <= answer;
        initial_word <= x & mask;
        amount <= wide ? {1'b0,y[5:0]} : {2'b0,y[4:0]};
    end

    always @* if (history && (count_op || shift_op) && !was_reset) begin
        if (was_state == IDLE && was_start) begin
            assert(active && legal && !done);
            assert(word == initial_word);
            if (count_op) assert(count == width && hits == 0);
            else assert(count == amount);
        end
        if (was_active) begin
            assert(!done && !fault);
            if (state == FINISH) assert(result == was_answer);
            else begin
                assert(active && legal && count < was_count);
                assert(answer == was_answer);
            end
        end
        if (was_state == FINISH) begin
            assert(state == IDLE && done && result == was_result && fault == was_fault);
        end
    end
endmodule
