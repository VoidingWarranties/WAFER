// SPDX-License-Identifier: Apache-2.0
// Check the finite loop of f32/f64.ceil, floor, trunc and nearest.
// The inputs to this loop have unbiased exponent less than 23 or 52.
// The reference counts integer units and compares to the exact midpoint.
`default_nettype none
module integral(input wire clk, reset, start);
    (* anyconst *) reg [7:0] op;
    (* anyconst *) reg [63:0] x,y;
    wire [4:0] state;
    wire [63:0] a;
    wire signed [12:0] ea;
    wire sign,done;
    wire [1:0] fault;
    wasm_numeric dut(.clk(clk),.reset(reset),.start(start),.op(op),.x(x),.y(y),
                     .num_state(state),.num_a(a),.num_ea(ea),.num_sign(sign),
                     .done(done),.fault(fault));

    localparam NORMAL=8, INTEGRAL=12;
    wire applies = (op >= 8'h8d && op <= 8'h90) || (op >= 8'h9b && op <= 8'h9e);
    wire ceil_op = op == 8'h8d || op == 8'h9b;
    wire floor_op = op == 8'h8e || op == 8'h9c;
    wire nearest = op == 8'h90 || op == 8'h9e;
    wire valid = state == INTEGRAL && !fault && !a[63] && ea <= 60;

    wire [13:0] shift = 14'sd62 - $signed(ea);
    wire [63:0] units = a >> shift;
    wire [63:0] remainder = a - (units << shift);
    wire [63:0] midpoint = 64'b1 << (shift - 1'b1);
    wire round_up = shift <= 64 && (remainder > midpoint ||
                                    (remainder == midpoint && units[0]));
    wire up = nearest ? round_up : (sign ? floor_op : ceil_op) && remainder != 0;
    wire [63:0] answer = units + up;

    reg history = 0;
    reg was_reset,was_valid,was_sign;
    reg [63:0] was_answer;
    reg signed [12:0] e;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= reset;
        was_valid <= valid;
        was_answer <= answer;
        was_sign <= sign;
        e <= ea;
    end

    always @* if (history && !was_reset && applies && was_valid) begin
        assert(!done && !fault && sign == was_sign);
        if (state == NORMAL) assert(ea == 60 && a == (was_answer << 2));
        else assert(valid && answer == was_answer && ea > e);
    end
endmodule
