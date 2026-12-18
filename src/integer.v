// SPDX-License-Identifier: Apache-2.0
// Integer decode, divide faults, predicates and operations that do not
// need the shared arithmetic datapath in numeric.v.
`default_nettype none
module wasm_integer(
    input wire [7:0] op,
    input wire [63:0] x, y,
    input wire [64:0] total,
    output wire cmp, wide, negate_x, negate_y, negate_result,
    output wire [4:0] fncode,
    output wire [1:0] div_fault,
    output wire [63:0] lhs, rhs,
    output reg [63:0] direct,
    output reg predicate
);
    assign cmp = op < 8'h67;
    assign wide = cmp ? op >= 8'h50 : op >= 8'h79 &&
                  op != 8'ha7 && op != 8'had && op != 8'hbc && op != 8'hbe;
    assign lhs = wide ? x : {32'b0,x[31:0]};
    assign rhs = wide ? y : {32'b0,y[31:0]};
    wire sx = wide ? x[63] : x[31];
    wire sy = wide ? y[63] : y[31];
    wire [7:0] offset = op - (cmp ? (wide ? 8'h50 : 8'h45)
                                  : (wide ? 8'h79 : 8'h67));
    assign fncode = offset[4:0];
    assign negate_x = !fncode[0] && sx;
    assign negate_y = !fncode[0] && sy;
    assign negate_result = !fncode[0] && (fncode >= 8 ? sx : sx ^ sy);
    wire overflow = fncode == 6 &&
                    (wide ? (x == 64'h8000000000000000 && &y)
                          : (x[31:0] == 32'h80000000 && &y[31:0]));
    assign div_fault = rhs == 0 ? 2'd1 : overflow ? 2'd2 : 2'd0;

    // For the compare opcodes the shared adder computes lhs - rhs.
    wire eq = total[63:0] == 0;
    wire lt = !total[64];
    wire signed_lt = sx != sy ? sx : lt;
    always @* begin
        case (fncode)
            1: predicate = eq;
            2: predicate = !eq;
            3: predicate = signed_lt;
            4: predicate = lt;
            5: predicate = !eq && !signed_lt;
            6: predicate = !eq && !lt;
            7: predicate = eq || signed_lt;
            8: predicate = eq || lt;
            9: predicate = !signed_lt;
            default: predicate = !lt;
        endcase
        if (op >= 8'ha7)
            direct = op == 8'hac ? {{32{x[31]}},x[31:0]} : x;
        else if (cmp) direct = {63'b0,lhs == 0};
        else case (fncode)
            10: direct = x & y;
            11: direct = x | y;
            default: direct = x ^ y;
        endcase
    end
    wire _unused = &{1'b0,offset[7:5]};
endmodule
