// SPDX-License-Identifier: Apache-2.0
// Wasm integer unit. Inputs remain stable from start through done.
// Multiplication, division, shifts and bit counts reuse one-bit steps.
`default_nettype none
module wasm_integer (
    input wire clk, reset, start,
    input wire [7:0] op,
    input wire [63:0] x, y,
    output reg [63:0] result,
    output reg done,
    output reg [1:0] fault
);
    localparam IDLE=0, COUNT=1, SHIFT=2, MUL=3, DIV=4, SIGN=5, FINISH=6;
    reg [2:0] state;
    reg [6:0] count;
    reg [63:0] a, b, acc;

    wire cmp = op < 8'h67;
    wire wide = cmp ? op >= 8'h50 : op >= 8'h79;
    wire [63:0] lhs = wide ? x : {32'b0,x[31:0]};
    wire [63:0] rhs = wide ? y : {32'b0,y[31:0]};
    wire sx = wide ? x[63] : x[31];
    wire sy = wide ? y[63] : y[31];
    wire [7:0] offset = op - (cmp ? (wide ? 8'h50 : 8'h45)
                                  : (wide ? 8'h79 : 8'h67));
    wire [4:0] fncode = offset[4:0];
    wire [6:0] width_bits = wide ? 7'd64 : 7'd32;
    wire [6:0] distance = {1'b0,wide & y[5],y[4:0]};
    wire eq = lhs == rhs;
    wire lt = lhs < rhs;
    wire signed_lt = (sx != sy) ? sx : lt;
    reg predicate;
    always @* begin
        case (fncode)
            0: predicate = lhs == 0;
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
    end

    wire hi = wide ? a[63] : a[31];
    wire [64:0] difference = {acc,hi} - {1'b0,b};
    wire take = !difference[64];
    wire rem_op = fncode >= 8;
    wire negate = !fncode[0] && (rem_op ? sx : sx ^ sy);
    wire [63:0] magnitude = rem_op ? acc : a;
    wire left_dir = fncode == 13 || fncode == 16;
    wire fill = fncode == 14 ? hi : (fncode == 17 && a[0]);

    always @(posedge clk) begin
        done <= 0;
        if (reset) begin
            state <= IDLE;
            count <= 0; a <= 0; b <= 0; acc <= 0;
            result <= 0;
            fault <= 0;
        end else case (state)
            IDLE: if (start) begin
                fault <= 0;
                state <= FINISH;
                a <= lhs;
                b <= rhs;
                acc <= 0;
                count <= width_bits;
                if (op == 8'ha7 || op == 8'had || op == 8'hbc || op == 8'hbe)
                    result <= {32'b0,x[31:0]};
                else if (op == 8'hac)
                    result <= {{32{x[31]}},x[31:0]};
                else if (op == 8'hbd || op == 8'hbf)
                    result <= x;
                else if (cmp) result <= {63'b0,predicate};
                else case (fncode)
                    0,1,2: state <= COUNT;
                    3: result <= lhs + rhs;
                    4: result <= lhs - rhs;
                    5: state <= MUL;
                    6,7,8,9: begin
                        if (rhs == 0) fault <= 1;
                        else if (fncode == 6 && sx && sy &&
                            (wide ? (x == 64'h8000000000000000 && &y)
                                  : (x[31:0] == 32'h80000000 && &y[31:0])))
                            fault <= 2;
                        else begin
                            if (!fncode[0] && sx) a <= -lhs;
                            if (!fncode[0] && sy) b <= wide ? -rhs : {32'b0,-y[31:0]};
                            state <= DIV;
                        end
                    end
                    10: result <= lhs & rhs;
                    11: result <= lhs | rhs;
                    12: result <= lhs ^ rhs;
                    default: begin count <= distance; state <= SHIFT; end
                endcase
            end
            COUNT: begin
                if (count == 0 || (fncode == 0 && hi) || (fncode == 1 && a[0])) begin
                    result <= acc;
                    state <= FINISH;
                end else begin
                    count <= count - 1'b1;
                    a <= fncode == 0 ? a << 1 : a >> 1;
                    if (fncode != 2 || a[0]) acc <= acc + 1'b1;
                end
            end
            SHIFT: begin
                if (count == 0) begin
                    result <= a;
                    state <= FINISH;
                end else begin
                    count <= count - 1'b1;
                    if (left_dir) a <= {a[62:0],fncode == 16 && hi};
                    else a <= wide ? {fill,a[63:1]} : {32'b0,fill,a[31:1]};
                end
            end
            MUL: begin
                if (count == 0) begin
                    result <= acc;
                    state <= FINISH;
                end else begin
                    if (b[0]) acc <= acc + a;
                    a <= a << 1;
                    b <= b >> 1;
                    count <= count - 1'b1;
                end
            end
            DIV: begin
                // Restoring division, replacing consumed dividend bits by quotient.
                a <= {a[62:0],take};
                acc <= take ? difference[63:0] : {acc[62:0],hi};
                count <= count - 1'b1;
                if (count == 1) state <= SIGN;
            end
            SIGN: begin
                result <= negate ? -magnitude : magnitude;
                state <= FINISH;
            end
            default: begin
                if (!wide) result[63:32] <= 0;
                done <= 1;
                state <= IDLE;
            end
        endcase
    end
    wire _unused = &{1'b0,offset[7:5]};
endmodule
