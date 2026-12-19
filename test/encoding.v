// SPDX-License-Identifier: Apache-2.0
// W3C Wasm 1.0 opcode space and serial immediates. The loader validates
// unused high bits and types. Here we check the actual chip decisions.
`default_nettype none
module encoding(input wire clk, reset_n, input wire [7:0] rx, ctl);
    wire [7:0] tx,flags,op,header;
    wire [6:0] state,resume,leb_return;
    wire [31:0] pc,address,aux;
    wire [63:0] data,y;
    wire [5:0] high_group;
    wire [3:0] group_count;
    tt_um_wasm1_sable dut(.clk(clk),.rst_n(reset_n),.ena(1'b1),.ui_in(rx),
        .uio_in(ctl),.uo_out(tx),.uio_out(flags),.state(state),.resume(resume),
        .address(address),.pc(pc),.header(header),.op(op),.data(data),.aux(aux),
        .y(y),.group_count(group_count),.high_group(high_group),.leb_return(leb_return));

    localparam FETCH=3, DECODE=4, DISPATCH=5, HEAD=6, LEB=11, BYTE_IN=12,
               EXTEND=13, RESERVED=14, BLOCK_TYPE=30, PICK=38, CASE_INDEX=39;
    wire rejected = flags[6] && tx == 8;
    // Set bits are precisely the 172 assigned bytes in the recommendation.
    localparam [255:0] ASSIGNED = {
        64'h0000000000000000, 64'hffffffffffffffff,
        64'hffffffffffffffff, 64'hffffff1f0c03f83f
    };

    // Interpret the most recently shifted k chunks as a little-endian
    // sequence in the *low* bits. Extension must preserve its signed value.
    wire [6:0] bits = group_count * 7;
    wire [69:0] prefix = {high_group,y} >> (7'd70 - bits);
    wire [69:0] append = prefix | ({63'b0,data[6:0]} << bits);
    wire signed_op = op == 8'h41 || op == 8'h42;
    wire negative = signed_op && prefix[bits-1'b1];
    wire [69:0] value = negative ? prefix | ({70{1'b1}} << bits) : prefix;

    reg history = 0;
    reg was_reset;
    reg [6:0] prev,dest;
    reg [7:0] byte_in,instruction;
    reg [31:0] pointer,index;
    reg [3:0] k;
    reg [69:0] with_byte,decoded;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= !reset_n;
        prev <= state;
        byte_in <= data[7:0];
        pointer <= pc;
        index <= aux;
        instruction <= op;
        k <= group_count;
        with_byte <= append;
        decoded <= value;
        dest <= leb_return;
    end

    wire valid_type = byte_in == 8'h40 || byte_in == 8'h7f || byte_in == 8'h7e ||
                      byte_in == 8'h7d || byte_in == 8'h7c;
    wire [3:0] limit = instruction == 8'h42 ? 10 : 5;
    always @* begin
        if (group_count == 0) assert(prefix == 0);
        if (history && !was_reset) begin
            if (prev == DECODE) begin
                assert(op == byte_in && rejected == !ASSIGNED[byte_in]);
                if (byte_in == 0) assert(flags[6] && tx == 1);
                if (byte_in == 8'h43 || byte_in == 8'h44) begin
                    assert(state == HEAD && address == pointer);
                    assert(header == (byte_in == 8'h43 ? 8'h31 : 8'h71));
                    assert(pc == pointer + (byte_in == 8'h43 ? 32'd4 : 32'd8));
                end
            end
            if (prev == BLOCK_TYPE) assert(rejected == !valid_type);
            if (prev == RESERVED) assert(rejected == (byte_in != 0));
            if (prev == FETCH && state == HEAD)
                assert(header == 1 && address == pointer && resume == DECODE && flags[7]);
            if (prev == LEB) begin
                assert(state == HEAD && header == 1 && address == pointer);
                assert(resume == BYTE_IN && !flags[7] && pc == pointer+1'b1);
            end
            if (state == LEB && (prev == DECODE || prev == DISPATCH || prev == PICK))
                assert(group_count == 0);
            if (prev == BYTE_IN && k < limit) begin
                assert(op == instruction && leb_return == dest);
                if (byte_in[7] && k == limit-1) assert(rejected);
                else begin
                    assert(state == (byte_in[7] ? LEB : EXTEND));
                    assert(group_count == k+1 && prefix == with_byte);
                end
            end
            if (prev == EXTEND && k > 0 && k <= 10) begin
                if (k == 10) begin
                    assert(state == dest && y == decoded[63:0]);
                    assert(aux == (dest == CASE_INDEX ? index : decoded[31:0]));
                end else begin
                    assert(state == EXTEND && op == instruction && leb_return == dest);
                    assert(group_count == k+1 && value == decoded);
                end
            end
        end
    end
endmodule
