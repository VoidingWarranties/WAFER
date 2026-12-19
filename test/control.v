// SPDX-License-Identifier: Apache-2.0
// Frame and label transitions from arbitrary stacks. Use widened indices
// in the reference so a wrapped machine index cannot hide an overflow.
`default_nettype none
module control(input wire clk, reset_n, input wire [7:0] rx, ctl);
    wire [7:0] tx,flags,op,header;
    wire [6:0] state,resume;
    wire [31:0] pc,address,aux;
    wire [63:0] data,y;
    wire [15:0] sp,fp;
    wire [14:0] cp,bp;
    wire condition,arity;
    tt_um_wasm1_sable dut(.clk(clk),.rst_n(reset_n),.ena(1'b1),.ui_in(rx),
        .uio_in(ctl),.uo_out(tx),.uio_out(flags),.state(state),.resume(resume),
        .address(address),.pc(pc),.header(header),.op(op),.data(data),.aux(aux),
        .y(y),.condition(condition),.arity(arity),.sp(sp),.fp(fp),.cp(cp),.bp(bp));

    localparam FETCH=3, HEAD=6, PUSH=19, TARGETS=32, BR_IF=33, BRANCH=34,
               LABEL=35, ELSE_LABEL=36, SWITCH=37, PICK=38, CASE_INDEX=39,
               CALL=43, DESCRIPTOR=44, ENTER=45, CLEAR=46, IMPORT=47,
               IMPORT_VALUE=48, RETURN=49, RESTORE=50, REFRESH=51;
    wire wr_frame = state == HEAD && header == 8'hf3;
    wire rd_frame = state == HEAD && header == 8'h73;
    wire rd_value = state == HEAD && header == 8'h72;
    wire wr_value = state == HEAD && header == 8'hf2;
    wire overflow = flags[6] && tx == 9;
    reg history = 0;
    reg was_reset,cond,ret;
    reg [6:0] prev;
    reg [7:0] instr;
    reg [31:0] next_pc,index;
    reg [63:0] word,saved;
    reg [16:0] values,base;
    reg [15:0] records,boundary;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= !reset_n;
        prev <= state;
        instr <= op;
        cond <= condition;
        ret <= arity;
        next_pc <= pc;
        index <= aux;
        word <= data;
        saved <= y;
        values <= sp;
        base <= fp;
        records <= cp;
        boundary <= bp;
    end
    wire [31:0] depth = records - boundary;
    wire [16:0] args = word[47:32];
    wire [16:0] frame_top = records ? values : args;
    wire [15:0] new_depth = records + 1'b1;

    always @* if (history && !was_reset) begin
        if (prev == FETCH && !records) assert(flags[5] && !flags[6] && tx == 0);
        if (prev == TARGETS) begin
            if (new_depth >= 32768) assert(overflow);
            else begin
                assert(wr_frame && address == records && resume == FETCH);
                assert(cp == new_depth && sp == values && bp == boundary);
                assert(pc == ((instr == 4 && !cond) ? word[63:32] : next_pc));
                assert(data[47:32] == values && data[63:50] == 0);
                if (instr == 3) assert(data[49:48] == 1 && data[31:0] == next_pc);
                else assert(data[49] == ret && !data[48] && data[31:0] == word[31:0]);
            end
        end
        if (prev == BR_IF) assert(state == (word[31:0] ? BRANCH : FETCH));
        if (prev == SWITCH) begin
            assert(state == PICK);
            assert(aux == (word[31:0] > index ? index : word[31:0]));
        end
        if (prev == CASE_INDEX) begin
            if (!index) assert(state == BRANCH && aux == saved[31:0]);
            else assert(state == PICK && aux == index-1);
        end
        if (prev == BRANCH && records >= boundary) begin
            if (index > depth) assert(flags[6] && tx == 8);
            else if (index == depth) assert(state == RETURN);
            else begin
                assert(rd_frame && resume == LABEL && address == cp);
                assert(cp >= boundary && cp + index + 1 == records);
            end
        end
        if (prev == LABEL && records < 32767) begin
            assert(pc == word[31:0] && sp == word[47:32] && cp == records + word[48]);
            if (word[49] && values) assert(rd_value && address+1 == values && resume == PUSH);
            if (!word[49]) assert(state == FETCH);
        end
        if (prev == ELSE_LABEL) assert(pc == word[31:0] && state == FETCH);
        if (prev == CALL) assert(state == HEAD && header == 8'h76 && address == index && resume == DESCRIPTOR);
        if (prev == DESCRIPTOR) begin
            if (new_depth >= 32768 || args > frame_top) assert(overflow);
            else begin
                assert(wr_frame && address == records && resume == ENTER);
                assert(data[31:0] == next_pc && data[47:32] == base);
                assert(data[48] == word[63] && data[63:49] == boundary);
                assert(pc == word[31:0] && cp == new_depth && bp == new_depth);
                assert(sp == frame_top && fp + args == frame_top);
                assert(aux == (word[31:0] ? {17'b0,word[62:48]} : index));
            end
        end
        if (prev == ENTER) begin
            if (next_pc) assert(state == CLEAR);
            else begin
                assert(state == HEAD && header == 8'hfa && address == index && resume == IMPORT);
                assert(data[63:32] == 0 && data[31:16] == values && data[15:0] == base);
            end
        end
        if (prev == CLEAR) begin
            if (!index) assert(state == FETCH);
            else if (values == 65535) assert(overflow);
            else begin
                assert(wr_value && address == values && data == 0 && resume == CLEAR);
                assert(sp == values+1 && aux == index-1);
            end
        end
        if (prev == IMPORT) assert(state == HEAD && header == 8'h7a && address == index && resume == IMPORT_VALUE);
        if (prev == IMPORT_VALUE) begin
            assert(state == HEAD && header == 8'h70 && address == 1 && resume == REFRESH);
            assert(y == word && sp == base);
        end
        if (prev == RETURN && boundary) begin
            assert(rd_frame && resume == RESTORE && address == cp && cp+1 == boundary);
            assert(sp == values && fp == base);
        end
        if (prev == RESTORE) begin
            assert(bp == word[63:49] && fp == word[47:32] && pc == word[31:0]);
            if (!word[48]) assert(sp == base && state == FETCH);
            else if (next_pc && values) begin
                assert(sp == base && rd_value && address+1 == values && resume == PUSH);
            end else if (!next_pc && values == base) begin
                if (values == 65535) assert(overflow);
                else assert(wr_value && address == base && data == saved && sp == base+1 && resume == FETCH);
            end
        end
    end
endmodule
