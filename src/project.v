// SPDX-License-Identifier: Apache-2.0
// Wasm 1.0 execution engine. See docs/bus.md for the validated module ABI.
`default_nettype none
module tt_um_wasm1_sable(
    input  wire [7:0] ui_in,
    output wire [7:0] uo_out,
    input  wire [7:0] uio_in,
    output wire [7:0] uio_out,
    output wire [7:0] uio_oe,
    input  wire ena,
    input  wire clk,
    input  wire rst_n
);
    // Tagged external store. Addresses are byte offsets for MEM and CODE,
    // record indices elsewhere. No external arithmetic or opcode emulation.
    localparam [3:0] BOOT=0, CODE=1, VALUES=2, CONTROL=3, MEM=4,
        GLOBALS=5, FUNCS=6, TYPES=7, TABLE=8, BLOCKS=9, HOST=10;

    localparam [6:0]
        INIT=0, ENTRY=1, LIMITS=2, FETCH=3, DECODE=4, DISPATCH=5,
        HEAD=6, ADDRESS=7, PAYLOAD=8, PAD=9, HALT=10,
        LEB=11, BYTE_IN=12, EXTEND=13, RESERVED=14,
        OPERAND_R=15, OPERAND_L=16, ISSUE=17, EXECUTE=18, PUSH=19,
        SELECT_COND=20, SELECT_R=21, SELECT_L=22, SET=23,
        LOAD_ADDR=24, STORE_DATA=25, ACCESS=26, LOAD=27, GROW=28,
        GROWN=29, BLOCK_TYPE=30, IF_COND=31, TARGETS=32, BR_IF=33,
        BRANCH=34, LABEL=35, ELSE_LABEL=36, SWITCH=37, PICK=38,
        CASE_INDEX=39, INDIRECT=40, LOOKUP=41, CHECK_TYPE=42,
        CALL=43, DESCRIPTOR=44, ENTER=45, CLEAR=46, IMPORT=47,
        IMPORT_VALUE=48, RETURN=49, RESTORE=50, REFRESH=51, TABLE_SIZE=52;
    reg [6:0] state, resume, leb_return;
    reg [7:0] trap_code;
    reg [7:0] op;
    reg [31:0] pc;
    // A decoded index, function ID, br_table selector and zero-fill count
    // are never live simultaneously. They share this temporary register.
    reg [31:0] aux;
    wire [31:0] index = aux;
    wire [31:0] function_id = aux;
    reg [16:0] pages, max_pages;
    reg [15:0] sp, fp;
    reg [14:0] cp, bp;
    reg [63:0] y;
    wire [31:0] table_size = y[63:32];
    reg condition, arity;

    // Single outstanding transaction. Read bytes enter the most significant
    // end of data. PAD right-aligns narrow transfers without a barrel shifter.
    reg [7:0] header;
    reg [31:0] address;
    reg [63:0] data;
    reg [2:0] step;
    wire valid = state == HEAD || state == ADDRESS || state == PAYLOAD;
    wire reading = state == PAYLOAD && !header[7];
    wire halted = state == HALT;
    assign uio_oe = 8'hfc;
    assign uio_out = {state == HEAD && header[3:0] == CODE && resume == DECODE,
                      halted && |trap_code, halted, reading, state == HEAD, valid, 2'b0};
    assign uo_out = halted ? trap_code :
                    state == HEAD ? header :
                    state == ADDRESS ? address[7:0] :
                    state == PAYLOAD && header[7] ? data[7:0] : 8'b0;

    task automatic stop_core(input [7:0] reason);
        begin trap_code <= reason; state <= HALT; end
    endtask
    task automatic transfer(input wr, input [3:0] space, input [31:0] addr,
                            input [2:0] last, input [63:0] value, input [6:0] next_state);
        begin
            header <= {wr,last,space};
            address <= addr;
            if (wr) data <= value;
            resume <= next_state;
            state <= HEAD;
        end
    endtask
    task automatic read_byte(input [6:0] next_state);
        begin
            transfer(0,CODE,pc,0,0,next_state);
            pc <= pc + 1'b1;
        end
    endtask
    task automatic push(input [63:0] value);
        begin
            if (&sp) stop_core(8'd9);
            else begin
                transfer(1,VALUES,{16'b0,sp},7,value,FETCH);
                sp <= sp + 1'b1;
            end
        end
    endtask
    wire [15:0] tos = sp - 1'b1;
    task automatic pop(input [6:0] next_state);
        begin
            if (sp == 0) stop_core(8'd9);
            else begin
                transfer(0,VALUES,{16'b0,tos},7,0,next_state);
                sp <= tos;
            end
        end
    endtask

    // Right-shift a ten-group LEB register. Only the low 64 bits survive.
    // A second operand is never needed while decoding an immediate.
    reg [5:0] high_group;
    wire [69:7] groups = {high_group,y[63:7]};
    reg [3:0] group_count;
    wire signed_leb = op == 8'h41 || op == 8'h42;
    task automatic leb_start(input [6:0] next_state);
        begin
            group_count <= 0;
            leb_return <= next_state;
            state <= LEB;
        end
    endtask

    wire [63:0] result;
    wire complete;
    wire [1:0] fault;
    // The last pop already holds the left operand in the bus register.
    // No transfer starts until numeric writeback, so both inputs stay stable.
    wasm_numeric numeric(clk,!rst_n,state == ISSUE,op,data,y,result,complete,fault);
    wire unary = op == 8'h45 || op == 8'h50 ||
                 (op >= 8'h67 && op <= 8'h69) || (op >= 8'h79 && op <= 8'h7b) ||
                 (op >= 8'h8b && op <= 8'h91) || (op >= 8'h99 && op <= 8'h9f) ||
                 op >= 8'ha7;
    wire [7:0] byte_in = data[7:0];
    wire is_store = op >= 8'h36;
    reg [2:0] last_byte;
    always @* begin
        case (op)
            8'h2c,8'h2d,8'h30,8'h31,8'h3a,8'h3c: last_byte = 0;
            8'h2e,8'h2f,8'h32,8'h33,8'h3b,8'h3d: last_byte = 1;
            8'h28,8'h2a,8'h34,8'h35,8'h36,8'h38,8'h3e: last_byte = 3;
            default: last_byte = 7;
        endcase
    end
    // Check the last byte in 33 bits *before* issuing even a partial store.
    wire [31:0] addend = state == GROW ? {15'b0,pages} : index;
    wire [32:0] effective = {1'b0,data[31:0]} + {1'b0,addend};
    wire [32:0] last_address = effective + {30'b0,last_byte};
    wire [32:0] new_pages = effective;
    wire [15:0] local_slot = fp + index[15:0];
    wire [14:0] target_slot = cp - 1'b1 - index[14:0];
    wire [15:0] nargs = data[47:32];
    wire [15:0] new_fp = cp == 0 ? 16'd0 : sp - nargs;
    wire [31:0] block_pc = pc - 2;
    wire [31:0] branch_pc = op == 3 ? pc : data[31:0];
    wire [63:0] label_record = {14'b0,arity && op != 3,op == 3,sp,branch_pc};
    wire [63:0] frame_record = {bp,data[63],fp,pc};

    always @(posedge clk) begin
        if (!rst_n) begin
            state <= INIT;
            trap_code <= 0;
            sp <= 0; fp <= 0; cp <= 0; bp <= 0; pc <= 0;
            op <= 0;
            // Give every flop a defined value. Optimized counter feedback
            // can otherwise propagate gate-level Xs through the bus FSM.
            step <= 0; address <= 0; data <= 0; header <= 0;
            resume <= INIT; leb_return <= INIT;
            high_group <= 0; group_count <= 0;
            aux <= 0;
            pages <= 0; max_pages <= 0;
            y <= 0; condition <= 0; arity <= 0;
        end else if (valid) begin
            if (uio_in[0]) begin
                if (uio_in[1]) stop_core(8'd10);
                else case (state)
                    HEAD: begin state <= ADDRESS; step <= 0; end
                    ADDRESS: begin
                        address <= address >> 8;
                        step <= step + 1'b1;
                        if (step == 3) begin state <= PAYLOAD; step <= 0; end
                    end
                    default: begin
                        data <= {reading ? ui_in : 8'b0,data[63:8]};
                        step <= step + 1'b1;
                        if (step == header[6:4])
                            state <= header[7] || step == 7 ? resume : PAD;
                    end
                endcase
            end
        end else case (state)
            PAD: begin
                data <= data >> 8;
                step <= step + 1'b1;
                if (step == 7) state <= resume;
            end
            INIT: transfer(0,BOOT,0,7,0,ENTRY);
            ENTRY: begin
                aux <= data[31:0];
                transfer(0,BOOT,1,7,0,LIMITS);
            end
            LIMITS,REFRESH: begin
                pages <= data[16:0];
                max_pages <= data[48:32];
                state <= state == LIMITS ? CALL : RETURN;
            end
            FETCH: begin
                if (cp == 0) stop_core(0);
                else read_byte(DECODE);
            end
            DECODE: begin
                op <= byte_in;
                case (byte_in)
                    8'h00: stop_core(1);
                    8'h01: state <= FETCH;
                    8'h02,8'h03,8'h04: read_byte(BLOCK_TYPE);
                    8'h05: begin
                        cp <= cp - 1'b1;
                        transfer(0,CONTROL,{17'b0,cp - 1'b1},7,0,ELSE_LABEL);
                    end
                    8'h0b: begin
                        if (cp == bp) state <= RETURN;
                        else begin cp <= cp - 1'b1; state <= FETCH; end
                    end
                    8'h0c,8'h0d,8'h0e,8'h10,8'h11,
                    8'h20,8'h21,8'h22,8'h23,8'h24,8'h41,8'h42: leb_start(DISPATCH);
                    8'h0f: state <= RETURN;
                    8'h1a: begin sp <= tos; state <= FETCH; end
                    8'h1b: pop(SELECT_COND);
                    8'h3f,8'h40: read_byte(RESERVED);
                    8'h43,8'h44: begin
                        transfer(0,CODE,pc,byte_in == 8'h43 ? 3 : 7,0,PUSH);
                        pc <= pc + (byte_in == 8'h43 ? 4 : 8);
                    end
                    default: begin
                        if (byte_in >= 8'h28 && byte_in <= 8'h3e) leb_start(DISPATCH);
                        else if (byte_in >= 8'h45 && byte_in <= 8'hbf) pop(OPERAND_R);
                        else stop_core(8);
                    end
                endcase
            end
            LEB: read_byte(BYTE_IN);
            BYTE_IN: begin
                {high_group,y} <= {data[6:0],groups[69:7]};
                group_count <= group_count + 1'b1;
                if (!data[7]) state <= EXTEND;
                else if (group_count == (op == 8'h42 ? 9 : 4)) stop_core(8);
                else state <= LEB;
            end
            EXTEND: begin
                if (group_count == 10) begin
                    if (leb_return != CASE_INDEX) aux <= y[31:0];
                    state <= leb_return;
                end
                else begin
                    {high_group,y} <= {{7{signed_leb && groups[69]}},groups[69:7]};
                    group_count <= group_count + 1'b1;
                end
            end
            DISPATCH: case (op)
                8'h0c: state <= BRANCH;
                8'h0d: pop(BR_IF);
                8'h0e: pop(SWITCH);
                8'h10: state <= CALL;
                8'h11: read_byte(RESERVED);
                8'h20: transfer(0,VALUES,{16'b0,local_slot},7,0,PUSH);
                8'h21,8'h22,8'h24: pop(SET);
                8'h23: transfer(0,GLOBALS,index,7,0,PUSH);
                8'h41: push({32'b0,index});
                8'h42: push(y);
                default: leb_start(LOAD_ADDR); // alignment hint consumed, read offset
            endcase
            RESERVED: begin
                if (byte_in != 0) stop_core(8);
                else if (op == 8'h11) transfer(0,BOOT,0,7,0,TABLE_SIZE);
                else if (op == 8'h3f) push({47'b0,pages});
                else pop(GROW);
            end
            OPERAND_R: begin
                y <= data;
                if (unary) state <= ISSUE;
                else pop(OPERAND_L);
            end
            OPERAND_L: state <= ISSUE;
            ISSUE: state <= EXECUTE;
            EXECUTE: if (complete) begin
                if (fault != 0) stop_core(8'd1 + {6'b0,fault});
                else push(result);
            end
            PUSH: push(data);
            SET: begin
                if (op == 8'h22) sp <= sp + 1'b1;
                if (op == 8'h24) transfer(1,GLOBALS,index,7,data,FETCH);
                else transfer(1,VALUES,{16'b0,local_slot},7,data,FETCH);
            end
            SELECT_COND: begin condition <= |data[31:0]; pop(SELECT_R); end
            SELECT_R: begin y <= data; pop(SELECT_L); end
            SELECT_L: push(condition ? data : y);

            LOAD_ADDR: pop(is_store ? STORE_DATA : ACCESS);
            STORE_DATA: begin y <= data; pop(ACCESS); end
            ACCESS: begin
                if (effective[32] || last_address[32] || last_address[32:16] >= pages)
                    stop_core(5);
                else transfer(is_store,MEM,effective[31:0],last_byte,y,is_store ? FETCH : LOAD);
            end
            LOAD: case (op)
                8'h2c: push({32'b0,{24{data[7]}},data[7:0]});
                8'h2e: push({32'b0,{16{data[15]}},data[15:0]});
                8'h30: push({{56{data[7]}},data[7:0]});
                8'h32: push({{48{data[15]}},data[15:0]});
                8'h34: push({{32{data[31]}},data[31:0]});
                default: push(data);
            endcase
            GROW: begin
                if (new_pages > 33'd65536 || new_pages > {16'b0,max_pages}) push(64'hffffffff);
                else begin
                    y <= {47'b0,pages};
                    pages <= new_pages[16:0];
                    transfer(1,BOOT,1,3,{31'b0,new_pages},GROWN);
                end
            end
            GROWN: push(y);

            // Static byte offsets for end/else are linked by the loader. Label
            // depths, operand heights and result unwinding are resolved here.
            BLOCK_TYPE: begin
                if (byte_in != 8'h40 && (byte_in < 8'h7c || byte_in > 8'h7f))
                    stop_core(8);
                else begin
                    arity <= byte_in != 8'h40;
                    if (op == 4) pop(IF_COND);
                    else transfer(0,BLOCKS,block_pc,7,0,TARGETS);
                end
            end
            IF_COND: begin
                condition <= |data[31:0];
                transfer(0,BLOCKS,block_pc,7,0,TARGETS);
            end
            TARGETS: begin
                if (&cp) stop_core(9);
                else begin
                    if (op == 4 && !condition) pc <= data[63:32];
                    transfer(1,CONTROL,{17'b0,cp},7,label_record,FETCH);
                    cp <= cp + 1'b1;
                end
            end
            ELSE_LABEL: begin pc <= data[31:0]; state <= FETCH; end
            BR_IF: state <= |data[31:0] ? BRANCH : FETCH;
            SWITCH: begin
                aux <= data[31:0] < index ? data[31:0] : index;
                state <= PICK;
            end
            PICK: leb_start(CASE_INDEX);
            CASE_INDEX: begin
                if (aux == 0) begin aux <= y[31:0]; state <= BRANCH; end
                else begin aux <= aux - 1'b1; state <= PICK; end
            end
            BRANCH: begin
                if (index == {17'b0,cp - bp}) state <= RETURN;
                else if (index > {17'b0,cp - bp}) stop_core(8);
                else begin
                    cp <= target_slot;
                    transfer(0,CONTROL,{17'b0,target_slot},7,0,LABEL);
                end
            end
            LABEL: begin
                pc <= data[31:0];
                sp <= data[47:32];
                if (data[48]) cp <= cp + 1'b1; // loop label stays live
                if (data[49]) transfer(0,VALUES,{16'b0,tos},7,0,PUSH);
                else state <= FETCH;
            end

            // A host function may have grown the table since entry. Keep
            // the live length in y only until we fetch the selected record.
            TABLE_SIZE: begin y <= data; pop(INDIRECT); end
            INDIRECT: begin
                if (data[31:0] >= table_size) stop_core(6);
                else transfer(0,TABLE,data[31:0],7,0,LOOKUP);
            end
            LOOKUP: begin
                if (&data[31:0]) stop_core(6);
                else begin
                    aux <= data[31:0];
                    y <= data;
                    transfer(0,TYPES,index,3,0,CHECK_TYPE);
                end
            end
            CHECK_TYPE: begin
                if (y[63:32] != data[31:0]) stop_core(7);
                else state <= CALL;
            end
            CALL: transfer(0,FUNCS,function_id,7,0,DESCRIPTOR);
            DESCRIPTOR: begin
                if (&cp || (cp != 0 && nargs > sp)) stop_core(9);
                else begin
                    transfer(1,CONTROL,{17'b0,cp},7,frame_record,ENTER);
                    fp <= new_fp;
                    if (cp == 0) sp <= nargs;
                    cp <= cp + 1'b1;
                    bp <= cp + 1'b1;
                    pc <= data[31:0];
                    if (data[31:0] != 0) aux <= {17'b0,data[62:48]};
                end
            end
            ENTER: begin
                if (pc == 0) transfer(1,HOST,function_id,7,{32'b0,sp,fp},IMPORT);
                else state <= CLEAR;
            end
            CLEAR: begin
                if (aux == 0) state <= FETCH;
                else if (&sp) stop_core(9);
                else begin
                    transfer(1,VALUES,{16'b0,sp},7,0,CLEAR);
                    sp <= sp + 1'b1;
                    aux <= aux - 1'b1;
                end
            end
            IMPORT: transfer(0,HOST,function_id,7,0,IMPORT_VALUE);
            IMPORT_VALUE: begin
                sp <= fp;
                y <= data;
                transfer(0,BOOT,1,7,0,REFRESH);
            end
            RETURN: begin
                cp <= bp - 1'b1;
                transfer(0,CONTROL,{17'b0,bp - 1'b1},7,0,RESTORE);
            end
            RESTORE: begin
                pc <= data[31:0];
                sp <= fp;
                fp <= data[47:32];
                bp <= data[63:49];
                if (!data[48]) state <= FETCH;
                else if (pc == 0) push(y);
                else transfer(0,VALUES,{16'b0,tos},7,0,PUSH);
            end
            HALT: state <= HALT;
            default: stop_core(8);
        endcase
    end
    wire _unused = &{1'b0,ena,uio_in[7:2],last_address[15:0]};

`ifdef SABLE_FORMAL
    // Check instruction decisions over arbitrary consecutive states.
    // Use the mathematical end-exclusive address, wide enough for
    // 0xffffffff + 0xffffffff + 8, independent of the hardware's page test.
    reg f_valid = 0;
    reg [6:0] f_state;
    reg [7:0] f_op;
    reg [31:0] f_index;
    reg [63:0] f_data, f_y;
    reg [16:0] f_pages, f_max;
    reg f_full, f_empty, f_complete;
    always @(posedge clk) begin
        f_valid <= rst_n;
        f_state <= state; f_op <= op; f_index <= index;
        f_data <= data; f_y <= y; f_complete <= complete;
        f_pages <= pages; f_max <= max_pages;
        f_full <= &sp; f_empty <= sp == 0;
    end

    reg [3:0] f_size;
    always @* begin
        case (f_op)
            8'h29,8'h2b,8'h37,8'h39: f_size = 8;
            8'h28,8'h2a,8'h34,8'h35,8'h36,8'h38,8'h3e: f_size = 4;
            8'h2e,8'h2f,8'h32,8'h33,8'h3b,8'h3d: f_size = 2;
            default: f_size = 1;
        endcase
    end
    wire [33:0] f_start = {2'b0,f_data[31:0]} + {2'b0,f_index};
    wire [33:0] f_end = f_start + {30'b0,f_size};
    wire [32:0] f_grown = {16'b0,f_pages} + {1'b0,f_data[31:0]};
    always @* if (f_valid) begin
        if (f_state == ACCESS && f_op >= 8'h28 && f_op <= 8'h3e) begin
            if (f_end > 34'h100000000 || f_end > {1'b0,f_pages,16'b0}) begin
                assert(halted && trap_code == 5 && !valid);
            end else begin
                assert(state == HEAD && header[3:0] == MEM);
                assert(address == f_start[31:0]);
                assert({1'b0,header[6:4]} + 1'b1 == f_size);
                assert(header[7] == (f_op >= 8'h36));
                if (header[7]) assert(data == f_y);
            end
        end
        if (f_state == GROW) begin
            if (f_grown > 33'd65536 || f_grown > {16'b0,f_max}) begin
                assert(pages == f_pages);
                if (f_full) assert(halted && trap_code == 9);
                else assert(state == HEAD && header == 8'hf2 && data == 64'hffffffff);
            end else begin
                assert(state == HEAD && header == 8'hb0 && address == 1);
                assert(data == {31'b0,f_grown} && pages == f_grown[16:0]);
                assert(y == {47'b0,f_pages});
            end
        end
        if (f_state == RESERVED && f_op == 8'h11 && f_data[7:0] == 0) begin
            assert(state == HEAD && header == 8'h70 && address == 0);
            assert(resume == TABLE_SIZE && index == f_index);
        end
        if (f_state == TABLE_SIZE && !f_empty) begin
            assert(state == HEAD && header == 8'h72 && resume == INDIRECT);
            assert(table_size == f_data[63:32] && index == f_index);
        end
        if (f_state == INDIRECT) begin
            if (f_data[31:0] >= f_y[63:32]) assert(halted && trap_code == 6);
            else assert(state == HEAD && header == 8'h78 && address == f_data[31:0]);
        end
        if (f_state == LOOKUP) begin
            if (&f_data[31:0]) assert(halted && trap_code == 6);
            else assert(state == HEAD && header == 8'h37 && address == f_index);
        end
        if (f_state == CHECK_TYPE) begin
            if (f_y[63:32] != f_data[31:0]) assert(halted && trap_code == 7);
            else assert(state == CALL);
        end
        if (f_state == EXECUTE && !f_complete) begin
            assert(state == EXECUTE && op == f_op);
            assert(data == f_data && y == f_y);
        end
    end
`endif
endmodule
