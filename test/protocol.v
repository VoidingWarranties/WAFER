// SPDX-License-Identifier: Apache-2.0
// SAT checks over arbitrary pairs of adjacent clock samples. No assumptions
// on initial DUT register contents or the inputs driven by the environment.
`default_nettype none
module protocol(input wire clk, reset_n, input wire [7:0] rx, ctl);
    wire [7:0] tx, flags, oe;
    wire [6:0] state, resume;
    wire [7:0] op, trap_code, header;
    wire [31:0] index, address;
    wire [63:0] data, y;
    wire [16:0] pages, max_pages;
    wire [15:0] sp;
    wire complete;
    tt_um_wasm1_wafer dut(.clk(clk), .rst_n(reset_n), .ena(1'b1),
        .ui_in(rx), .uo_out(tx), .uio_in(ctl), .uio_out(flags), .uio_oe(oe),
        .state(state), .resume(resume), .op(op), .aux(index), .data(data), .y(y),
        .pages(pages), .max_pages(max_pages), .sp(sp), .num_done(complete),
        .trap_code(trap_code), .header(header), .address(address));

    reg past_valid = 0;
    reg prev_rst_n;
    reg [7:0] prev_tx, prev_flags;
    reg [1:0] prev_ctl;
    always @(posedge clk) begin
        past_valid <= 1;
        prev_rst_n <= reset_n;
        prev_tx <= tx;
        prev_flags <= flags;
        prev_ctl <= ctl[1:0];
    end
    always @* begin
        assert(oe == 8'hfc);
        assert(!flags[7] || flags[3]);
        assert(!flags[3] || (flags[2] && !flags[4]));
        assert(!flags[4] || flags[2]);
        assert(!flags[5] || (!flags[2] && flags[6] == (|tx)));
        assert(!flags[6] || flags[5]);
        if (past_valid) begin
            if (!prev_rst_n) assert(flags == 0);
            else if (prev_flags[5] || (prev_flags[2] && !prev_ctl[0])) begin
                assert(flags == prev_flags);
                assert(tx == prev_tx);
            end else if (prev_flags[2] && prev_ctl == 3) begin
                assert(flags[6:5] == 3 && tx == 10);
            end
        end
    end

    // Observe the actual pins and state, including the shared index and
    // table length registers. Only the SAT harness exposes these ports.
    localparam HEAD=6, RESERVED=14, EXECUTE=18, ACCESS=26, GROW=28,
        INDIRECT=40, LOOKUP=41, CHECK_TYPE=42, CALL=43, TABLE_SIZE=52;
    localparam MEM=4;
    wire valid = flags[2], halted = flags[5];
    wire [31:0] table_size = y[63:32];

    // Check instruction decisions over arbitrary consecutive states.
    // Use the mathematical end-exclusive address, wide enough for
    // 0xffffffff + 0xffffffff + 8, independent of the hardware's page test.
    reg [6:0] f_state;
    reg [7:0] f_op;
    reg [31:0] f_index;
    reg [63:0] f_data, f_y;
    reg [16:0] f_pages, f_max;
    reg f_full, f_empty, f_complete;
    always @(posedge clk) begin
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
    always @* if (past_valid && prev_rst_n) begin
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
endmodule
