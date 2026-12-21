// SPDX-License-Identifier: Apache-2.0
// Byte lanes, acceptance, address sequencing, stalls and read alignment.
`default_nettype none
module transfer(input wire clk, reset_n, input wire [7:0] rx, ctl);
    wire [7:0] tx, flags, header;
    wire [6:0] state,resume;
    wire [2:0] step;
    wire [31:0] address;
    wire [63:0] data;
    tt_um_wasm1_wafer dut(.clk(clk),.rst_n(reset_n),.ena(1'b1),.ui_in(rx),
        .uio_in(ctl),.uo_out(tx),.uio_out(flags),.state(state),.resume(resume),
        .address(address),.header(header),.data(data),.step(step));

    localparam HEAD=6, ADDRESS=7, PAYLOAD=8, PAD=9;
    wire beat = state == HEAD || state == ADDRESS || state == PAYLOAD;
    // At the start of payload lane i, exactly i bytes from the bus should
    // appear in the low lanes of 'received', with the first byte in lane 0.
    wire [6:0] position = {1'b0,step,3'b0};
    wire [63:0] received = data >> (7'd64 - position);
    wire [63:0] appended = received | ({56'b0,rx} << position);
    reg history = 0;
    reg was_reset,accepted,stalled;
    reg [6:0] prev,r;
    reg [7:0] h;
    reg [2:0] i;
    reg [31:0] addr;
    reg [63:0] d,read_word,next_word;
    always @(posedge clk) begin
        history <= 1;
        was_reset <= !reset_n;
        accepted <= beat && ctl[1:0] == 1;
        stalled <= beat && !ctl[0];
        prev <= state;
        i <= step;
        h <= header;
        r <= resume;
        addr <= address;
        d <= data;
        read_word <= received;
        next_word <= appended;
    end

    always @* begin
        assert(flags[2] == beat);
        assert(flags[3] == (state == HEAD));
        assert(flags[4] == (state == PAYLOAD && !header[7]));
        if (state == HEAD) assert(tx == header);
        if (state == ADDRESS) assert(tx == address[7:0]);
        if (state == PAYLOAD) assert(tx == (header[7] ? data[7:0] : 0));
        if ((state == PAD || state == PAYLOAD) && step == 0)
            assert(received == 0);
        if (history && !was_reset) begin
            if (stalled || accepted || prev == PAD) assert(header == h && resume == r);
            if (stalled) assert(state == prev && step == i && address == addr && data == d);
            if (accepted && prev == HEAD)
                assert(state == ADDRESS && step == 0 && address == addr && data == d);
            if (accepted && prev == ADDRESS && i < 4) begin
                assert(data == d && address == (addr >> 8));
                if (i == 3) assert(state == PAYLOAD && step == 0);
                else assert(state == ADDRESS && step == i+1);
            end
            if (accepted && prev == PAYLOAD && i <= h[6:4]) begin
                if (i < h[6:4]) assert(state == PAYLOAD && step == i+1);
                else if (h[7] || i == 7) assert(state == r);
                else assert(state == PAD && step == i+1);
                if (h[7]) assert(data == (d >> 8));
                else if (i == 7) assert(data == next_word);
                else assert(received == next_word);
            end
            if (prev == PAD) begin
                if (i == 7) assert(state == r && data == read_word);
                else assert(state == PAD && step == i+1 && received == read_word);
            end
        end
    end
endmodule
