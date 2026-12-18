// SPDX-License-Identifier: Apache-2.0
// SAT checks over arbitrary pairs of adjacent clock samples. No assumptions
// on initial DUT register contents or the inputs driven by the environment.
`default_nettype none
module protocol(input wire clk, reset_n, input wire [7:0] rx, ctl);
    wire [7:0] tx, flags, oe;
    tt_um_wasm1_sable dut(rx,tx,ctl,flags,oe,1'b1,clk,reset_n);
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
endmodule
