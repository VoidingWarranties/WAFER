// SPDX-License-Identifier: Apache-2.0
// Replay Verilator's deterministic trace through four-state RTL or PDK cells.
`default_nettype none
`timescale 1ns/1ps
module replay;
    reg clk, reset, ready;
    reg [7:0] rx, expected_flags, expected_tx;
    wire [7:0] flags, tx, oe;
    integer file, n, count;
`ifdef GL_TEST
    supply1 VPWR;
    supply0 VGND;
`endif
    tt_um_wasm1_sable dut(
`ifdef GL_TEST
        .VPWR(VPWR), .VGND(VGND),
`endif
        .clk(clk), .rst_n(!reset), .ena(1'b1), .ui_in(rx), .uo_out(tx),
        .uio_in({7'b0,ready}), .uio_out(flags), .uio_oe(oe)
    );
    initial begin
        clk = 0;
        file = $fopen("build/pins.txt","r");
        if (!file) $fatal(1,"no trace");
        count = 0;
        while (!$feof(file)) begin
            n = $fscanf(file,"%h %h %h %h %h\n",reset,ready,rx,expected_flags,expected_tx);
            if (n != 5) $fatal(1,"bad trace at %0d",count);
            #50 clk = 1;
            #49;
            if ({oe,flags,tx} !== {8'hfc,expected_flags,expected_tx})
                $fatal(1,"clock %0d: oe %h flags %h tx %h expected fc %h %h",
                       count,oe,flags,tx,expected_flags,expected_tx);
            #1 clk = 0;
            count = count + 1;
        end
        if (count == 0 || flags[6:5] != 3) $fatal(1,"incomplete trace");
        $display("PASS %0d clock pin trace",count);
        $finish;
    end
endmodule
