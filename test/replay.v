// SPDX-License-Identifier: Apache-2.0
// Replay Verilator's deterministic trace through four-state RTL or PDK cells.
`default_nettype none
`timescale 1ns/1ps
module replay;
    reg clk, reset, ready;
    reg [7:0] rx, expected_flags, expected_tx;
    wire [7:0] flags, tx, oe;
    reg [23:0] sample;
    reg [255:0] seen;
    reg fetching;
    integer file, n, count, i;
`ifdef GL_TEST
    supply1 VPWR;
    supply0 VGND;
`endif
    tt_um_wasm1_wafer dut(
`ifdef GL_TEST
        .VPWR(VPWR), .VGND(VGND),
`endif
        .clk(clk), .rst_n(!reset), .ena(1'b1), .ui_in(rx), .uo_out(tx),
        .uio_in({7'b0,ready}), .uio_out(flags), .uio_oe(oe)
    );
`ifdef GL_TEST
    // Include leaf cell pins for the power analysis. Dumping just the
    // flattened module's nets gives OpenSTA only the chip port activity.
    initial if ($test$plusargs("activity")) begin
        $dumpfile("build/activity.vcd");
        $dumpvars(2,dut);
    end
`endif
    initial begin
        clk = 0;
        file = $fopen("board/wafer.bin","rb");
        if (!file) $fatal(1,"no trace");
        count = 0;
        seen = 0;
        fetching = 0;
        while (count < 31233) begin
            // Same three-byte vectors as the first-silicon board test.
            n = $fread(sample,file);
            if (n != 3) $fatal(1,"short pin trace at clock %0d",count+1);
            {expected_flags[7:2],reset,ready,rx,expected_tx} = sample;
            expected_flags[1:0] = 0;
            // Record actual opcode reads from the pins before the edge.
            if (reset) fetching = 0;
            else if (ready && flags[2]) begin
                if (flags[3]) fetching = flags[7];
                else if (fetching && flags[4]) seen[rx] = 1;
            end
            #50 clk = 1;
            #49;
            if ({oe,flags,tx} !== {8'hfc,expected_flags,expected_tx})
                $fatal(1,"clock %0d: oe %h flags %h tx %h expected fc %h %h",
                       count+1,oe,flags,tx,expected_flags,expected_tx);
            #1 clk = 0;
            count = count + 1;
        end
        if ($fgetc(file) != -1) $fatal(1,"long pin trace");
        $fclose(file);
        if (flags[6:5] !== 3 || tx !== 1) $fatal(1,"missing final unreachable trap");
        for (i = 0; i < 256; i = i + 1) begin
            if (seen[i] !== (i <= 5 || (i >= 11 && i <= 17) ||
                            i == 26 || i == 27 || (i >= 32 && i <= 36) ||
                            (i >= 40 && i <= 191)))
                $fatal(1,"unexpected opcode coverage at %02x",i[7:0]);
        end
        $display("PASS %0d clock pin trace, all 172 Wasm 1.0 opcodes",count);
        $finish;
    end
endmodule
