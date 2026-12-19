// SPDX-License-Identifier: Apache-2.0
`timescale 1ns/1ps
`default_nettype none
module store_tb;
    reg clk = 0, reset_n = 0;
    wire core_rst_n, done;
    wire [7:0] tx, flags, rx, oe, status;
    wire [1:0] handshake;
    wire [63:0] result;
    reg [63:0] expected;
    reg [7:0] code;
    integer cycles;
    always #50 clk = !clk;
`ifdef GL_TEST
    supply1 VPWR;
    supply0 VGND;
`endif

    tt_um_wasm1_sable core (
`ifdef GL_TEST
        .VPWR(VPWR), .VGND(VGND),
`endif
        .ena(1'b1), .clk(clk), .rst_n(core_rst_n),
        .ui_in(rx), .uo_out(tx), .uio_in({6'b0,handshake}),
        .uio_out(flags), .uio_oe(oe)
    );
    sable_store host (
        .clk(clk), .reset_n(reset_n), .core_rst_n(core_rst_n),
        .tx(tx), .flags(flags[7:2]), .rx(rx), .handshake(handshake),
        .done(done), .status(status), .result(result)
    );

    initial begin
`ifdef SABLE_DEMO
        // tools/standalone.py embeds the factorial module and argument 10.
        expected = 3628800;
        code = 0;
        if ($test$plusargs("waves")) begin
            $dumpfile("sable-demo.vcd");
            $dumpvars(1, store_tb);
        end
`else
        if (!$value$plusargs("result=%h", expected)) $fatal(1, "no expected result");
        if (!$value$plusargs("status=%h", code)) $fatal(1, "no expected status");
`endif
        // Reset during an in-flight request, then run two fresh instances.
        repeat (3) @(negedge clk);
        reset_n = 1;
        wait (core_rst_n && flags[4]);
        repeat (3) @(negedge clk);
        repeat (2) begin
            reset_n = 0;
            repeat (3) @(negedge clk);
            reset_n = 1;
            cycles = 0;
            while (!done) begin
                @(negedge clk);
                cycles = cycles + 1;
                if (oe !== 8'hfc || ^{flags,tx,done} === 1'bx)
                    $fatal(1, "invalid chip signals");
                if (cycles > 800000) $fatal(1, "timeout");
            end
            repeat (3) @(negedge clk);
            if (done !== 1 || result !== expected || status !== code)
                $fatal(1, "unexpected result %h or status %h", result, status);
        end
`ifdef SABLE_DEMO
        $display("PASS 10! = %0d, status %0d, %0d clocks per run", result, status, cycles);
`endif
        $display("PASS FPGA store result=%h status=%h clocks=%0d", result, status, cycles);
        $finish;
    end
    initial #400000000 $fatal(1, "watchdog");
endmodule
