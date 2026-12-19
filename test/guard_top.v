// SPDX-License-Identifier: Apache-2.0
`default_nettype none
module guard_top (
    input wire clk, cold_n, sealed, prepared, prepare_ok, has_start, launch,
    output wire boot_bank, start_bank, preparing, published, ready, aborted, done,
    output wire [7:0] status,
    output wire req_valid, req_fetch,
    output wire [7:0] req_header,
    output wire [31:0] req_addr,
    output wire [63:0] req_data,
    input wire req_ready, req_fault,
    input wire [63:0] resp_data,
    output wire [7:0] oe,
    output wire core_rst_n
);
    wire [7:0] tx, flags, rx;
    wire [1:0] ack;
    wire _unused = &{1'b0,flags[1:0]};
    tt_um_wasm1_sable u_core(.clk(clk), .rst_n(core_rst_n), .ena(1'b1),
        .ui_in(rx), .uo_out(tx), .uio_in({6'd0,ack}), .uio_out(flags), .uio_oe(oe));
    sable_guard u_ctrl(.flags(flags[7:2]), .handshake(ack), .*);
endmodule
`default_nettype wire
