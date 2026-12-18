// SPDX-License-Identifier: Apache-2.0
// Optional off-chip controller for one closed module. This is a separate
// FPGA design, not part of the Tiny Tapeout source manifest.
`default_nettype none
module sable_store(
    input  wire        clk,
    input  wire        reset_n,
    output wire        core_rst_n,
    input  wire [7:0]  tx,           // chip uo
    input  wire [7:2]  flags,        // chip uio[7:2]
    output wire [7:0]  rx,           // chip ui
    output wire [1:0]  handshake,    // chip uio[1:0] = {fault,ready}
    output wire        done,
    output wire [7:0]  status,
    output wire [63:0] result
);
    `include "sable_layout.vh"
    localparam [1:0] COPY=0, HOLD1=1, HOLD2=2, RUN=3;
    reg [1:0] mode;
    reg starting, primed;
    reg [AW-1:0] ptr, last_copy;
    reg [7:0] rom [0:IMAGE_BYTES-1];
    reg [7:0] ram [0:IMAGE_BYTES-1];
    reg [7:0] rom_byte, ram_byte;
    initial $readmemh("sable.hex", rom);

    reg [7:0] header;
    reg [31:0] address;
    reg [2:0] phase, index;
    reg bad, data_valid;
    reg [63:0] slot_zero;
    wire [3:0] tag = header[3:0];
    wire writing = header[7];
    wire [31:0] next_address = {tx,address[31:8]};
    wire [34:0] offset = tag == 1 || tag == 4 ?
                         {3'b0,next_address} : {next_address,3'b0};
    wire [34:0] last = offset + {32'b0,header[6:4]};
    wire [AW:0] partition = base(tag);
    wire [AW:0] span = capacity(tag);
    wire [34:0] limit = {{(34-AW){1'b0}},span};
    wire payload = phase == 5;
    wire ready = core_rst_n && (!payload || writing || data_valid || bad);
    wire fault = ready && payload && bad;
    wire store = flags[2] && ready && !bad && payload && writing;
    wire [31:0] start_id = START_INDEX;
    wire override_entry = starting && tag == 0 && address == 0 && !index[2];

    assign core_rst_n = reset_n && mode == RUN;
    assign handshake = {fault,ready};
    assign rx = override_entry ? start_id[8*index[1:0] +: 8] : ram_byte;
    assign done = core_rst_n && flags[5] && (!starting || tx != 0);
    assign status = done ? tx : 0;
    assign result = RETURNS && done && tx == 0 ? slot_zero : 0;

    // Synchronous ROM and RAM, each with a single address port. A stalling
    // read fetches one byte, then acknowledges the beat on the next clock.
    always @(posedge clk) begin
        rom_byte <= rom[ptr];
        ram_byte <= ram[ptr];
        if (reset_n && ((mode == COPY && primed) || store))
            ram[ptr] <= mode == COPY ? rom_byte : tx;
    end

    always @(posedge clk) begin
        if (!reset_n) begin
            mode <= COPY;
            ptr <= 0;
            last_copy <= IMAGE_LAST;
            primed <= 0;
            starting <= HAS_START;
            header <= 0;
            address <= 0;
            phase <= 0;
            index <= 0;
            bad <= 0;
            data_valid <= 0;
            slot_zero <= 0;
        end else case (mode)
            COPY: begin
                primed <= !primed;
                if (primed) begin
                    if (ptr == last_copy) mode <= HOLD1;
                    else ptr <= ptr + 1'b1;
                end
            end
            HOLD1: mode <= HOLD2;
            HOLD2: mode <= RUN;
            RUN: begin
                if (flags[5] && starting && tx == 0) begin
                    // Keep globals and memory changed by start, but restore
                    // entry arguments that its stack may have overwritten.
                    starting <= 0;
                    mode <= HAS_ARGS ? COPY : HOLD1;
                    ptr <= ARG_FIRST;
                    last_copy <= ARG_LAST;
                    phase <= 0;
                    primed <= 0;
                end else if (flags[2]) begin
                    if (phase == 0) begin
                        header <= tx;
                        address <= 0;
                        phase <= 1;
                        index <= 0;
                        bad <= 0;
                    end else if (!payload) begin
                        address <= next_address;
                        phase <= phase + 1'b1;
                        if (phase == 4) begin
                            ptr <= partition[AW-1:0] + offset[AW-1:0];
                            // Reject the entire out-of-capacity transfer
                            // on its first payload beat, before any write.
                            bad <= last >= limit;
                        end
                    end else if (!ready) data_valid <= 1;
                    else begin
                        data_valid <= 0;
                        if (store && tag == 2 && address == 0)
                            slot_zero <= {tx,slot_zero[63:8]};
                        if (index == header[6:4] || bad) phase <= 0;
                        else begin
                            index <= index + 1'b1;
                            ptr <= ptr + 1'b1;
                        end
                    end
                end
            end
        endcase
    end
    wire _unused = &{1'b0,flags[7:6],flags[4:3],partition[AW]};
endmodule
