// SPDX-License-Identifier: Apache-2.0
// Transactional off-chip front end. The backing store authenticates and
// locks the ROM / input snapshots, stages guest records and serves accesses.
// A request transfers exactly at req_valid && req_ready && !req_fault.
`default_nettype none
module wafer_guard (
    input  wire        clk,
    input  wire        cold_n,
    input  wire        sealed,       // must stay high throughout the generation
    input  wire        prepared,     // journal checked, arguments staged
    input  wire        prepare_ok,
    input  wire        has_start,
    input  wire        launch,       // sample only in ready
    input  wire [7:0]  tx,           // core uo
    input  wire [7:2]  flags,        // core uio[7:2]
    output wire [7:0]  rx,           // core ui
    output wire [1:0]  handshake,    // core uio[1:0]
    output wire        core_rst_n,
    output wire        boot_bank,
    output wire        start_bank,
    output wire        preparing,
    output wire        published,
    output wire        ready,
    output wire        aborted,
    output reg         done,
    output reg  [7:0]  status,
    output wire        req_valid,
    output wire [7:0]  req_header,
    output wire        req_fetch,
    output wire [31:0] req_addr,
    output wire [63:0] req_data,
    input  wire        req_ready,
    input  wire        req_fault,
    input  wire [63:0] resp_data
);
    `include "guard_table.vh"
    localparam [3:0] IDLE=0, BOOT=3, PREP=4, START=7, READY=8, CALL=11, ABORT=12;
    localparam [2:0] QUIET=0, SEAL=1, SUCCESS=2, TRAPPED=3, COMMIT=4,
                     WITH_START=5, LAUNCH=6, FAULT=7;
    reg [3:0] mode;
    reg [2:0] beat, idx;
    reg [7:0] header;
    reg fetching;
    reg [31:0] address;
    reg [63:0] partial, response;

    wire running = mode == BOOT || mode == START || mode == CALL;
    wire live = cold_n && sealed;
    assign core_rst_n = live && running;
    assign boot_bank = live && mode >= 1 && mode <= BOOT;
    assign start_bank = live && mode >= 5 && mode <= START;
    assign preparing = live && mode == PREP;
    assign published = live && mode >= READY && mode <= CALL;
    assign ready = live && mode == READY;
    assign aborted = cold_n && mode == ABORT;

    wire valid = flags[2], first = flags[3], incoming = flags[4];
    wire halt = flags[5], trapped = flags[6], fetch = flags[7];
    wire payload = beat == 5;
    wire writing = header[7];
    wire [2:0] last = header[6:4];
    wire [3:0] tag = header[3:0];
    wire [32:0] hi = {1'b0,address} + {30'b0,last};
    wire size_ok = last == 0 || last == 1 || last == 3 || last == 7;
    wire wide = last == 7;
    wire protected_input = hi >= SNAPSHOT_BASE && {1'b0,address} < SNAPSHOT_LIMIT;
    reg allowed;
    always @* begin
        case (tag)
            0: allowed = writing ? (!boot_bank && last == 3 && address == 1)
                                 : (wide && address <= 1);
            1: allowed = !writing && (last == 0 || last == 3 || wide) &&
                         !hi[32] && (!boot_bank || hi < BOOT_CODE);
            2: allowed = wide && address < 65535;
            3: allowed = wide && address < 32767;
            4: allowed = size_ok && !hi[32] && (!boot_bank ||
                         (hi < BOOT_SIZE && !(writing && protected_input)));
`ifdef WAFER_TREE_BOOT
            // The immutable-tree evaluator has no globals.
            5: allowed = !boot_bank && wide;
`else
            5: allowed = wide && (!boot_bank ||
                         (address < BOOT_GLOBALS && (!writing || address == 0)));
`endif
            6: allowed = !writing && wide && (!boot_bank || address < BOOT_FUNCTIONS);
            7: allowed = !boot_bank && !writing && last == 3;
            8: allowed = !boot_bank && !writing && wide;
            9: allowed = !writing && wide && (!boot_bank || {1'b0,address} < BOOT_CODE);
`ifdef WAFER_TREE_BOOT
            // A dedicated private slot. No guest callbacks in boot.
            10: allowed = wide && (!boot_bank || address == 0);
`else
            10: allowed = !boot_bank && wide;
`endif
            default: allowed = 0;
        endcase
    end

    // A single request at the first read beat or final write beat. Reads
    // sample all bytes together. No prefix of a write reaches the store.
    wire format_ok = (first == (beat == 0)) && (incoming == (payload && !writing)) &&
                     (!fetch || (first && tx == 8'h01)) && !halt && !trapped;
    wire offer = core_rst_n && valid;
    wire transfer = payload && (writing ? idx == last : idx == 0);
    // Sample permissions at the transaction boundary. Even a denied write
    // consumes its prefix privately and faults on the final byte.
    wire bad = !format_ok || (transfer && !allowed);
    assign req_valid = offer && !bad && transfer;
    assign req_header = header;
    assign req_fetch = fetching;
    assign req_addr = address;
    wire [63:0] assembled = partial | ({56'b0,tx} << {idx,3'b000});
    assign req_data = writing ? assembled : 0;
    wire ack = offer && (!req_valid || req_ready);
    wire error = ack && (bad || (req_valid && req_fault));
    assign handshake = {error,ack};
    assign rx = ack && !error && payload && !writing ?
                ((idx == 0) ? resp_data[7:0] : response[7:0]) : 8'h00;

    wire interrupted = running && ((beat != 0 && !valid) || (halt && valid) ||
                                   (halt && (trapped != (tx != 0))));
    wire [2:0] action =
        (mode != IDLE && !sealed) || interrupted ? FAULT :
        mode == IDLE && sealed ? SEAL :
        mode == PREP && prepared ? (!prepare_ok ? FAULT : has_start ? WITH_START : COMMIT) :
        running && halt ? (trapped ? TRAPPED : SUCCESS) :
        ready && launch ? LAUNCH : QUIET;
    wire [3:0] following = NEXT_PHASE[{mode,action,2'b00} +: 4];

    always @(posedge clk) begin
        mode <= cold_n ? following : IDLE;
        done <= core_rst_n && mode == CALL && halt && !interrupted;
        if (!cold_n) status <= 0;
        else if (mode != ABORT && action == FAULT) status <= 10;
        else if (core_rst_n && halt) status <= tx;

        if (!core_rst_n || error || interrupted || halt) begin
            beat <= 0;
            idx <= 0;
            partial <= 0;
            response <= 0;
            address <= 0;
            header <= 0;
            fetching <= 0;
        end else if (ack) begin
            if (beat == 0) begin
                header <= tx;
                fetching <= fetch;
                address <= 0;
                partial <= 0;
                idx <= 0;
                beat <= 1;
            end else if (!payload) begin
                address <= {tx,address[31:8]};
                beat <= beat + 1;
            end else begin
                if (writing) partial <= assembled;
                else response <= idx == 0 ? {8'b0,resp_data[63:8]} : {8'b0,response[63:8]};
                if (idx == last) begin
                    beat <= 0;
                    idx <= 0;
                end else idx <= idx + 1;
            end
        end
    end
`ifdef WAFER_GUARD_FORMAL
    `include "guard_assert.vh"
`endif
endmodule
`default_nettype wire
