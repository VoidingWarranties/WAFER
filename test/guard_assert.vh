// SPDX-License-Identifier: Apache-2.0
// An independent monitor indexed by the number of accepted wire bytes.
// Inputs are unconstrained, including malformed beats, reset and fault.
reg f_seen = 0;
reg f_past = 0;
reg [3:0] f_len;
reg [7:0] f_header;
reg f_fetch;
reg [31:0] f_addr;
reg [63:0] f_value;
reg [63:0] f_read;
wire [3:0] f_final = 5 + {1'b0,f_header[6:4]};
wire [3:0] f_byte = f_len - 5;
wire [5:0] f_shift = {f_byte[2:0],3'b000};
wire [63:0] f_write = f_value | ({56'b0,tx} << f_shift);
wire [63:0] f_read_word = f_read >> f_shift;

always @(posedge clk) begin
    f_past <= 1;
    if (!cold_n) f_seen <= 1;
    if (!core_rst_n || halt || interrupted || error) begin
        f_len <= 0;
        f_header <= 0;
        f_fetch <= 0;
        f_addr <= 0;
        f_value <= 0;
        f_read <= 0;
    end else if (ack) begin
        if (f_len == 0) begin
            f_header <= tx;
            f_fetch <= flags[7];
            f_addr <= 0;
            f_value <= 0;
        end
        case (f_len)
            1: f_addr[7:0] <= tx;
            2: f_addr[15:8] <= tx;
            3: f_addr[23:16] <= tx;
            4: f_addr[31:24] <= tx;
            default: if (f_len >= 5) begin
                if (f_header[7]) f_value <= f_write;
                else if (f_len == 5) f_read <= resp_data;
            end
        endcase
        f_len <= f_len == f_final ? 0 : f_len + 1;
    end

    // No access to either bank during reset, staging or aborted boot.
    assert(!req_valid || (core_rst_n && valid && !halt && !trapped));
    assert(!core_rst_n || (boot_bank || start_bank || published));
    assert(!(boot_bank && (start_bank || published)));
    assert(!aborted || !(core_rst_n || published || req_valid));
    assert(!preparing || !(core_rst_n || published || req_valid));
    assert(!error || ack);
    if (!ack || error || !payload || writing) assert(rx == 0);
    if (!sealed || !cold_n) assert(!req_valid && !core_rst_n && !published);
    if (req_valid) begin
        assert(!first && incoming != req_header[7]);
        assert(ack == req_ready && error == (req_fault && req_ready));
        assert(req_header[3:0] <= 10);
        if (req_header[7]) assert(tag == 0 || tag == 2 || tag == 3 ||
                                 tag == 4 || tag == 5 || tag == 10);
        if (boot_bank) begin
            assert(tag != 10 && tag != 7 && tag != 8);
            if (tag == 4) begin
                assert({1'b0,req_addr} + {30'b0,req_header[6:4]} < BOOT_SIZE);
                if (req_header[7]) begin
                    assert({1'b0,req_addr} >= SNAPSHOT_LIMIT ||
                           {1'b0,req_addr} + {30'b0,req_header[6:4]} < SNAPSHOT_BASE);
                end
            end
            if (tag == 5 && writing) assert(req_addr == 0);
            if (tag == 0 || tag == 1 || tag == 6 || tag == 9) assert(!writing);
        end
    end
    if (f_past) begin
        if (!$past(cold_n))
            assert(mode == IDLE && !done && beat == 0 && partial == 0 && idx == 0);
        if ($past(cold_n && mode == ABORT)) assert(mode == ABORT);
        if ($past(cold_n && mode != IDLE && !sealed)) assert(mode == ABORT);
        if ($past(cold_n && mode >= PREP)) assert(mode >= PREP);
        if ($past(cold_n && mode == START && halt && trapped)) assert(mode == ABORT);
        if ($past(cold_n && mode == PREP && prepared && !prepare_ok)) assert(mode == ABORT);
        if ($past(cold_n && mode == PREP && prepared && prepare_ok && has_start && sealed))
            assert(mode == 5);
        if ($past(error || !core_rst_n || interrupted || halt))
            assert(beat == 0 && idx == 0 && partial == 0);
        if ($past(req_valid && !req_ready) && cold_n && sealed &&
            tx == $past(tx) && flags == $past(flags)) begin
            assert(req_valid && req_header == $past(req_header));
            assert(req_fetch == $past(req_fetch));
            assert(req_addr == $past(req_addr) && req_data == $past(req_data));
        end
    end

    // Induction invariants. f_addr collects in a byte array, whereas
    // address in the implementation is a shifted 32-bit word.
    if (f_seen) begin
        assert(mode <= ABORT);
        assert(beat <= 5);
        assert(f_len == (beat == 5 ? 5 + {1'b0,idx} : {1'b0,beat}));
        if (f_len > 0) assert(header == f_header && req_fetch == f_fetch);
        if (beat < 5) assert(idx == 0);
        if (beat == 2) assert(address[31:24] == f_addr[7:0]);
        if (beat == 3) assert(address[31:16] == f_addr[15:0]);
        if (beat == 4) assert(address[31:8] == f_addr[23:0]);
        if (beat == 5) begin
            assert(idx <= last && address == f_addr && partial == f_value);
            if (idx > 0 && !writing) assert(response == f_read_word);
        end
        if (beat > 0 && beat < 5) assert(f_value == 0 && partial == 0);
        if (req_valid) begin
            assert(f_header == req_header && f_addr == req_addr);
            if (f_header[7]) assert(f_len == f_final && req_data == f_write);
            else assert(f_len == 5);
        end
        if (ack && !error && f_len >= 5) begin
            if (f_header[7])
                assert(req_valid == (f_len == f_final));
            else if (f_len == 5)
                assert(req_valid && rx == resp_data[7:0]);
            else assert(!req_valid && rx == f_read_word[7:0]);
        end
    end
end
