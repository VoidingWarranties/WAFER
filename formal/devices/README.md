# Switch-level device contracts

Run `make rocq-devices` in the [pinned proof environment](../README.md)
with `PDK_ROOT` set. It checks the SKY130 HD cell catalog used by the
[powered-netlist comparison](../gates/README.md), runs negative examples,
compares fourteen theorem assumption reports with the whitelist and replays
the proofs using `coqchk`. The switch graph and trajectory proofs use no
axioms. The concrete file and library checks use primitive integer and
array operations.

## Endpoints

`embed_spice.py` checks the pinned SHA-256 and embeds all 926,424 bytes.
The syntax and device extraction live in `Spice.v`. Rocq reconstructs
the bytes from the line boundaries, checks the section structure and
case-insensitive uniqueness of the 437 subcircuit names, and decodes all
selected subcircuits. The selected subset accepts only flat MOS instances,
the two polysilicon resistors and one reverse-biased protection diode with
the specified port order, models, body nets and geometry parameters.
PMOS bodies must connect to VPB and NMOS bodies to VNB. Inputs cannot
drive source or drain diffusion. Input names and order are tied to the
same master records as the powered structural interpreter. The deck also
contains unrelated definitions. Their bodies are outside the device claim.

`DeviceInstance.deck_and_devices` certifies each selected record.
A single master can have multiple uses, including the two outputs of a
tie cell or a disconnected buffer output used as a load. The checked
table therefore has more entries than distinct master names. The
`nand2_behavior` corollary states the NAND truth table directly over the
transistor graph. `DeviceFaults.sequential` specializes the general result
to both `dfxtp_2` and `dfxtp_4`. Negative proofs reject a short between
supplies, a stuck-on transistor, missing input devices, loss of clock,
loss of data and an incorrect body connection.

## Meaning of a digital sample

* The ideal sources are VGND and VPWR. A conducting MOS channel is
  bidirectional. N and special N channels conduct on high gates, P channels
  on low gates. A resistor conducts. The reverse diode blocks under the
  legal signal range. A path ends at the opposite rail.
* Each floating node retains its binary charge. Unknown initial charge is
  universally quantified. A node with exactly one rail drive takes that
  value on the next enabled round. A contended node may take either value.
  The checker proves both the required drive and rail separation at valid
  samples. It does not assume an answer for the unknown state.
* `Switch` proves positive paths and closed upper bounds on all possible
  paths. If the bounded search cannot prove closure, every node remains
  possibly reachable. `Trajectory` constructs a trajectory for every
  starting charge and number of rounds. `Settled` proves that stable
  abstract facts persist for arbitrarily many further rounds.
* Static inputs and rails are held for at least four whole-network rounds.
  The resulting output is actively driven for every Boolean input vector.
  For passive uses the check concerns stable rail isolation and loading
  topology. Decap capacitance and reverse leakage are electrical assumptions.
* On a phase change, two rounds update only the internal complementary clock
  nodes. Charge is retained elsewhere. The devices must produce both clock
  polarities. Five or more whole-network rounds follow. These are abstract
  delay classes. Applying the theorem to a chip requires the clock pair
  to settle before changes propagate through the storage nodes and requires
  valid data setup and hold. The theorem excludes arbitrary relative delay
  schedules. It does not assign a physical duration to a round.
* A first low phase sets up the master from arbitrary power-up charge.
  Rail isolation of the uninitialized slave during this phase is outside
  the claim. The subsequent high phase must strongly drive Q and both
  storage pairs. `Capture.sampling` proves capture and retention by
  induction over any sequence of pulses and high-phase data changes.
  Further low phases hold Q through each intermediate round. The separate
  theorem `Capture.exists_trace` proves existence for arbitrary input traces.

The ideal switch rules, positive supply orientation, loading, voltage range,
storage during clock movement and settling bounds require electrical
justification. SPICE describes the intended devices. Device geometry,
contact extraction, abutment and mapping to deployed GDS are separate
obligations covered by [the layout checker](../layout/README.md) and
the [physical trace proof](../layout/waveforms.md).
Timing, parasitic analysis and signoff remain necessary.
