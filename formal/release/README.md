# WAFER release proofs

The SKY130 proof connects the [WebAssembly contract](theorem.md),
[board trace](../../board/wafer.bin) and [RTL](../../src/wafer.v)
to the SKY 27a gate netlist, transistors and routed GDS.

| Target | Check the recorded evidence | Rebuild the proof |
|---|---|---|
| [SKY 27a, SKY130A](../../targets/sky27a/rocq/) | `make -C targets/sky27a/rocq verify` | `make -C targets/sky27a/rocq replay` |

Run these commands from the repository root. Follow the target link for
PDK and proof tool versions. The original root targets `make release-evidence`,
`make release-files`, `make release-signoff` and `make rocq-wafer` still
select SKY130. The replay uses the stored layout.

This directory holds the shared [assumptions](assumptions.txt),
[declaration list](evidence.py), [board input generator](board.py) and
[opcode audit](opcodes.py). The target directory holds the release files,
archived logs and the scripts that check them.
