# WAFER release proofs

Both implementations use the [same WebAssembly contract](theorem.md),
[board trace](../../board/wafer.bin) and [RTL](../../src/wafer.v).
Each proof binds that contract to its own gate netlist, transistors and
routed GDS. Choose the layout before checking a release.

| Target | Check the recorded evidence | Rebuild the proof |
|---|---|---|
| [SKY 27a, SKY130A](../../targets/sky27a/rocq/) | `make -C targets/sky27a/rocq verify` | `make -C targets/sky27a/rocq replay` |
| [IHP 27a, SG13CMOS5L](../../targets/ihp27a/rocq/) | `make -C targets/ihp27a/rocq verify` | `env -u PDK_ROOT make -C targets/ihp27a/rocq replay` |

Run these commands from the repository root. Follow the target links for
PDK and proof tool versions. The original root targets `make release-evidence`,
`make release-files`, `make release-signoff` and `make rocq-wafer` still
select SKY130. IHP stages the shared proof sources in a separate build tree.
Neither replay needs placement or routing.

This directory holds the shared [assumptions](assumptions.txt),
[declaration list](evidence.py), [board input generator](board.py) and
[opcode audit](opcodes.py). The target directories hold the release files,
archived logs and the scripts that check them.
