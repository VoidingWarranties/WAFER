# Sable proof build

The [implementation plan](../docs/plan.md) defines the target and its
acceptance criteria. Development outputs live under `build/rocq`. The
submitted-view directory and the Verilog in `src` remain the reference.

## Replaying the pilot

Use opam 2.4.1, GNU Make 4.3 or later, Git, a C toolchain with Clang, GMP,
WABT, Python 3 and Yosys 0.52 (fee39a3284c90249e1d9684cf6944ffbbcbb8f90).
The extra independent simulation uses Icarus and the open_pdks SKY130A
HD functional Verilog models. From the root of the checkout, in a fresh
switch, run

```sh
opam switch create sable --empty
opam repository add --switch=sable rocq-released https://rocq-prover.org/opam/released
opam switch import --switch=sable formal/sable.export
eval "$(opam env --switch=sable --set-switch)"
export LIBERTY="$PDK_ROOT/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib"
make -f formal/Makefile libraries
make rocq-pilot
make rocq-audit
```

Set `PDK_ROOT` to the directory containing `sky130A` before running these
commands. The switch export contains all 31 package versions and their
opam metadata, including OCaml 4.14.2, Coq 8.18.0, MathComp 1.18.0,
CompCert 3.14, Flocq 4.1.4 and SMTCoq 2.2+8.18. Rebuilding the dependencies
uses the upstream licenses. The proof build does not redistribute their
executables. The two source trees are shallow pinned Git checkouts.
`scripts/dependencies.sh` checks the revisions and exact diff. The single
WasmCert v1.0 port handles the singleton `testop` constructor explicitly in
the transparent equality proof. It retains the original statement,
language datatypes, reductions and instantiation relation.

## Evidence for milestone A

* `WasmPilot.v` binds the bytes emitted by `wat2wasm` to a reviewed
  39-byte encoding. For the corresponding hand-written syntax tree it
  proves WasmCert's relational instantiation via the proved executable
  instantiator. It proves lookup of `add` and the complete small-step
  invocation, through the local frame and label, to the i32 result 42.
  The pairing of this single binary encoding with this syntax tree is
  reviewed manually. This is the pilot's initial image boundary.
* `Slice.v` uses an actual Kôika rule, schedule, compiler and
  `compiler_correct`. `Gates.v` checks the **entire emitted file** against a
  restricted two-cell serializer, including instance and port order.
  A different mapping or Yosys header requires review. The digital
  functions of XOR3, XNOR3 and MAJ3 are explicit library contracts.
* `Miter.v` turns disagreement between two three-input cones into a
  propositional formula. A disagreement implies a satisfying assignment.
  SMTCoq's resolution checker validates an eight-step refutation for the
  real mapping. The formula is constructed inside Coq, including both
  output bits. This small truth-table encoding costs exponentially many
  rows and is confined to small cones.
* `Ripple.v` composes the bit result by induction over any width. It
  proves the carry/no-borrow convention. `Wire.v` proves the exact
  accepted prefix and remaining suffix for every finite READY trace.
  `Pilot.pilot` ties invocation and the low 32 bits of the ripple result to
  the 13 accepted bytes of a result write to slot zero. An unbounded
  wait may prevent completion. This boundary abstracts away the CPU
  control, operand fetch, faults and reset.
* `Pilot.counterexample` replaces the observed low slice with an XNOR,
  proves rejection and exhibits the wrong result 43. The separate
  Icarus check exercises the mapped cells with 4,096 input pairs and
  that witness against foundry simulation models.

`make rocq-audit` compares the union of three transitive assumption
reports with [the reviewed list](pilot/assumptions.txt) and rechecks
`Sable.Pilot` with `coqchk`. The first replay took about 90 seconds for
the latter check. The list comprises primitive 63-bit integer operations
and specifications, dependent functional extensionality, classical
excluded middle and the two classical real-number decision principles.
No host-application axiom, Kôika magic axiom or project admission appears
in the pilot report. The kernel, the identified principles, the fidelity
of the imported model and the quotation of local files remain trusted.
The [reference stream check](physical/README.md) is separate evidence.
