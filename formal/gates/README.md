# Translation validation of the powered macro

Use the pinned switch described in [the formal build](../README.md) and set
`PDK_ROOT` to the parent of `sky130A`. From the repository root run

```sh
make rocq-reference
make rocq-macro PNL=/absolute/path/to/tt_um_wasm1_wafer.pnl.v
```

The second target builds CaDiCaL at the pinned revision. It requires a C++17
compiler and the matching Coq development headers. Set `CADICAL` to reuse
a built checkout of the same revision. Input copies are compared on every
invocation. Inspect `build/rocq/equiv/inputs.json` and check its SHA-256
against the powered netlist destined for LVS. Recompute after any change
to the circuit, netlist or library. An earlier route is a different theorem
instance even if it yields exactly the same outputs.

## What the kernel checks

* `Reference.internal_circuit` relates symbolic bit evaluation to the internal
  Kôika machine through its compiler correctness theorem. The graph builder
  proposes shared AND nodes. Rocq checks the evaluation of every operation
  against those nodes and proves existence of a matching valuation for any
  primary inputs. The RTL writer and synthesis tools do not build this reference.
* `ExactInstance.bytes` spells the entire input from a proposed structural
  description, including the header, spaces and final newline.
  `StructureInstance.checks` checks the declarations, signal classes,
  permutation, order, names, drivers, supply and body connections, clock
  buffers, aliases and state slots. This is a narrow grammar for the OpenROAD
  printer. Its semantics are the structural program in `Format` and `Powered`.
  The correspondence between this grammar and industrial Verilog must be
  reviewed. No arbitrary Verilog frontend is in the comparison.
* `Powered` interprets the cells concretely and symbolically. The contract
  table comes from the reviewed SKY130 HD catalog, checked against the
  pinned typical Liberty view. Unconnected buffer outputs may be loads.
  Rising-edge devices supply a cut point and a next-state obligation.
* `Compare` builds the mismatch formula in Rocq. The Python proposer and
  incremental solver independently try to prove it unsatisfiable. The C++
  tracer proposes ordered resolution chains. `Resolution` uses SMTCoq's
  checked resolution rule and proves the decoder sound. The final clause
  must be empty. The checker rebuilds the initial clauses from the two
  circuits. Neither an external solver status nor a DIMACS file is evidence.
* `Routed.powered_macro` combines exact spelling and structural acceptance
  with a trace theorem. After a sampled low reset, each finite sequence of
  inputs gives the same 623 logical state bits and 24 output and enable bits
  as the compiled Kôika machine. Initial flip-flop contents are arbitrary.
  The state relation includes tied and aliased logical bits. The comparison
  uses ideal stable input sampling, connectivity and digital cell contracts.
* `Faults` checks rejection of a register swap, D-input change, enable
  corruption, reset inversion, absent certificate, damaged header and
  duplicate scheduling entry. The target audits the transitive assumptions
  against `axioms.txt` and replays the proof with `coqchk`.

The small `WAFERWords` plugin loads unsigned little-endian words as primitive
integer array literals. Splitting the resolution data keeps the replay bounded.
The plugin installs no proof rule. Independent replay needs the compiled
objects and the Coq checker. Review the raw file to literal binding, the
catalog and the structural semantics separately. A trace match alone says
nothing about instruction semantics, device delays, layout or host behavior.
