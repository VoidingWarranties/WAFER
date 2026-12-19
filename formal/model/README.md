# Scope of the WasmCert model

The reference is the [WebAssembly 1.0 recommendation of 5 December
2019](https://www.w3.org/TR/2019/REC-wasm-core-1-20191205/exec/numerics.html).
We use WasmCert-Rocq v1.0 at `1fda06ea0d52caae1ece83af109b48a9838b3869`
with three separate, exact diffs. The proof build checks all three.

1. [The port](../patches/wasm.patch) handles an equality proof for
   Coq 8.18. It changes no operational definition.
2. [The induction patch](../patches/wasm-induction.patch) proves the
   same two inversion lemmas by ordinary induction on reductions of
   constants and global reads. Upstream's dependent induction imports
   the equality axiom `Eqdep.Eq_rect_eq.eq_rect_eq` into the determinacy
   result. The new proof removes that dependency.
3. [The semantic changes](../patches/wasm-mvp.patch) change numeric
   primitives used by reductions. The hardware proofs refer to this
   revised model. Review of its correspondence with the written
   specification remains part of the trust boundary.

Run `make rocq-upstream` for a clean export of the tag with only the
first patch. It compiles [Upstream.v](Upstream.v) in isolation and checks
the counterexamples with `coqchk`. Run `make rocq-model` for the revised
model. Both import [the same operations and inputs](../theories/ModelExamples.v).

| Input | Port alone | With the semantic patch |
|---|---|---|
| 32-bit shift left of 3 by 32 | 0 | 3 |
| Signed 8-bit load of 0x80 into i32 | 128 | 0xffffff80 |
| Truncate binary32 −1 to signed i32 | Trap | 0xffffffff |
| Truncate binary64 2³¹ to signed i64 | Trap | 2147483648 |
| Square root of −0 | NaN | −0 |
| −1 divided by +0 | +∞ | −∞ |
| Nearest integer to −0.5 | +0 | −0 |
| Copy negative sign onto two distinct positive signaling NaNs | Equal outputs | Distinct payloads with negative sign |

[ModelReview.v](../theories/ModelReview.v) also proves general properties.
The unsigned shift count reduces modulo 32 or 64. Packed loads of any
width retain the low bytes and fill all added bytes according to the
high bit. Signed truncations test the result of CompCert's truncation
against the full destination range. Copying a sign is reversible by
restoring the original sign. Arithmetic NaN selection always yields
0x7fc00000 or 0x7ff8000000000000, shown to be both canonical and
arithmetic in WasmCert. This is a permitted deterministic choice even
when an input has a different payload. Sign operations and bit casts
must keep the payload intact.

These lemmas check the adaptations. They do not establish completeness
of WasmCert or correctness of every arithmetic datapath. The original
tag and its examples are retained for comparison. No upstream checkout
needs to be manually edited.
