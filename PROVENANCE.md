# Provenance

The `Max4` library was written in December 2026 as a compact replacement for an earlier source-level extraction from the local `MaxCaterpillar` development (about 29,700 lines in 165 files under `MaxCaterpillar/`, `research/` and `Max4Jets/`). That extraction is preserved in the git history up to commit `7b50f3e`; its per-file hashes and VCA-CPU build receipts are in the versions of `PROVENANCE.md` and `Verification/` from that commit.

The new library keeps only what the article uses and was proved afresh, with the old proofs as references:

- `Max4/Basic.lean` and `Max4/Threshold.lean` restate the model and the threshold network directly.
- `Max4/FiniteWidth.lean` follows the old moment-curve argument for the first width and the two-copy reduction for the second width, but replaces the old compactness argument for the shallow obstruction by an explicit counting argument over a finite sample.
- `Max4/HiddenPatch.lean` keeps the two cases of the old construction (a carrier router at a unique-maximum query, capped ramps at a tied query), with a simplified ramp and a symmetry reduction.
- `Max4/Global.lean` proves the weak global bound (five first-layer neurons) that the Gaussian lower bound needs, instead of importing the sharp `(6,3)` result.
- `Max4/Gaussian.lean` proves the Gaussian statements directly.

Dependencies: Lean `v4.4.0`; Mathlib `v4.4.0` at revision `cf8e23a62939ed7cc530fbb68e83539730f32f86`, with the transitive pins in `lake-manifest.json`.

The verification records in `Verification/` come from a local build on the development workstation. Rerun the two commands in the README to reproduce them.
