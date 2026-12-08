# A white rabbit in a minimal black box

Companion repository for the post [*Constructing a backdoor in a minimal network*](docs/ARTICLE.md).

Two hidden ReLU layers compute the maximum of four numbers exactly at widths `(6,3)`, and at no smaller widths. Yet for every finite sample, every unseen input, every value and every gradient, a network of those same widths fits the sample and has that value and gradient at the unseen input. A `(4,2)` network fits every finite sample, although none computes the maximum everywhere.

- **[PROOFS.md](PROOFS.md)**: the proofs in words. Why one hidden layer cannot compute the maximum, why `(6,3)` is minimal, and why fitting every finite sample needs widths `(n,2)`, for any number `n ≥ 3` of inputs.
- **[LEAN.md](LEAN.md)**: what is proved in Lean 4, in which file, and how to check it. The results about four inputs are machine-checked, using only the standard axioms of Lean and Mathlib.
- **[figures/](figures/)**: the figures of the post and the scripts that draw them.

## Quick check

With [elan](https://github.com/leanprover/elan) installed, from the repository root:

```sh
lake build
lake env lean Verification/Claims.lean
```

The second command prints every main statement and the axioms its proof uses. Its recorded output is [Verification/CLAIMS.txt](Verification/CLAIMS.txt); [LEAN.md](LEAN.md) explains the details.

## Other files

- [PROVENANCE.md](PROVENANCE.md) records where the Lean sources come from.
- `tools/check_sources.py` checks the Lean imports, the sources for `sorry` and similar, and the links in this documentation.

GitHub Actions is disabled.
