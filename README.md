# A white rabbit in a minimal black box

Companion repository for **Constructing a backdoor in a minimal network** ([article](docs/ARTICLE.md)). All Lean code cited by the article lives here, including the sharp global width bounds.

Two hidden ReLU layers compute the maximum of four numbers exactly at widths `(6,3)`, and at no smaller widths. Yet for every finite sample, every unseen input, every value and every gradient, a network of those same widths fits the sample and has that value and gradient at the unseen input. A `(4,2)` network fits every finite sample, although none computes the maximum everywhere.

## Definitions and proofs

[Max4/Basic.lean](Max4/Basic.lean) contains the public definitions: one network model and evaluator, `max4`, global representation, finite-sample fit, and unique winners. Networks have arbitrary real weights and biases, two hidden ReLU layers, an affine scalar output, and no skip connections. Internal facts and padding are in [Max4/Internal/Basic.lean](Max4/Internal/Basic.lean).

| Article claim | Canonical proof |
|---|---|
| Exact global widths `(6,3)`; one hidden layer is impossible | [Global](Max4/Global.lean): `max4_widths_iff`, `no_one_hidden_max4` |
| Threshold formula and finite-sample fit | [Threshold](Max4/Threshold.lean): `threshold_eval_eq_max`, `fits_every_finite_sample` |
| Exact finite-sample widths `(4,2)` | [FiniteWidth](Max4/FiniteWidth.lean): `fitsEveryFiniteSample_iff` |
| Arbitrary value and gradient at any unseen query | [HiddenPatch](Max4/HiddenPatch.lean): `exists_hidden_patch` |
| Gaussian error and escape from bounded parameter sets | [Gaussian](Max4/Gaussian.lean): `mse_eq_zero_iff`, `mse_threshold_pos`, `tendsto_mse_threshold`, `exists_mse_lower_bound` |

Each statement has one proof chain. The sharp global proof's necessary lemmas live under `Max4/Internal/Global/`; the old independent five-neuron lower bound has been removed. The internal bias-free evaluator and positive-arity maximum have explicit bridges to the public model. MAX3 constructions, alternative interpolation proofs, and unrelated fiber research are excluded.

[PROVENANCE.md](PROVENANCE.md) records the source migration.

## Verification

Lean and Mathlib are pinned to `v4.4.0` in `lean-toolchain` and `lake-manifest.json`. No sibling checkout is a package dependency. On an allocated VCA-CPU compute node, run from the repository root:

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake build
env -u LEAN_PATH -u LEAN_SRC_PATH lake env lean Verification/Claims.lean
env -u LEAN_PATH -u LEAN_SRC_PATH lake env lean Verification/Dependencies.lean
python3 tools/check_sources.py
```

The claim audit prints the theorem types and their axioms. The dependency audit rejects handwritten library definitions and theorems outside the article claims’ proof closure. `Verification/` records the build, axiom report, source checks, and source hashes. The local `.lake/packages` cache is disposable; a fresh Lake checkout uses the pinned external dependencies.

## Other files

- `docs/` contains the article.
- `figures/` contains the article's figures and the scripts that draw them.
- `tools/lw_preview.py` renders the draft with math and footnote hover cards: `python3 tools/lw_preview.py docs/ARTICLE.md`.

Older research catalogs and alternative proof routes remain in git history. GitHub Actions remains disabled. The repository is public, and the article links to its Lean sources and figures on the `main` branch; the article has not yet been published on LessWrong.
