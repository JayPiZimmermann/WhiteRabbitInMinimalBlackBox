# A white rabbit in a minimal black box

Companion repository for the LessWrong draft **Constructing a backdoor in a minimal network** ([docs/ARTICLE.md](docs/ARTICLE.md)) and a compact Lean 4 formalization of its new results.

Two hidden ReLU layers compute the maximum of four numbers exactly at widths `(6,3)`, and at no smaller widths. Yet for every finite set of inputs, every unseen input `z`, every value and every gradient, some `(6,3)` network computes the maximum on the set and takes that value and gradient at `z`. The room comes from a `(4,2)` network that fits every finite sample of the maximum but no network of that size computes it everywhere.

## The Lean package

The model: real weights and biases, two hidden ReLU layers of widths `(h₁, h₂)`, a scalar affine output, no skip connections. Gradients are classical derivatives; local statements are eventual equalities on neighbourhoods.

| File | Lines | Content |
|---|---:|---|
| `Max4/Basic.lean` | 123 | the model, `max4`, padding to larger widths |
| `Max4/Threshold.lean` | 103 | the `(4,2)` threshold network `F_L`: seven-term max formula (`threshold_eval_eq_max`), fits every finite sample (`fits_every_finite_sample`), equals `max t L` on the diagonal |
| `Max4/FiniteWidth.lean` | 487 | `fitsEveryFiniteSample_iff`: every finite sample of `max4` can be fitted at widths `(h₁, h₂)` iff `4 ≤ h₁` and `2 ≤ h₂` |
| `Max4/HiddenPatch.lean` | 483 | `exists_hidden_patch`: a `(6,3)` network that fits a finite sample, equals `max4` near every unique-winner sample point, and equals any prescribed affine function near any unseen input |
| `Max4/Global.lean` | 104 | `five_le_of_eval_eq_max4`, `eval_ne_max4`: computing `max4` everywhere needs five first-layer neurons, so no `(4,2)` network does |
| `Max4/Gaussian.lean` | 211 | under standard Gaussian inputs: zero error iff exact (`mse_eq_zero_iff`); the threshold networks have positive error tending to zero (`mse_threshold_pos`, `tendsto_mse_threshold`); on bounded `(4,2)` parameter sets the error is bounded away from zero (`exists_mse_lower_bound`) |

With the root module `Max4.lean` that is 1,538 lines.

The sharp global widths `(6,3)` and the impossibility with one hidden layer are not re-proved here; they are formalized in the Max_Caterpillar repository (`MaxCaterpillar.Frontier.max4_widths_iff`).

Build with Lean `v4.4.0` and Mathlib `v4.4.0` (pinned in `lake-manifest.json`):

```sh
env -u LEAN_PATH -u LEAN_SRC_PATH lake build
env -u LEAN_PATH -u LEAN_SRC_PATH lake env lean Verification/Claims.lean
```

The second command prints the headline statements and their axioms. `Verification/` records the last build, the axiom report, a trust scan and source hashes. `PROVENANCE.md` explains how this package replaced an earlier, much larger extraction.

## Other files

- `tools/lw_preview.py` renders the LessWrong-style Markdown draft to a local HTML preview with math, footnote hover cards, collapsible sections and spoilers: `python3 tools/lw_preview.py docs/ARTICLE.md`.
- `figures/` holds the figures and their sources.
- The remaining notes in `docs/` (fiber guide, proof appendices, related work) were written for the earlier formalization. Their Lean links point to files that are now only in the git history.

GitHub Actions must remain disabled; this repository contains no Actions workflow. No public release or LessWrong publication has been made.
