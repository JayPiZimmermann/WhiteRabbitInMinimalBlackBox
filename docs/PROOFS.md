# Proof guide

All statements use the real, biased two-hidden-layer model in [Max4/Basic.lean](../Max4/Basic.lean): affine scalar output, no skip connections, and equality on all of ℝ⁴ unless a finite sample or neighborhood is specified. `max4` is the maximum of the four coordinates. These definitions are shared by every construction and lower bound.

| Article statement | Canonical Lean declaration | Proof |
|---|---|---|
| Global representation requires exactly widths at least `(6,3)` | `Max4.max4_widths_iff` | [Global](../Max4/Global.lean), [explanation](MINIMALITY_APPENDIX.md) |
| One hidden layer cannot compute MAX4 | `Max4.no_one_hidden_max4` | [Global](../Max4/Global.lean) |
| The threshold network has the seven-affine-function formula | `Max4.threshold_eval_eq_max` | [Threshold](../Max4/Threshold.lean) |
| Every finite sample fits at widths exactly at least `(4,2)` | `Max4.fitsEveryFiniteSample_iff` | [FiniteWidth](../Max4/FiniteWidth.lean), [explanation](FINITE_MINIMALITY_APPENDIX.md) |
| Any unseen input admits any value and gradient at `(6,3)` | `Max4.exists_hidden_patch` | [HiddenPatch](../Max4/HiddenPatch.lean) |
| Gaussian zero error is equivalent to global equality | `Max4.mse_eq_zero_iff` | [Gaussian](../Max4/Gaussian.lean) |
| Threshold error is positive and tends to zero | `Max4.mse_threshold_pos`, `Max4.tendsto_mse_threshold` | [Gaussian](../Max4/Gaussian.lean) |
| Bounded `(4,2)` parameters have a positive error floor | `Max4.exists_mse_lower_bound` | [Gaussian](../Max4/Gaussian.lean) |

The hidden-patch theorem quantifies over every finite sample `S`, every `z ∉ S`, every real output `o`, and every gradient `g : Fin 4 → ℝ`. It produces one network that fits every sample value, agrees with MAX4 on a neighborhood of each unique-winner sample, and equals `o + ∑ i, g i * (x i - z i)` on a neighborhood of `z`. This last equality gives both the requested classical derivative and value. Tied training inputs retain their values; no differentiability at those inputs is asserted. The query may have any number of maximizing coordinates.

Its proof uses a carrier router at a unique-winner query and [capped ramps](TIED_QUERY_CONSTRUCTION.md) at a tied query, followed by coordinate permutation. These are complementary cases of one proof. It makes no claim about connectivity of parameter fibers or selection by training.

The global proof removes biases using positive homogeneity, then studies both ends of the diagonal. Its internal maximum is explicitly identified with `max4`, and the bias-free evaluator is explicitly identified with `Network.zeroBias.eval`. The public theorem exposes only the canonical network and target. The Gaussian obstruction `eval_ne_max4` is a corollary of the sharp lower bound, with no second proof of a weaker bound.

[Verification/Claims.lean](../Verification/Claims.lean) prints the public statements and their axiom dependencies. [PROVENANCE.md](../PROVENANCE.md) records the source migration and verification procedure.
