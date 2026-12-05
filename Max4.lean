import Max4.Basic
import Max4.Threshold
import Max4.FiniteWidth
import Max4.HiddenPatch
import Max4.Global
import Max4.Gaussian

/-!
# Constructing a backdoor in a minimal network

Two-hidden-layer ReLU networks `ℝ⁴ → ℝ` and the maximum of four numbers.

* `Max4.threshold_eval_eq_max`, `Max4.fits_every_finite_sample`: the `(4,2)` threshold
  network is the maximum of seven affine functions, fits every finite sample of `max4`,
  and is wrong on the diagonal below its threshold.
* `Max4.fitsEveryFiniteSample_iff`: every finite sample of `max4` can be fitted exactly
  at widths `(h₁, h₂)` if and only if `4 ≤ h₁` and `2 ≤ h₂`.
* `Max4.exists_hidden_patch`: for every finite sample, unseen input, value and gradient,
  some `(6,3)` network fits the sample, agrees with `max4` near every unique-winner
  sample point, and equals the prescribed affine function near the unseen input.
* `Max4.max4_widths_iff`: global representation is possible exactly at widths
  `h₁ ≥ 6`, `h₂ ≥ 3`. `Max4.no_one_hidden_max4` rules out one hidden layer.
  `Max4.eval_ne_max4` is the `(4,2)` corollary used for Gaussian risk.
* `Max4.mse_eq_zero_iff`, `Max4.mse_threshold_pos`, `Max4.tendsto_mse_threshold`,
  `Max4.exists_mse_lower_bound`: under standard Gaussian inputs the threshold networks
  have positive error tending to zero, while on every bounded set of `(4,2)` parameters
  the error is bounded away from zero.
-/
