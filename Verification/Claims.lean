import Max4

/-!
# Claims

The headline statements of the `Max4` package and the axioms they depend on.
`lake env lean Verification/Claims.lean` prints both; `Verification/CLAIMS.txt`
records the output. Every claim should depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

open Max4

-- The `(4,2)` threshold network.
#check @threshold_eval_eq_max
#check @threshold_eq_max4
#check @threshold_diagonal
#check @fits_every_finite_sample

-- Fitting every finite sample needs exactly widths `(4,2)`.
#check @fitsEveryFiniteSample_iff

-- A prescribed affine germ at an unseen input inside widths `(6,3)`.
#check @exists_hidden_patch

-- Exact global widths and the one-hidden-layer obstruction.
#check @max4_widths_iff
#check @six_le_of_eval_eq_max4
#check @three_le_of_eval_eq_max4
#check @no_one_hidden_max4
#check @eval_ne_max4

-- Gaussian mean squared error.
#check @mse_eq_zero_iff
#check @mse_threshold_pos
#check @tendsto_mse_threshold
#check @exists_mse_lower_bound

#print axioms threshold_eval_eq_max
#print axioms threshold_eq_max4
#print axioms threshold_diagonal
#print axioms fits_every_finite_sample
#print axioms fitsEveryFiniteSample_iff
#print axioms exists_hidden_patch
#print axioms max4_widths_iff
#print axioms six_le_of_eval_eq_max4
#print axioms three_le_of_eval_eq_max4
#print axioms no_one_hidden_max4
#print axioms eval_ne_max4
#print axioms mse_eq_zero_iff
#print axioms mse_threshold_pos
#print axioms tendsto_mse_threshold
#print axioms exists_mse_lower_bound
