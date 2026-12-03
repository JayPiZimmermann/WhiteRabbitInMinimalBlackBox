import Max4Jets.Network
import research.finite_sample_fibers_20261202.MultipleOffSampleFreedom

/-!
# The finite-data `(4,2)` threshold core

For a finite sample, the biases store a lower threshold `L` below coordinates
one and three of every sampled point. Above that threshold, the network is
exactly `MAX4`. Below it, the same network can fail.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

open MaxCaterpillar.FiniteSampleFiber MaxCaterpillar.Frontier

/-- The explicit biased `(4,2)` network selected by a lower threshold. -/
abbrev thresholdCore42 := lowerThresholdMax42

/-- Exact realization formula for the threshold core. -/
theorem thresholdCore42_eval (lower : Real) (x : Point4) :
    (thresholdCore42 lower).eval x =
      max (MaxCaterpillar.relu (x 0 - x 1) +
          MaxCaterpillar.relu (x 1 - lower))
        (MaxCaterpillar.relu (x 2 - x 3) +
          MaxCaterpillar.relu (x 3 - lower)) + lower :=
  lowerThresholdMax42_eval lower x

/-- The threshold core equals `MAX4` throughout the whole region
`x₁ ≥ lower` and `x₃ ≥ lower`. -/
theorem thresholdCore42_eq_max4_of_lowerBounds
    (lower : Real) (x : Point4)
    (h1 : lower ≤ x 1) (h3 : lower ≤ x 3) :
    (thresholdCore42 lower).eval x = max4 x :=
  lowerThresholdMax42_eval_of_lower_bounds lower x h1 h3

/-- On the diagonal, the threshold core returns `max lower t`. -/
theorem thresholdCore42_eval_diagonal (lower t : Real) :
    (thresholdCore42 lower).eval (fun _ => t) = max lower t := by
  rw [thresholdCore42_eval]
  simpa only [sub_self, MaxCaterpillar.relu, max_self, zero_add] using
    relu_sub_add lower t

/-- The explicit point `(lower-1,…,lower-1)` witnesses global failure. -/
theorem thresholdCore42_fails_below (lower : Real) :
    (thresholdCore42 lower).eval (fun _ => lower - 1) ≠
      max4 (fun _ => lower - 1) := by
  rw [thresholdCore42_eval_diagonal]
  change max lower (lower - 1) ≠
    MaxCaterpillar.Maximum 4 (fun _ => lower - 1)
  rw [Maximum_four]
  simp only [max_self]
  rw [max_eq_left (by linarith : lower - 1 ≤ lower)]
  linarith

/-- Every finite restriction of `MAX4` is fitted by some biased `(4,2)`
network, although the selected network is not globally `MAX4`. This is the
quantifier order `for every finite sample, there exists a network`. -/
theorem everyFiniteRestriction_fits42_butNotGlobally
    (sample : Finset Point4) :
    ∃ lower : Real, ∃ net : TwoHiddenNetwork 4 2,
      net = thresholdCore42 lower ∧
      FitsMax4On sample net ∧
      net.eval (fun _ => lower - 1) ≠ max4 (fun _ => lower - 1) := by
  obtain ⟨lower, hLower⟩ := exists_max63_lower_threshold sample
  refine ⟨lower, thresholdCore42 lower, rfl, ?_, thresholdCore42_fails_below lower⟩
  intro x hx
  exact thresholdCore42_eq_max4_of_lowerBounds lower x
    (hLower x hx).1 (hLower x hx).2

end Max4Jets
