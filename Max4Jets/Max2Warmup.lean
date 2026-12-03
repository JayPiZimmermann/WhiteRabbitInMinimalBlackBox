import research.finite_sample_fibers_20261202.ShallowMax2MinimalityLight
import research.relu_enumeration_20261202.MaxTwoFiniteLower

/-!
# Shallow `MAX2`: finite width two versus global width three

The architecture is a biased scalar one-hidden-layer ReLU network with no
input-to-output skip. The network may depend on the finite sample.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

open BigOperators MaxCaterpillar.Frontier

abbrev Point2 := MaxCaterpillar.Point 2

abbrev ShallowNetwork (inputWidth hiddenWidth : Nat) :=
  MaxCaterpillar.FiniteSampleFiber.ShallowNetwork inputWidth hiddenWidth

abbrev max2 : Point2 → Real := MaxCaterpillar.Maximum 2

private theorem max2_eq_pairMax (x : Point2) :
    max2 x = max (x 0) (x 1) := by
  refine le_antisymm ((Maximum_le_iff _ _).2 fun i => ?_)
    (max_le (le_Maximum x 0) (le_Maximum x 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The moving-threshold shallow width-two network. -/
def thresholdedMaxTwo (lower : Real) : ShallowNetwork 2 2 where
  W := ![![1, -1], ![0, 1]]
  b := ![0, -lower]
  w := ![1, 1]
  c := lower

theorem thresholdedMaxTwo_eval (lower : Real) (x : Point2) :
    (thresholdedMaxTwo lower).eval x =
      MaxCaterpillar.relu (x 0 - x 1) +
      MaxCaterpillar.relu (x 1 - lower) + lower := by
  simp [MaxCaterpillar.FiniteSampleFiber.ShallowNetwork.eval,
    thresholdedMaxTwo, Fin.sum_univ_two, sub_eq_add_neg]

theorem thresholdedMaxTwo_eq_max2_of_lowerBound
    (lower : Real) (x : Point2) (hx : lower ≤ x 1) :
    (thresholdedMaxTwo lower).eval x = max2 x := by
  rw [thresholdedMaxTwo_eval,
    MaxCaterpillar.Frontier.relu_of_nonneg (sub_nonneg.mpr hx),
    max2_eq_pairMax]
  have h : MaxCaterpillar.relu (x 0 - x 1) + x 1 = max (x 1) (x 0) := by
    rcases le_total (x 1) (x 0) with hle | hge
    · rw [MaxCaterpillar.Frontier.relu_of_nonneg (sub_nonneg.mpr hle),
        max_eq_right hle]
      ring
    · rw [MaxCaterpillar.Frontier.relu_of_nonpos (sub_nonpos.mpr hge),
        max_eq_left hge]
      ring
  rw [max_comm] at h
  linarith

/-- Every finite restriction of `MAX2` is represented at shallow width two. -/
theorem max2_everyFiniteRestriction_fits_widthTwo
    (sample : Finset Point2) :
    ∃ net : ShallowNetwork 2 2,
      ∀ x ∈ sample, net.eval x = max2 x := by
  classical
  obtain ⟨bound, hbound⟩ :=
    Finset.exists_le (sample.image (fun x => -x 1))
  refine ⟨thresholdedMaxTwo (-bound), ?_⟩
  intro x hx
  apply thresholdedMaxTwo_eq_max2_of_lowerBound
  have h := hbound (-x 1) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  linarith

/-- Width two is the exact threshold for interpolation of every finite
`MAX2` sample by a fixed shallow architecture. -/
theorem max2_finiteInterpolation_width_iff {hiddenWidth : Nat} :
    (∀ sample : Finset Point2,
      ∃ net : ShallowNetwork 2 hiddenWidth,
        ∀ x ∈ sample, net.eval x = max2 x) ↔
      2 ≤ hiddenWidth := by
  constructor
  · exact MaxCaterpillar.FiniteSampleFiber.maxTwo_universal_finite_interpolation_width_lower_bound
  · intro hwidth sample
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hwidth
    obtain ⟨net, hfit⟩ := max2_everyFiniteRestriction_fits_widthTwo sample
    refine ⟨net.pad extra, ?_⟩
    intro x hx
    rw [MaxCaterpillar.FiniteSampleFiber.ShallowNetwork.pad_eval]
    exact hfit x hx

/-- Width three is the exact threshold for one shallow network to represent
`MAX2` on every real input. -/
theorem max2_globalRepresentation_width_iff {hiddenWidth : Nat} :
    (∃ net : ShallowNetwork 2 hiddenWidth,
      ∀ x, net.eval x = max2 x) ↔
      3 ≤ hiddenWidth := by
  constructor
  · rintro ⟨net, hnet⟩
    simpa using
      (MaxCaterpillar.FiniteSampleFiber.shallow_maximum_hidden_width_ge_succ
        net hnet)
  · intro hwidth
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hwidth
    let net := MaxCaterpillar.FiniteSampleFiber.maxTwoShallowLight
    refine ⟨net.pad extra, ?_⟩
    intro x
    rw [MaxCaterpillar.FiniteSampleFiber.ShallowNetwork.pad_eval]
    exact MaxCaterpillar.FiniteSampleFiber.maxTwoShallowLight_eval x

/-- The finite/all-input width gap in one statement. -/
theorem max2_finiteWidthTwo_globalWidthThree :
    ((∀ sample : Finset Point2,
      ∃ net : ShallowNetwork 2 2,
        ∀ x ∈ sample, net.eval x = max2 x) ∧
    (∃ net : ShallowNetwork 2 3,
      ∀ x, net.eval x = max2 x) ∧
    ¬ (∃ net : ShallowNetwork 2 2,
      ∀ x, net.eval x = max2 x)) := by
  refine ⟨max2_finiteInterpolation_width_iff.mpr le_rfl,
    max2_globalRepresentation_width_iff.mpr le_rfl, ?_⟩
  intro h
  have hwidth := max2_globalRepresentation_width_iff.mp h
  norm_num at hwidth

end Max4Jets
