import research.finite_sample_fibers_20261202.FiniteShallowMaxThreeObstruction
import research.finite_sample_fibers_20261202.FiniteShallowMaxThreeToFour
import research.finite_sample_fibers_20261202.FiniteMax4Width41Reduction
import research.finite_sample_fibers_20261202.FiniteCompressionFirstWidth
import research.finite_sample_fibers_20261202.FiniteCompressionMonotone

/-!
# Exact width boundary for finite MAX4 compression

The arbitrary-width finite obstruction for shallow MAX3 lifts to MAX4 at the
same width.  The exact width-one second-hidden reduction then rules out every
two-hidden architecture `(h,1)`, regardless of its first hidden width.
Together with the finite first-width lower bound and the `(4,2)` construction,
this gives the complete coordinatewise width boundary.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

/-- No fixed shallow width fits every finite MAX4 restriction. -/
theorem not_shallowFinitelyCompressibleAt_maxFour (h : ℕ) :
    ¬ ShallowFinitelyCompressibleAt (Maximum 4) h := by
  obtain ⟨sample, hsample⟩ := exists_finite_maxThree_shallow_obstruction h
  obtain ⟨lifted, hlifted⟩ :=
    finiteShallowMaxThree_obstruction_lifts_to_four sample hsample
  intro hcompress
  obtain ⟨net, hnet⟩ := hcompress lifted
  exact hlifted net hnet

/-- A width-one second hidden layer never suffices for universal finite MAX4
compression, no matter how wide the first hidden layer is. -/
theorem not_finitelyCompressibleAt_max4_secondWidth_one (h : ℕ) :
    ¬ FinitelyCompressibleAt (Maximum 4) h 1 := by
  rw [twoHidden_secondWidth_one_finitelyCompressibleAt_maximum_iff]
  exact not_shallowFinitelyCompressibleAt_maxFour h

/-- Universal finite MAX4 compression forces both hidden-width lower bounds. -/
theorem max4_finiteCompression_width_lower_bounds
    {a b : ℕ} (hcompress : FinitelyCompressibleAt (Maximum 4) a b) :
    4 ≤ a ∧ 2 ≤ b := by
  constructor
  · exact hcompress.maximum_first_width_ge
  · by_contra hsecond
    have hb : b ≤ 1 := by omega
    exact not_finitelyCompressibleAt_max4_secondWidth_one a
      (hcompress.mono (Nat.le_refl a) hb)

/-- Exact architecture classification: `(4,2)` is the unique coordinatewise
minimal biased two-hidden architecture which fits every finite MAX4 sample. -/
theorem max4_finitelyCompressibleAt_iff_widths {a b : ℕ} :
    FinitelyCompressibleAt (Maximum 4) a b ↔ 4 ≤ a ∧ 2 ≤ b := by
  constructor
  · exact max4_finiteCompression_width_lower_bounds
  · rintro ⟨ha, hb⟩
    exact max4_finitelyCompressibleAt_4_2.mono ha hb

#check @not_shallowFinitelyCompressibleAt_maxFour
#check @not_finitelyCompressibleAt_max4_secondWidth_one
#check @max4_finiteCompression_width_lower_bounds
#check @max4_finitelyCompressibleAt_iff_widths

#print axioms not_shallowFinitelyCompressibleAt_maxFour
#print axioms not_finitelyCompressibleAt_max4_secondWidth_one
#print axioms max4_finiteCompression_width_lower_bounds
#print axioms max4_finitelyCompressibleAt_iff_widths

end MaxCaterpillar.FiniteSampleFiber
