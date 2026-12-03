import Max4Jets.Network
import research.finite_sample_fibers_20261202.FiniteMax4WidthMinimality

/-!
# Exact widths for fitting every finite `MAX4` restriction

This boundary is about finite interpolation, not global representation. The
network may depend on the finite sample. The coordinatewise minimal widths
are `(4,2)`, whereas one network representing `MAX4` everywhere needs
widths `(6,3)`.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

/-- Every finite restriction of `MAX4` is realizable at the given widths. -/
def FitsEveryFiniteMax4Restriction
    (firstWidth secondWidth : Nat) : Prop :=
  ∀ sample : Finset Point4,
    ∃ net : TwoHiddenNetwork firstWidth secondWidth,
      FitsMax4On sample net

/-- Exact finite-data architecture classification: every finite restriction
of `MAX4` can be fitted precisely when the first hidden layer has width at
least four and the second hidden layer has width at least two. -/
theorem fitsEveryFiniteMax4Restriction_iff_widths
    (firstWidth secondWidth : Nat) :
    FitsEveryFiniteMax4Restriction firstWidth secondWidth ↔
      4 ≤ firstWidth ∧ 2 ≤ secondWidth :=
  MaxCaterpillar.FiniteSampleFiber.max4_finitelyCompressibleAt_iff_widths

end Max4Jets
