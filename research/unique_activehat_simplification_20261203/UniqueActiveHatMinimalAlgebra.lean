import research.finite_sample_fibers_20261202.ActiveAffineHatJet
import Mathlib.Tactic

/-!
# Minimal query algebra for the unique-maximum active hat

**Status:** source draft only; not yet replayed on VCA-CPU.

This file deliberately imports only the affine-hat core.  It isolates the
query-germ calculation from the older one-or-two-maximizer compiler.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.UniqueActiveHatMinimal

open Filter Frontier

/-- The centered affine correction converts the unit local hat profile into
exactly the missing affine first jet.  All four entries of `g` occur here;
ties among the three losing query coordinates are irrelevant. -/
theorem coordZero_add_centered_hat_eq_prescribedJet
    (c : ℝ) (hc : c ≠ 0) (z g : Point 4) :
    (fun x : Point 4 =>
      x 0 + c * (1 - 2 * affineCorrection
        (activeAffineHatSlope c g) (activeAffineHatBias c g z) x)) =
      prescribedJet z g (z 0 + c) := by
  funext x
  simp only [prescribedJet, affineCorrection, activeAffineHatSlope,
    activeAffineHatBias, coordinateZeroSlope, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, add_zero,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  field_simp [hc]
  ring

/-- If the separator is centered at the query, the physical active hat has
the required affine germ after multiplication by the nonzero output offset.
This is the entire query-side argument. -/
theorem eventually_coordZero_add_activeAffineHat_eq_prescribedJet
    (c : ℝ) (hc : c ≠ 0) (z g : Point 4)
    (w : Point 4) (b M : ℝ)
    (hprobe : jetProbe w b z = 0) :
    (fun x : Point 4 => x 0 + c * activeAffineHat w b M
      (activeAffineHatSlope c g) (activeAffineHatBias c g z) x)
      =ᶠ[nhds z] prescribedJet z g (z 0 + c) := by
  have ha0 : affineCorrection (activeAffineHatSlope c g)
      (activeAffineHatBias c g z) z = 0 :=
    affineCorrection_activeAffineHat_self c g z
  have hhat := activeAffineHat_eventually_eq w b M
    (activeAffineHatSlope c g) (activeAffineHatBias c g z) z hprobe ha0
  filter_upwards [hhat] with x hx
  rw [hx]
  exact congrFun (coordZero_add_centered_hat_eq_prescribedJet c hc z g) x

#check @coordZero_add_centered_hat_eq_prescribedJet
#check @eventually_coordZero_add_activeAffineHat_eq_prescribedJet

#print axioms coordZero_add_centered_hat_eq_prescribedJet
#print axioms eventually_coordZero_add_activeAffineHat_eq_prescribedJet

end MaxCaterpillar.FiniteSampleFiber.UniqueActiveHatMinimal
