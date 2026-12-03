import research.geometric_intuition_main_proof_20261203.nonlinear_router.NonlinearRouter63Base
import Mathlib.Tactic

/-!
# Query algebra for arbitrary output

This file is a separate consumer of the frozen nonlinear-router base.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63

open BigOperators Frontier

theorem queryCorrection_arbitraryOutput_identity
    (L t o : ℝ) (z g x : Point 4) :
    (x 0 - L - ((2 * z 0 - L - o) / 2 - t +
        affineCorrection (queryCorrectionSlope g) (queryCorrectionBias z g) x)) +
      (x 0 - L - ((2 * z 0 - L - o) / 2 + t +
        affineCorrection (queryCorrectionSlope g) (queryCorrectionBias z g) x)) + L =
      prescribedJet z g o x := by
  rw [affineCorrection_queryCorrection]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp [prescribedJet, queryCorrectionSlope,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_ne_zero,
    h10, h20, h30]
  ring

#check @queryCorrection_arbitraryOutput_identity

end MaxCaterpillar.FiniteSampleFiber.NonlinearRouter63
