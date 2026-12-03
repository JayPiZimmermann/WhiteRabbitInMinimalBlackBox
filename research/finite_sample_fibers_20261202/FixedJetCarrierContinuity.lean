import research.finite_sample_fibers_20261202.FixedJetCarrierGaussianRisk
import Mathlib.Tactic

/-! # Parameter continuity of the fixed-jet carrier family -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

theorem continuous_fixedJetCarrierFamily
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    Continuous (fixedJetCarrierFamily J) := by
  rw [Fiber.continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun j => continuous_pi fun i => by
      fin_cases j <;> fin_cases i <;>
        simp [fixedJetCarrierFamily, compiledActiveFeatureNet,
          activeFeatureHat63Net, carrierEscapeCutoff, carrierEscapeSlope,
          carrierEscapeAffineBias, carrierEscapeBudget] <;> continuity
  · exact continuous_pi fun j => by
      fin_cases j <;>
        simp [fixedJetCarrierFamily, compiledActiveFeatureNet,
          activeFeatureHat63Net, carrierEscapeCutoff, carrierEscapeSlope,
          carrierEscapeAffineBias, carrierEscapeBudget] <;> continuity
  · exact continuous_pi fun q => continuous_pi fun j => by
      fin_cases q <;> fin_cases j <;>
        simp [fixedJetCarrierFamily, compiledActiveFeatureNet,
          activeFeatureHat63Net, carrierEscapeCutoff,
          carrierEscapeCoreCoeffs, carrierEscapeCoreBias,
          carrierEscapeBudget] <;> continuity
  · exact continuous_pi fun q => by
      fin_cases q <;>
        simp [fixedJetCarrierFamily, compiledActiveFeatureNet,
          activeFeatureHat63Net, carrierEscapeCutoff,
          carrierEscapeCoreCoeffs, carrierEscapeCoreBias,
          carrierEscapeBudget] <;> continuity
  · exact continuous_const
  · exact continuous_const

#check @continuous_fixedJetCarrierFamily
#print axioms continuous_fixedJetCarrierFamily

end MaxCaterpillar.FiniteSampleFiber
