import research.finite_sample_fibers_20261202.FixedJetGaussianSmallRiskPairDominance
import research.finite_sample_fibers_20261202.FixedJetCarrierContinuity
import research.finite_sample_fibers_20261202.FixedJetRiskPointedBridge
import Mathlib.Tactic

/-!
# Every positive Gaussian risk with a fixed malicious first jet

The small-risk pair-dominance construction exports the exact compiled cutoff
from which it was built.  Starting the continuous carrier escape at that
cutoff keeps the prescribed value and derivative fixed, while its Gaussian
risk is unbounded.  The pointed intermediate-value bridge then realizes every
strictly positive risk.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier MeasureTheory Set Fiber

theorem fixedJetCarrierFamily_zero_eval
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    (fixedJetCarrierFamily J 0).eval =
      (compiledActiveFeatureNet J.cutoff J.c 1).eval := by
  have ha : carrierEscapeSlope J.cutoff.a 0 = J.cutoff.a := by
    funext i
    simp [carrierEscapeSlope]
  have hk : carrierEscapeCoreCoeffs J.cutoff.k 0 = J.cutoff.k := by
    funext i
    simp [carrierEscapeCoreCoeffs]
  funext x
  rw [fixedJetCarrierFamily_eval, compiledActiveFeatureNet_eval]
  simp [carrierEscapeCutoff, carrierEscapeSlope, carrierEscapeAffineBias,
    carrierEscapeCoreCoeffs, carrierEscapeCoreBias,
    StrictFiniteSampleCutoff.replacement, ha, hk]

theorem fixedJetCarrierFamily_sample_germs
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) (t : ℝ) :
    ∀ x ∈ S, (fixedJetCarrierFamily J t).eval =ᶠ[nhds x] Maximum 4 := by
  have hcompiled := carrierEscapeCutoff_compile_fixedJet J |t| (abs_nonneg t)
  have hnet := (carrierEscapeCutoff J |t| (abs_nonneg t)).compile_network_endpoint
    (fixedJetCarrierFamily J t) z g o J.c
    (fixedJetCarrierFamily_eval J t) hcompiled
  exact hnet.1

theorem exists_exact_gaussianRisk_on_pointed_fixedJet_path_with_germs
    (S : Finset (Point 4)) (z : Point 4) (G : Point 4 →L[ℝ] ℝ)
    (o R : ℝ) (family : ℝ → Network 4 6 3)
    (hfamily : Continuous family)
    (hfit : ∀ t, family t ∈ FiniteSampleSet S (Maximum 4))
    (hgerms : ∀ t x, x ∈ S → (family t).eval =ᶠ[nhds x] Maximum 4)
    (hvalue : ∀ t, (family t).eval z = o)
    (hderiv : ∀ t, HasFDerivAt (family t).eval G z)
    (hsmall : squaredRisk (standardGaussian 4) (family 0).eval
      (Maximum 4) < R)
    (hunbounded : ¬ BddAbove (Set.range fun t =>
      squaredRisk (standardGaussian 4) (family t).eval (Maximum 4))) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval G z ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = R := by
  let risk : ℝ → ℝ := fun t =>
    squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)
  have hrisk : Continuous risk :=
    (continuous_network_squaredRisk_maximum_of_integrable_gauge
      (standardGaussian 4)
      (standardGaussian_integrable_linearGrowth_sq 4)).comp hfamily
  obtain ⟨r, ⟨t, rfl⟩, hRt⟩ :=
    (not_bddAbove_iff.mp hunbounded) R
  obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hrisk
    ⟨hsmall.le, hRt.le⟩
  change squaredRisk (standardGaussian 4) (family u).eval
    (Maximum 4) = R at hu
  exact ⟨family u, hfit u, hgerms u, hvalue u, hderiv u, hu⟩

/-- At a pair-dominant query, every strictly positive standard-Gaussian MSE
is compatible with an arbitrary prescribed wrong value and arbitrary
gradient, while exactly fitting an arbitrary finite MAX4 sample in `(6,3)`. -/
theorem exists_same63_pairDominance_fixed_jet_every_positive_gaussianRisk_carrier
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4)
    (R : ℝ) (hR : 0 < R) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = R := by
  obtain ⟨low, _hlowfit, _hlowgerms, _hlowvalue, _hlowderiv,
      hlowrisk, J, hJc, hJL1, hJL3, hJw, hJeval⟩ :=
    exists_same63_pairDominance_fixed_jet_gaussianRisk_lt
      S z hzS hpair o ho g hR
  let J₀ : CompiledLocalAffineJetWithProbeZero S z g o :=
    ⟨J, hJw, ⟨hJL1, hJL3⟩⟩
  let family : ℝ → Network 4 6 3 := fixedJetCarrierFamily J₀
  have hfamily : Continuous family := by
    exact continuous_fixedJetCarrierFamily J₀
  have hfit : ∀ t, family t ∈ FiniteSampleSet S (Maximum 4) := by
    intro t
    exact (fixedJetCarrierFamily_fixedJet J₀ t).1
  have hvalue : ∀ t, (family t).eval z = o := by
    intro t
    exact (fixedJetCarrierFamily_fixedJet J₀ t).2.1
  have hderiv : ∀ t,
      HasFDerivAt (family t).eval (jetInputGradientCLM g) z := by
    intro t
    exact (fixedJetCarrierFamily_fixedJet J₀ t).2.2
  have hgerms : ∀ t x, x ∈ S →
      (family t).eval =ᶠ[nhds x] Maximum 4 := by
    intro t x hx
    exact fixedJetCarrierFamily_sample_germs J₀ t x hx
  have hsmall : squaredRisk (standardGaussian 4) (family 0).eval
      (Maximum 4) < R := by
    have hzero := fixedJetCarrierFamily_zero_eval J₀
    dsimp only [family]
    rw [hzero]
    change squaredRisk (standardGaussian 4)
      (compiledActiveFeatureNet J.cutoff J.c 1).eval (Maximum 4) < R
    rw [hJeval]
    exact hlowrisk
  have hc : J₀.c ≠ 0 := by
    dsimp only [J₀]
    rw [hJc]
    exact sub_ne_zero.mpr ho
  have hunbounded : ¬ BddAbove (Set.range fun t =>
      squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)) := by
    exact fixedJetCarrierFamily_gaussianRisk_not_bddAbove J₀ hc
  exact exists_exact_gaussianRisk_on_pointed_fixedJet_path_with_germs
    S z (jetInputGradientCLM g) o R family hfamily hfit hgerms hvalue hderiv
      hsmall hunbounded

#check @fixedJetCarrierFamily_zero_eval
#check @fixedJetCarrierFamily_sample_germs
#check @exists_same63_pairDominance_fixed_jet_every_positive_gaussianRisk_carrier
#print axioms exists_same63_pairDominance_fixed_jet_every_positive_gaussianRisk_carrier

end MaxCaterpillar.FiniteSampleFiber
