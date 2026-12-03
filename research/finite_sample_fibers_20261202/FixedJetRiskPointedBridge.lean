import research.finite_sample_fibers_20261202.ContinuousNetworkMaximumRisk
import research.finite_sample_fibers_20261202.GaussianMoments
import Mathlib.Topology.Algebra.Order.IntermediateValue

/-!
# Pointed fixed-jet risk bridge

For an exact prescribed risk it is unnecessary to prove that the entire
empirical fixed-jet fiber is connected.  It suffices to construct, from one
small-risk witness, a continuous same-constraint path whose risks are
unbounded above.  This file isolates that logically minimal bridge.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open MeasureTheory Set

/-- A continuous network path which stays in the empirical fixed-jet fiber,
starts below `R`, and has unbounded Gaussian risk contains a network of risk
exactly `R`. -/
theorem exists_exact_gaussianRisk_on_pointed_fixedJet_path
    (S : Finset (Point 4)) (z : Point 4) (G : Point 4 →L[ℝ] ℝ) (o R : ℝ)
    (family : ℝ → Network 4 6 3)
    (hfamily : Continuous family)
    (hfit : ∀ t, family t ∈ FiniteSampleSet S (Maximum 4))
    (hvalue : ∀ t, (family t).eval z = o)
    (hderiv : ∀ t, HasFDerivAt (family t).eval G z)
    (hsmall : squaredRisk (standardGaussian 4) (family 0).eval
      (Maximum 4) < R)
    (hunbounded : ¬ BddAbove (Set.range fun t =>
      squaredRisk (standardGaussian 4) (family t).eval (Maximum 4))) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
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
  change squaredRisk (standardGaussian 4) (family u).eval (Maximum 4) = R at hu
  refine ⟨family u, hfit u, hvalue u, hderiv u, ?_⟩
  exact hu

/-- Quantifier-ready form: if every positive tolerance admits a small witness
with a continuous unbounded fixed-jet escape path starting there, then every
positive Gaussian MSE is attained exactly. -/
theorem exists_exact_gaussianRisk_of_pointed_paths
    (S : Finset (Point 4)) (z : Point 4) (G : Point 4 →L[ℝ] ℝ) (o : ℝ)
    (hpaths : ∀ ε : ℝ, 0 < ε →
      ∃ family : ℝ → Network 4 6 3,
        Continuous family ∧
        (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
        (∀ t, (family t).eval z = o) ∧
        (∀ t, HasFDerivAt (family t).eval G z) ∧
        squaredRisk (standardGaussian 4) (family 0).eval
          (Maximum 4) < ε ∧
        ¬ BddAbove (Set.range fun t =>
          squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)))
    (R : ℝ) (hR : 0 < R) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval G z ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = R := by
  obtain ⟨family, hcontinuous, hfit, hvalue, hderiv, hsmall, hunbounded⟩ :=
    hpaths R hR
  exact exists_exact_gaussianRisk_on_pointed_fixedJet_path
    S z G o R family hcontinuous hfit hvalue hderiv hsmall hunbounded

#check @exists_exact_gaussianRisk_on_pointed_fixedJet_path
#check @exists_exact_gaussianRisk_of_pointed_paths
#print axioms exists_exact_gaussianRisk_of_pointed_paths

end MaxCaterpillar.FiniteSampleFiber
