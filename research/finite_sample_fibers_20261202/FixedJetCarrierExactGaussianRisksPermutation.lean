import research.finite_sample_fibers_20261202.FixedJetCarrierExactGaussianRisks
import Mathlib.Tactic

/-! # Exact fixed-jet Gaussian risks on the one-or-two-maximizer stratum -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Frontier MeasureTheory ProbabilityTheory Set Fiber

/-- At every query with one or two MAX4 maximizers, every strictly positive
standard-Gaussian MSE is compatible with an arbitrary prescribed wrong value
and arbitrary gradient.  The `(6,3)` network preserves the complete MAX4 germ
at every point of the arbitrary finite sample. -/
theorem exists_same63_atMostTwoMaximizers_fixed_jet_every_positive_gaussianRisk_carrier
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4)
    (R : ℝ) (hR : 0 < R) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = R := by
  obtain ⟨p, hp⟩ := exists_permutation_pairDominance_compiler z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z :=
    Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa only [hmaxeq] using ho
  obtain ⟨base, _hfit, hgerms, hvalue, hderiv, hrisk⟩ :=
    exists_same63_pairDominance_fixed_jet_every_positive_gaussianRisk_carrier
      S' z' hzS' hp o ho' g' R hR
  let net : Network 4 6 3 := Fiber.permuteInputs base p
  have hgerms' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    exact permuteInputs_preserves_maximum_sample_germs_core S base p hgerms
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    exact (hgerms' x hx).self_of_nhds
  have hvalue' : net.eval z = o := by
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    exact hvalue
  have hcomp := hderiv.comp z (permutePoint_hasFDerivAt p z)
  have hderiv' : HasFDerivAt net.eval
      ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
    apply hcomp.congr_of_eventuallyEq
    exact eventually_of_forall fun x => by
      dsimp only [net]
      rw [Fiber.permuteInputs_eval]
      rfl
  rw [jetInputGradientCLM_comp_permutePointCLM p g] at hderiv'
  refine ⟨net, hfit', hgerms', hvalue', hderiv', ?_⟩
  rw [show net = Fiber.permuteInputs base p from rfl,
    squaredRisk_permuteInputs_maximum_standardGaussian_carrier, hrisk]

#check @exists_same63_atMostTwoMaximizers_fixed_jet_every_positive_gaussianRisk_carrier
#print axioms exists_same63_atMostTwoMaximizers_fixed_jet_every_positive_gaussianRisk_carrier

end MaxCaterpillar.FiniteSampleFiber
