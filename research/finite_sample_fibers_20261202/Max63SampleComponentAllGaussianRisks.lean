import research.finite_sample_fibers_20261202.Max63SampleComponentGaussianRisk
import Mathlib.Topology.Algebra.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Every nonnegative Gaussian risk occurs in the true-MAX4 sample component

This file proves continuity of standard-Gaussian squared risk on the finite
network parameter space.  Combining continuity with the explicit unbounded
family and its paths from `maxFourNet` shows that every real risk `R ≥ 0` is
attained inside the same finite sample-germ path component.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter MeasureTheory Set Frontier Fiber

/-- The transported Euclidean parameter topology is first countable.  This is
kept local to this consumer rather than changing the frozen topology module. -/
local instance networkFirstCountableTopology
    (N h₁ h₂ : ℕ) : FirstCountableTopology (Network N h₁ h₂) where
  nhds_generated_countable net := by
    rw [(networkHomeomorphParameters N h₁ h₂).nhds_eq_comap]
    infer_instance

/-! ## Continuity of Gaussian risk in finite network parameters -/

theorem continuous_network_firstRowLipschitz
    {N h₁ h₂ : ℕ} (j : Fin h₁) :
    Continuous (fun net : Network N h₁ h₂ => net.firstRowLipschitz j) := by
  unfold Network.firstRowLipschitz
  exact continuous_finset_sum _ fun i _ =>
    (((continuous_apply i).comp
      ((continuous_apply j).comp continuous_W₁)).abs)

theorem continuous_network_secondRowLipschitz
    {N h₁ h₂ : ℕ} (q : Fin h₂) :
    Continuous (fun net : Network N h₁ h₂ => net.secondRowLipschitz q) := by
  unfold Network.secondRowLipschitz
  exact continuous_finset_sum _ fun j _ =>
    (((continuous_apply j).comp
      ((continuous_apply q).comp continuous_W₂)).abs).mul
        (continuous_network_firstRowLipschitz j)

theorem continuous_network_evalLipschitzConstant
    {N h₁ h₂ : ℕ} :
    Continuous (fun net : Network N h₁ h₂ => net.evalLipschitzConstant) := by
  unfold Network.evalLipschitzConstant
  exact continuous_finset_sum _ fun q _ =>
    (((continuous_apply q).comp continuous_w₃).abs).mul
      (continuous_network_secondRowLipschitz q)

/-- Standard-Gaussian squared error against MAX is continuous in all weights
and biases of a fixed finite two-hidden-layer architecture. -/
theorem continuous_network_standardGaussian_squaredRisk
    {N h₁ h₂ : ℕ} [NeZero N] :
    Continuous (fun net : Network N h₁ h₂ =>
      squaredRisk (standardGaussian N) net.eval (Maximum N)) := by
  rw [continuous_iff_continuousAt]
  intro net₀
  let C : Network N h₁ h₂ → ℝ := fun net =>
    |net.eval 0| + net.evalLipschitzConstant + 1
  have hCcont : Continuous C := by
    exact (((continuous_eval 0).abs.add
      continuous_network_evalLipschitzConstant).add continuous_const)
  let D : ℝ := C net₀ + 1
  have hCnonneg (net : Network N h₁ h₂) : 0 ≤ C net := by
    dsimp only [C]
    linarith [abs_nonneg (net.eval 0), net.evalLipschitzConstant_nonneg]
  have hD : 0 ≤ D := by
    change 0 ≤ C net₀ + 1
    linarith [hCnonneg net₀]
  have hCD : C net₀ < D := by dsimp only [D]; linarith
  have hCev : ∀ᶠ net in nhds net₀, C net < D :=
    hCcont.continuousAt.eventually_lt continuousAt_const hCD
  let F : Network N h₁ h₂ → Point N → ℝ := fun net x =>
    (net.eval x - Maximum N x) ^ 2
  change ContinuousAt (fun net => ∫ x, F net x ∂standardGaussian N) net₀
  apply continuousAt_of_dominated
      (μ := standardGaussian N)
      (F := F)
      (bound := fun x => D ^ 2 * (1 + ∑ i : Fin N, |x i|) ^ 2)
  · exact Filter.eventually_of_forall fun net =>
      (Network.integrable_sq_error_maximum_standardGaussian net).aestronglyMeasurable
  · filter_upwards [hCev] with net hnet
    exact Filter.eventually_of_forall fun x => by
      dsimp only [F]
      have hgauge : 0 ≤ 1 + ∑ i : Fin N, |x i| :=
        add_nonneg zero_le_one
          (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
      have hres := Network.abs_eval_sub_maximum_le_sum_abs_growth net x
      have hmul : C net * (1 + ∑ i : Fin N, |x i|) ≤
          D * (1 + ∑ i : Fin N, |x i|) :=
        mul_le_mul_of_nonneg_right hnet.le hgauge
      have habs : |net.eval x - Maximum N x| ≤
          D * (1 + ∑ i : Fin N, |x i|) := by
        simpa only [C] using hres.trans hmul
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc
        (net.eval x - Maximum N x) ^ 2 ≤
            (D * (1 + ∑ i : Fin N, |x i|)) ^ 2 :=
          sq_le_sq.mpr (by
            simpa only [abs_of_nonneg (mul_nonneg hD hgauge)] using habs)
        _ = D ^ 2 * (1 + ∑ i : Fin N, |x i|) ^ 2 := by ring
  · exact (standardGaussian_integrable_linearGrowth_sq N).const_mul (D ^ 2)
  · exact Filter.eventually_of_forall fun x =>
      show ContinuousAt (fun net : Network N h₁ h₂ =>
        F net x) net₀ from
      (((continuous_eval x).sub continuous_const).pow 2).continuousAt

/-! ## Intermediate risks along paths -/

theorem maxFourNet_standardGaussian_squaredRisk_zero :
    squaredRisk (standardGaussian 4) maxFourNet.eval (Maximum 4) = 0 := by
  unfold squaredRisk
  simp_rw [maxFourNet_eval]
  simp

/-- Every prescribed nonnegative real Gaussian risk is realized by a `(6,3)`
network in the sample-germ path component containing canonical true MAX4. -/
theorem max63_sampleGerm_globalComponent_attains_every_gaussianRisk
    (S : Finset (Point 4)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ net : Network 4 6 3,
      JoinedIn (MaximumSampleGermSet S) maxFourNet net ∧
      squaredRisk (standardGaussian 4) net.eval (Maximum 4) = R := by
  obtain ⟨family, hjoined, hunbounded⟩ :=
    max63_sampleGerm_globalComponent_gaussianRisk_unbounded S
  obtain ⟨r, ⟨c, rfl⟩, hRc⟩ :=
    (not_bddAbove_iff.mp hunbounded) R
  let hpath := hjoined c
  let γ := hpath.somePath
  let risk : Network 4 6 3 → ℝ := fun net =>
    squaredRisk (standardGaussian 4) net.eval (Maximum 4)
  let f : ℝ → ℝ := fun t => risk (γ.extend t)
  have hf : Continuous f := by
    exact continuous_network_standardGaussian_squaredRisk.comp γ.continuous_extend
  have hf0 : f 0 = 0 := by
    dsimp only [f, risk, γ, hpath]
    rw [Path.extend_zero, maxFourNet_standardGaussian_squaredRisk_zero]
  have hf1 : f 1 =
      squaredRisk (standardGaussian 4) (family c).eval (Maximum 4) := by
    dsimp only [f, risk, γ, hpath]
    rw [Path.extend_one]
  have hRmem : R ∈ Icc (f 0) (f 1) := by
    rw [hf0, hf1]
    exact ⟨hR, hRc.le⟩
  obtain ⟨t, ht, hft⟩ :=
    (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn) hRmem
  let net : Network 4 6 3 := γ.extend t
  have hsub : JoinedIn (MaximumSampleGermSet S) (γ.extend 0) (γ.extend t) := by
    let δ := γ.truncateOfLE (t₀ := 0) (t₁ := t) ht.1
    refine ⟨δ, ?_⟩
    intro s
    have hrange : δ s ∈ Set.range γ := by
      dsimp only [δ, Path.truncateOfLE]
      rw [show ((γ.truncate 0 t).cast (by rw [min_eq_left ht.1]) rfl) s =
          (γ.truncate 0 t) s by
        exact congrFun (Path.cast_coe (γ.truncate 0 t)
          (by rw [min_eq_left ht.1]) rfl) s]
      exact γ.truncate_range ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := hrange
    rw [← hu]
    exact hpath.somePath_mem u
  refine ⟨net, ?_, ?_⟩
  · simpa only [net, γ, hpath, Path.extend_zero] using hsub
  · exact hft

#check @continuous_network_standardGaussian_squaredRisk
#check @max63_sampleGerm_globalComponent_attains_every_gaussianRisk
#print axioms continuous_network_standardGaussian_squaredRisk
#print axioms max63_sampleGerm_globalComponent_attains_every_gaussianRisk

end MaxCaterpillar.FiniteSampleFiber
