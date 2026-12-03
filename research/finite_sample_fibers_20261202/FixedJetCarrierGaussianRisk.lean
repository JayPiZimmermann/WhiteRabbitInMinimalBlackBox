import research.finite_sample_fibers_20261202.FixedJetCarrierEscapeFamily
import research.finite_sample_fibers_20261202.FixedJetCarrierHatCone
import research.finite_sample_fibers_20261202.AffineErrorConeRisk
import research.finite_sample_fibers_20261202.GaussianNetworkIntegrability
import Mathlib.Tactic

/-! # Unbounded Gaussian risk along a fixed-jet carrier escape -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory ProbabilityTheory Set Fiber

noncomputable def fixedJetCarrierFamily
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (s : ℝ) : Network 4 6 3 :=
  compiledActiveFeatureNet
    (carrierEscapeCutoff J |s| (abs_nonneg s)) J.c 1

theorem fixedJetCarrierFamily_eval
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (s : ℝ) (x : Point 4) :
    (fixedJetCarrierFamily J s).eval x =
      (carrierEscapeCutoff J |s| (abs_nonneg s)).replacement J.c 1 x :=
  compiledActiveFeatureNet_eval
    (carrierEscapeCutoff J |s| (abs_nonneg s)) J.c 1 x

theorem fixedJetCarrierFamily_fixedJet
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (s : ℝ) :
    fixedJetCarrierFamily J s ∈ FiniteSampleSet S (Maximum 4) ∧
      (fixedJetCarrierFamily J s).eval z = o ∧
      HasFDerivAt (fixedJetCarrierFamily J s).eval
        (jetInputGradientCLM g) z := by
  have hc := carrierEscapeCutoff_compile_fixedJet J |s| (abs_nonneg s)
  have hn := (carrierEscapeCutoff J |s| (abs_nonneg s)).compile_network_endpoint
    (fixedJetCarrierFamily J s) z g o J.c
    (fixedJetCarrierFamily_eval J s) hc
  exact ⟨fun x hx => (hn.1 x hx).self_of_nhds, hn.2⟩

def fixedJetCarrierWitness
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) : Point 4 :=
  ![-(J.cutoff.w 1 * (J.cutoff.L - 2) + J.cutoff.w 2 * z 2 +
      J.cutoff.w 3 * (z 3 + (z 1 - J.cutoff.L) + 1) + J.cutoff.b) /
        J.cutoff.w 0,
    J.cutoff.L - 2, z 2, z 3 + (z 1 - J.cutoff.L) + 1]

@[simp] theorem fixedJetCarrierWitness_zero
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    fixedJetCarrierWitness J 0 =
      -(J.cutoff.w 1 * (J.cutoff.L - 2) + J.cutoff.w 2 * z 2 +
        J.cutoff.w 3 * (z 3 + (z 1 - J.cutoff.L) + 1) + J.cutoff.b) /
          J.cutoff.w 0 := rfl

@[simp] theorem fixedJetCarrierWitness_one
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    fixedJetCarrierWitness J 1 = J.cutoff.L - 2 := rfl

@[simp] theorem fixedJetCarrierWitness_two
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    fixedJetCarrierWitness J 2 = z 2 := rfl

@[simp] theorem fixedJetCarrierWitness_three
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    fixedJetCarrierWitness J 3 = z 3 + (z 1 - J.cutoff.L) + 1 := rfl

theorem fixedJetCarrierWitness_probe
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    jetProbe J.cutoff.w J.cutoff.b (fixedJetCarrierWitness J) = 0 := by
  simp only [jetProbe, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl,
    fixedJetCarrierWitness_zero, fixedJetCarrierWitness_one,
    fixedJetCarrierWitness_two, fixedJetCarrierWitness_three]
  field_simp [J.probeZeroNonzero]
  ring

theorem fixedJetCarrierWitness_germ
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    carrierEscapeGerm z (fixedJetCarrierWitness J) = -1 := by
  simp only [carrierEscapeGerm, fixedJetCarrierWitness_one,
    fixedJetCarrierWitness_three]
  ring

theorem fixedJetCarrierWitness_feature
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    carrierEscapeFeature J.cutoff.L z (fixedJetCarrierWitness J) = 1 := by
  rw [carrierEscapeFeature]
  simp only [fixedJetCarrierWitness_one, fixedJetCarrierWitness_three]
  rw [relu_of_nonpos (by norm_num : J.cutoff.L - 2 - J.cutoff.L ≤ 0),
    relu_of_nonneg (sub_nonneg.mpr J.queryLower.1.le),
    relu_of_nonneg (sub_nonneg.mpr J.queryLower.2.le),
    relu_of_nonneg]
  · ring
  · linarith [J.queryLower.1, J.queryLower.2]

def fixedJetCarrierBaseError {S : Finset (Point 4)}
    (D : StrictFiniteSampleCutoff S) (x : Point 4) : ℝ :=
  (lowerThresholdMax63 D.L).eval x - Maximum 4 x

def fixedJetCarrierRiskRegion
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (C K : ℝ) : Set (Point 4) :=
  carrierHatConeRegion J.cutoff.L J.cutoff.w J.cutoff.b J.cutoff.M
      (carrierEscapeBudget J.cutoff z) J.cutoff.a J.cutoff.ab
      J.cutoff.k J.cutoff.kb C z ∩
    {x | |fixedJetCarrierBaseError J.cutoff x| < K}

theorem continuous_fixedJetCarrierBaseError {S : Finset (Point 4)}
    (D : StrictFiniteSampleCutoff S) :
    Continuous (fixedJetCarrierBaseError D) :=
  (continuous_network_realization (lowerThresholdMax63 D.L)).sub
    continuous_maximum

theorem isOpen_fixedJetCarrierRiskRegion
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (C K : ℝ) :
    IsOpen (fixedJetCarrierRiskRegion J C K) :=
  (isOpen_carrierHatConeRegion J.cutoff.L J.cutoff.w J.cutoff.b
    J.cutoff.M (carrierEscapeBudget J.cutoff z) J.cutoff.a J.cutoff.ab
    J.cutoff.k J.cutoff.kb C z).inter
      (isOpen_lt (continuous_fixedJetCarrierBaseError J.cutoff).abs
        continuous_const)

theorem exists_fixedJetCarrierRiskRegion
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    ∃ (C K : ℝ) (U : Set (Point 4)),
      0 < C ∧ 0 < K ∧ IsOpen U ∧ U.Nonempty ∧
      U = fixedJetCarrierRiskRegion J C K := by
  let y := fixedJetCarrierWitness J
  let C := 1 + carrierHatBasePenalty
    (coreFeatureCorrection J.cutoff.L J.cutoff.k J.cutoff.kb y)
    (affineCorrection J.cutoff.a J.cutoff.ab y)
    J.cutoff.M (jetProbe J.cutoff.w J.cutoff.b y)
  let K := 1 + |fixedJetCarrierBaseError J.cutoff y|
  have hC : 0 < C := by
    dsimp only [C, carrierHatBasePenalty]
    have h₁ := abs_nonneg
      (3 + coreFeatureCorrection J.cutoff.L J.cutoff.k J.cutoff.kb y)
    have h₂ := relu_nonneg (1 + J.cutoff.M * jetProbe J.cutoff.w J.cutoff.b y +
      affineCorrection J.cutoff.a J.cutoff.ab y)
    have h₃ := relu_nonneg (1 - J.cutoff.M * jetProbe J.cutoff.w J.cutoff.b y +
      affineCorrection J.cutoff.a J.cutoff.ab y)
    linarith
  have hK : 0 < K := by
    dsimp only [K]
    linarith [abs_nonneg (fixedJetCarrierBaseError J.cutoff y)]
  let U := fixedJetCarrierRiskRegion J C K
  have hy : y ∈ U := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show y = fixedJetCarrierWitness J from rfl,
          fixedJetCarrierWitness_feature]
        norm_num
      · rw [show y = fixedJetCarrierWitness J from rfl,
          fixedJetCarrierWitness_germ]
        norm_num
      · rw [show y = fixedJetCarrierWitness J from rfl,
          fixedJetCarrierWitness_probe, mul_zero, abs_zero]
        norm_num
      · dsimp only [C]
        linarith
    · dsimp only [K]
      change |fixedJetCarrierBaseError J.cutoff y| <
        1 + |fixedJetCarrierBaseError J.cutoff y|
      linarith
  exact ⟨C, K, U, hC, hK, isOpen_fixedJetCarrierRiskRegion J C K,
    ⟨y, hy⟩, rfl⟩

theorem fixedJetCarrierFamily_error_cone
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (C K s : ℝ) (x : Point 4)
    (hx : x ∈ fixedJetCarrierRiskRegion J C K) :
    |s| * (3 * |J.c| / 4) - (|J.c| * C + K) ≤
      |(fixedJetCarrierFamily J s).eval x - Maximum 4 x| := by
  let H := activeFeatureHat J.cutoff.L J.cutoff.w J.cutoff.b
    (J.cutoff.M + |s| * carrierEscapeBudget J.cutoff z)
    (carrierEscapeSlope J.cutoff.a |s|)
    (carrierEscapeAffineBias J.cutoff.ab |s| z)
    (carrierEscapeCoreCoeffs J.cutoff.k |s|)
    (carrierEscapeCoreBias J.cutoff.L J.cutoff.kb |s| z) x
  have hhat : (3 / 4 : ℝ) * |s| - C ≤ H := by
    dsimp only [H]
    exact activeFeatureHat_carrierEscape_cone_on_region
      J.cutoff.L J.cutoff.w J.cutoff.b J.cutoff.M
      (carrierEscapeBudget J.cutoff z) J.cutoff.a J.cutoff.ab
      J.cutoff.k J.cutoff.kb C z x |s| (abs_nonneg s) hx.1
  have hH : 0 ≤ H := by
    dsimp only [H, activeFeatureHat]
    exact relu_nonneg _
  have hscale : |J.c| * ((3 / 4 : ℝ) * |s| - C) ≤ |J.c * H| := by
    rw [abs_mul, abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left hhat (abs_nonneg J.c)
  have hbase : |fixedJetCarrierBaseError J.cutoff x| < K := hx.2
  have htriangle : |J.c * H| - |fixedJetCarrierBaseError J.cutoff x| ≤
      |fixedJetCarrierBaseError J.cutoff x + J.c * H| := by
    have h := abs_sub (fixedJetCarrierBaseError J.cutoff x + J.c * H)
      (fixedJetCarrierBaseError J.cutoff x)
    convert sub_le_iff_le_add.mpr h using 1 <;> ring
  have hfinal : |s| * (3 * |J.c| / 4) - (|J.c| * C + K) ≤
      |fixedJetCarrierBaseError J.cutoff x + J.c * H| := by
    nlinarith
  rw [fixedJetCarrierFamily_eval]
  unfold StrictFiniteSampleCutoff.replacement
  dsimp only [carrierEscapeCutoff]
  simp only [one_mul]
  convert hfinal using 1 <;>
    simp only [fixedJetCarrierBaseError] <;> ring

theorem fixedJetCarrierFamily_gaussianRisk_not_bddAbove
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o)
    (hc : J.c ≠ 0) :
    ¬ BddAbove (Set.range fun s =>
      squaredRisk (standardGaussian 4) (fixedJetCarrierFamily J s).eval
        (Maximum 4)) := by
  obtain ⟨C, K, U, _hC, _hK, hUo, hUne, rfl⟩ :=
    exists_fixedJetCarrierRiskRegion J
  apply squaredRisk_affine_error_cone_not_bddAbove hUo.measurableSet
    (standardGaussian_open_pos 4 _ hUo hUne)
    (by have := abs_pos.mpr hc; positivity)
    (fixedJetCarrierFamily_error_cone J C K)
  intro s
  exact Network.integrable_sq_error_maximum_standardGaussian
    (fixedJetCarrierFamily J s)

theorem CompiledLocalAffineJetWithProbeZero.scale_eq_target_sub_maximum
    {S : Finset (Point 4)} {z g : Point 4} {o : ℝ}
    (J : CompiledLocalAffineJetWithProbeZero S z g o) :
    J.c = o - Maximum 4 z := by
  have hid := J.queryIdentity.self_of_nhds
  have hbase := lowerThresholdMax63_eval_of_lower_bounds J.cutoff.L z
    J.queryLower.1.le J.queryLower.2.le
  rw [prescribedJet_self] at hid
  change (lowerThresholdMax63 J.cutoff.L).eval z +
    J.c * (1 + coreFeatureCorrection J.cutoff.L J.cutoff.k J.cutoff.kb z -
      2 * affineCorrection J.cutoff.a J.cutoff.ab z) = o at hid
  rw [J.queryAffineCenter, J.queryCoreCenter, hbase] at hid
  linarith

theorem max4_finite_gaussian_MSE_unbounded_fixedJet_pairDominance_carrier
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hpair : max (z 2) (z 3) < max (z 0) (z 1))
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ s, family s ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ s, (family s).eval z = o) ∧
      (∀ s, HasFDerivAt (family s).eval (jetInputGradientCLM g) z) ∧
      (∀ s, Integrable (fun x => ((family s).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun s =>
        squaredRisk (standardGaussian 4) (family s).eval (Maximum 4)) := by
  obtain ⟨J⟩ := exists_compiledLocalAffineJetWithProbeZero_of_pairDominance
    S z hzS hpair o ho g
  have hc : J.c ≠ 0 := by
    rw [J.scale_eq_target_sub_maximum]
    exact sub_ne_zero.mpr ho
  refine ⟨fixedJetCarrierFamily J, ?_, ?_, ?_, ?_,
    fixedJetCarrierFamily_gaussianRisk_not_bddAbove J hc⟩
  · intro s
    exact (fixedJetCarrierFamily_fixedJet J s).1
  · intro s
    exact (fixedJetCarrierFamily_fixedJet J s).2.1
  · intro s
    exact (fixedJetCarrierFamily_fixedJet J s).2.2
  · intro s
    exact Network.integrable_sq_error_maximum_standardGaussian
      (fixedJetCarrierFamily J s)

theorem squaredRisk_permuteInputs_maximum_standardGaussian_carrier
    {N h₁ h₂ : ℕ} [NeZero N] (net : Network N h₁ h₂)
    (p : Equiv.Perm (Fin N)) :
    squaredRisk (standardGaussian N) (Fiber.permuteInputs net p).eval
        (Maximum N) =
      squaredRisk (standardGaussian N) net.eval (Maximum N) := by
  let e : Point N ≃ᵐ Point N :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) p
  have hfun : (e : Point N → Point N) = permutePoint p := by
    funext x i
    simp [e, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, permutePoint]
  have he : MeasurePreserving e (standardGaussian N) (standardGaussian N) := by
    simpa only [standardGaussian] using
      (measurePreserving_piCongrLeft
        (fun _ : Fin N => gaussianReal 0 1) p)
  unfold squaredRisk
  calc
    ∫ x, ((Fiber.permuteInputs net p).eval x - Maximum N x) ^ 2
        ∂standardGaussian N =
      ∫ x, (net.eval (e x) - Maximum N (e x)) ^ 2
        ∂standardGaussian N := by
          apply integral_congr_ae
          apply ae_of_all
          intro x
          change ((Fiber.permuteInputs net p).eval x - Maximum N x) ^ 2 =
            (net.eval (e x) - Maximum N (e x)) ^ 2
          rw [Fiber.permuteInputs_eval, hfun]
          congr 2
          exact (Fiber.maximum_permute p.symm x).symm
    _ = ∫ x, (net.eval x - Maximum N x) ^ 2 ∂standardGaussian N := by
      simpa only using he.integral_comp'
        (fun x : Point N => (net.eval x - Maximum N x) ^ 2)

theorem max4_finite_gaussian_MSE_unbounded_fixedJet_atMostTwo_carrier
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ s, family s ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ s, (family s).eval z = o) ∧
      (∀ s, HasFDerivAt (family s).eval (jetInputGradientCLM g) z) ∧
      (∀ s, Integrable (fun x => ((family s).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun s =>
        squaredRisk (standardGaussian 4) (family s).eval (Maximum 4)) := by
  obtain ⟨p, hp⟩ := exists_permutation_pairDominance_compiler z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  have hmaxeq : Maximum 4 z' = Maximum 4 z := Fiber.maximum_permute p.symm z
  have ho' : o ≠ Maximum 4 z' := by simpa only [hmaxeq] using ho
  obtain ⟨base, hfit, hvalue, hderiv, hint, hunbounded⟩ :=
    max4_finite_gaussian_MSE_unbounded_fixedJet_pairDominance_carrier
      S' z' hzS' hp o ho' g'
  let family : ℝ → Network 4 6 3 := fun s => Fiber.permuteInputs (base s) p
  have hfit' : ∀ s, family s ∈ FiniteSampleSet S (Maximum 4) := by
    intro s
    exact (permuteInputs_mem_finiteSampleMaxSet_iff S (base s) p).mpr (hfit s)
  have hvalue' : ∀ s, (family s).eval z = o := by
    intro s
    dsimp only [family]
    rw [Fiber.permuteInputs_eval]
    exact hvalue s
  have hderiv' : ∀ s,
      HasFDerivAt (family s).eval (jetInputGradientCLM g) z := by
    intro s
    have hcomp := (hderiv s).comp z (permutePoint_hasFDerivAt p z)
    have htransport : HasFDerivAt (family s).eval
        ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
      apply hcomp.congr_of_eventuallyEq
      exact eventually_of_forall fun x => by
        dsimp only [family]
        rw [Fiber.permuteInputs_eval]
        rfl
    rw [jetInputGradientCLM_comp_permutePointCLM p g] at htransport
    exact htransport
  have hint' : ∀ s, Integrable
      (fun x => ((family s).eval x - Maximum 4 x) ^ 2)
      (standardGaussian 4) := fun s =>
    Network.integrable_sq_error_maximum_standardGaussian (family s)
  refine ⟨family, hfit', hvalue', hderiv', hint', ?_⟩
  intro hbounded
  apply hunbounded
  obtain ⟨A, hA⟩ := hbounded
  refine ⟨A, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hs := hA (show squaredRisk (standardGaussian 4)
    (family s).eval (Maximum 4) ∈ Set.range (fun u =>
      squaredRisk (standardGaussian 4) (family u).eval (Maximum 4)) from
      ⟨s, rfl⟩)
  dsimp only [family] at hs
  rw [squaredRisk_permuteInputs_maximum_standardGaussian_carrier] at hs
  exact hs

#check @max4_finite_gaussian_MSE_unbounded_fixedJet_pairDominance_carrier
#check @max4_finite_gaussian_MSE_unbounded_fixedJet_atMostTwo_carrier
#print axioms max4_finite_gaussian_MSE_unbounded_fixedJet_pairDominance_carrier
#print axioms max4_finite_gaussian_MSE_unbounded_fixedJet_atMostTwo_carrier

end MaxCaterpillar.FiniteSampleFiber
