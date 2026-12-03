import research.finite_sample_fibers_20261202.ActiveAffineHatJetUniqueMax
import research.finite_sample_fibers_20261202.GaussianNetworkIntegrability
import research.finite_sample_fibers_20261202.FullSupportRisk
import Mathlib.Tactic

/-!
# Unbounded Gaussian risk with a fixed prescribed input gradient

The active affine hat is scaled by `|t| + 1`, while its affine correction is
divided by the same quantity.  Thus the off-sample value diverges but the
input gradient at the fixed query is exactly the same prescribed vector for
the entire family.  A single open neighborhood works for every parameter.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory Set

def fixedGradientScale (t : ℝ) : ℝ := |t| + 1

def fixedGradientDelta (g z x : Point 4) : ℝ :=
  ∑ i, (coordinateZeroSlope i - g i) * (x i - z i)

def fixedGradientSlope (t : ℝ) (g : Point 4) : Point 4 :=
  activeAffineHatSlope (fixedGradientScale t) g

def fixedGradientBias (t : ℝ) (g z : Point 4) : ℝ :=
  activeAffineHatBias (fixedGradientScale t) g z

noncomputable def fixedGradientActiveFamily
    (L : ℝ) (w : Point 4) (b M : ℝ) (z g : Point 4)
    (t : ℝ) : Network 4 6 3 :=
  activeAffineHat63Net L w b M (fixedGradientSlope t g)
    (fixedGradientBias t g z) (fixedGradientScale t)

theorem fixedGradientScale_pos (t : ℝ) :
    0 < fixedGradientScale t := by
  unfold fixedGradientScale
  linarith [abs_nonneg t]

theorem fixedGradientScale_ge_one (t : ℝ) :
    1 ≤ fixedGradientScale t := by
  unfold fixedGradientScale
  linarith [abs_nonneg t]

theorem affineCorrection_fixedGradient (t : ℝ) (g z x : Point 4) :
    affineCorrection (fixedGradientSlope t g) (fixedGradientBias t g z) x =
      fixedGradientDelta g z x / (2 * fixedGradientScale t) := by
  have hc : fixedGradientScale t ≠ 0 := ne_of_gt (fixedGradientScale_pos t)
  simp only [affineCorrection, fixedGradientSlope, fixedGradientBias,
    activeAffineHatSlope, activeAffineHatBias, fixedGradientDelta,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  field_simp [hc]
  ring

theorem abs_affineCorrection_fixedGradient_le_delta
    (t : ℝ) (g z x : Point 4) :
    |affineCorrection (fixedGradientSlope t g) (fixedGradientBias t g z) x| ≤
      |fixedGradientDelta g z x| := by
  rw [affineCorrection_fixedGradient, abs_div,
    abs_of_pos (mul_pos (by norm_num) (fixedGradientScale_pos t))]
  apply (div_le_iff (mul_pos (by norm_num) (fixedGradientScale_pos t))).2
  have hc := fixedGradientScale_ge_one t
  have hd := abs_nonneg (fixedGradientDelta g z x)
  nlinarith

theorem activeAffineHat_fixedGradient_eq
    (w : Point 4) (b M t : ℝ) (g z x : Point 4)
    (hprobe : |M * jetProbe w b x| < 1 / 4)
    (hdelta : |fixedGradientDelta g z x| < 1 / 2) :
    activeAffineHat w b M (fixedGradientSlope t g)
        (fixedGradientBias t g z) x =
      1 - fixedGradientDelta g z x / fixedGradientScale t := by
  let c := fixedGradientScale t
  let d := fixedGradientDelta g z x
  let ac := affineCorrection (fixedGradientSlope t g) (fixedGradientBias t g z) x
  have hc : 0 < c := fixedGradientScale_pos t
  have hac : ac = d / (2 * c) := by
    dsimp only [ac, d, c]
    exact affineCorrection_fixedGradient t g z x
  have hacabs : |ac| < 1 / 4 := by
    rw [hac, abs_div, abs_of_pos (by positivity : 0 < 2 * c)]
    apply (div_lt_iff (by positivity : 0 < 2 * c)).2
    have hc1 : 1 ≤ c := fixedGradientScale_ge_one t
    dsimp only [d] at hdelta ⊢
    nlinarith
  have hp := (abs_lt.mp hprobe)
  have ha := (abs_lt.mp hacabs)
  have hplus : 0 ≤ 1 + M * jetProbe w b x + ac := by linarith
  have hminus : 0 ≤ 1 - M * jetProbe w b x + ac := by linarith
  have houter : 0 ≤
      3 - (1 + M * jetProbe w b x + ac) -
        (1 - M * jetProbe w b x + ac) := by linarith
  rw [activeAffineHat, show affineCorrection (fixedGradientSlope t g)
      (fixedGradientBias t g z) x = ac from rfl,
    relu_of_nonneg hplus, relu_of_nonneg hminus, relu_of_nonneg houter, hac]
  dsimp only [c, d]
  field_simp [ne_of_gt (fixedGradientScale_pos t)]
  ring

def fixedGradientRiskRegion
    (L M : ℝ) (w : Point 4) (b : ℝ) (g z : Point 4) : Set (Point 4) :=
  {x | L < x 1 ∧ L < x 3 ∧
    |M * jetProbe w b x| < 1 / 4 ∧
    |fixedGradientDelta g z x| < 1 / 2}

theorem continuous_fixedGradientDelta (g z : Point 4) :
    Continuous (fixedGradientDelta g z) := by
  exact continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).sub continuous_const)

theorem isOpen_fixedGradientRiskRegion
    (L M : ℝ) (w : Point 4) (b : ℝ) (g z : Point 4) :
    IsOpen (fixedGradientRiskRegion L M w b g z) := by
  exact (isOpen_lt continuous_const (continuous_apply 1)).and
    ((isOpen_lt continuous_const (continuous_apply 3)).and
      ((isOpen_lt (continuous_const.mul (continuous_jetProbe w b)).abs
        continuous_const).and
      (isOpen_lt (continuous_fixedGradientDelta g z).abs continuous_const)))

theorem self_mem_fixedGradientRiskRegion
    (L M : ℝ) (w : Point 4) (b : ℝ) (g z : Point 4)
    (hL1 : L < z 1) (hL3 : L < z 3) (hcenter : jetProbe w b z = 0) :
    z ∈ fixedGradientRiskRegion L M w b g z := by
  refine ⟨hL1, hL3, ?_, ?_⟩
  · rw [hcenter, mul_zero, abs_zero]
    norm_num
  · simp [fixedGradientDelta]

theorem fixedGradientActiveFamily_residual_on_region
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4)
    (t : ℝ) (x : Point 4)
    (hx : x ∈ fixedGradientRiskRegion L M w b g z) :
    (fixedGradientActiveFamily L w b M z g t).eval x - Maximum 4 x =
      fixedGradientScale t - fixedGradientDelta g z x := by
  rw [fixedGradientActiveFamily, activeAffineHat63Net_eval,
    lowerThresholdMax63_eval_of_lower_bounds L x hx.1.le hx.2.1.le,
    activeAffineHat_fixedGradient_eq w b M t g z x hx.2.2.1 hx.2.2.2]
  have hc : fixedGradientScale t ≠ 0 := ne_of_gt (fixedGradientScale_pos t)
  field_simp [hc]
  ring

theorem fixedGradientActiveFamily_error_cone
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4)
    (t : ℝ) (x : Point 4)
    (hx : x ∈ fixedGradientRiskRegion L M w b g z) :
    |t| * (1 / 2 : ℝ) ≤
      |(fixedGradientActiveFamily L w b M z g t).eval x - Maximum 4 x| := by
  rw [fixedGradientActiveFamily_residual_on_region L M w b z g t x hx]
  have hd := hx.2.2.2
  have habove : |t| + 1 / 2 <
      fixedGradientScale t - fixedGradientDelta g z x := by
    unfold fixedGradientScale
    linarith [le_abs_self (fixedGradientDelta g z x)]
  have hpos : 0 < fixedGradientScale t - fixedGradientDelta g z x := by
    linarith [abs_nonneg t]
  rw [abs_of_pos hpos]
  nlinarith [abs_nonneg t]

theorem fixedGradientActiveFamily_hasFDerivAt
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (hL1 : L < z 1) (hL3 : L < z 3)
    (hcenter : jetProbe w b z = 0) (t : ℝ) :
    HasFDerivAt (fixedGradientActiveFamily L w b M z g t).eval
      (jetInputGradientCLM g) z := by
  let c := fixedGradientScale t
  let a := fixedGradientSlope t g
  let ab := fixedGradientBias t g z
  have hc : c ≠ 0 := ne_of_gt (fixedGradientScale_pos t)
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab, fixedGradientSlope, fixedGradientBias]
    exact affineCorrection_activeAffineHat_self c g z
  have hbase := eventually_lowerThresholdMax63_eq_coord_zero L z
    h01 h02 h03 hL1 hL3
  have hhat := activeAffineHat_eventually_eq w b M a ab z hcenter ha0
  have hlocal : (fixedGradientActiveFamily L w b M z g t).eval =ᶠ[nhds z]
      prescribedJet z g (z 0 + c) := by
    filter_upwards [hbase, hhat] with x hbx hhx
    rw [fixedGradientActiveFamily, activeAffineHat63Net_eval, hbx, hhx]
    simp only [prescribedJet, affineCorrection, a, ab, fixedGradientSlope,
      fixedGradientBias, activeAffineHatSlope, activeAffineHatBias,
      coordinateZeroSlope, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
      Matrix.tail_cons, add_zero,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    field_simp [hc]
    ring
  exact (prescribedJet_hasFDerivAt z g (z 0 + c)).congr_of_eventuallyEq hlocal

/-- Coordinate-zero package: the same open positive-mass region controls the
error for every family member, while every member has the prescribed gradient
at the off-sample query. -/
theorem exists_fixedGradient_coordZero_gaussian_package
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (g : Point 4) :
    ∃ (family : ℝ → Network 4 6 3) (U : Set (Point 4)),
      IsOpen U ∧ z ∈ U ∧
      (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ t, HasFDerivAt (family t).eval (jetInputGradientCLM g) z) ∧
      (∀ t, Integrable (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      (∀ t x, x ∈ U →
        |t| * (1 / 2 : ℝ) ≤ |(family t).eval x - Maximum 4 x|) := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hL1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hL3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 2 + ∑ x in S, |fixedGradientDelta g z x|
  let family : ℝ → Network 4 6 3 := fixedGradientActiveFamily L w b M z g
  let U : Set (Point 4) := fixedGradientRiskRegion L M w b g z
  have hfit : ∀ t, family t ∈ FiniteSampleSet S (Maximum 4) := by
    intro t x hx
    have hterm : |fixedGradientDelta g z x| ≤
        ∑ y in S, |fixedGradientDelta g z y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (fixedGradientDelta g z y)) hx
    have hhat : activeAffineHat w b M (fixedGradientSlope t g)
        (fixedGradientBias t g z) x = 0 := by
      apply activeAffineHat_eq_zero_of_large
      · have hac := abs_affineCorrection_fixedGradient_le_delta t g z x
        dsimp only [M]
        linarith
      · exact hmargin' x hx
    rw [show family t = fixedGradientActiveFamily L w b M z g t from rfl,
      fixedGradientActiveFamily, activeAffineHat63Net_eval, hhat,
      mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x (hLS x hx).1 (hLS x hx).2]
  refine ⟨family, U, isOpen_fixedGradientRiskRegion L M w b g z,
    self_mem_fixedGradientRiskRegion L M w b g z hL1 hL3 hcenter',
    hfit, ?_, ?_, ?_⟩
  · intro t
    exact fixedGradientActiveFamily_hasFDerivAt L M w b z g
      h01 h02 h03 hL1 hL3 hcenter' t
  · intro t
    exact Network.integrable_sq_error_maximum_standardGaussian (family t)
  · intro t x hx
    exact fixedGradientActiveFamily_error_cone L M w b z g t x hx

/-- The coordinate-zero form already has unbounded genuine standard-Gaussian
MSE while fixing an arbitrary prescribed input gradient at the query. -/
theorem max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_coordZero
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ t, HasFDerivAt (family t).eval (jetInputGradientCLM g) z) ∧
      (∀ t, Integrable (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun t =>
        squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)) := by
  obtain ⟨family, U, hUo, hzU, hfit, hderiv, hint, herror⟩ :=
    exists_fixedGradient_coordZero_gaussian_package S z hzS h01 h02 h03 g
  refine ⟨family, hfit, hderiv, hint, ?_⟩
  exact squaredRisk_error_cone_not_bddAbove hUo.measurableSet
    (standardGaussian_open_pos 4 U hUo ⟨z, hzU⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) herror hint

/-- At every off-sample query with a unique MAX4 winner, every prescribed
input gradient occurs throughout one exact finite-sample `(6,3)` family whose
genuine standard-Gaussian MSE is unbounded. -/
theorem max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ t, HasFDerivAt (family t).eval (jetInputGradientCLM g) z) ∧
      (∀ t, Integrable (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun t =>
        squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_permutation_coordZero_uniqueMaximum z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  obtain ⟨base, U', hU'o, hzU', hfit, hderiv, _hint, herror⟩ :=
    exists_fixedGradient_coordZero_gaussian_package
      S' z' hzS' hp1 hp2 hp3 g'
  let family : ℝ → Network 4 6 3 := fun t => Fiber.permuteInputs (base t) p
  let U : Set (Point 4) := (permutePoint p) ⁻¹' U'
  have hpcont : Continuous (permutePoint p) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (permutePoint_hasFDerivAt p x).continuousAt
  have hUo : IsOpen U := hU'o.preimage hpcont
  have hzU : z ∈ U := hzU'
  have hfit' : ∀ t, family t ∈ FiniteSampleSet S (Maximum 4) := by
    intro t
    exact (permuteInputs_mem_finiteSampleMaxSet_iff S (base t) p).mpr (hfit t)
  have hderiv' : ∀ t,
      HasFDerivAt (family t).eval (jetInputGradientCLM g) z := by
    intro t
    have hcomp := (hderiv t).comp z (permutePoint_hasFDerivAt p z)
    have htransport : HasFDerivAt (family t).eval
        ((jetInputGradientCLM g').comp (permutePointCLM p)) z := by
      apply hcomp.congr_of_eventuallyEq
      exact Filter.eventually_of_forall fun x => by
        dsimp only [family]
        rw [Fiber.permuteInputs_eval]
        rfl
    rw [jetInputGradientCLM_comp_permutePointCLM p g] at htransport
    exact htransport
  have hint' : ∀ t, Integrable
      (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
      (standardGaussian 4) := fun t =>
    Network.integrable_sq_error_maximum_standardGaussian (family t)
  have herror' : ∀ t x, x ∈ U →
      |t| * (1 / 2 : ℝ) ≤ |(family t).eval x - Maximum 4 x| := by
    intro t x hx
    have h := herror t (permutePoint p x) hx
    have hmaxeq : Maximum 4 (permutePoint p x) = Maximum 4 x :=
      Fiber.maximum_permute p.symm x
    dsimp only [family]
    rw [Fiber.permuteInputs_eval]
    change |t| * (1 / 2 : ℝ) ≤
      |(base t).eval (permutePoint p x) - Maximum 4 x|
    simpa only [hmaxeq] using h
  refine ⟨family, hfit', hderiv', hint', ?_⟩
  exact squaredRisk_error_cone_not_bddAbove hUo.measurableSet
    (standardGaussian_open_pos 4 U hUo ⟨z, hzU⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) herror' hint'

#check @max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_coordZero
#check @max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient
#print axioms max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_coordZero
#print axioms max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient

end MaxCaterpillar.FiniteSampleFiber
