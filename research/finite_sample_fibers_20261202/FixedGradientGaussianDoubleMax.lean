import research.finite_sample_fibers_20261202.ActiveFeatureHatJetAtMostTwoMax
import research.finite_sample_fibers_20261202.FixedGradientGaussian
import Mathlib.Tactic

/-! # Fixed-gradient Gaussian-risk escape at a double MAX4 winner -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier MeasureTheory Set

def doubleMaxGradientSum (g z x : Point 4) : ℝ :=
  ∑ i, g i * (x i - z i)

def fixedGradientDoubleMaxSlope (t : ℝ) (g : Point 4) : Point 4 :=
  doubleMaxAffineSlope (fixedGradientScale t) g

def fixedGradientDoubleMaxBias (t : ℝ) (g z : Point 4) : ℝ :=
  doubleMaxAffineBias (fixedGradientScale t) g z

def fixedGradientDoubleMaxCoreCoeffs (t : ℝ) : Fin 4 → ℝ :=
  doubleMaxCoreCoeffs (fixedGradientScale t)

def fixedGradientDoubleMaxCoreBias (L t : ℝ) (z : Point 4) : ℝ :=
  doubleMaxCoreBias L (fixedGradientScale t) z

noncomputable def fixedGradientDoubleMaxFamily
    (L : ℝ) (w : Point 4) (b M : ℝ) (z g : Point 4)
    (t : ℝ) : Network 4 6 3 :=
  activeFeatureHat63Net L w b M
    (fixedGradientDoubleMaxSlope t g)
    (fixedGradientDoubleMaxBias t g z)
    (fixedGradientDoubleMaxCoreCoeffs t)
    (fixedGradientDoubleMaxCoreBias L t z)
    (fixedGradientScale t)

theorem affineCorrection_fixedGradientDoubleMax
    (t : ℝ) (g z x : Point 4) :
    affineCorrection (fixedGradientDoubleMaxSlope t g)
        (fixedGradientDoubleMaxBias t g z) x =
      -doubleMaxGradientSum g z x / (2 * fixedGradientScale t) := by
  unfold fixedGradientDoubleMaxSlope fixedGradientDoubleMaxBias
  exact affineCorrection_doubleMax (fixedGradientScale t)
    (ne_of_gt (fixedGradientScale_pos t)) g z x

theorem coreFeatureCorrection_fixedGradientDoubleMax
    (L t : ℝ) (z x : Point 4) :
    coreFeatureCorrection L (fixedGradientDoubleMaxCoreCoeffs t)
        (fixedGradientDoubleMaxCoreBias L t z) x =
      -(maxPairA L x - maxPairA L z) / fixedGradientScale t := by
  unfold fixedGradientDoubleMaxCoreCoeffs fixedGradientDoubleMaxCoreBias
  exact coreFeatureCorrection_doubleMax L (fixedGradientScale t)
    (ne_of_gt (fixedGradientScale_pos t)) z x

theorem abs_affineCorrection_fixedGradientDoubleMax_le
    (t : ℝ) (g z x : Point 4) :
    |affineCorrection (fixedGradientDoubleMaxSlope t g)
        (fixedGradientDoubleMaxBias t g z) x| ≤
      |doubleMaxGradientSum g z x| / 2 := by
  rw [affineCorrection_fixedGradientDoubleMax, abs_div, abs_neg,
    abs_of_pos (mul_pos (by norm_num) (fixedGradientScale_pos t))]
  have hc := fixedGradientScale_ge_one t
  gcongr
  nlinarith

theorem abs_coreFeatureCorrection_fixedGradientDoubleMax_le
    (L t : ℝ) (z x : Point 4) :
    |coreFeatureCorrection L (fixedGradientDoubleMaxCoreCoeffs t)
        (fixedGradientDoubleMaxCoreBias L t z) x| ≤
      |maxPairA L x - maxPairA L z| := by
  rw [coreFeatureCorrection_fixedGradientDoubleMax, abs_div, abs_neg,
    abs_of_pos (fixedGradientScale_pos t)]
  apply (div_le_iff (fixedGradientScale_pos t)).2
  have hc := fixedGradientScale_ge_one t
  have hA := abs_nonneg (maxPairA L x - maxPairA L z)
  nlinarith

theorem activeFeatureHat_fixedGradientDoubleMax_eq
    (L : ℝ) (w : Point 4) (b M t : ℝ) (g z x : Point 4)
    (hprobe : |M * jetProbe w b x| < 1 / 4)
    (hgradient : |doubleMaxGradientSum g z x| < 1 / 4)
    (hpair : |maxPairA L x - maxPairA L z| < 1 / 4) :
    activeFeatureHat L w b M
        (fixedGradientDoubleMaxSlope t g)
        (fixedGradientDoubleMaxBias t g z)
        (fixedGradientDoubleMaxCoreCoeffs t)
        (fixedGradientDoubleMaxCoreBias L t z) x =
      1 - (maxPairA L x - maxPairA L z) / fixedGradientScale t +
        doubleMaxGradientSum g z x / fixedGradientScale t := by
  let ac := affineCorrection (fixedGradientDoubleMaxSlope t g)
    (fixedGradientDoubleMaxBias t g z) x
  let kc := coreFeatureCorrection L (fixedGradientDoubleMaxCoreCoeffs t)
    (fixedGradientDoubleMaxCoreBias L t z) x
  have hac : |ac| < 1 / 8 := by
    have hle := abs_affineCorrection_fixedGradientDoubleMax_le t g z x
    dsimp only [ac]
    linarith
  have hkc : |kc| < 1 / 4 := by
    have hle := abs_coreFeatureCorrection_fixedGradientDoubleMax_le L t z x
    dsimp only [kc]
    linarith
  have hp := abs_lt.mp hprobe
  have ha := abs_lt.mp hac
  have hk := abs_lt.mp hkc
  have hplus : 0 ≤ 1 + M * jetProbe w b x + ac := by linarith
  have hminus : 0 ≤ 1 - M * jetProbe w b x + ac := by linarith
  have houter : 0 ≤
      3 + kc - (1 + M * jetProbe w b x + ac) -
        (1 - M * jetProbe w b x + ac) := by linarith
  rw [activeFeatureHat,
    show coreFeatureCorrection L (fixedGradientDoubleMaxCoreCoeffs t)
      (fixedGradientDoubleMaxCoreBias L t z) x = kc from rfl,
    show affineCorrection (fixedGradientDoubleMaxSlope t g)
      (fixedGradientDoubleMaxBias t g z) x = ac from rfl,
    relu_of_nonneg hplus, relu_of_nonneg hminus, relu_of_nonneg houter]
  rw [show ac = -doubleMaxGradientSum g z x /
      (2 * fixedGradientScale t) by
        exact affineCorrection_fixedGradientDoubleMax t g z x,
    show kc = -(maxPairA L x - maxPairA L z) /
      fixedGradientScale t by
        exact coreFeatureCorrection_fixedGradientDoubleMax L t z x]
  field_simp [ne_of_gt (fixedGradientScale_pos t)]
  ring

def fixedGradientDoubleMaxRiskRegion
    (L M : ℝ) (w : Point 4) (b : ℝ) (g z : Point 4) : Set (Point 4) :=
  {x | L < x 1 ∧ L < x 3 ∧
    |M * jetProbe w b x| < 1 / 4 ∧
    |doubleMaxGradientSum g z x| < 1 / 4 ∧
    |maxPairA L x - maxPairA L z| < 1 / 4}

theorem continuous_doubleMaxGradientSum (g z : Point 4) :
    Continuous (doubleMaxGradientSum g z) := by
  exact continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).sub continuous_const)

theorem continuous_maxPairA (L : ℝ) : Continuous (maxPairA L) := by
  exact (continuous_relu.comp ((continuous_apply 0).sub (continuous_apply 1))).add
    (continuous_relu.comp ((continuous_apply 1).sub continuous_const))

theorem isOpen_fixedGradientDoubleMaxRiskRegion
    (L M : ℝ) (w : Point 4) (b : ℝ) (g z : Point 4) :
    IsOpen (fixedGradientDoubleMaxRiskRegion L M w b g z) := by
  exact (isOpen_lt continuous_const (continuous_apply 1)).and
    ((isOpen_lt continuous_const (continuous_apply 3)).and
      ((isOpen_lt (continuous_const.mul (continuous_jetProbe w b)).abs
        continuous_const).and
      ((isOpen_lt (continuous_doubleMaxGradientSum g z).abs continuous_const).and
      (isOpen_lt ((continuous_maxPairA L).sub continuous_const).abs
        continuous_const))))

theorem self_mem_fixedGradientDoubleMaxRiskRegion
    (L M : ℝ) (w : Point 4) (b : ℝ) (g z : Point 4)
    (hL1 : L < z 1) (hL3 : L < z 3) (hcenter : jetProbe w b z = 0) :
    z ∈ fixedGradientDoubleMaxRiskRegion L M w b g z := by
  refine ⟨hL1, hL3, ?_, ?_, ?_⟩
  · rw [hcenter, mul_zero, abs_zero]
    norm_num
  · simp [doubleMaxGradientSum]
  · simp

theorem fixedGradientDoubleMaxFamily_residual_on_region
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4)
    (t : ℝ) (x : Point 4)
    (hx : x ∈ fixedGradientDoubleMaxRiskRegion L M w b g z) :
    (fixedGradientDoubleMaxFamily L w b M z g t).eval x - Maximum 4 x =
      fixedGradientScale t -
        ((maxPairA L x - maxPairA L z) - doubleMaxGradientSum g z x) := by
  rw [fixedGradientDoubleMaxFamily, activeFeatureHat63Net_eval,
    lowerThresholdMax63_eval_of_lower_bounds L x hx.1.le hx.2.1.le,
    activeFeatureHat_fixedGradientDoubleMax_eq L w b M t g z x
      hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2]
  have hc : fixedGradientScale t ≠ 0 := ne_of_gt (fixedGradientScale_pos t)
  field_simp [hc]
  ring

theorem fixedGradientDoubleMaxFamily_error_cone
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4)
    (t : ℝ) (x : Point 4)
    (hx : x ∈ fixedGradientDoubleMaxRiskRegion L M w b g z) :
    |t| * (1 / 2 : ℝ) ≤
      |(fixedGradientDoubleMaxFamily L w b M z g t).eval x - Maximum 4 x| := by
  rw [fixedGradientDoubleMaxFamily_residual_on_region L M w b z g t x hx]
  have hpair := hx.2.2.2.2
  have hgradient := hx.2.2.2.1
  have hdelta :
      |(maxPairA L x - maxPairA L z) - doubleMaxGradientSum g z x| < 1 / 2 :=
    (abs_sub _ _).trans_lt (by linarith)
  have habove : |t| + 1 / 2 < fixedGradientScale t -
      ((maxPairA L x - maxPairA L z) - doubleMaxGradientSum g z x) := by
    unfold fixedGradientScale
    linarith [le_abs_self
      ((maxPairA L x - maxPairA L z) - doubleMaxGradientSum g z x)]
  have hpos : 0 < fixedGradientScale t -
      ((maxPairA L x - maxPairA L z) - doubleMaxGradientSum g z x) := by
    linarith [abs_nonneg t]
  rw [abs_of_pos hpos]
  nlinarith [abs_nonneg t]

theorem fixedGradientDoubleMaxFamily_hasFDerivAt
    (L M : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4)
    (h01 : z 0 = z 1) (h20 : z 2 < z 0) (h30 : z 3 < z 0)
    (hL1 : L < z 1) (hL3 : L < z 3)
    (hcenter : jetProbe w b z = 0) (t : ℝ) :
    HasFDerivAt (fixedGradientDoubleMaxFamily L w b M z g t).eval
      (jetInputGradientCLM g) z := by
  let c := fixedGradientScale t
  let a := fixedGradientDoubleMaxSlope t g
  let ab := fixedGradientDoubleMaxBias t g z
  let k := fixedGradientDoubleMaxCoreCoeffs t
  let kb := fixedGradientDoubleMaxCoreBias L t z
  have hc : c ≠ 0 := ne_of_gt (fixedGradientScale_pos t)
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, h01, max_self]
    rw [max_eq_left]
    exact max_le (by linarith) (by linarith)
  have hbase := eventually_lowerThresholdMax63_eq_pairA L z
    h01 h20 h30 hL1 hL3
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab, fixedGradientDoubleMaxSlope, fixedGradientDoubleMaxBias]
    exact affineCorrection_doubleMax_self c g z
  have hk0 : coreFeatureCorrection L k kb z = 0 := by
    dsimp only [k, kb, fixedGradientDoubleMaxCoreCoeffs,
      fixedGradientDoubleMaxCoreBias]
    rw [coreFeatureCorrection_doubleMax L c hc z z]
    ring
  have hhat := activeFeatureHat_eventually_eq
    L w b M a ab k kb z hcenter ha0 hk0
  have hlocal : (fixedGradientDoubleMaxFamily L w b M z g t).eval =ᶠ[nhds z]
      prescribedJet z g (Maximum 4 z + c) := by
    filter_upwards [hbase, hhat] with x hbx hhx
    rw [fixedGradientDoubleMaxFamily, activeFeatureHat63Net_eval, hbx, hhx]
    have hkx : coreFeatureCorrection L k kb x =
        -(maxPairA L x - maxPairA L z) / c := by
      dsimp only [k, kb, fixedGradientDoubleMaxCoreCoeffs,
        fixedGradientDoubleMaxCoreBias]
      exact coreFeatureCorrection_doubleMax L c hc z x
    rw [hkx]
    have hax : affineCorrection a ab x =
        -doubleMaxGradientSum g z x / (2 * c) := by
      dsimp only [a, ab, fixedGradientDoubleMaxSlope, fixedGradientDoubleMaxBias]
      exact affineCorrection_doubleMax c hc g z x
    rw [hax]
    simp only [prescribedJet, doubleMaxGradientSum]
    have hAz : maxPairA L z + L = z 0 := by
      rw [maxPairA, h01, sub_self,
        relu_of_nonneg (by linarith : 0 ≤ z 1 - L)]
      norm_num [relu]
    have hvalue : maxPairA L z + L + c = Maximum 4 z + c := by
      rw [hmaxz, hAz]
    convert doubleMax_local_algebra c (maxPairA L x) (maxPairA L z)
      L (Maximum 4 z + c) (∑ i, g i * (x i - z i)) hc hvalue using 1
    all_goals ring
  exact (prescribedJet_hasFDerivAt z g (Maximum 4 z + c)).congr_of_eventuallyEq hlocal

/-- Coordinate form of fixed-gradient Gaussian-risk escape at an exact
double maximum. -/
theorem exists_fixedGradient_coordZeroOneDoubleMax_gaussian_package
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 0 = z 1) (h20 : z 2 < z 0) (h30 : z 3 < z 0)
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
  let M : ℝ := 2 + ∑ x in S,
    (|doubleMaxGradientSum g z x| + |maxPairA L x - maxPairA L z|)
  let family : ℝ → Network 4 6 3 :=
    fixedGradientDoubleMaxFamily L w b M z g
  let U : Set (Point 4) := fixedGradientDoubleMaxRiskRegion L M w b g z
  have hfit : ∀ t, family t ∈ FiniteSampleSet S (Maximum 4) := by
    intro t x hx
    have hterm : |doubleMaxGradientSum g z x| +
        |maxPairA L x - maxPairA L z| ≤
        ∑ y in S, (|doubleMaxGradientSum g z y| +
          |maxPairA L y - maxPairA L z|) :=
      Finset.single_le_sum (fun y _ => add_nonneg
        (abs_nonneg (doubleMaxGradientSum g z y))
        (abs_nonneg (maxPairA L y - maxPairA L z))) hx
    have hhat : activeFeatureHat L w b M
        (fixedGradientDoubleMaxSlope t g)
        (fixedGradientDoubleMaxBias t g z)
        (fixedGradientDoubleMaxCoreCoeffs t)
        (fixedGradientDoubleMaxCoreBias L t z) x = 0 := by
      apply activeFeatureHat_eq_zero_of_large
      · have ha := abs_affineCorrection_fixedGradientDoubleMax_le t g z x
        have hk := abs_coreFeatureCorrection_fixedGradientDoubleMax_le L t z x
        have hG : 0 ≤ |doubleMaxGradientSum g z x| := abs_nonneg _
        dsimp only [M]
        linarith
      · exact hmargin' x hx
    rw [show family t = fixedGradientDoubleMaxFamily L w b M z g t from rfl,
      fixedGradientDoubleMaxFamily, activeFeatureHat63Net_eval, hhat,
      mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x (hLS x hx).1 (hLS x hx).2]
  refine ⟨family, U, isOpen_fixedGradientDoubleMaxRiskRegion L M w b g z,
    self_mem_fixedGradientDoubleMaxRiskRegion L M w b g z hL1 hL3 hcenter',
    hfit, ?_, ?_, ?_⟩
  · intro t
    exact fixedGradientDoubleMaxFamily_hasFDerivAt L M w b z g
      h01 h20 h30 hL1 hL3 hcenter' t
  · intro t
    exact Network.integrable_sq_error_maximum_standardGaussian (family t)
  · intro t x hx
    exact fixedGradientDoubleMaxFamily_error_cone L M w b z g t x hx

theorem max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_coordDoubleMax
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 0 = z 1) (h20 : z 2 < z 0) (h30 : z 3 < z 0)
    (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ t, HasFDerivAt (family t).eval (jetInputGradientCLM g) z) ∧
      (∀ t, Integrable (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun t =>
        squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)) := by
  obtain ⟨family, U, hUo, hzU, hfit, hderiv, hint, herror⟩ :=
    exists_fixedGradient_coordZeroOneDoubleMax_gaussian_package
      S z hzS h01 h20 h30 g
  refine ⟨family, hfit, hderiv, hint, ?_⟩
  exact squaredRisk_error_cone_not_bddAbove hUo.measurableSet
    (standardGaussian_open_pos 4 U hUo ⟨z, hzU⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) herror hint

theorem max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_exactlyTwoMaxima
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasExactlyTwoMaxima z) (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ t, HasFDerivAt (family t).eval (jetInputGradientCLM g) z) ∧
      (∀ t, Integrable (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun t =>
        squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)) := by
  obtain ⟨p, hp01, hp2, hp3⟩ :=
    exists_permutation_coordZeroOne_exactlyTwoMaxima z hmax
  let S' := permuteSample p S
  let z' := permutePoint p z
  let g' := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  obtain ⟨base, U', hU'o, hzU', hfit, hderiv, _hint, herror⟩ :=
    exists_fixedGradient_coordZeroOneDoubleMax_gaussian_package
      S' z' hzS' hp01 hp2 hp3 g'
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

theorem max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_atMostTwoMaximizers
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasAtMostTwoMaximizers z) (g : Point 4) :
    ∃ family : ℝ → Network 4 6 3,
      (∀ t, family t ∈ FiniteSampleSet S (Maximum 4)) ∧
      (∀ t, HasFDerivAt (family t).eval (jetInputGradientCLM g) z) ∧
      (∀ t, Integrable (fun x => ((family t).eval x - Maximum 4 x) ^ 2)
        (standardGaussian 4)) ∧
      ¬ BddAbove (Set.range fun t =>
        squaredRisk (standardGaussian 4) (family t).eval (Maximum 4)) := by
  rcases hmax with hunique | hdouble
  · exact max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient
      S z hzS hunique g
  · exact max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_exactlyTwoMaxima
      S z hzS hdouble g

#check @max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_coordDoubleMax
#check @max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_exactlyTwoMaxima
#check @max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_atMostTwoMaximizers
#print axioms max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_coordDoubleMax
#print axioms max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_exactlyTwoMaxima
#print axioms max4_minimal_finite_gaussian_MSE_unbounded_fixedGradient_atMostTwoMaximizers

end MaxCaterpillar.FiniteSampleFiber
