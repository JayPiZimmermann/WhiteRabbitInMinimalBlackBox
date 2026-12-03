import research.unique_activehat_simplification_20261203.UniqueActiveHatMinimalFull
import Mathlib.Tactic

/-!
# A two-level affine hat at widths `(6,4)`

Two outer thresholds remove the division by the requested output offset in
the minimal `(6,3)` active-hat proof.  This gives every prescribed affine
query germ at a unique MAX4 input, including the correct query value, while
preserving complete MAX4 germs on an arbitrary finite sample.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.TwoLevelHat64

open BigOperators Filter Frontier

def secondActiveAffineHat (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  relu (4 - relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
    relu (1 - M * jetProbe w b x + affineCorrection a ab x))

def centeredHalfSlope (g : Point 4) : Point 4 :=
  fun i => (coordinateZeroSlope i - g i) / 2

def centeredHalfBias (g z : Point 4) : ℝ :=
  -∑ i, centeredHalfSlope g i * z i

theorem affineCorrection_centeredHalf_self (g z : Point 4) :
    affineCorrection (centeredHalfSlope g) (centeredHalfBias g z) z = 0 := by
  simp [affineCorrection, centeredHalfBias]

noncomputable def twoLevelHat64Net
    (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab c : ℝ) : Network 4 6 4 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], fun i => M * w i + a i, fun i => -M * w i + a i]
  b₁ := ![0, -L, 0, -L, 1 + M * b + ab, 1 - M * b + ab]
  W₂ := ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, -1, -1], ![0, 0, 0, 0, -1, -1]]
  b₂ := ![0, 0, 3, 4]
  w₃ := ![1, 1, 2 - c, c - 1]
  b₃ := L

theorem twoLevelHat64Net_eval
    (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab c : ℝ) (x : Point 4) :
    (twoLevelHat64Net L w b M a ab c).eval x =
      (lowerThresholdMax63 L).eval x +
        (2 - c) * activeAffineHat w b M a ab x +
        (c - 1) * secondActiveAffineHat w b M a ab x := by
  have hplus :
      (M * w 0 + a 0) * x 0 + ((M * w 1 + a 1) * x 1 +
        ((M * w 2 + a 2) * x 2 + (M * w 3 + a 3) * x 3)) +
          (1 + M * b + ab) =
        1 + M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  have hminus :
      (-M * w 0 + a 0) * x 0 + ((-M * w 1 + a 1) * x 1 +
        ((-M * w 2 + a 2) * x 2 + (-M * w 3 + a 3) * x 3)) +
          (1 - M * b + ab) =
        1 - M * jetProbe w b x + affineCorrection a ab x := by
    simp only [jetProbe, affineCorrection, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring
  simp only [Network.eval, twoLevelHat64Net, lowerThresholdMax63,
    activeAffineHat, secondActiveAffineHat, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hplus, hminus]
  ring

/-- Both outer thresholds vanish on a neighborhood of a sufficiently
separated sample. -/
theorem twoLevelHats_eventually_zero
    (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ) (x : Point 4)
    (hM : 3 + |affineCorrection a ab x| < M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    activeAffineHat w b M a ab =ᶠ[nhds x] 0 ∧
      secondActiveAffineHat w b M a ab =ᶠ[nhds x] 0 := by
  have hM0 : 0 ≤ M := by
    linarith [abs_nonneg (affineCorrection a ab x)]
  have houter :
      4 - relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
        relu (1 - M * jetProbe w b x + affineCorrection a ab x) < 0 := by
    rcases le_total 0 (jetProbe w b x) with hq | hq
    · have hq1 : 1 ≤ jetProbe w b x := by
        simpa [abs_of_nonneg hq] using hsep
      have hmul := mul_le_mul_of_nonneg_left hq1 hM0
      have hraw : 4 < 1 + M * jetProbe w b x + affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x)]
      have hrelu : 1 + M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 + M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 - M * jetProbe w b x + affineCorrection a ab x)]
    · have hq1 : 1 ≤ -jetProbe w b x := by
        simpa [abs_of_nonpos hq] using hsep
      have hmul := mul_le_mul_of_nonneg_left hq1 hM0
      have hraw : 4 < 1 - M * jetProbe w b x + affineCorrection a ab x := by
        linarith [neg_le_abs_self (affineCorrection a ab x)]
      have hrelu : 1 - M * jetProbe w b x + affineCorrection a ab x ≤
          relu (1 - M * jetProbe w b x + affineCorrection a ab x) :=
        le_max_right _ _
      linarith [relu_nonneg
        (1 + M * jetProbe w b x + affineCorrection a ab x)]
  have hcont : Continuous (fun y : Point 4 =>
      4 - relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
        relu (1 - M * jetProbe w b y + affineCorrection a ab y)) := by
    have ha : Continuous (affineCorrection a ab) :=
      (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const
    exact (continuous_const.sub (continuous_relu.comp
      ((continuous_const.add
        (continuous_const.mul (continuous_jetProbe w b))).add ha))).sub
      (continuous_relu.comp
        ((continuous_const.sub
          (continuous_const.mul (continuous_jetProbe w b))).add ha))
  have hev : ∀ᶠ y in nhds x,
      4 - relu (1 + M * jetProbe w b y + affineCorrection a ab y) -
        relu (1 - M * jetProbe w b y + affineCorrection a ab y) < 0 :=
    hcont.continuousAt.eventually_lt continuousAt_const houter
  constructor
  · filter_upwards [hev] with y hy
    change activeAffineHat w b M a ab y = (0 : ℝ)
    rw [activeAffineHat, relu_of_nonpos]
    linarith
  · filter_upwards [hev] with y hy
    change secondActiveAffineHat w b M a ab y = (0 : ℝ)
    rw [secondActiveAffineHat, relu_of_nonpos hy.le]

/-- Near a centered query the second level differs from the first by one. -/
theorem secondActiveAffineHat_eventually_eq
    (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ) (z : Point 4)
    (hprobe : jetProbe w b z = 0) (ha : affineCorrection a ab z = 0) :
    secondActiveAffineHat w b M a ab =ᶠ[nhds z]
      fun x => 2 - 2 * affineCorrection a ab x := by
  have hfirst := activeAffineHat_eventually_eq w b M a ab z hprobe ha
  have hpositive : ∀ᶠ x in nhds z,
      0 < 1 - 2 * affineCorrection a ab x := by
    have hc : Continuous (fun x : Point 4 =>
        1 - 2 * affineCorrection a ab x) :=
      continuous_const.sub (continuous_const.mul
        ((continuous_finset_sum _ fun i _ =>
          continuous_const.mul (continuous_apply i)).add continuous_const))
    exact continuousAt_const.eventually_lt hc.continuousAt (by rw [ha]; norm_num)
  filter_upwards [hfirst, hpositive] with x hx hpos
  unfold activeAffineHat at hx
  unfold secondActiveAffineHat
  let p := relu (1 + M * jetProbe w b x + affineCorrection a ab x)
  let m := relu (1 - M * jetProbe w b x + affineCorrection a ab x)
  change relu (3 - p - m) = 1 - 2 * affineCorrection a ab x at hx
  change relu (4 - p - m) = 2 - 2 * affineCorrection a ab x
  have harg : 0 < 3 - p - m := by
    by_contra hn
    have hz : relu (3 - p - m) = 0 := relu_of_nonpos (le_of_not_gt hn)
    rw [hz] at hx
    linarith
  rw [relu_of_nonneg harg.le] at hx
  rw [relu_of_nonneg (by linarith : 0 ≤ 4 - p - m)]
  linarith

theorem coordZero_add_twoLevelHats_eq_prescribedJet
    (c : ℝ) (z g : Point 4) :
    (fun x : Point 4 =>
      x 0 + (2 - c) * (1 - 2 * affineCorrection
        (centeredHalfSlope g) (centeredHalfBias g z) x) +
      (c - 1) * (2 - 2 * affineCorrection
        (centeredHalfSlope g) (centeredHalfBias g z) x)) =
      prescribedJet z g (z 0 + c) := by
  funext x
  simp only [prescribedJet, affineCorrection, centeredHalfSlope,
    centeredHalfBias, coordinateZeroSlope, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, add_zero,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  ring

theorem exists_coordZeroUniqueMax_twoLevel_full_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (o : ℝ) (g : Point 4) :
    ∃ net : Network 4 6 4,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  let c : ℝ := o - z 0
  let a : Point 4 := centeredHalfSlope g
  let ab : ℝ := centeredHalfBias g z
  obtain ⟨L0, hL0⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L0 - 1
  have hLS : ∀ x ∈ S, L < x 1 ∧ L < x 3 := by
    intro x hx
    have h := hL0 x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL0 z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 4 + ∑ x in S, |affineCorrection a ab x|
  let net : Network 4 6 4 := twoLevelHat64Net L w b M a ab c
  have hsample : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hterm : |affineCorrection a ab x| ≤
        ∑ y in S, |affineCorrection a ab y| :=
      Finset.single_le_sum
        (fun y _ => abs_nonneg (affineCorrection a ab y)) hx
    have hstrict : 3 + |affineCorrection a ab x| < M := by
      dsimp only [M]
      linarith
    have hhats := twoLevelHats_eventually_zero
      w b M a ab x hstrict (hmargin' x hx)
    have hbase := UniqueActiveHatMinimal.lowerThresholdMax63_eventually_maximum
      L x (hLS x hx).1 (hLS x hx).2
    filter_upwards [hbase, hhats.1, hhats.2] with y hby hh1 hh2
    change activeAffineHat w b M a ab y = (0 : ℝ) at hh1
    change secondActiveAffineHat w b M a ab y = (0 : ℝ) at hh2
    rw [show net = twoLevelHat64Net L w b M a ab c from rfl,
      twoLevelHat64Net_eval, hby, hh1, hh2]
    ring
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    exact (hsample x hx).self_of_nhds
  have hbase := eventually_lowerThresholdMax63_eq_coord_zero L z
    h01 h02 h03 hLz1 hLz3
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_centeredHalf_self g z
  have hhat1 := activeAffineHat_eventually_eq w b M a ab z hcenter' ha0
  have hhat2 := secondActiveAffineHat_eventually_eq w b M a ab z hcenter' ha0
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbase, hhat1, hhat2] with x hbx hh1 hh2
    rw [show net = twoLevelHat64Net L w b M a ab c from rfl,
      twoLevelHat64Net_eval, hbx, hh1, hh2]
    have heq := congrFun (coordZero_add_twoLevelHats_eq_prescribedJet c z g) x
    have hvalue : z 0 + c = o := by dsimp only [c]; ring
    simpa only [a, ab, hvalue] using heq
  refine ⟨net, hfit, hsample, hlocal, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

theorem permuteInputs_preserves_sample_germ64
    (base : Network 4 6 4) (p : Equiv.Perm (Fin 4)) (x : Point 4)
    (hbase : base.eval =ᶠ[nhds (permutePoint p x)] Maximum 4) :
    (Fiber.permuteInputs base p).eval =ᶠ[nhds x] Maximum 4 := by
  have hperm : Tendsto (permutePoint p) (nhds x)
      (nhds (permutePoint p x)) :=
    (permutePoint_hasFDerivAt p x).continuousAt
  filter_upwards [hperm.eventually hbase] with y hy
  rw [Fiber.permuteInputs_eval]
  change base.eval (permutePoint p y) = Maximum 4 y
  rw [hy]
  exact Fiber.maximum_permute p.symm y

theorem exists_uniqueMaximum_twoLevel_full_sample_germs
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (hmax : HasUniqueMaximum z) (o : ℝ) (g : Point 4) :
    ∃ net : Network 4 6 4,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      (∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4) ∧
      net.eval =ᶠ[nhds z] prescribedJet z g o ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  obtain ⟨p, hp1, hp2, hp3⟩ :=
    exists_permutation_coordZero_uniqueMaximum z hmax
  let S' : Finset (Point 4) := permuteSample p S
  let z' : Point 4 := permutePoint p z
  let g' : Point 4 := permutePoint p g
  have hzS' : z' ∉ S' := by
    intro hzmem
    obtain ⟨x, hx, hpx⟩ := (mem_permuteSample p S z').mp hzmem
    have hxz : x = z := permutePoint_injective p hpx
    exact hzS (hxz ▸ hx)
  obtain ⟨base, hfit, hgerms, hlocal, _hvalue, _hderiv⟩ :=
    exists_coordZeroUniqueMax_twoLevel_full_sample_germs
      S' z' hzS' hp1 hp2 hp3 o g'
  let net : Network 4 6 4 := Fiber.permuteInputs base p
  have hfit' : net ∈ FiniteSampleSet S (Maximum 4) :=
    (permuteInputs_mem_finiteSampleMaxSet_iff S base p).mpr hfit
  have hgerms' : ∀ x ∈ S, net.eval =ᶠ[nhds x] Maximum 4 := by
    intro x hx
    have hmem : permutePoint p x ∈ S' :=
      (mem_permuteSample p S (permutePoint p x)).mpr ⟨x, hx, rfl⟩
    exact permuteInputs_preserves_sample_germ64 base p x
      (hgerms (permutePoint p x) hmem)
  have hlocal' : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    have hperm : Tendsto (permutePoint p) (nhds z) (nhds z') :=
      (permutePoint_hasFDerivAt p z).continuousAt
    filter_upwards [hperm.eventually hlocal] with x hx
    dsimp only [net]
    rw [Fiber.permuteInputs_eval]
    change base.eval (permutePoint p x) = prescribedJet z g o x
    rw [hx]
    unfold prescribedJet
    simp only [permutePoint]
    congr 1
    exact Equiv.sum_comp p.symm (fun i => g i * (x i - z i))
  exact ⟨net, hfit', hgerms', hlocal',
    by rw [hlocal'.self_of_nhds, prescribedJet_self],
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal'⟩

#check @exists_coordZeroUniqueMax_twoLevel_full_sample_germs
#check @exists_uniqueMaximum_twoLevel_full_sample_germs

#print axioms exists_coordZeroUniqueMax_twoLevel_full_sample_germs
#print axioms exists_uniqueMaximum_twoLevel_full_sample_germs

end MaxCaterpillar.FiniteSampleFiber.TwoLevelHat64
