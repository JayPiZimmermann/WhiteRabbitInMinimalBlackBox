import research.finite_sample_fibers_20261202.Same63JetGeneric
import Mathlib.Tactic

/-! # An affine-carrying two-gate hat in the same `(6,3)` architecture -/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def affineCorrection (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  (∑ i, a i * x i) + ab

def activeAffineHat (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab : ℝ) (x : Point 4) : ℝ :=
  relu (3 - relu (1 + M * jetProbe w b x + affineCorrection a ab x) -
    relu (1 - M * jetProbe w b x + affineCorrection a ab x))

noncomputable def activeAffineHat63Net
    (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab c : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], fun i => M * w i + a i, fun i => -M * w i + a i]
  b₁ := ![0, -L, 0, -L, 1 + M * b + ab, 1 - M * b + ab]
  W₂ := ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, -1, -1]]
  b₂ := ![0, 0, 3]
  w₃ := ![1, 1, c]
  b₃ := L

theorem activeAffineHat63Net_eval
    (L : ℝ) (w : Point 4) (b M : ℝ)
    (a : Point 4) (ab c : ℝ) (x : Point 4) :
    (activeAffineHat63Net L w b M a ab c).eval x =
      (lowerThresholdMax63 L).eval x + c * activeAffineHat w b M a ab x := by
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
  simp only [Network.eval, activeAffineHat63Net, lowerThresholdMax63,
    activeAffineHat, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  rw [hplus, hminus]
  ring

theorem activeAffineHat_eq_zero_of_large
    (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ) (x : Point 4)
    (hM : 2 + |affineCorrection a ab x| ≤ M)
    (hsep : 1 ≤ |jetProbe w b x|) :
    activeAffineHat w b M a ab x = 0 := by
  have hM0 : 0 ≤ M := by linarith [abs_nonneg (affineCorrection a ab x)]
  rcases le_total 0 (jetProbe w b x) with ht | ht
  · have ht1 : 1 ≤ jetProbe w b x := by simpa [abs_of_nonneg ht] using hsep
    have hmul := mul_le_mul_of_nonneg_left ht1 hM0
    have hraw : 3 ≤ 1 + M * jetProbe w b x + affineCorrection a ab x := by
      linarith [neg_le_abs_self (affineCorrection a ab x)]
    rw [activeAffineHat,
      relu_of_nonneg (by linarith : 0 ≤ 1 + M * jetProbe w b x + affineCorrection a ab x),
      relu_of_nonpos]
    linarith [relu_nonneg (1 - M * jetProbe w b x + affineCorrection a ab x)]
  · have ht1 : 1 ≤ -jetProbe w b x := by simpa [abs_of_nonpos ht] using hsep
    have hmul := mul_le_mul_of_nonneg_left ht1 hM0
    have hraw : 3 ≤ 1 - M * jetProbe w b x + affineCorrection a ab x := by
      linarith [neg_le_abs_self (affineCorrection a ab x)]
    rw [activeAffineHat,
      relu_of_nonneg (by linarith : 0 ≤ 1 - M * jetProbe w b x + affineCorrection a ab x),
      relu_of_nonpos]
    linarith [relu_nonneg (1 + M * jetProbe w b x + affineCorrection a ab x)]

theorem activeAffineHat_eventually_eq
    (w : Point 4) (b M : ℝ) (a : Point 4) (ab : ℝ) (z : Point 4)
    (hprobe : jetProbe w b z = 0) (ha : affineCorrection a ab z = 0) :
    activeAffineHat w b M a ab =ᶠ[nhds z]
      fun x => 1 - 2 * affineCorrection a ab x := by
  have hcplus : Continuous (fun x : Point 4 =>
      1 + M * jetProbe w b x + affineCorrection a ab x) := by
    exact (continuous_const.add (continuous_const.mul (continuous_jetProbe w b))).add
      ((continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const)
  have hcminus : Continuous (fun x : Point 4 =>
      1 - M * jetProbe w b x + affineCorrection a ab x) := by
    exact (continuous_const.sub (continuous_const.mul (continuous_jetProbe w b))).add
      ((continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const)
  have hcouter : Continuous (fun x : Point 4 =>
      1 - 2 * affineCorrection a ab x) := by
    exact continuous_const.sub (continuous_const.mul
      ((continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_apply i)).add continuous_const))
  have hp : ∀ᶠ x in nhds z,
      0 < 1 + M * jetProbe w b x + affineCorrection a ab x :=
    continuousAt_const.eventually_lt hcplus.continuousAt (by rw [hprobe, ha]; norm_num)
  have hm : ∀ᶠ x in nhds z,
      0 < 1 - M * jetProbe w b x + affineCorrection a ab x :=
    continuousAt_const.eventually_lt hcminus.continuousAt (by rw [hprobe, ha]; norm_num)
  have ho : ∀ᶠ x in nhds z, 0 < 1 - 2 * affineCorrection a ab x :=
    continuousAt_const.eventually_lt hcouter.continuousAt (by rw [ha]; norm_num)
  filter_upwards [hp, hm, ho] with x hpx hmx hox
  rw [activeAffineHat, relu_of_nonneg hpx.le, relu_of_nonneg hmx.le,
    relu_of_nonneg]
  · ring
  · linarith

def activeAffineHatSlope (c : ℝ) (g : Point 4) : Point 4 :=
  fun i => (coordinateZeroSlope i - g i) / (2 * c)

def activeAffineHatBias (c : ℝ) (g z : Point 4) : ℝ :=
  -∑ i, activeAffineHatSlope c g i * z i

theorem affineCorrection_activeAffineHat_self (c : ℝ) (g z : Point 4) :
    affineCorrection (activeAffineHatSlope c g)
      (activeAffineHatBias c g z) z = 0 := by
  simp [affineCorrection, activeAffineHatBias]

/-- At every query with coordinate zero uniquely maximizing, the exact
minimal `(6,3)` architecture realizes any prescribed value different from
MAX4 and any prescribed input gradient, with no restriction on ties among the
three losing coordinates.  The finite dataset is completely arbitrary. -/
theorem exists_same63_coordZeroUniqueMax_arbitrary_jet_activeHat
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (h01 : z 1 < z 0) (h02 : z 2 < z 0) (h03 : z 3 < z 0)
    (o : ℝ) (ho : o ≠ Maximum 4 z) (g : Point 4) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, max_eq_left h01.le,
      max_eq_left (max_le h02.le h03.le)]
  let c : ℝ := o - Maximum 4 z
  have hc : c ≠ 0 := sub_ne_zero.mpr ho
  let a : Point 4 := activeAffineHatSlope c g
  let ab : ℝ := activeAffineHatBias c g z
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hLz1 : L < z 1 := by dsimp only [L]; linarith [hLz.1]
  have hLz3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator S z hzS
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hmargin' : ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
    intro x hx
    simpa [jetProbe, mul_comm] using hmargin x hx
  let M : ℝ := 2 + ∑ x in S, |affineCorrection a ab x|
  let net : Network 4 6 3 := activeAffineHat63Net L w b M a ab c
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    have hterm : |affineCorrection a ab x| ≤
        ∑ y in S, |affineCorrection a ab y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (affineCorrection a ab y)) hx
    have hhat : activeAffineHat w b M a ab x = 0 := by
      apply activeAffineHat_eq_zero_of_large
      · dsimp only [M]
        linarith
      · exact hmargin' x hx
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hhat, mul_zero, add_zero,
      lowerThresholdMax63_eval_of_lower_bounds L x (hLS x hx).1 (hLS x hx).2]
  have hbase := eventually_lowerThresholdMax63_eq_coord_zero L z
    h01 h02 h03 hLz1 hLz3
  have ha0 : affineCorrection a ab z = 0 := by
    dsimp only [a, ab]
    exact affineCorrection_activeAffineHat_self c g z
  have hhatlocal := activeAffineHat_eventually_eq w b M a ab z hcenter' ha0
  have hlocal : net.eval =ᶠ[nhds z] prescribedJet z g o := by
    filter_upwards [hbase, hhatlocal] with x hbx hhx
    rw [show net = activeAffineHat63Net L w b M a ab c from rfl,
      activeAffineHat63Net_eval, hbx, hhx]
    simp only [prescribedJet, affineCorrection, a, ab,
      activeAffineHatSlope, activeAffineHatBias, coordinateZeroSlope,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, add_zero,
      show (Fin.succ 2 : Fin 4) = 3 from rfl]
    have hc' : o - z 0 ≠ 0 := by simpa [c, hmaxz] using hc
    rw [hmaxz]
    field_simp [hc']
    ring
  refine ⟨net, hfit, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @activeAffineHat63Net_eval
#check @activeAffineHat_eq_zero_of_large
#check @activeAffineHat_eventually_eq
#check @exists_same63_coordZeroUniqueMax_arbitrary_jet_activeHat
#print axioms activeAffineHat63Net_eval
#print axioms activeAffineHat_eq_zero_of_large
#print axioms activeAffineHat_eventually_eq
#print axioms exists_same63_coordZeroUniqueMax_arbitrary_jet_activeHat

end MaxCaterpillar.FiniteSampleFiber
