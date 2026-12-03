import research.finite_sample_fibers_20261202.GeneralQuadSymmetricCappedRampCore
import Mathlib.Tactic

/-!
# Symmetric capped-ramp proof of joint value/gradient freedom at `(6,3)`

This is the direct theorem consumer of the symmetric two-ramp core.  The two
sample routes are related by swapping the first coordinate pair; the query
lies in the central cell of both ramps.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier
open SymmetricCompiler

/-- One finite domination inequality supplies all six scalar inequalities
used by the two symmetric sample modes. -/
theorem symmetric_abs_domination_modes {a b h B : ℝ}
    (hbig : 2 + |a| + |b| + |h| < B) :
    b + 1 < (b + h) / 2 + B ∧
    (a + h) / 2 - B < 0 ∧
    (a + h) / 2 - B < a ∧
    a + 1 < (a + h) / 2 + B ∧
    (b + h) / 2 - B < 0 ∧
    (b + h) / 2 - B < b := by
  have ha0 : 0 ≤ |a| := abs_nonneg _
  have hb0 : 0 ≤ |b| := abs_nonneg _
  have hh0 : 0 ≤ |h| := abs_nonneg _
  have haa := le_abs_self a
  have hna := neg_le_abs_self a
  have hbb := le_abs_self b
  have hnb := neg_le_abs_self b
  have hhh := le_abs_self h
  have hnh := neg_le_abs_self h
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem height_self (z g : Point 4) : height z g z = 1 := by
  simp [height]

theorem centralCarrier_eq_prescribedJet
    (L : ℝ) (z g : Point 4) (o : ℝ) (hz01 : z 0 = z 1) :
    (fun x => (x 0 + x 1) / 2 - L + height z g x +
      (o - z 0 - 1) + L) = prescribedJet z g o := by
  funext x
  simp only [height, SymmetricCompiler.slope, prescribedJet, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hz01]
  ring

theorem net_eventually_eq_prescribedJet
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (hprobe : signedPairProbe C w b z = 0)
    (hz01 : z 0 = z 1) (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0)
    (hT : 1 < z 1 - L) (hL3 : L < z 3) :
    (net L M C w b z g o).eval =ᶠ[nhds z] prescribedJet z g o := by
  let a : Point 4 → ℝ := fun x => x 0 - L
  let k : Point 4 → ℝ := fun x => x 1 - L
  let h : Point 4 → ℝ := height z g
  let Q : Point 4 → ℝ := fun x => M * signedPairProbe C w b x
  let u : Point 4 → ℝ := fun x => symmetricRampU (k x) (h x) (Q x)
  let v : Point 4 → ℝ := fun x => symmetricRampV (a x) (h x) (Q x)
  have hhz : h z = 1 := height_self z g
  have hQz : Q z = 0 := by simp [Q, hprobe]
  have hakz : a z = k z := by simp [a, k, hz01]
  have hT0 : 0 < k z := by dsimp only [k]; linarith
  have huz : u z = (k z + 1) / 2 := by simp [u, hhz, hQz, symmetricRampU]
  have hvz : v z = (a z + 1) / 2 := by simp [v, hhz, hQz, symmetricRampV]
  have hu0z : 0 < u z := by rw [huz]; linarith
  have hukz : u z < k z := by rw [huz]; linarith
  have hv0z : 0 < v z := by rw [hvz, hakz]; linarith
  have hvaz : v z < a z := by rw [hvz, hakz]; linarith
  have hqcont : Continuous (signedPairProbe C w b) := by
    exact (continuous_const.mul ((continuous_apply 0).sub (continuous_apply 1))).add
      (continuous_jetProbe w b)
  have hhcont : Continuous h := by
    change Continuous (height z g)
    unfold height
    exact continuous_const.add
      (continuous_finset_sum _ fun i _ =>
        continuous_const.mul ((continuous_apply i).sub continuous_const))
  have hacont : Continuous a := (continuous_apply 0).sub continuous_const
  have hkcont : Continuous k := (continuous_apply 1).sub continuous_const
  have hQcont : Continuous Q := continuous_const.mul hqcont
  have hucont : Continuous u := by
    change Continuous (fun x => symmetricRampU (k x) (h x) (Q x))
    unfold symmetricRampU
    exact ((hkcont.add hhcont).div_const 2).sub hQcont
  have hvcont : Continuous v := by
    change Continuous (fun x => symmetricRampV (a x) (h x) (Q x))
    unfold symmetricRampV
    exact ((hacont.add hhcont).div_const 2).add hQcont
  have heu0 : ∀ᶠ x in nhds z, 0 < u x :=
    continuousAt_const.eventually_lt hucont.continuousAt hu0z
  have heuk : ∀ᶠ x in nhds z, u x < k x :=
    (hucont.continuousAt.eventually_lt hkcont.continuousAt hukz)
  have hev0 : ∀ᶠ x in nhds z, 0 < v x :=
    continuousAt_const.eventually_lt hvcont.continuousAt hv0z
  have heva : ∀ᶠ x in nhds z, v x < a x :=
    (hvcont.continuousAt.eventually_lt hacont.continuousAt hvaz)
  have hBz : rawJointPairB L z = max (z 2) (z 3) - L :=
    rawJointPairB_eq_max_sub hL3.le
  have hPz : pairA L M C w b z g z = z 0 - L + 1 := by
    unfold pairA
    rw [hz01, height_self, hprobe, mul_zero]
    exact (symmetricRamp_tied_query hT).1
  have hDz : 0 < pairA L M C w b z g z - rawJointPairB L z := by
    rw [hPz, hBz]
    have hm : max (z 2) (z 3) ≤ z 0 := max_le hz2 hz3
    linarith
  have hPcont : Continuous (pairA L M C w b z g) := by
    unfold pairA symmetricRampPair truncatedRamp
    exact ((continuous_relu.comp hucont).sub
      (continuous_relu.comp (hucont.sub hkcont))).add
      ((continuous_relu.comp hvcont).sub
        (continuous_relu.comp (hvcont.sub hacont)))
  have hBcont : Continuous (rawJointPairB L) := by
    unfold rawJointPairB
    exact (continuous_relu.comp ((continuous_apply 2).sub
      (continuous_apply 3))).add
      (continuous_relu.comp ((continuous_apply 3).sub continuous_const))
  have heD : ∀ᶠ x in nhds z,
      0 < pairA L M C w b z g x - rawJointPairB L x :=
    continuousAt_const.eventually_lt (hPcont.sub hBcont).continuousAt hDz
  filter_upwards [heu0, heuk, hev0, heva, heD] with x hux0 huxk hvx0 hvxa hDx
  have hcentral := symmetricRamp_central_mode
    (a := a x) (b := k x) (h := h x) (Q := Q x)
    hux0.le huxk.le hvx0.le hvxa.le
  have hPA : pairA L M C w b z g x = (a x + k x) / 2 + h x := by
    exact hcentral.1
  have hG : gate L M C w b z g x = 0 := hcentral.2
  rw [net_eval, relu_of_nonneg hDx.le,
    relu_of_nonneg (rawJointPairB_nonneg L x), hPA, hG, sub_zero,
    relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have hEq := congrFun (centralCarrier_eq_prescribedJet L z g o hz01) x
  dsimp only [a, k, h] at hEq ⊢
  linarith

/-- The symmetric constructor exposes the complete prescribed affine germ at
the omitted query, not only its value and derivative. -/
theorem exists_same63_pairMax_joint_germ_symmetric
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      n.eval =ᶠ[nhds z] prescribedJet z g o := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 2
  have hLS : ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
    intro x hx
    have hh := hL₀ x (Finset.mem_insert_of_mem hx)
    dsimp only [L]
    constructor <;> linarith [hh.1, hh.2]
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hT : 1 < z 1 - L := by dsimp only [L]; linarith [hLz.1]
  have hL3 : L < z 3 := by dsimp only [L]; linarith [hLz.2]
  obtain ⟨C, w, b, _hC, hprobeZ, hprobeS⟩ :=
    exists_signedPairProbe S z hzS hz01
  let q : Point 4 → ℝ := signedPairProbe C w b
  let a : Point 4 → ℝ := fun x => x 0 - L
  let k : Point 4 → ℝ := fun x => x 1 - L
  let h : Point 4 → ℝ := height z g
  let F : Point 4 → ℝ := fun x =>
    2 + |a x| + |k x| + |h x|
  have hq : ∀ x ∈ S, q x ≠ 0 := fun x hx => (hprobeS x hx).1
  obtain ⟨M, hM, hdom⟩ := exists_scale_abs_lt_mul_abs_finite S q F hq
  let n : Network 4 6 3 := net L M C w b z g o
  have hroute : ∀ x ∈ S,
      pairA L M C w b z g x = max (x 0) (x 1) - L ∧
      1 ≤ gate L M C w b z g x := by
    intro x hx
    have hFpos : 0 < F x := by dsimp only [F]; positivity
    have hbig : 2 + |a x| + |k x| + |h x| < M * |q x| := by
      have hd := hdom x hx
      rw [abs_of_pos hFpos] at hd
      exact hd
    have hqne := hq x hx
    have hbnds := symmetric_abs_domination_modes
      (a := a x) (b := k x) (h := h x) (B := M * |q x|) hbig
    have hleftU := hbnds.1
    have hleftV0 := hbnds.2.1
    have hleftVa := hbnds.2.2.1
    have hrightV := hbnds.2.2.2.1
    have hrightU0 := hbnds.2.2.2.2.1
    have hrightUk := hbnds.2.2.2.2.2
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hQ : M * q x = -(M * |q x|) := by
        rw [abs_of_neg hqneg]
        ring
      have hk0 : 0 ≤ k x := by
        dsimp only [k]
        exact sub_nonneg.mpr (hLS x hx).1
      have hu : k x + 1 ≤ symmetricRampU (k x) (h x) (M * q x) := by
        rw [symmetricRampU, hQ]
        linarith
      have hv0 : symmetricRampV (a x) (h x) (M * q x) ≤ 0 := by
        rw [symmetricRampV, hQ]
        linarith
      have hva : symmetricRampV (a x) (h x) (M * q x) ≤ a x := by
        rw [symmetricRampV, hQ]
        linarith
      have hm := symmetricRamp_first_mode hk0 (by linarith :
        k x ≤ symmetricRampU (k x) (h x) (M * q x)) hv0 hva
      have hdle : x 0 ≤ x 1 := by
        by_contra hn
        have hp : 0 < pairGap01 x := by rw [pairGap01]; linarith
        have := (hprobeS x hx).2.1 hp
        dsimp only [q] at hqneg
        linarith
      refine ⟨?_, ?_⟩
      · unfold pairA; rw [hm.1, max_eq_right hdle]
      · unfold gate; rw [hm.2]; linarith
    · have hQ : M * q x = M * |q x| := by rw [abs_of_pos hqpos]
      have hdle : x 1 ≤ x 0 := by
        by_contra hn
        have hp : pairGap01 x < 0 := by rw [pairGap01]; linarith
        have := (hprobeS x hx).2.2 hp
        dsimp only [q] at hqpos
        linarith
      have ha0 : 0 ≤ a x := by
        change 0 ≤ x 0 - L
        exact sub_nonneg.mpr ((hLS x hx).1.trans hdle)
      have hv : a x + 1 ≤ symmetricRampV (a x) (h x) (M * q x) := by
        rw [symmetricRampV, hQ]
        linarith
      have hu0 : symmetricRampU (k x) (h x) (M * q x) ≤ 0 := by
        rw [symmetricRampU, hQ]
        linarith
      have hub : symmetricRampU (k x) (h x) (M * q x) ≤ k x := by
        rw [symmetricRampU, hQ]
        linarith
      have hm := symmetricRamp_second_mode ha0 (by linarith :
        a x ≤ symmetricRampV (a x) (h x) (M * q x)) hu0 hub
      refine ⟨?_, ?_⟩
      · unfold pairA; rw [hm.1, max_eq_left hdle]
      · unfold gate; rw [hm.2]; linarith
  have hfit : n ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    change (net L M C w b z g o).eval x = Maximum 4 x
    have hA := (hroute x hx).1
    have hG := (hroute x hx).2
    have hB := rawJointPairB_eq_max_sub (hLS x hx).2
    have hBn := rawJointPairB_nonneg L x
    rw [net_eval, relu_of_nonneg hBn, hA, hB,
      relu_of_nonpos (by linarith : 1 - gate L M C w b z g x ≤ 0),
      mul_zero, add_zero, Maximum_four]
    have hm := relu_sub_add
      (max (x 2) (x 3) - L) (max (x 0) (x 1) - L)
    rw [max_sub_sub_right] at hm
    rw [max_comm (max (x 2) (x 3)) (max (x 0) (x 1))] at hm
    linarith
  have hlocal : n.eval =ᶠ[nhds z] prescribedJet z g o :=
    net_eventually_eq_prescribedJet L M C w b z g o
      hprobeZ hz01 hz2 hz3 hT hL3
  exact ⟨n, hfit, hlocal⟩

/-- **Symmetric proof of full joint off-sample freedom at width `(6,3)`.** -/
theorem exists_same63_pairMax_joint_value_gradient_symmetric
    (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4)
    (hzS : z ∉ S) (hz01 : z 0 = z 1)
    (hz2 : z 2 ≤ z 0) (hz3 : z 3 ≤ z 0) :
    ∃ n : Network 4 6 3,
      n ∈ FiniteSampleSet S (Maximum 4) ∧
      n.eval z = o ∧
      HasFDerivAt n.eval (jetInputGradientCLM g) z := by
  obtain ⟨n, hfit, hgerm⟩ :=
    exists_same63_pairMax_joint_germ_symmetric S z o g hzS hz01 hz2 hz3
  have hvalue : n.eval z = o := by
    rw [hgerm.self_of_nhds, prescribedJet_self]
  exact ⟨n, hfit, hvalue,
    (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hgerm⟩

#check @exists_same63_pairMax_joint_germ_symmetric
#check @exists_same63_pairMax_joint_value_gradient_symmetric
#print axioms exists_same63_pairMax_joint_germ_symmetric
#print axioms exists_same63_pairMax_joint_value_gradient_symmetric

end MaxCaterpillar.FiniteSampleFiber
