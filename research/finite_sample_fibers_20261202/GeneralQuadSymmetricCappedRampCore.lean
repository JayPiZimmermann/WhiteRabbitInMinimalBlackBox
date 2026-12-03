import research.finite_sample_fibers_20261202.GeneralQuadRawJointRampNormalForm
import research.proof_simplification_no_tie_20261203.AffineFeatureCompiler
import Mathlib.Tactic

/-!
# A symmetric two-ramp normal form for the `(6,3)` construction

The first coordinate pair is encoded by two capped ramps.  Interchanging the
two coordinates, and reversing the routing variable, literally interchanges
the two summands.  This leaves only one saturated sample mode to understand.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Frontier

def symmetricRampU (b h Q : ℝ) : ℝ := (b + h) / 2 - Q

def symmetricRampV (a h Q : ℝ) : ℝ := (a + h) / 2 + Q

def symmetricRampPair (a b h Q : ℝ) : ℝ :=
  truncatedRamp b (symmetricRampU b h Q) +
    truncatedRamp a (symmetricRampV a h Q)

def symmetricRampGate (a b h Q : ℝ) : ℝ :=
  relu (symmetricRampU b h Q - b) +
    relu (symmetricRampV a h Q - a)

theorem symmetricRampU_swap (a h Q : ℝ) :
    symmetricRampU a h (-Q) = symmetricRampV a h Q := by
  simp only [symmetricRampU, symmetricRampV]
  ring

theorem symmetricRampV_swap (b h Q : ℝ) :
    symmetricRampV b h (-Q) = symmetricRampU b h Q := by
  simp only [symmetricRampU, symmetricRampV]
  ring

theorem symmetricRampPair_swap (a b h Q : ℝ) :
    symmetricRampPair b a h (-Q) = symmetricRampPair a b h Q := by
  rw [symmetricRampPair, symmetricRampPair, symmetricRampU_swap,
    symmetricRampV_swap, add_comm]

theorem symmetricRampGate_swap (a b h Q : ℝ) :
    symmetricRampGate b a h (-Q) = symmetricRampGate a b h Q := by
  rw [symmetricRampGate, symmetricRampGate, symmetricRampU_swap,
    symmetricRampV_swap, add_comm]

/-- In the first routed mode, the ramp of length `b` is saturated and the
other ramp is zero.  The latter conclusion does not require `a ≥ 0`. -/
theorem symmetricRamp_first_mode
    {a b h Q : ℝ}
    (hb : 0 ≤ b)
    (hu : b ≤ symmetricRampU b h Q)
    (hv0 : symmetricRampV a h Q ≤ 0)
    (hva : symmetricRampV a h Q ≤ a) :
    symmetricRampPair a b h Q = b ∧
      symmetricRampGate a b h Q = symmetricRampU b h Q - b := by
  rw [symmetricRampPair, symmetricRampGate,
    truncatedRamp_eq_length hb hu]
  have hv : truncatedRamp a (symmetricRampV a h Q) = 0 := by
    unfold truncatedRamp
    rw [relu_of_nonpos hv0, relu_of_nonpos (by linarith)]
    ring
  rw [hv,
    relu_of_nonneg (sub_nonneg.mpr hu),
    relu_of_nonpos (sub_nonpos.mpr hva)]
  exact ⟨add_zero b, add_zero _⟩

/-- The second routed mode is obtained from the first by the exact swap
symmetry, rather than by a second activation calculation. -/
theorem symmetricRamp_second_mode
    {a b h Q : ℝ}
    (ha : 0 ≤ a)
    (hv : a ≤ symmetricRampV a h Q)
    (hu0 : symmetricRampU b h Q ≤ 0)
    (hub : symmetricRampU b h Q ≤ b) :
    symmetricRampPair a b h Q = a ∧
      symmetricRampGate a b h Q = symmetricRampV a h Q - a := by
  have hm := symmetricRamp_first_mode (a := b) (b := a) (h := h) (Q := -Q)
    ha (by rwa [symmetricRampU_swap])
    (by rwa [symmetricRampV_swap]) (by rwa [symmetricRampV_swap])
  rwa [symmetricRampPair_swap, symmetricRampGate_swap,
    symmetricRampU_swap] at hm

/-- In the central cell both ramps are uncapped. -/
theorem symmetricRamp_central_mode
    {a b h Q : ℝ}
    (hu0 : 0 ≤ symmetricRampU b h Q)
    (hub : symmetricRampU b h Q ≤ b)
    (hv0 : 0 ≤ symmetricRampV a h Q)
    (hva : symmetricRampV a h Q ≤ a) :
    symmetricRampPair a b h Q = (a + b) / 2 + h ∧
      symmetricRampGate a b h Q = 0 := by
  rw [symmetricRampPair, symmetricRampGate,
    truncatedRamp_eq_self hu0 hub,
    truncatedRamp_eq_self hv0 hva,
    relu_of_nonpos (sub_nonpos.mpr hub),
    relu_of_nonpos (sub_nonpos.mpr hva)]
  constructor
  · simp only [symmetricRampU, symmetricRampV]
    ring
  · ring

/-- At a tied query the symmetric core enters its central cell as soon as the
common lower-threshold height is larger than the requested unit lift. -/
theorem symmetricRamp_tied_query
    {T : ℝ} (hT : 1 < T) :
    symmetricRampPair T T 1 0 = T + 1 ∧
      symmetricRampGate T T 1 0 = 0 := by
  have hm := symmetricRamp_central_mode (a := T) (b := T) (h := 1) (Q := 0)
    (by simp only [symmetricRampU, sub_zero]; linarith)
    (by simp only [symmetricRampU, sub_zero]; linarith)
    (by simp only [symmetricRampV, add_zero]; linarith)
    (by simp only [symmetricRampV, add_zero]; linarith)
  convert hm using 1 <;> ring

/-! ## Direct compilation to the physical `(6,3)` network -/

namespace SymmetricCompiler

open MaxCaterpillar.AffineFeatureCompiler
open BigOperators

abbrev AF := AffineFeature 4

def coord (i : Fin 4) : AF where
  weight j := if j = i then 1 else 0
  bias := 0

def const (c : ℝ) : AF where
  weight _ := 0
  bias := c

def add (f k : AF) : AF where
  weight i := f.weight i + k.weight i
  bias := f.bias + k.bias

def sub (f k : AF) : AF where
  weight i := f.weight i - k.weight i
  bias := f.bias - k.bias

def smul (c : ℝ) (f : AF) : AF where
  weight i := c * f.weight i
  bias := c * f.bias

@[simp] theorem coord_eval (i : Fin 4) (x : Point 4) :
    (coord i).eval x = x i := by
  simp [coord, AffineFeature.eval]

@[simp] theorem const_eval (c : ℝ) (x : Point 4) :
    (const c).eval x = c := by
  simp [const, AffineFeature.eval]

@[simp] theorem add_eval (f k : AF) (x : Point 4) :
    (add f k).eval x = f.eval x + k.eval x := by
  simp only [add, AffineFeature.eval, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

@[simp] theorem sub_eval (f k : AF) (x : Point 4) :
    (sub f k).eval x = f.eval x - k.eval x := by
  simp only [sub, AffineFeature.eval, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

@[simp] theorem smul_eval (c : ℝ) (f : AF) (x : Point 4) :
    (smul c f).eval x = c * f.eval x := by
  simp only [smul, AffineFeature.eval, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

def slope (g : Point 4) : Point 4 :=
  ![g 0 - 1 / 2, g 1 - 1 / 2, g 2, g 3]

def heightFeature (z g : Point 4) : AF where
  weight := slope g
  bias := 1 - ∑ i, slope g i * z i

def height (z g x : Point 4) : ℝ :=
  1 + ∑ i, slope g i * (x i - z i)

@[simp] theorem heightFeature_eval (z g x : Point 4) :
    (heightFeature z g).eval x = height z g x := by
  unfold heightFeature height AffineFeature.eval
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

def probeFeature (C : ℝ) (w : Point 4) (b : ℝ) : AF :=
  add (smul C (sub (coord 0) (coord 1)))
    { weight := w, bias := b }

@[simp] theorem probeFeature_eval
    (C : ℝ) (w : Point 4) (b : ℝ) (x : Point 4) :
    (probeFeature C w b).eval x = signedPairProbe C w b x := by
  rw [probeFeature, add_eval, smul_eval, sub_eval, coord_eval, coord_eval]
  simp only [AffineFeature.eval, signedPairProbe, pairGap01, jetProbe,
    Fin.sum_univ_succ, Fin.sum_univ_zero]

def aFeature (L : ℝ) : AF := sub (coord 0) (const L)
def bFeature (L : ℝ) : AF := sub (coord 1) (const L)

def uFeature (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) : AF :=
  sub (smul (1 / 2) (add (bFeature L) (heightFeature z g)))
    (smul M (probeFeature C w b))

def vFeature (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) : AF :=
  add (smul (1 / 2) (add (aFeature L) (heightFeature z g)))
    (smul M (probeFeature C w b))

@[simp] theorem aFeature_eval (L : ℝ) (x : Point 4) :
    (aFeature L).eval x = x 0 - L := by simp [aFeature]

@[simp] theorem bFeature_eval (L : ℝ) (x : Point 4) :
    (bFeature L).eval x = x 1 - L := by simp [bFeature]

@[simp] theorem uFeature_eval
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) :
    (uFeature L M C w b z g).eval x =
      symmetricRampU (x 1 - L) (height z g x)
        (M * signedPairProbe C w b x) := by
  simp [uFeature, symmetricRampU]
  ring

@[simp] theorem vFeature_eval
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g x : Point 4) :
    (vFeature L M C w b z g).eval x =
      symmetricRampV (x 0 - L) (height z g x)
        (M * signedPairProbe C w b x) := by
  simp [vFeature, symmetricRampV]
  ring

def firstFeatures
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) : Fin 6 → AF :=
  let a := aFeature L
  let k := bFeature L
  let u := uFeature L M C w b z g
  let v := vFeature L M C w b z g
  ![u, sub u k, v, sub v a,
    sub (coord 2) (coord 3), sub (coord 3) (const L)]

def net
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ) :
    Network 4 6 3 :=
  compile (firstFeatures L M C w b z g)
    ![![1, -1, 1, -1, -1, -1], ![0, 0, 0, 0, 1, 1],
      ![0, -1, 0, -1, 0, 0]]
    ![0, 0, 1] ![1, 1, o - z 0 - 1] L

def pairA (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  symmetricRampPair (x 0 - L) (x 1 - L) (height z g x)
    (M * signedPairProbe C w b x)

def gate (L M C : ℝ) (w : Point 4) (b : ℝ)
    (z g x : Point 4) : ℝ :=
  symmetricRampGate (x 0 - L) (x 1 - L) (height z g x)
    (M * signedPairProbe C w b x)

theorem net_eval
    (L M C : ℝ) (w : Point 4) (b : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) :
    (net L M C w b z g o).eval x =
      relu (pairA L M C w b z g x - rawJointPairB L x) +
      relu (rawJointPairB L x) +
      (o - z 0 - 1) * relu (1 - gate L M C w b z g x) + L := by
  simp only [net, compile_eval, firstFeatures, pairA, gate,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, one_mul,
    zero_mul, neg_one_mul, zero_add, add_zero, sub_eval, coord_eval,
    const_eval, aFeature_eval, bFeature_eval, uFeature_eval, vFeature_eval]
  unfold symmetricRampPair symmetricRampGate truncatedRamp rawJointPairB
  ring_nf

end SymmetricCompiler

#check @symmetricRampPair_swap
#check @symmetricRamp_first_mode
#check @symmetricRamp_second_mode
#check @symmetricRamp_central_mode
#check @symmetricRamp_tied_query
#check @SymmetricCompiler.net_eval

end MaxCaterpillar.FiniteSampleFiber
