import research.finite_sample_fibers_20261202.ShallowNetwork
import MaxCaterpillar.Frontier.Constructions
import Mathlib.Tactic

/-!
# Two-scale cancellation for biased shallow ReLU gates

For one affine ReLU gate, compare its odd secant at two positive scales.
If the gate is active on both sides, inactive on both sides, or crosses the
origin at both scales with the same orientation, then its bias contribution
cancels between the scales.  The remaining term is linear in the direction,
with multiplier respectively `2`, `0`, or `1`.

Summing this identity gives one common linear form for every direction on
which the same limiting gate regimes have stabilized.  The final theorem is
a finite consumer: exact MAX3 values on two scales around a basis and one
incompatible test direction contradict that common linear form.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

variable {N h : ℕ}

/-- Evaluation of a scalar shallow family written directly in normalized
incoming coordinates.  Normalization itself is deliberately external to this
algebraic file. -/
def normalizedShallowEval (u : Fin h → Point N) (β d : Fin h → ℝ)
    (c : ℝ) (x : Point N) : ℝ :=
  (∑ j, d j * relu (lin (u j) x + β j)) + c

/-- Explicit activation regimes at two scales.  The multiplier is `0` for an
inactive gate, `2` for a gate active on both sides, and `1` for either crossing
orientation. -/
def TwoScaleGateRegime (u : Point N) (β ε₁ ε₂ : ℝ) (v : Point N)
    (k : ℝ) : Prop :=
  (k = 0 ∧
      lin u (ε₁ • v) + β ≤ 0 ∧ lin u ((-ε₁) • v) + β ≤ 0 ∧
      lin u (ε₂ • v) + β ≤ 0 ∧ lin u ((-ε₂) • v) + β ≤ 0) ∨
  (k = 2 ∧
      0 ≤ lin u (ε₁ • v) + β ∧ 0 ≤ lin u ((-ε₁) • v) + β ∧
      0 ≤ lin u (ε₂ • v) + β ∧ 0 ≤ lin u ((-ε₂) • v) + β) ∨
  (k = 1 ∧
      0 ≤ lin u (ε₁ • v) + β ∧ lin u ((-ε₁) • v) + β ≤ 0 ∧
      0 ≤ lin u (ε₂ • v) + β ∧ lin u ((-ε₂) • v) + β ≤ 0) ∨
  (k = 1 ∧
      lin u (ε₁ • v) + β ≤ 0 ∧ 0 ≤ lin u ((-ε₁) • v) + β ∧
      lin u (ε₂ • v) + β ≤ 0 ∧ 0 ≤ lin u ((-ε₂) • v) + β)

/-- One gate's bias disappears after subtracting its odd secants at the two
scales. -/
theorem gate_twoScale_odd_sub
    (u : Point N) (β d ε₁ ε₂ k : ℝ) (v : Point N)
    (hreg : TwoScaleGateRegime u β ε₁ ε₂ v k) :
    (d * relu (lin u (ε₂ • v) + β) -
        d * relu (lin u ((-ε₂) • v) + β)) -
      (d * relu (lin u (ε₁ • v) + β) -
        d * relu (lin u ((-ε₁) • v) + β)) =
      (ε₂ - ε₁) * (k * d * lin u v) := by
  rcases hreg with hzero | htwo | honePos | honeNeg
  · rcases hzero with ⟨rfl, h1p, h1m, h2p, h2m⟩
    rw [relu_of_nonpos h2p, relu_of_nonpos h2m,
      relu_of_nonpos h1p, relu_of_nonpos h1m]
    ring
  · rcases htwo with ⟨rfl, h1p, h1m, h2p, h2m⟩
    rw [relu_of_nonneg h2p, relu_of_nonneg h2m,
      relu_of_nonneg h1p, relu_of_nonneg h1m]
    simp only [lin_smul_right, neg_smul, lin_neg_right]
    ring
  · rcases honePos with ⟨rfl, h1p, h1m, h2p, h2m⟩
    rw [relu_of_nonneg h2p, relu_of_nonpos h2m,
      relu_of_nonneg h1p, relu_of_nonpos h1m]
    simp only [lin_smul_right]
    ring
  · rcases honeNeg with ⟨rfl, h1p, h1m, h2p, h2m⟩
    rw [relu_of_nonpos h2p, relu_of_nonneg h2m,
      relu_of_nonpos h1p, relu_of_nonneg h1m]
    simp only [neg_smul, lin_neg_right, lin_smul_right]
    ring

/-- The common slope selected by stabilized two-scale regimes. -/
def twoScaleOddSlope (u : Fin h → Point N) (d k : Fin h → ℝ) : Point N :=
  fun i => ∑ j, k j * d j * u j i

private theorem lin_twoScaleOddSlope
    (u : Fin h → Point N) (d k : Fin h → ℝ) (v : Point N) :
    lin (twoScaleOddSlope u d k) v =
      ∑ j, k j * d j * lin (u j) v := by
  simp only [lin, twoScaleOddSlope]
  calc
    (∑ i, (∑ j, k j * d j * u j i) * v i) =
        ∑ i, ∑ j, k j * d j * u j i * v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, k j * d j * u j i * v i := Finset.sum_comm
    _ = ∑ j, k j * d j * ∑ i, u j i * v i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Summed two-scale cancellation.  The output bias and every hidden bias
cancel, leaving evaluation by one common linear slope. -/
theorem normalizedShallowEval_twoScale_odd_sub
    (u : Fin h → Point N) (β d k : Fin h → ℝ) (c ε₁ ε₂ : ℝ)
    (v : Point N)
    (hreg : ∀ j, TwoScaleGateRegime (u j) (β j) ε₁ ε₂ v (k j)) :
    (normalizedShallowEval u β d c (ε₂ • v) -
        normalizedShallowEval u β d c ((-ε₂) • v)) -
      (normalizedShallowEval u β d c (ε₁ • v) -
        normalizedShallowEval u β d c ((-ε₁) • v)) =
      (ε₂ - ε₁) * lin (twoScaleOddSlope u d k) v := by
  simp only [normalizedShallowEval]
  have hsum :
      (((∑ j, d j * relu (lin (u j) (ε₂ • v) + β j)) + c -
          ((∑ j, d j * relu (lin (u j) ((-ε₂) • v) + β j)) + c)) -
        ((∑ j, d j * relu (lin (u j) (ε₁ • v) + β j)) + c -
          ((∑ j, d j * relu (lin (u j) ((-ε₁) • v) + β j)) + c))) =
        ∑ j,
          ((d j * relu (lin (u j) (ε₂ • v) + β j) -
              d j * relu (lin (u j) ((-ε₂) • v) + β j)) -
            (d j * relu (lin (u j) (ε₁ • v) + β j) -
              d j * relu (lin (u j) ((-ε₁) • v) + β j))) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [hsum]
  rw [lin_twoScaleOddSlope, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact gate_twoScale_odd_sub (u j) (β j) (d j) ε₁ ε₂ (k j) v (hreg j)

/-- Odd slope of MAX3 in a direction. -/
def maxThreeOddSlope (v : Point 3) : ℝ :=
  Maximum 3 v - Maximum 3 (-v)

/-- Exact MAX3 values at both signs of two positive scales force the common
two-scale slope to equal the MAX3 odd slope. -/
theorem twoScaleOddSlope_eq_maxThreeOddSlope_of_fit
    (u : Fin h → Point 3) (β d k : Fin h → ℝ) (c ε₁ ε₂ : ℝ)
    (v : Point 3) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hne : ε₂ ≠ ε₁)
    (hreg : ∀ j, TwoScaleGateRegime (u j) (β j) ε₁ ε₂ v (k j))
    (hfit1p : normalizedShallowEval u β d c (ε₁ • v) = Maximum 3 (ε₁ • v))
    (hfit1m : normalizedShallowEval u β d c ((-ε₁) • v) = Maximum 3 ((-ε₁) • v))
    (hfit2p : normalizedShallowEval u β d c (ε₂ • v) = Maximum 3 (ε₂ • v))
    (hfit2m : normalizedShallowEval u β d c ((-ε₂) • v) = Maximum 3 ((-ε₂) • v)) :
    lin (twoScaleOddSlope u d k) v = maxThreeOddSlope v := by
  have hnet := normalizedShallowEval_twoScale_odd_sub
    u β d k c ε₁ ε₂ v hreg
  rw [hfit2p, hfit2m, hfit1p, hfit1m] at hnet
  have hneg1 : (-ε₁) • v = ε₁ • (-v) := by
    rw [smul_neg, neg_smul]
  have hneg2 : (-ε₂) • v = ε₂ • (-v) := by
    rw [smul_neg, neg_smul]
  rw [Maximum_smul hε₂ v, hneg2, Maximum_smul hε₂ (-v),
    Maximum_smul hε₁ v, hneg1, Maximum_smul hε₁ (-v)] at hnet
  unfold maxThreeOddSlope
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [hnet]

/-- Finite basis-plus-test consumer.  The same stabilized gate multipliers
cannot fit MAX3 at two scales around directions which witness nonlinearity of
its odd slope. -/
theorem no_twoScale_shallow_maxThree_on_basis_and_test
    (u : Fin h → Point 3) (β d k : Fin h → ℝ) (c ε₁ ε₂ : ℝ)
    (basis : Fin 3 → Point 3) (a : Fin 3 → ℝ) (test : Point 3)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hne : ε₂ ≠ ε₁)
    (htest : test = ∑ i, a i • basis i)
    (hmismatch : maxThreeOddSlope test ≠
      ∑ i, a i * maxThreeOddSlope (basis i))
    (hregBasis : ∀ i j,
      TwoScaleGateRegime (u j) (β j) ε₁ ε₂ (basis i) (k j))
    (hregTest : ∀ j,
      TwoScaleGateRegime (u j) (β j) ε₁ ε₂ test (k j))
    (hfitBasis : ∀ i,
      normalizedShallowEval u β d c (ε₁ • basis i) =
          Maximum 3 (ε₁ • basis i) ∧
        normalizedShallowEval u β d c ((-ε₁) • basis i) =
          Maximum 3 ((-ε₁) • basis i) ∧
        normalizedShallowEval u β d c (ε₂ • basis i) =
          Maximum 3 (ε₂ • basis i) ∧
        normalizedShallowEval u β d c ((-ε₂) • basis i) =
          Maximum 3 ((-ε₂) • basis i))
    (hfitTest :
      normalizedShallowEval u β d c (ε₁ • test) = Maximum 3 (ε₁ • test) ∧
      normalizedShallowEval u β d c ((-ε₁) • test) = Maximum 3 ((-ε₁) • test) ∧
      normalizedShallowEval u β d c (ε₂ • test) = Maximum 3 (ε₂ • test) ∧
      normalizedShallowEval u β d c ((-ε₂) • test) = Maximum 3 ((-ε₂) • test)) :
    False := by
  let slope := twoScaleOddSlope u d k
  have hbasis : ∀ i, lin slope (basis i) = maxThreeOddSlope (basis i) := by
    intro i
    exact twoScaleOddSlope_eq_maxThreeOddSlope_of_fit
      u β d k c ε₁ ε₂ (basis i) hε₁ hε₂ hne (hregBasis i)
      (hfitBasis i).1 (hfitBasis i).2.1 (hfitBasis i).2.2.1 (hfitBasis i).2.2.2
  have htestSlope : lin slope test = maxThreeOddSlope test :=
    twoScaleOddSlope_eq_maxThreeOddSlope_of_fit
      u β d k c ε₁ ε₂ test hε₁ hε₂ hne hregTest
      hfitTest.1 hfitTest.2.1 hfitTest.2.2.1 hfitTest.2.2.2
  apply hmismatch
  rw [← htestSlope, htest, lin_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [lin_smul_right, hbasis]

#check @gate_twoScale_odd_sub
#check @normalizedShallowEval_twoScale_odd_sub
#check @twoScaleOddSlope_eq_maxThreeOddSlope_of_fit
#check @no_twoScale_shallow_maxThree_on_basis_and_test

#print axioms gate_twoScale_odd_sub
#print axioms normalizedShallowEval_twoScale_odd_sub
#print axioms twoScaleOddSlope_eq_maxThreeOddSlope_of_fit
#print axioms no_twoScale_shallow_maxThree_on_basis_and_test

end MaxCaterpillar.FiniteSampleFiber
