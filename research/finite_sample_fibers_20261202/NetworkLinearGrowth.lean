import research.finite_sample_fibers_20261202.SampleCoverageControl
import Mathlib.Tactic

/-!
# Linear growth of the canonical two-hidden-layer network

Every fixed finite ReLU network is globally Lipschitz.  The explicit constant
below uses row sums of absolute weights and is independent of all biases.
This deterministic estimate is the bridge from Gaussian second moments to
integrability of the squared prediction error.
-/

set_option autoImplicit false

namespace MaxCaterpillar

open BigOperators

variable {N h₁ h₂ : ℕ}

/-- The first-hidden-layer row Lipschitz constant for the sup norm on inputs. -/
noncomputable def Network.firstRowLipschitz (net : Network N h₁ h₂) (j : Fin h₁) : ℝ :=
  ∑ i, |net.W₁ j i|

/-- The second-hidden-layer preactivation Lipschitz constant. -/
noncomputable def Network.secondRowLipschitz (net : Network N h₁ h₂) (k : Fin h₂) : ℝ :=
  ∑ j, |net.W₂ k j| * net.firstRowLipschitz j

/-- An explicit global Lipschitz constant for the realized network. -/
noncomputable def Network.evalLipschitzConstant (net : Network N h₁ h₂) : ℝ :=
  ∑ k, |net.w₃ k| * net.secondRowLipschitz k

lemma Network.firstRowLipschitz_nonneg (net : Network N h₁ h₂) (j : Fin h₁) :
    0 ≤ net.firstRowLipschitz j := by
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

lemma Network.secondRowLipschitz_nonneg (net : Network N h₁ h₂) (k : Fin h₂) :
    0 ≤ net.secondRowLipschitz k := by
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (net.firstRowLipschitz_nonneg j)

lemma Network.evalLipschitzConstant_nonneg (net : Network N h₁ h₂) :
    0 ≤ net.evalLipschitzConstant := by
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (abs_nonneg _) (net.secondRowLipschitz_nonneg k)

/-- Scalar ReLU is nonexpansive. -/
lemma abs_relu_sub_relu_le (a b : ℝ) :
    |relu a - relu b| ≤ |a - b| := by
  unfold relu
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

lemma Network.abs_firstPreactivation_sub_le
    (net : Network N h₁ h₂) (j : Fin h₁) (x y : Point N) :
    |((∑ i, net.W₁ j i * x i) + net.b₁ j) -
      ((∑ i, net.W₁ j i * y i) + net.b₁ j)| ≤
      net.firstRowLipschitz j * dist x y := by
  have hcoord : ∀ i : Fin N, |x i - y i| ≤ dist x y := by
    intro i
    have hi : dist (x i) (y i) ≤ dist x y :=
      (dist_pi_le_iff dist_nonneg).mp le_rfl i
    simpa only [Real.dist_eq] using hi
  calc
    _ = |∑ i, net.W₁ j i * (x i - y i)| := by
      congr 1
      calc
        (∑ i, net.W₁ j i * x i) + net.b₁ j -
            ((∑ i, net.W₁ j i * y i) + net.b₁ j) =
            (∑ i, net.W₁ j i * x i) - (∑ i, net.W₁ j i * y i) := by ring
        _ = ∑ i, (net.W₁ j i * x i - net.W₁ j i * y i) :=
          Finset.sum_sub_distrib.symm
        _ = ∑ i, net.W₁ j i * (x i - y i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ ∑ i, |net.W₁ j i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |net.W₁ j i| * |x i - y i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul]
    _ ≤ ∑ i, |net.W₁ j i| * dist x y := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
    _ = net.firstRowLipschitz j * dist x y := by
      rw [Network.firstRowLipschitz, Finset.sum_mul]

lemma Network.abs_firstActivation_sub_le
    (net : Network N h₁ h₂) (j : Fin h₁) (x y : Point N) :
    |relu ((∑ i, net.W₁ j i * x i) + net.b₁ j) -
      relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)| ≤
      net.firstRowLipschitz j * dist x y :=
  (abs_relu_sub_relu_le _ _).trans (net.abs_firstPreactivation_sub_le j x y)

lemma Network.abs_secondPreactivation_sub_le
    (net : Network N h₁ h₂) (k : Fin h₂) (x y : Point N) :
    |((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
      ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)| ≤
      net.secondRowLipschitz k * dist x y := by
  calc
    _ = |∑ j, net.W₂ k j *
        (relu ((∑ i, net.W₁ j i * x i) + net.b₁ j) -
         relu ((∑ i, net.W₁ j i * y i) + net.b₁ j))| := by
      congr 1
      calc
        (∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k -
            ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k) =
            (∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) -
            (∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) := by ring
        _ = ∑ j, (net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j) -
            net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) :=
          Finset.sum_sub_distrib.symm
        _ = ∑ j, net.W₂ k j *
            (relu ((∑ i, net.W₁ j i * x i) + net.b₁ j) -
             relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ j, |net.W₂ k j *
        (relu ((∑ i, net.W₁ j i * x i) + net.b₁ j) -
         relu ((∑ i, net.W₁ j i * y i) + net.b₁ j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |net.W₂ k j| *
        |relu ((∑ i, net.W₁ j i * x i) + net.b₁ j) -
         relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul]
    _ ≤ ∑ j, |net.W₂ k j| * (net.firstRowLipschitz j * dist x y) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (net.abs_firstActivation_sub_le j x y) (abs_nonneg _)
    _ = net.secondRowLipschitz k * dist x y := by
      rw [Network.secondRowLipschitz, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

lemma Network.abs_secondActivation_sub_le
    (net : Network N h₁ h₂) (k : Fin h₂) (x y : Point N) :
    |relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
      relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)| ≤
      net.secondRowLipschitz k * dist x y :=
  (abs_relu_sub_relu_le _ _).trans (net.abs_secondPreactivation_sub_le k x y)

/-- Explicit pointwise Lipschitz estimate for the canonical realization. -/
theorem Network.abs_eval_sub_eval_le (net : Network N h₁ h₂) (x y : Point N) :
    |net.eval x - net.eval y| ≤ net.evalLipschitzConstant * dist x y := by
  simp only [Network.eval]
  calc
    _ = |∑ k, net.w₃ k *
        (relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
         relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k))| := by
      congr 1
      calc
        (∑ k, net.w₃ k *
            relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) +
            net.b₃ -
            ((∑ k, net.w₃ k *
              relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)) +
              net.b₃) =
            (∑ k, net.w₃ k *
              relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) -
            (∑ k, net.w₃ k *
              relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)) := by ring
        _ = ∑ k, (net.w₃ k *
              relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
            net.w₃ k *
              relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)) :=
          Finset.sum_sub_distrib.symm
        _ = ∑ k, net.w₃ k *
            (relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
             relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ ≤ ∑ k, |net.w₃ k *
        (relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
         relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |net.w₃ k| *
        |relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k) -
         relu ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * y i) + net.b₁ j)) + net.b₂ k)| := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul]
    _ ≤ ∑ k, |net.w₃ k| * (net.secondRowLipschitz k * dist x y) := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left
        (net.abs_secondActivation_sub_le k x y) (abs_nonneg _)
    _ = net.evalLipschitzConstant * dist x y := by
      rw [Network.evalLipschitzConstant, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Every fixed canonical network realization is globally Lipschitz. -/
theorem Network.lipschitzWith_eval (net : Network N h₁ h₂) :
    LipschitzWith ⟨net.evalLipschitzConstant, net.evalLipschitzConstant_nonneg⟩ net.eval := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_mk] using net.abs_eval_sub_eval_le x y

/-- A fixed network has at most linear growth in the input sup norm. -/
theorem Network.abs_eval_le_linear_growth (net : Network N h₁ h₂) (x : Point N) :
    |net.eval x| ≤
      (|net.eval 0| + net.evalLipschitzConstant) * (1 + ‖x‖) := by
  have hlip := net.abs_eval_sub_eval_le x 0
  simp only [dist_zero_right] at hlip
  have htri : |net.eval x| ≤ |net.eval x - net.eval 0| + |net.eval 0| := by
    calc
      |net.eval x| = |(net.eval x - net.eval 0) + net.eval 0| := by ring
      _ ≤ _ := abs_add _ _
  have hK := net.evalLipschitzConstant_nonneg
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  have h0 : 0 ≤ |net.eval 0| := abs_nonneg _
  calc
    |net.eval x| ≤ net.evalLipschitzConstant * ‖x‖ + |net.eval 0| :=
      htri.trans (add_le_add_right hlip _)
    _ ≤ (|net.eval 0| + net.evalLipschitzConstant) * (1 + ‖x‖) := by
      nlinarith

/-- MAX has linear growth with unit coefficient. -/
theorem abs_maximum_le_norm {N : ℕ} [NeZero N] (x : Point N) :
    |Maximum N x| ≤ ‖x‖ := by
  have h := FiniteSampleFiber.lipschitzWith_maximum.dist_le_mul x 0
  simpa only [NNReal.coe_one, one_mul, Frontier.Maximum_zero, Real.dist_eq,
    sub_zero, dist_zero_right] using h

#check @Network.evalLipschitzConstant
#check @Network.abs_eval_sub_eval_le
#check @Network.lipschitzWith_eval
#check @Network.abs_eval_le_linear_growth
#check @abs_maximum_le_norm
#print axioms Network.abs_eval_sub_eval_le
#print axioms Network.lipschitzWith_eval
#print axioms Network.abs_eval_le_linear_growth
#print axioms abs_maximum_le_norm

end MaxCaterpillar
