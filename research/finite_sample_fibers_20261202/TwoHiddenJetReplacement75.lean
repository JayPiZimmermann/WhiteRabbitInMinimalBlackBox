import research.finite_sample_fibers_20261202.TwoHiddenJetReplacement
import Mathlib.Tactic

/-!
# A fixed `(7,5)` two-hidden-layer arbitrary off-sample jet

One shifted first-hidden ReLU carries the desired affine jet.  The second
hidden layer retains the two MAX4 core gates and adds three penalized gates:
a copy of the difference gate, a shifted copy of the nonnegative base gate,
and the affine-jet carrier.  The three added gates vanish on the finite sample
and cancel the old core locally at the query.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def shiftedJetBias (L C : ℝ) (z g : Point 4) (o : ℝ) : ℝ :=
  o - L + C - ∑ i, g i * z i

def shiftedJetCarrier (L C : ℝ) (z g : Point 4) (o : ℝ) (x : Point 4) : ℝ :=
  relu ((∑ i, g i * x i) + shiftedJetBias L C z g o)

theorem shiftedJetCarrier_eq (L C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) :
    shiftedJetCarrier L C z g o x = relu (prescribedJet z g o x - L + C) := by
  apply congrArg relu
  unfold prescribedJet shiftedJetBias
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

noncomputable def twoHiddenJetReplacement75 (L : ℝ) (w : Point 4)
    (b M C : ℝ) (z g : Point 4) (o : ℝ) : Network 4 7 5 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], w, -w, g]
  b₁ := ![0, -L, 0, -L, b - (1 / 2 : ℝ), -b - (1 / 2 : ℝ),
    shiftedJetBias L C z g o]
  W₂ := ![![1, 1, -1, -1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0],
    ![1, 1, -1, -1, -M, -M, 0],
    ![0, 0, 1, 1, -M, -M, 0],
    ![0, 0, 0, 0, -M, -M, 1]]
  b₂ := ![0, 0, 0, C, 0]
  w₃ := ![1, 1, -1, -1, 1]
  b₃ := L

theorem twoHiddenJetReplacement75_eval (L : ℝ) (w : Point 4)
    (b M C : ℝ) (z g : Point 4) (o : ℝ) (x : Point 4) :
    (twoHiddenJetReplacement75 L w b M C z g o).eval x =
      relu (max42FirstPre0 L x) + relu (max42FirstPre1 L x) -
      relu (max42FirstPre0 L x - jetPenalty w b M x) -
      relu (max42FirstPre1 L x + C - jetPenalty w b M x) +
      relu (shiftedJetCarrier L C z g o x - jetPenalty w b M x) + L := by
  simp only [Network.eval, twoHiddenJetReplacement75, max42FirstPre0,
    max42FirstPre1, jetPenalty, jetProbe, shiftedJetCarrier,
    shiftedJetBias, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  have e1 : (Fin.succ 0 : Fin 4) = 1 := by decide
  have e2 : (Fin.succ (Fin.succ 0) : Fin 4) = 2 := by decide
  have e3 : (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 4) = 3 := by decide
  have e3' : (Fin.succ 2 : Fin 4) = 3 := by decide
  norm_num [e1, e2, e3, e3', Pi.neg_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  ring_nf

theorem twoHiddenJetReplacement75_of_penalty_zero
    (L : ℝ) (w : Point 4) (b M C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (hH : jetPenalty w b M x = 0)
    (hq : 0 ≤ prescribedJet z g o x - L + C) (hC : 0 ≤ C) :
    (twoHiddenJetReplacement75 L w b M C z g o).eval x = prescribedJet z g o x := by
  rw [twoHiddenJetReplacement75_eval, shiftedJetCarrier_eq, hH]
  simp only [sub_zero]
  have hB : 0 ≤ max42FirstPre1 L x := by
    exact add_nonneg (relu_nonneg _) (relu_nonneg _)
  rw [relu_of_nonneg hB, relu_relu, relu_of_nonneg hq,
    relu_of_nonneg (add_nonneg hB hC)]
  ring

theorem twoHiddenJetReplacement75_of_large_penalty
    (L : ℝ) (w : Point 4) (b M C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4)
    (h0 : max42FirstPre0 L x ≤ jetPenalty w b M x)
    (h1 : max42FirstPre1 L x + C ≤ jetPenalty w b M x)
    (hq : shiftedJetCarrier L C z g o x ≤ jetPenalty w b M x) :
    (twoHiddenJetReplacement75 L w b M C z g o).eval x =
      (lowerThresholdMax42 L).eval x := by
  rw [twoHiddenJetReplacement75_eval,
    relu_of_nonpos (sub_nonpos.mpr h0), relu_of_nonpos (sub_nonpos.mpr h1),
    relu_of_nonpos (sub_nonpos.mpr hq), lowerThresholdMax42_eval]
  have hc : relu (max42FirstPre1 L x) = max42FirstPre1 L x := by
    rw [relu_of_nonneg]
    exact add_nonneg (relu_nonneg _) (relu_nonneg _)
  rw [hc]
  have hm := relu_sub_add (max42FirstPre1 L x)
    (relu (x 0 - x 1) + relu (x 1 - L))
  dsimp only [max42FirstPre0, max42FirstPre1] at hm ⊢
  rw [max_comm] at hm
  ring_nf at hm ⊢
  linarith

def jetReplacement75Domination (L C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) : ℝ :=
  |max42FirstPre0 L x| + |max42FirstPre1 L x + C| +
    |shiftedJetCarrier L C z g o x|

theorem exists_twoHidden75_max4_offsample_value_gradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (o : ℝ) (g : Point 4) :
    ∃ net : Network 4 7 5,
      (∀ x ∈ S, net.eval x = Maximum 4 x) ∧
      (∀ᶠ x in nhds z, net.eval x = prescribedJet z g o x) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold S
  obtain ⟨w, b, hprobe, hsep⟩ := exists_affine_finite_point_separator S z hzS
  let C : ℝ := 1 + |o - L|
  obtain ⟨M, _hM, hdom⟩ := exists_penaltyScale_dominate_finite S w b hsep
    (jetReplacement75Domination L C z g o)
  let net := twoHiddenJetReplacement75 L w b M C z g o
  have hfit : ∀ x ∈ S, net.eval x = Maximum 4 x := by
    intro x hx
    have hF : jetReplacement75Domination L C z g o x ≤ jetPenalty w b M x :=
      sub_nonpos.mp (hdom x hx)
    have h0 : max42FirstPre0 L x ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacement75Domination] at hF
      linarith [abs_nonneg (max42FirstPre1 L x + C),
        abs_nonneg (shiftedJetCarrier L C z g o x)]
    have h1 : max42FirstPre1 L x + C ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacement75Domination] at hF
      linarith [abs_nonneg (max42FirstPre0 L x),
        abs_nonneg (shiftedJetCarrier L C z g o x)]
    have hq : shiftedJetCarrier L C z g o x ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacement75Domination] at hF
      linarith [abs_nonneg (max42FirstPre0 L x),
        abs_nonneg (max42FirstPre1 L x + C)]
    rw [show net = twoHiddenJetReplacement75 L w b M C z g o from rfl,
      twoHiddenJetReplacement75_of_large_penalty L w b M C z g o x h0 h1 hq,
      lowerThresholdMax42_eval_of_lower_bounds L x (hL x hx).1 (hL x hx).2]
  have hqz : 0 < prescribedJet z g o z - L + C := by
    rw [prescribedJet_self]
    dsimp only [C]
    linarith [neg_le_abs_self (o - L)]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hqevent : ∀ᶠ x in nhds z, 0 ≤ prescribedJet z g o x - L + C := by
    have hpres : Continuous (prescribedJet z g o) := by
      exact continuous_const.add
        (continuous_finset_sum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).sub continuous_const))
    have hcont : Continuous (fun x : Point 4 => prescribedJet z g o x - L + C) :=
      (hpres.sub continuous_const).add continuous_const
    exact (continuousAt_const.eventually_lt hcont.continuousAt hqz).mono
      fun _ hx => hx.le
  have hzero := eventually_jetPenalty_eq_zero w b M z hprobe
  have hlocal : ∀ᶠ x in nhds z, net.eval x = prescribedJet z g o x := by
    filter_upwards [hzero, hqevent] with x hx hqx
    exact twoHiddenJetReplacement75_of_penalty_zero L w b M C z g o x hx hqx hC
  refine ⟨net, hfit, hlocal, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @twoHiddenJetReplacement75_eval
#check @exists_twoHidden75_max4_offsample_value_gradient
#print axioms twoHiddenJetReplacement75_eval
#print axioms exists_twoHidden75_max4_offsample_value_gradient

end MaxCaterpillar.FiniteSampleFiber
