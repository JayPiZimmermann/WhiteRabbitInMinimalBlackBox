import research.finite_sample_fibers_20261202.OffSampleClampJet
import research.finite_sample_fibers_20261202.MultipleOffSampleFreedom
import research.finite_sample_fibers_20261202.Same63JetHelpers
import MaxNN.Logic.Lukasiewicz.PaperNetworkModel
import Mathlib.Tactic

/-!
# Fixed two-hidden-layer replacement by an arbitrary off-sample jet

The first two second-hidden gates are the usual finite MAX4 core.  Two more
are penalized copies of those gates.  Near the query the penalty is zero, so
the old gates cancel exactly, even at their ReLU boundaries.  The last two
second-hidden gates carry the prescribed affine jet.  On the finite sample a
large penalty turns off all four added gates, leaving the MAX4 core unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def max42FirstPre0 (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 0 - x 1) + relu (x 1 - L) -
    relu (x 2 - x 3) - relu (x 3 - L)

def max42FirstPre1 (L : ℝ) (x : Point 4) : ℝ :=
  relu (x 2 - x 3) + relu (x 3 - L)

def jetReplacementBias (L : ℝ) (z g : Point 4) (o : ℝ) : ℝ :=
  o - L - ∑ i, g i * z i

def rawJetCarrier (L : ℝ) (z g : Point 4) (o : ℝ) (x : Point 4) : ℝ :=
  relu ((∑ i, g i * x i) + jetReplacementBias L z g o) -
    relu (-((∑ i, g i * x i) + jetReplacementBias L z g o))

theorem rawJetCarrier_eq (L : ℝ) (z g : Point 4) (o : ℝ) (x : Point 4) :
    rawJetCarrier L z g o x = prescribedJet z g o x - L := by
  rw [rawJetCarrier, relu_sub_relu_neg]
  unfold prescribedJet jetReplacementBias
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  ring

/-- A fixed two-hidden-layer `(8,6)` network. -/
noncomputable def twoHiddenJetReplacement (L : ℝ) (w : Point 4) (b M C : ℝ)
    (z g : Point 4) (o : ℝ) : Network 4 8 6 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], w, -w, g, -g]
  b₁ := ![0, -L, 0, -L, b - (1 / 2 : ℝ), -b - (1 / 2 : ℝ),
    jetReplacementBias L z g o, -jetReplacementBias L z g o]
  W₂ := ![![1, 1, -1, -1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![1, 1, -1, -1, -M, -M, 0, 0],
    ![0, 0, 1, 1, -M, -M, 0, 0],
    ![0, 0, 0, 0, -M, -M, 1, -1],
    ![0, 0, 0, 0, -M, -M, 0, 0]]
  b₂ := ![0, 0, 0, 0, C, C]
  w₃ := ![1, 1, -1, -1, 1, -1]
  b₃ := L

theorem twoHiddenJetReplacement_eval (L : ℝ) (w : Point 4) (b M C : ℝ)
    (z g : Point 4) (o : ℝ) (x : Point 4) :
    (twoHiddenJetReplacement L w b M C z g o).eval x =
      relu (max42FirstPre0 L x) + relu (max42FirstPre1 L x) -
      relu (max42FirstPre0 L x - jetPenalty w b M x) -
      relu (max42FirstPre1 L x - jetPenalty w b M x) +
      relu (rawJetCarrier L z g o x + C - jetPenalty w b M x) -
      relu (C - jetPenalty w b M x) + L := by
  simp only [Network.eval, twoHiddenJetReplacement, max42FirstPre0,
    max42FirstPre1, jetPenalty, jetProbe, prescribedJet,
    jetReplacementBias, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  have e1 : (Fin.succ 0 : Fin 4) = 1 := by decide
  have e2 : (Fin.succ (Fin.succ 0) : Fin 4) = 2 := by decide
  have e3 : (Fin.succ (Fin.succ (Fin.succ 0)) : Fin 4) = 3 := by decide
  have e3' : (Fin.succ 2 : Fin 4) = 3 := by decide
  norm_num [e1, e2, e3, e3', Pi.neg_apply, rawJetCarrier,
    jetReplacementBias, Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring_nf

theorem twoHiddenJetReplacement_of_penalty_zero
    (L : ℝ) (w : Point 4) (b M C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) (hH : jetPenalty w b M x = 0)
    (hq : 0 ≤ prescribedJet z g o x - L + C) (hC : 0 ≤ C) :
    (twoHiddenJetReplacement L w b M C z g o).eval x = prescribedJet z g o x := by
  rw [twoHiddenJetReplacement_eval, rawJetCarrier_eq, hH]
  simp only [sub_zero]
  rw [relu_of_nonneg hq, relu_of_nonneg hC]
  ring

theorem twoHiddenJetReplacement_of_large_penalty
    (L : ℝ) (w : Point 4) (b M C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4)
    (h0 : max42FirstPre0 L x ≤ jetPenalty w b M x)
    (h1 : max42FirstPre1 L x ≤ jetPenalty w b M x)
    (hq : prescribedJet z g o x - L + C ≤ jetPenalty w b M x)
    (hC : C ≤ jetPenalty w b M x) :
    (twoHiddenJetReplacement L w b M C z g o).eval x =
      (lowerThresholdMax42 L).eval x := by
  rw [twoHiddenJetReplacement_eval, rawJetCarrier_eq,
    relu_of_nonpos (sub_nonpos.mpr h0), relu_of_nonpos (sub_nonpos.mpr h1),
    relu_of_nonpos (sub_nonpos.mpr hq), relu_of_nonpos (sub_nonpos.mpr hC),
    lowerThresholdMax42_eval]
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

def jetReplacementDomination (L C : ℝ) (z g : Point 4) (o : ℝ)
    (x : Point 4) : ℝ :=
  |max42FirstPre0 L x| + |max42FirstPre1 L x| +
    |prescribedJet z g o x - L + C| + |C|

/-- Every finite MAX4 design and every off-sample query admit a fixed
two-hidden-layer `(8,6)` interpolant with simultaneously arbitrary output and
arbitrary input gradient at the query. -/
theorem exists_twoHidden_max4_offsample_value_gradient
    (S : Finset (Point 4)) (z : Point 4) (hzS : z ∉ S)
    (o : ℝ) (g : Point 4) :
    ∃ net : Network 4 8 6,
      (∀ x ∈ S, net.eval x = Maximum 4 x) ∧
      (∀ᶠ x in nhds z, net.eval x = prescribedJet z g o x) ∧
      net.eval z = o ∧
      HasFDerivAt net.eval (jetInputGradientCLM g) z := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold S
  obtain ⟨w, b, hprobe, hsep⟩ := exists_affine_finite_point_separator S z hzS
  let C : ℝ := 1 + |o - L|
  obtain ⟨M, hM, hdom⟩ := exists_penaltyScale_dominate_finite S w b hsep
    (jetReplacementDomination L C z g o)
  let net := twoHiddenJetReplacement L w b M C z g o
  have hfit : ∀ x ∈ S, net.eval x = Maximum 4 x := by
    intro x hx
    have hF : jetReplacementDomination L C z g o x ≤ jetPenalty w b M x :=
      sub_nonpos.mp (hdom x hx)
    have h0 : max42FirstPre0 L x ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacementDomination] at hF
      linarith [abs_nonneg (max42FirstPre1 L x),
        abs_nonneg (prescribedJet z g o x - L + C), abs_nonneg C]
    have h1 : max42FirstPre1 L x ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacementDomination] at hF
      linarith [abs_nonneg (max42FirstPre0 L x),
        abs_nonneg (prescribedJet z g o x - L + C), abs_nonneg C]
    have hq : prescribedJet z g o x - L + C ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacementDomination] at hF
      linarith [abs_nonneg (max42FirstPre0 L x),
        abs_nonneg (max42FirstPre1 L x), abs_nonneg C]
    have hC : C ≤ jetPenalty w b M x := by
      apply (le_abs_self _).trans
      dsimp only [jetReplacementDomination] at hF
      linarith [abs_nonneg (max42FirstPre0 L x),
        abs_nonneg (max42FirstPre1 L x),
        abs_nonneg (prescribedJet z g o x - L + C)]
    rw [show net = twoHiddenJetReplacement L w b M C z g o from rfl,
      twoHiddenJetReplacement_of_large_penalty L w b M C z g o x h0 h1 hq hC,
      lowerThresholdMax42_eval_of_lower_bounds L x (hL x hx).1 (hL x hx).2]
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hqz : 0 < prescribedJet z g o z - L + C := by
    rw [prescribedJet_self]
    dsimp only [C]
    linarith [neg_le_abs_self (o - L)]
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
    exact twoHiddenJetReplacement_of_penalty_zero L w b M C z g o x hx hqx hCpos.le
  refine ⟨net, hfit, hlocal, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self]
  · exact (prescribedJet_hasFDerivAt z g o).congr_of_eventuallyEq hlocal

#check @twoHiddenJetReplacement_eval
#check @twoHiddenJetReplacement_of_penalty_zero
#check @twoHiddenJetReplacement_of_large_penalty
#check @exists_twoHidden_max4_offsample_value_gradient
#print axioms twoHiddenJetReplacement_eval
#print axioms exists_twoHidden_max4_offsample_value_gradient

end MaxCaterpillar.FiniteSampleFiber
