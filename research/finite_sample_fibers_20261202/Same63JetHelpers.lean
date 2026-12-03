import research.finite_sample_fibers_20261202.OffSampleClampJet
import Mathlib.Tactic

/-!
# Finite domination and locally active affine carriers

These semantic lemmas isolate the two ingredients needed by a spare ReLU
gate: a separator penalty can dominate arbitrary finitely many preactivations,
while vanishing identically near the off-sample query; and a sufficiently
shifted affine carrier is then active on that neighborhood.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

variable {N : ℕ}

/-- One separator penalty, with a scale independent of sample cardinality,
dominates an arbitrary real-valued function on a finite sample. -/
theorem exists_penaltyScale_dominate_finite
    (S : Finset (Point N)) (w : Point N) (b : ℝ)
    (hsep : ∀ x ∈ S, 1 ≤ |jetProbe w b x|) (F : Point N → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ S, F x - jetPenalty w b M x ≤ 0 := by
  classical
  let D : ℝ := 1 + ∑ x in S, |F x|
  let M : ℝ := 2 * D
  have hsum : 0 ≤ ∑ x in S, |F x| :=
    Finset.sum_nonneg fun x _ => abs_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; linarith
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hD
  refine ⟨M, hM, ?_⟩
  intro x hx
  have hterm : |F x| ≤ ∑ y in S, |F y| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (F y)) hx
  have hscale : 2 * |F x| ≤ M := by
    dsimp only [M, D]
    linarith
  have hpen : |F x| ≤ jetPenalty w b M x :=
    jetPenalty_margin w b M |F x| hM hscale x (hsep x hx)
  exact sub_nonpos.mpr ((le_abs_self (F x)).trans hpen)

/-- The positive shift `1+|q(z)|` makes the affine carrier strictly active at
the query.  If the separator penalty vanishes locally, the shifted ReLU minus
its shift is exactly `q` on a neighborhood. -/
theorem eventually_active_affineCarrier
    (w : Point N) (b M : ℝ) (z g : Point N) (o : ℝ)
    (hprobe : jetProbe w b z = 0) :
    let C := 1 + |prescribedJet z g o z|
    ∀ᶠ x in nhds z,
      relu (prescribedJet z g o x + C - jetPenalty w b M x) - C =
        prescribedJet z g o x := by
  let C : ℝ := 1 + |prescribedJet z g o z|
  have hC : 0 < prescribedJet z g o z + C := by
    dsimp only [C]
    linarith [neg_le_abs_self (prescribedJet z g o z)]
  have hpositive : ∀ᶠ x in nhds z, 0 < prescribedJet z g o x + C := by
    have hcont : Continuous (prescribedJet z g o) := by
      exact continuous_const.add
        (continuous_finset_sum _ fun i _ =>
          continuous_const.mul ((continuous_apply i).sub continuous_const))
    exact continuousAt_const.eventually_lt
      (hcont.add continuous_const).continuousAt hC
  have hzero := eventually_jetPenalty_eq_zero w b M z hprobe
  filter_upwards [hpositive, hzero] with x hx hpen
  rw [hpen, sub_zero, relu_of_nonneg hx.le]
  ring

#check @exists_penaltyScale_dominate_finite
#check @eventually_active_affineCarrier
#print axioms exists_penaltyScale_dominate_finite
#print axioms eventually_active_affineCarrier

end MaxCaterpillar.FiniteSampleFiber
