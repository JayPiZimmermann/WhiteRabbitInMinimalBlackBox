import Mathlib.Analysis.Calculus.ContDiff.Basic
import MaxCaterpillar.Frontier.Basic
import research.finite_sample_fibers_20261202.GeneralEvaluation

/-!
# Polynomial models on finite-sample gate cells

For arbitrary input dimension, hidden widths, and finite indexed batch, this
file freezes every ReLU gate at a base parameter.  The resulting evaluator is
an explicit expression made from coordinate projections, finite sums, and
products, hence is globally `C∞` in the parameters.  On the gate cell of the
base parameter it is exactly the repository's canonical network evaluator.

At a strict batch the gate cell is a neighborhood.  Consequently actual batch
evaluation is locally equal to the frozen polynomial model, is `C∞` there,
and its exact nonlinear fiber is locally the polynomial model's level set.
No constant-rank or manifold conclusion is inferred from strictness alone.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.GateCellPolynomial

open BigOperators Filter Topology
open GeneralEvaluation

variable {N h₁ h₂ k : ℕ}

/-- The first-hidden-layer output with the gate frozen at `base`. -/
noncomputable def frozenFirst (base : Params N h₁ h₂) (x : Point N)
    (j : Fin h₁) (p : Params N h₁ h₂) : ℝ :=
  if 0 < rawFirst x j base then rawFirst x j p else 0

/-- The second-hidden-layer preactivation after freezing the first-layer gates. -/
noncomputable def frozenRawSecond (base : Params N h₁ h₂) (x : Point N)
    (q : Fin h₂) (p : Params N h₁ h₂) : ℝ :=
  (∑ j, w2coord q j p * frozenFirst base x j p) + b2coord q p

/-- The second-hidden-layer output with both layers' gates frozen at `base`. -/
noncomputable def frozenSecond (base : Params N h₁ h₂) (x : Point N)
    (q : Fin h₂) (p : Params N h₁ h₂) : ℝ :=
  if 0 < rawSecond x q base then frozenRawSecond base x q p else 0

/-- Evaluation with every observed gate frozen at `base`.

After the two finite `if` choices have been resolved, this expression has
degree at most three in the physical parameters. -/
noncomputable def frozenEval (base : Params N h₁ h₂) (x : Point N)
    (p : Params N h₁ h₂) : ℝ :=
  (∑ q, w3coord q p * frozenSecond base x q p) + b3coord p

/-- The canonical frozen-gate polynomial model for an indexed batch. -/
noncomputable def frozenBatchEvaluation (base : Params N h₁ h₂)
    (inputs : Fin k → Point N) (p : Params N h₁ h₂) : Fin k → ℝ :=
  fun s ↦ frozenEval base (inputs s) p

/-- Parameters in the same finite observed gate cell have the same positivity
pattern at every first- and second-hidden-layer preactivation. -/
def SameObservedGates (base : Params N h₁ h₂) (inputs : Fin k → Point N)
    (p : Params N h₁ h₂) : Prop :=
  (∀ s j, (0 < rawFirst (inputs s) j p ↔ 0 < rawFirst (inputs s) j base)) ∧
  (∀ s q, (0 < rawSecond (inputs s) q p ↔ 0 < rawSecond (inputs s) q base))

theorem sameObservedGates_self (base : Params N h₁ h₂)
    (inputs : Fin k → Point N) : SameObservedGates base inputs base := by
  exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-! ## The frozen evaluator is globally smooth -/

theorem contDiff_rawFirst (x : Point N) (j : Fin h₁) :
    ContDiff ℝ ⊤ (rawFirst (h₂ := h₂) x j) := by
  exact (ContDiff.sum (s := Finset.univ) (fun i _ ↦
    (w1coord j i).contDiff.mul (contDiff_const (c := x i)))).add
      (b1coord j).contDiff

theorem contDiff_frozenFirst (base : Params N h₁ h₂) (x : Point N)
    (j : Fin h₁) : ContDiff ℝ ⊤ (frozenFirst base x j) := by
  unfold frozenFirst
  split_ifs
  · exact contDiff_rawFirst x j
  · exact contDiff_const

theorem contDiff_frozenRawSecond (base : Params N h₁ h₂) (x : Point N)
    (q : Fin h₂) : ContDiff ℝ ⊤ (frozenRawSecond base x q) := by
  exact (ContDiff.sum (s := Finset.univ) (fun j _ ↦
    (w2coord q j).contDiff.mul (contDiff_frozenFirst base x j))).add
      (b2coord q).contDiff

theorem contDiff_frozenSecond (base : Params N h₁ h₂) (x : Point N)
    (q : Fin h₂) : ContDiff ℝ ⊤ (frozenSecond base x q) := by
  unfold frozenSecond
  split_ifs
  · exact contDiff_frozenRawSecond base x q
  · exact contDiff_const

theorem contDiff_frozenEval (base : Params N h₁ h₂) (x : Point N) :
    ContDiff ℝ ⊤ (frozenEval base x) := by
  exact (ContDiff.sum (s := Finset.univ) (fun q _ ↦
    (w3coord q).contDiff.mul (contDiff_frozenSecond base x q))).add
      b3coord.contDiff

/-- The fixed-gate batch evaluator is globally infinitely differentiable. -/
theorem contDiff_frozenBatchEvaluation (base : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    ContDiff ℝ ⊤ (frozenBatchEvaluation base inputs) := by
  rw [contDiff_pi]
  intro s
  exact contDiff_frozenEval base (inputs s)

/-! ## Agreement with actual evaluation on the gate cell -/

private theorem frozenFirst_eq_relu {base p : Params N h₁ h₂} {x : Point N}
    {j : Fin h₁} (hgate : 0 < rawFirst x j p ↔ 0 < rawFirst x j base) :
    frozenFirst base x j p = relu (rawFirst x j p) := by
  by_cases hbase : 0 < rawFirst x j base
  · have hp : 0 < rawFirst x j p := hgate.mpr hbase
    rw [frozenFirst, if_pos hbase, Frontier.relu_of_nonneg hp.le]
  · have hp : ¬ 0 < rawFirst x j p := fun hp ↦ hbase (hgate.mp hp)
    rw [frozenFirst, if_neg hbase, Frontier.relu_of_nonpos (le_of_not_gt hp)]

private theorem frozenRawSecond_eq_rawSecond {base p : Params N h₁ h₂}
    {x : Point N} {q : Fin h₂}
    (hfirst : ∀ j, 0 < rawFirst x j p ↔ 0 < rawFirst x j base) :
    frozenRawSecond base x q p = rawSecond x q p := by
  unfold frozenRawSecond rawSecond
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [frozenFirst_eq_relu (hfirst j)]

private theorem frozenSecond_eq_relu {base p : Params N h₁ h₂} {x : Point N}
    {q : Fin h₂}
    (hfirst : ∀ j, 0 < rawFirst x j p ↔ 0 < rawFirst x j base)
    (hsecond : 0 < rawSecond x q p ↔ 0 < rawSecond x q base) :
    frozenSecond base x q p = relu (rawSecond x q p) := by
  by_cases hbase : 0 < rawSecond x q base
  · have hp : 0 < rawSecond x q p := hsecond.mpr hbase
    rw [frozenSecond, if_pos hbase, frozenRawSecond_eq_rawSecond hfirst,
      Frontier.relu_of_nonneg hp.le]
  · have hp : ¬ 0 < rawSecond x q p := fun hp ↦ hbase (hsecond.mp hp)
    rw [frozenSecond, if_neg hbase, Frontier.relu_of_nonpos (le_of_not_gt hp)]

private theorem frozenEval_eq_eval {base p : Params N h₁ h₂} {x : Point N}
    (hfirst : ∀ j, 0 < rawFirst x j p ↔ 0 < rawFirst x j base)
    (hsecond : ∀ q, 0 < rawSecond x q p ↔ 0 < rawSecond x q base) :
    frozenEval base x p = (ofParams p).eval x := by
  have heval : (ofParams p).eval x =
      (∑ q, w3coord q p * relu (rawSecond x q p)) + b3coord p := rfl
  rw [heval]
  unfold frozenEval
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [frozenSecond_eq_relu hfirst (hsecond q)]

/-- On its observed gate cell, the frozen model is exactly actual canonical
batch evaluation. -/
theorem batchEvaluation_eq_frozenBatchEvaluation_of_sameObservedGates
    {base p : Params N h₁ h₂} {inputs : Fin k → Point N}
    (hgates : SameObservedGates base inputs p) :
    batchEvaluation inputs p = frozenBatchEvaluation base inputs p := by
  funext s
  exact (frozenEval_eq_eval (hgates.1 s) (hgates.2 s)).symm

/-! ## Strict batches have a polynomial neighborhood -/

theorem continuous_rawSecond (x : Point N) (q : Fin h₂) :
    Continuous (rawSecond (h₁ := h₁) x q) := by
  exact (continuous_finset_sum _ (fun j _ ↦
    (w2coord q j).continuous.mul
      (Frontier.continuous_relu.comp (contDiff_rawFirst x j).continuous))).add
        (b2coord q).continuous

private theorem eventually_pos_iff_of_continuousAt_ne_zero
    {E : Type*} [TopologicalSpace E] {f : E → ℝ} {p : E}
    (hf : ContinuousAt f p) (hp : f p ≠ 0) :
    ∀ᶠ q in nhds p, (0 < f q ↔ 0 < f p) := by
  by_cases hpos : 0 < f p
  · filter_upwards [hf.eventually (lt_mem_nhds hpos)] with q hq
    exact ⟨fun _ ↦ hpos, fun _ ↦ hq⟩
  · have hneg : f p < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hp
    filter_upwards [hf.eventually (gt_mem_nhds hneg)] with q hq
    exact ⟨fun hqpos ↦ ((not_lt_of_ge hq.le) hqpos).elim,
      fun hp0 ↦ (hpos hp0).elim⟩

/-- At a strict batch, all observed gates remain fixed in a neighborhood. -/
theorem eventually_sameObservedGates (base : Params N h₁ h₂)
    (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j base ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q base ≠ 0) :
    ∀ᶠ p in nhds base, SameObservedGates base inputs p := by
  have hf : ∀ᶠ p in nhds base,
      ∀ s j, 0 < rawFirst (inputs s) j p ↔ 0 < rawFirst (inputs s) j base :=
    Filter.eventually_all.mpr fun s ↦ Filter.eventually_all.mpr fun j ↦
      eventually_pos_iff_of_continuousAt_ne_zero
        (contDiff_rawFirst (h₂ := h₂) (inputs s) j).continuous.continuousAt
        (hfirst s j)
  have hs : ∀ᶠ p in nhds base,
      ∀ s q, 0 < rawSecond (inputs s) q p ↔ 0 < rawSecond (inputs s) q base :=
    Filter.eventually_all.mpr fun s ↦ Filter.eventually_all.mpr fun q ↦
      eventually_pos_iff_of_continuousAt_ne_zero
        (continuous_rawSecond (h₁ := h₁) (inputs s) q).continuousAt
        (hsecond s q)
  exact hf.and hs

/-- At a strict batch, actual canonical evaluation eventually equals one
globally smooth frozen-gate polynomial model. -/
theorem eventually_batchEvaluation_eq_frozenBatchEvaluation
    (base : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j base ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q base ≠ 0) :
    batchEvaluation inputs =ᶠ[nhds base] frozenBatchEvaluation base inputs := by
  filter_upwards [eventually_sameObservedGates base inputs hfirst hsecond] with p hp
  exact batchEvaluation_eq_frozenBatchEvaluation_of_sameObservedGates hp

/-- Actual arbitrary-batch evaluation is infinitely differentiable at every
strict observed gate configuration. -/
theorem contDiffAt_batchEvaluation_top (base : Params N h₁ h₂)
    (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j base ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q base ≠ 0) :
    ContDiffAt ℝ ⊤ (batchEvaluation inputs) base := by
  exact (contDiff_frozenBatchEvaluation base inputs).contDiffAt.congr_of_eventuallyEq
    (eventually_batchEvaluation_eq_frozenBatchEvaluation base inputs hfirst hsecond)

/-- At a strict batch, the exact nonlinear fiber is locally the level set of
the explicit globally smooth frozen-gate model. -/
theorem eventually_batchFiber_iff_frozenBatchFiber
    (base : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j base ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q base ≠ 0) :
    ∀ᶠ p in nhds base,
      (batchEvaluation inputs p = batchEvaluation inputs base ↔
        frozenBatchEvaluation base inputs p = frozenBatchEvaluation base inputs base) := by
  have hbase := batchEvaluation_eq_frozenBatchEvaluation_of_sameObservedGates
    (sameObservedGates_self base inputs)
  filter_upwards [eventually_batchEvaluation_eq_frozenBatchEvaluation
    base inputs hfirst hsecond] with p hp
  rw [hp, hbase]

/-! ## Full biased Max4 `(6,3)` specialization -/

/-- Every strict finite batch for the full biased Max4 `(6,3)` architecture
has a canonical globally smooth gate-frozen polynomial model which agrees with
actual evaluation in a neighborhood. -/
theorem max4_6_3_eventually_polynomial_model
    (base : Params 4 6 3) (inputs : Fin k → Point 4)
    (hfirst : ∀ s j, rawFirst (inputs s) j base ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q base ≠ 0) :
    batchEvaluation inputs =ᶠ[nhds base] frozenBatchEvaluation base inputs ∧
      ContDiff ℝ ⊤ (frozenBatchEvaluation base inputs) ∧
      ContDiffAt ℝ ⊤ (batchEvaluation inputs) base :=
  ⟨eventually_batchEvaluation_eq_frozenBatchEvaluation base inputs hfirst hsecond,
    contDiff_frozenBatchEvaluation base inputs,
    contDiffAt_batchEvaluation_top base inputs hfirst hsecond⟩

#check @contDiff_frozenBatchEvaluation
#check @batchEvaluation_eq_frozenBatchEvaluation_of_sameObservedGates
#check @eventually_sameObservedGates
#check @eventually_batchEvaluation_eq_frozenBatchEvaluation
#check @contDiffAt_batchEvaluation_top
#check @eventually_batchFiber_iff_frozenBatchFiber
#check @max4_6_3_eventually_polynomial_model

#print axioms contDiff_frozenBatchEvaluation
#print axioms batchEvaluation_eq_frozenBatchEvaluation_of_sameObservedGates
#print axioms eventually_sameObservedGates
#print axioms eventually_batchEvaluation_eq_frozenBatchEvaluation
#print axioms contDiffAt_batchEvaluation_top
#print axioms eventually_batchFiber_iff_frozenBatchFiber
#print axioms max4_6_3_eventually_polynomial_model

end MaxCaterpillar.FiniteSampleFiber.GateCellPolynomial
