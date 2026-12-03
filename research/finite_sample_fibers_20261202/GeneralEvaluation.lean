import MaxCaterpillar.Fiber.Basic
import MaxCaterpillar.Fiber.GatingAbstractions.Regularity
import MaxCaterpillar.Frontier.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Rank

/-!
# Arbitrary finite-batch fibers for two-hidden-layer ReLU networks

This file differentiates the repository's canonical two-hidden-layer evaluator
for arbitrary input dimension and hidden widths.  For a batch indexed by
`Fin k`, a strict batch supplies `k` scalar linearized constraints.  Their
rank is at most `k`; if the batch derivative is surjective, the entire exact
batch level set is locally a regular manifold of codimension `k`.

Strict gates alone do not imply surjectivity or locally constant rank.  The
unconditional dimension result below concerns the kernel of the linearized
constraints; the regular-fiber result states surjectivity explicitly.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.GeneralEvaluation

open BigOperators Filter Topology Fiber

variable {N h₁ h₂ k : ℕ}

abbrev Params (N h₁ h₂ : ℕ) := ParameterSpace N h₁ h₂

noncomputable def ofParams (p : Params N h₁ h₂) : Network N h₁ h₂ :=
  (networkEquivParameters N h₁ h₂).symm p

noncomputable def w1coord (j : Fin h₁) (i : Fin N) : Params N h₁ h₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj j : (Fin h₁ → Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).comp
      (ContinuousLinearMap.fst ℝ _ _))

noncomputable def b1coord (j : Fin h₁) : Params N h₁ h₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

noncomputable def w2coord (q : Fin h₂) (j : Fin h₁) : Params N h₁ h₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin h₁ → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj q : (Fin h₂ → Fin h₁ → ℝ) →L[ℝ] (Fin h₁ → ℝ)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

noncomputable def b2coord (q : Fin h₂) : Params N h₁ h₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj q).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

noncomputable def w3coord (q : Fin h₂) : Params N h₁ h₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj q).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))

noncomputable def b3coord : Params N h₁ h₂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))))

@[simp] theorem w1coord_apply (p : Params N h₁ h₂) (j : Fin h₁) (i : Fin N) :
    w1coord j i p = (ofParams p).W₁ j i := rfl

@[simp] theorem b1coord_apply (p : Params N h₁ h₂) (j : Fin h₁) :
    b1coord j p = (ofParams p).b₁ j := rfl

@[simp] theorem w2coord_apply (p : Params N h₁ h₂) (q : Fin h₂) (j : Fin h₁) :
    w2coord q j p = (ofParams p).W₂ q j := rfl

@[simp] theorem b2coord_apply (p : Params N h₁ h₂) (q : Fin h₂) :
    b2coord q p = (ofParams p).b₂ q := rfl

@[simp] theorem w3coord_apply (p : Params N h₁ h₂) (q : Fin h₂) :
    w3coord q p = (ofParams p).w₃ q := rfl

@[simp] theorem b3coord_apply (p : Params N h₁ h₂) :
    b3coord p = (ofParams p).b₃ := rfl

private theorem strict_relu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {p : E}
    (hf : HasStrictFDerivAt f f' p) (hp : f p ≠ 0) :
    HasStrictFDerivAt (fun q => relu (f q)) (if 0 < f p then f' else 0) p := by
  by_cases hpos : 0 < f p
  · rw [if_pos hpos]
    apply hf.congr_of_eventuallyEq
    filter_upwards [hf.hasFDerivAt.continuousAt.eventually (lt_mem_nhds hpos)] with q hq
    exact (Frontier.relu_of_nonneg hq.le).symm
  · rw [if_neg hpos]
    apply (hasStrictFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
    have hneg : f p < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hp
    filter_upwards [hf.hasFDerivAt.continuousAt.eventually (gt_mem_nhds hneg)] with q hq
    exact (Frontier.relu_of_nonpos hq.le).symm

noncomputable def rawFirst (x : Point N) (j : Fin h₁) (p : Params N h₁ h₂) : ℝ :=
  (∑ i, w1coord j i p * x i) + b1coord j p

noncomputable def rawFirstD (x : Point N) (j : Fin h₁) : Params N h₁ h₂ →L[ℝ] ℝ :=
  (∑ i, x i • w1coord j i) + b1coord j

noncomputable def firstD (p : Params N h₁ h₂) (x : Point N) (j : Fin h₁) :
    Params N h₁ h₂ →L[ℝ] ℝ :=
  if 0 < rawFirst x j p then rawFirstD x j else 0

noncomputable def rawSecond (x : Point N) (q : Fin h₂) (p : Params N h₁ h₂) : ℝ :=
  (∑ j, w2coord q j p * relu (rawFirst x j p)) + b2coord q p

noncomputable def rawSecondD (p : Params N h₁ h₂) (x : Point N) (q : Fin h₂) :
    Params N h₁ h₂ →L[ℝ] ℝ :=
  (∑ j, ((w2coord q j p) • firstD p x j +
    relu (rawFirst x j p) • w2coord q j)) + b2coord q

noncomputable def secondD (p : Params N h₁ h₂) (x : Point N) (q : Fin h₂) :
    Params N h₁ h₂ →L[ℝ] ℝ :=
  if 0 < rawSecond x q p then rawSecondD p x q else 0

noncomputable def evalD (p : Params N h₁ h₂) (x : Point N) :
    Params N h₁ h₂ →L[ℝ] ℝ :=
  (∑ q, ((w3coord q p) • secondD p x q +
    relu (rawSecond x q p) • w3coord q)) + b3coord

/-- The physical direction which changes only the scalar output bias. -/
noncomputable def outputBiasDirection : Params N h₁ h₂ :=
  (0, 0, 0, 0, 0, 1)

@[simp] theorem w1coord_outputBiasDirection (j : Fin h₁) (i : Fin N) :
    w1coord j i (outputBiasDirection : Params N h₁ h₂) = 0 := rfl

@[simp] theorem b1coord_outputBiasDirection (j : Fin h₁) :
    b1coord j (outputBiasDirection : Params N h₁ h₂) = 0 := rfl

@[simp] theorem w2coord_outputBiasDirection (q : Fin h₂) (j : Fin h₁) :
    w2coord q j (outputBiasDirection : Params N h₁ h₂) = 0 := rfl

@[simp] theorem b2coord_outputBiasDirection (q : Fin h₂) :
    b2coord q (outputBiasDirection : Params N h₁ h₂) = 0 := rfl

@[simp] theorem w3coord_outputBiasDirection (q : Fin h₂) :
    w3coord q (outputBiasDirection : Params N h₁ h₂) = 0 := rfl

@[simp] theorem b3coord_outputBiasDirection :
    b3coord (outputBiasDirection : Params N h₁ h₂) = 1 := rfl

@[simp] theorem rawFirstD_outputBiasDirection (x : Point N) (j : Fin h₁) :
    rawFirstD (h₂ := h₂) x j (outputBiasDirection : Params N h₁ h₂) = 0 := by
  simp only [rawFirstD, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, w1coord_outputBiasDirection, b1coord_outputBiasDirection,
    mul_zero, Finset.sum_const_zero, zero_add]

@[simp] theorem firstD_outputBiasDirection (p : Params N h₁ h₂)
    (x : Point N) (j : Fin h₁) :
    firstD p x j (outputBiasDirection : Params N h₁ h₂) = 0 := by
  unfold firstD
  split_ifs <;> simp

@[simp] theorem rawSecondD_outputBiasDirection (p : Params N h₁ h₂)
    (x : Point N) (q : Fin h₂) :
    rawSecondD p x q (outputBiasDirection : Params N h₁ h₂) = 0 := by
  simp only [rawSecondD, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, firstD_outputBiasDirection, w2coord_outputBiasDirection,
    b2coord_outputBiasDirection, mul_zero, add_zero, Finset.sum_const_zero,
    zero_add]

@[simp] theorem secondD_outputBiasDirection (p : Params N h₁ h₂)
    (x : Point N) (q : Fin h₂) :
    secondD p x q (outputBiasDirection : Params N h₁ h₂) = 0 := by
  unfold secondD
  split_ifs <;> simp

@[simp] theorem evalD_outputBiasDirection (p : Params N h₁ h₂) (x : Point N) :
    evalD p x (outputBiasDirection : Params N h₁ h₂) = 1 := by
  simp only [evalD, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, secondD_outputBiasDirection, w3coord_outputBiasDirection,
    b3coord_outputBiasDirection, mul_zero, add_zero, Finset.sum_const_zero,
    zero_add]

theorem strict_rawFirst (x : Point N) (j : Fin h₁) (p : Params N h₁ h₂) :
    HasStrictFDerivAt (rawFirst x j) (rawFirstD x j) p := by
  exact (HasStrictFDerivAt.sum (u := Finset.univ) (fun i _ =>
    (w1coord j i).hasStrictFDerivAt.mul_const (x i))).add
      (b1coord j).hasStrictFDerivAt

/-- Strict derivative of canonical network evaluation at one input. -/
theorem hasStrictFDerivAt_eval (p : Params N h₁ h₂) (x : Point N)
    (hfirst : ∀ j, rawFirst x j p ≠ 0)
    (hsecond : ∀ q, rawSecond x q p ≠ 0) :
    HasStrictFDerivAt (fun r => (ofParams r).eval x) (evalD p x) p := by
  have hf : ∀ j, HasStrictFDerivAt (fun r => relu (rawFirst x j r))
      (firstD p x j) p :=
    fun j => strict_relu (strict_rawFirst x j p) (hfirst j)
  have hs : ∀ q, HasStrictFDerivAt (rawSecond x q) (rawSecondD p x q) p := by
    intro q
    exact (HasStrictFDerivAt.sum (u := Finset.univ) (fun j _ =>
      (w2coord q j).hasStrictFDerivAt.mul (hf j))).add
        (b2coord q).hasStrictFDerivAt
  have hr : ∀ q, HasStrictFDerivAt (fun r => relu (rawSecond x q r))
      (secondD p x q) p :=
    fun q => strict_relu (hs q) (hsecond q)
  exact (HasStrictFDerivAt.sum (u := Finset.univ) (fun q _ =>
    (w3coord q).hasStrictFDerivAt.mul (hr q))).add b3coord.hasStrictFDerivAt

/-- Simultaneous evaluation at `k` (indexed, possibly repeated) inputs. -/
noncomputable def batchEvaluation (inputs : Fin k → Point N) :
    Params N h₁ h₂ → (Fin k → ℝ) :=
  fun p s => (ofParams p).eval (inputs s)

noncomputable def batchEvaluationD (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) : Params N h₁ h₂ →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun s => evalD p (inputs s)

/-- A strict batch makes the displayed batch map its actual strict derivative. -/
theorem hasStrictFDerivAt_batchEvaluation (p : Params N h₁ h₂)
    (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    HasStrictFDerivAt (batchEvaluation inputs) (batchEvaluationD p inputs) p := by
  exact hasStrictFDerivAt_pi.mpr fun s =>
    hasStrictFDerivAt_eval p (inputs s) (hfirst s) (hsecond s)

@[simp] theorem batchEvaluationD_outputBiasDirection (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    batchEvaluationD p inputs (outputBiasDirection : Params N h₁ h₂) = 1 := by
  funext s
  exact evalD_outputBiasDirection p (inputs s)

/-- The number of real parameters in an arbitrary two-hidden-layer network. -/
def parameterCount (N h₁ h₂ : ℕ) : ℕ :=
  h₁ * N + h₁ + h₂ * h₁ + h₂ + h₂ + 1

theorem params_finrank :
    FiniteDimensional.finrank ℝ (Params N h₁ h₂) = parameterCount N h₁ h₂ := by
  classical
  norm_num [Params, ParameterSpace, parameterCount,
    FiniteDimensional.finrank_pi_fintype]
  ring

/-- Rank-nullity for the `k` scalar linearized sample constraints. -/
theorem batch_rank_add_kernel_finrank (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    FiniteDimensional.finrank ℝ
        (LinearMap.range (batchEvaluationD p inputs).toLinearMap) +
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) =
      parameterCount N h₁ h₂ := by
  rw [← params_finrank]
  exact LinearMap.finrank_range_add_finrank_ker
    (batchEvaluationD p inputs).toLinearMap

/-- At most one independent scalar linearized constraint is added per sample. -/
theorem batch_rank_le_sampleCount (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    FiniteDimensional.finrank ℝ
      (LinearMap.range (batchEvaluationD p inputs).toLinearMap) ≤ k := by
  exact (Submodule.finrank_le
    (LinearMap.range (batchEvaluationD p inputs).toLinearMap)).trans_eq
      (FiniteDimensional.finrank_fin_fun ℝ)

/-- Every nonempty batch sees the scalar output-bias direction, so the
displayed batch map has rank at least one. -/
theorem one_le_batch_rank (hk : 0 < k) (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    1 ≤ FiniteDimensional.finrank ℝ
      (LinearMap.range (batchEvaluationD p inputs).toLinearMap) := by
  let s₀ : Fin k := ⟨0, hk⟩
  let y : Fin k → ℝ :=
    batchEvaluationD p inputs (outputBiasDirection : Params N h₁ h₂)
  have hy : y ≠ 0 := by
    intro h
    have hs := congrFun h s₀
    have hone : y s₀ = 1 := by
      simp [y]
    rw [hone] at hs
    norm_num at hs
  have hyrange : y ∈ LinearMap.range (batchEvaluationD p inputs).toLinearMap :=
    ⟨outputBiasDirection, rfl⟩
  rw [Nat.succ_le_iff]
  exact FiniteDimensional.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨y, hyrange⟩, fun h => hy (congrArg Subtype.val h)⟩

/-- The kernel of the linearized `k`-sample constraints has dimension at least
`parameterCount N h₁ h₂ - k`.  This does not by itself give a nonlinear fiber
dimension. -/
theorem batch_kernel_finrank_lowerBound (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    parameterCount N h₁ h₂ - k ≤
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) := by
  have hr := batch_rank_le_sampleCount p inputs
  have hsum := batch_rank_add_kernel_finrank p inputs
  apply tsub_le_iff_left.mpr
  rw [← hsum]
  exact Nat.add_le_add_right hr _

/-- A nonempty sample removes at least the output-bias direction from the
linearized fiber. -/
theorem batch_kernel_finrank_upperBound (hk : 0 < k) (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) :
    FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) ≤
      parameterCount N h₁ h₂ - 1 := by
  have hr := one_le_batch_rank hk p inputs
  have hsum := batch_rank_add_kernel_finrank p inputs
  apply Nat.le_sub_of_add_le
  calc
    FiniteDimensional.finrank ℝ
          (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) + 1 =
        1 + FiniteDimensional.finrank ℝ
          (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) := Nat.add_comm _ _
    _ ≤ FiniteDimensional.finrank ℝ
          (LinearMap.range (batchEvaluationD p inputs).toLinearMap) +
        FiniteDimensional.finrank ℝ
          (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) :=
      Nat.add_le_add_right hr _
    _ = parameterCount N h₁ h₂ := hsum

/-- Under surjectivity, the exact `k`-sample level set has a regular ambient
chart, and the chart's free coordinate has dimension `parameterCount-k`. -/
theorem regular_batchFiber_of_surjective (p : Params N h₁ h₂)
    (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0)
    (hsurj : LinearMap.range (batchEvaluationD p inputs) = ⊤) :
    Fiber.GatingAbstractions.HasRegularFiberChartAt
        (V := Fin k → ℝ) (W := LinearMap.ker (batchEvaluationD p inputs))
        {r | batchEvaluation inputs r = batchEvaluation inputs p} p ∧
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) =
          parameterCount N h₁ h₂ - k := by
  have hd := hasStrictFDerivAt_batchEvaluation p inputs hfirst hsecond
  refine ⟨Fiber.GatingAbstractions.regular_level_set_chart
    (batchEvaluation inputs) p (batchEvaluationD p inputs) hd hsurj, ?_⟩
  have hdim := batch_rank_add_kernel_finrank p inputs
  have hrange : FiniteDimensional.finrank ℝ
      (LinearMap.range (batchEvaluationD p inputs).toLinearMap) = k := by
    rw [show LinearMap.range (batchEvaluationD p inputs).toLinearMap = ⊤ from hsurj]
    rw [finrank_top, FiniteDimensional.finrank_fin_fun]
  rw [hrange] at hdim
  exact (tsub_eq_of_eq_add_rev hdim.symm).symm

/-! ## Max4 with hidden widths `(6,3)` -/

/-- For the full biased Max4 `(6,3)` architecture, every `k`-sample
linearized fiber has dimension at least `55-k`. -/
theorem max4_6_3_batch_kernel_finrank_lowerBound
    (p : Params 4 6 3) (inputs : Fin k → Point 4) :
    55 - k ≤ FiniteDimensional.finrank ℝ
      (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) := by
  simpa [parameterCount] using batch_kernel_finrank_lowerBound p inputs

/-- For every nonempty Max4 `(6,3)` batch, the displayed linearized fiber has
dimension between `55-k` and `54`. -/
theorem max4_6_3_batch_kernel_finrank_bounds (hk : 0 < k)
    (p : Params 4 6 3) (inputs : Fin k → Point 4) :
    55 - k ≤ FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) ∧
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) ≤ 54 := by
  exact ⟨max4_6_3_batch_kernel_finrank_lowerBound p inputs,
    by simpa [parameterCount] using batch_kernel_finrank_upperBound hk p inputs⟩

/-- One scalar sample has rank exactly one and a 54-dimensional linearized
fiber in the full biased Max4 `(6,3)` parameter space. -/
theorem max4_6_3_one_sample_rank_and_kernel
    (p : Params 4 6 3) (inputs : Fin 1 → Point 4) :
    FiniteDimensional.finrank ℝ
        (LinearMap.range (batchEvaluationD p inputs).toLinearMap) = 1 ∧
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) = 54 := by
  have hlo := one_le_batch_rank (by norm_num) p inputs
  have hhi := batch_rank_le_sampleCount p inputs
  have hrank : FiniteDimensional.finrank ℝ
      (LinearMap.range (batchEvaluationD p inputs).toLinearMap) = 1 :=
    Nat.le_antisymm hhi hlo
  refine ⟨hrank, ?_⟩
  have hsum := batch_rank_add_kernel_finrank p inputs
  rw [hrank] at hsum
  have hdim : 1 + FiniteDimensional.finrank ℝ
      (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) = 55 := by
    simpa [parameterCount] using hsum
  exact Nat.add_left_cancel (hdim.trans (by norm_num))

/-- At strict nonempty batches the preceding bounds concern the kernel of the
actual batch derivative. -/
theorem max4_6_3_strict_batch_derivative_and_kernel_bounds (hk : 0 < k)
    (p : Params 4 6 3) (inputs : Fin k → Point 4)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    HasStrictFDerivAt (batchEvaluation inputs) (batchEvaluationD p inputs) p ∧
      55 - k ≤ FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) ∧
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) ≤ 54 :=
  ⟨hasStrictFDerivAt_batchEvaluation p inputs hfirst hsecond,
    max4_6_3_batch_kernel_finrank_bounds hk p inputs⟩

/-- At a strict Max4 `(6,3)` batch, a surjective batch derivative makes the
complete `k`-sample fiber locally a regular manifold of dimension `55-k`. -/
theorem max4_6_3_regular_batchFiber_of_surjective
    (p : Params 4 6 3) (inputs : Fin k → Point 4)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0)
    (hsurj : LinearMap.range (batchEvaluationD p inputs) = ⊤) :
    Fiber.GatingAbstractions.HasRegularFiberChartAt
        (V := Fin k → ℝ) (W := LinearMap.ker (batchEvaluationD p inputs))
        {r | batchEvaluation inputs r = batchEvaluation inputs p} p ∧
      FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) = 55 - k := by
  simpa [parameterCount] using
    regular_batchFiber_of_surjective p inputs hfirst hsecond hsurj

#check @hasStrictFDerivAt_eval
#check @hasStrictFDerivAt_batchEvaluation
#check @params_finrank
#check @batch_rank_add_kernel_finrank
#check @batch_rank_le_sampleCount
#check @one_le_batch_rank
#check @batch_kernel_finrank_lowerBound
#check @batch_kernel_finrank_upperBound
#check @regular_batchFiber_of_surjective
#check @max4_6_3_batch_kernel_finrank_lowerBound
#check @max4_6_3_batch_kernel_finrank_bounds
#check @max4_6_3_one_sample_rank_and_kernel
#check @max4_6_3_strict_batch_derivative_and_kernel_bounds
#check @max4_6_3_regular_batchFiber_of_surjective

#print axioms hasStrictFDerivAt_eval
#print axioms hasStrictFDerivAt_batchEvaluation
#print axioms params_finrank
#print axioms batch_rank_add_kernel_finrank
#print axioms batch_rank_le_sampleCount
#print axioms one_le_batch_rank
#print axioms batch_kernel_finrank_lowerBound
#print axioms batch_kernel_finrank_upperBound
#print axioms regular_batchFiber_of_surjective
#print axioms max4_6_3_batch_kernel_finrank_lowerBound
#print axioms max4_6_3_batch_kernel_finrank_bounds
#print axioms max4_6_3_one_sample_rank_and_kernel
#print axioms max4_6_3_strict_batch_derivative_and_kernel_bounds
#print axioms max4_6_3_regular_batchFiber_of_surjective

end MaxCaterpillar.FiniteSampleFiber.GeneralEvaluation
