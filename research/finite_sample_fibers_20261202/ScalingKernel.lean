import research.finite_sample_fibers_20261202.GeneralEvaluation

/-!
# Hidden-neuron rescaling directions in finite-batch kernels

At a strict finite batch, differentiating the positive hidden-neuron
rescaling symmetries gives `h₁ + h₂` independent kernel directions, provided
the batch is nonempty.  Hence the finite-batch evaluation rank is at most the
ordinary parameter count minus the number of hidden neurons.

For Max4 with widths `(6,3)`, every strict nonempty batch derivative therefore
has rank at most `55 - 9 = 46`, regardless of the number of samples.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.GeneralEvaluation.ScalingKernel

open BigOperators Fiber Frontier

variable {N h₁ h₂ k : ℕ}

/-- The infinitesimal action of first- and second-hidden-neuron positive
rescaling.  Coefficients `a` scale first hidden neurons, while `b` scale second
hidden neurons; the adjacent layers carry the compensating negative terms. -/
def scalingDirection (p : Params N h₁ h₂)
    (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) : Params N h₁ h₂ :=
  ⟨fun j i => a j * p.1 j i,
    fun j => a j * p.2.1 j,
    fun q j => (b q - a j) * p.2.2.1 q j,
    fun q => b q * p.2.2.2.1 q,
    fun q => -b q * p.2.2.2.2.1 q,
    0⟩

/-- The rescaling tangent action is linear in its `h₁+h₂` coefficients. -/
def scalingDirectionLM (p : Params N h₁ h₂) :
    ((Fin h₁ → ℝ) × (Fin h₂ → ℝ)) →ₗ[ℝ] Params N h₁ h₂ where
  toFun u := scalingDirection p u.1 u.2
  map_add' u v := by
    ext <;> simp only [scalingDirection, Prod.fst_add, Prod.snd_add,
      Pi.add_apply] <;> ring
  map_smul' c u := by
    ext <;> simp only [scalingDirection, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

@[simp] theorem scalingDirectionLM_apply (p : Params N h₁ h₂)
    (u : (Fin h₁ → ℝ) × (Fin h₂ → ℝ)) :
    scalingDirectionLM p u = scalingDirection p u.1 u.2 := rfl

@[simp] theorem w1coord_scalingDirection (p : Params N h₁ h₂)
    (j : Fin h₁) (i : Fin N) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    w1coord j i (scalingDirection p a b) = a j * w1coord j i p := rfl

@[simp] theorem b1coord_scalingDirection (p : Params N h₁ h₂)
    (j : Fin h₁) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    b1coord j (scalingDirection p a b) = a j * b1coord j p := rfl

@[simp] theorem w2coord_scalingDirection (p : Params N h₁ h₂)
    (q : Fin h₂) (j : Fin h₁) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    w2coord q j (scalingDirection p a b) =
      (b q - a j) * w2coord q j p := rfl

@[simp] theorem b2coord_scalingDirection (p : Params N h₁ h₂)
    (q : Fin h₂) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    b2coord q (scalingDirection p a b) = b q * b2coord q p := rfl

@[simp] theorem w3coord_scalingDirection (p : Params N h₁ h₂)
    (q : Fin h₂) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    w3coord q (scalingDirection p a b) = -b q * w3coord q p := rfl

@[simp] theorem b3coord_scalingDirection (p : Params N h₁ h₂)
    (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    b3coord (scalingDirection p a b) = 0 := rfl

@[simp] theorem rawFirstD_scalingDirection (p : Params N h₁ h₂)
    (x : Point N) (j : Fin h₁) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    rawFirstD x j (scalingDirection p a b) = a j * rawFirst x j p := by
  simp only [rawFirstD, rawFirst, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    w1coord_scalingDirection, b1coord_scalingDirection]
  calc
    (∑ i, x i * (a j * w1coord j i p)) + a j * b1coord j p =
        (∑ i, a j * (w1coord j i p * x i)) + a j * b1coord j p := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = a j * ((∑ i, w1coord j i p * x i) + b1coord j p) := by
          rw [mul_add, Finset.mul_sum]

@[simp] theorem firstD_scalingDirection (p : Params N h₁ h₂)
    (x : Point N) (hfirst : ∀ j, rawFirst x j p ≠ 0)
    (j : Fin h₁) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    firstD p x j (scalingDirection p a b) = a j * relu (rawFirst x j p) := by
  unfold firstD
  split_ifs with hpos
  · rw [rawFirstD_scalingDirection, relu_of_nonneg hpos.le]
  · have hneg : rawFirst x j p < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) (hfirst j)
    rw [ContinuousLinearMap.zero_apply, relu_of_nonpos hneg.le, mul_zero]

@[simp] theorem rawSecondD_scalingDirection (p : Params N h₁ h₂)
    (x : Point N) (hfirst : ∀ j, rawFirst x j p ≠ 0)
    (q : Fin h₂) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    rawSecondD p x q (scalingDirection p a b) =
      b q * rawSecond x q p := by
  simp only [rawSecondD, rawSecond, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    w2coord_scalingDirection, b2coord_scalingDirection,
    firstD_scalingDirection p x hfirst]
  calc
    (∑ j, (w2coord q j p * (a j * relu (rawFirst x j p)) +
          relu (rawFirst x j p) * ((b q - a j) * w2coord q j p))) +
        b q * b2coord q p =
      (∑ j, b q * (w2coord q j p * relu (rawFirst x j p))) +
        b q * b2coord q p := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = b q * ((∑ j, w2coord q j p * relu (rawFirst x j p)) +
        b2coord q p) := by rw [mul_add, Finset.mul_sum]

@[simp] theorem secondD_scalingDirection (p : Params N h₁ h₂)
    (x : Point N) (hfirst : ∀ j, rawFirst x j p ≠ 0)
    (hsecond : ∀ q, rawSecond x q p ≠ 0)
    (q : Fin h₂) (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    secondD p x q (scalingDirection p a b) =
      b q * relu (rawSecond x q p) := by
  unfold secondD
  split_ifs with hpos
  · rw [rawSecondD_scalingDirection p x hfirst,
      relu_of_nonneg hpos.le]
  · have hneg : rawSecond x q p < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) (hsecond q)
    rw [ContinuousLinearMap.zero_apply, relu_of_nonpos hneg.le, mul_zero]

/-- Every rescaling tangent is killed by the actual point-evaluation
derivative at strict gates. -/
theorem evalD_scalingDirection (p : Params N h₁ h₂)
    (x : Point N) (hfirst : ∀ j, rawFirst x j p ≠ 0)
    (hsecond : ∀ q, rawSecond x q p ≠ 0)
    (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    evalD p x (scalingDirection p a b) = 0 := by
  simp only [evalD, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    w3coord_scalingDirection, b3coord_scalingDirection,
    secondD_scalingDirection p x hfirst hsecond]
  rw [add_zero]
  apply Finset.sum_eq_zero
  intro q _
  ring

/-- The whole rescaling tangent space lies in the strict batch kernel. -/
theorem batchEvaluationD_scalingDirection (p : Params N h₁ h₂)
    (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0)
    (a : Fin h₁ → ℝ) (b : Fin h₂ → ℝ) :
    batchEvaluationD p inputs (scalingDirection p a b) = 0 := by
  funext s
  exact evalD_scalingDirection p (inputs s) (hfirst s) (hsecond s) a b

theorem scalingDirectionLM_range_le_kernel (p : Params N h₁ h₂)
    (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    LinearMap.range (scalingDirectionLM p) ≤
      LinearMap.ker (batchEvaluationD p inputs) := by
  rintro v ⟨u, rfl⟩
  rw [LinearMap.mem_ker]
  exact batchEvaluationD_scalingDirection p inputs hfirst hsecond u.1 u.2

/-- A nonempty strict batch forces every incoming hidden-neuron affine block
to be nonzero, making the `h₁+h₂` rescaling tangents independent. -/
theorem scalingDirectionLM_injective (hk : 0 < k)
    (p : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    Function.Injective (scalingDirectionLM p) := by
  let s₀ : Fin k := ⟨0, hk⟩
  rw [injective_iff_map_eq_zero]
  intro u hu
  have ha : u.1 = 0 := by
    funext j
    have hz := congrArg (fun v : Params N h₁ h₂ =>
      rawFirstD (inputs s₀) j v) hu
    change rawFirstD (inputs s₀) j (scalingDirection p u.1 u.2) =
      rawFirstD (inputs s₀) j 0 at hz
    rw [rawFirstD_scalingDirection, map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hfirst s₀ j)
  have hb : u.2 = 0 := by
    funext q
    have hz := congrArg (fun v : Params N h₁ h₂ =>
      rawSecondD p (inputs s₀) q v) hu
    change rawSecondD p (inputs s₀) q (scalingDirection p u.1 u.2) =
      rawSecondD p (inputs s₀) q 0 at hz
    rw [rawSecondD_scalingDirection p (inputs s₀) (hfirst s₀),
      map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hsecond s₀ q)
  exact Prod.ext ha hb

/-- Every strict nonempty batch kernel contains at least one independent
direction per hidden neuron. -/
theorem hiddenScaling_le_batch_kernel_finrank (hk : 0 < k)
    (p : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    h₁ + h₂ ≤ FiniteDimensional.finrank ℝ
      (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) := by
  have hinj := scalingDirectionLM_injective hk p inputs hfirst hsecond
  have hrange := scalingDirectionLM_range_le_kernel p inputs hfirst hsecond
  calc
    h₁ + h₂ = FiniteDimensional.finrank ℝ
        ((Fin h₁ → ℝ) × (Fin h₂ → ℝ)) := by
          simp [FiniteDimensional.finrank_fin_fun]
    _ = FiniteDimensional.finrank ℝ
        (LinearMap.range (scalingDirectionLM p)) := by
          symm
          exact LinearMap.finrank_range_of_inj hinj
    _ ≤ FiniteDimensional.finrank ℝ
        (LinearMap.ker (batchEvaluationD p inputs)) :=
          Submodule.finrank_mono hrange

/-- Batch functional dimension is at most parameter count minus hidden-unit
rescaling dimension at every strict nonempty batch. -/
theorem batch_rank_le_parameterCount_sub_hidden (hk : 0 < k)
    (p : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    FiniteDimensional.finrank ℝ
        (LinearMap.range (batchEvaluationD p inputs).toLinearMap) ≤
      parameterCount N h₁ h₂ - (h₁ + h₂) := by
  have hker := hiddenScaling_le_batch_kernel_finrank hk p inputs hfirst hsecond
  have hsum := batch_rank_add_kernel_finrank p inputs
  apply Nat.le_sub_of_add_le
  calc
    FiniteDimensional.finrank ℝ
          (LinearMap.range (batchEvaluationD p inputs).toLinearMap) + (h₁ + h₂) ≤
        FiniteDimensional.finrank ℝ
          (LinearMap.range (batchEvaluationD p inputs).toLinearMap) +
        FiniteDimensional.finrank ℝ
          (LinearMap.ker (batchEvaluationD p inputs).toLinearMap) :=
      Nat.add_le_add_left hker _
    _ = parameterCount N h₁ h₂ := hsum

/-- In the full 55-parameter Max4 `(6,3)` model, nine independent hidden
rescalings force rank at most 46 at every strict nonempty batch. -/
theorem max4_6_3_strict_batch_rank_le_46 (hk : 0 < k)
    (p : Params 4 6 3) (inputs : Fin k → Point 4)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    FiniteDimensional.finrank ℝ
      (LinearMap.range (batchEvaluationD p inputs).toLinearMap) ≤ 46 := by
  simpa [parameterCount] using
    batch_rank_le_parameterCount_sub_hidden hk p inputs hfirst hsecond

/-- The bound concerns the actual strict derivative, not only the displayed
linear map. -/
theorem max4_6_3_strict_derivative_rank_le_46 (hk : 0 < k)
    (p : Params 4 6 3) (inputs : Fin k → Point 4)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    HasStrictFDerivAt (batchEvaluation inputs) (batchEvaluationD p inputs) p ∧
      FiniteDimensional.finrank ℝ
        (LinearMap.range (batchEvaluationD p inputs).toLinearMap) ≤ 46 :=
  ⟨hasStrictFDerivAt_batchEvaluation p inputs hfirst hsecond,
    max4_6_3_strict_batch_rank_le_46 hk p inputs hfirst hsecond⟩

#check @batchEvaluationD_scalingDirection
#check @scalingDirectionLM_injective
#check @hiddenScaling_le_batch_kernel_finrank
#check @batch_rank_le_parameterCount_sub_hidden
#check @max4_6_3_strict_batch_rank_le_46
#check @max4_6_3_strict_derivative_rank_le_46

#print axioms batchEvaluationD_scalingDirection
#print axioms scalingDirectionLM_injective
#print axioms hiddenScaling_le_batch_kernel_finrank
#print axioms batch_rank_le_parameterCount_sub_hidden
#print axioms max4_6_3_strict_batch_rank_le_46
#print axioms max4_6_3_strict_derivative_rank_le_46

end MaxCaterpillar.FiniteSampleFiber.GeneralEvaluation.ScalingKernel
