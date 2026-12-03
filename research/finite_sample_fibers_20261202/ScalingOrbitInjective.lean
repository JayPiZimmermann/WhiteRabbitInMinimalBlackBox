import research.finite_sample_fibers_20261202.ScalingKernel
import MaxCaterpillar.Fiber.Symmetry

/-!
# Injective positive-rescaling orbit parameterization at strict batches

The hidden-neuron rescaling symmetries are nonlinear in their positive scale
parameters.  At a nonempty strict batch, the joint action of all first- and
second-hidden-layer positive scales on a fixed parameter point is injective.
Every point of this scale orbit has exactly the same batch outputs.

This is a set-theoretic injectivity theorem.  It does not assert that the
orbit map is a topological embedding or that its image is a manifold.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.GeneralEvaluation.ScalingOrbitInjective

open BigOperators Fiber Frontier

variable {N h₁ h₂ k : ℕ}

/-- Positive scale vectors for one hidden layer. -/
abbrev PositiveScales (h : ℕ) := {s : Fin h → ℝ // ∀ i, 0 < s i}

/-- Simultaneous first- and second-hidden-neuron rescaling, with the adjacent
weights compensated so the realized function is unchanged. -/
def jointScaleParams (p : Params N h₁ h₂)
    (s₁ : PositiveScales h₁) (s₂ : PositiveScales h₂) : Params N h₁ h₂ :=
  ⟨fun j i => s₁.1 j * p.1 j i,
    fun j => s₁.1 j * p.2.1 j,
    fun q j => s₂.1 q * (p.2.2.1 q j / s₁.1 j),
    fun q => s₂.1 q * p.2.2.2.1 q,
    fun q => p.2.2.2.2.1 q / s₂.1 q,
    p.2.2.2.2.2⟩

/-- Bridge to the repository's canonical nonlinear network rescalings. -/
theorem ofParams_jointScale (p : Params N h₁ h₂)
    (s₁ : PositiveScales h₁) (s₂ : PositiveScales h₂) :
    ofParams (jointScaleParams p s₁ s₂) =
      scaleSecond (scaleFirst (ofParams p) s₁.1) s₂.1 := rfl

/-- The first affine preactivation records its own positive scale. -/
theorem rawFirst_jointScale (p : Params N h₁ h₂) (x : Point N)
    (j : Fin h₁) (s₁ : PositiveScales h₁) (s₂ : PositiveScales h₂) :
    rawFirst x j (jointScaleParams p s₁ s₂) =
      s₁.1 j * rawFirst x j p := by
  simp only [rawFirst, w1coord_apply, b1coord_apply, ofParams_jointScale,
    scaleSecond, scaleFirst]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The second affine preactivation records its own positive scale; the
first-layer scales cancel by positive homogeneity of ReLU. -/
theorem rawSecond_jointScale (p : Params N h₁ h₂) (x : Point N)
    (q : Fin h₂) (s₁ : PositiveScales h₁) (s₂ : PositiveScales h₂) :
    rawSecond x q (jointScaleParams p s₁ s₂) =
      s₂.1 q * rawSecond x q p := by
  simp only [rawSecond, w2coord_apply, b2coord_apply, ofParams_jointScale,
    scaleSecond, scaleFirst, rawFirst_jointScale]
  rw [mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [relu_mul_pos (s₁.2 j)]
  field_simp [ne_of_gt (s₁.2 j)]
  ring

/-- Every joint positive-rescaling orbit point has exactly the same output at
every input, hence on every finite batch. -/
theorem jointScale_batchEvaluation_eq (p : Params N h₁ h₂)
    (inputs : Fin k → Point N) (s₁ : PositiveScales h₁)
    (s₂ : PositiveScales h₂) :
    batchEvaluation inputs (jointScaleParams p s₁ s₂) =
      batchEvaluation inputs p := by
  funext i
  change (ofParams (jointScaleParams p s₁ s₂)).eval (inputs i) =
    (ofParams p).eval (inputs i)
  rw [ofParams_jointScale, scaleSecond_eval _ _ s₂.2,
    scaleFirst_eval _ _ s₁.2]

/-- At a nonempty strict batch, the whole positive scale pair is uniquely
recoverable from the transformed physical parameters. -/
theorem jointScaleParams_injective (hk : 0 < k)
    (p : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    Function.Injective
      (fun scales : PositiveScales h₁ × PositiveScales h₂ =>
        jointScaleParams p scales.1 scales.2) := by
  let i₀ : Fin k := ⟨0, hk⟩
  intro s t hst
  apply Prod.ext
  · apply Subtype.ext
    funext j
    have h := congrArg (fun r : Params N h₁ h₂ =>
      rawFirst (inputs i₀) j r) hst
    change rawFirst (inputs i₀) j (jointScaleParams p s.1 s.2) =
      rawFirst (inputs i₀) j (jointScaleParams p t.1 t.2) at h
    rw [rawFirst_jointScale, rawFirst_jointScale] at h
    exact mul_right_cancel₀ (hfirst i₀ j) h
  · apply Subtype.ext
    funext q
    have h := congrArg (fun r : Params N h₁ h₂ =>
      rawSecond (inputs i₀) q r) hst
    change rawSecond (inputs i₀) q (jointScaleParams p s.1 s.2) =
      rawSecond (inputs i₀) q (jointScaleParams p t.1 t.2) at h
    rw [rawSecond_jointScale, rawSecond_jointScale] at h
    exact mul_right_cancel₀ (hsecond i₀ q) h

/-- The joint positive-rescaling orbit is an injectively parameterized subset
of the exact finite-batch level set at every nonempty strict parameter point. -/
theorem jointScale_orbit_in_batchFiber (hk : 0 < k)
    (p : Params N h₁ h₂) (inputs : Fin k → Point N)
    (hfirst : ∀ s j, rawFirst (inputs s) j p ≠ 0)
    (hsecond : ∀ s q, rawSecond (inputs s) q p ≠ 0) :
    Function.Injective
        (fun scales : PositiveScales h₁ × PositiveScales h₂ =>
          jointScaleParams p scales.1 scales.2) ∧
      ∀ scales : PositiveScales h₁ × PositiveScales h₂,
        batchEvaluation inputs (jointScaleParams p scales.1 scales.2) =
          batchEvaluation inputs p :=
  ⟨jointScaleParams_injective hk p inputs hfirst hsecond,
    fun scales => jointScale_batchEvaluation_eq p inputs scales.1 scales.2⟩

#check @rawFirst_jointScale
#check @rawSecond_jointScale
#check @jointScale_batchEvaluation_eq
#check @jointScaleParams_injective
#check @jointScale_orbit_in_batchFiber

#print axioms rawFirst_jointScale
#print axioms rawSecond_jointScale
#print axioms jointScale_batchEvaluation_eq
#print axioms jointScaleParams_injective
#print axioms jointScale_orbit_in_batchFiber

end MaxCaterpillar.FiniteSampleFiber.GeneralEvaluation.ScalingOrbitInjective
