import MaxCaterpillar.Definitions

/-!
# A tiny compiler from affine features to the physical two-hidden-layer model

This file is intentionally generic.  It lets a construction name its first
hidden-layer affine forms directly, while still producing the canonical
`Network` structure used by the project.  The evaluation bridge is definitional;
no alternate network semantics are introduced.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.AffineFeatureCompiler

open BigOperators

/-- A named scalar affine form on `Point N`. -/
structure AffineFeature (N : ℕ) where
  weight : Point N
  bias : ℝ

/-- Evaluation of a scalar affine form. -/
def AffineFeature.eval {N : ℕ} (f : AffineFeature N) (x : Point N) : ℝ :=
  (∑ i, f.weight i * x i) + f.bias

/-- Compile named first-hidden-layer affine forms and the remaining physical
parameters into the project's canonical two-hidden-layer network. -/
def compile {N h₁ h₂ : ℕ}
    (first : Fin h₁ → AffineFeature N)
    (W₂ : Fin h₂ → Fin h₁ → ℝ) (b₂ : Fin h₂ → ℝ)
    (w₃ : Fin h₂ → ℝ) (b₃ : ℝ) : Network N h₁ h₂ where
  W₁ j := (first j).weight
  b₁ j := (first j).bias
  W₂ := W₂
  b₂ := b₂
  w₃ := w₃
  b₃ := b₃

/-- Exact evaluation bridge to `Network.eval`.  This theorem is the only
compiler fact needed by concrete affine-feature constructions. -/
theorem compile_eval {N h₁ h₂ : ℕ}
    (first : Fin h₁ → AffineFeature N)
    (W₂ : Fin h₂ → Fin h₁ → ℝ) (b₂ : Fin h₂ → ℝ)
    (w₃ : Fin h₂ → ℝ) (b₃ : ℝ) (x : Point N) :
    (compile first W₂ b₂ w₃ b₃).eval x =
      (∑ k, w₃ k * relu
        ((∑ j, W₂ k j * relu ((first j).eval x)) + b₂ k)) + b₃ := by
  rfl

#check @compile_eval
#print axioms compile_eval

end MaxCaterpillar.AffineFeatureCompiler
