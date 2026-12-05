import Mathlib

/-!
# The model

Scalar ReLU networks with two hidden layers of widths `(h₁, h₂)`, arbitrary real
weights and biases, an affine output, and no skip connections; and the maximum
of four real numbers.
-/

namespace Max4

open BigOperators

abbrev Point (N : ℕ) := Fin N → ℝ

/-- The ReLU `σ(t) = max(0, t)`. -/
noncomputable def relu (t : ℝ) : ℝ := max 0 t

/-- Parameters of a network `ℝ^N → ℝ` with two hidden layers of widths `h₁, h₂`.
Matrix rows index the neurons of the receiving layer. -/
structure Network (N h₁ h₂ : ℕ) where
  W₁ : Fin h₁ → Fin N → ℝ
  b₁ : Fin h₁ → ℝ
  W₂ : Fin h₂ → Fin h₁ → ℝ
  b₂ : Fin h₂ → ℝ
  w₃ : Fin h₂ → ℝ
  b₃ : ℝ

/-- The realization `x ↦ w₃ · σ(W₂ σ(W₁ x + b₁) + b₂) + b₃`. -/
noncomputable def Network.eval {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) (x : Point N) : ℝ :=
  (∑ k, net.w₃ k * relu
    ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ k)) + net.b₃

/-- The maximum of four reals. -/
noncomputable def max4 (x : Point 4) : ℝ := max (max (x 0) (x 1)) (max (x 2) (x 3))

/-- A network represents `max4` on all of `ℝ⁴`. -/
def RepresentsMax4 {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) : Prop := net.eval = max4

/-- Every finite `max4`-labelled sample can be fitted exactly at widths `(h₁, h₂)`;
the network may depend on the sample. -/
def FitsEveryFiniteSample (h₁ h₂ : ℕ) : Prop :=
  ∀ S : Finset (Point 4), ∃ net : Network 4 h₁ h₂, ∀ x ∈ S, net.eval x = max4 x

/-- `s` has a unique largest coordinate. -/
def UniqueWinner (s : Point 4) : Prop := ∃ i, ∀ j, j ≠ i → s j < s i

end Max4
