import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic

/-!
# Canonical biased two-hidden-layer ReLU networks

This is the complete mathematical model used by the package. It contains no
caterpillar-construction infrastructure.
-/

namespace MaxCaterpillar

open BigOperators

abbrev Point (N : Nat) := Fin N -> Real

/-- The scalar ReLU function, also used componentwise in the network. -/
noncomputable def relu (t : Real) : Real := max 0 t

/-- The parameters of a scalar network with two hidden layers. Matrix rows
index output neurons and columns index inputs to that layer. -/
structure Network (N firstWidth secondWidth : Nat) where
  W₁ : Fin firstWidth -> Fin N -> Real
  b₁ : Fin firstWidth -> Real
  W₂ : Fin secondWidth -> Fin firstWidth -> Real
  b₂ : Fin secondWidth -> Real
  w₃ : Fin secondWidth -> Real
  b₃ : Real

/-- The realization `x ↦ w₃ᵀ σ(W₂ σ(W₁ x + b₁) + b₂) + b₃`. -/
noncomputable def Network.eval {N firstWidth secondWidth : Nat}
    (net : Network N firstWidth secondWidth) (x : Point N) : Real :=
  (∑ k, net.w₃ k * relu
    ((∑ j, net.W₂ k j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) +
      net.b₂ k)) + net.b₃

/-- All weight entries are rational. -/
def Network.HasRationalWeights {N firstWidth secondWidth : Nat}
    (net : Network N firstWidth secondWidth) : Prop :=
  (∀ j i, ∃ q : Rat, (q : Real) = net.W₁ j i) ∧
  (∀ k j, ∃ q : Rat, (q : Real) = net.W₂ k j) ∧
  ∀ k, ∃ q : Rat, (q : Real) = net.w₃ k

/-- All three bias arrays vanish. -/
def Network.HasZeroBiases {N firstWidth secondWidth : Nat}
    (net : Network N firstWidth secondWidth) : Prop :=
  net.b₁ = 0 ∧ net.b₂ = 0 ∧ net.b₃ = 0

/-- The maximum of the `N` input coordinates; defined for positive arity. -/
noncomputable def Maximum (N : Nat) [NeZero N] (x : Point N) : Real :=
  Finset.univ.sup'
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩, Finset.mem_univ _⟩ x

end MaxCaterpillar
