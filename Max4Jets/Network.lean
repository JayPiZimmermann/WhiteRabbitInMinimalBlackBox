import MaxCaterpillar.Definitions

/-!
# Paper-facing network model

This module gives short names to the canonical biased two-hidden-layer ReLU
network evaluator used by every theorem in this package. It intentionally
does not define a second evaluator.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

abbrev Point4 := MaxCaterpillar.Point 4

/-- A scalar-output ReLU network with two hidden layers of widths `firstWidth`
and `secondWidth`. Both hidden affine maps and the output affine map have
biases. -/
abbrev TwoHiddenNetwork (firstWidth secondWidth : Nat) :=
  MaxCaterpillar.Network 4 firstWidth secondWidth

/-- The coordinatewise maximum of four real inputs. -/
abbrev max4 : Point4 -> Real := MaxCaterpillar.Maximum 4

/-- Exact agreement with `MAX4` on a finite set of inputs. -/
def FitsMax4On {firstWidth secondWidth : Nat}
    (sample : Finset Point4)
    (net : TwoHiddenNetwork firstWidth secondWidth) : Prop :=
  ∀ x ∈ sample, net.eval x = max4 x

/-- Exact agreement with `MAX4` on every input. -/
def RepresentsMax4 {firstWidth secondWidth : Nat}
    (net : TwoHiddenNetwork firstWidth secondWidth) : Prop :=
  ∀ x, net.eval x = max4 x

@[simp] theorem fitsMax4On_iff {firstWidth secondWidth : Nat}
    (sample : Finset Point4)
    (net : TwoHiddenNetwork firstWidth secondWidth) :
    FitsMax4On sample net ↔ ∀ x ∈ sample, net.eval x = max4 x :=
  Iff.rfl

@[simp] theorem representsMax4_iff {firstWidth secondWidth : Nat}
    (net : TwoHiddenNetwork firstWidth secondWidth) :
    RepresentsMax4 net ↔ ∀ x, net.eval x = max4 x :=
  Iff.rfl

end Max4Jets
