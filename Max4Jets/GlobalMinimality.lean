import Max4Jets.Network
import MaxCaterpillar.Frontier.Main

/-! # Exact two-hidden-layer width frontier for `MAX4` -/

set_option autoImplicit false

namespace Max4Jets

/-- A biased two-hidden-layer scalar ReLU network exactly represents `MAX4`
if and only if its first hidden layer has width at least six and its second
hidden layer has width at least three. -/
theorem twoHidden_representsMax4_iff_widths
    (firstWidth secondWidth : Nat) :
    (∃ net : TwoHiddenNetwork firstWidth secondWidth,
      RepresentsMax4 net) ↔
      6 ≤ firstWidth ∧ 3 ≤ secondWidth := by
  simpa only [RepresentsMax4, max4] using
    (MaxCaterpillar.Frontier.max4_widths_iff
      (h₁ := firstWidth) (h₂ := secondWidth))

/-- In particular, widths `(6,3)` suffice globally. -/
theorem exists_globalMax4_63 :
    ∃ net : TwoHiddenNetwork 6 3, RepresentsMax4 net :=
  (twoHidden_representsMax4_iff_widths 6 3).2 ⟨le_rfl, le_rfl⟩

end Max4Jets
