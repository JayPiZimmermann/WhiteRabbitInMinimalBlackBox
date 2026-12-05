import Max4.Internal.Global.FirstWidth
import Max4.Internal.Global.SecondWidth
import Max4.Internal.Global.Construction

/-!
# Exact global widths for the maximum of four numbers

The model and target are those in `Max4.Basic`. Internal lemmas remove biases
by positive homogeneity and compare the two ends of the diagonal. There is one
proof of each width bound; the Gaussian obstruction below is a corollary.
-/

namespace Max4

open BigOperators

/-- Computing `max4` everywhere requires six first-hidden-layer neurons. -/
theorem six_le_of_eval_eq_max4 {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂)
    (h : RepresentsMax4 net) : 6 ≤ h₁ :=
  net.toZ.first_width_ge_six_max4 (net.toZ_eval_of_max fun x =>
    (congrFun h x).trans (Internal.Global.maximum_four x).symm)

/-- Computing `max4` everywhere requires three second-hidden-layer neurons. -/
theorem three_le_of_eval_eq_max4 {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂)
    (h : RepresentsMax4 net) : 3 ≤ h₂ :=
  net.toZ.second_width_ge_three (by norm_num) (net.toZ_eval_of_max fun x =>
    (congrFun h x).trans (Internal.Global.maximum_four x).symm)

/-- Exactly the widths with `h₁ ≥ 6` and `h₂ ≥ 3` compute `max4` everywhere. -/
theorem max4_widths_iff (h₁ h₂ : ℕ) :
    (∃ net : Network 4 h₁ h₂, RepresentsMax4 net) ↔ 6 ≤ h₁ ∧ 3 ≤ h₂ := by
  constructor
  · rintro ⟨net, h⟩
    exact ⟨six_le_of_eval_eq_max4 net h, three_le_of_eval_eq_max4 net h⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨net, hnet⟩ := maxFourNet.exists_widen h₁ h₂
    exact ⟨net, hnet.trans (funext maxFourNet_eval)⟩

/-- In particular no `(4,2)` network computes `max4`. -/
theorem eval_ne_max4 (net : Network 4 4 2) : net.eval ≠ max4 := fun h =>
  absurd (six_le_of_eval_eq_max4 net h) (by norm_num)

/-- No one-hidden-layer ReLU function computes `max4`, even with an affine skip term. -/
theorem no_one_hidden_max4 (m : ℕ) (c : Point 4) (γ : ℝ)
    (a : Fin m → ℝ) (B : Fin m → Point 4) (β : Fin m → ℝ) :
    ¬ ∀ x : Point 4, max4 x =
      (∑ i, c i * x i) + γ + ∑ j, a j * relu ((∑ i, B j i * x i) + β j) := by
  intro h
  open Internal.Global in
    have hloc : LocOddLin (fun x : Point 4 =>
        lin c x + γ + ∑ j, a j * relu (lin (B j) x + β j)) 0 :=
      ((locAff_lin c 0).locOddLin.add (locOddLin_const γ 0)).add
        (LocOddLin.sum _ fun j _ =>
          (((locAff_lin (B j) 0).add (locAff_const (β j) 0)).relu_locOddLin).const_mul (a j))
    exact not_locOddLin_max 0 Finset.univ
      (by norm_num) (fun _ _ => rfl) (fun i hi => absurd (Finset.mem_univ i) hi)
      (hloc.congr fun x => (h x).symm.trans (maximum_four x).symm)

end Max4
