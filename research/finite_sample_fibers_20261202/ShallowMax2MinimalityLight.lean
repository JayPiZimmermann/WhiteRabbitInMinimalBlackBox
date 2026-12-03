import research.finite_sample_fibers_20261202.ShallowNetwork
import MaxCaterpillar.Frontier.Asymptotics
import Mathlib.Tactic

/-!
# A small proof of the global shallow MAX2 width

This module avoids the planar-CPWL normalization used by the original MAX2
minimum-width proof.  It embeds an ordinary biased one-hidden-layer network
into the canonical two-hidden-layer model by inserting an identity ReLU
layer.  Bias removal and the diagonal-slope count then give the lower bound.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

/-- Insert an identity ReLU layer after a shallow network's hidden layer.
The hidden activations are nonnegative, so the extra ReLU changes nothing. -/
def ShallowNetwork.toTwoHiddenIdentity {N h : ℕ}
    (net : ShallowNetwork N h) : Network N h h where
  W₁ := net.W
  b₁ := net.b
  W₂ := fun k j => if k = j then 1 else 0
  b₂ := 0
  w₃ := net.w
  b₃ := net.c

theorem ShallowNetwork.toTwoHiddenIdentity_eval {N h : ℕ}
    (net : ShallowNetwork N h) (x : Point N) :
    net.toTwoHiddenIdentity.eval x = net.eval x := by
  simp only [Network.eval, ShallowNetwork.toTwoHiddenIdentity,
    ShallowNetwork.eval, Pi.zero_apply, add_zero]
  apply congrArg (fun t : ℝ => t + net.c)
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have hsum :
      (∑ j, (if k = j then (1 : ℝ) else 0) *
        relu ((∑ i, net.W j i * x i) + net.b j)) =
      relu ((∑ i, net.W k i * x i) + net.b k) := by
    simp
  rw [hsum, relu_of_nonneg (relu_nonneg _)]

/-- Any biased shallow network computing `MAX_N` needs at least `N+1` hidden
neurons.  The statement concerns one hidden ReLU layer and no affine skip. -/
theorem shallow_maximum_hidden_width_ge_succ {N h : ℕ} [NeZero N]
    (net : ShallowNetwork N h)
    (hnet : ∀ x, net.eval x = Maximum N x) :
    N + 1 ≤ h := by
  let deep : Network N h h := net.toTwoHiddenIdentity
  have hdeep : ∀ x, deep.eval x = Maximum N x := by
    intro x
    rw [show deep.eval x = net.eval x by
      exact ShallowNetwork.toTwoHiddenIdentity_eval net x]
    exact hnet x
  have hz : ∀ x, deep.toZ.eval x = Maximum N x :=
    deep.toZ_eval_of_max hdeep
  have hnonneg := deep.toZ.card_nonneg hz
  obtain ⟨jneg, hjneg⟩ := deep.toZ.exists_neg hz
  let J := Finset.univ.filter fun j : Fin h => 0 ≤ deep.toZ.s j
  have hjnot : jneg ∉ J := by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
    linarith
  have hproper : J ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
      intro heq
      have : jneg ∈ J := heq ▸ Finset.mem_univ jneg
      exact hjnot this⟩
  have hcard : J.card < h := by
    simpa using Finset.card_lt_card hproper
  have hN : N ≤ J.card := by
    simpa only [J] using hnonneg
  exact Nat.succ_le_iff.mpr (lt_of_le_of_lt hN hcard)

private theorem maximum_two_light (x : Point 2) :
    Maximum 2 x = max (x 0) (x 1) := by
  refine le_antisymm ((Maximum_le_iff _ _).2 fun i => ?_)
    (max_le (le_Maximum x 0) (le_Maximum x 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem relu_sub_add_light (a b : ℝ) :
    relu (b - a) + a = max a b := by
  rcases le_total a b with hab | hba
  · rw [relu_of_nonneg (sub_nonneg.mpr hab), max_eq_right hab]
    ring
  · rw [relu_of_nonpos (sub_nonpos.mpr hba), max_eq_left hba]
    ring

/-- The standard three-neuron global shallow realization of MAX2. -/
def maxTwoShallowLight : ShallowNetwork 2 3 where
  W := ![![1, -1], ![0, 1], ![0, -1]]
  b := 0
  w := ![1, 1, -1]
  c := 0

theorem maxTwoShallowLight_eval (x : Point 2) :
    maxTwoShallowLight.eval x = Maximum 2 x := by
  simp only [ShallowNetwork.eval, maxTwoShallowLight, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  simp only [Fin.succ_zero_eq_one]
  rw [maximum_two_light]
  have hlin := relu_sub_relu_neg (x 1)
  have hmax := relu_sub_add_light (x 1) (x 0)
  rw [sub_eq_add_neg] at hmax
  rw [max_comm] at hmax
  linarith

/-- Width three is the exact global minimum for biased, no-skip, one-hidden
layer ReLU representations of MAX2. -/
theorem maxTwo_shallow_minimum_width_light :
    (∃ net : ShallowNetwork 2 3,
      ∀ x, net.eval x = Maximum 2 x) ∧
    ∀ h (net : ShallowNetwork 2 h),
      (∀ x, net.eval x = Maximum 2 x) → 3 ≤ h := by
  refine ⟨⟨maxTwoShallowLight, maxTwoShallowLight_eval⟩, ?_⟩
  intro h net hnet
  simpa using shallow_maximum_hidden_width_ge_succ net hnet

/-- Exact all-input width characterization in the shallow architecture. -/
theorem maxTwo_allInput_width_iff_light {h : ℕ} :
    (∃ net : ShallowNetwork 2 h,
      ∀ x, net.eval x = Maximum 2 x) ↔
    3 ≤ h := by
  constructor
  · rintro ⟨net, hnet⟩
    exact maxTwo_shallow_minimum_width_light.2 h net hnet
  · intro hh
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
    refine ⟨maxTwoShallowLight.pad k, ?_⟩
    intro x
    rw [ShallowNetwork.pad_eval]
    exact maxTwoShallowLight_eval x

#check @ShallowNetwork.toTwoHiddenIdentity_eval
#check @shallow_maximum_hidden_width_ge_succ
#check @maxTwoShallowLight_eval
#check @maxTwo_shallow_minimum_width_light
#check @maxTwo_allInput_width_iff_light
#print axioms ShallowNetwork.toTwoHiddenIdentity_eval
#print axioms shallow_maximum_hidden_width_ge_succ
#print axioms maxTwoShallowLight_eval
#print axioms maxTwo_shallow_minimum_width_light
#print axioms maxTwo_allInput_width_iff_light

end MaxCaterpillar.FiniteSampleFiber
