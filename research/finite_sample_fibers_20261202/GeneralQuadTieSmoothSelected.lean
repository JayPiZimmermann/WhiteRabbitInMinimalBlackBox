import research.finite_sample_fibers_20261202.ActiveFeatureHatJetDoubleMax
import Mathlib.Tactic

/-!
# One-sided smoothing of the full four-way MAX tie

The scalar replacement

`-relu (d + δ) + 2 * relu (d + δ / 2)`

agrees with `relu d` outside the one-sided transition interval
`(-δ, -δ / 2)`, but agrees with the affine function `d` near zero.
Applying this replacement at all three nodes of the pairwise-MAX tree gives
an exact `(6,3)` finite-sample interpolant whose germ at a four-way tie is
one selected input coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

/-- A one-sided smoothing of `relu` which selects the right derivative at zero. -/
def rightSelectedRelu (delta d : ℝ) : ℝ :=
  -relu (d + delta) + 2 * relu (d + delta / 2)

theorem rightSelectedRelu_eq_zero_of_le_neg
    {delta d : ℝ} (hdelta : 0 ≤ delta) (hd : d ≤ -delta) :
    rightSelectedRelu delta d = 0 := by
  rw [rightSelectedRelu, relu_of_nonpos, relu_of_nonpos]
  · ring
  · linarith
  · linarith

theorem rightSelectedRelu_eq_self_of_neg_half_le
    {delta d : ℝ} (hdelta : 0 ≤ delta) (hd : -delta / 2 ≤ d) :
    rightSelectedRelu delta d = d := by
  rw [rightSelectedRelu, relu_of_nonneg, relu_of_nonneg]
  · ring
  · linarith
  · linarith

theorem rightSelectedRelu_eq_relu_of_sample_regime
    {delta d : ℝ} (hdelta : 0 ≤ delta)
    (hregime : d ≤ -delta ∨ 0 ≤ d) :
    rightSelectedRelu delta d = relu d := by
  rcases hregime with hleft | hright
  · rw [rightSelectedRelu_eq_zero_of_le_neg hdelta hleft, relu_of_nonpos]
    linarith
  · rw [rightSelectedRelu_eq_self_of_neg_half_le hdelta, relu_of_nonneg hright]
    linarith

/-- For finitely many scalar observations, a positive transition width can be
chosen so that every observation avoids the open one-sided transition strip. -/
theorem exists_rightSelectedRelu_margin {N : ℕ}
    (S : Finset (Point N)) (f : Point N → ℝ) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ x ∈ S, f x ≤ -delta ∨ 0 ≤ f x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨1, by norm_num, ?_⟩
      simp
  | @insert a S ha ih =>
      obtain ⟨delta, hdelta, hS⟩ := ih
      by_cases hfa : 0 ≤ f a
      · refine ⟨delta, hdelta, ?_⟩
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Or.inr hfa
        · exact hS x hx
      · let epsilon : ℝ := min delta (-f a)
        have hfa' : 0 < -f a := by linarith
        have hepsilon : 0 < epsilon := lt_min hdelta hfa'
        refine ⟨epsilon, hepsilon, ?_⟩
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with hxa | hx
        · subst x
          left
          dsimp only [epsilon]
          linarith [min_le_right delta (-f a)]
        · rcases hS x hx with hleft | hright
          · left
            dsimp only [epsilon]
            linarith [min_le_left delta (-f a)]
          · exact Or.inr hright

def selectedPairA (L delta : ℝ) (x : Point 4) : ℝ :=
  rightSelectedRelu delta (x 0 - x 1) + relu (x 1 - L)

def selectedPairB (L delta : ℝ) (x : Point 4) : ℝ :=
  rightSelectedRelu delta (x 2 - x 3) + relu (x 3 - L)

/-- The `(6,3)` one-sided-smoothed pairwise-MAX tree. -/
noncomputable def quadTieSelected63Net
    (L deltaA deltaB deltaOuter : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 1, -1], ![0, 0, 1, -1], ![0, 0, 0, 1]]
  b₁ := ![deltaA, deltaA / 2, -L,
    deltaB, deltaB / 2, -L]
  W₂ := ![![-1, 2, 1, 1, -2, -1],
    ![-1, 2, 1, 1, -2, -1],
    ![0, 0, 0, -1, 2, 1]]
  b₂ := ![deltaOuter, deltaOuter / 2, 0]
  w₃ := ![-1, 2, 1]
  b₃ := L

theorem quadTieSelected63Net_eval
    (L deltaA deltaB deltaOuter : ℝ) (x : Point 4) :
    (quadTieSelected63Net L deltaA deltaB deltaOuter).eval x =
      rightSelectedRelu deltaOuter
        (selectedPairA L deltaA x - selectedPairB L deltaB x) +
      relu (selectedPairB L deltaB x) + L := by
  simp only [Network.eval, quadTieSelected63Net, selectedPairA, selectedPairB,
    rightSelectedRelu, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  ring

theorem selectedPairA_eq_max_sub_of_regime
    {L delta : ℝ} {x : Point 4}
    (hL : L ≤ x 1) (hdelta : 0 ≤ delta)
    (hregime : x 0 - x 1 ≤ -delta ∨ 0 ≤ x 0 - x 1) :
    selectedPairA L delta x = max (x 0) (x 1) - L := by
  rw [selectedPairA, rightSelectedRelu_eq_relu_of_sample_regime hdelta hregime,
    relu_of_nonneg (sub_nonneg.mpr hL)]
  have hmax := relu_sub_add (x 1) (x 0)
  rw [max_comm] at hmax
  linarith

theorem selectedPairB_eq_max_sub_of_regime
    {L delta : ℝ} {x : Point 4}
    (hL : L ≤ x 3) (hdelta : 0 ≤ delta)
    (hregime : x 2 - x 3 ≤ -delta ∨ 0 ≤ x 2 - x 3) :
    selectedPairB L delta x = max (x 2) (x 3) - L := by
  rw [selectedPairB, rightSelectedRelu_eq_relu_of_sample_regime hdelta hregime,
    relu_of_nonneg (sub_nonneg.mpr hL)]
  have hmax := relu_sub_add (x 3) (x 2)
  rw [max_comm] at hmax
  linarith

theorem quadTieSelected63Net_eval_eq_maximum_of_regimes
    {L deltaA deltaB deltaOuter : ℝ} {x : Point 4}
    (hL1 : L ≤ x 1) (hL3 : L ≤ x 3)
    (hdeltaA : 0 ≤ deltaA) (hdeltaB : 0 ≤ deltaB)
    (hdeltaOuter : 0 ≤ deltaOuter)
    (hregimeA : x 0 - x 1 ≤ -deltaA ∨ 0 ≤ x 0 - x 1)
    (hregimeB : x 2 - x 3 ≤ -deltaB ∨ 0 ≤ x 2 - x 3)
    (hregimeOuter :
      max (x 0) (x 1) - max (x 2) (x 3) ≤ -deltaOuter ∨
        0 ≤ max (x 0) (x 1) - max (x 2) (x 3)) :
    (quadTieSelected63Net L deltaA deltaB deltaOuter).eval x = Maximum 4 x := by
  have hA := selectedPairA_eq_max_sub_of_regime hL1 hdeltaA hregimeA
  have hB := selectedPairB_eq_max_sub_of_regime hL3 hdeltaB hregimeB
  have houter : selectedPairA L deltaA x - selectedPairB L deltaB x ≤
        -deltaOuter ∨
      0 ≤ selectedPairA L deltaA x - selectedPairB L deltaB x := by
    simpa [hA, hB] using hregimeOuter
  have hBnonneg : 0 ≤ selectedPairB L deltaB x := by
    rw [hB]
    linarith [le_max_right (x 2) (x 3)]
  rw [quadTieSelected63Net_eval,
    rightSelectedRelu_eq_relu_of_sample_regime hdeltaOuter houter,
    relu_of_nonneg hBnonneg]
  have hmax := relu_sub_add (selectedPairB L deltaB x)
    (selectedPairA L deltaA x)
  have hmax' :
      relu (selectedPairA L deltaA x - selectedPairB L deltaB x) +
          selectedPairB L deltaB x =
        max (selectedPairA L deltaA x) (selectedPairB L deltaB x) :=
    hmax.trans (max_comm _ _)
  rw [hA, hB] at hmax' ⊢
  calc
    relu (max (x 0) (x 1) - L - (max (x 2) (x 3) - L)) +
          (max (x 2) (x 3) - L) + L =
        max (max (x 0) (x 1) - L) (max (x 2) (x 3) - L) + L := by
      rw [hmax']
    _ = max (max (x 0) (x 1)) (max (x 2) (x 3)) := by
      rw [max_sub_sub_right (max (x 0) (x 1)) (max (x 2) (x 3)) L]
      ring
    _ = Maximum 4 x := (Maximum_four x).symm

/-- At an all-four tie, positive one-sided transition widths make the local
germ exactly the selected coordinate `x 0`. -/
theorem quadTieSelected63Net_eventually_eq_coordinateZero
    (L deltaA deltaB deltaOuter : ℝ) (z : Point 4)
    (hdeltaA : 0 < deltaA) (hdeltaB : 0 < deltaB)
    (hdeltaOuter : 0 < deltaOuter)
    (h01 : z 0 = z 1) (h02 : z 0 = z 2) (h03 : z 0 = z 3)
    (hL : L < z 0) :
    (quadTieSelected63Net L deltaA deltaB deltaOuter).eval =ᶠ[nhds z]
      fun x => x 0 := by
  have hA : ∀ᶠ x in nhds z, -deltaA / 2 < x 0 - x 1 :=
    continuousAt_const.eventually_lt
      ((continuous_apply 0).sub (continuous_apply 1)).continuousAt (by
        rw [← h01]
        linarith)
  have hB : ∀ᶠ x in nhds z, -deltaB / 2 < x 2 - x 3 :=
    continuousAt_const.eventually_lt
      ((continuous_apply 2).sub (continuous_apply 3)).continuousAt (by
        rw [← h02, ← h03]
        linarith)
  have hOuter : ∀ᶠ x in nhds z, -deltaOuter / 2 < x 0 - x 2 :=
    continuousAt_const.eventually_lt
      ((continuous_apply 0).sub (continuous_apply 2)).continuousAt (by
        rw [← h02]
        linarith)
  have hL1 : ∀ᶠ x in nhds z, L < x 1 :=
    continuousAt_const.eventually_lt (continuous_apply 1).continuousAt (by
      rw [← h01]
      exact hL)
  have hL3 : ∀ᶠ x in nhds z, L < x 3 :=
    continuousAt_const.eventually_lt (continuous_apply 3).continuousAt (by
      rw [← h03]
      exact hL)
  have hL2 : ∀ᶠ x in nhds z, L < x 2 :=
    continuousAt_const.eventually_lt (continuous_apply 2).continuousAt (by
      rw [← h02]
      exact hL)
  filter_upwards [hA, hB, hOuter, hL1, hL3, hL2] with x hxA hxB hxOuter hxL1 hxL3 hxL2
  rw [quadTieSelected63Net_eval, selectedPairA, selectedPairB,
    rightSelectedRelu_eq_self_of_neg_half_le hdeltaA.le hxA.le,
    rightSelectedRelu_eq_self_of_neg_half_le hdeltaB.le hxB.le,
    relu_of_nonneg (sub_nonneg.mpr hxL1.le),
    relu_of_nonneg (sub_nonneg.mpr hxL3.le)]
  have hpairA : x 0 - x 1 + (x 1 - L) = x 0 - L := by ring
  have hpairB : x 2 - x 3 + (x 3 - L) = x 2 - L := by ring
  rw [hpairA, hpairB,
    rightSelectedRelu_eq_self_of_neg_half_le hdeltaOuter.le (by
      simpa [hpairA, hpairB] using hxOuter.le),
    relu_of_nonneg (by linarith)]
  ring

/-- Every finite MAX4 sample admits a same-`(6,3)` interpolant which is
locally the selected coordinate at an arbitrary all-four tie query.  In
particular, the query value is correct and the input gradient is `e₀`. -/
theorem exists_same63_fourMaxima_coordinateZero_gradient
    (S : Finset (Point 4)) (z : Point 4)
    (h01 : z 0 = z 1) (h02 : z 0 = z 2) (h03 : z 0 = z 3) :
    ∃ net : Network 4 6 3,
      net ∈ FiniteSampleSet S (Maximum 4) ∧
      net.eval z = Maximum 4 z ∧
      HasFDerivAt net.eval (jetInputGradientCLM coordinateZeroSlope) z := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_max63_lower_threshold (insert z S)
  let L : ℝ := L₀ - 1
  have hLS : ∀ x ∈ S, L ≤ x 1 ∧ L ≤ x 3 := by
    intro x hx
    have h := hL₀ x (Finset.mem_insert_of_mem hx)
    constructor <;> dsimp only [L] <;> linarith
  have hLz := hL₀ z (Finset.mem_insert_self z S)
  have hL : L < z 0 := by
    dsimp only [L]
    rw [h01]
    linarith [hLz.1]
  obtain ⟨deltaA, hdeltaA, hregimeA⟩ :=
    exists_rightSelectedRelu_margin S (fun x => x 0 - x 1)
  obtain ⟨deltaB, hdeltaB, hregimeB⟩ :=
    exists_rightSelectedRelu_margin S (fun x => x 2 - x 3)
  obtain ⟨deltaOuter, hdeltaOuter, hregimeOuter⟩ :=
    exists_rightSelectedRelu_margin S
      (fun x => max (x 0) (x 1) - max (x 2) (x 3))
  let net : Network 4 6 3 :=
    quadTieSelected63Net L deltaA deltaB deltaOuter
  have hfit : net ∈ FiniteSampleSet S (Maximum 4) := by
    intro x hx
    exact quadTieSelected63Net_eval_eq_maximum_of_regimes
      (hLS x hx).1 (hLS x hx).2 hdeltaA.le hdeltaB.le hdeltaOuter.le
      (hregimeA x hx) (hregimeB x hx) (hregimeOuter x hx)
  have hcoord : net.eval =ᶠ[nhds z] fun x => x 0 := by
    exact quadTieSelected63Net_eventually_eq_coordinateZero
      L deltaA deltaB deltaOuter z hdeltaA hdeltaB hdeltaOuter
      h01 h02 h03 hL
  have hlocal : net.eval =ᶠ[nhds z]
      prescribedJet z coordinateZeroSlope (z 0) := by
    filter_upwards [hcoord] with x hx
    rw [hx]
    norm_num [prescribedJet, coordinateZeroSlope, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  have hmaxz : Maximum 4 z = z 0 := by
    rw [Maximum_four, ← h01, ← h02, ← h03, max_self]
    exact max_self (z 0)
  refine ⟨net, hfit, ?_, ?_⟩
  · rw [hlocal.self_of_nhds, prescribedJet_self, hmaxz]
  · exact (prescribedJet_hasFDerivAt z coordinateZeroSlope (z 0)).congr_of_eventuallyEq
      hlocal

#check @rightSelectedRelu_eq_relu_of_sample_regime
#check @quadTieSelected63Net_eval
#check @exists_same63_fourMaxima_coordinateZero_gradient
#print axioms exists_same63_fourMaxima_coordinateZero_gradient

end MaxCaterpillar.FiniteSampleFiber
