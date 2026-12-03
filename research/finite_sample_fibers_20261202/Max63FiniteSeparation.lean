import research.finite_sample_fibers_20261202.SampleFiltration
import MaxCaterpillar.Frontier.Constructions
import Mathlib.Data.Finset.Order
import Mathlib.Tactic

/-! A fixed-width obstruction to global finite determination of MAX4.
The first hidden layer has width six and the second hidden layer has width
three, including unused zero neurons. Every finite input design admits a
biased network of these widths that fits MAX4 there but differs elsewhere.
This does not contradict local finite determination in the zero-bias model. -/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber
open BigOperators Frontier

/-- Replace the signed propagation of the two base coordinates by propagation
above a lower threshold. The unused neurons pad widths (4,2) to (6,3). -/
noncomputable def lowerThresholdMax63 (L : ℝ) : Network 4 6 3 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  b₁ := ![0, -L, 0, -L, 0, 0]
  W₂ := ![![1, 1, -1, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0]]
  b₂ := 0
  w₃ := ![1, 1, 0]
  b₃ := L

theorem lowerThresholdMax63_eval (L : ℝ) (x : Point 4) :
    (lowerThresholdMax63 L).eval x =
      max (relu (x 0 - x 1) + relu (x 1 - L))
        (relu (x 2 - x 3) + relu (x 3 - L)) + L := by
  simp only [Network.eval, lowerThresholdMax63, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  simp only [one_mul, zero_mul, neg_one_mul, add_zero, zero_add]
  change relu (relu (x 0 + -x 1) + (relu (x 1 + -L) +
      (-relu (x 2 + -x 3) + -relu (x 3 + -L)))) +
    relu (relu (x 2 + -x 3) + relu (x 3 + -L)) + L = _
  rw [relu_of_nonneg (add_nonneg (relu_nonneg _) (relu_nonneg _))]
  have hr := relu_sub_add
    (relu (x 2 - x 3) + relu (x 3 - L))
    (relu (x 0 - x 1) + relu (x 1 - L))
  rw [max_comm] at hr
  convert congrArg (fun z : ℝ => z + L) hr using 1 <;>
    simp only [sub_eq_add_neg] <;> congr 2 <;> ring

theorem lowerThresholdMax63_eval_of_lower_bounds (L : ℝ) (x : Point 4)
    (h₁ : L ≤ x 1) (h₃ : L ≤ x 3) :
    (lowerThresholdMax63 L).eval x = Maximum 4 x := by
  rw [lowerThresholdMax63_eval, relu_of_nonneg (sub_nonneg.mpr h₁),
    relu_of_nonneg (sub_nonneg.mpr h₃), Maximum_four]
  have ha := relu_sub_add (x 1) (x 0)
  have hb := relu_sub_add (x 3) (x 2)
  have hea : relu (x 0 - x 1) + (x 1 - L) = max (x 0) (x 1) - L := by
    rw [max_comm] at ha
    linarith
  have heb : relu (x 2 - x 3) + (x 3 - L) = max (x 2) (x 3) - L := by
    rw [max_comm] at hb
    linarith
  rw [hea, heb, max_sub_sub_right, sub_add_cancel]

theorem lowerThresholdMax63_eval_diagonal (L t : ℝ) :
    (lowerThresholdMax63 L).eval (fun _ => t) = max L t := by
  rw [lowerThresholdMax63_eval]
  simpa only [sub_self, relu, max_self, zero_add] using relu_sub_add L t

theorem lowerThresholdMax63_not_exact (L : ℝ) :
    (lowerThresholdMax63 L).eval (fun _ => L - 1) ≠
      Maximum 4 (fun _ => L - 1) := by
  rw [lowerThresholdMax63_eval_diagonal, Maximum_four]
  simp only [max_self]
  rw [max_eq_left (by linarith : L - 1 ≤ L)]
  linarith

theorem continuous_lowerThresholdMax63 : Continuous lowerThresholdMax63 := by
  apply (Fiber.continuous_network_iff _).mpr
  refine ⟨continuous_const, ?_, continuous_const, continuous_const,
    continuous_const, continuous_id⟩
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
  · change Continuous (fun L : ℝ => -L); exact continuous_id.neg
  · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
  · change Continuous (fun L : ℝ => -L); exact continuous_id.neg
  · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const
  · change Continuous (fun _ : ℝ => (0 : ℝ)); exact continuous_const

theorem lowerThresholdMax63_realization_injective :
    Function.Injective (fun L => (lowerThresholdMax63 L).eval) := by
  intro L M h
  have he := congrFun h (fun _ => min L M)
  dsimp only at he
  rw [lowerThresholdMax63_eval_diagonal, lowerThresholdMax63_eval_diagonal,
    max_eq_left (min_le_left _ _), max_eq_left (min_le_right _ _)] at he
  exact he

theorem exists_max63_lower_threshold (sample : Finset (Point 4)) :
    ∃ L : ℝ, ∀ x ∈ sample, L ≤ x 1 ∧ L ≤ x 3 := by
  classical
  obtain ⟨b, hb⟩ := Finset.exists_le
    ((sample.image (fun x => -x 1)) ∪ (sample.image (fun x => -x 3)))
  refine ⟨-b, ?_⟩
  intro x hx
  have h₁ := hb (-x 1) (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  have h₃ := hb (-x 3) (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  constructor <;> linarith

/-- No finite input set determines the all-input MAX4 fiber within the same
full biased (6,3) architecture. -/
theorem max63_allInput_ssubset_every_finiteSample
    (sample : Finset (Point 4)) :
    AllInputSet (h₁ := 6) (h₂ := 3) (Maximum 4) ⊂
      FiniteSampleSet sample (Maximum 4) := by
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold sample
  apply allInputSet_ssubset_finiteSampleSet_of_witness sample (Maximum 4)
    (lowerThresholdMax63 L) (fun x hx =>
      lowerThresholdMax63_eval_of_lower_bounds L x (hL x hx).1 (hL x hx).2)
    (fun _ => L - 1) (lowerThresholdMax63_not_exact L)

theorem max63_population_ssubset_every_finiteSample
    (sample : Finset (Point 4)) (μ : MeasureTheory.Measure (Point 4))
    [μ.IsOpenPosMeasure] :
    PopulationZeroSet (h₁ := 6) (h₂ := 3) μ (Maximum 4) ⊂
      FiniteSampleSet sample (Maximum 4) := by
  rw [populationZeroSet_eq_allInputSet μ (Maximum 4) continuous_maximum]
  exact max63_allInput_ssubset_every_finiteSample sample

/-- Every finite MAX-labelled design, for every k, has a non-exact interpolant
in the fixed full biased architecture. -/
theorem max63_every_k_has_nonexact_interpolant (k : ℕ)
    (sample : Fin k → Point 4) :
    ∃ net : Network 4 6 3,
      (∀ i, net.eval (sample i) = Maximum 4 (sample i)) ∧
      ∃ x, net.eval x ≠ Maximum 4 x := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold (Finset.univ.image sample)
  refine ⟨lowerThresholdMax63 L, ?_, fun _ => L - 1,
    lowerThresholdMax63_not_exact L⟩
  intro i
  have hi := hL (sample i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  exact lowerThresholdMax63_eval_of_lower_bounds L (sample i) hi.1 hi.2

/-- A whole lower half-line of pairwise distinct realized functions remains
in every finite MAX fiber. Continuity and injectivity are proved above. -/
theorem max63_finiteSample_contains_threshold_halfline
    (sample : Finset (Point 4)) :
    ∃ B : ℝ, ∀ L ≤ B,
      lowerThresholdMax63 L ∈ FiniteSampleSet sample (Maximum 4) ∧
      lowerThresholdMax63 L ∉ AllInputSet (Maximum 4) := by
  obtain ⟨B, hB⟩ := exists_max63_lower_threshold sample
  refine ⟨B, fun L hL => ⟨?_, ?_⟩⟩
  · intro x hx
    exact lowerThresholdMax63_eval_of_lower_bounds L x
      (hL.trans (hB x hx).1) (hL.trans (hB x hx).2)
  · intro h
    exact lowerThresholdMax63_not_exact L (h (fun _ => L - 1))

/-- A single stream of distinct MAX-labelled inputs with strictly shrinking
exact fibers at every finite prefix, in the fixed 55-parameter architecture. -/
def descendingDiagonalInputs (i : ℕ) : Point 4 := fun _ => -(i : ℝ)

theorem descendingDiagonalInputs_injective :
    Function.Injective descendingDiagonalInputs := by
  intro i j h
  have he := congrFun h (0 : Fin 4)
  change -(i : ℝ) = -(j : ℝ) at he
  exact_mod_cast neg_injective he

theorem max63_diagonal_prefix_strictly_shrinks (k : ℕ) :
    PrefixFiber (h₁ := 6) (h₂ := 3) descendingDiagonalInputs
        (fun i => Maximum 4 (descendingDiagonalInputs i)) (k + 1) ⊂
      PrefixFiber descendingDiagonalInputs
        (fun i => Maximum 4 (descendingDiagonalInputs i)) k := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨prefixFiber_antitone _ _ (Nat.le_succ k), ?_⟩
  intro heq
  have hsmall : lowerThresholdMax63 (1 - (k : ℝ)) ∈
      PrefixFiber descendingDiagonalInputs
        (fun i => Maximum 4 (descendingDiagonalInputs i)) k := by
    intro i
    apply lowerThresholdMax63_eval_of_lower_bounds <;>
      change 1 - (k : ℝ) ≤ -(i.val : ℝ)
    all_goals
      have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      linarith
  have hlarge := heq.symm ▸ hsmall
  have hlast := hlarge (Fin.last k)
  change (lowerThresholdMax63 (1 - (k : ℝ))).eval (fun _ => -(k : ℝ)) =
    Maximum 4 (fun _ => -(k : ℝ)) at hlast
  rw [lowerThresholdMax63_eval_diagonal, Maximum_four] at hlast
  simp only [max_self] at hlast
  rw [max_eq_left (by linarith : -(k : ℝ) ≤ 1 - (k : ℝ))] at hlast
  linarith

#check @max63_allInput_ssubset_every_finiteSample
#check @max63_population_ssubset_every_finiteSample
#check @max63_every_k_has_nonexact_interpolant
#check @lowerThresholdMax63_realization_injective
#check @continuous_lowerThresholdMax63
#check @max63_finiteSample_contains_threshold_halfline
#check @max63_diagonal_prefix_strictly_shrinks
#check @descendingDiagonalInputs_injective
#print axioms max63_allInput_ssubset_every_finiteSample
#print axioms max63_population_ssubset_every_finiteSample
#print axioms max63_every_k_has_nonexact_interpolant
#print axioms lowerThresholdMax63_realization_injective
#print axioms continuous_lowerThresholdMax63
#print axioms max63_finiteSample_contains_threshold_halfline
#print axioms max63_diagonal_prefix_strictly_shrinks
#print axioms descendingDiagonalInputs_injective

end MaxCaterpillar.FiniteSampleFiber
