import research.finite_sample_fibers_20261202.MultiHatExtension
import research.finite_sample_fibers_20261202.FinitePointSeparator

/-!
# Simultaneous off-sample freedom for finite MAX4 data

For `m` distinct inputs outside a finite training sample, construct one
ordinary biased two-hidden-layer ReLU network which fits MAX4 on the sample
and takes arbitrarily prescribed values at all `m` inputs simultaneously.
The widths are `(4 + 2m, 2 + m)`.  This is an explicit sufficient width
bound, not a minimality theorem.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Frontier

/-- The four-neuron, two-neuron lower-threshold MAX4 core before localized
hats are appended. -/
noncomputable def lowerThresholdMax42 (L : ℝ) : Network 4 4 2 where
  W₁ := ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1],
    ![0, 0, 0, 1]]
  b₁ := ![0, -L, 0, -L]
  W₂ := ![![1, 1, -1, -1], ![0, 0, 1, 1]]
  b₂ := 0
  w₃ := ![1, 1]
  b₃ := L

theorem lowerThresholdMax42_eval (L : ℝ) (x : Point 4) :
    (lowerThresholdMax42 L).eval x =
      max (relu (x 0 - x 1) + relu (x 1 - L))
        (relu (x 2 - x 3) + relu (x 3 - L)) + L := by
  simp only [Network.eval, lowerThresholdMax42, Fin.sum_univ_succ,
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

theorem lowerThresholdMax42_eval_of_lower_bounds (L : ℝ) (x : Point 4)
    (h₁ : L ≤ x 1) (h₃ : L ≤ x 3) :
    (lowerThresholdMax42 L).eval x = Maximum 4 x := by
  rw [lowerThresholdMax42_eval, relu_of_nonneg (sub_nonneg.mpr h₁),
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

variable {m : ℕ}

/-- The sample together with all probe points except probe `q`. -/
noncomputable def separatorSet (sample : Finset (Point 4)) (probe : Fin m → Point 4)
    (q : Fin m) : Finset (Point 4) :=
  sample ∪ ((Finset.univ.erase q).image probe)

theorem probe_not_mem_separatorSet (sample : Finset (Point 4))
    (probe : Fin m → Point 4) (hprobe : Function.Injective probe)
    (houtside : ∀ q, probe q ∉ sample) (q : Fin m) :
    probe q ∉ separatorSet sample probe q := by
  intro h
  rcases Finset.mem_union.mp h with hs | ho
  · exact houtside q hs
  · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp ho
    have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
    exact hrq (hprobe heq)

/-- Distinct off-sample probes admit localized hats with an identity response
matrix, all vanishing on the training sample. -/
theorem exists_independentHatSystem (sample : Finset (Point 4))
    (probe : Fin m → Point 4) (hprobe : Function.Injective probe)
    (houtside : ∀ q, probe q ∉ sample) :
    ∃ (w : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ),
      KroneckerHatSystem sample w b probe := by
  have hex : ∀ q, ∃ (w : Fin 4 → ℝ) (b : ℝ),
      affineProbeN w b (probe q) = 0 ∧
      ∀ x ∈ separatorSet sample probe q, 1 ≤ |affineProbeN w b x| := by
    intro q
    simpa only [affineProbeN] using
      exists_affine_finite_point_separator (separatorSet sample probe q)
        (probe q) (probe_not_mem_separatorSet sample probe hprobe houtside q)
  choose w b hcenter hsep using hex
  refine ⟨w, b, ?_, ?_⟩
  · intro q x hx
    exact hsep q x (Finset.mem_union_left _ hx)
  · intro p q
    by_cases hqp : q = p
    · subst q
      rw [hcenter]
      norm_num [relu]
    · have hp : probe p ∈ separatorSet sample probe q := by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr
          ⟨p, Finset.mem_erase.mpr ⟨Ne.symm hqp, Finset.mem_univ _⟩, rfl⟩
      have hmargin := hsep q (probe p) hp
      rw [show relu (1 - |affineProbeN (w q) (b q) (probe p)|) = 0 from
        max_eq_left (sub_nonpos.mpr hmargin), if_neg hqp]

/-- Simultaneous arbitrary interpolation at `m` distinct off-sample points.
The result uses widths `(4 + 2m, 2 + m)` in the ordinary biased architecture. -/
theorem max4_simultaneous_offSample_interpolation
    (sample : Finset (Point 4)) (probe : Fin m → Point 4)
    (hprobe : Function.Injective probe) (houtside : ∀ q, probe q ∉ sample)
    (value : Fin m → ℝ) :
    ∃ net : Network 4 (4 + (m + m)) (2 + m),
      (∀ x ∈ sample, net.eval x = Maximum 4 x) ∧
      ∀ q, net.eval (probe q) = value q := by
  classical
  obtain ⟨w, b, hhat⟩ :=
    exists_independentHatSystem sample probe hprobe houtside
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold
    (sample ∪ Finset.univ.image probe)
  let base := lowerThresholdMax42 L
  let c : Fin m → ℝ := fun q => value q - base.eval (probe q)
  refine ⟨multiHatExtension base w b c, ?_, ?_⟩
  · intro x hx
    rw [multiHatExtension_agrees base w b c x (fun q => hhat.1 q x hx)]
    have hbound := hL x (Finset.mem_union_left _ hx)
    exact lowerThresholdMax42_eval_of_lower_bounds L x hbound.1 hbound.2
  · intro q
    rw [multiHatExtension_probe_eval base w b c sample probe hhat q]
    dsimp only [c]
    ring

/-- The coefficient map gives a continuous `m`-parameter family inside the
finite MAX4 fiber, and its realized functions are pairwise distinct. -/
theorem max4_exists_continuous_multi_offSample_family
    (sample : Finset (Point 4)) (probe : Fin m → Point 4)
    (hprobe : Function.Injective probe) (houtside : ∀ q, probe q ∉ sample) :
    ∃ (base : Network 4 4 2) (w : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ)
      (hbase : base ∈ FiniteSampleSet sample (Maximum 4))
      (hhat : KroneckerHatSystem sample w b probe),
      Continuous (multiHatExtension base w b) ∧
      (∀ c, multiHatExtension base w b c ∈
        FiniteSampleSet sample (Maximum 4)) ∧
      Function.Injective (fun c => (multiHatExtension base w b c).eval) := by
  classical
  obtain ⟨w, b, hhat⟩ :=
    exists_independentHatSystem sample probe hprobe houtside
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold sample
  let base := lowerThresholdMax42 L
  have hbase : base ∈ FiniteSampleSet sample (Maximum 4) := by
    intro x hx
    have hbound := hL x hx
    exact lowerThresholdMax42_eval_of_lower_bounds L x hbound.1 hbound.2
  refine ⟨base, w, b, hbase, hhat,
    continuous_multiHatExtension base w b, ?_,
    multiHatExtension_realization_injective_of_kronecker
      base w b sample probe hhat⟩
  intro c x hx
  rw [multiHatExtension_agrees base w b c x (fun q => hhat.1 q x hx)]
  exact hbase x hx

#check @exists_independentHatSystem
#check @max4_simultaneous_offSample_interpolation
#check @max4_exists_continuous_multi_offSample_family
#print axioms exists_independentHatSystem
#print axioms max4_simultaneous_offSample_interpolation
#print axioms max4_exists_continuous_multi_offSample_family

end MaxCaterpillar.FiniteSampleFiber
