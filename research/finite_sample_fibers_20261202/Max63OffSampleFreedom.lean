import research.finite_sample_fibers_20261202.Max63LocalizedHat
import research.finite_sample_fibers_20261202.FinitePointSeparator

/-! Every prescribed off-sample prediction is possible within the same full
biased MAX4 (6,3) architecture, while all finite MAX observations stay fixed.
The entire one-parameter family is continuous and functionally injective.
This is a global statement about the finite fiber, not about every one of
its components or a neighborhood of a specified exact network. -/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

/-- Any finite MAX dataset and any point outside it admit a continuous line
of interpolants whose prediction at that point runs through every real value.
The first hidden layer has six neurons and the second hidden layer has three. -/
theorem max63_arbitrary_offSample_prediction_family
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ family : ℝ → Network 4 6 3,
      Continuous family ∧
      Function.Injective (fun c => (family c).eval) ∧
      (∀ c x, x ∈ sample → (family c).eval x = Maximum 4 x) ∧
      (∀ c, (family c).eval x₀ = Maximum 4 x₀ + c) := by
  classical
  obtain ⟨L, hL⟩ := exists_max63_lower_threshold (insert x₀ sample)
  obtain ⟨w, b, hcenter, hsep⟩ := exists_affine_finite_point_separator sample x₀ hx₀
  have hc : affineProbe w b x₀ = 0 := hcenter
  refine ⟨localizedHatMax63 L w b, continuous_localizedHatMax63 L w b,
    localizedHatMax63_realization_injective L w b x₀ hc, ?_, ?_⟩
  · intro c x hx
    rw [localizedHatMax63_agrees L w b c x (hsep x hx)]
    have hl := hL x (Finset.mem_insert_of_mem hx)
    exact lowerThresholdMax63_eval_of_lower_bounds L x hl.1 hl.2
  · intro c
    rw [localizedHatMax63_at_center L w b c x₀ hc]
    have hl := hL x₀ (Finset.mem_insert_self _ _)
    rw [lowerThresholdMax63_eval_of_lower_bounds L x₀ hl.1 hl.2]

/-- Finite MAX observations leave the prediction at EVERY unsampled input
completely undetermined throughout the full biased (6,3) fiber. -/
theorem max63_offSample_evaluation_surjective
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    Function.Surjective (fun net :
      ↥(FiniteSampleSet (h₁ := 6) (h₂ := 3) sample (Maximum 4)) => net.val.eval x₀) := by
  obtain ⟨family, _, _, hfit, hcenter⟩ :=
    max63_arbitrary_offSample_prediction_family sample x₀ hx₀
  intro y
  refine ⟨⟨family (y - Maximum 4 x₀), hfit (y - Maximum 4 x₀)⟩, ?_⟩
  change (family (y - Maximum 4 x₀)).eval x₀ = y
  rw [hcenter]
  ring

/-- Indexed all-k interface, allowing repeated observations. -/
theorem max63_every_k_offSample_interpolation (k : ℕ)
    (sample : Fin k → Point 4) (x₀ : Point 4)
    (hx₀ : ∀ i, sample i ≠ x₀) (y : ℝ) :
    ∃ net : Network 4 6 3,
      (∀ i, net.eval (sample i) = Maximum 4 (sample i)) ∧ net.eval x₀ = y := by
  classical
  have hout : x₀ ∉ Finset.univ.image sample := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hx₀ i hi
  obtain ⟨net, hnet⟩ := max63_offSample_evaluation_surjective
    (Finset.univ.image sample) x₀ hout y
  refine ⟨net.val, ?_, hnet⟩
  intro i
  exact net.property (sample i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

#check @max63_arbitrary_offSample_prediction_family
#check @max63_offSample_evaluation_surjective
#check @max63_every_k_offSample_interpolation
#print axioms max63_arbitrary_offSample_prediction_family
#print axioms max63_offSample_evaluation_surjective
#print axioms max63_every_k_offSample_interpolation

end MaxCaterpillar.FiniteSampleFiber
