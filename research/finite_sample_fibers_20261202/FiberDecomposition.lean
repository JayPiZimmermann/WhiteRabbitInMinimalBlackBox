import research.finite_sample_fibers_20261202.Core

/-! Finite observations collect whole all-input realization fibers.
This is a set-theoretic decomposition, with no assertion that its pieces
are connected components. -/
set_option autoImplicit false
namespace MaxCaterpillar.FiniteSampleFiber
variable {N h₁ h₂ : ℕ}

/-- The finite-sample fiber is exactly the union of all-input fibers of
functions which agree with the target on the observations. Unrealizable
functions contribute empty sets. -/
theorem finiteSampleSet_eq_union_allInputSet
    (sample : Finset (Point N)) (target : Point N → ℝ) :
    FiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample target =
      ⋃ (f : Point N → ℝ) (_ : ∀ x ∈ sample, f x = target x), AllInputSet f := by
  ext net
  simp only [Set.mem_iUnion]
  constructor
  · intro hn
    exact ⟨net.eval, hn, fun _ => rfl⟩
  · rintro ⟨f, hf, hnet⟩
    exact fun x hx => (hnet x).trans (hf x hx)

/-- Intersecting the constraints from all finite samples recovers the
all-input fiber, including when a single finite sample does not suffice. -/
theorem allInputSet_eq_inter_finiteSampleSet (target : Point N → ℝ) :
    AllInputSet (h₁ := h₁) (h₂ := h₂) target =
      ⋂ (sample : Finset (Point N)), FiniteSampleSet sample target := by
  classical
  ext net
  simp only [Set.mem_iInter]
  constructor
  · exact fun hn s => allInputSet_subset_finiteSampleSet s target hn
  · intro hn x
    exact hn {x} x (Finset.mem_singleton_self x)

/-- The sample fiber depends on sample locations, not repeated observations. -/
theorem repeated_samples_do_not_change_fiber {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (target : Point N → ℝ) :
    {net : Network N h₁ h₂ | ∀ i, net.eval (sample i) = target (sample i)} =
      FiniteSampleSet (Finset.univ.image sample) target := by
  classical
  ext net
  constructor
  · intro hn x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hn i
  · intro hn i
    exact hn (sample i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

#check @finiteSampleSet_eq_union_allInputSet
#check @allInputSet_eq_inter_finiteSampleSet
#check @repeated_samples_do_not_change_fiber
#print axioms finiteSampleSet_eq_union_allInputSet
#print axioms allInputSet_eq_inter_finiteSampleSet
#print axioms repeated_samples_do_not_change_fiber
end MaxCaterpillar.FiniteSampleFiber
