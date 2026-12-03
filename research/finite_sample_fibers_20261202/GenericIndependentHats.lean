import research.finite_sample_fibers_20261202.MultiHatExtension
import research.finite_sample_fibers_20261202.FinitePointSeparator

/-! Generic construction of independently controllable localized hats. -/
set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

variable {N m : ℕ}

noncomputable def genericSeparatorSet (sample : Finset (Point N))
    (probe : Fin m → Point N) (q : Fin m) : Finset (Point N) :=
  sample ∪ ((Finset.univ.erase q).image probe)

theorem probe_not_mem_genericSeparatorSet (sample : Finset (Point N))
    (probe : Fin m → Point N) (hprobe : Function.Injective probe)
    (houtside : ∀ q, probe q ∉ sample) (q : Fin m) :
    probe q ∉ genericSeparatorSet sample probe q := by
  intro h
  rcases Finset.mem_union.mp h with hs | ho
  · exact houtside q hs
  · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp ho
    have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
    exact hrq (hprobe heq)

/-- In every finite input dimension, distinct off-sample probes admit hats
which vanish on the sample and have an identity response matrix on the probes. -/
theorem exists_genericKroneckerHatSystem (sample : Finset (Point N))
    (probe : Fin m → Point N) (hprobe : Function.Injective probe)
    (houtside : ∀ q, probe q ∉ sample) :
    ∃ (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ),
      KroneckerHatSystem sample w b probe := by
  have hex : ∀ q, ∃ (w : Fin N → ℝ) (b : ℝ),
      affineProbeN w b (probe q) = 0 ∧
      ∀ x ∈ genericSeparatorSet sample probe q,
        1 ≤ |affineProbeN w b x| := by
    intro q
    simpa only [affineProbeN] using
      exists_affine_finite_point_separator (genericSeparatorSet sample probe q)
        (probe q) (probe_not_mem_genericSeparatorSet sample probe hprobe houtside q)
  choose w b hcenter hsep using hex
  refine ⟨w, b, ?_, ?_⟩
  · intro q x hx
    exact hsep q x (Finset.mem_union_left _ hx)
  · intro p q
    by_cases hqp : q = p
    · subst q
      rw [hcenter]
      norm_num [relu]
    · have hp : probe p ∈ genericSeparatorSet sample probe q := by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr
          ⟨p, Finset.mem_erase.mpr ⟨Ne.symm hqp, Finset.mem_univ _⟩, rfl⟩
      have hmargin := hsep q (probe p) hp
      rw [show relu (1 - |affineProbeN (w q) (b q) (probe p)|) = 0 from
        max_eq_left (sub_nonpos.mpr hmargin), if_neg hqp]

/-- Any network fitting a finite target dataset can be enlarged by `2m`
first-hidden and `m` second-hidden neurons so as to take arbitrary values at
`m` distinct off-sample inputs simultaneously. -/
theorem simultaneous_offSample_interpolation_of_base {h₁ h₂ : ℕ}
    (net : Network N h₁ h₂) (sample : Finset (Point N))
    (target : Point N → ℝ) (hnet : net ∈ FiniteSampleSet sample target)
    (probe : Fin m → Point N) (hprobe : Function.Injective probe)
    (houtside : ∀ q, probe q ∉ sample) (value : Fin m → ℝ) :
    ∃ enlarged : Network N (h₁ + (m + m)) (h₂ + m),
      enlarged ∈ FiniteSampleSet sample target ∧
      ∀ q, enlarged.eval (probe q) = value q := by
  obtain ⟨w, b, hhat⟩ :=
    exists_genericKroneckerHatSystem sample probe hprobe houtside
  let c : Fin m → ℝ := fun q => value q - net.eval (probe q)
  refine ⟨multiHatExtension net w b c, ?_, ?_⟩
  · intro x hx
    rw [multiHatExtension_agrees net w b c x (fun q => hhat.1 q x hx)]
    exact hnet x hx
  · intro q
    rw [multiHatExtension_probe_eval net w b c sample probe hhat q]
    dsimp only [c]
    ring

/-- The same construction supplies a continuous, realization-injective
`m`-parameter family inside the enlarged finite-sample fiber. -/
theorem continuous_multi_offSample_family_of_base {h₁ h₂ : ℕ}
    (net : Network N h₁ h₂) (sample : Finset (Point N))
    (target : Point N → ℝ) (hnet : net ∈ FiniteSampleSet sample target)
    (probe : Fin m → Point N) (hprobe : Function.Injective probe)
    (houtside : ∀ q, probe q ∉ sample) :
    ∃ (w : Fin m → Fin N → ℝ) (b : Fin m → ℝ)
      (hhat : KroneckerHatSystem sample w b probe),
      Continuous (multiHatExtension net w b) ∧
      (∀ c, multiHatExtension net w b c ∈ FiniteSampleSet sample target) ∧
      Function.Injective (fun c => (multiHatExtension net w b c).eval) := by
  obtain ⟨w, b, hhat⟩ :=
    exists_genericKroneckerHatSystem sample probe hprobe houtside
  refine ⟨w, b, hhat, continuous_multiHatExtension net w b, ?_,
    multiHatExtension_realization_injective_of_kronecker
      net w b sample probe hhat⟩
  intro c x hx
  rw [multiHatExtension_agrees net w b c x (fun q => hhat.1 q x hx)]
  exact hnet x hx

#check @exists_genericKroneckerHatSystem
#check @simultaneous_offSample_interpolation_of_base
#check @continuous_multi_offSample_family_of_base
#print axioms exists_genericKroneckerHatSystem
#print axioms simultaneous_offSample_interpolation_of_base
#print axioms continuous_multi_offSample_family_of_base

end MaxCaterpillar.FiniteSampleFiber
