import research.finite_sample_fibers_20261202.FiniteCompressionBoundary
import MaxCaterpillar.Frontier.Constructions

/-!
# Width monotonicity of finite compression and query freedom

The localized-hat criterion produces an exact width pair.  Padding proves
that the resulting property holds throughout the coordinatewise upper cone
of architectures.  This file concerns existence and evaluation only; it does
not assert that the padding map gives an embedding of parameter fibers.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open MaxCaterpillar.Frontier

variable {N a b h₁ h₂ h₁' h₂' m : ℕ}

/-- Finite compressibility persists when either hidden layer is widened. -/
theorem FinitelyCompressibleAt.mono
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target h₁ h₂)
    (hfirst : h₁ ≤ h₁') (hsecond : h₂ ≤ h₂') :
    FinitelyCompressibleAt target h₁' h₂' := by
  intro sample
  obtain ⟨net, hnet⟩ := hcompress sample
  obtain ⟨wide, hwide⟩ := exists_network_of_le net (fun x => rfl) hfirst hsecond
  refine ⟨wide, ?_⟩
  intro x hx
  rw [hwide]
  exact hnet x hx

/-- The arbitrary one-query extension property is coordinatewise monotone in
the two hidden widths. -/
theorem HasOnePointExtensionAt.mono
    {target : Point N → ℝ} (hext : HasOnePointExtensionAt target h₁ h₂)
    (hfirst : h₁ ≤ h₁') (hsecond : h₂ ≤ h₂') :
    HasOnePointExtensionAt target h₁' h₂' := by
  intro sample z hz o
  obtain ⟨net, hfit, hzval⟩ := hext sample z hz o
  obtain ⟨wide, hwide⟩ := exists_network_of_le net (fun x => rfl) hfirst hsecond
  refine ⟨wide, ?_, ?_⟩
  · intro x hx
    rw [hwide]
    exact hfit x hx
  · rw [hwide, hzval]

/-- The explicit `(+2,+1)` sufficient criterion therefore holds for every
wider architecture, not only at the boundary pair. -/
theorem FinitelyCompressibleAt.hasOnePointExtensionAt_of_width_le
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (hfirst : a + 2 ≤ h₁) (hsecond : b + 1 ≤ h₂) :
    HasOnePointExtensionAt target h₁ h₂ :=
  hcompress.hasOnePointExtensionAt.mono hfirst hsecond

/-- The simultaneous `m`-query interpolation construction can likewise be
padded to any coordinatewise larger architecture. -/
theorem FinitelyCompressibleAt.simultaneous_offSample_interpolation_of_width_le
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hprobe : Function.Injective probe) (houtside : ∀ q, probe q ∉ sample)
    (value : Fin m → ℝ)
    (hfirst : a + (m + m) ≤ h₁) (hsecond : b + m ≤ h₂) :
    ∃ net : Network N h₁ h₂,
      net ∈ FiniteSampleSet sample target ∧
      ∀ q, net.eval (probe q) = value q := by
  obtain ⟨net, hfit, hvalue⟩ :=
    hcompress.simultaneous_offSample_interpolation
      sample probe hprobe houtside value
  obtain ⟨wide, hwide⟩ := exists_network_of_le net (fun x => rfl) hfirst hsecond
  refine ⟨wide, ?_, ?_⟩
  · intro x hx
    rw [hwide]
    exact hfit x hx
  · intro q
    rw [hwide, hvalue q]

/-- Every maximum of four affine functions has arbitrary one-query freedom
throughout the architecture upper cone beginning at `(6,3)`. -/
theorem maximumFourAffine_hasOnePointExtensionAt_of_width_le
    (A : Fin 4 → Fin N → ℝ) (d : Fin 4 → ℝ)
    (hfirst : 6 ≤ h₁) (hsecond : 3 ≤ h₂) :
    HasOnePointExtensionAt (maximumFourAffine A d) h₁ h₂ := by
  exact (maximumFourAffine_hasOnePointExtensionAt_6_3 A d).mono hfirst hsecond

#check @FinitelyCompressibleAt.mono
#check @HasOnePointExtensionAt.mono
#check @FinitelyCompressibleAt.hasOnePointExtensionAt_of_width_le
#check @FinitelyCompressibleAt.simultaneous_offSample_interpolation_of_width_le
#check @maximumFourAffine_hasOnePointExtensionAt_of_width_le

#print axioms FinitelyCompressibleAt.mono
#print axioms HasOnePointExtensionAt.mono
#print axioms FinitelyCompressibleAt.hasOnePointExtensionAt_of_width_le
#print axioms FinitelyCompressibleAt.simultaneous_offSample_interpolation_of_width_le
#print axioms maximumFourAffine_hasOnePointExtensionAt_of_width_le

end MaxCaterpillar.FiniteSampleFiber
