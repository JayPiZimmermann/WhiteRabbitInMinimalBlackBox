import research.finite_sample_fibers_20261202.FiniteCompressionAffine
import Mathlib.Data.Finset.Order

/-!
# Necessary and sufficient-class boundaries

`HasOnePointExtensionAt` defines the exact target class at fixed widths.  This
file does not replace that semantic definition by a structural
classification.  It proves a useful sandwich: finite compressibility at a
smaller `(a,b)` core is sufficient at `(a+2,b+1)`, while in positive input
dimension the extension property at fixed widths implies finite
compressibility at those same widths.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open Set

variable {N a b h₁ h₂ : ℕ}

/-- The exact, architecture-dependent class of targets with arbitrary
one-point extension from every finite restriction. -/
def OnePointExtensionTargetClass (N h₁ h₂ : ℕ) :
    Set (Point N → ℝ) :=
  {target | HasOnePointExtensionAt target h₁ h₂}

@[simp] theorem mem_onePointExtensionTargetClass
    (target : Point N → ℝ) :
    target ∈ OnePointExtensionTargetClass N h₁ h₂ ↔
      HasOnePointExtensionAt target h₁ h₂ := Iff.rfl

/-- In positive input dimension, every finite sample has a point outside it. -/
theorem exists_point_not_mem_finset [NeZero N]
    (sample : Finset (Point N)) :
    ∃ z : Point N, z ∉ sample := by
  classical
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  obtain ⟨B, hB⟩ := Finset.exists_le (sample.image (fun x => x i₀))
  let z : Point N := fun i => if i = i₀ then B + 1 else 0
  refine ⟨z, ?_⟩
  intro hz
  have hzi : z i₀ ≤ B := hB (z i₀)
    (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  simp only [z, if_pos] at hzi
  linarith

/-- A target with arbitrary one-point extension is necessarily realizable on
every finite sample at the same architecture. -/
theorem HasOnePointExtensionAt.finitelyCompressibleAt [NeZero N]
    {target : Point N → ℝ}
    (hext : HasOnePointExtensionAt target h₁ h₂) :
    FinitelyCompressibleAt target h₁ h₂ := by
  intro sample
  obtain ⟨z, hz⟩ := exists_point_not_mem_finset sample
  obtain ⟨net, hfit, _⟩ := hext sample z hz (target z)
  exact ⟨net, hfit⟩

/-- The exact fixed-width target class is contained in the necessary class of
same-width finitely compressible targets. -/
theorem onePointExtensionTargetClass_subset_finitelyCompressible [NeZero N] :
    OnePointExtensionTargetClass N h₁ h₂ ⊆
      {target | FinitelyCompressibleAt target h₁ h₂} := by
  intro target htarget
  exact htarget.finitelyCompressibleAt

/-- The verified sufficient class: every target finitely compressible at a
smaller core belongs to the extension class after the explicit `(+2,+1)`
width enlargement. -/
theorem finitelyCompressible_subset_onePointExtensionTargetClass :
    {target : Point N → ℝ | FinitelyCompressibleAt target a b} ⊆
      OnePointExtensionTargetClass N (a + 2) (b + 1) := by
  intro target htarget
  exact htarget.hasOnePointExtensionAt

/-- In particular, the realization functions of all `(a,b)` networks form a
concrete broad subclass of the `(a+2,b+1)` extension class. -/
theorem smallerNetworkRealizations_subset_onePointExtensionTargetClass :
    Set.range (fun net : Network N a b => net.eval) ⊆
      OnePointExtensionTargetClass N (a + 2) (b + 1) := by
  rintro target ⟨net, rfl⟩
  exact hasOnePointExtensionAt_of_smaller_exact_representation
    net.eval net (fun _ => rfl)

#check @exists_point_not_mem_finset
#check @HasOnePointExtensionAt.finitelyCompressibleAt
#check @onePointExtensionTargetClass_subset_finitelyCompressible
#check @finitelyCompressible_subset_onePointExtensionTargetClass
#check @smallerNetworkRealizations_subset_onePointExtensionTargetClass

#print axioms exists_point_not_mem_finset
#print axioms HasOnePointExtensionAt.finitelyCompressibleAt
#print axioms onePointExtensionTargetClass_subset_finitelyCompressible
#print axioms finitelyCompressible_subset_onePointExtensionTargetClass
#print axioms smallerNetworkRealizations_subset_onePointExtensionTargetClass

end MaxCaterpillar.FiniteSampleFiber
