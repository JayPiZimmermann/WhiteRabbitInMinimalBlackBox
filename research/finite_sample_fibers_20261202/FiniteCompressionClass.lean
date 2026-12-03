import research.finite_sample_fibers_20261202.GenericIndependentHats
import research.finite_sample_fibers_20261202.MultiHatFiberEmbedding
import research.finite_sample_fibers_20261202.MultipleOffSampleFreedom

/-!
# A target class with arbitrary finite off-sample freedom

The mechanism behind the MAX examples is not specific to the maximum
operation.  The relevant sufficient hypothesis is that, on every finite
sample, the target can be matched by a smaller core network.  Appending two
first-hidden neurons and one second-hidden neuron per new query then gives
independently controllable localized ReLU hats.

This file states a sufficient class.  It does not claim that finite
compressibility at the displayed smaller widths is necessary for arbitrary
off-sample extension in the enlarged architecture.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

variable {N a b m : ℕ}

/-- `target` is finitely compressible at widths `(a,b)` if every finite
restriction of it is realized by some canonical two-hidden-layer network of
those widths.  The realizing network may depend on the finite sample. -/
def FinitelyCompressibleAt (target : Point N → ℝ) (a b : ℕ) : Prop :=
  ∀ sample : Finset (Point N),
    ∃ net : Network N a b, net ∈ FiniteSampleSet sample target

/-- The exact semantic property asked for at one new input.  This definition
is useful for stating the boundary, but is not presented as a structural
classification theorem. -/
def HasOnePointExtensionAt (target : Point N → ℝ) (h₁ h₂ : ℕ) : Prop :=
  ∀ (sample : Finset (Point N)) (z : Point N), z ∉ sample → ∀ o : ℝ,
    ∃ net : Network N h₁ h₂,
      net ∈ FiniteSampleSet sample target ∧ net.eval z = o

/-- A globally exact smaller network is, in particular, a finite compressor. -/
theorem finitelyCompressibleAt_of_allInput
    (target : Point N → ℝ) (net : Network N a b)
    (hnet : net ∈ AllInputSet target) :
    FinitelyCompressibleAt target a b := by
  intro sample
  exact ⟨net, allInputSet_subset_finiteSampleSet sample target hnet⟩

/-- Finite compressibility plus `m` localized hats realizes arbitrary values
at `m` distinct inputs outside the sample.  The sufficient enlarged widths
are `(a+2m,b+m)`. -/
theorem FinitelyCompressibleAt.simultaneous_offSample_interpolation
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hprobe : Function.Injective probe) (houtside : ∀ q, probe q ∉ sample)
    (value : Fin m → ℝ) :
    ∃ net : Network N (a + (m + m)) (b + m),
      net ∈ FiniteSampleSet sample target ∧
      ∀ q, net.eval (probe q) = value q := by
  obtain ⟨base, hbase⟩ := hcompress sample
  exact simultaneous_offSample_interpolation_of_base
    base sample target hbase probe hprobe houtside value

/-- The same hypotheses give a continuous, functionally injective
`m`-parameter family inside the enlarged finite-sample fiber. -/
theorem FinitelyCompressibleAt.exists_continuous_independent_family
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hprobe : Function.Injective probe) (houtside : ∀ q, probe q ∉ sample) :
    ∃ (family : (Fin m → ℝ) → Network N (a + (m + m)) (b + m)),
      Continuous family ∧
      (∀ c, family c ∈ FiniteSampleSet sample target) ∧
      Function.Injective (fun c => (family c).eval) := by
  obtain ⟨base, hbase⟩ := hcompress sample
  obtain ⟨w, bias, _, hcontinuous, hfit, hinjective⟩ :=
    continuous_multi_offSample_family_of_base
      base sample target hbase probe hprobe houtside
  exact ⟨multiHatExtension base w bias, hcontinuous, hfit, hinjective⟩

/-- In fact the coefficient space embeds topologically in the physical
finite-sample parameter fiber. -/
theorem FinitelyCompressibleAt.exists_embedding_in_finiteSampleFiber
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (sample : Finset (Point N)) (probe : Fin m → Point N)
    (hprobe : Function.Injective probe) (houtside : ∀ q, probe q ∉ sample) :
    ∃ family : (Fin m → ℝ) → ↥(FiniteSampleSet
        (h₁ := a + (m + m)) (h₂ := b + m) sample target),
      Embedding family := by
  obtain ⟨base, hbase⟩ := hcompress sample
  obtain ⟨w, bias, hhat⟩ :=
    exists_genericKroneckerHatSystem sample probe hprobe houtside
  let hfit : ∀ c, multiHatExtension base w bias c ∈
      FiniteSampleSet sample target := fun c =>
    multiHatExtension_fits_sample base w bias sample target hbase probe hhat c
  exact ⟨familyIntoFiniteSampleFiber sample target
      (multiHatExtension base w bias) hfit,
    embedding_multiHat_into_finiteSampleFiber
      base w bias sample target hbase probe hhat⟩

/-- One spare localized hat proves the one-query extension property. -/
theorem FinitelyCompressibleAt.hasOnePointExtensionAt
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b) :
    HasOnePointExtensionAt target (a + 2) (b + 1) := by
  intro sample z hz o
  let probe : Fin 1 → Point N := fun _ => z
  have hprobe : Function.Injective probe := fun i j _ => Subsingleton.elim i j
  have houtside : ∀ q, probe q ∉ sample := fun _ => hz
  let value : Fin 1 → ℝ := fun _ => o
  obtain ⟨net, hfit, hvalue⟩ :=
    hcompress.simultaneous_offSample_interpolation
      sample probe hprobe houtside value
  refine ⟨net, hfit, ?_⟩
  simpa [probe, value] using hvalue (0 : Fin 1)

/-- Broad non-MAX corollary: every function globally represented by a core
network of widths `(a,b)` has arbitrary one-point finite-data extension after
the architecture is enlarged to `(a+2,b+1)`. -/
theorem hasOnePointExtensionAt_of_smaller_exact_representation
    (target : Point N → ℝ) (net : Network N a b)
    (hnet : net ∈ AllInputSet target) :
    HasOnePointExtensionAt target (a + 2) (b + 1) :=
  (finitelyCompressibleAt_of_allInput target net hnet).hasOnePointExtensionAt

/-- MAX4 is finitely compressible by the `(4,2)` lower-threshold core. -/
theorem max4_finitelyCompressibleAt_4_2 :
    FinitelyCompressibleAt (Maximum 4) 4 2 := by
  intro sample
  let probe : Fin 0 → Point 4 := fun q => Fin.elim0 q
  have hprobe : Function.Injective probe := fun q => Fin.elim0 q
  have houtside : ∀ q, probe q ∉ sample := fun q => Fin.elim0 q
  obtain ⟨net, hfit, _⟩ := max4_simultaneous_offSample_interpolation
    sample probe hprobe houtside (fun q => Fin.elim0 q)
  exact ⟨net, hfit⟩

/-- The verified MAX4 `(6,3)` one-query theorem is an instance of the general
finite-compression criterion. -/
theorem max4_hasOnePointExtensionAt_6_3 :
    HasOnePointExtensionAt (Maximum 4) 6 3 := by
  simpa using max4_finitelyCompressibleAt_4_2.hasOnePointExtensionAt

#check @finitelyCompressibleAt_of_allInput
#check @FinitelyCompressibleAt.simultaneous_offSample_interpolation
#check @FinitelyCompressibleAt.exists_continuous_independent_family
#check @FinitelyCompressibleAt.exists_embedding_in_finiteSampleFiber
#check @FinitelyCompressibleAt.hasOnePointExtensionAt
#check @hasOnePointExtensionAt_of_smaller_exact_representation
#check @max4_finitelyCompressibleAt_4_2
#check @max4_hasOnePointExtensionAt_6_3

#print axioms finitelyCompressibleAt_of_allInput
#print axioms FinitelyCompressibleAt.simultaneous_offSample_interpolation
#print axioms FinitelyCompressibleAt.exists_continuous_independent_family
#print axioms FinitelyCompressibleAt.exists_embedding_in_finiteSampleFiber
#print axioms FinitelyCompressibleAt.hasOnePointExtensionAt
#print axioms hasOnePointExtensionAt_of_smaller_exact_representation
#print axioms max4_finitelyCompressibleAt_4_2
#print axioms max4_hasOnePointExtensionAt_6_3

end MaxCaterpillar.FiniteSampleFiber
