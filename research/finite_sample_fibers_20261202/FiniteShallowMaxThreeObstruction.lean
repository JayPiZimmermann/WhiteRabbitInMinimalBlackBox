import research.finite_sample_fibers_20261202.FiniteShallowMaxObstructionClosure
import research.finite_sample_fibers_20261202.FiniteShallowHyperplaneCompactness
import research.finite_sample_fibers_20261202.FiniteShallowCompactificationAffineLimit
import research.finite_sample_fibers_20261202.FiniteShallowTwoScaleOddKernel
import research.finite_sample_fibers_20261202.FiniteShallowGenericConeBasis
import research.finite_sample_fibers_20261202.FiniteShallowCompactificationRegime
import Mathlib.Tactic

/-!
# A finite MAX3 obstruction for every fixed shallow width

The proof compactifies the finite family of incoming affine gate forms, then
uses two sufficiently small radii.  Gates whose limiting bias is nonzero are
simultaneously active or inactive at both signs and both radii; gates whose
limiting bias is zero cross at both radii.  Subtracting the two odd secants
cancels every hidden bias and leaves one linear form.  A generic finite frame
avoiding the finitely many central limiting walls contradicts the odd part of
MAX3.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Metric Set Topology
open Frontier

variable {h : ℕ}

theorem normalizedCentralInput_ne_zero
    (p : NormalizedAffineGateForm 3) (hβ : p.1.2 = 0) :
    p.1.1 ≠ 0 := by
  intro hu
  have hp : p.1 = (0 : AffineGateForm 3) := Prod.ext hu hβ
  have hsphere := p.2
  rw [hp] at hsphere
  norm_num [Metric.mem_sphere] at hsphere

/-- The normalized shallow formula is semantically identical to the original
network, including neurons with zero incoming affine form. -/
theorem ShallowNetwork.eval_eq_normalizedShallowEval
    (net : ShallowNetwork 3 h) (x : Point 3) :
    net.eval x = normalizedShallowEval
      (fun j => (net.normalizedAffineGateFamily j).1.1)
      (fun j => (net.normalizedAffineGateFamily j).1.2)
      net.normalizedOutputCoefficient net.c x := by
  simp only [ShallowNetwork.eval, normalizedShallowEval]
  apply congrArg (fun z : ℝ => z + net.c)
  apply Finset.sum_congr rfl
  intro j _
  exact net.mul_relu_raw_eq_normalized j x

/-- A net selected to fit each finite sample is eventually exact at every
fixed input, and this remains true after refining the finite-set filter. -/
theorem eventually_selectedNet_fits_point
    (net : Finset (Point 3) → ShallowNetwork 3 h)
    (hfit : ∀ sample, ∀ x ∈ sample,
      (net sample).eval x = Maximum 3 x)
    (l : Filter (Finset (Point 3))) (hl : l ≤ atTop) (x : Point 3) :
    ∀ᶠ sample in l, (net sample).eval x = Maximum 3 x := by
  apply Filter.Eventually.filter_mono hl
  filter_upwards [eventually_ge_atTop ({x} : Finset (Point 3))] with sample hs
  exact hfit sample x (hs (Finset.mem_singleton_self x))

/-- Compactness of the normalized incoming affine forms, in the precise
filter form needed by the finite-sample net. -/
theorem exists_normalizedGate_limit_refinement
    (net : Finset (Point 3) → ShallowNetwork 3 h) :
    ∃ limit : NormalizedAffineGateFamily 3 h,
      ∃ l : Filter (Finset (Point 3)),
        NeBot l ∧ l ≤ atTop ∧
          Tendsto (fun sample => (net sample).normalizedAffineGateFamily)
            l (nhds limit) := by
  obtain ⟨limit, _, l, hl, hle, htendsto⟩ :=
    exists_compact_convergent_refinement
      (l := (atTop : Filter (Finset (Point 3))))
      (Set.univ : Set (NormalizedAffineGateFamily 3 h)) isCompact_univ
      (fun sample => (net sample).normalizedAffineGateFamily)
      (eventually_of_forall fun _ => Set.mem_univ _)
  exact ⟨limit, l, hl, hle, htendsto⟩

/-- Exact fitting at one direction and the two symmetric scales, rewritten in
the normalized incoming coordinates used by the two-scale kernel. -/
theorem eventually_selectedNet_normalized_fits_twoScales
    (net : Finset (Point 3) → ShallowNetwork 3 h)
    (hfit : ∀ sample, ∀ x ∈ sample,
      (net sample).eval x = Maximum 3 x)
    (l : Filter (Finset (Point 3))) (hl : l ≤ atTop)
    (v : Point 3) (ε₁ ε₂ : ℝ) :
    ∀ᶠ sample in l,
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c (ε₁ • v) =
          Maximum 3 (ε₁ • v) ∧
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c ((-ε₁) • v) =
          Maximum 3 ((-ε₁) • v) ∧
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c (ε₂ • v) =
          Maximum 3 (ε₂ • v) ∧
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c ((-ε₂) • v) =
          Maximum 3 ((-ε₂) • v) := by
  have h1p := eventually_selectedNet_fits_point net hfit l hl (ε₁ • v)
  have h1m := eventually_selectedNet_fits_point net hfit l hl ((-ε₁) • v)
  have h2p := eventually_selectedNet_fits_point net hfit l hl (ε₂ • v)
  have h2m := eventually_selectedNet_fits_point net hfit l hl ((-ε₂) • v)
  filter_upwards [h1p, h1m, h2p, h2m] with sample hs1p hs1m hs2p hs2m
  rw [ShallowNetwork.eval_eq_normalizedShallowEval] at hs1p hs1m hs2p hs2m
  exact ⟨hs1p, hs1m, hs2p, hs2m⟩

/-- For every fixed width, one finite MAX3-labelled sample defeats every
ordinary biased shallow ReLU network of that width.  The witness may depend
on the width. -/
theorem exists_finite_maxThree_shallow_obstruction (h : ℕ) :
    ∃ sample : Finset (Point 3),
      ∀ net : ShallowNetwork 3 h,
        ¬ ∀ x ∈ sample, net.eval x = Maximum 3 x := by
  classical
  by_contra hnone
  push_neg at hnone
  let net : Finset (Point 3) → ShallowNetwork 3 h :=
    fun sample => Classical.choose (hnone sample)
  have hfit : ∀ sample, ∀ x ∈ sample,
      (net sample).eval x = Maximum 3 x := by
    intro sample
    exact Classical.choose_spec (hnone sample)
  obtain ⟨limit, l, hlNe, hlTop, hforms⟩ :=
    exists_normalizedGate_limit_refinement net
  let Central := {j : Fin h // (limit j).1.2 = 0}
  let centralInput : Central → Point 3 := fun j => (limit j.1).1.1
  have hcentralInput : ∀ j, centralInput j ≠ 0 := by
    intro j
    exact normalizedCentralInput_ne_zero (limit j.1) j.2
  obtain ⟨B, havoidBasis, havoidTest, hgap⟩ :=
    exists_generic_maxThree_odd_frame centralInput hcentralInput
  let test : Point 3 := maxThreeFrameSum B
  let V : Finset (Point 3) := insert test (Finset.univ.image B)
  have hgeneric : ∀ j, (limit j).1.2 = 0 →
      ∀ v ∈ V, lin (limit j).1.1 v ≠ 0 := by
    intro j hj v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact havoidTest ⟨j, hj⟩
    · rw [Finset.mem_image] at hv
      obtain ⟨i, -, rfl⟩ := hv
      exact havoidBasis ⟨j, hj⟩ i
  obtain ⟨ε₁, ε₂, k, hε₁, hεlt, hlimitRegime⟩ :=
    exists_uniform_twoScaleGateRegime
      (fun j => (limit j).1.1) (fun j => (limit j).1.2) V hgeneric
  have hformsVal : Tendsto
      (fun sample j => ((net sample).normalizedAffineGateFamily j).1)
      l (nhds (fun j => (limit j).1)) := by
    exact ((continuous_pi fun j =>
      continuous_subtype_val.comp (continuous_apply j)).tendsto limit).comp hforms
  have eregime : ∀ᶠ sample in l, ∀ v ∈ V, ∀ j,
      TwoScaleGateRegime
        ((net sample).normalizedAffineGateFamily j).1.1
        ((net sample).normalizedAffineGateFamily j).1.2
        ε₁ ε₂ v (k j) :=
    eventually_uniform_twoScaleGateRegime
      (fun sample j => ((net sample).normalizedAffineGateFamily j).1)
      (fun j => (limit j).1) hformsVal V ε₁ ε₂ k hlimitRegime
  have ebasisFit : ∀ᶠ sample in l, ∀ i,
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c (ε₁ • B i) =
            Maximum 3 (ε₁ • B i) ∧
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c ((-ε₁) • B i) =
            Maximum 3 ((-ε₁) • B i) ∧
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c (ε₂ • B i) =
            Maximum 3 (ε₂ • B i) ∧
      normalizedShallowEval
          (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
          (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
          (net sample).normalizedOutputCoefficient (net sample).c ((-ε₂) • B i) =
            Maximum 3 ((-ε₂) • B i) := by
    apply Filter.eventually_all.mpr
    intro i
    exact eventually_selectedNet_normalized_fits_twoScales
      net hfit l hlTop (B i) ε₁ ε₂
  have etestFit := eventually_selectedNet_normalized_fits_twoScales
    net hfit l hlTop test ε₁ ε₂
  letI : NeBot l := hlNe
  obtain ⟨sample, hsampleRegime, hsampleBasisFit, hsampleTestFit⟩ :=
    (eregime.and (ebasisFit.and etestFit)).exists
  have hregBasis : ∀ i j,
      TwoScaleGateRegime
        ((net sample).normalizedAffineGateFamily j).1.1
        ((net sample).normalizedAffineGateFamily j).1.2
        ε₁ ε₂ (B i) (k j) := by
    intro i j
    exact hsampleRegime (B i)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) j
  have hregTest : ∀ j,
      TwoScaleGateRegime
        ((net sample).normalizedAffineGateFamily j).1.1
        ((net sample).normalizedAffineGateFamily j).1.2
        ε₁ ε₂ test (k j) := by
    intro j
    exact hsampleRegime test (Finset.mem_insert_self _ _) j
  apply no_twoScale_shallow_maxThree_on_basis_and_test
    (fun j => ((net sample).normalizedAffineGateFamily j).1.1)
    (fun j => ((net sample).normalizedAffineGateFamily j).1.2)
    (net sample).normalizedOutputCoefficient k (net sample).c ε₁ ε₂
    B (fun _ => 1) test hε₁ (lt_trans hε₁ hεlt)
      (ne_of_gt hεlt) ?_ ?_ hregBasis hregTest
      hsampleBasisFit hsampleTestFit
  · simp [test, maxThreeFrameSum]
  · simpa [test, maxThreeOddSlope, maxThreeOddPart] using hgap

#check @ShallowNetwork.eval_eq_normalizedShallowEval
#check @eventually_selectedNet_fits_point
#check @normalizedCentralInput_ne_zero
#check @exists_normalizedGate_limit_refinement
#check @eventually_selectedNet_normalized_fits_twoScales
#check @exists_finite_maxThree_shallow_obstruction

#print axioms ShallowNetwork.eval_eq_normalizedShallowEval
#print axioms eventually_selectedNet_fits_point
#print axioms normalizedCentralInput_ne_zero
#print axioms exists_normalizedGate_limit_refinement
#print axioms eventually_selectedNet_normalized_fits_twoScales
#print axioms exists_finite_maxThree_shallow_obstruction

end MaxCaterpillar.FiniteSampleFiber
