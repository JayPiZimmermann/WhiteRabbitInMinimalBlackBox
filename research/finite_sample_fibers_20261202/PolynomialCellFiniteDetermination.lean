import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian
import Mathlib.Data.MvPolynomial.Basic
import Mathlib.Data.Real.Basic

/-!
# Exact finite determination on a polynomial gate cell

Noetherianity gives an exact nonlinear finite-determination theorem for
polynomial constraints in finitely many parameters. A finite subfamily
generates the same ideal as an arbitrary family, so it has the same common
zero set under every ring-valued evaluation.

The final theorem packages the application to a realization whose restriction
to a fixed parameter cell is represented by multivariate polynomials. This is
an exact statement about function equality on that cell, not a statement
deduced from stabilization of derivatives.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Fiber.FiniteSample.PolynomialCell

variable {A X : Type*} [CommRing A] [IsNoetherianRing A]

/-- In a Noetherian commutative ring, an arbitrary family of constraints has
a finite subfamily generating exactly the same ideal. -/
theorem exists_finset_ideal_span_range_eq
    (constraint : X → A) :
    ∃ batch : Finset X,
      Ideal.span (Set.range constraint) =
        Ideal.span (constraint '' (batch : Set X)) := by
  classical
  let I : Ideal A := Ideal.span (Set.range constraint)
  have hfg : I.FG := IsNoetherian.noetherian I
  have hcompact : CompleteLattice.IsCompactElement I :=
    (Submodule.fg_iff_compact I).1 hfg
  have hle : I ≤ ⨆ x, Ideal.span ({constraint x} : Set A) := by
    rw [Ideal.span_le]
    intro f hf
    rcases hf with ⟨x, rfl⟩
    exact (le_iSup (fun x => Ideal.span ({constraint x} : Set A)) x)
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨batch, hbatch⟩ :=
    hcompact.exists_finset_of_le_iSup (Ideal A)
      (fun x => Ideal.span ({constraint x} : Set A)) hle
  refine ⟨batch, le_antisymm ?_ ?_⟩
  · refine hbatch.trans (iSup_le fun x => iSup_le fun hx => ?_)
    rw [Ideal.span_le]
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact Ideal.subset_span ⟨x, hx, rfl⟩
  · apply Ideal.span_mono
    rintro f ⟨x, _, rfl⟩
    exact Set.mem_range_self x

/-- The finite ideal-generating subfamily has the same common zero set under
every homomorphism out of the Noetherian ring. The chosen batch is independent
of the target ring and homomorphism. -/
theorem exists_finset_forall_ringHom_apply_eq_zero_iff
    (constraint : X → A) :
    ∃ batch : Finset X, ∀ {B : Type*} [CommRing B] (evaluation : A →+* B),
      (∀ x ∈ batch, evaluation (constraint x) = 0) ↔
        ∀ x, evaluation (constraint x) = 0 := by
  classical
  obtain ⟨batch, hspan⟩ := exists_finset_ideal_span_range_eq constraint
  refine ⟨batch, fun evaluation => ?_⟩
  constructor
  · intro hbatch x
    have hx : constraint x ∈ Ideal.span (Set.range constraint) :=
      Ideal.subset_span (Set.mem_range_self x)
    rw [hspan] at hx
    have hle : Ideal.span (constraint '' (batch : Set X)) ≤
        RingHom.ker evaluation := by
      rw [Ideal.span_le]
      rintro f ⟨y, hy, rfl⟩
      exact (RingHom.mem_ker evaluation).2 (hbatch y hy)
    exact (RingHom.mem_ker evaluation).1 (hle hx)
  · intro hall x _
    exact hall x

section Polynomial

variable {R Sigma Y : Type*} [CommRing R] [IsNoetherianRing R] [Finite Sigma]

/-- Evaluation of a multivariate polynomial at a parameter point. -/
def polynomialValue (theta : Sigma → R) (p : MvPolynomial Sigma R) : R :=
  MvPolynomial.eval₂Hom (RingHom.id R) theta p

/-- On `cell`, the realization is represented coordinatewise by the declared
family of multivariate polynomials. -/
def IsPolynomialRealizationOn
    (cell : Set (Sigma → R))
    (realization : (Sigma → R) → X → Y → R)
    (polynomial : X → Y → MvPolynomial Sigma R) : Prop :=
  ∀ theta ∈ cell, ∀ x y,
    realization theta x y = polynomialValue theta (polynomial x y)

/-- A parameter belongs to the exact all-input fiber on a fixed cell. -/
def ExactFiberOnCell
    (cell : Set (Sigma → R))
    (realization : (Sigma → R) → X → Y → R)
    (target : X → Y → R) : Set (Sigma → R) :=
  {theta | theta ∈ cell ∧ ∀ x y, realization theta x y = target x y}

/-- The exact fiber using only the inputs in `batch`, still requiring every
output coordinate at each selected input. -/
def FiniteExactFiberOnCell
    (cell : Set (Sigma → R))
    (realization : (Sigma → R) → X → Y → R)
    (target : X → Y → R)
    (batch : Finset X) : Set (Sigma → R) :=
  {theta | theta ∈ cell ∧ ∀ x ∈ batch, ∀ y,
    realization theta x y = target x y}

/-- An arbitrary family of vector-valued polynomial evaluation constraints is
exactly determined by finitely many input indices. Output coordinates need
not be finite: Noetherianity first selects finitely many input-coordinate
pairs, and the returned input batch imposes all coordinates at those inputs. -/
theorem exists_finset_polynomialValue_eq_target_iff
    (polynomial : X → Y → MvPolynomial Sigma R)
    (target : X → Y → R) :
    ∃ batch : Finset X, ∀ theta : Sigma → R,
      (∀ x ∈ batch, ∀ y,
          polynomialValue theta (polynomial x y) = target x y) ↔
        ∀ x y, polynomialValue theta (polynomial x y) = target x y := by
  classical
  let constraint : X × Y → MvPolynomial Sigma R :=
    fun xy => polynomial xy.1 xy.2 - MvPolynomial.C (target xy.1 xy.2)
  obtain ⟨pairs, hpairs⟩ :=
    exists_finset_forall_ringHom_apply_eq_zero_iff constraint
  let batch : Finset X := pairs.image Prod.fst
  refine ⟨batch, fun theta => ?_⟩
  have heval := hpairs (MvPolynomial.eval₂Hom (RingHom.id R) theta)
  constructor
  · intro hbatch x y
    have hselected : ∀ xy ∈ pairs,
        MvPolynomial.eval₂Hom (RingHom.id R) theta (constraint xy) = 0 := by
      intro xy hxy
      have hx : xy.1 ∈ batch := Finset.mem_image.mpr ⟨xy, hxy, rfl⟩
      have h := hbatch xy.1 hx xy.2
      simpa [constraint, polynomialValue] using sub_eq_zero.mpr h
    have hall := heval.mp hselected (x, y)
    have hzero : polynomialValue theta (polynomial x y) - target x y = 0 := by
      simpa [constraint, polynomialValue] using hall
    exact sub_eq_zero.mp hzero
  · intro hall x _ y
    exact hall x y

/-- Exact nonlinear finite determination on a fixed polynomial gate cell.
If the realization has the declared polynomial formula throughout `cell`,
then one finite input batch cuts out exactly the all-input fiber inside that
cell. -/
theorem exists_finset_finiteExactFiberOnCell_eq_exactFiberOnCell
    (cell : Set (Sigma → R))
    (realization : (Sigma → R) → X → Y → R)
    (polynomial : X → Y → MvPolynomial Sigma R)
    (target : X → Y → R)
    (hpolynomial : IsPolynomialRealizationOn cell realization polynomial) :
    ∃ batch : Finset X,
      FiniteExactFiberOnCell cell realization target batch =
        ExactFiberOnCell cell realization target := by
  obtain ⟨batch, hbatch⟩ :=
    exists_finset_polynomialValue_eq_target_iff polynomial target
  refine ⟨batch, Set.ext fun theta => ?_⟩
  simp only [FiniteExactFiberOnCell, ExactFiberOnCell, Set.mem_setOf_eq]
  constructor
  · rintro ⟨htheta, hfinite⟩
    refine ⟨htheta, fun x y => ?_⟩
    rw [hpolynomial theta htheta x y]
    apply (hbatch theta).mp
    intro z hz w
    rw [← hpolynomial theta htheta z w]
    exact hfinite z hz w
  · rintro ⟨htheta, hall⟩
    exact ⟨htheta, fun x _ y => hall x y⟩

end Polynomial

end MaxCaterpillar.Fiber.FiniteSample.PolynomialCell

#check @MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_ideal_span_range_eq
#check @MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_forall_ringHom_apply_eq_zero_iff
#check @MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_polynomialValue_eq_target_iff
#check @MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_finiteExactFiberOnCell_eq_exactFiberOnCell

#print axioms MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_ideal_span_range_eq
#print axioms MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_forall_ringHom_apply_eq_zero_iff
#print axioms MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_polynomialValue_eq_target_iff
#print axioms MaxCaterpillar.Fiber.FiniteSample.PolynomialCell.exists_finset_finiteExactFiberOnCell_eq_exactFiberOnCell
