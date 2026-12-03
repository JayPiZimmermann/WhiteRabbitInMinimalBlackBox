import research.finite_sample_fibers_20261202.GateCellPolynomial
import research.finite_sample_fibers_20261202.PolynomialCellFiniteDetermination

/-!
# Actual-network bridge for exact polynomial-cell finite determination

This file indexes every physical parameter coordinate of the canonical
two-hidden-layer network, writes the frozen-gate evaluator as an
`MvPolynomial`, and applies Noetherian finite determination on one fixed
all-input gate cell.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
-- The standalone build has a cold typeclass cache; this declaration's final
-- set-extensionality simplification needs a larger synthesis budget there.
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge

open BigOperators
open GeneralEvaluation GateCellPolynomial
open MaxCaterpillar.Fiber.FiniteSample.PolynomialCell

variable {N h₁ h₂ : ℕ}

/-- The finite type of every physical weight and bias coordinate. -/
abbrev ParamCoord (N h₁ h₂ : ℕ) :=
  Sum (Fin h₁ × Fin N)
    (Sum (Fin h₁)
      (Sum (Fin h₂ × Fin h₁)
        (Sum (Fin h₂) (Sum (Fin h₂) (Fin 1)))))

def w1Index (j : Fin h₁) (i : Fin N) : ParamCoord N h₁ h₂ :=
  Sum.inl (j, i)

def b1Index (j : Fin h₁) : ParamCoord N h₁ h₂ :=
  Sum.inr (Sum.inl j)

def w2Index (q : Fin h₂) (j : Fin h₁) : ParamCoord N h₁ h₂ :=
  Sum.inr (Sum.inr (Sum.inl (q, j)))

def b2Index (q : Fin h₂) : ParamCoord N h₁ h₂ :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))

def w3Index (q : Fin h₂) : ParamCoord N h₁ h₂ :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q))))

def b3Index : ParamCoord N h₁ h₂ :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))))

/-- Reassemble the product parameter tuple from its named coordinates. -/
def paramsOfCoordinates (theta : ParamCoord N h₁ h₂ → ℝ) : Params N h₁ h₂ :=
  ⟨fun j i => theta (w1Index j i), fun j => theta (b1Index j),
    fun q j => theta (w2Index q j), fun q => theta (b2Index q),
    fun q => theta (w3Index q), theta b3Index⟩

/-- Read every named coordinate from the product parameter tuple. -/
def coordinatesOfParams (p : Params N h₁ h₂) : ParamCoord N h₁ h₂ → ℝ
  | Sum.inl ji => p.1 ji.1 ji.2
  | Sum.inr (Sum.inl j) => p.2.1 j
  | Sum.inr (Sum.inr (Sum.inl qj)) => p.2.2.1 qj.1 qj.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => p.2.2.2.1 q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))) => p.2.2.2.2.1 q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => p.2.2.2.2.2

@[simp] theorem paramsOfCoordinates_coordinatesOfParams (p : Params N h₁ h₂) :
    paramsOfCoordinates (coordinatesOfParams p) = p := by
  rcases p with ⟨a, b, c, d, e, f⟩
  rfl

@[simp] theorem coordinatesOfParams_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) :
    coordinatesOfParams (paramsOfCoordinates theta) = theta := by
  funext i
  rcases i with ji | j | qj | q | q | u
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have hu : u = (0 : Fin 1) := Fin.eq_zero u
    subst u
    rfl

/-- The named coordinates are exactly an identification of the repository's
physical product parameter space, not an enlarged auxiliary parameterization. -/
def paramsCoordinateEquiv :
    Params N h₁ h₂ ≃ (ParamCoord N h₁ h₂ → ℝ) where
  toFun := coordinatesOfParams
  invFun := paramsOfCoordinates
  left_inv := paramsOfCoordinates_coordinatesOfParams
  right_inv := coordinatesOfParams_paramsOfCoordinates

@[simp] theorem w1coord_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) (j : Fin h₁) (i : Fin N) :
    w1coord j i (paramsOfCoordinates theta) = theta (w1Index j i) := rfl

@[simp] theorem b1coord_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) (j : Fin h₁) :
    b1coord j (paramsOfCoordinates theta) = theta (b1Index j) := rfl

@[simp] theorem w2coord_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) (q : Fin h₂) (j : Fin h₁) :
    w2coord q j (paramsOfCoordinates theta) = theta (w2Index q j) := rfl

@[simp] theorem b2coord_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) (q : Fin h₂) :
    b2coord q (paramsOfCoordinates theta) = theta (b2Index q) := rfl

@[simp] theorem w3coord_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) (q : Fin h₂) :
    w3coord q (paramsOfCoordinates theta) = theta (w3Index q) := rfl

@[simp] theorem b3coord_paramsOfCoordinates
    (theta : ParamCoord N h₁ h₂ → ℝ) :
    b3coord (paramsOfCoordinates theta) = theta b3Index := rfl

/-- First-layer affine preactivation as a polynomial in physical parameters. -/
def rawFirstPolynomial (x : Point N) (j : Fin h₁) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  (∑ i, MvPolynomial.C (x i) * MvPolynomial.X (w1Index j i)) +
    MvPolynomial.X (b1Index j)

/-- First-layer output polynomial after freezing the gate at `base`. -/
def frozenFirstPolynomial (base : Params N h₁ h₂) (x : Point N) (j : Fin h₁) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  if 0 < rawFirst x j base then rawFirstPolynomial x j else 0

/-- Second-layer preactivation polynomial after freezing first-layer gates. -/
def frozenRawSecondPolynomial (base : Params N h₁ h₂) (x : Point N) (q : Fin h₂) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  (∑ j, MvPolynomial.X (w2Index q j) * frozenFirstPolynomial base x j) +
    MvPolynomial.X (b2Index q)

/-- Second-layer output polynomial after freezing both hidden-layer gates. -/
def frozenSecondPolynomial (base : Params N h₁ h₂) (x : Point N) (q : Fin h₂) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  if 0 < rawSecond x q base then frozenRawSecondPolynomial base x q else 0

/-- Full scalar-output frozen-gate realization polynomial. -/
def frozenEvalPolynomial (base : Params N h₁ h₂) (x : Point N) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  (∑ q, MvPolynomial.X (w3Index q) * frozenSecondPolynomial base x q) +
    MvPolynomial.X b3Index

@[simp] theorem polynomialValue_zero (theta : ParamCoord N h₁ h₂ → ℝ) :
    polynomialValue theta (0 : MvPolynomial (ParamCoord N h₁ h₂) ℝ) = 0 :=
  map_zero _

@[simp] theorem polynomialValue_add (theta : ParamCoord N h₁ h₂ → ℝ)
    (p q : MvPolynomial (ParamCoord N h₁ h₂) ℝ) :
    polynomialValue theta (p + q) = polynomialValue theta p + polynomialValue theta q :=
  map_add _ _ _

@[simp] theorem polynomialValue_mul (theta : ParamCoord N h₁ h₂ → ℝ)
    (p q : MvPolynomial (ParamCoord N h₁ h₂) ℝ) :
    polynomialValue theta (p * q) = polynomialValue theta p * polynomialValue theta q :=
  map_mul _ _ _

@[simp] theorem polynomialValue_C (theta : ParamCoord N h₁ h₂ → ℝ) (r : ℝ) :
    polynomialValue theta (MvPolynomial.C r) = r := by
  simp [polynomialValue]

@[simp] theorem polynomialValue_X (theta : ParamCoord N h₁ h₂ → ℝ)
    (i : ParamCoord N h₁ h₂) :
    polynomialValue theta (MvPolynomial.X i) = theta i := by
  simp [polynomialValue]

@[simp] theorem polynomialValue_fintype_sum {ι : Type*} [Fintype ι]
    (theta : ParamCoord N h₁ h₂ → ℝ)
    (f : ι → MvPolynomial (ParamCoord N h₁ h₂) ℝ) :
    polynomialValue theta (∑ i, f i) = ∑ i, polynomialValue theta (f i) := by
  exact map_sum (MvPolynomial.eval₂Hom (RingHom.id ℝ) theta) f Finset.univ

@[simp] theorem polynomialValue_rawFirstPolynomial
    (theta : ParamCoord N h₁ h₂ → ℝ) (x : Point N) (j : Fin h₁) :
    polynomialValue theta (rawFirstPolynomial (h₂ := h₂) x j) =
      rawFirst x j (paramsOfCoordinates theta) := by
  rw [rawFirst]
  simp only [w1coord_paramsOfCoordinates, b1coord_paramsOfCoordinates]
  simp [rawFirstPolynomial, mul_comm]

@[simp] theorem polynomialValue_frozenFirstPolynomial
    (base : Params N h₁ h₂) (theta : ParamCoord N h₁ h₂ → ℝ)
    (x : Point N) (j : Fin h₁) :
    polynomialValue theta (frozenFirstPolynomial base x j) =
      frozenFirst base x j (paramsOfCoordinates theta) := by
  unfold frozenFirstPolynomial frozenFirst
  split_ifs <;> simp

@[simp] theorem polynomialValue_frozenRawSecondPolynomial
    (base : Params N h₁ h₂) (theta : ParamCoord N h₁ h₂ → ℝ)
    (x : Point N) (q : Fin h₂) :
    polynomialValue theta (frozenRawSecondPolynomial base x q) =
      frozenRawSecond base x q (paramsOfCoordinates theta) := by
  rw [frozenRawSecond]
  simp only [w2coord_paramsOfCoordinates, b2coord_paramsOfCoordinates]
  simp [frozenRawSecondPolynomial]

@[simp] theorem polynomialValue_frozenSecondPolynomial
    (base : Params N h₁ h₂) (theta : ParamCoord N h₁ h₂ → ℝ)
    (x : Point N) (q : Fin h₂) :
    polynomialValue theta (frozenSecondPolynomial base x q) =
      frozenSecond base x q (paramsOfCoordinates theta) := by
  unfold frozenSecondPolynomial frozenSecond
  split_ifs <;> simp

/-- The explicit multivariate polynomial evaluates to the repository's
frozen-gate evaluator for every physical parameter tuple. -/
@[simp] theorem polynomialValue_frozenEvalPolynomial
    (base : Params N h₁ h₂) (theta : ParamCoord N h₁ h₂ → ℝ)
    (x : Point N) :
    polynomialValue theta (frozenEvalPolynomial base x) =
      frozenEval base x (paramsOfCoordinates theta) := by
  rw [frozenEval]
  simp only [w3coord_paramsOfCoordinates, b3coord_paramsOfCoordinates]
  simp [frozenEvalPolynomial]

/-- The cell on which every first- and second-hidden-layer gate, at every
input, agrees with the gate pattern of `base`. This all-input hypothesis is
substantially stronger than agreement on one finite observed batch. -/
def allInputGateCell (base : Params N h₁ h₂) :
    Set (ParamCoord N h₁ h₂ → ℝ) :=
  {theta |
    (∀ x j, 0 < rawFirst x j (paramsOfCoordinates theta) ↔
      0 < rawFirst x j base) ∧
    (∀ x q, 0 < rawSecond x q (paramsOfCoordinates theta) ↔
      0 < rawSecond x q base)}

/-- Actual canonical network realization in parameter-coordinate form. -/
def actualRealization (theta : ParamCoord N h₁ h₂ → ℝ)
    (x : Point N) (_ : Fin 1) : ℝ :=
  (ofParams (paramsOfCoordinates theta)).eval x

/-- The frozen polynomials represent actual evaluation everywhere on the
declared all-input gate cell. -/
theorem isPolynomialRealizationOn_allInputGateCell
    (base : Params N h₁ h₂) :
    IsPolynomialRealizationOn (allInputGateCell base)
      (actualRealization (N := N) (h₁ := h₁) (h₂ := h₂))
      (fun x (_ : Fin 1) => frozenEvalPolynomial base x) := by
  intro theta htheta x y
  have hgates : SameObservedGates base (fun _ : Fin 1 => x)
      (paramsOfCoordinates theta) := by
    exact ⟨fun _ j => htheta.1 x j, fun _ q => htheta.2 x q⟩
  have hbatch :=
    batchEvaluation_eq_frozenBatchEvaluation_of_sameObservedGates hgates
  have hx := congrFun hbatch (0 : Fin 1)
  change (ofParams (paramsOfCoordinates theta)).eval x =
    frozenEval base x (paramsOfCoordinates theta) at hx
  rw [actualRealization, hx, polynomialValue_frozenEvalPolynomial]

/-- Exact nonlinear finite determination for the canonical two-hidden-layer
network inside one fixed all-input gate cell, uniformly for all dimensions and
hidden widths. -/
theorem exists_finset_actual_finiteFiberOnCell_eq_allInputFiberOnCell
    (base : Params N h₁ h₂) (target : Point N → ℝ) :
    ∃ batch : Finset (Point N),
      FiniteExactFiberOnCell (allInputGateCell base)
          (actualRealization (N := N) (h₁ := h₁) (h₂ := h₂))
          (fun x (_ : Fin 1) => target x) batch =
        ExactFiberOnCell (allInputGateCell base)
          (actualRealization (N := N) (h₁ := h₁) (h₂ := h₂))
          (fun x (_ : Fin 1) => target x) := by
  obtain ⟨batch, hbatch⟩ := exists_finset_polynomialValue_eq_target_iff
    (X := Point N) (R := ℝ) (Sigma := ParamCoord N h₁ h₂) (Y := Fin 1)
    (fun x (_ : Fin 1) => frozenEvalPolynomial base x)
    (fun x (_ : Fin 1) => target x)
  refine ⟨batch, Set.ext fun theta => ?_⟩
  simp only [FiniteExactFiberOnCell, ExactFiberOnCell, Set.mem_setOf_eq]
  constructor
  · rintro ⟨htheta, hfinite⟩
    refine ⟨htheta, fun x y => ?_⟩
    rw [isPolynomialRealizationOn_allInputGateCell base theta htheta x y]
    have hselected : ∀ z ∈ batch, ∀ _w : Fin 1,
        polynomialValue theta (frozenEvalPolynomial base z) = target z := by
      intro z hz _
      rw [← isPolynomialRealizationOn_allInputGateCell base theta htheta z (0 : Fin 1)]
      exact hfinite z hz (0 : Fin 1)
    exact (hbatch theta).mp hselected x y
  · rintro ⟨htheta, hall⟩
    exact ⟨htheta, fun x _ y => hall x y⟩

/-- Full biased Max4 `(6,3)` specialization with the repository's MAX target. -/
theorem max4_6_3_exists_finset_finiteFiberOnCell_eq_allInputFiberOnCell
    (base : Params 4 6 3) :
    ∃ batch : Finset (Point 4),
      FiniteExactFiberOnCell (allInputGateCell base)
          (actualRealization (N := 4) (h₁ := 6) (h₂ := 3))
          (fun x (_ : Fin 1) => Maximum 4 x) batch =
        ExactFiberOnCell (allInputGateCell base)
          (actualRealization (N := 4) (h₁ := 6) (h₂ := 3))
          (fun x (_ : Fin 1) => Maximum 4 x) :=
  exists_finset_actual_finiteFiberOnCell_eq_allInputFiberOnCell base (Maximum 4)

/-! ## Canonical physical-parameter statement -/

/-- The same all-input gate cell, stated directly in the repository's
canonical physical product parameter space. -/
def actualAllInputGateCell (base : Params N h₁ h₂) : Set (Params N h₁ h₂) :=
  {p |
    (∀ x j, 0 < rawFirst x j p ↔ 0 < rawFirst x j base) ∧
    (∀ x q, 0 < rawSecond x q p ↔ 0 < rawSecond x q base)}

/-- The canonical actual all-input target fiber inside one all-input gate
cell. -/
def actualExactFiberInGateCell (base : Params N h₁ h₂)
    (target : Point N → ℝ) : Set (Params N h₁ h₂) :=
  {p | p ∈ actualAllInputGateCell base ∧
    ∀ x, (ofParams p).eval x = target x}

/-- The canonical actual finite-batch target fiber inside one all-input gate
cell. -/
def actualFiniteFiberInGateCell (base : Params N h₁ h₂)
    (target : Point N → ℝ) (batch : Finset (Point N)) :
    Set (Params N h₁ h₂) :=
  {p | p ∈ actualAllInputGateCell base ∧
    ∀ x ∈ batch, (ofParams p).eval x = target x}

/-- Paper-facing form: for the actual canonical network parameter space, one
finite input batch cuts out exactly the all-input target fiber inside the
fixed all-input gate cell. -/
theorem exists_finset_actualParameterFiberInGateCell_eq_allInputFiber
    (base : Params N h₁ h₂) (target : Point N → ℝ) :
    ∃ batch : Finset (Point N),
      actualFiniteFiberInGateCell base target batch =
        actualExactFiberInGateCell base target := by
  obtain ⟨batch, hbatch⟩ :=
    exists_finset_actual_finiteFiberOnCell_eq_allInputFiberOnCell base target
  refine ⟨batch, Set.ext fun p => ?_⟩
  have hp := congrArg
    (fun s : Set (ParamCoord N h₁ h₂ → ℝ) => coordinatesOfParams p ∈ s) hbatch
  simpa [FiniteExactFiberOnCell, ExactFiberOnCell, actualRealization,
    allInputGateCell, actualFiniteFiberInGateCell, actualExactFiberInGateCell,
    actualAllInputGateCell] using hp

/-- Canonical physical-parameter Max4 `(6,3)`/MAX4 specialization. -/
theorem max4_6_3_exists_finset_actualParameterFiberInGateCell_eq_allInputFiber
    (base : Params 4 6 3) :
    ∃ batch : Finset (Point 4),
      actualFiniteFiberInGateCell base (Maximum 4) batch =
        actualExactFiberInGateCell base (Maximum 4) :=
  exists_finset_actualParameterFiberInGateCell_eq_allInputFiber base (Maximum 4)

end MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge

#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.paramsCoordinateEquiv
#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.polynomialValue_frozenEvalPolynomial
#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.isPolynomialRealizationOn_allInputGateCell
#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.exists_finset_actual_finiteFiberOnCell_eq_allInputFiberOnCell
#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.max4_6_3_exists_finset_finiteFiberOnCell_eq_allInputFiberOnCell
#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.exists_finset_actualParameterFiberInGateCell_eq_allInputFiber
#check @MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.max4_6_3_exists_finset_actualParameterFiberInGateCell_eq_allInputFiber

#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.paramsCoordinateEquiv
#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.polynomialValue_frozenEvalPolynomial
#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.isPolynomialRealizationOn_allInputGateCell
#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.exists_finset_actual_finiteFiberOnCell_eq_allInputFiberOnCell
#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.max4_6_3_exists_finset_finiteFiberOnCell_eq_allInputFiberOnCell
#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.exists_finset_actualParameterFiberInGateCell_eq_allInputFiber
#print axioms MaxCaterpillar.FiniteSampleFiber.ActualPolynomialCellBridge.max4_6_3_exists_finset_actualParameterFiberInGateCell_eq_allInputFiber
