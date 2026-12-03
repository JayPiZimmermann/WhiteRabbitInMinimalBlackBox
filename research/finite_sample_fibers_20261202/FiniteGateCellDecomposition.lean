import research.finite_sample_fibers_20261202.ActualPolynomialCellBridge

/-!
# Finite observed-gate decomposition of an actual batch fiber

For every finite batch, the actual canonical two-hidden-layer ReLU evaluation
fiber is a finite union over observed Boolean gate patterns. Each piece is
described entirely by explicit multivariate-polynomial output equalities and
strict/non-strict polynomial sign conditions. The nonpositive branch includes
zero preactivations, so gate walls are covered exactly.

This is a finite-sample decomposition. Its gate patterns concern only the
declared batch, not the whole input domain, and no constant-rank or manifold
claim is made.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.FiniteGateCellDecomposition

open BigOperators
open GeneralEvaluation
open ActualPolynomialCellBridge
open MaxCaterpillar.Fiber.FiniteSample.PolynomialCell

variable {N h₁ h₂ k : ℕ}

/-- Observed first- and second-hidden-layer activation choices on a `k`-point
batch. This type is finite for every finite architecture and batch. -/
abbrev ObservedGatePattern (k h₁ h₂ : ℕ) :=
  (Fin k → Fin h₁ → Bool) × (Fin k → Fin h₂ → Bool)

/-- First-hidden-layer polynomial after selecting an observed gate pattern. -/
def maskedFirstPolynomial (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (j : Fin h₁) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  if mask.1 s j = true then rawFirstPolynomial (h₂ := h₂) (inputs s) j else 0

/-- Second-hidden-layer preactivation polynomial after selecting first-layer
observed gates. -/
def maskedRawSecondPolynomial (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (q : Fin h₂) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  (∑ j, MvPolynomial.X (w2Index q j) *
    maskedFirstPolynomial mask inputs s j) + MvPolynomial.X (b2Index q)

/-- Second-hidden-layer polynomial after selecting both observed gate layers. -/
def maskedSecondPolynomial (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (q : Fin h₂) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  if mask.2 s q = true then maskedRawSecondPolynomial mask inputs s q else 0

/-- Full scalar output polynomial on one observed gate pattern. -/
def maskedEvalPolynomial (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) :
    MvPolynomial (ParamCoord N h₁ h₂) ℝ :=
  (∑ q, MvPolynomial.X (w3Index q) *
    maskedSecondPolynomial mask inputs s q) + MvPolynomial.X b3Index

/-- Arithmetic first-hidden-layer value selected by the pattern. -/
def maskedFirst (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (j : Fin h₁)
    (p : Params N h₁ h₂) : ℝ :=
  if mask.1 s j = true then rawFirst (inputs s) j p else 0

/-- Arithmetic second-hidden-layer preactivation selected by first-layer
pattern. -/
def maskedRawSecond (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (q : Fin h₂)
    (p : Params N h₁ h₂) : ℝ :=
  (∑ j, w2coord q j p * maskedFirst mask inputs s j p) + b2coord q p

/-- Arithmetic second-hidden-layer value selected by both pattern layers. -/
def maskedSecond (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (q : Fin h₂)
    (p : Params N h₁ h₂) : ℝ :=
  if mask.2 s q = true then maskedRawSecond mask inputs s q p else 0

/-- Arithmetic output selected by the observed pattern. -/
def maskedEval (mask : ObservedGatePattern k h₁ h₂)
    (inputs : Fin k → Point N) (s : Fin k) (p : Params N h₁ h₂) : ℝ :=
  (∑ q, w3coord q p * maskedSecond mask inputs s q p) + b3coord p

@[simp] theorem polynomialValue_maskedFirstPolynomial
    (mask : ObservedGatePattern k h₁ h₂) (inputs : Fin k → Point N)
    (theta : ParamCoord N h₁ h₂ → ℝ) (s : Fin k) (j : Fin h₁) :
    polynomialValue theta (maskedFirstPolynomial mask inputs s j) =
      maskedFirst mask inputs s j (paramsOfCoordinates theta) := by
  unfold maskedFirstPolynomial maskedFirst
  split_ifs <;> simp

@[simp] theorem polynomialValue_maskedRawSecondPolynomial
    (mask : ObservedGatePattern k h₁ h₂) (inputs : Fin k → Point N)
    (theta : ParamCoord N h₁ h₂ → ℝ) (s : Fin k) (q : Fin h₂) :
    polynomialValue theta (maskedRawSecondPolynomial mask inputs s q) =
      maskedRawSecond mask inputs s q (paramsOfCoordinates theta) := by
  rw [maskedRawSecond]
  simp only [w2coord_paramsOfCoordinates, b2coord_paramsOfCoordinates]
  simp [maskedRawSecondPolynomial]

@[simp] theorem polynomialValue_maskedSecondPolynomial
    (mask : ObservedGatePattern k h₁ h₂) (inputs : Fin k → Point N)
    (theta : ParamCoord N h₁ h₂ → ℝ) (s : Fin k) (q : Fin h₂) :
    polynomialValue theta (maskedSecondPolynomial mask inputs s q) =
      maskedSecond mask inputs s q (paramsOfCoordinates theta) := by
  unfold maskedSecondPolynomial maskedSecond
  split_ifs <;> simp

@[simp] theorem polynomialValue_maskedEvalPolynomial
    (mask : ObservedGatePattern k h₁ h₂) (inputs : Fin k → Point N)
    (theta : ParamCoord N h₁ h₂ → ℝ) (s : Fin k) :
    polynomialValue theta (maskedEvalPolynomial mask inputs s) =
      maskedEval mask inputs s (paramsOfCoordinates theta) := by
  rw [maskedEval]
  simp only [w3coord_paramsOfCoordinates, b3coord_paramsOfCoordinates]
  simp [maskedEvalPolynomial]

/-- Polynomial sign conditions defining the closed/open observed gate piece.
`false` means nonpositive, so zero gate walls belong to the inactive piece. -/
def SatisfiesPolynomialGatePattern
    (mask : ObservedGatePattern k h₁ h₂) (inputs : Fin k → Point N)
    (p : Params N h₁ h₂) : Prop :=
  (∀ s j, mask.1 s j = true ↔
    0 < polynomialValue (coordinatesOfParams p)
      (rawFirstPolynomial (h₂ := h₂) (inputs s) j)) ∧
  (∀ s q, mask.2 s q = true ↔
    0 < polynomialValue (coordinatesOfParams p)
      (maskedRawSecondPolynomial mask inputs s q))

/-- One polynomial/sign piece of an exact finite-sample fiber. -/
def PolynomialGateFiberPiece
    (mask : ObservedGatePattern k h₁ h₂) (inputs : Fin k → Point N)
    (label : Fin k → ℝ) : Set (Params N h₁ h₂) :=
  {p | SatisfiesPolynomialGatePattern mask inputs p ∧
    ∀ s, polynomialValue (coordinatesOfParams p)
      (maskedEvalPolynomial mask inputs s) = label s}

/-- The actual canonical parameter fiber on the indexed finite batch. -/
def ActualBatchFiber (inputs : Fin k → Point N) (label : Fin k → ℝ) :
    Set (Params N h₁ h₂) :=
  {p | ∀ s, (ofParams p).eval (inputs s) = label s}

private theorem maskedFirst_eq_relu_of_pattern
    {mask : ObservedGatePattern k h₁ h₂} {inputs : Fin k → Point N}
    {p : Params N h₁ h₂} (hpattern : SatisfiesPolynomialGatePattern mask inputs p)
    (s : Fin k) (j : Fin h₁) :
    maskedFirst mask inputs s j p = relu (rawFirst (inputs s) j p) := by
  have hfirst := hpattern.1 s j
  rw [polynomialValue_rawFirstPolynomial, paramsOfCoordinates_coordinatesOfParams] at hfirst
  by_cases hactive : mask.1 s j = true
  · rw [maskedFirst, if_pos hactive, Frontier.relu_of_nonneg (hfirst.mp hactive).le]
  · have hnotpos : ¬ 0 < rawFirst (inputs s) j p := fun hp =>
      hactive (hfirst.mpr hp)
    rw [maskedFirst, if_neg hactive, Frontier.relu_of_nonpos (le_of_not_gt hnotpos)]

private theorem maskedRawSecond_eq_rawSecond_of_pattern
    {mask : ObservedGatePattern k h₁ h₂} {inputs : Fin k → Point N}
    {p : Params N h₁ h₂} (hpattern : SatisfiesPolynomialGatePattern mask inputs p)
    (s : Fin k) (q : Fin h₂) :
    maskedRawSecond mask inputs s q p = rawSecond (inputs s) q p := by
  unfold maskedRawSecond rawSecond
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [maskedFirst_eq_relu_of_pattern hpattern s j]

private theorem maskedSecond_eq_relu_of_pattern
    {mask : ObservedGatePattern k h₁ h₂} {inputs : Fin k → Point N}
    {p : Params N h₁ h₂} (hpattern : SatisfiesPolynomialGatePattern mask inputs p)
    (s : Fin k) (q : Fin h₂) :
    maskedSecond mask inputs s q p = relu (rawSecond (inputs s) q p) := by
  have hsecond := hpattern.2 s q
  rw [polynomialValue_maskedRawSecondPolynomial,
    paramsOfCoordinates_coordinatesOfParams] at hsecond
  by_cases hactive : mask.2 s q = true
  · have hpos : 0 < rawSecond (inputs s) q p := by
      rw [← maskedRawSecond_eq_rawSecond_of_pattern hpattern]
      exact hsecond.mp hactive
    rw [maskedSecond, if_pos hactive,
      maskedRawSecond_eq_rawSecond_of_pattern hpattern,
      Frontier.relu_of_nonneg hpos.le]
  · have hnotpos : ¬ 0 < maskedRawSecond mask inputs s q p := fun hp =>
      hactive (hsecond.mpr hp)
    rw [maskedSecond, if_neg hactive,
      Frontier.relu_of_nonpos]
    rw [← maskedRawSecond_eq_rawSecond_of_pattern hpattern]
    exact le_of_not_gt hnotpos

/-- On a consistent observed polynomial gate piece, the explicit polynomial
is exactly the actual canonical network evaluation. -/
theorem polynomialValue_maskedEval_eq_actual_of_pattern
    {mask : ObservedGatePattern k h₁ h₂} {inputs : Fin k → Point N}
    {p : Params N h₁ h₂} (hpattern : SatisfiesPolynomialGatePattern mask inputs p)
    (s : Fin k) :
    polynomialValue (coordinatesOfParams p) (maskedEvalPolynomial mask inputs s) =
      (ofParams p).eval (inputs s) := by
  rw [polynomialValue_maskedEvalPolynomial,
    paramsOfCoordinates_coordinatesOfParams]
  change maskedEval mask inputs s p =
    (∑ q, w3coord q p * relu (rawSecond (inputs s) q p)) + b3coord p
  unfold maskedEval
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [maskedSecond_eq_relu_of_pattern hpattern s q]

/-- The observed gate pattern canonically selected by an actual parameter. -/
def observedGatePatternAt (inputs : Fin k → Point N) (p : Params N h₁ h₂) :
    ObservedGatePattern k h₁ h₂ :=
  (fun s j => decide (0 < rawFirst (inputs s) j p),
    fun s q => decide (0 < rawSecond (inputs s) q p))

theorem satisfiesPolynomialGatePattern_observedGatePatternAt
    (inputs : Fin k → Point N) (p : Params N h₁ h₂) :
    SatisfiesPolynomialGatePattern (observedGatePatternAt inputs p) inputs p := by
  constructor
  · intro s j
    simp [observedGatePatternAt, polynomialValue_rawFirstPolynomial]
  · intro s q
    have hfirst : ∀ j,
        maskedFirst (observedGatePatternAt inputs p) inputs s j p =
          relu (rawFirst (inputs s) j p) := by
      intro j
      simp only [maskedFirst, observedGatePatternAt]
      by_cases hpos : 0 < rawFirst (inputs s) j p
      · simp [hpos, Frontier.relu_of_nonneg hpos.le]
      · simp [hpos, Frontier.relu_of_nonpos (le_of_not_gt hpos)]
    have hraw : maskedRawSecond (observedGatePatternAt inputs p) inputs s q p =
        rawSecond (inputs s) q p := by
      unfold maskedRawSecond rawSecond
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hfirst j]
    rw [polynomialValue_maskedRawSecondPolynomial,
      paramsOfCoordinates_coordinatesOfParams, hraw]
    simp [observedGatePatternAt]

/-- Exact finite observed-gate decomposition. The index type is finite, and
every piece is defined only by explicit polynomial equalities and polynomial
sign conditions. -/
theorem actualBatchFiber_eq_iUnion_polynomialGateFiberPiece
    (inputs : Fin k → Point N) (label : Fin k → ℝ) :
    ActualBatchFiber (h₁ := h₁) (h₂ := h₂) inputs label =
      ⋃ mask : ObservedGatePattern k h₁ h₂,
        PolynomialGateFiberPiece mask inputs label := by
  ext p
  simp only [ActualBatchFiber, PolynomialGateFiberPiece, Set.mem_setOf_eq,
    Set.mem_iUnion]
  constructor
  · intro hp
    let mask := observedGatePatternAt inputs p
    have hpattern := satisfiesPolynomialGatePattern_observedGatePatternAt inputs p
    refine ⟨mask, hpattern, fun s => ?_⟩
    rw [polynomialValue_maskedEval_eq_actual_of_pattern hpattern s]
    exact hp s
  · rintro ⟨mask, hpattern, houtput⟩ s
    rw [← polynomialValue_maskedEval_eq_actual_of_pattern hpattern s]
    exact houtput s

/-- Explicit finite-union form of the decomposition. -/
theorem actualBatchFiber_eq_finiteUnion_polynomialGateFiberPiece
    (inputs : Fin k → Point N) (label : Fin k → ℝ) :
    ActualBatchFiber (h₁ := h₁) (h₂ := h₂) inputs label =
      ⋃ mask ∈ (Finset.univ : Finset (ObservedGatePattern k h₁ h₂)),
        PolynomialGateFiberPiece mask inputs label := by
  rw [actualBatchFiber_eq_iUnion_polynomialGateFiberPiece]
  ext p
  simp

/-- Full biased Max4 `(6,3)` specialization, for every finite batch size. -/
theorem max4_6_3_actualBatchFiber_eq_finiteUnion_polynomialGateFiberPiece
    (inputs : Fin k → Point 4) (label : Fin k → ℝ) :
    ActualBatchFiber (h₁ := 6) (h₂ := 3) inputs label =
      ⋃ mask ∈ (Finset.univ : Finset (ObservedGatePattern k 6 3)),
        PolynomialGateFiberPiece mask inputs label :=
  actualBatchFiber_eq_finiteUnion_polynomialGateFiberPiece inputs label

end MaxCaterpillar.FiniteSampleFiber.FiniteGateCellDecomposition
