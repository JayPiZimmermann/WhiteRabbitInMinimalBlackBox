import research.finite_sample_fibers_20261202.MultipleOffSampleFreedom
import research.finite_sample_fibers_20261202.ScalingOrbitInjective
import MaxCaterpillar.Fiber.Symmetry

/-!
# A seven-parameter chart inside every finite-data `(4,2)` MAX4 fiber

The lower-threshold family contributes one genuine function parameter `L`.
The four positive first-hidden-neuron rescalings and two positive
second-hidden-neuron rescalings contribute six exact realization symmetries.
Together they form a topologically embedded seven-parameter family in the
ordinary 33-dimensional physical parameter space.

For every finite MAX4 sample, the part with `L` below the relevant sample
coordinates lies in its empirical fiber.  At fixed `L`, all six scale
parameters realize the same global function.  Distinct `L` realize distinct
global functions.  This describes one explicit chart in the fiber; it does
not assert that the complete fiber is a seven-dimensional manifold.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42

open Fiber Frontier GeneralEvaluation.ScalingOrbitInjective

/-- One threshold coordinate and the six positive hidden-neuron scales. -/
abbrev ThresholdScaleParameters :=
  ℝ × (PositiveScales 4 × PositiveScales 2)

/-- Rescale all six hidden neurons of the lower-threshold `(4,2)` network.
The adjacent weights are compensated, so only the threshold changes the
realized function. -/
noncomputable def thresholdScale42 (u : ThresholdScaleParameters) :
    Network 4 4 2 :=
  scaleSecond (scaleFirst (lowerThresholdMax42 u.1) u.2.1.1) u.2.2.1

theorem thresholdScale42_eval (u : ThresholdScaleParameters) (x : Point 4) :
    (thresholdScale42 u).eval x = (lowerThresholdMax42 u.1).eval x := by
  rw [thresholdScale42, scaleSecond_eval _ _ u.2.2.2,
    scaleFirst_eval _ _ u.2.1.2]

/-- The threshold family on the diagonal is the one-sided clamp
`t ↦ max t L`. -/
theorem lowerThresholdMax42_eval_diagonal (L t : ℝ) :
    (lowerThresholdMax42 L).eval (fun _ : Fin 4 => t) = max t L := by
  rw [lowerThresholdMax42_eval]
  simp only [sub_self, relu]
  simp only [max_self]
  by_cases h : L ≤ t
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left h]
    ring
  · have h' : t ≤ L := le_of_not_ge h
    rw [max_eq_left (sub_nonpos.mpr h'), max_eq_right h']
    simp

/-- Distinct thresholds give distinct realized functions. -/
theorem lowerThresholdMax42_realization_injective :
    Function.Injective (fun L : ℝ => (lowerThresholdMax42 L).eval) := by
  intro L K hLK
  let t := min L K - 1
  have htL : t < L := sub_lt_self _ zero_lt_one |>.trans_le (min_le_left L K)
  have htK : t < K := sub_lt_self _ zero_lt_one |>.trans_le (min_le_right L K)
  have hpoint := congrFun hLK (fun _ : Fin 4 => t)
  change (lowerThresholdMax42 L).eval (fun _ : Fin 4 => t) =
    (lowerThresholdMax42 K).eval (fun _ : Fin 4 => t) at hpoint
  rw [lowerThresholdMax42_eval_diagonal, lowerThresholdMax42_eval_diagonal,
    max_eq_right htL.le, max_eq_right htK.le] at hpoint
  exact hpoint

/-- The six rescaling coordinates preserve the global realized function,
while the threshold coordinate is visible in the realized function. -/
theorem thresholdScale42_same_realization_iff
    (u v : ThresholdScaleParameters) :
    (thresholdScale42 u).eval = (thresholdScale42 v).eval ↔ u.1 = v.1 := by
  constructor
  · intro h
    apply lowerThresholdMax42_realization_injective
    funext x
    have hx := congrFun h x
    simpa only [thresholdScale42_eval] using hx
  · intro h
    funext x
    rw [thresholdScale42_eval, thresholdScale42_eval, h]

/-! ## Topological embedding in physical parameter space -/

/-- The open coordinate domain on which the six positive scales can be
recovered from four diagonal first-layer weights and two output weights. -/
def RecoveryDomain : Set (Network 4 4 2) :=
  {net | (∀ j : Fin 4, 0 < net.W₁ j j) ∧ ∀ q : Fin 2, 0 < net.w₃ q}

/-- The rescaled threshold family lands in the recovery domain. -/
def thresholdScale42ToRecovery (u : ThresholdScaleParameters) : RecoveryDomain := by
  refine ⟨thresholdScale42 u, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [thresholdScale42, scaleSecond, scaleFirst,
      lowerThresholdMax42, u.2.1.2]
  · intro q
    fin_cases q <;> simp [thresholdScale42, scaleSecond, scaleFirst,
      lowerThresholdMax42, u.2.2.2]

/-- Recover the threshold and all six positive scales from a point of the
open recovery domain. -/
def recoverThresholdScales (net : RecoveryDomain) : ThresholdScaleParameters :=
  (net.1.b₃,
    (⟨fun j => net.1.W₁ j j, net.2.1⟩,
      ⟨fun q => (net.1.w₃ q)⁻¹, fun q => inv_pos.mpr (net.2.2 q)⟩))

theorem continuous_recoverThresholdScales :
    Continuous recoverThresholdScales := by
  apply Continuous.prod_mk
  · exact continuous_b₃.comp continuous_subtype_val
  · apply Continuous.prod_mk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      exact (continuous_apply j).comp
        ((continuous_apply j).comp (continuous_W₁.comp continuous_subtype_val))
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro q
      exact ((continuous_apply q).comp
        (continuous_w₃.comp continuous_subtype_val)).inv₀
        (fun net => ne_of_gt (net.2.2 q))

theorem continuous_lowerThresholdMax42 :
    Continuous lowerThresholdMax42 := by
  apply (continuous_network_iff _).2
  refine ⟨continuous_const, ?_, continuous_const, continuous_const,
    continuous_const, continuous_id⟩
  apply continuous_pi
  intro j
  fin_cases j
  · simpa [lowerThresholdMax42] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · simpa [lowerThresholdMax42] using (continuous_id.neg : Continuous fun a : ℝ => -a)
  · simpa [lowerThresholdMax42] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · simpa [lowerThresholdMax42] using (continuous_id.neg : Continuous fun a : ℝ => -a)

theorem continuous_thresholdScale42 :
    Continuous thresholdScale42 := by
  unfold thresholdScale42 scaleSecond scaleFirst
  apply (continuous_network_iff _).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact ((continuous_apply j).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply i).comp ((continuous_apply j).comp
        (continuous_W₁.comp (continuous_lowerThresholdMax42.comp continuous_fst))))
  · apply continuous_pi
    intro j
    exact ((continuous_apply j).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_apply j).comp
        (continuous_b₁.comp (continuous_lowerThresholdMax42.comp continuous_fst)))
  · apply continuous_pi
    intro q
    apply continuous_pi
    intro j
    have hs₁ : Continuous (fun u : ThresholdScaleParameters => u.2.1.1 j) :=
      (continuous_apply j).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    have hs₂ : Continuous (fun u : ThresholdScaleParameters => u.2.2.1 q) :=
      (continuous_apply q).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact hs₂.mul
      (((continuous_apply j).comp ((continuous_apply q).comp
        (continuous_W₂.comp (continuous_lowerThresholdMax42.comp continuous_fst)))).div
          hs₁ (fun u => ne_of_gt (u.2.1.2 j)))
  · apply continuous_pi
    intro q
    change Continuous (fun u : ThresholdScaleParameters =>
      u.2.2.1 q * (lowerThresholdMax42 u.1).b₂ q)
    exact ((continuous_apply q).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
      ((continuous_apply q).comp
        (continuous_b₂.comp (continuous_lowerThresholdMax42.comp continuous_fst)))
  · apply continuous_pi
    intro q
    exact ((continuous_apply q).comp
      (continuous_w₃.comp (continuous_lowerThresholdMax42.comp continuous_fst))).div
      ((continuous_apply q).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
      (fun u => ne_of_gt (u.2.2.2 q))
  · change Continuous (fun u : ThresholdScaleParameters =>
      (lowerThresholdMax42 u.1).b₃)
    exact continuous_b₃.comp (continuous_lowerThresholdMax42.comp continuous_fst)

theorem continuous_thresholdScale42ToRecovery :
    Continuous thresholdScale42ToRecovery :=
  continuous_thresholdScale42.subtype_mk _

theorem recoverThresholdScales_leftInverse :
    Function.LeftInverse recoverThresholdScales thresholdScale42ToRecovery := by
  intro u
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Subtype.ext
      funext j
      fin_cases j <;> simp [recoverThresholdScales, thresholdScale42ToRecovery,
        thresholdScale42, scaleSecond, scaleFirst, lowerThresholdMax42]
    · apply Subtype.ext
      funext q
      fin_cases q <;>
        simp [recoverThresholdScales, thresholdScale42ToRecovery,
          thresholdScale42, scaleSecond, scaleFirst, lowerThresholdMax42,
          ne_of_gt (u.2.2.2 _)]

/-- The threshold together with all six positive rescaling symmetries is a
topologically embedded seven-parameter family in the physical `(4,2)`
parameter space. -/
theorem embedding_thresholdScale42 : Embedding thresholdScale42 := by
  have hrestricted : Embedding thresholdScale42ToRecovery :=
    recoverThresholdScales_leftInverse.embedding
      continuous_recoverThresholdScales continuous_thresholdScale42ToRecovery
  simpa [thresholdScale42ToRecovery, Function.comp_def] using
    embedding_subtype_val.comp hrestricted

/-! ## The empirical-fiber half-space -/

/-- Every point of the embedded family whose threshold lies below the two
relevant sample coordinates is an exact MAX4 interpolant on that sample. -/
theorem thresholdScale42_mem_finiteSampleSet
    (sample : Finset (Point 4)) (u : ThresholdScaleParameters)
    (hlower : ∀ x ∈ sample, u.1 ≤ x 1 ∧ u.1 ≤ x 3) :
    thresholdScale42 u ∈ FiniteSampleSet sample (Maximum 4) := by
  intro x hx
  rw [thresholdScale42_eval]
  exact lowerThresholdMax42_eval_of_lower_bounds u.1 x
    (hlower x hx).1 (hlower x hx).2

/-- Restrict the threshold coordinate to the half-space on which the finite
sample is fitted. -/
def ThresholdScaleHalfSpace (B : ℝ) : Set ThresholdScaleParameters :=
  {u | u.1 ≤ B}

/-- The seven-parameter half-space, regarded directly as a map into the
finite-data MAX4 fiber. -/
def thresholdScale42InFiber (sample : Finset (Point 4)) (B : ℝ)
    (hB : ∀ x ∈ sample, B ≤ x 1 ∧ B ≤ x 3)
    (u : ThresholdScaleHalfSpace B) :
    FiniteSampleSet (h₁ := 4) (h₂ := 2) sample (Maximum 4) := by
  have hu : u.1.1 ≤ B := by
    simpa [ThresholdScaleHalfSpace] using u.property
  exact ⟨thresholdScale42 u.1,
    thresholdScale42_mem_finiteSampleSet sample u.1 fun x hx =>
      ⟨hu.trans (hB x hx).1, hu.trans (hB x hx).2⟩⟩

/-- The half-space chart remains a topological embedding after its codomain
is restricted to the exact finite-data fiber. -/
theorem embedding_thresholdScale42InFiber (sample : Finset (Point 4)) (B : ℝ)
    (hB : ∀ x ∈ sample, B ≤ x 1 ∧ B ≤ x 3) :
    Embedding (thresholdScale42InFiber sample B hB) := by
  exact (embedding_thresholdScale42.comp embedding_subtype_val).codRestrict _ _

/-- For every finite sample there is a threshold bound `B` such that the
whole product `(-∞,B] × (0,∞)^6` lies in the exact empirical fiber. -/
theorem exists_thresholdScale42_halfSpace_in_fiber
    (sample : Finset (Point 4)) :
    ∃ B : ℝ, ∀ u : ThresholdScaleParameters, u.1 ≤ B →
      thresholdScale42 u ∈ FiniteSampleSet sample (Maximum 4) := by
  obtain ⟨B, hB⟩ := exists_max63_lower_threshold sample
  refine ⟨B, fun u hu => thresholdScale42_mem_finiteSampleSet sample u ?_⟩
  intro x hx
  exact ⟨hu.trans (hB x hx).1, hu.trans (hB x hx).2⟩

/-- Every finite sample admits the seven-parameter half-space as an embedded
chart whose codomain is the empirical fiber itself. -/
theorem exists_embedded_thresholdScale42_halfSpace
    (sample : Finset (Point 4)) :
    ∃ (B : ℝ) (hB : ∀ x ∈ sample, B ≤ x 1 ∧ B ≤ x 3),
      Embedding (thresholdScale42InFiber sample B hB) := by
  obtain ⟨B, hB⟩ := exists_max63_lower_threshold sample
  exact ⟨B, hB, embedding_thresholdScale42InFiber sample B hB⟩

#check @thresholdScale42_eval
#check @thresholdScale42_same_realization_iff
#check @embedding_thresholdScale42
#check @thresholdScale42_mem_finiteSampleSet
#check @exists_thresholdScale42_halfSpace_in_fiber
#check @exists_embedded_thresholdScale42_halfSpace

#print axioms thresholdScale42_same_realization_iff
#print axioms embedding_thresholdScale42
#print axioms exists_thresholdScale42_halfSpace_in_fiber
#print axioms exists_embedded_thresholdScale42_halfSpace

end MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42
