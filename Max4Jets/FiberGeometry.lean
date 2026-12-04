import Max4Jets.Gaussian
import Max4Jets.FiniteData.Paths63
import research.finite_sample_fibers_20261202.ThresholdRescalingEmbedding42
import research.finite_sample_fibers_20261202.Max63SampleComponentAllGaussianRisks
import research.finite_sample_fibers_20261202.ConstantLabelFiber
import research.finite_sample_fibers_20261202.AbsFunctionFiberDisconnected
import research.finite_sample_fibers_20261202.EmpiricalFiberSemialgebraic
import research.finite_sample_fibers_20261202.GeneralQuadSymmetricJetFunctionalEmbedding
import research.empirical_jet_fibers_20261203.NonclosedTrueJetFiber
import research.fiber_questions_20261203.q1_connectivity.router_component.UniversalEmbeddedJetChart

/-!
# Geometry and topology of finite-data parameter fibers

All statements concern the ordinary, unquotiented physical parameter space.
An embedded seven-parameter chart is a certified subset, not an assertion
that the complete fiber has dimension seven. A constructed path between two
points does not assert that the complete fiber is connected.
-/

set_option autoImplicit false
noncomputable section

namespace Max4Jets

open Set

namespace ThresholdChart42

/-- One threshold and six positive hidden-neuron rescaling coordinates. -/
abbrev Parameters :=
  MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.ThresholdScaleParameters

/-- The half-space restricting the threshold coordinate to `threshold ≤ B`. -/
abbrev HalfSpace (B : Real) :=
  MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.ThresholdScaleHalfSpace B

/-- The checked chart, with codomain restricted to the exact finite-data
`MAX4` fiber. -/
abbrev inFiber :=
  MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.thresholdScale42InFiber

/-- Every finite `MAX4` sample fiber at widths `(4,2)` contains an embedded
copy of `(-∞,B] × (0,∞)^6` for some sample-dependent bound `B`. -/
theorem exists_embeddedSevenParameterHalfSpace (sample : Finset Point4) :
    ∃ (B : Real) (hB : ∀ x ∈ sample, B ≤ x 1 ∧ B ≤ x 3),
      Embedding (inFiber sample B hB) :=
  MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.exists_embedded_thresholdScale42_halfSpace
    sample

/-- Within the chart, two parameter points realize the same global function
exactly when their threshold coordinates agree. -/
theorem sameRealization_iff_sameThreshold (u v : Parameters) :
    (MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.thresholdScale42 u).eval =
      (MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.thresholdScale42 v).eval ↔
      u.1 = v.1 :=
  MaxCaterpillar.FiniteSampleFiber.ThresholdRescalingEmbedding42.thresholdScale42_same_realization_iff
    u v

end ThresholdChart42

/-- The canonical globally correct `(6,3)` `MAX4` network used as the base
point for the checked sample-germ component. -/
abbrev canonicalMax4Network63 : TwoHiddenNetwork 6 3 :=
  MaxCaterpillar.Frontier.maxFourNet

theorem canonicalMax4Network63_representsMax4 :
    RepresentsMax4 canonicalMax4Network63 :=
  MaxCaterpillar.Frontier.maxFourNet_eval

/-- For every finite sample, every nonnegative standard-Gaussian MSE is
attained inside the same sample-germ path component as the canonical global
`MAX4` network. This does not simultaneously prescribe a query jet. -/
theorem sampleGermComponent63_attainsEveryGaussianMSE
    (sample : Finset Point4) (risk : Real) (hrisk : 0 ≤ risk) :
    ∃ net : TwoHiddenNetwork 6 3,
      JoinedIn (SampleGermFiber63 sample) canonicalMax4Network63 net ∧
      gaussianMSE net = risk :=
  MaxCaterpillar.FiniteSampleFiber.max63_sampleGerm_globalComponent_attains_every_gaussianRisk
    sample risk hrisk

/-! ## A functionally distinct five-parameter jet chart -/

/-- The checked physical-parameter chart indexed by four query-gradient
coordinates and one query-output coordinate. -/
abbrev TiedJetEmbeddedFamily63 (sample : Finset Point4) (query : Point4) :=
  MaxCaterpillar.FiniteSampleFiber.SymmetricJetEmbeddedFamily sample query

/-- At every tied omitted query, the `(6,3)` finite-data fiber contains a
topologically embedded copy of `Point4 × Real ≅ ℝ⁵`.  Distinct chart points
realize distinct global functions, not merely distinct parameterizations.
This is a lower bound witnessed by one subset; it does not identify the
dimension or components of the complete fiber. -/
theorem tiedQueryFiber63_containsFunctionallyDistinctR5
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample)
    (htie : MaxCaterpillar.FiniteSampleFiber.SymmetricHasTiedMaximumPair query) :
    ∃ J : TiedJetEmbeddedFamily63 sample query,
      Function.Injective (fun p => (J.family p).eval) :=
  MaxCaterpillar.FiniteSampleFiber.exists_same63_tiedMaximum_functionally_distinct_allJets_embedding
    sample query hquery htie

/-! ## An all-query embedded jet chart in one component -/

/-- The unique-sample-germ part of the finite `MAX4` fiber at widths `(6,3)`.
Tied samples are still fitted exactly, but this set imposes a neighborhood
identity only at uniquely maximized samples. -/
abbrev UniqueSampleGermFiber63 (sample : Finset Point4) :
    Set (TwoHiddenNetwork 6 3) :=
  {net | FitsMax4On sample net ∧
    ∀ x ∈ sample,
      MaxCaterpillar.FiniteSampleFiber.HasUniqueMaximum x →
        net.eval =ᶠ[nhds x] max4}

/-- A physical-parameter embedding indexed by the four query-gradient
coordinates and one query-output coordinate. -/
abbrev UniversalEmbeddedJetChart63 (sample : Finset Point4)
    (query : Point4) :=
  MaxCaterpillar.FiniteSampleFiber.UniversalEmbeddedJetChart sample query

/-- For every finite sample and every omitted query, one path component of
the unique-sample-germ fiber contains a topologically embedded copy of
`Point4 × Real ≅ ℝ⁵`. Its query-germ coordinate is onto: every affine query
jet occurs inside that same component. This does not assert that the whole
fiber is connected, that every component has this property, or that an
arbitrary interpolating network joins the displayed chart. -/
theorem finiteData63_existsEmbeddedAllJetsOneUniqueSampleGermComponent
    (sample : Finset Point4) (query : Point4) (hquery : query ∉ sample) :
    ∃ J : UniversalEmbeddedJetChart63 sample query,
      (∀ p q, JoinedIn (UniqueSampleGermFiber63 sample)
        (J.family p) (J.family q)) ∧
      (∀ gradient output,
        ∃ net ∈ Set.range J.family,
          net.eval =ᶠ[nhds query]
            affineJet query gradient output) := by
  obtain ⟨J⟩ :=
    MaxCaterpillar.FiniteSampleFiber.exists_universalEmbeddedJetChart
      sample query hquery
  have hrange : Set.range J.family ⊆ UniqueSampleGermFiber63 sample := by
    rintro _ ⟨p, rfl⟩
    exact ⟨J.fits p, J.uniqueSampleGerms p⟩
  have hjoined : ∀ p q, JoinedIn (UniqueSampleGermFiber63 sample)
      (J.family p) (J.family q) := by
    intro p q
    have hconnected : IsPathConnected (Set.range J.family) := by
      have h := isPathConnected_univ.image J.continuous_family
      simpa only [Set.image_univ] using h
    exact (hconnected.joinedIn (J.family p) ⟨p, rfl⟩
      (J.family q) ⟨q, rfl⟩).mono hrange
  refine ⟨J, hjoined, ?_⟩
  intro gradient output
  exact ⟨J.family (gradient, output), ⟨(gradient, output), rfl⟩,
    J.queryGerm (gradient, output)⟩

/-! ## Contractible and one-observation fibers -/

/-- Networks fitting a common scalar label on an indexed finite sample. -/
abbrev ConstantLabelFiber {N hidden₁ hidden₂ sampleCount : Nat}
    (samples : Fin sampleCount → MaxCaterpillar.Point N) (label : Real) :=
  MaxCaterpillar.FiniteSampleFiber.ConstantLabelFiber
    (h₁ := hidden₁) (h₂ := hidden₂) samples label

/-- Every finite constant-label empirical fiber is contractible, for every
input dimension and pair of hidden widths. -/
theorem constantLabelFiber_contractible
    {N hidden₁ hidden₂ sampleCount : Nat}
    (samples : Fin sampleCount → MaxCaterpillar.Point N) (label : Real) :
    ContractibleSpace
      (ConstantLabelFiber (hidden₁ := hidden₁) (hidden₂ := hidden₂)
        samples label) :=
  MaxCaterpillar.FiniteSampleFiber.constantLabelFiber_contractibleSpace
    samples label

/-- Networks representing a fixed constant function on every input. -/
abbrev ConstantFunctionFiber {N hidden₁ hidden₂ : Nat} (label : Real) :=
  MaxCaterpillar.FiniteSampleFiber.ConstantFunctionFiber
    (N := N) (h₁ := hidden₁) (h₂ := hidden₂) label

/-- Every all-input constant-function fiber is contractible. -/
theorem constantFunctionFiber_contractible
    {N hidden₁ hidden₂ : Nat} (label : Real) :
    ContractibleSpace
      (ConstantFunctionFiber (N := N) (hidden₁ := hidden₁)
        (hidden₂ := hidden₂) label) :=
  MaxCaterpillar.FiniteSampleFiber.constantFunctionFiber_contractibleSpace label

/-- The parameter arrays other than the single scalar output bias. -/
abbrev OutputBiasFreeParameters (N hidden₁ hidden₂ : Nat) :=
  MaxCaterpillar.FiniteSampleFiber.OutputBiasFreeParameterSpace
    N hidden₁ hidden₂

/-- Exact shape of a one-observation empirical fiber: it is homeomorphic to
all network parameters except the output bias, which the observation fixes
as a graph over the remaining parameters. -/
abbrev oneObservationFiberHomeomorphParameters
    {N hidden₁ hidden₂ : Nat} (input : MaxCaterpillar.Point N) (label : Real) :=
  MaxCaterpillar.FiniteSampleFiber.oneObservationFiberHomeomorphParameters
    (h₁ := hidden₁) (h₂ := hidden₂) input label

/-! ## Function fibers versus empirical fibers -/

namespace AbsoluteValueExample

/-- The seven physical parameters of a biased shallow width-two network with
an affine scalar output. -/
abbrev Parameters := MaxCaterpillar.FiniteSampleFiber.Grigsby.MarkedParams

abbrev functionFiber : Set Parameters :=
  MaxCaterpillar.FiniteSampleFiber.Grigsby.affineShallowAbsFiber
abbrev twoSampleFiber : Set Parameters :=
  MaxCaterpillar.FiniteSampleFiber.Grigsby.affineShallowTwoSampleFiber
abbrev positiveOrdering : Parameters :=
  MaxCaterpillar.FiniteSampleFiber.Grigsby.positiveOrdering
abbrev negativeOrdering : Parameters :=
  MaxCaterpillar.FiniteSampleFiber.Grigsby.negativeOrdering

/-- The two neuron orderings lie in different connected components of the
all-input absolute-value fiber but are joined after retaining only the two
observations at `-1` and `1`. -/
theorem functionFiber_disconnected_but_twoSampleFiber_joins :
    connectedComponentIn functionFiber positiveOrdering ≠
        connectedComponentIn functionFiber negativeOrdering ∧
      JoinedIn twoSampleFiber positiveOrdering negativeOrdering :=
  MaxCaterpillar.FiniteSampleFiber.Grigsby.affineShallow_finiteSamples_merge_allInput_components

end AbsoluteValueExample

/-! ## A nonclosed true input-jet fiber -/

namespace TrueInputJetExample

/-- The value-zero, genuine input-derivative-zero fiber at the origin for
biased scalar networks with input dimension one and hidden widths `(1,1)`. -/
abbrev ZeroValueGradientFiber11 :
    Set (MaxCaterpillar.Network 1 1 1) :=
  MaxCaterpillar.FiniteSampleFiber.ZeroTrueInputJetFiber11

/-- True value-and-input-gradient fibers of fixed-width ReLU networks need
not be closed in physical parameter space. The checked example is the limit
`x ↦ relu (x - t)` as positive `t` tends to zero: every positive shift has
zero value and derivative at the origin, while the limiting ReLU kink is not
differentiable there. -/
theorem zeroValueGradientFiber11_not_isClosed :
    ¬ IsClosed ZeroValueGradientFiber11 :=
  MaxCaterpillar.FiniteSampleFiber.zeroTrueInputJetFiber11_not_isClosed

end TrueInputJetExample

/-! ## Semialgebraic finite empirical fibers -/

namespace Semialgebraic

/-- Coordinate-space empirical fiber of a canonical two-hidden-layer ReLU
network on an indexed finite batch. -/
abbrev EmpiricalParameterFiber {N hidden₁ hidden₂ sampleCount : Nat}
    (inputs : Fin sampleCount → MaxCaterpillar.Point N)
    (labels : Fin sampleCount → Real) :=
  MaxCaterpillar.FiniteSampleFiber.EmpiricalFiberSemialgebraic.CoordinateActualBatchFiber
    (h₁ := hidden₁) (h₂ := hidden₂) inputs labels

/-- Every finite empirical parameter fiber is semialgebraic in the physical
parameter coordinates. No quotient, global function fiber, manifold, or
dimension statement is included. -/
theorem empiricalParameterFiber_isSemialgebraic
    {N hidden₁ hidden₂ sampleCount : Nat}
    (inputs : Fin sampleCount → MaxCaterpillar.Point N)
    (labels : Fin sampleCount → Real) :
    MaxCaterpillar.FiniteSampleFiber.EmpiricalFiberSemialgebraic.IsSemialgebraic
      (EmpiricalParameterFiber (hidden₁ := hidden₁) (hidden₂ := hidden₂)
        inputs labels) :=
  MaxCaterpillar.FiniteSampleFiber.EmpiricalFiberSemialgebraic.isSemialgebraic_coordinateActualBatchFiber
    inputs labels

end Semialgebraic

end Max4Jets
