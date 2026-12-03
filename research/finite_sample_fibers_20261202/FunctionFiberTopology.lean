import research.finite_sample_fibers_20261202.FunctionFiberShape
import Mathlib.Topology.Maps

/-!
# Pointwise topology on realized-function classes

The realization quotient receives the topology induced by its injective map
into the product space `Point N → ℝ`.  This is precisely the topology of
pointwise convergence of the realized functions.  It is deliberately weaker
than a Gaussian `L²` topology and does not assert uniform convergence.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

variable {N h₁ h₂ : ℕ}

/-- Pointwise-convergence topology on realized-function classes. -/
noncomputable instance functionClassPointwiseTopologicalSpace :
    TopologicalSpace (RealizedFunctionClass N h₁ h₂) :=
  TopologicalSpace.induced classRealization inferInstance

/-- By construction, the realized-function quotient embeds into the product
space of all real-valued functions. -/
theorem embedding_classRealization :
    Embedding (classRealization :
      RealizedFunctionClass N h₁ h₂ → Point N → ℝ) :=
  classRealization_injective.embedding_induced

noncomputable instance functionClassT2Space :
    T2Space (RealizedFunctionClass N h₁ h₂) :=
  T2Space.of_injective_continuous classRealization_injective
    embedding_classRealization.continuous

/-- Evaluation at every fixed input is continuous for the pointwise topology. -/
theorem continuous_classEval (x : Point N) :
    Continuous (fun q : RealizedFunctionClass N h₁ h₂ => classEval q x) := by
  exact (continuous_apply x).comp embedding_classRealization.continuous

/-- Finitely many exact observations cut out a closed subset in the
pointwise topology on realized functions. -/
theorem isClosed_functionSampleFiber
    (sample : Finset (Point N)) (target : Point N → ℝ) :
    IsClosed (FunctionSampleFiber (h₁ := h₁) (h₂ := h₂) sample target) := by
  rw [show FunctionSampleFiber (h₁ := h₁) (h₂ := h₂) sample target =
      ⋂ x ∈ (sample : Set (Point N)), {q | classEval q x = target x} by
    ext q
    simp [FunctionSampleFiber]]
  exact isClosed_biInter fun x _ =>
    isClosed_eq (continuous_classEval x) continuous_const

/-- The localized-hat family is not merely an uncountable set of fitting
function classes.  For every chosen unsampled input it is a topologically
embedded copy of `ℝ` in the function-level sample fiber, with the inverse on
its image recovered by evaluation at that input. -/
theorem max63_real_line_embeds_into_functionSampleFiber
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ family : ℝ →
        ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)),
      Embedding family ∧
      (∀ c, classEval (family c).val x₀ = Maximum 4 x₀ + c) := by
  obtain ⟨nets, hnets, _, hfit, hcenter⟩ :=
    max63_arbitrary_offSample_prediction_family sample x₀ hx₀
  let family : ℝ →
      ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)) :=
    fun c => ⟨realizationClass (nets c), hfit c⟩
  have hfamilyClass : Continuous (fun c => realizationClass (nets c)) := by
    rw [continuous_induced_rng]
    apply continuous_pi
    intro x
    exact Fiber.continuous_network_eval hnets continuous_const
  have hfamily : Continuous family := hfamilyClass.subtype_mk _
  let recover :
      ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)) → ℝ :=
    fun q => classEval q.val x₀ - Maximum 4 x₀
  have hrecover : Continuous recover :=
    ((continuous_classEval x₀).comp continuous_subtype_val).sub continuous_const
  have hleft : Function.LeftInverse recover family := by
    intro c
    change (nets c).eval x₀ - Maximum 4 x₀ = c
    rw [hcenter c]
    ring
  refine ⟨family, hleft.embedding hrecover hfamily, ?_⟩
  intro c
  exact hcenter c

#check @embedding_classRealization
#check @continuous_classEval
#check @isClosed_functionSampleFiber
#check @max63_real_line_embeds_into_functionSampleFiber

#print axioms embedding_classRealization
#print axioms continuous_classEval
#print axioms isClosed_functionSampleFiber
#print axioms max63_real_line_embeds_into_functionSampleFiber

end MaxCaterpillar.FiniteSampleFiber
