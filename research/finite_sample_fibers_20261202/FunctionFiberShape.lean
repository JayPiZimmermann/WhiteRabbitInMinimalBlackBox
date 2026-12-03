import research.finite_sample_fibers_20261202.FiberDecomposition
import research.finite_sample_fibers_20261202.Max63OffSampleFreedom

/-!
# Parameter fibers versus realized-function fibers

Two physical parameter vectors are identified exactly when their canonical
realizations agree on every input. The quotient removes every
function-preserving symmetry at once.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

variable {N h₁ h₂ : ℕ}

/-- Equality of the functions realized by two physical networks. -/
def realizationSetoid (N h₁ h₂ : ℕ) : Setoid (Network N h₁ h₂) where
  r p q := p.eval = q.eval
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Physical networks modulo equality of their realized functions. -/
abbrev RealizedFunctionClass (N h₁ h₂ : ℕ) :=
  Quotient (realizationSetoid N h₁ h₂)

/-- The quotient class of a physical network. -/
def realizationClass (net : Network N h₁ h₂) : RealizedFunctionClass N h₁ h₂ :=
  Quotient.mk (realizationSetoid N h₁ h₂) net

/-- Evaluation is well-defined after quotienting by global realization equality. -/
noncomputable def classEval (q : RealizedFunctionClass N h₁ h₂)
    (x : Point N) : ℝ :=
  Quotient.liftOn q (fun net => net.eval x) (fun _ _ h => congrFun h x)

@[simp] theorem classEval_realizationClass (net : Network N h₁ h₂)
    (x : Point N) :
    classEval (realizationClass net) x = net.eval x := rfl

/-- The actual function represented by a quotient class. -/
noncomputable def classRealization (q : RealizedFunctionClass N h₁ h₂) :
    Point N → ℝ := fun x => classEval q x

@[simp] theorem classRealization_realizationClass (net : Network N h₁ h₂) :
    classRealization (realizationClass net) = net.eval := rfl

/-- No two distinct quotient classes represent the same function. Thus the
abstract quotient is faithfully identified with a set of actual functions. -/
theorem classRealization_injective :
    Function.Injective (classRealization :
      RealizedFunctionClass N h₁ h₂ → Point N → ℝ) := by
  intro q r h
  induction q using Quotient.inductionOn with
  | _ p =>
      induction r using Quotient.inductionOn with
      | _ q =>
          apply @Quotient.sound _ (realizationSetoid N h₁ h₂) p q
          exact h

/-- The quotient realizes exactly the same collection of functions as the
original physical parameter space. -/
theorem range_classRealization :
    Set.range (classRealization :
      RealizedFunctionClass N h₁ h₂ → Point N → ℝ) =
      Set.range (fun net : Network N h₁ h₂ => net.eval) := by
  ext f
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | _ net => exact ⟨net, rfl⟩
  · rintro ⟨net, rfl⟩
    exact ⟨realizationClass net, rfl⟩

/-- Equality in the quotient is exactly equality of realized functions. -/
theorem realizationClass_eq_iff (p q : Network N h₁ h₂) :
    realizationClass p = realizationClass q ↔ p.eval = q.eval := by
  constructor
  · exact Quotient.exact
  · intro h
    apply @Quotient.sound _ (realizationSetoid N h₁ h₂) p q
    exact h

/-- The function-level finite-sample fiber after all global
function-preserving parameter identifications have been removed. -/
def FunctionSampleFiber (sample : Finset (Point N))
    (target : Point N → ℝ) : Set (RealizedFunctionClass N h₁ h₂) :=
  {q | ∀ x ∈ sample, classEval q x = target x}

@[simp] theorem mem_functionSampleFiber
    (sample : Finset (Point N)) (target : Point N → ℝ)
    (q : RealizedFunctionClass N h₁ h₂) :
    q ∈ FunctionSampleFiber sample target ↔
      ∀ x ∈ sample, classEval q x = target x := Iff.rfl

/-- The physical finite-sample fiber is exactly the inverse image of the
function-level sample fiber under the realization quotient map. -/
theorem finiteSampleSet_eq_preimage_functionSampleFiber
    (sample : Finset (Point N)) (target : Point N → ℝ) :
    FiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample target =
      realizationClass ⁻¹' FunctionSampleFiber sample target := by
  rfl

/-- Every realizable function class fitting the observations has a physical
representative in the parameter fiber. -/
theorem realizationClass_image_finiteSampleSet
    (sample : Finset (Point N)) (target : Point N → ℝ) :
    realizationClass ''
        FiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample target =
      FunctionSampleFiber sample target := by
  ext q
  constructor
  · rintro ⟨net, hnet, rfl⟩
    exact hnet
  · intro hq
    induction q using Quotient.inductionOn with
    | _ net => exact ⟨net, hq, rfl⟩

/-- An all-input realization fiber is one point-fiber of the realization
quotient map. -/
theorem allInputSet_eq_realizationClass_fiber (net : Network N h₁ h₂) :
    AllInputSet net.eval = realizationClass ⁻¹' {realizationClass net} := by
  ext p
  rw [mem_allInputSet]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, realizationClass_eq_iff]
  exact ⟨fun h => funext h, fun h x => congrFun h x⟩

/-- Distinct function classes have disjoint physical realization fibers. -/
theorem realizationClass_fibers_disjoint
    {q r : RealizedFunctionClass N h₁ h₂} (hqr : q ≠ r) :
    Disjoint (realizationClass ⁻¹' {q}) (realizationClass ⁻¹' {r}) := by
  rw [Set.disjoint_left]
  intro net hq hr
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq hr
  exact hqr (hq.symm.trans hr)

/-- The finite-sample parameter fiber is the union, indexed by fitting
function classes, of pairwise-disjoint all-input realization fibers. -/
theorem finiteSampleSet_eq_union_realizationClass_fibers
    (sample : Finset (Point N)) (target : Point N → ℝ) :
    FiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample target =
      ⋃ q ∈ FunctionSampleFiber sample target,
        realizationClass ⁻¹' {q} := by
  ext net
  constructor
  · intro hnet
    apply Set.mem_iUnion_of_mem (realizationClass net)
    apply Set.mem_iUnion_of_mem hnet
    rfl
  · intro hnet
    obtain ⟨q, hnet⟩ := Set.mem_iUnion.mp hnet
    obtain ⟨hq, hclass⟩ := Set.mem_iUnion.mp hnet
    have heq : realizationClass net = q := hclass
    rw [← heq] at hq
    exact hq

/-- Even after quotienting by every global function-preserving parameter
identification, every finite Max4 `(6,3)` sample fiber contains a copy of the
real line as a set, distinguished by evaluation at `x₀`. -/
theorem max63_real_line_injects_into_functionSampleFiber
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    ∃ family : ℝ →
        ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)),
      Function.Injective family ∧
      ∀ c, classEval (family c).val x₀ = Maximum 4 x₀ + c := by
  obtain ⟨nets, _, _, hfit, hcenter⟩ :=
    max63_arbitrary_offSample_prediction_family sample x₀ hx₀
  let family : ℝ →
      ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)) :=
    fun c => ⟨realizationClass (nets c), hfit c⟩
  refine ⟨family, ?_, ?_⟩
  · intro c d hcd
    have heval := congrArg (fun q => classEval q.val x₀) hcd
    change (nets c).eval x₀ = (nets d).eval x₀ at heval
    rw [hcenter c, hcenter d] at heval
    linarith
  · intro c
    exact hcenter c

/-- Evaluation at any prescribed unsampled point is onto `ℝ` already on the
function-level sample fiber, after quotienting away parameter symmetries. -/
theorem max63_functionSampleFiber_offSample_eval_surjective
    (sample : Finset (Point 4)) (x₀ : Point 4) (hx₀ : x₀ ∉ sample) :
    Function.Surjective (fun q :
      ↥(FunctionSampleFiber (h₁ := 6) (h₂ := 3) sample (Maximum 4)) =>
        classEval q.val x₀) := by
  obtain ⟨family, _, hcenter⟩ :=
    max63_real_line_injects_into_functionSampleFiber sample x₀ hx₀
  intro y
  refine ⟨family (y - Maximum 4 x₀), ?_⟩
  change classEval (family (y - Maximum 4 x₀)).val x₀ = y
  calc
    _ = Maximum 4 x₀ + (y - Maximum 4 x₀) := hcenter _
    _ = y := by ring

#check @finiteSampleSet_eq_preimage_functionSampleFiber
#check @classRealization_injective
#check @range_classRealization
#check @realizationClass_image_finiteSampleSet
#check @allInputSet_eq_realizationClass_fiber
#check @realizationClass_fibers_disjoint
#check @finiteSampleSet_eq_union_realizationClass_fibers
#check @max63_real_line_injects_into_functionSampleFiber
#check @max63_functionSampleFiber_offSample_eval_surjective

#print axioms finiteSampleSet_eq_preimage_functionSampleFiber
#print axioms classRealization_injective
#print axioms range_classRealization
#print axioms realizationClass_image_finiteSampleSet
#print axioms allInputSet_eq_realizationClass_fiber
#print axioms realizationClass_fibers_disjoint
#print axioms finiteSampleSet_eq_union_realizationClass_fibers
#print axioms max63_real_line_injects_into_functionSampleFiber
#print axioms max63_functionSampleFiber_offSample_eval_surjective

end MaxCaterpillar.FiniteSampleFiber
