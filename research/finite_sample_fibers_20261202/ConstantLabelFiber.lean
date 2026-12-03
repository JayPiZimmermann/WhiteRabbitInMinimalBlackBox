import MaxCaterpillar.Fiber.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Contractible

/-! # Constant-label empirical fibers are path connected

For every input dimension, pair of hidden widths, and finite sample count, the
fiber of a two-hidden-layer scalar network over a constant label is globally
path connected.  The proof uses the actual six parameter arrays of
`MaxCaterpillar.Network` and its Euclidean parameter topology.

The first path linearly switches off the output weights while moving the
output bias to the common label.  On the constant-label fiber this preserves
every sampled value.  Once the output weights vanish, a second path linearly
switches off all hidden parameters without changing the constant output.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar
namespace FiniteSampleFiber

open Fiber Set

variable {N h₁ h₂ k : ℕ}

/-- Networks fitting the common label `y` on all `k` sampled inputs. -/
def ConstantLabelSet (samples : Fin k → Point N) (y : ℝ) :
    Set (Network N h₁ h₂) :=
  {net | ∀ q, net.eval (samples q) = y}

/-- The constant-label empirical fiber, with the subspace topology. -/
abbrev ConstantLabelFiber (samples : Fin k → Point N) (y : ℝ) :=
  ↥(ConstantLabelSet (h₁ := h₁) (h₂ := h₂) samples y)

@[simp] theorem mem_constantLabelSet (samples : Fin k → Point N) (y : ℝ)
    (net : Network N h₁ h₂) :
    net ∈ ConstantLabelSet samples y ↔ ∀ q, net.eval (samples q) = y :=
  Iff.rfl

/-- The canonical point of a constant-label fiber: all parameters vanish
except for the output bias, which is the common label. -/
def constantCenter (y : ℝ) : Network N h₁ h₂ where
  W₁ _ _ := 0
  b₁ _ := 0
  W₂ _ _ := 0
  b₂ _ := 0
  w₃ _ := 0
  b₃ := y

/-- First-stage deformation: retain the hidden parameters, switch off the
output weights, and move the output bias to `y`. -/
def outputInterpolation (y t : ℝ) (net : Network N h₁ h₂) :
    Network N h₁ h₂ where
  W₁ := net.W₁
  b₁ := net.b₁
  W₂ := net.W₂
  b₂ := net.b₂
  w₃ q := (1 - t) * net.w₃ q
  b₃ := (1 - t) * net.b₃ + t * y

/-- Second-stage deformation: after the output weights have vanished, switch
off all hidden parameters. -/
def hiddenInterpolation (y t : ℝ) (net : Network N h₁ h₂) :
    Network N h₁ h₂ where
  W₁ j i := (1 - t) * net.W₁ j i
  b₁ j := (1 - t) * net.b₁ j
  W₂ q j := (1 - t) * net.W₂ q j
  b₂ q := (1 - t) * net.b₂ q
  w₃ _ := 0
  b₃ := y

theorem eval_outputInterpolation (y t : ℝ) (net : Network N h₁ h₂)
    (x : Point N) :
    (outputInterpolation y t net).eval x = (1 - t) * net.eval x + t * y := by
  unfold Network.eval outputInterpolation
  simp only
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

@[simp] theorem outputInterpolation_zero (y : ℝ) (net : Network N h₁ h₂) :
    outputInterpolation y 0 net = net := by
  cases net
  simp [outputInterpolation]

@[simp] theorem hiddenInterpolation_zero (y : ℝ) (net : Network N h₁ h₂) :
    hiddenInterpolation y 0 net = outputInterpolation y 1 net := by
  cases net
  simp [hiddenInterpolation, outputInterpolation]

@[simp] theorem hiddenInterpolation_one (y : ℝ) (net : Network N h₁ h₂) :
    hiddenInterpolation y 1 net = constantCenter y := by
  cases net
  simp [hiddenInterpolation, constantCenter]

@[simp] theorem eval_hiddenInterpolation (y t : ℝ) (net : Network N h₁ h₂)
    (x : Point N) :
    (hiddenInterpolation y t net).eval x = y := by
  simp [Network.eval, hiddenInterpolation]

theorem continuous_outputInterpolation (y : ℝ) (net : Network N h₁ h₂) :
    Continuous (fun t : ℝ ↦ outputInterpolation y t net) := by
  rw [continuous_network_iff]
  refine ⟨continuous_const, continuous_const, continuous_const, continuous_const, ?_, ?_⟩
  · exact continuous_pi fun q ↦ (continuous_const.sub continuous_id).mul continuous_const
  · exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)

theorem continuous_hiddenInterpolation (y : ℝ) (net : Network N h₁ h₂) :
    Continuous (fun t : ℝ ↦ hiddenInterpolation y t net) := by
  rw [continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, continuous_const, continuous_const⟩
  · exact continuous_pi fun j ↦ continuous_pi fun i ↦
      (continuous_const.sub continuous_id).mul continuous_const
  · exact continuous_pi fun j ↦
      (continuous_const.sub continuous_id).mul continuous_const
  · exact continuous_pi fun q ↦ continuous_pi fun j ↦
      (continuous_const.sub continuous_id).mul continuous_const
  · exact continuous_pi fun q ↦
      (continuous_const.sub continuous_id).mul continuous_const

/-- Joint continuity in the deformation time and all network parameters. -/
theorem continuous_outputInterpolation_joint (y : ℝ) :
    Continuous (fun p : ℝ × Network N h₁ h₂ ↦ outputInterpolation y p.1 p.2) := by
  rw [continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [outputInterpolation] using
      (continuous_W₁.comp (continuous_snd : Continuous (fun p : ℝ × Network N h₁ h₂ ↦ p.2)))
  · simpa only [outputInterpolation] using
      (continuous_b₁.comp (continuous_snd : Continuous (fun p : ℝ × Network N h₁ h₂ ↦ p.2)))
  · simpa only [outputInterpolation] using
      (continuous_W₂.comp (continuous_snd : Continuous (fun p : ℝ × Network N h₁ h₂ ↦ p.2)))
  · simpa only [outputInterpolation] using
      (continuous_b₂.comp (continuous_snd : Continuous (fun p : ℝ × Network N h₁ h₂ ↦ p.2)))
  · exact continuous_pi fun q ↦
      (continuous_const.sub continuous_fst).mul
        ((continuous_apply q).comp (continuous_w₃.comp continuous_snd))
  · exact ((continuous_const.sub continuous_fst).mul
      (continuous_b₃.comp continuous_snd)).add (continuous_fst.mul continuous_const)

/-- Joint continuity of the hidden-parameter deformation. -/
theorem continuous_hiddenInterpolation_joint (y : ℝ) :
    Continuous (fun p : ℝ × Network N h₁ h₂ ↦ hiddenInterpolation y p.1 p.2) := by
  rw [continuous_network_iff]
  refine ⟨?_, ?_, ?_, ?_, continuous_const, continuous_const⟩
  · exact continuous_pi fun j ↦ continuous_pi fun i ↦
      (continuous_const.sub continuous_fst).mul
        ((continuous_apply i).comp ((continuous_apply j).comp
          (continuous_W₁.comp continuous_snd)))
  · exact continuous_pi fun j ↦
      (continuous_const.sub continuous_fst).mul
        ((continuous_apply j).comp (continuous_b₁.comp continuous_snd))
  · exact continuous_pi fun q ↦ continuous_pi fun j ↦
      (continuous_const.sub continuous_fst).mul
        ((continuous_apply j).comp ((continuous_apply q).comp
          (continuous_W₂.comp continuous_snd)))
  · exact continuous_pi fun q ↦
      (continuous_const.sub continuous_fst).mul
        ((continuous_apply q).comp (continuous_b₂.comp continuous_snd))

theorem outputInterpolation_mem (samples : Fin k → Point N) (y t : ℝ)
    (net : Network N h₁ h₂) (hnet : net ∈ ConstantLabelSet samples y) :
    outputInterpolation y t net ∈ ConstantLabelSet samples y := by
  intro q
  rw [eval_outputInterpolation, hnet q]
  ring

theorem hiddenInterpolation_mem (samples : Fin k → Point N) (y t : ℝ)
    (net : Network N h₁ h₂) :
    hiddenInterpolation y t net ∈ ConstantLabelSet samples y := by
  intro q
  exact eval_hiddenInterpolation y t net (samples q)

theorem constantCenter_mem (samples : Fin k → Point N) (y : ℝ) :
    constantCenter y ∈ ConstantLabelSet (h₁ := h₁) (h₂ := h₂) samples y := by
  simpa [constantCenter] using
    hiddenInterpolation_mem samples y 1 (constantCenter (N := N) (h₁ := h₁) (h₂ := h₂) y)

theorem joinedIn_outputInterpolation (samples : Fin k → Point N) (y : ℝ)
    (net : Network N h₁ h₂) (hnet : net ∈ ConstantLabelSet samples y) :
    JoinedIn (ConstantLabelSet samples y) net (outputInterpolation y 1 net) := by
  apply JoinedIn.ofLine (continuous_outputInterpolation y net).continuousOn
      (outputInterpolation_zero y net) rfl
  rintro _ ⟨t, _, rfl⟩
  exact outputInterpolation_mem samples y t net hnet

theorem joinedIn_hiddenInterpolation (samples : Fin k → Point N) (y : ℝ)
    (net : Network N h₁ h₂) :
    JoinedIn (ConstantLabelSet samples y) (outputInterpolation y 1 net) (constantCenter y) := by
  apply JoinedIn.ofLine (continuous_hiddenInterpolation y net).continuousOn
      (hiddenInterpolation_zero y net) (hiddenInterpolation_one y net)
  rintro _ ⟨t, _, rfl⟩
  exact hiddenInterpolation_mem samples y t net

/-- Every constant-label empirical fiber is path connected, for arbitrary
input dimension, hidden widths, and finite sample count (including zero). -/
theorem isPathConnected_constantLabelSet (samples : Fin k → Point N) (y : ℝ) :
    IsPathConnected (ConstantLabelSet (h₁ := h₁) (h₂ := h₂) samples y) := by
  refine ⟨constantCenter y, constantCenter_mem samples y, ?_⟩
  intro net hnet
  exact ((joinedIn_outputInterpolation samples y net hnet).trans
    (joinedIn_hiddenInterpolation samples y net)).symm

/-- Subtype formulation of the universal path-connectedness theorem. -/
theorem constantLabelFiber_pathConnectedSpace (samples : Fin k → Point N) (y : ℝ) :
    PathConnectedSpace (ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_constantLabelSet samples y)

private def outputEndMap (samples : Fin k → Point N) (y : ℝ) :
    C(ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y,
      ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y) where
  toFun net := ⟨outputInterpolation y 1 net.1,
    outputInterpolation_mem samples y 1 net.1 net.2⟩
  continuous_toFun := ((continuous_outputInterpolation_joint y).comp
      (continuous_const.prod_mk continuous_subtype_val)).subtype_mk _

private def outputFiberHomotopy (samples : Fin k → Point N) (y : ℝ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id (ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y))
      (outputEndMap samples y) where
  toFun p := ⟨outputInterpolation y p.1 p.2.1,
    outputInterpolation_mem samples y p.1 p.2.1 p.2.2⟩
  continuous_toFun := ((continuous_outputInterpolation_joint y).comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left net := Subtype.ext (outputInterpolation_zero y net.1)
  map_one_left _ := rfl

private def hiddenFiberHomotopy (samples : Fin k → Point N) (y : ℝ) :
    ContinuousMap.Homotopy (outputEndMap samples y)
      (ContinuousMap.const _
        (⟨constantCenter y, constantCenter_mem samples y⟩ :
          ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y)) where
  toFun p := ⟨hiddenInterpolation y p.1 p.2.1,
    hiddenInterpolation_mem samples y p.1 p.2.1⟩
  continuous_toFun := ((continuous_hiddenInterpolation_joint y).comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left net := Subtype.ext (hiddenInterpolation_zero y net.1)
  map_one_left net := Subtype.ext (hiddenInterpolation_one y net.1)

/-- Strong form: every finite constant-label empirical fiber is globally
contractible to the zero-hidden-parameter network with output bias `y`. -/
theorem constantLabelFiber_contractibleSpace (samples : Fin k → Point N) (y : ℝ) :
    ContractibleSpace
      (ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨constantCenter y, constantCenter_mem samples y⟩, ?_⟩
  exact ⟨(outputFiberHomotopy samples y).trans (hiddenFiberHomotopy samples y)⟩

/-! ## The all-input fiber of a constant function -/

/-- Networks representing the constant function `x ↦ y` on every real input. -/
def ConstantFunctionSet (y : ℝ) : Set (Network N h₁ h₂) :=
  {net | ∀ x, net.eval x = y}

/-- The all-input realization fiber of the constant function, with the
ordinary subspace topology inherited from network parameter space. -/
abbrev ConstantFunctionFiber (y : ℝ) :=
  ↥(ConstantFunctionSet (N := N) (h₁ := h₁) (h₂ := h₂) y)

@[simp] theorem mem_constantFunctionSet (y : ℝ) (net : Network N h₁ h₂) :
    net ∈ ConstantFunctionSet y ↔ ∀ x, net.eval x = y :=
  Iff.rfl

theorem outputInterpolation_mem_constantFunctionSet (y t : ℝ)
    (net : Network N h₁ h₂) (hnet : net ∈ ConstantFunctionSet y) :
    outputInterpolation y t net ∈ ConstantFunctionSet y := by
  intro x
  rw [eval_outputInterpolation, hnet x]
  ring

theorem hiddenInterpolation_mem_constantFunctionSet (y t : ℝ)
    (net : Network N h₁ h₂) :
    hiddenInterpolation y t net ∈ ConstantFunctionSet y := by
  intro x
  exact eval_hiddenInterpolation y t net x

theorem constantCenter_mem_constantFunctionSet (y : ℝ) :
    constantCenter y ∈
      ConstantFunctionSet (N := N) (h₁ := h₁) (h₂ := h₂) y := by
  intro x
  simp [Network.eval, constantCenter]

private def constantFunctionOutputEndMap (y : ℝ) :
    C(ConstantFunctionFiber (N := N) (h₁ := h₁) (h₂ := h₂) y,
      ConstantFunctionFiber (N := N) (h₁ := h₁) (h₂ := h₂) y) where
  toFun net := ⟨outputInterpolation y 1 net.1,
    outputInterpolation_mem_constantFunctionSet y 1 net.1 net.2⟩
  continuous_toFun := ((continuous_outputInterpolation_joint y).comp
      (continuous_const.prod_mk continuous_subtype_val)).subtype_mk _

private def constantFunctionOutputHomotopy (y : ℝ) :
    ContinuousMap.Homotopy
      (ContinuousMap.id
        (ConstantFunctionFiber (N := N) (h₁ := h₁) (h₂ := h₂) y))
      (constantFunctionOutputEndMap y) where
  toFun p := ⟨outputInterpolation y p.1 p.2.1,
    outputInterpolation_mem_constantFunctionSet y p.1 p.2.1 p.2.2⟩
  continuous_toFun := ((continuous_outputInterpolation_joint y).comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left net := Subtype.ext (outputInterpolation_zero y net.1)
  map_one_left _ := rfl

private def constantFunctionHiddenHomotopy (y : ℝ) :
    ContinuousMap.Homotopy (constantFunctionOutputEndMap y)
      (ContinuousMap.const _
        (⟨constantCenter y, constantCenter_mem_constantFunctionSet y⟩ :
          ConstantFunctionFiber (N := N) (h₁ := h₁) (h₂ := h₂) y)) where
  toFun p := ⟨hiddenInterpolation y p.1 p.2.1,
    hiddenInterpolation_mem_constantFunctionSet y p.1 p.2.1⟩
  continuous_toFun := ((continuous_hiddenInterpolation_joint y).comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left net := Subtype.ext (hiddenInterpolation_zero y net.1)
  map_one_left net := Subtype.ext (hiddenInterpolation_one y net.1)

/-- The all-input realization fiber of every constant scalar function is
contractible, for arbitrary input dimension and hidden widths.  The same
two-stage deformation as for finite constant labels works at every input
simultaneously. -/
theorem constantFunctionFiber_contractibleSpace (y : ℝ) :
    ContractibleSpace
      (ConstantFunctionFiber (N := N) (h₁ := h₁) (h₂ := h₂) y) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨constantCenter y, constantCenter_mem_constantFunctionSet y⟩, ?_⟩
  exact ⟨(constantFunctionOutputHomotopy y).trans
    (constantFunctionHiddenHomotopy y)⟩

/-! ## Exact shape of a one-observation empirical fiber -/

/-- Replace only the scalar output bias by zero. -/
def zeroOutputBias (net : Network N h₁ h₂) : Network N h₁ h₂ where
  W₁ := net.W₁
  b₁ := net.b₁
  W₂ := net.W₂
  b₂ := net.b₂
  w₃ := net.w₃
  b₃ := 0

/-- Change only the output bias so that the network takes value `y` at `x`. -/
def fitOneObservation (x : Point N) (y : ℝ) (net : Network N h₁ h₂) :
    Network N h₁ h₂ where
  W₁ := net.W₁
  b₁ := net.b₁
  W₂ := net.W₂
  b₂ := net.b₂
  w₃ := net.w₃
  b₃ := y - (zeroOutputBias net).eval x

/-- The parameter hyperplane on which the scalar output bias vanishes. -/
def ZeroOutputBiasSet : Set (Network N h₁ h₂) :=
  {net | net.b₃ = 0}

/-- All network parameter arrays except the single scalar output bias. -/
abbrev OutputBiasFreeParameterSpace (N h₁ h₂ : ℕ) :=
  (Fin h₁ → Fin N → ℝ) × (Fin h₁ → ℝ) ×
    (Fin h₂ → Fin h₁ → ℝ) × (Fin h₂ → ℝ) × (Fin h₂ → ℝ)

/-- Networks satisfying one scalar observation. -/
def OneObservationSet (x : Point N) (y : ℝ) : Set (Network N h₁ h₂) :=
  {net | net.eval x = y}

@[simp] theorem eval_zeroOutputBias (net : Network N h₁ h₂) (x : Point N) :
    (zeroOutputBias net).eval x = net.eval x - net.b₃ := by
  unfold Network.eval zeroOutputBias
  ring

@[simp] theorem eval_fitOneObservation (x : Point N) (y : ℝ)
    (net : Network N h₁ h₂) :
    (fitOneObservation x y net).eval x = y := by
  simp [Network.eval, fitOneObservation, zeroOutputBias]

@[simp] theorem zeroOutputBias_fitOneObservation (x : Point N) (y : ℝ)
    (net : Network N h₁ h₂) :
    zeroOutputBias (fitOneObservation x y net) = zeroOutputBias net := by
  cases net
  rfl

theorem fitOneObservation_zeroOutputBias_of_mem (x : Point N) (y : ℝ)
    (net : Network N h₁ h₂) (hnet : net ∈ OneObservationSet x y) :
    fitOneObservation x y (zeroOutputBias net) = net := by
  cases net with
  | mk W₁ b₁ W₂ b₂ w₃ b₃ =>
      simp only [OneObservationSet, Set.mem_setOf_eq] at hnet
      simp only [fitOneObservation, zeroOutputBias]
      congr
      unfold Network.eval at hnet ⊢
      simp only
      linarith

theorem zeroOutputBias_eq_self_of_mem (net : Network N h₁ h₂)
    (hnet : net ∈ ZeroOutputBiasSet) :
    zeroOutputBias net = net := by
  cases net
  simp only [ZeroOutputBiasSet, Set.mem_setOf_eq] at hnet
  simp [zeroOutputBias, hnet]

theorem continuous_zeroOutputBias :
    Continuous (zeroOutputBias : Network N h₁ h₂ → Network N h₁ h₂) := by
  rw [continuous_network_iff]
  exact ⟨continuous_W₁, continuous_b₁, continuous_W₂, continuous_b₂,
    continuous_w₃, continuous_const⟩

theorem continuous_fitOneObservation (x : Point N) (y : ℝ) :
    Continuous (fitOneObservation x y : Network N h₁ h₂ → Network N h₁ h₂) := by
  rw [continuous_network_iff]
  refine ⟨continuous_W₁, continuous_b₁, continuous_W₂, continuous_b₂,
    continuous_w₃, ?_⟩
  exact continuous_const.sub
    (continuous_eval x |>.comp continuous_zeroOutputBias)

/-- The zero-output-bias hyperplane is literally the product of the other
five parameter arrays. -/
def zeroOutputBiasFiberHomeomorphParameters :
    ↥(ZeroOutputBiasSet (N := N) (h₁ := h₁) (h₂ := h₂)) ≃ₜ
      OutputBiasFreeParameterSpace N h₁ h₂ where
  toFun net := ⟨net.1.W₁, net.1.b₁, net.1.W₂, net.1.b₂, net.1.w₃⟩
  invFun p := ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, 0⟩, rfl⟩
  left_inv net := by
    apply Subtype.ext
    cases net with
    | mk net hnet =>
        cases net
        simp only [ZeroOutputBiasSet, Set.mem_setOf_eq] at hnet
        simp [hnet]
  right_inv p := by
    rcases p with ⟨W₁, b₁, W₂, b₂, w₃⟩
    rfl
  continuous_toFun :=
    (continuous_W₁.comp continuous_subtype_val).prod_mk
      ((continuous_b₁.comp continuous_subtype_val).prod_mk
        ((continuous_W₂.comp continuous_subtype_val).prod_mk
          ((continuous_b₂.comp continuous_subtype_val).prod_mk
            (continuous_w₃.comp continuous_subtype_val))))
  continuous_invFun := by
    apply Continuous.subtype_mk
    rw [continuous_network_iff]
    exact ⟨continuous_fst, continuous_fst.comp continuous_snd,
      continuous_fst.comp (continuous_snd.comp continuous_snd),
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)),
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)),
      continuous_const⟩

/-- A single scalar observation removes exactly one free output-bias
coordinate: its empirical parameter fiber is homeomorphic to the hyperplane
where the output bias is fixed to zero. -/
def oneObservationFiberHomeomorphZeroOutputBias (x : Point N) (y : ℝ) :
    ↥(OneObservationSet (h₁ := h₁) (h₂ := h₂) x y) ≃ₜ
      ↥(ZeroOutputBiasSet (N := N) (h₁ := h₁) (h₂ := h₂)) where
  toFun net := ⟨zeroOutputBias net.1, rfl⟩
  invFun net := ⟨fitOneObservation x y net.1, eval_fitOneObservation x y net.1⟩
  left_inv net := Subtype.ext (fitOneObservation_zeroOutputBias_of_mem
    x y net.1 net.2)
  right_inv net := Subtype.ext ((zeroOutputBias_fitOneObservation x y net.1).trans
    (zeroOutputBias_eq_self_of_mem net.1 net.2))
  continuous_toFun := continuous_zeroOutputBias.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun :=
    (continuous_fitOneObservation x y).comp continuous_subtype_val |>.subtype_mk _

/-- Exact parameter-product description of a one-observation empirical
fiber.  Its ordinary real dimension is therefore the total number of network
parameters minus one. -/
def oneObservationFiberHomeomorphParameters (x : Point N) (y : ℝ) :
    ↥(OneObservationSet (h₁ := h₁) (h₂ := h₂) x y) ≃ₜ
      OutputBiasFreeParameterSpace N h₁ h₂ :=
  (oneObservationFiberHomeomorphZeroOutputBias x y).trans
    zeroOutputBiasFiberHomeomorphParameters

/-- The empirical maximum fiber on the selected inputs.  Unlike `Fiber.ExactSet`,
this imposes equality only at the `k` listed samples. -/
def MaximumSampleSet (samples : Fin k → Point N) [NeZero N] :
    Set (Network N h₁ h₂) :=
  {net | ∀ q, net.eval (samples q) = Maximum N (samples q)}

/-- Subtype of networks fitting `Maximum N` on the selected samples. -/
abbrev MaximumSampleFiber (samples : Fin k → Point N) [NeZero N] :=
  ↥(MaximumSampleSet (h₁ := h₁) (h₂ := h₂) samples)

@[simp] theorem mem_maximumSampleSet (samples : Fin k → Point N) [NeZero N]
    (net : Network N h₁ h₂) :
    net ∈ MaximumSampleSet samples ↔
      ∀ q, net.eval (samples q) = Maximum N (samples q) :=
  Iff.rfl

/-- Samples on one common level of `Maximum` turn the empirical maximum fiber
exactly into a constant-label fiber. -/
theorem maximumSampleSet_eq_constantLabelSet_of_commonLevel
    (samples : Fin k → Point N) [NeZero N] (y : ℝ)
    (hlevel : ∀ q, Maximum N (samples q) = y) :
    MaximumSampleSet (h₁ := h₁) (h₂ := h₂) samples =
      ConstantLabelSet samples y := by
  ext net
  constructor
  · intro h q
    rw [← hlevel q]
    exact h q
  · intro h q
    rw [hlevel q]
    exact h q

/-- Consequently, every finite collection of inputs on one `Maximum` level
has a contractible empirical maximum fiber, for every pair of hidden widths. -/
theorem maximumSampleFiber_contractibleSpace_of_commonLevel
    (samples : Fin k → Point N) [NeZero N] (y : ℝ)
    (hlevel : ∀ q, Maximum N (samples q) = y) :
    ContractibleSpace
      (MaximumSampleFiber (h₁ := h₁) (h₂ := h₂) samples) := by
  letI : ContractibleSpace
      (ConstantLabelFiber (h₁ := h₁) (h₂ := h₂) samples y) :=
    constantLabelFiber_contractibleSpace samples y
  exact (Homeomorph.setCongr
    (maximumSampleSet_eq_constantLabelSet_of_commonLevel samples y hlevel)).contractibleSpace

/-- Main `4-6-3` comparison: any two canonical all-input exact parameter
points are joined by an actual network-parameter path inside every finite
sampled-maximum fiber whose sample points lie on one common maximum level.
This is a statement about the unquotiented parameter space. -/
theorem max4_6_3_exact_points_joined_of_common_sample_level
    (samples : Fin k → Point 4) (y : ℝ)
    (hlevel : ∀ q, Maximum 4 (samples q) = y)
    (net₀ net₁ : Fiber.ExactFiber 4 6 3) :
    JoinedIn (MaximumSampleSet samples) net₀.1 net₁.1 := by
  rw [maximumSampleSet_eq_constantLabelSet_of_commonLevel samples y hlevel]
  apply (isPathConnected_constantLabelSet samples y).joinedIn
  · intro q
    rw [Fiber.exactFiber_eval net₀ (samples q), hlevel q]
  · intro q
    rw [Fiber.exactFiber_eval net₁ (samples q), hlevel q]

end FiniteSampleFiber
end MaxCaterpillar

#check @MaxCaterpillar.FiniteSampleFiber.eval_outputInterpolation
#check @MaxCaterpillar.FiniteSampleFiber.isPathConnected_constantLabelSet
#check @MaxCaterpillar.FiniteSampleFiber.constantLabelFiber_contractibleSpace
#check @MaxCaterpillar.FiniteSampleFiber.constantFunctionFiber_contractibleSpace
#check @MaxCaterpillar.FiniteSampleFiber.oneObservationFiberHomeomorphZeroOutputBias
#check @MaxCaterpillar.FiniteSampleFiber.oneObservationFiberHomeomorphParameters
#check @MaxCaterpillar.FiniteSampleFiber.maximumSampleFiber_contractibleSpace_of_commonLevel
#check @MaxCaterpillar.FiniteSampleFiber.max4_6_3_exact_points_joined_of_common_sample_level

#print axioms MaxCaterpillar.FiniteSampleFiber.eval_outputInterpolation
#print axioms MaxCaterpillar.FiniteSampleFiber.isPathConnected_constantLabelSet
#print axioms MaxCaterpillar.FiniteSampleFiber.constantLabelFiber_contractibleSpace
#print axioms MaxCaterpillar.FiniteSampleFiber.constantFunctionFiber_contractibleSpace
#print axioms MaxCaterpillar.FiniteSampleFiber.oneObservationFiberHomeomorphZeroOutputBias
#print axioms MaxCaterpillar.FiniteSampleFiber.oneObservationFiberHomeomorphParameters
#print axioms MaxCaterpillar.FiniteSampleFiber.maximumSampleFiber_contractibleSpace_of_commonLevel
#print axioms MaxCaterpillar.FiniteSampleFiber.max4_6_3_exact_points_joined_of_common_sample_level
