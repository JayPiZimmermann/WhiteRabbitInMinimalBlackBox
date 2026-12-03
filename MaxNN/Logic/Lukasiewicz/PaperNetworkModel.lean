import MaxNN.Logic.Lukasiewicz.ClippedNetwork
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Bridge to the paper's layered computational-graph model

Zhang--Bölcskei define a scalar network as a finite layered DAG with positive
layer widths, complete adjacency between consecutive levels, a unique output
node, and one affine map between each consecutive pair of levels.  The paper's
depth is the number of affine maps.  The repository's `ReLUNet m 1 k` instead
indexes the number `k` of hidden layers, so its paper depth is `k + 1`.

This file makes that convention bridge explicit.  `PaperArchitecture` builds
the actual finite node and edge types of the complete layered graph.  The
`rhoTrace` and `sigmaTrace` recursions independently record the global output
of every layer and are proved to have the advertised architecture and final
canonical evaluation.  Positive-width compatibility is a visible hypothesis:
canonical networks with a zero-width input or hidden layer remain legitimate
repository data, but do not inhabit the paper's graph class.
-/

set_option autoImplicit false

namespace MaxNN.Lukasiewicz

open BigOperators

/-! ## Architecture lists carried by canonical networks -/

namespace RhoModel

/-- Widths of the input, hidden, and output layers. -/
def paperWidths : {m n k : ℕ} → ReLUNet m n k → List ℕ
  | m, n, 0, .affine _ => [m, n]
  | m, _, _ + 1, .layer _ tail => m :: paperWidths tail

@[simp] theorem paperWidths_affine {m n : ℕ} (T : Affine m n) :
    paperWidths (ReLUNet.affine T) = [m, n] := rfl

@[simp] theorem paperWidths_layer {m h n k : ℕ} (T : Affine m h)
    (tail : ReLUNet h n k) :
    paperWidths (ReLUNet.layer T tail) = m :: paperWidths tail := rfl

theorem paperWidths_length : ∀ {m n k : ℕ} (N : ReLUNet m n k),
    (paperWidths N).length = k + 2 := by
  intro m n k N
  induction N with
  | affine => rfl
  | layer _ _ ih =>
      simp only [paperWidths_layer, List.length_cons, ih]

theorem paperWidths_head {m n k : ℕ} (N : ReLUNet m n k) :
    (paperWidths N).head? = some m := by
  cases N <;> rfl

theorem paperWidths_ends : ∀ {m n k : ℕ} (N : ReLUNet m n k),
    ∃ pre : List ℕ, paperWidths N = pre ++ [n] := by
  intro m n k N
  induction N with
  | @affine m' n' T => exact ⟨[m'], rfl⟩
  | @layer m' h' n' k' T tail ih =>
      obtain ⟨pre, hp⟩ := ih
      exact ⟨m' :: pre, by rw [paperWidths_layer, hp]; rfl⟩

theorem paperWidths_getLast {m n k : ℕ} (N : ReLUNet m n k) :
    (paperWidths N).getLast? = some n := by
  obtain ⟨pre, hp⟩ := paperWidths_ends N
  rw [hp, List.getLast?_append_cons, List.getLast?_singleton]

/-- The source paper requires every layer, input and output included, to be
nonempty. -/
def PaperCompatible {m n k : ℕ} (N : ReLUNet m n k) : Prop :=
  ∀ d ∈ paperWidths N, 0 < d

theorem paperCompatible_input_pos {m n k : ℕ} {N : ReLUNet m n k}
    (hN : PaperCompatible N) : 0 < m := by
  apply hN m
  cases N <;> simp [paperWidths]

theorem paperCompatible_output_pos {m n k : ℕ} {N : ReLUNet m n k}
    (hN : PaperCompatible N) : 0 < n := by
  obtain ⟨pre, hp⟩ := paperWidths_ends N
  apply hN n
  rw [hp]
  simp

theorem not_paperCompatible_input_zero {n k : ℕ} (N : ReLUNet 0 n k) :
    ¬ PaperCompatible N := by
  intro h
  exact (Nat.not_lt_zero 0) (paperCompatible_input_pos h)

theorem not_paperCompatible_of_zero_mem {m n k : ℕ} (N : ReLUNet m n k)
    (hz : 0 ∈ paperWidths N) : ¬ PaperCompatible N := by
  intro h
  exact (Nat.not_lt_zero 0) (h 0 hz)

end RhoModel

namespace ClippedNet

/-- Widths of a clipped network, under the same hidden-layer convention. -/
def paperWidths : {m n k : ℕ} → ClippedNet m n k → List ℕ
  | m, n, 0, .output _ => [m, n]
  | m, _, _ + 1, .layer _ tail => m :: tail.paperWidths

@[simp] theorem paperWidths_output {m n : ℕ} (T : Affine m n) :
    (ClippedNet.output T).paperWidths = [m, n] := rfl

@[simp] theorem paperWidths_layer {m h n k : ℕ} (T : Affine m h)
    (tail : ClippedNet h n k) :
    (ClippedNet.layer T tail).paperWidths = m :: tail.paperWidths := rfl

theorem paperWidths_length : ∀ {m n k : ℕ} (N : ClippedNet m n k),
    N.paperWidths.length = k + 2 := by
  intro m n k N
  induction N with
  | output => rfl
  | layer _ _ ih =>
      simp only [paperWidths_layer, List.length_cons, ih]

theorem paperWidths_head {m n k : ℕ} (N : ClippedNet m n k) :
    N.paperWidths.head? = some m := by
  cases N <;> rfl

theorem paperWidths_ends : ∀ {m n k : ℕ} (N : ClippedNet m n k),
    ∃ pre : List ℕ, N.paperWidths = pre ++ [n] := by
  intro m n k N
  induction N with
  | @output m' n' T => exact ⟨[m'], rfl⟩
  | @layer m' h' n' k' T tail ih =>
      obtain ⟨pre, hp⟩ := ih
      exact ⟨m' :: pre, by rw [paperWidths_layer, hp]; rfl⟩

theorem paperWidths_getLast {m n k : ℕ} (N : ClippedNet m n k) :
    N.paperWidths.getLast? = some n := by
  obtain ⟨pre, hp⟩ := paperWidths_ends N
  rw [hp, List.getLast?_append_cons, List.getLast?_singleton]

def PaperCompatible {m n k : ℕ} (N : ClippedNet m n k) : Prop :=
  ∀ d ∈ N.paperWidths, 0 < d

theorem paperCompatible_input_pos {m n k : ℕ} {N : ClippedNet m n k}
    (hN : N.PaperCompatible) : 0 < m := by
  apply hN m
  cases N <;> simp [paperWidths]

theorem not_paperCompatible_input_zero {n k : ℕ} (N : ClippedNet 0 n k) :
    ¬ N.PaperCompatible := by
  intro h
  exact (Nat.not_lt_zero 0) (paperCompatible_input_pos h)

theorem not_paperCompatible_of_zero_mem {m n k : ℕ} (N : ClippedNet m n k)
    (hz : 0 ∈ N.paperWidths) : ¬ N.PaperCompatible := by
  intro h
  exact (Nat.not_lt_zero 0) (h 0 hz)

end ClippedNet

/-! ## The paper's actual complete layered graph -/

/-- A positive scalar architecture `(d₀,...,dL)` in the paper's convention.
There are at least two levels (input and output), and the final width is one. -/
structure PaperArchitecture where
  widths : List ℕ
  length_ge_two : 2 ≤ widths.length
  positive : ∀ d ∈ widths, 0 < d
  output_one : widths.getLast? = some 1

namespace PaperArchitecture

/-- A node is a level together with a coordinate at that level. -/
abbrev Node (A : PaperArchitecture) :=
  Σ j : Fin A.widths.length, Fin (A.widths.get j)

/-- Directed edges are exactly all pairs of nodes in consecutive levels. -/
def Edge (A : PaperArchitecture) (u v : A.Node) : Prop :=
  u.1.val + 1 = v.1.val

def level {A : PaperArchitecture} (v : A.Node) : ℕ := v.1.val

def parents {A : PaperArchitecture} (v : A.Node) : Set A.Node :=
  {u | A.Edge u v}

def children {A : PaperArchitecture} (u : A.Node) : Set A.Node :=
  {v | A.Edge u v}

theorem edge_iff_level_succ {A : PaperArchitecture} (u v : A.Node) :
    A.Edge u v ↔ level v = level u + 1 := by
  unfold Edge level
  exact eq_comm

theorem edge_irreflexive (A : PaperArchitecture) : Irreflexive A.Edge := by
  intro v h
  unfold Edge at h
  exact (Nat.ne_of_lt (Nat.lt_succ_self v.1.val)) h.symm

theorem edge_level_lt {A : PaperArchitecture} {u v : A.Node}
    (h : A.Edge u v) : level u < level v := by
  rw [edge_iff_level_succ] at h
  rw [h]
  exact Nat.lt_succ_self _

theorem transGen_edge_level_lt {A : PaperArchitecture} {u v : A.Node}
    (h : Relation.TransGen A.Edge u v) : level u < level v := by
  induction h using Relation.TransGen.trans_induction_on with
  | base h => exact edge_level_lt h
  | ih _ _ ih₁ ih₂ => exact lt_trans ih₁ ih₂

/-- The complete adjacent-level graph is acyclic. -/
theorem acyclic (A : PaperArchitecture) :
    ∀ v : A.Node, ¬ Relation.TransGen A.Edge v v := by
  intro v h
  exact (lt_irrefl _ ) (transGen_edge_level_lt h)

/-- Its node and edge sets are finite. -/
theorem finite_nodes (A : PaperArchitecture) : Finite A.Node := inferInstance

theorem finite_edges (A : PaperArchitecture) :
    Set.Finite {e : A.Node × A.Node | A.Edge e.1 e.2} := Set.toFinite _

theorem widths_ne_nil (A : PaperArchitecture) : A.widths ≠ [] := by
  intro h
  have hlen := A.length_ge_two
  rw [h] at hlen
  exact (Nat.not_succ_le_zero 1) hlen

/-- Paper depth: number of transitions/affine maps, one less than the number
of levels. -/
def depth (A : PaperArchitecture) : ℕ := A.widths.length - 1

def lastLevel (A : PaperArchitecture) : Fin A.widths.length :=
  ⟨A.widths.length - 1,
    Nat.sub_lt (List.length_pos_of_ne_nil A.widths_ne_nil) Nat.zero_lt_one⟩

theorem width_lastLevel (A : PaperArchitecture) :
    A.widths.get A.lastLevel = 1 := by
  have hlast : A.widths.getLast (A.widths_ne_nil) = 1 := by
    have h := A.output_one
    rw [List.getLast?_eq_getLast_of_ne_nil A.widths_ne_nil] at h
    exact Option.some.inj h
  calc
    A.widths.get A.lastLevel = A.widths.getLast A.widths_ne_nil := by
      apply List.get_length_sub_one
    _ = 1 := hlast

/-- The unique scalar output node at the final level. -/
def outputNode (A : PaperArchitecture) : A.Node :=
  ⟨A.lastLevel, ⟨0, by rw [A.width_lastLevel]; exact Nat.zero_lt_one⟩⟩

theorem outputNode_level (A : PaperArchitecture) :
    level A.outputNode = A.depth := rfl

theorem outputNode_unique (A : PaperArchitecture) (v : A.Node)
    (hv : level v = A.depth) : v = A.outputNode := by
  rcases v with ⟨j, i⟩
  have hj : j = A.lastLevel := by
    apply Fin.ext
    exact hv
  subst j
  unfold outputNode
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    apply Fin.ext
    have hi : i.val < 1 :=
      Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq A.width_lastLevel)
    exact Nat.lt_one_iff.mp hi

theorem parents_empty_of_level_zero {A : PaperArchitecture} {v : A.Node}
    (hv : level v = 0) : A.parents v = ∅ := by
  ext u
  constructor
  · intro hu
    change A.Edge u v at hu
    rw [edge_iff_level_succ, hv] at hu
    exact False.elim (Nat.noConfusion hu)
  · intro hu
    exact False.elim (by simpa using hu)

/-- The edge set is nonempty because levels zero and one are both positive. -/
theorem edge_nonempty (A : PaperArchitecture) :
    Set.Nonempty {e : A.Node × A.Node | A.Edge e.1 e.2} := by
  have hlen0 : 0 < A.widths.length :=
    lt_of_lt_of_le Nat.zero_lt_two A.length_ge_two
  have hlen1 : 1 < A.widths.length := A.length_ge_two
  let j0 : Fin A.widths.length := ⟨0, hlen0⟩
  let j1 : Fin A.widths.length := ⟨1, hlen1⟩
  have hw0 : 0 < A.widths.get j0 :=
    A.positive _ (List.get_mem A.widths 0 hlen0)
  have hw1 : 0 < A.widths.get j1 :=
    A.positive _ (List.get_mem A.widths 1 hlen1)
  let u : A.Node := ⟨j0, ⟨0, hw0⟩⟩
  let v : A.Node := ⟨j1, ⟨0, hw1⟩⟩
  exact ⟨(u, v), by change A.Edge u v; rfl⟩

theorem depth_pos (A : PaperArchitecture) : 0 < A.depth := by
  unfold depth
  exact Nat.sub_pos_of_lt (show 1 < A.widths.length from A.length_ge_two)

end PaperArchitecture

/-! ## Canonical networks as paper architectures -/

namespace RhoModel

noncomputable def paperArchitecture {m k : ℕ} (N : ReLUNet m 1 k)
    (hN : PaperCompatible N) : PaperArchitecture where
  widths := paperWidths N
  length_ge_two := by rw [paperWidths_length]; exact Nat.le_add_left 2 k
  positive := hN
  output_one := paperWidths_getLast N

theorem paperArchitecture_depth {m k : ℕ} (N : ReLUNet m 1 k)
    (hN : PaperCompatible N) : (paperArchitecture N hN).depth = k + 1 := by
  unfold paperArchitecture PaperArchitecture.depth
  rw [paperWidths_length]
  simp

end RhoModel

namespace ClippedNet

noncomputable def paperArchitecture {m k : ℕ} (N : ClippedNet m 1 k)
    (hN : N.PaperCompatible) : PaperArchitecture where
  widths := N.paperWidths
  length_ge_two := by rw [paperWidths_length]; exact Nat.le_add_left 2 k
  positive := hN
  output_one := paperWidths_getLast N

theorem paperArchitecture_depth {m k : ℕ} (N : ClippedNet m 1 k)
    (hN : N.PaperCompatible) : (N.paperArchitecture hN).depth = k + 1 := by
  unfold paperArchitecture PaperArchitecture.depth
  rw [paperWidths_length]
  simp

end ClippedNet

/-! ## Local maps and global layer traces -/

/-- A layer output together with its width. -/
structure LayerState where
  width : ℕ
  value : Fin width → ℝ

namespace LayerState

def widths (states : List LayerState) : List ℕ := states.map LayerState.width

end LayerState

/-- The paper's local hidden-node map for a ReLU layer.  Matrix orientation is
`target, source`, exactly `w_{v,u}` in the source. -/
noncomputable def rhoLocal {m h : ℕ} (T : Affine m h)
    (i : Fin h) (x : Fin m → ℝ) : ℝ := relu (T.eval x i)

/-- The local output-node map of a ReLU network is bare affine. -/
noncomputable def rhoOutputLocal {m n : ℕ} (T : Affine m n)
    (i : Fin n) (x : Fin m → ℝ) : ℝ := T.eval x i

/-- Every non-input node of a sigma network, output included, clips its affine
preactivation. -/
noncomputable def sigmaLocal {m n : ℕ} (T : Affine m n)
    (i : Fin n) (x : Fin m → ℝ) : ℝ := (clip (T.eval x i)).real

theorem affine_eval_eq_paper_sum {m n : ℕ} (T : Affine m n)
    (i : Fin n) (x : Fin m → ℝ) :
    T.eval x i = (∑ j, T.A i j * x j) + T.b i := rfl

/-- Global outputs at every level, from input through output, under rho
semantics.  This is the source's recursive global-map definition packaged
layerwise. -/
noncomputable def rhoTrace : {m n k : ℕ} → ReLUNet m n k →
    (Fin m → ℝ) → List LayerState
  | m, n, 0, .affine T, x =>
      [⟨m, x⟩, ⟨n, fun i => rhoOutputLocal T i x⟩]
  | m, _, _ + 1, .layer T tail, x =>
      ⟨m, x⟩ :: rhoTrace tail (fun i => rhoLocal T i x)

@[simp] theorem rhoTrace_affine {m n : ℕ} (T : Affine m n)
    (x : Fin m → ℝ) :
    rhoTrace (ReLUNet.affine T) x =
      [⟨m, x⟩, ⟨n, fun i => rhoOutputLocal T i x⟩] := rfl

@[simp] theorem rhoTrace_layer {m h n k : ℕ} (T : Affine m h)
    (tail : ReLUNet h n k) (x : Fin m → ℝ) :
    rhoTrace (ReLUNet.layer T tail) x =
      ⟨m, x⟩ :: rhoTrace tail (fun i => rhoLocal T i x) := rfl

theorem rhoTrace_widths : ∀ {m n k : ℕ} (N : ReLUNet m n k)
    (x : Fin m → ℝ), LayerState.widths (rhoTrace N x) = RhoModel.paperWidths N := by
  intro m n k N
  induction N with
  | affine T => intro x; rfl
  | layer T tail ih =>
      intro x
      change _ :: LayerState.widths (rhoTrace tail (fun i => rhoLocal T i x)) =
        _ :: RhoModel.paperWidths tail
      rw [ih]

theorem rhoTrace_ends_in_eval : ∀ {m n k : ℕ} (N : ReLUNet m n k)
    (x : Fin m → ℝ), ∃ pre : List LayerState,
      rhoTrace N x = pre ++ [⟨n, N.eval x⟩] := by
  intro m n k N
  induction N with
  | affine T =>
      intro x
      refine ⟨[⟨_, x⟩], ?_⟩
      rw [rhoTrace_affine, ReLUNet.eval_affine]
      rfl
  | layer T tail ih =>
      intro x
      obtain ⟨pre, hp⟩ := ih (fun i => rhoLocal T i x)
      refine ⟨⟨_, x⟩ :: pre, ?_⟩
      rw [rhoTrace_layer, hp, ReLUNet.eval_layer]
      rfl

/-- Global outputs at every level under sigma semantics. -/
noncomputable def sigmaTrace : {m n k : ℕ} → ClippedNet m n k →
    (Fin m → ℝ) → List LayerState
  | m, n, 0, .output T, x =>
      [⟨m, x⟩, ⟨n, fun i => sigmaLocal T i x⟩]
  | m, _, _ + 1, .layer T tail, x =>
      ⟨m, x⟩ :: sigmaTrace tail (fun i => sigmaLocal T i x)

@[simp] theorem sigmaTrace_output {m n : ℕ} (T : Affine m n)
    (x : Fin m → ℝ) :
    sigmaTrace (ClippedNet.output T) x =
      [⟨m, x⟩, ⟨n, fun i => sigmaLocal T i x⟩] := rfl

@[simp] theorem sigmaTrace_layer {m h n k : ℕ} (T : Affine m h)
    (tail : ClippedNet h n k) (x : Fin m → ℝ) :
    sigmaTrace (ClippedNet.layer T tail) x =
      ⟨m, x⟩ :: sigmaTrace tail (fun i => sigmaLocal T i x) := rfl

theorem sigmaTrace_widths : ∀ {m n k : ℕ} (N : ClippedNet m n k)
    (x : Fin m → ℝ), LayerState.widths (sigmaTrace N x) = N.paperWidths := by
  intro m n k N
  induction N with
  | output T => intro x; rfl
  | layer T tail ih =>
      intro x
      change _ :: LayerState.widths (sigmaTrace tail (fun i => sigmaLocal T i x)) =
        _ :: tail.paperWidths
      rw [ih]

theorem sigmaTrace_ends_in_eval : ∀ {m n k : ℕ} (N : ClippedNet m n k)
    (x : Fin m → ℝ), ∃ pre : List LayerState,
      sigmaTrace N x = pre ++ [⟨n, N.eval x⟩] := by
  intro m n k N
  induction N with
  | output T =>
      intro x
      refine ⟨[⟨_, x⟩], ?_⟩
      rw [sigmaTrace_output, ClippedNet.eval_output]
      rfl
  | layer T tail ih =>
      intro x
      obtain ⟨pre, hp⟩ := ih (fun i => sigmaLocal T i x)
      refine ⟨⟨_, x⟩ :: pre, ?_⟩
      rw [sigmaTrace_layer, hp, ClippedNet.eval_layer]
      rfl

/-! ## Paper-facing wrappers -/

structure PaperRhoNetwork (m k : ℕ) where
  net : ReLUNet m 1 k
  compatible : RhoModel.PaperCompatible net

namespace PaperRhoNetwork

def depth {m k : ℕ} (_ : PaperRhoNetwork m k) : ℕ := k + 1

noncomputable def graph {m k : ℕ} (N : PaperRhoNetwork m k) :
    PaperArchitecture := RhoModel.paperArchitecture N.net N.compatible

noncomputable def eval {m k : ℕ} (N : PaperRhoNetwork m k)
    (x : Fin m → ℝ) : ℝ := N.net.eval x 0

theorem graph_depth {m k : ℕ} (N : PaperRhoNetwork m k) :
    N.graph.depth = N.depth := RhoModel.paperArchitecture_depth N.net N.compatible

theorem shallow_iff {m k : ℕ} (N : PaperRhoNetwork m k) :
    N.depth = 1 ↔ k = 0 := by
  unfold depth
  constructor
  · intro h
    have h' : k + 1 = 0 + 1 := by simpa using h
    exact Nat.add_right_cancel h'
  · rintro rfl
    rfl

theorem global_trace_ends_in_eval {m k : ℕ} (N : PaperRhoNetwork m k)
    (x : Fin m → ℝ) : ∃ pre : List LayerState,
    rhoTrace N.net x = pre ++ [⟨1, N.net.eval x⟩] :=
  rhoTrace_ends_in_eval N.net x

end PaperRhoNetwork

structure PaperSigmaNetwork (m k : ℕ) where
  net : ClippedNet m 1 k
  compatible : net.PaperCompatible

namespace PaperSigmaNetwork

def depth {m k : ℕ} (_ : PaperSigmaNetwork m k) : ℕ := k + 1

noncomputable def graph {m k : ℕ} (N : PaperSigmaNetwork m k) :
    PaperArchitecture := N.net.paperArchitecture N.compatible

noncomputable def eval {m k : ℕ} (N : PaperSigmaNetwork m k)
    (x : Fin m → ℝ) : ℝ := N.net.eval x 0

theorem graph_depth {m k : ℕ} (N : PaperSigmaNetwork m k) :
    N.graph.depth = N.depth := N.net.paperArchitecture_depth N.compatible

theorem output_is_clipped {m : ℕ} (T : Affine m 1)
    (hT : (ClippedNet.output T).PaperCompatible) (x : Fin m → ℝ) :
    (PaperSigmaNetwork.mk (.output T) hT).eval x =
      (clip (T.eval x 0)).real := rfl

theorem global_trace_ends_in_eval {m k : ℕ} (N : PaperSigmaNetwork m k)
    (x : Fin m → ℝ) : ∃ pre : List LayerState,
    sigmaTrace N.net x = pre ++ [⟨1, N.net.eval x⟩] :=
  sigmaTrace_ends_in_eval N.net x

end PaperSigmaNetwork

end MaxNN.Lukasiewicz
