import research.finite_sample_fibers_20261202.Core
import Mathlib.Topology.Connected.PathConnected

/-!
# The finite-fiber consequence of Nguyen's connected-sublevel theorem

Nguyen's Theorem 5.1 proves connectedness of every empirical-loss sublevel
under architectural and activation hypotheses.  This file isolates the exact
logical step from that conclusion to connectedness of the zero empirical
squared-loss fiber.  It does **not** formalize the width theorem itself.

The empty-set convention needs care.  Nguyen calls a set connected when every
two of its points can be joined by a continuous curve, which is vacuous for the
empty set.  We define the corresponding empty-set-tolerant path notion below;
Mathlib's `IsPathConnected` additionally requires nonemptiness.  Thus an
attained interpolation target is needed for the final path-connected result.
-/

set_option autoImplicit false

namespace MaxCaterpillar
namespace FiniteSampleFiber
namespace Nguyen

open BigOperators Set

variable {N h₁ h₂ : ℕ}

/-- Empty-set-tolerant path connectedness.  This matches the pairwise-path
formulation in Nguyen's Definition 2.6 exactly, including its vacuous empty
case. -/
def IsPathPreconnected {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y

theorem IsPathPreconnected.isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPathPreconnected S) : IsPreconnected S := by
  rcases eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  · have hpath : IsPathConnected S := ⟨x, hx, fun {_} hy ↦ hS x hx _ hy⟩
    exact (IsPathConnected.isConnected hpath).isPreconnected

/-- The exact fiber of the indexed finite evaluation map.  The index type is
the paper's finite training-sample index, while repeated input points remain
allowed at this generic bridge layer. -/
def IndexedFiniteSampleSet {ι : Type*}
    (sample : ι → Point N) (label : ι → ℝ) : Set (Network N h₁ h₂) :=
  {net | ∀ i, net.eval (sample i) = label i}

/-- The zero sublevel set of the unnormalized empirical squared loss. -/
def EmpiricalSquaredZeroSublevel {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ) : Set (Network N h₁ h₂) :=
  {net | empiricalSumSquaredLoss sample label net ≤ 0}

theorem empiricalSumSquaredLoss_nonneg {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ) (net : Network N h₁ h₂) :
    0 ≤ empiricalSumSquaredLoss sample label net := by
  unfold empiricalSumSquaredLoss
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (net.eval (sample i) - label i)

/-- For squared loss, the zero sublevel is exactly the finite evaluation
fiber.  Both directions are proved from the loss formula. -/
theorem empiricalSquaredZeroSublevel_eq_indexedFiniteSampleSet
    {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ) :
    EmpiricalSquaredZeroSublevel (h₁ := h₁) (h₂ := h₂) sample label =
      IndexedFiniteSampleSet sample label := by
  ext net
  constructor
  · intro hnet
    have hzero : empiricalSumSquaredLoss sample label net = 0 :=
      le_antisymm hnet (empiricalSumSquaredLoss_nonneg sample label net)
    exact (empiricalSumSquaredLoss_eq_zero_iff sample label net).mp hzero
  · intro hnet
    have hzero : empiricalSumSquaredLoss sample label net = 0 :=
      (empiricalSumSquaredLoss_eq_zero_iff sample label net).mpr hnet
    exact hzero.le

/-- The exact consequence of the connected-sublevel conclusion used for a
finite squared-loss fiber.  The hypothesis is the conclusion furnished by
Nguyen's architectural theorem, rather than a hidden assumption that this
repository's two-hidden-layer ReLU architecture satisfies that theorem. -/
theorem indexedFiniteSampleSet_isPathPreconnected_of_all_sublevels
    {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ)
    (hsublevels : ∀ α : ℝ,
      IsPathPreconnected
        {net : Network N h₁ h₂ | empiricalSumSquaredLoss sample label net ≤ α}) :
    IsPathPreconnected
      (IndexedFiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample label) := by
  rw [← empiricalSquaredZeroSublevel_eq_indexedFiniteSampleSet sample label]
  exact hsublevels 0

/-- If the finite target is attained, Nguyen's pairwise-path conclusion makes
the exact finite evaluation fiber path connected in Mathlib's convention. -/
theorem indexedFiniteSampleSet_isPathConnected_of_all_sublevels
    {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ)
    (hsublevels : ∀ α : ℝ,
      IsPathPreconnected
        {net : Network N h₁ h₂ | empiricalSumSquaredLoss sample label net ≤ α})
    (net₀ : Network N h₁ h₂)
    (hfit : ∀ i, net₀.eval (sample i) = label i) :
    IsPathConnected
      (IndexedFiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample label) := by
  refine (isPathConnected_iff).2 ⟨⟨net₀, hfit⟩, ?_⟩
  exact indexedFiniteSampleSet_isPathPreconnected_of_all_sublevels sample label hsublevels

/-- The ordinary topological connectedness corollary of the stronger
pairwise-path statement. -/
theorem indexedFiniteSampleSet_isConnected_of_all_sublevels
    {ι : Type*} [Fintype ι]
    (sample : ι → Point N) (label : ι → ℝ)
    (hsublevels : ∀ α : ℝ,
      IsPathPreconnected
        {net : Network N h₁ h₂ | empiricalSumSquaredLoss sample label net ≤ α})
    (net₀ : Network N h₁ h₂)
    (hfit : ∀ i, net₀.eval (sample i) = label i) :
    IsConnected
      (IndexedFiniteSampleSet (h₁ := h₁) (h₂ := h₂) sample label) :=
  (indexedFiniteSampleSet_isPathConnected_of_all_sublevels
    sample label hsublevels net₀ hfit).isConnected

#check @empiricalSquaredZeroSublevel_eq_indexedFiniteSampleSet
#check @IsPathPreconnected.isPreconnected
#check @indexedFiniteSampleSet_isPathPreconnected_of_all_sublevels
#check @indexedFiniteSampleSet_isPathConnected_of_all_sublevels
#check @indexedFiniteSampleSet_isConnected_of_all_sublevels

#print axioms empiricalSquaredZeroSublevel_eq_indexedFiniteSampleSet
#print axioms IsPathPreconnected.isPreconnected
#print axioms indexedFiniteSampleSet_isPathPreconnected_of_all_sublevels
#print axioms indexedFiniteSampleSet_isPathConnected_of_all_sublevels
#print axioms indexedFiniteSampleSet_isConnected_of_all_sublevels

end Nguyen
end FiniteSampleFiber
end MaxCaterpillar
