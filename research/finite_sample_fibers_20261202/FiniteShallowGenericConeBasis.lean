import MaxCaterpillar.Frontier.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# A generic finite odd-part frame for MAX3

The two-scale shallow-limit argument only needs a finite family of directions
on which a single linear form cannot agree with the odd part of MAX3. Start
from the three coordinate vectors: the odd part is one on each, but two on
their sum, so additivity fails. This failure persists on an open neighborhood.
Inside it we avoid any prescribed finite family of central hyperplanes, both
at each frame vector and at their sum.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Set Topology
open Frontier

variable {ι : Type*} [Fintype ι]

abbrev MaxThreeOddFrame := Fin 3 → Point 3

def maxThreeOddPart (x : Point 3) : ℝ :=
  Maximum 3 x - Maximum 3 (-x)

def maxThreeFrameSum (B : MaxThreeOddFrame) : Point 3 :=
  ∑ i, B i

def maxThreeOddFrameGap (B : MaxThreeOddFrame) : ℝ :=
  maxThreeOddPart (maxThreeFrameSum B) - ∑ i, maxThreeOddPart (B i)

def standardMaxThreeOddFrame : MaxThreeOddFrame :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

private theorem continuous_maximum_three : Continuous (Maximum 3) := by
  rw [show Maximum 3 = fun x : Point 3 => max (max (x 0) (x 1)) (x 2) by
    funext x
    exact Maximum_three x]
  exact ((continuous_apply 0).max (continuous_apply 1)).max
    (continuous_apply 2)

theorem continuous_maxThreeOddPart : Continuous maxThreeOddPart := by
  exact continuous_maximum_three.sub
    (continuous_maximum_three.comp continuous_neg)

theorem continuous_maxThreeFrameSum : Continuous maxThreeFrameSum := by
  unfold maxThreeFrameSum
  exact continuous_finset_sum _ fun i _ => continuous_apply i

theorem continuous_maxThreeOddFrameGap : Continuous maxThreeOddFrameGap := by
  apply (continuous_maxThreeOddPart.comp continuous_maxThreeFrameSum).sub
  exact continuous_finset_sum _ fun i _ =>
    continuous_maxThreeOddPart.comp (continuous_apply i)

@[simp] theorem maxThreeOddFrameGap_standard :
    maxThreeOddFrameGap standardMaxThreeOddFrame = -1 := by
  norm_num [maxThreeOddFrameGap, maxThreeFrameSum, maxThreeOddPart,
    standardMaxThreeOddFrame, Maximum_three, Fin.sum_univ_succ]

def frameCoordinateProbe (u : Point 3) (i : Fin 3) :
    MaxThreeOddFrame →ₗ[ℝ] ℝ where
  toFun B := lin u (B i)
  map_add' B C := by simp [lin_add_right]
  map_smul' t B := by simp [lin_smul_right]

def frameSumProbe (u : Point 3) : MaxThreeOddFrame →ₗ[ℝ] ℝ where
  toFun B := lin u (maxThreeFrameSum B)
  map_add' B C := by
    simp only [maxThreeFrameSum, Pi.add_apply, Finset.sum_add_distrib,
      lin_add_right, map_add]
  map_smul' t B := by
    simp only [maxThreeFrameSum, Pi.smul_apply, ← Finset.smul_sum,
      lin_smul_right, RingHom.id_apply, smul_eq_mul]

private theorem exists_coordinate_ne_zero {u : Point 3} (hu : u ≠ 0) :
    ∃ k, u k ≠ 0 := by
  by_contra h
  push_neg at h
  apply hu
  funext k
  exact h k

theorem frameCoordinateProbe_ne_zero {u : Point 3} (hu : u ≠ 0) (i : Fin 3) :
    frameCoordinateProbe u i ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_coordinate_ne_zero hu
  intro hp
  have heval := LinearMap.congr_fun hp (Pi.single i (unitVec k))
  simp [frameCoordinateProbe, lin_unitVec] at heval
  exact hk heval

theorem frameSumProbe_ne_zero {u : Point 3} (hu : u ≠ 0) :
    frameSumProbe u ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_coordinate_ne_zero hu
  intro hp
  have heval := LinearMap.congr_fun hp (fun _ : Fin 3 => unitVec k)
  change lin u (maxThreeFrameSum (fun _ : Fin 3 => unitVec k)) = 0 at heval
  have hsum : maxThreeFrameSum (fun _ : Fin 3 => unitVec k) =
      (3 : ℝ) • unitVec k := by
    funext r
    simp [maxThreeFrameSum, Fin.sum_univ_succ, unitVec]
  rw [hsum, lin_smul_right, lin_unitVec] at heval
  apply hk
  linarith

def maxThreeFrameProbe (u : ι → Point 3) :
    (ι × (Fin 3 ⊕ Fin 1)) → MaxThreeOddFrame →ₗ[ℝ] ℝ
  | (j, Sum.inl i) => frameCoordinateProbe (u j) i
  | (j, Sum.inr _) => frameSumProbe (u j)

theorem maxThreeFrameProbe_ne_zero (u : ι → Point 3)
    (hu : ∀ j, u j ≠ 0) : ∀ q, maxThreeFrameProbe u q ≠ 0 := by
  rintro ⟨j, i | i⟩
  · exact frameCoordinateProbe_ne_zero (hu j) i
  · exact frameSumProbe_ne_zero (hu j)

private theorem exists_nonzero_value
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) (hf : f ≠ 0) : ∃ v, f v ≠ 0 := by
  by_contra h
  push_neg at h
  apply hf
  ext v
  exact h v

private theorem dense_linearMap_ne_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →ₗ[ℝ] ℝ) (hf : f ≠ 0) : Dense {x | f x ≠ 0} := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : f x ≠ 0
  · exact ⟨x, Metric.mem_ball_self hε, hx⟩
  · have hx0 : f x = 0 := not_ne_iff.mp hx
    obtain ⟨v, hv⟩ := exists_nonzero_value f hf
    let denom : ℝ := ‖v‖ + 1
    have hdenom : 0 < denom := by
      dsimp [denom]
      positivity
    let t : ℝ := ε / denom
    have ht : 0 < t := div_pos hε hdenom
    refine ⟨x + t • v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x + t • v - x = t • v := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have htdenom : t * denom = ε := by
        dsimp [t]
        field_simp [ne_of_gt hdenom]
      calc
        t * ‖v‖ < t * denom := by
          apply mul_lt_mul_of_pos_left _ ht
          dsimp [denom]
          linarith
        _ = ε := htdenom
    · change f (x + t • v) ≠ 0
      rw [map_add, map_smul, hx0, zero_add]
      exact mul_ne_zero ht.ne' hv

theorem dense_maxThreeOddFrames_avoiding
    (u : ι → Point 3) (hu : ∀ j, u j ≠ 0) :
    Dense {B : MaxThreeOddFrame |
      (∀ j i, lin (u j) (B i) ≠ 0) ∧
      ∀ j, lin (u j) (maxThreeFrameSum B) ≠ 0} := by
  classical
  let I := ι × (Fin 3 ⊕ Fin 1)
  let U : I → Set MaxThreeOddFrame := fun q =>
    {B | maxThreeFrameProbe u q B ≠ 0}
  have hopen : ∀ q, IsOpen (U q) := by
    intro q
    exact ((maxThreeFrameProbe u q).continuous_of_finiteDimensional).isOpen_preimage
      {z : ℝ | z ≠ 0} isOpen_ne
  have hdense : ∀ q, Dense (U q) := by
    intro q
    exact dense_linearMap_ne_zero (maxThreeFrameProbe u q)
      (maxThreeFrameProbe_ne_zero u hu q)
  have hfinite : ∀ s : Finset I, Dense (⋂ q ∈ s, U q) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hqs ih =>
        rw [Finset.set_biInter_insert]
        exact (hdense q).inter_of_isOpen_left ih (hopen q)
  have hall : Dense (⋂ q, U q) := by
    simpa using hfinite Finset.univ
  have heq : {B : MaxThreeOddFrame |
      (∀ j i, lin (u j) (B i) ≠ 0) ∧
      ∀ j, lin (u j) (maxThreeFrameSum B) ≠ 0} = ⋂ q, U q := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro ⟨hcoord, hsum⟩ ⟨j, i | i⟩
      · exact hcoord j i
      · exact hsum j
    · intro h
      constructor
      · intro j i
        exact h (j, Sum.inl i)
      · intro j
        exact h (j, Sum.inr 0)
  rwa [heq]

theorem exists_generic_maxThree_odd_frame
    (u : ι → Point 3) (hu : ∀ j, u j ≠ 0) :
    ∃ B : MaxThreeOddFrame,
      (∀ j i, lin (u j) (B i) ≠ 0) ∧
      (∀ j, lin (u j) (maxThreeFrameSum B) ≠ 0) ∧
      maxThreeOddPart (maxThreeFrameSum B) ≠
        ∑ i, maxThreeOddPart (B i) := by
  let gapSet : Set MaxThreeOddFrame := {B | maxThreeOddFrameGap B ≠ 0}
  have hopen : IsOpen gapSet :=
    continuous_maxThreeOddFrameGap.isOpen_preimage {z : ℝ | z ≠ 0} isOpen_ne
  have hstandard : standardMaxThreeOddFrame ∈ gapSet := by
    change maxThreeOddFrameGap standardMaxThreeOddFrame ≠ 0
    rw [maxThreeOddFrameGap_standard]
    norm_num
  obtain ⟨B, hclean, hgap⟩ :=
    (dense_maxThreeOddFrames_avoiding u hu).inter_nhds_nonempty
      (hopen.mem_nhds hstandard)
  refine ⟨B, hclean.1, hclean.2, ?_⟩
  simpa only [gapSet, Set.mem_setOf_eq, maxThreeOddFrameGap, sub_ne_zero] using hgap

#check @exists_generic_maxThree_odd_frame
#check @dense_maxThreeOddFrames_avoiding
#check maxThreeOddFrameGap_standard

#print axioms exists_generic_maxThree_odd_frame
#print axioms dense_maxThreeOddFrames_avoiding
#print axioms maxThreeOddFrameGap_standard

end MaxCaterpillar.FiniteSampleFiber
