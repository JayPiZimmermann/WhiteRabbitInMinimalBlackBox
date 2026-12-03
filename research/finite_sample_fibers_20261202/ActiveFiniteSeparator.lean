import research.finite_sample_fibers_20261202.FinitePointSeparator
import research.finite_sample_fibers_20261202.OffSampleClampJet
import Mathlib.Tactic

/-!
# A two-gate finite separator which is affine at the query

The flat two-sided penalty used by the first same-`(6,3)` jet construction has
zero derivative near its center.  The two-ReLU expression below instead
vanishes at the query, agrees locally with its affine probe, and is strictly
positive on every finitely separated sample point.

This supplies a missing local direction at tied queries.  It does not by
itself solve the zero-value jet problem, because a sign-changing local surgery
still consumes two second-hidden-layer neurons.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators Filter Frontier

def activeFiniteSeparator {N : ℕ} (w : Point N) (b C : ℝ)
    (x : Point N) : ℝ :=
  relu (jetProbe w b x + C) - C +
    2 * relu (-jetProbe w b x - (1 / 4 : ℝ))

theorem activeFiniteSeparator_eq_probe
    {N : ℕ} (w : Point N) (b C : ℝ) (x : Point N)
    (hleft : -C ≤ jetProbe w b x)
    (hright : -(1 / 4 : ℝ) ≤ jetProbe w b x) :
    activeFiniteSeparator w b C x = jetProbe w b x := by
  rw [activeFiniteSeparator,
    relu_of_nonneg (by linarith : 0 ≤ jetProbe w b x + C),
    relu_of_nonpos (by linarith : -jetProbe w b x - (1 / 4 : ℝ) ≤ 0)]
  ring

theorem activeFiniteSeparator_pos_of_separated
    {N : ℕ} (w : Point N) (b C : ℝ) (x : Point N)
    (hC : |jetProbe w b x| < C)
    (hsep : 1 ≤ |jetProbe w b x|) :
    0 < activeFiniteSeparator w b C x := by
  rcases le_total 0 (jetProbe w b x) with ht | ht
  · have ht1 : 1 ≤ jetProbe w b x := by
      simpa [abs_of_nonneg ht] using hsep
    rw [activeFiniteSeparator,
      relu_of_nonneg (by linarith [(abs_lt.mp hC).1] :
        0 ≤ jetProbe w b x + C),
      relu_of_nonpos (by linarith : -jetProbe w b x - (1 / 4 : ℝ) ≤ 0)]
    linarith
  · have ht1 : jetProbe w b x ≤ -1 := by
      have := hsep
      rw [abs_of_nonpos ht] at this
      linarith
    have habs : -jetProbe w b x < C := by
      simpa [abs_of_nonpos ht] using hC
    rw [activeFiniteSeparator,
      relu_of_nonneg (by linarith [habs] :
        0 ≤ jetProbe w b x + C),
      relu_of_nonneg (by linarith : 0 ≤ -jetProbe w b x - (1 / 4 : ℝ))]
    linarith

theorem eventually_activeFiniteSeparator_eq_probe
    {N : ℕ} (w : Point N) (b C : ℝ) (z : Point N)
    (hC : 0 < C) (hz : jetProbe w b z = 0) :
    activeFiniteSeparator w b C =ᶠ[nhds z] jetProbe w b := by
  have hleft : ∀ᶠ x in nhds z, -C < jetProbe w b x := by
    have hz' : -C < jetProbe w b z := by rw [hz]; linarith
    exact continuousAt_const.eventually_lt
      (continuous_jetProbe w b).continuousAt hz'
  have hright : ∀ᶠ x in nhds z, -(1 / 4 : ℝ) < jetProbe w b x := by
    have hz' : -(1 / 4 : ℝ) < jetProbe w b z := by rw [hz]; norm_num
    exact continuousAt_const.eventually_lt
      (continuous_jetProbe w b).continuousAt hz'
  filter_upwards [hleft, hright] with x hxleft hxright
  exact activeFiniteSeparator_eq_probe w b C x hxleft.le hxright.le

/-- Every point outside a finite sample admits an active two-gate separator:
it is zero at the query, locally affine there, and strictly positive on the
entire sample. -/
theorem exists_activeFiniteSeparator {N : ℕ}
    (S : Finset (Point N)) (z : Point N) (hzS : z ∉ S) :
    ∃ (w : Point N) (b C : ℝ),
      0 < C ∧ jetProbe w b z = 0 ∧
      (∀ x ∈ S, 0 < activeFiniteSeparator w b C x) ∧
      activeFiniteSeparator w b C =ᶠ[nhds z] jetProbe w b := by
  classical
  obtain ⟨w, b, hz, hsep⟩ := exists_affine_finite_point_separator S z hzS
  let C : ℝ := 1 + ∑ x in S, |jetProbe w b x|
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ x in S, |jetProbe w b x| :=
      Finset.sum_nonneg fun x _ => abs_nonneg _
    dsimp only [C]
    linarith
  have hbound : ∀ x ∈ S, |jetProbe w b x| < C := by
    intro x hx
    have hterm : |jetProbe w b x| ≤ ∑ y in S, |jetProbe w b y| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (jetProbe w b y)) hx
    dsimp only [C]
    linarith
  refine ⟨w, b, C, hC, ?_, ?_, eventually_activeFiniteSeparator_eq_probe w b C z hC ?_⟩
  · simpa [jetProbe, mul_comm] using hz
  · intro x hx
    exact activeFiniteSeparator_pos_of_separated w b C x (hbound x hx)
      (by simpa [jetProbe, mul_comm] using hsep x hx)
  · simpa [jetProbe, mul_comm] using hz

def coordinateStep {N : ℕ} (z : Point N) (j : Fin N) : Point N :=
  z + (Pi.single j (1 : ℝ) : Point N)

@[simp] theorem coordinateStep_apply_same {N : ℕ} (z : Point N) (j : Fin N) :
    coordinateStep z j j = z j + 1 := by
  simp [coordinateStep]

theorem coordinateStep_ne {N : ℕ} (z : Point N) (j : Fin N) :
    coordinateStep z j ≠ z := by
  intro h
  have hj := congrFun h j
  simp [coordinateStep] at hj

theorem jetProbe_coordinateStep {N : ℕ} (w : Point N) (b : ℝ)
    (z : Point N) (j : Fin N) :
    jetProbe w b (coordinateStep z j) = jetProbe w b z + w j := by
  classical
  have hsingle : (∑ i : Fin N, w i * (Pi.single j (1 : ℝ) : Point N) i) = w j := by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro i _ hne
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  simp only [jetProbe, coordinateStep, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, hsingle]
  ring

/-- Raw affine-separator version of the coordinate-forcing construction.  It
retains the unit sample margin needed by active two-gate coefficient formulas.
-/
theorem exists_affine_finite_point_separator_forcing_coordinate {N : ℕ}
    (S : Finset (Point N)) (z : Point N) (hzS : z ∉ S) (j : Fin N) :
    ∃ (w : Point N) (b : ℝ),
      jetProbe w b z = 0 ∧ w j ≠ 0 ∧
      ∀ x ∈ S, 1 ≤ |jetProbe w b x| := by
  classical
  let z' : Point N := coordinateStep z j
  have hzne : z ≠ z' := (coordinateStep_ne z j).symm
  have hzinsert : z ∉ insert z' S := by
    simp [hzne, hzS]
  obtain ⟨w, b, hcenter, hmargin⟩ :=
    exists_affine_finite_point_separator (insert z' S) z hzinsert
  have hcenter' : jetProbe w b z = 0 := by
    simpa [jetProbe, mul_comm] using hcenter
  have hstep : 1 ≤ |jetProbe w b z'| :=
    hmargin z' (Finset.mem_insert_self z' S)
  have hw : w j ≠ 0 := by
    intro hw
    have hzero : jetProbe w b z' = 0 := by
      rw [show z' = coordinateStep z j from rfl,
        jetProbe_coordinateStep, hcenter', hw, add_zero]
    rw [hzero, abs_zero] at hstep
    linarith
  refine ⟨w, b, hcenter', hw, ?_⟩
  intro x hx
  simpa [jetProbe, mul_comm] using hmargin x (Finset.mem_insert_of_mem hx)

/-- The active separator can be chosen with a nonzero coefficient in any
specified coordinate direction.  Insert `z+e_j` into the separated finite
set; positivity there rules out a zero `j`-th probe coefficient. -/
theorem exists_activeFiniteSeparator_with_coordinate {N : ℕ}
    (S : Finset (Point N)) (z : Point N) (hzS : z ∉ S) (j : Fin N) :
    ∃ (w : Point N) (b C : ℝ),
      0 < C ∧ jetProbe w b z = 0 ∧ w j ≠ 0 ∧
      (∀ x ∈ S, 0 < activeFiniteSeparator w b C x) ∧
      activeFiniteSeparator w b C =ᶠ[nhds z] jetProbe w b := by
  classical
  let z' : Point N := coordinateStep z j
  have hzne : z ≠ z' := (coordinateStep_ne z j).symm
  have hzinsert : z ∉ insert z' S := by
    simp [hzne, hzS]
  obtain ⟨w, b, C, hC, hcenter, hpos, hlocal⟩ :=
    exists_activeFiniteSeparator (insert z' S) z hzinsert
  have hz'pos : 0 < activeFiniteSeparator w b C z' :=
    hpos z' (Finset.mem_insert_self z' S)
  have hwj : w j ≠ 0 := by
    intro hw
    have hprobe' : jetProbe w b z' = 0 := by
      rw [show z' = coordinateStep z j from rfl, jetProbe_coordinateStep,
        hcenter, hw, add_zero]
    have hsep' : activeFiniteSeparator w b C z' = 0 := by
      rw [activeFiniteSeparator_eq_probe w b C z' (by rw [hprobe']; linarith)
        (by rw [hprobe']; norm_num), hprobe']
    linarith
  refine ⟨w, b, C, hC, hcenter, hwj, ?_, hlocal⟩
  intro x hx
  exact hpos x (Finset.mem_insert_of_mem hx)

#check @activeFiniteSeparator_eq_probe
#check @activeFiniteSeparator_pos_of_separated
#check @eventually_activeFiniteSeparator_eq_probe
#check @exists_activeFiniteSeparator
#check @exists_affine_finite_point_separator_forcing_coordinate
#check @exists_activeFiniteSeparator_with_coordinate
#print axioms exists_activeFiniteSeparator
#print axioms exists_affine_finite_point_separator_forcing_coordinate
#print axioms exists_activeFiniteSeparator_with_coordinate

end MaxCaterpillar.FiniteSampleFiber
