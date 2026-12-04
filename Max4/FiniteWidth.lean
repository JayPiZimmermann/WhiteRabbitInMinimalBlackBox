import Max4.Threshold

/-!
# Exact widths for fitting every finite sample

`FitsEveryFiniteSample h₁ h₂` says that every finite `max4`-labelled sample is fitted exactly by
some network of widths `(h₁, h₂)`, chosen after the sample. By `fitsEveryFiniteSample_iff` this
holds exactly when `h₁ ≥ 4` and `h₂ ≥ 2`.

* Sufficiency: the threshold network of `Max4.Threshold`, padded with idle neurons.
* `h₁ ≥ 4` (`four_le_of_fits`). A network has finitely many activation patterns and is affine on
  each, with gradient orthogonal to `ker W₁`. For each `i` the sample contains `4P + 1` points of
  the moment curve `2eᵢ + (t, t², t³, t⁴)`, `0 ≤ t < 1`, where `P` is the number of patterns.
  Five of them share a pattern, and five points of the curve are affinely independent
  (Vandermonde), so that affine branch is `x ↦ xᵢ`. Hence `eᵢ ⊥ ker W₁` for all `i`.
* `h₂ ≥ 2` (`not_fits_width_one`; width `0` pads to `1`). With one second-layer neuron the
  output is either the output bias or a one-hidden-layer network of width `h₁`. Doubling a
  sample by a diagonal translate
  with disjoint labels reduces the claim to `shallow_obstruction`: no one-hidden-layer network
  of width `h` fits `max4` on the explicit sample `obsSample h`. The odd part
  `σ(εs + β) - σ(-εs + β)` of a unit is linear in `s` while `ε|s| ≤ |β|`, and is `εs` plus a
  term independent of `ε` once `ε|s| ≥ |β|`; so its difference between two scales is linear in
  `s` on any set of directions where the unit stays in one regime. The sample has `h + 1`
  frames of three directions `(2h+2, l, 0, 0)` carrying an affine relation, at `h + 1` pairs of
  scales `r^(2n) < r^(2n+1)`. Pigeonhole gives a frame on which the slopes of every unit are
  comparable, then a pair of scales at which every unit is in one regime on the whole frame.
  There the two-scale odd differences of the network satisfy the frame relation, while those
  of `max4 = max (x₀, x₁, 0)` on this slice do not.

Auxiliary declarations live in the namespace `Max4.FiniteWidth`.
-/

namespace Max4

open BigOperators

/-- Every finite `max4`-labelled sample can be fitted exactly at widths `(h₁, h₂)`;
the network may depend on the sample. -/
def FitsEveryFiniteSample (h₁ h₂ : ℕ) : Prop :=
  ∀ S : Finset (Point 4), ∃ net : Network 4 h₁ h₂, ∀ x ∈ S, net.eval x = max4 x

namespace FiniteWidth

/-! ## The first hidden layer needs four neurons -/

section FirstWidth

variable {h₁ h₂ : ℕ}

/-- First-layer pre-activations. -/
noncomputable def pre (net : Network 4 h₁ h₂) (x : Point 4) (j : Fin h₁) : ℝ :=
  (∑ i, net.W₁ j i * x i) + net.b₁ j

/-- Joint activation patterns of the two hidden layers. -/
abbrev Pattern (h₁ h₂ : ℕ) := (Fin h₁ → Bool) × (Fin h₂ → Bool)

/-- The activation pattern of `net` at `x`. -/
noncomputable def pattern (net : Network 4 h₁ h₂) (x : Point 4) : Pattern h₁ h₂ :=
  (fun j => decide (0 ≤ pre net x j),
    fun k => decide (0 ≤ (∑ j, net.W₂ k j * relu (pre net x j)) + net.b₂ k))

/-- `1` for an active and `0` for an inactive neuron. -/
def gate (b : Bool) : ℝ := if b then 1 else 0

theorem relu_eq_gate (t : ℝ) : relu t = gate (decide (0 ≤ t)) * t := by
  by_cases h : 0 ≤ t
  · simp [gate, h, relu_of_nonneg h]
  · simp [gate, h, relu_of_nonpos (le_of_not_le h)]

theorem sum_mul_affine {n m : ℕ} (α : Fin n → ℝ) (W : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (x : Fin m → ℝ) :
    ∑ j, α j * ((∑ k, W j k * x k) + b j) = ∑ k, (∑ j, α j * W j k) * x k + ∑ j, α j * b j := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- On each activation pattern the network is affine, with gradient orthogonal to `ker W₁`. -/
theorem affine_on_pattern (net : Network 4 h₁ h₂) (P : Pattern h₁ h₂) :
    ∃ c : Point 4, ∃ d : ℝ,
      (∀ v : Point 4, (∀ j, ∑ i, net.W₁ j i * v i = 0) → ∑ i, c i * v i = 0) ∧
      ∀ x, pattern net x = P → net.eval x = ∑ i, c i * x i + d := by
  obtain ⟨α, hα⟩ : ∃ α : Fin h₁ → ℝ,
      α = fun j => ∑ k, net.w₃ k * gate (P.2 k) * net.W₂ k j * gate (P.1 j) := ⟨_, rfl⟩
  refine ⟨fun i => ∑ j, α j * net.W₁ j i,
    (∑ j, α j * net.b₁ j) + ((∑ k, net.w₃ k * gate (P.2 k) * net.b₂ k) + net.b₃),
    fun v hv => ?_, fun x hx => ?_⟩
  · simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
  · rw [← add_assoc, ← sum_mul_affine]
    subst hx hα
    have outer : ∀ k, relu ((∑ j, net.W₂ k j * relu (pre net x j)) + net.b₂ k) =
        gate ((pattern net x).2 k) * ((∑ j, net.W₂ k j * relu (pre net x j)) + net.b₂ k) :=
      fun k => relu_eq_gate _
    have inner : ∀ j, relu (pre net x j) = gate ((pattern net x).1 j) * pre net x j :=
      fun j => relu_eq_gate _
    change (∑ k, net.w₃ k * relu ((∑ j, net.W₂ k j * relu (pre net x j)) + net.b₂ k)) +
      net.b₃ = (∑ j, _ * pre net x j) + _
    simp only [outer]
    simp only [inner, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [mul_assoc, add_assoc]

/-- Moment-curve points `2 eᵢ + (t, t², t³, t⁴)`. -/
noncomputable def moment (i : Fin 4) (t : ℝ) : Point 4 :=
  fun k => (if k = i then 2 else 0) + t ^ (k.val + 1)

theorem max4_moment (i : Fin 4) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    max4 (moment i t) = 2 + t ^ (i.val + 1) := by
  obtain ⟨j, hj⟩ := exists_max4_eq (moment i t)
  have hi : moment i t i = 2 + t ^ (i.val + 1) := by simp [moment]
  refine le_antisymm ?_ (hi ▸ le_max4 _ i)
  rw [hj, ← hi]
  by_cases hji : j = i
  · rw [hji]
  · simp only [moment, if_neg hji, if_true, zero_add]
    linarith [pow_le_one (j.val + 1) h0 h1, pow_nonneg h0 (i.val + 1)]

/-- A polynomial `a₀ + Σₖ aₖ t^(k+1)` of degree at most four with five roots has `a = 0`. -/
theorem moment_coeffs_eq_zero {ι : Type*} [Fintype ι] (hι : 4 < Fintype.card ι) {t : ι → ℝ}
    (ht : Function.Injective t) {a₀ : ℝ} {a : Fin 4 → ℝ}
    (h : ∀ q, a₀ + ∑ k, a k * t q ^ (k.val + 1) = 0) : a = 0 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 5) (β := ι) (by simpa using hι)
  have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := Fin.cons a₀ a)
    (ht.comp f.injective) fun q => by simpa [Fin.sum_univ_succ] using h (f q)
  funext k
  simpa using congrFun this k.succ

/-- **The first hidden layer needs four neurons**: `x ↦ W₁ x` is injective on `ℝ⁴`. -/
theorem four_le_of_fits (hfit : FitsEveryFiniteSample h₁ h₂) : 4 ≤ h₁ := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * Fintype.card (Pattern h₁ h₂) + 1 := ⟨_, rfl⟩
  have hK0 : (0 : ℝ) < K := by rw [hK]; positivity
  obtain ⟨net, hnet⟩ :=
    hfit (Finset.univ.image fun z : Fin 4 × Fin K => moment z.1 ((z.2 : ℕ) / K))
  have hker : ∀ v : Point 4, (∀ j, ∑ i, net.W₁ j i * v i = 0) → v = 0 := by
    intro v hv
    funext i
    obtain ⟨P, hP⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
      (f := fun q : Fin K => pattern net (moment i ((q : ℕ) / K))) (n := 4)
      (by rw [Fintype.card_fin, hK, mul_comm]; exact Nat.lt_succ_self _)
    obtain ⟨c, d, hc, hcd⟩ := affine_on_pattern net P
    have hcoef := moment_coeffs_eq_zero
      (ι := Finset.univ.filter fun q : Fin K => pattern net (moment i ((q : ℕ) / K)) = P)
      (by rw [Fintype.card_coe]; exact hP) (t := fun q => ((q : Fin K) : ℕ) / (K : ℝ))
      (fun q q' e => Subtype.ext (Fin.ext (by exact_mod_cast (div_left_inj' hK0.ne').mp e)))
      (a₀ := 2 * c i + d - 2) (a := fun k => c k - if k = i then 1 else 0) fun q => by
        have hq : pattern net (moment i (((q : Fin K) : ℕ) / K)) = P := (Finset.mem_filter.mp q.2).2
        have e := hnet _ (Finset.mem_image.mpr ⟨(i, q), Finset.mem_univ _, rfl⟩)
        rw [hcd _ hq, max4_moment i (by positivity)
          ((div_le_one hK0).mpr (by exact_mod_cast (q : Fin K).2.le))] at e
        simp only [moment, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
          zero_mul] at e ⊢
        linarith
    calc v i = ∑ k, (if k = i then 1 else 0) * v k := by simp
      _ = ∑ k, c k * v k := by simp only [fun k => (sub_eq_zero.mp (congrFun hcoef k)).symm]
      _ = 0 := hc v hv
  have hinj : Function.Injective (Matrix.mulVecLin (net.W₁ : Matrix (Fin h₁) (Fin 4) ℝ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact hker v fun j => by simpa [Matrix.mulVec, Matrix.dotProduct] using congrFun hv j
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

end FirstWidth

/-! ## No one-hidden-layer network of fixed width fits every finite sample -/

/-- A one-hidden-layer network of width `h` with output weights `a` and output bias `c`. -/
noncomputable def shallow {h : ℕ} (W : Fin h → Fin 4 → ℝ) (b a : Fin h → ℝ) (c : ℝ)
    (x : Point 4) : ℝ :=
  (∑ j, a j * relu ((∑ i, W j i * x i) + b j)) + c

theorem relu_odd_of_le {u β : ℝ} (h : |u| ≤ |β|) :
    relu (u + β) - relu (-u + β) = (if 0 < β then 2 else 0) * u := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · rw [abs_of_neg hβ] at h1 h2
    rw [if_neg hβ.not_lt, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]
    ring
  · obtain rfl : u = 0 := abs_nonpos_iff.mp (by simpa using h)
    simp
  · rw [abs_of_pos hβ] at h1 h2
    rw [if_pos hβ, relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
    ring

theorem relu_odd_of_ge {u β : ℝ} (h : |β| ≤ |u|) :
    relu (u + β) - relu (-u + β) = u + (if 0 ≤ u then β else -β) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases le_or_lt 0 u with hu | hu
  · rw [abs_of_nonneg hu] at h1 h2
    rw [if_pos hu, relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]
    ring
  · rw [abs_of_neg hu] at h1 h2
    rw [if_neg hu.not_le, relu_of_nonpos (by linarith), relu_of_nonneg (by linarith)]
    ring

/-- The difference between scales `ε'` and `ε` of the odd part of the unit `σ(εs + β)`. -/
noncomputable def oddDiff (s β ε ε' : ℝ) : ℝ :=
  relu (ε' * s + β) - relu (-(ε' * s) + β) - (relu (ε * s + β) - relu (-(ε * s) + β))

theorem oddDiff_of_small {s β ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (h : ε' * |s| ≤ |β|) :
    oddDiff s β ε ε' = (if 0 < β then 2 else 0) * ((ε' - ε) * s) := by
  have h' : ε * |s| ≤ |β| := (mul_le_mul_of_nonneg_right hεε' (abs_nonneg s)).trans h
  rw [oddDiff, relu_odd_of_le (by rwa [abs_mul, abs_of_pos (hε.trans_le hεε')]),
    relu_odd_of_le (by rwa [abs_mul, abs_of_pos hε])]
  ring

theorem oddDiff_of_large {s β ε ε' : ℝ} (hε : 0 < ε) (hεε' : ε ≤ ε') (h : |β| ≤ ε * |s|) :
    oddDiff s β ε ε' = 1 * ((ε' - ε) * s) := by
  have h' : |β| ≤ ε' * |s| := h.trans (mul_le_mul_of_nonneg_right hεε' (abs_nonneg s))
  rw [oddDiff, relu_odd_of_ge (by rwa [abs_mul, abs_of_pos (hε.trans_le hεε')]),
    relu_odd_of_ge (by rwa [abs_mul, abs_of_pos hε])]
  simp only [mul_nonneg_iff_right_nonneg_of_pos hε,
    mul_nonneg_iff_right_nonneg_of_pos (hε.trans_le hεε')]
  ring

/-- Frame `m`: the integers `-(m+1) < 0 ≤ 2m < 2m+1`; frames are pairwise disjoint. -/
def frame (m : ℕ) : Fin 3 → ℤ := ![-(m + 1), 2 * m, 2 * m + 1]

/-- The affine relation on frame `m`. -/
noncomputable def coef (m : ℕ) : Fin 3 → ℝ := ![-1, 3 * m + 2, -(3 * m + 1)]

theorem frame_inj {m m' : ℕ} {k k' : Fin 3} (h : frame m k = frame m' k') : m = m' := by
  have := (Nat.cast_nonneg m : (0 : ℤ) ≤ m); have := (Nat.cast_nonneg m' : (0 : ℤ) ≤ m')
  revert h
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)) k <;>
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)) k' <;>
  simp only [frame, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> intro h <;>
  exact_mod_cast (by linarith : (m : ℤ) = m')

theorem frame_abs_le {m h : ℕ} (hm : m ≤ h) (k : Fin 3) : |(frame m k : ℝ)| ≤ 2 * h + 1 := by
  have : (m : ℝ) ≤ h := by exact_mod_cast hm
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_le]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)) k <;>
    simp only [frame, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> push_cast <;>
    constructor <;> linarith

theorem coef_sum (m : ℕ) (p q : ℝ) : ∑ k, coef m k * (p + q * (frame m k : ℝ)) = 0 := by
  simp only [Fin.sum_univ_three, coef, frame, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  push_cast
  ring

/-- The frame relation fails for the odd part of `max4` on the sample. -/
theorem coef_defect (m : ℕ) (A : ℝ) :
    ∑ k, coef m k * (A - max (-(frame m k : ℝ)) 0) = m + 1 := by
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp only [Fin.sum_univ_three, coef, frame, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  push_cast
  rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The scale ratio `r = 8(h+1)`. -/
noncomputable def ratio (h : ℕ) : ℝ := 8 * (h + 1)

/-- The point `ε (2h+2, l, 0, 0)`. -/
noncomputable def obsPoint (h : ℕ) (ε : ℝ) (l : ℤ) : Point 4 := ![ε * (2 * h + 2), ε * l, 0, 0]

/-- The four scales `± r^(2n+1), ± r^(2n)` of the pair `n`. -/
noncomputable def obsScale (h n : ℕ) : Fin 4 → ℝ :=
  ![ratio h ^ (2 * n + 1), -ratio h ^ (2 * n + 1), ratio h ^ (2 * n), -ratio h ^ (2 * n)]

/-- The sample: `h + 1` frames at `h + 1` pairs of scales, `12 (h+1)²` points. -/
noncomputable def obsSample (h : ℕ) : Finset (Point 4) :=
  Finset.univ.image fun z : Fin (h + 1) × Fin (h + 1) × Fin 3 × Fin 4 =>
    obsPoint h (obsScale h z.2.1 z.2.2.2) (frame z.1 z.2.2.1)

theorem mem_obsSample {h : ℕ} (m n : Fin (h + 1)) (k : Fin 3) (e : Fin 4) :
    obsPoint h (obsScale h n e) (frame m k) ∈ obsSample h :=
  Finset.mem_image.mpr ⟨(m, n, k, e), Finset.mem_univ _, rfl⟩

theorem max4_obsPoint {h : ℕ} {ε : ℝ} {l : ℤ} (hε : 0 ≤ ε) (hl : |(l : ℝ)| ≤ 2 * h + 1) :
    max4 (obsPoint h ε l) = ε * (2 * h + 2) ∧
      max4 (obsPoint h (-ε) l) = ε * max (-(l : ℝ)) 0 := by
  have e : ∀ δ, max4 (obsPoint h δ l) = max (max (δ * (2 * h + 2)) (δ * l)) (max 0 0) :=
    fun δ => rfl
  have hl' : (l : ℝ) ≤ 2 * h + 2 := by linarith [(abs_le.mp hl).2]
  rw [e, e, max_self, neg_mul, neg_mul, max_eq_left (mul_le_mul_of_nonneg_left hl' hε),
    max_eq_right (neg_le_neg (mul_le_mul_of_nonneg_left hl' hε)), mul_max_of_nonneg _ _ hε,
    mul_neg, mul_zero, max_eq_left (by positivity)]
  exact ⟨rfl, rfl⟩

/-- The slope `wⱼ · (2h+2, l, 0, 0)` of unit `j` along frame direction `l`. -/
noncomputable def slopeAt {h : ℕ} (W : Fin h → Fin 4 → ℝ) (j : Fin h) (l : ℤ) : ℝ :=
  W j 0 * (2 * h + 2) + W j 1 * l

theorem shallow_obsPoint {h : ℕ} (W : Fin h → Fin 4 → ℝ) (b a : Fin h → ℝ) (c t : ℝ) :
    ∃ β : Fin h → ℝ, ∀ ε l, shallow W b a c (fun i => obsPoint h ε l i + t) =
      (∑ j, a j * relu (ε * slopeAt W j l + β j)) + c := by
  refine ⟨fun j => b j + t * ∑ i, W j i, fun ε l => ?_⟩
  simp only [shallow, obsPoint, slopeAt, Fin.sum_univ_four]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  simp
  ring

/-- If each of `h` agents spoils at most one of `h + 1` options, some option is unspoiled. -/
theorem exists_unspoiled {h : ℕ} (spoil : Fin h → Fin (h + 1) → Prop)
    (hspoil : ∀ j m m', spoil j m → spoil j m' → m = m') : ∃ m, ∀ j, ¬ spoil j m := by
  by_contra hcon
  push_neg at hcon
  choose f hf using hcon
  have := Fintype.card_le_of_injective f fun m m' e => hspoil _ _ _ (hf m) (e ▸ hf m')
  simp at this

/-- **No one-hidden-layer network of width `h` fits `max4` on `obsSample h`**, even after a
diagonal translation `x ↦ x + t𝟙` of the inputs and labels. -/
theorem shallow_obstruction {h : ℕ} (W : Fin h → Fin 4 → ℝ) (b a : Fin h → ℝ) (c t : ℝ) :
    ∃ x ∈ obsSample h, shallow W b a c (fun i => x i + t) ≠ max4 x + t := by
  by_contra hfit
  push_neg at hfit
  obtain ⟨β, hβ⟩ := shallow_obsPoint W b a c t
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hr1 : 1 < ratio h := by rw [ratio]; linarith
  have hfr : ∀ (m : Fin (h + 1)) k, |(frame m k : ℝ)| ≤ 2 * h + 1 :=
    fun m => frame_abs_le (Nat.lt_succ_iff.mp m.2)
  -- A frame containing no near-root of any unit: integers within `1/2` of a root of
  -- `l ↦ slopeAt W j l` lie in at most one frame.
  obtain ⟨m, hm⟩ := exists_unspoiled
      (fun j (m : Fin (h + 1)) => ∃ k, 2 * |slopeAt W j (frame m k)| < |W j 1|) <| by
    rintro j m m' ⟨k, hk⟩ ⟨k', hk'⟩
    have h1 : |W j 1| * |((frame m k - frame m' k' : ℤ) : ℝ)| < |W j 1| * 1 := by
      rw [← abs_mul, mul_one]
      calc |W j 1 * ((frame m k - frame m' k' : ℤ) : ℝ)|
          = |slopeAt W j (frame m k) - slopeAt W j (frame m' k')| := by
            rw [slopeAt, slopeAt, Int.cast_sub]; congr 1; ring
        _ ≤ |slopeAt W j (frame m k)| + |slopeAt W j (frame m' k')| := abs_sub _ _
        _ < |W j 1| := by linarith
    have h2 := lt_of_mul_lt_mul_left h1 (abs_nonneg _)
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at h2
    exact Fin.ext (frame_inj (sub_eq_zero.mp (Int.abs_lt_one_iff.mp h2)))
  push_neg at hm
  -- On this frame the slopes of each unit agree up to the factor `ratio h`.
  have hratio : ∀ j k k', |slopeAt W j (frame m k)| ≤ ratio h * |slopeAt W j (frame m k')| := by
    intro j k k'
    have e : slopeAt W j (frame m k) =
        slopeAt W j (frame m k') + W j 1 * ((frame m k : ℝ) - frame m k') := by
      simp only [slopeAt]; ring
    have d : |(frame m k : ℝ) - frame m k'| ≤ 4 * h + 2 := by
      linarith [abs_sub (frame m k : ℝ) (frame m k'), hfr m k, hfr m k']
    calc |slopeAt W j (frame m k)|
        ≤ |slopeAt W j (frame m k')| + |W j 1| * |(frame m k : ℝ) - frame m k'| := by
          rw [e, ← abs_mul]; exact abs_add _ _
      _ ≤ |slopeAt W j (frame m k')| + 2 * |slopeAt W j (frame m k')| * (4 * h + 2) := by
          gcongr; exact hm j k'
      _ ≤ ratio h * |slopeAt W j (frame m k')| := by
          rw [ratio]; nlinarith [abs_nonneg (slopeAt W j (frame m k'))]
  -- A pair of scales at which every unit is in one regime on the whole frame: a unit whose
  -- regime changes inside two different pairs would have slopes differing by `> ratio h`.
  obtain ⟨n, hn⟩ := exists_unspoiled (fun j (n : Fin (h + 1)) =>
      (∃ k, |β j| < ratio h ^ (2 * (n : ℕ) + 1) * |slopeAt W j (frame m k)|) ∧
      (∃ k, ratio h ^ (2 * (n : ℕ)) * |slopeAt W j (frame m k)| < |β j|)) <| by
    have key : ∀ j (n n' : Fin (h + 1)), n < n' →
        (∃ k, |β j| < ratio h ^ (2 * (n : ℕ) + 1) * |slopeAt W j (frame m k)|) →
        (∃ k, ratio h ^ (2 * (n' : ℕ)) * |slopeAt W j (frame m k)| < |β j|) → False := by
      rintro j n n' hnn' ⟨k, hk⟩ ⟨k', hk'⟩
      have hpow : ratio h ^ (2 * (n : ℕ) + 2) ≤ ratio h ^ (2 * (n' : ℕ)) :=
        pow_le_pow_right hr1.le (Nat.mul_le_mul_left 2 hnn')
      have : ratio h ^ (2 * (n : ℕ) + 1) * |slopeAt W j (frame m k)| ≤
          ratio h ^ (2 * (n' : ℕ)) * |slopeAt W j (frame m k')| :=
        calc _ ≤ ratio h ^ (2 * (n : ℕ) + 1) * (ratio h * |slopeAt W j (frame m k')|) := by
              gcongr; exact hratio j k k'
          _ = ratio h ^ (2 * (n : ℕ) + 2) * |slopeAt W j (frame m k')| := by ring
          _ ≤ _ := by gcongr
      exact lt_irrefl _ ((hk.trans_le this).trans hk')
    exact fun j n n' h h' => le_antisymm (not_lt.mp fun hlt => key j n' n hlt h'.1 h.2)
      (not_lt.mp fun hlt => key j n n' hlt h.1 h'.2)
  -- The two-scale odd frame sum vanishes for the network but not for `max4`.
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ratio h ^ (2 * (n : ℕ)) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ratio h ^ (2 * (n : ℕ) + 1) := ⟨_, rfl⟩
  rw [← hε, ← hε'] at hn
  have hε0 : 0 < ε := hε ▸ pow_pos (by linarith) _
  have hεε' : ε < ε' := hε ▸ hε' ▸ pow_lt_pow_right hr1 (Nat.lt_succ_self _)
  have hunit : ∀ j, ∑ k, coef m k * oddDiff (slopeAt W j (frame m k)) (β j) ε ε' = 0 := by
    intro j
    obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ k, oddDiff (slopeAt W j (frame m k)) (β j) ε ε' =
        L * ((ε' - ε) * slopeAt W j (frame m k)) := by
      rcases not_and_or.mp (hn j) with hU | hS
      · push_neg at hU
        exact ⟨_, fun k => oddDiff_of_small hε0 hεε'.le (hU k)⟩
      · push_neg at hS
        exact ⟨_, fun k => oddDiff_of_large hε0 hεε'.le (hS k)⟩
    simp_rw [hL]
    calc ∑ k, coef m k * (L * ((ε' - ε) * slopeAt W j (frame m k)))
        = L * (ε' - ε) * ∑ k, coef m k * (W j 0 * (2 * h + 2) + W j 1 * (frame m k : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [slopeAt]; ring
      _ = 0 := by rw [coef_sum, mul_zero]
  have hpt : ∀ k, ∑ j, a j * oddDiff (slopeAt W j (frame m k)) (β j) ε ε' =
      (ε' - ε) * (2 * h + 2 - max (-(frame m k : ℝ)) 0) := by
    intro k
    have f : ∀ e δ, obsScale h n e = δ → (∑ j, a j * relu (δ * slopeAt W j (frame m k) + β j)) +
        c = max4 (obsPoint h δ (frame m k)) + t := by
      rintro e δ rfl; rw [← hβ]; exact hfit _ (mem_obsSample m n k e)
    have f0 := f 0 ε' hε'.symm
    have f1 := f 1 (-ε') (by rw [hε']; rfl)
    have f2 := f 2 ε hε.symm
    have f3 := f 3 (-ε) (by rw [hε]; rfl)
    rw [(max4_obsPoint (hε0.trans hεε').le (hfr m k)).1] at f0
    rw [(max4_obsPoint (hε0.trans hεε').le (hfr m k)).2] at f1
    rw [(max4_obsPoint hε0.le (hfr m k)).1] at f2
    rw [(max4_obsPoint hε0.le (hfr m k)).2] at f3
    simp only [oddDiff, mul_sub, Finset.sum_sub_distrib, neg_mul] at f1 f3 ⊢
    linarith
  have hsum : ∑ k, coef m k * ((ε' - ε) * (2 * h + 2 - max (-(frame m k : ℝ)) 0)) = 0 := by
    simp_rw [← hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← mul_zero (a j), ← hunit j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hdef : ∑ k, coef m k * ((ε' - ε) * (2 * h + 2 - max (-(frame m k : ℝ)) 0)) =
      (ε' - ε) * ((m : ℕ) + 1) := by
    rw [← coef_defect m (2 * h + 2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have : (0 : ℝ) < (m : ℕ) + 1 := by positivity
  nlinarith

/-! ## The second hidden layer needs two neurons -/

theorem max4_add (x : Point 4) (t : ℝ) : max4 (fun i => x i + t) = max4 x + t := by
  simp only [max4, max_add_add_right]

/-- With one second-layer neuron the output is the output bias or a one-hidden-layer value. -/
theorem eval_width_one {h : ℕ} (net : Network 4 h 1) (x : Point 4) :
    net.eval x = shallow net.W₁ net.b₁ (fun j => net.w₃ 0 * net.W₂ 0 j)
      (net.w₃ 0 * net.b₂ 0 + net.b₃) x ∨ net.eval x = net.b₃ := by
  simp only [Network.eval, shallow, Fin.sum_univ_one]
  rcases le_total 0 ((∑ j, net.W₂ 0 j * relu ((∑ i, net.W₁ j i * x i) + net.b₁ j)) + net.b₂ 0)
    with hz | hz
  · left
    rw [relu_of_nonneg hz, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
    ring
  · right
    rw [relu_of_nonpos hz]
    ring

/-- **Widths `(h, 1)` do not fit every finite sample.** On `obsSample h` and a diagonal
translate of it with disjoint labels, the output bias is wrong on one copy; there the unique
second-layer neuron is active and the network is one-hidden-layer. -/
theorem not_fits_width_one (h : ℕ) : ¬ FitsEveryFiniteSample h 1 := by
  intro hfit
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + 2 * ∑ x in obsSample h, |max4 x| := ⟨_, rfl⟩
  obtain ⟨net, hnet⟩ := hfit (obsSample h ∪ (obsSample h).image fun x i => x i + t)
  have bias : ∀ τ x,
      (fun i => x i + τ) ∈ obsSample h ∪ (obsSample h).image (fun x i => x i + t) →
      shallow net.W₁ net.b₁ (fun j => net.w₃ 0 * net.W₂ 0 j) (net.w₃ 0 * net.b₂ 0 + net.b₃)
        (fun i => x i + τ) ≠ max4 x + τ → net.b₃ = max4 x + τ := by
    intro τ x hmem hne
    have e := hnet _ hmem
    rw [max4_add] at e
    rcases eval_width_one net (fun i => x i + τ) with e' | e'
    · exact absurd (e'.symm.trans e) hne
    · rw [← e', e]
  obtain ⟨x₁, hx₁, h₁⟩ := shallow_obstruction net.W₁ net.b₁ (fun j => net.w₃ 0 * net.W₂ 0 j)
    (net.w₃ 0 * net.b₂ 0 + net.b₃) 0
  obtain ⟨x₂, hx₂, h₂⟩ := shallow_obstruction net.W₁ net.b₁ (fun j => net.w₃ 0 * net.W₂ 0 j)
    (net.w₃ 0 * net.b₂ 0 + net.b₃) t
  have e₁ := bias 0 x₁ (by simp only [add_zero]; exact Finset.mem_union_left _ hx₁) h₁
  have e₂ := bias t x₂ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx₂)) h₂
  have s₁ := Finset.single_le_sum (fun x _ => abs_nonneg (max4 x)) hx₁
  have s₂ := Finset.single_le_sum (fun x _ => abs_nonneg (max4 x)) hx₂
  linarith [le_abs_self (max4 x₁), neg_abs_le_self (max4 x₂)]

end FiniteWidth

/-! ## Main theorem -/

/-- **Exact widths for finite samples.** Two-hidden-layer ReLU networks of widths `(h₁, h₂)` fit
every finite `max4`-labelled sample (the network chosen after the sample) if and only if
`h₁ ≥ 4` and `h₂ ≥ 2`. -/
theorem fitsEveryFiniteSample_iff (h₁ h₂ : ℕ) :
    FitsEveryFiniteSample h₁ h₂ ↔ 4 ≤ h₁ ∧ 2 ≤ h₂ := by
  refine ⟨fun hfit => ⟨FiniteWidth.four_le_of_fits hfit, ?_⟩, fun ⟨h1, h2⟩ S => ?_⟩
  · by_contra h2
    refine FiniteWidth.not_fits_width_one h₁ fun S => ?_
    obtain ⟨net, hnet⟩ := hfit S
    obtain ⟨net', e⟩ := net.exists_widen le_rfl (Nat.lt_succ_iff.mp (not_le.mp h2))
    exact ⟨net', fun x hx => by rw [e]; exact hnet x hx⟩
  · obtain ⟨L, hL, -⟩ := fits_every_finite_sample S
    obtain ⟨net, e⟩ := (threshold L).exists_widen h1 h2
    exact ⟨net, fun x hx => by rw [e]; exact hL x hx⟩

end Max4
