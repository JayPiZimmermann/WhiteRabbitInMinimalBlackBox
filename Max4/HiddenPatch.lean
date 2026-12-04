import Max4.Threshold

/-!
# Hidden affine patches at widths `(6,3)`

For every finite sample `S`, query `z ∉ S`, value `o` and gradient `g`, some `(6,3)` network
fits `max4` on `S`, keeps the `max4` germ at every unique-winner sample point, and equals
`o + g · (x - z)` near `z` (`exists_hidden_patch`).

Fix a linear form `ℓ = w · (x - z)` that vanishes nowhere on `S` (`exists_separator`) and a
threshold `L` below the relevant coordinates. After permuting coordinates (`Patch.of_perm`),
either `z₀` is the unique maximum or `z₀ = z₁ = max4 z`.

* Unique maximum (`routerNet`): with the threshold pairs `A, B` and routers `p± = σ(ρ ± Mℓ)`,
  `F = σ(B - A) + σ(A - p₋) + σ(A - p₊) + L`. On `S` one router vanishes and the other exceeds
  `A`, so `F = max(A, B) + L = max4` nearby. Near `z` both copies of `A` are active, and
  `F = 2A - p₋ - p₊ + L` is the prescribed affine map.
* Tied maximum (`rampNet`): the pair `(x₀, x₁)` becomes two capped ramps
  `σ(u) - σ(u - b) + σ(v) - σ(v - a)`, pushed in opposite directions by `Mq`, where
  `q = C(x₀ - x₁) + ℓ` has the sign of `x₀ - x₁` on `S`. On `S` one ramp is full and the other
  empty, which selects a largest of `x₀, x₁`; near `z` both are linear and add up to the
  prescribed slope. Their overflow switches a constant correction on near `z` and off on `S`.
-/

namespace Max4

open BigOperators Filter Matrix

/-- `s` has a unique largest coordinate. -/
def UniqueWinner (s : Point 4) : Prop := ∃ i, ∀ j, j ≠ i → s j < s i

namespace HiddenPatch

/-- The conclusion of `exists_hidden_patch`. -/
def Patch (S : Finset (Point 4)) (z : Point 4) (o : ℝ) (g : Point 4) : Prop :=
  ∃ net : Network 4 6 3, (∀ x ∈ S, net.eval x = max4 x) ∧
    (∀ s ∈ S, UniqueWinner s → net.eval =ᶠ[nhds s] max4) ∧
    net.eval =ᶠ[nhds z] fun x => o + ∑ i, g i * (x i - z i)

/-! ## Elementary facts -/

/-- The linear form `v · (x - z)`. -/
def lin (v z x : Point 4) : ℝ := ∑ i, v i * (x i - z i)

theorem lin_eq (v z x : Point 4) : lin v z x = v ⬝ᵥ x - v ⬝ᵥ z := by
  simp only [lin, dotProduct, mul_sub, Finset.sum_sub_distrib]

theorem lin_self (v z : Point 4) : lin v z z = 0 := by simp [lin]

theorem continuous_lin (v z : Point 4) : Continuous (lin v z) :=
  continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).sub continuous_const)

/-- A threshold pair `σ(x_i - x_j) + σ(x_j - L)`. -/
noncomputable def pr (L : ℝ) (i j : Fin 4) (x : Point 4) : ℝ := relu (x i - x j) + relu (x j - L)

theorem continuous_pr (L : ℝ) (i j : Fin 4) : Continuous (pr L i j) :=
  (continuous_relu.comp ((continuous_apply i).sub (continuous_apply j))).add
    (continuous_relu.comp ((continuous_apply j).sub continuous_const))

theorem pr_nonneg (L : ℝ) (i j : Fin 4) (x : Point 4) : 0 ≤ pr L i j x :=
  add_nonneg (relu_nonneg _) (relu_nonneg _)

theorem pr_eq {L : ℝ} {i j : Fin 4} {x : Point 4} (h : L ≤ x j) :
    pr L i j x = max (x i) (x j) - L := by
  rw [pr, relu_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total (x i) (x j) with h' | h'
  · rw [relu_of_nonpos (sub_nonpos.mpr h'), max_eq_right h']; ring
  · rw [relu_of_nonneg (sub_nonneg.mpr h'), max_eq_left h']; ring

theorem relu_sub_add (a b : ℝ) : relu (a - b) + b = max a b := by
  rw [relu, ← max_add_add_right, zero_add, sub_add_cancel, max_comm]

/-- Strict positivity of a continuous function persists near a point. -/
theorem ev_pos {f : Point 4 → ℝ} {p : Point 4} (hf : Continuous f) (h : 0 < f p) :
    ∀ᶠ x in nhds p, 0 < f x :=
  (hf.tendsto p).eventually (lt_mem_nhds h)

theorem eval_eq {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) (x : Point 4) : net.eval x =
    (∑ k, net.w₃ k * relu ((∑ j, net.W₂ k j * relu (net.W₁ j ⬝ᵥ x + net.b₁ j)) + net.b₂ k)) +
      net.b₃ := rfl

/-- **Separator.** Some hyperplane through `z` avoids every point of a finite set `S ∌ z`. -/
theorem exists_separator (S : Finset (Point 4)) {z : Point 4} (hz : z ∉ S) :
    ∃ w : Point 4, ∀ s ∈ S, lin w z s ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨w, hw⟩ := ih (fun h => hz (Finset.mem_insert_of_mem h))
    have ha : lin (a - z) z a ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h : a = z => hz (h ▸ Finset.mem_insert_self a S)
      exact (Finset.sum_pos' (fun j _ => mul_self_nonneg (a j - z j))
        ⟨i, Finset.mem_univ _, mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩).ne'
    -- tilt `w` towards `a - z`, avoiding finitely many bad tilts
    obtain ⟨t, ht⟩ := Infinite.exists_not_mem_finset
      ((insert a S).image fun s => -lin w z s / lin (a - z) z s)
    refine ⟨w + t • (a - z), fun s hs h => ?_⟩
    have hl : lin (w + t • (a - z)) z s = lin w z s + t * lin (a - z) z s := by
      simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [hl] at h
    by_cases hd : lin (a - z) z s = 0
    · rw [hd, mul_zero, add_zero] at h
      exact hw s ((Finset.mem_insert.mp hs).resolve_left (by rintro rfl; exact ha hd)) h
    · exact ht (Finset.mem_image.mpr ⟨s, hs, by rw [div_eq_iff hd]; linarith⟩)

/-- One scale `M` makes `M |f|` dominate `K` on a finite set where `f ≠ 0`. -/
theorem exists_scale {α : Type*} (S : Finset α) (f K : α → ℝ) (hf : ∀ s ∈ S, f s ≠ 0) :
    ∃ M : ℝ, ∀ s ∈ S, K s < M * |f s| := by
  refine ⟨∑ s in S, |K s| / |f s| + 1, fun s hs => ?_⟩
  have h0 : 0 < |f s| := abs_pos.mpr (hf s hs)
  have h1 : |K s| / |f s| ≤ ∑ s in S, |K s| / |f s| :=
    Finset.single_le_sum (f := fun s => |K s| / |f s|)
      (fun t _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hs
  calc K s ≤ |K s| / |f s| * |f s| := by rw [div_mul_cancel _ h0.ne']; exact le_abs_self _
    _ < _ := mul_lt_mul_of_pos_right (by linarith) h0

/-- Dropping a coordinate `j` that is dominated by another coordinate `k` at `s` does not change
`max4` at `s`, nor its germ if `s` has a unique winner. -/
theorem drop {f m : Point 4 → ℝ} {s : Point 4} {j k : Fin 4} (hm : Continuous m)
    (hmax : ∀ x, max4 x = max (x j) (m x)) (hjk : j ≠ k) (hk : s k ≤ m s) (hs : s j ≤ s k)
    (hf : f =ᶠ[nhds s] m) : f s = max4 s ∧ (UniqueWinner s → f =ᶠ[nhds s] max4) := by
  refine ⟨by rw [hf.self_of_nhds, hmax, max_eq_right (hs.trans hk)], fun ⟨i, hi⟩ => ?_⟩
  have hji : j ≠ i := by rintro rfl; exact (hi k hjk.symm).not_le hs
  have hsi := hi j hji
  have hm' : s j < m s := by
    have := le_max4 s i
    rw [hmax] at this
    exact hsi.trans_le ((le_max_iff.mp this).resolve_left hsi.not_le)
  filter_upwards [hf, ev_pos (hm.sub (continuous_apply j)) (sub_pos.mpr hm')] with x hx hx'
  rw [hx, hmax, max_eq_right (sub_pos.mp hx').le]

/-! ## Unique maximum at `z₀`: the carrier router -/

/-- The router offset `(2z₀ - L - o)/2 + (x₀ - z₀) - g · (x - z)/2`. -/
noncomputable def rho (z g : Point 4) (o L : ℝ) (x : Point 4) : ℝ :=
  (2 * z 0 - L - o) / 2 + (x 0 - z 0) - lin g z x / 2

theorem continuous_rho (z g : Point 4) (o L : ℝ) : Continuous (rho z g o L) :=
  (continuous_const.add ((continuous_apply 0).sub continuous_const)).sub
    ((continuous_lin g z).div_const 2)

/-- The carrier router `σ(B - A) + σ(A - σ(ρ - Mℓ)) + σ(A - σ(ρ + Mℓ)) + L`. -/
noncomputable def routerNet (z g w : Point 4) (o L M : ℝ) : Network 4 6 3 where
  W₁ := ![Pi.single 0 1 - Pi.single 1 1, Pi.single 1 1, Pi.single 2 1 - Pi.single 3 1,
    Pi.single 3 1, Pi.single 0 1 - (1 / 2 : ℝ) • g - M • w,
    Pi.single 0 1 - (1 / 2 : ℝ) • g + M • w]
  b₁ := ![0, -L, 0, -L, (g ⬝ᵥ z - L - o) / 2 + M * w ⬝ᵥ z, (g ⬝ᵥ z - L - o) / 2 - M * w ⬝ᵥ z]
  W₂ := ![![-1, -1, 1, 1, 0, 0], ![1, 1, 0, 0, -1, 0], ![1, 1, 0, 0, 0, -1]]
  b₂ := 0
  w₃ := 1
  b₃ := L

theorem routerNet_eval (z g w : Point 4) (o L M : ℝ) (x : Point 4) :
    (routerNet z g w o L M).eval x = relu (pr L 2 3 x - pr L 0 1 x) +
      relu (pr L 0 1 x - relu (rho z g o L x - M * lin w z x)) +
      relu (pr L 0 1 x - relu (rho z g o L x + M * lin w z x)) + L := by
  rw [eval_eq]
  simp only [routerNet, Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ,
    sub_dotProduct, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, Pi.one_apply,
    Pi.zero_apply, pr, rho, lin_eq, one_mul, neg_one_mul, zero_mul, add_zero, zero_add]
  ring_nf

/-- One router vanishes and the other exceeds `A ≥ 0`: exactly one copy of `A` survives. -/
theorem route {A p q : ℝ} (hA : 0 ≤ A) (h : (p ≤ 0 ∧ A ≤ q) ∨ (q ≤ 0 ∧ A ≤ p)) :
    relu (A - relu p) + relu (A - relu q) = A := by
  rcases h with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · rw [relu_of_nonpos hp, relu_of_nonneg (hA.trans hq), sub_zero, relu_of_nonneg hA,
      relu_of_nonpos (sub_nonpos.mpr hq), add_zero]
  · rw [relu_of_nonpos hq, relu_of_nonneg (hA.trans hp), sub_zero, relu_of_nonneg hA,
      relu_of_nonpos (sub_nonpos.mpr hp), zero_add]

/-- Near a sample point where `M |ℓ|` is large, the router network is `max4`. -/
theorem routerNet_sample {z g w s : Point 4} {o L M : ℝ} (h1 : L < s 1) (h3 : L < s 3)
    (hM : pr L 0 1 s + |rho z g o L s| < M * |lin w z s|) :
    (routerNet z g w o L M).eval =ᶠ[nhds s] max4 := by
  have hc := continuous_const (b := M) |>.mul (continuous_lin w z)
  have hm := (continuous_rho z g o L).sub hc
  have hp := (continuous_rho z g o L).add hc
  have hA := continuous_pr L 0 1
  have := pr_nonneg L 0 1 s; have := le_abs_self (rho z g o L s)
  have := neg_abs_le_self (rho z g o L s)
  have ev : ∀ᶠ x in nhds s, (0 < -(rho z g o L x - M * lin w z x) ∧
        0 < rho z g o L x + M * lin w z x - pr L 0 1 x) ∨
      (0 < -(rho z g o L x + M * lin w z x) ∧ 0 < rho z g o L x - M * lin w z x - pr L 0 1 x) := by
    rcases le_or_lt (lin w z s) 0 with h | h
    · rw [abs_of_nonpos h] at hM
      exact ((ev_pos hp.neg (by linarith)).and (ev_pos (hm.sub hA) (by linarith))).mono
        fun x hx => Or.inr hx
    · rw [abs_of_pos h] at hM
      exact ((ev_pos hm.neg (by linarith)).and (ev_pos (hp.sub hA) (by linarith))).mono
        fun x hx => Or.inl hx
  filter_upwards [ev, ev_pos ((continuous_apply 1).sub continuous_const) (sub_pos.mpr h1),
    ev_pos ((continuous_apply 3).sub continuous_const) (sub_pos.mpr h3)] with x hx hx1 hx3
  rw [routerNet_eval, add_assoc (relu _), route (pr_nonneg L 0 1 x)
    (hx.imp (fun h => ⟨by linarith, by linarith⟩) (fun h => ⟨by linarith, by linarith⟩)),
    relu_sub_add, pr_eq (by linarith), pr_eq (by linarith), max_sub_sub_right, sub_add_cancel,
    max4, max_comm]

/-- Near a query with unique maximum `z₀`, the router network is the prescribed affine map. -/
theorem routerNet_query {z g w : Point 4} {o L M : ℝ} (h1 : z 1 < z 0) (h2 : z 2 < z 0)
    (h3 : z 3 < z 0) (hL1 : L < z 1) (hL3 : L < z 3) (ho : L < o) (ho' : L < 2 * z 0 - o) :
    (routerNet z g w o L M).eval =ᶠ[nhds z] fun x => o + ∑ i, g i * (x i - z i) := by
  have hc := continuous_const (b := M) |>.mul (continuous_lin w z)
  have hm := (continuous_rho z g o L).sub hc
  have hp := (continuous_rho z g o L).add hc
  have hA := continuous_pr L 0 1
  have hρ : rho z g o L z = (2 * z 0 - L - o) / 2 := by simp [rho, lin_self]
  have hAz : pr L 0 1 z = z 0 - L := by rw [pr_eq hL1.le, max_eq_left h1.le]
  have hBz : pr L 2 3 z = max (z 2) (z 3) - L := pr_eq hL3.le
  have := max_lt h2 h3
  filter_upwards [ev_pos ((continuous_apply 0).sub (continuous_apply 1)) (sub_pos.mpr h1),
    ev_pos ((continuous_apply 1).sub continuous_const) (sub_pos.mpr hL1),
    ev_pos (hA.sub (continuous_pr L 2 3)) (by rw [hAz, hBz]; linarith),
    ev_pos hm (by rw [hρ, lin_self]; linarith), ev_pos hp (by rw [hρ, lin_self]; linarith),
    ev_pos (hA.sub hm) (by rw [hρ, lin_self, hAz]; linarith),
    ev_pos (hA.sub hp) (by rw [hρ, lin_self, hAz]; linarith)] with x h10 h1L hBA hp0 hq0 hpA hqA
  rw [routerNet_eval, relu_of_nonpos (by linarith), relu_of_nonneg hp0.le, relu_of_nonneg hq0.le,
    relu_of_nonneg (by linarith), relu_of_nonneg (by linarith), pr_eq (by linarith),
    max_eq_left (by linarith)]
  simp only [rho, lin]
  ring

/-- The theorem when `z₀` is the unique maximum of `z`. -/
theorem patch_unique (S : Finset (Point 4)) {z : Point 4} (hz : z ∉ S) (o : ℝ) (g : Point 4)
    (h1 : z 1 < z 0) (h2 : z 2 < z 0) (h3 : z 3 < z 0) : Patch S z o g := by
  obtain ⟨w, hw⟩ := exists_separator S hz
  obtain ⟨L₀, hL₀⟩ := exists_threshold (insert z S)
  have hL := min_le_left (L₀ - 1) (min (o - 1) (2 * z 0 - o - 1))
  have hL' := min_le_right (L₀ - 1) (min (o - 1) (2 * z 0 - o - 1))
  set L := min (L₀ - 1) (min (o - 1) (2 * z 0 - o - 1))
  obtain ⟨M, hM⟩ := exists_scale S (lin w z) (fun s => pr L 0 1 s + |rho z g o L s|) hw
  have key : ∀ s ∈ S, (routerNet z g w o L M).eval =ᶠ[nhds s] max4 := fun s hs => by
    have := hL₀ s (Finset.mem_insert_of_mem hs)
    exact routerNet_sample (by linarith) (by linarith) (hM s hs)
  have := hL₀ z (Finset.mem_insert_self z S)
  exact ⟨_, fun s hs => (key s hs).self_of_nhds, fun s hs _ => key s hs, routerNet_query h1 h2 h3
    (by linarith) (by linarith) (by linarith [min_le_left (o - 1) (2 * z 0 - o - 1)])
    (by linarith [min_le_right (o - 1) (2 * z 0 - o - 1)])⟩

/-! ## Tied maximum `z₀ = z₁`: two capped ramps -/

/-- The routing form `q = C (x₀ - x₁) + ℓ`. -/
noncomputable def rq (z w : Point 4) (C : ℝ) (x : Point 4) : ℝ := C * (x 0 - x 1) + lin w z x

theorem continuous_rq (z w : Point 4) (C : ℝ) : Continuous (rq z w C) :=
  (continuous_const.mul ((continuous_apply 0).sub (continuous_apply 1))).add (continuous_lin w z)

/-- `σ(P - B) + σ(B) + l σ(1 - G)` for the ramp pair `P = σ(u) - σ(u - b) + σ(v) - σ(v - a)`
with overflow `G = σ(u - b) + σ(v - a)`. -/
noncomputable def core (a b u v B l : ℝ) : ℝ :=
  relu (relu u - relu (u - b) + relu v - relu (v - a) - B) + relu B +
    l * relu (1 - (relu (u - b) + relu (v - a)))

theorem core_swap (a b u v B l : ℝ) : core a b u v B l = core b a v u B l := by
  rw [core, core, add_comm (relu (v - a)),
    show relu v - relu (v - a) + relu u - relu (u - b) =
      relu u - relu (u - b) + relu v - relu (v - a) by ring]

/-- The first ramp is full and the second empty: `P = b` and the correction is off. -/
theorem core_sat {a b u v B l : ℝ} (hB : 0 ≤ B) (hu : |b| + 1 < u) (hv : v < -|a|) :
    core a b u v B l = max b B := by
  have := abs_nonneg a; have := abs_nonneg b; have := le_abs_self b; have := neg_abs_le_self a
  rw [core, relu_of_nonneg (show 0 ≤ u by linarith), relu_of_nonneg (show 0 ≤ u - b by linarith),
    relu_of_nonpos (show v ≤ 0 by linarith), relu_of_nonpos (show v - a ≤ 0 by linarith),
    relu_of_nonpos (show 1 - (u - b + 0) ≤ 0 by linarith), relu_of_nonneg hB, mul_zero, add_zero,
    show u - (u - b) + 0 - 0 - B = b - B by ring, relu_sub_add]

/-- Both ramps are linear: `P = u + v` and the correction is on. -/
theorem core_mid {a b u v B l : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (hv : 0 ≤ v) (hva : v ≤ a)
    (hB : 0 ≤ B) (hBuv : B ≤ u + v) : core a b u v B l = u + v + l := by
  rw [core, relu_of_nonneg hu, relu_of_nonpos (sub_nonpos.mpr hub), relu_of_nonneg hv,
    relu_of_nonpos (sub_nonpos.mpr hva), relu_of_nonneg hB,
    relu_of_nonneg (show 0 ≤ u - 0 + v - 0 - B by linarith),
    relu_of_nonneg (show (0 : ℝ) ≤ 1 - (0 + 0) by norm_num)]
  ring

/-- The capped-ramp network, with `u = z₀ - 1 - L + g · (x - z) - Mq` and `v = 2 + Mq`. -/
noncomputable def rampNet (z g w : Point 4) (o L M C : ℝ) : Network 4 6 3 where
  W₁ := ![g - M • (C • (Pi.single 0 1 - Pi.single 1 1) + w),
    g - M • (C • (Pi.single 0 1 - Pi.single 1 1) + w) - Pi.single 1 1,
    M • (C • (Pi.single 0 1 - Pi.single 1 1) + w),
    M • (C • (Pi.single 0 1 - Pi.single 1 1) + w) - Pi.single 0 1,
    Pi.single 2 1 - Pi.single 3 1, Pi.single 3 1]
  b₁ := ![z 0 - 1 - L - g ⬝ᵥ z + M * w ⬝ᵥ z, z 0 - 1 - g ⬝ᵥ z + M * w ⬝ᵥ z,
    2 - M * w ⬝ᵥ z, 2 - M * w ⬝ᵥ z + L, 0, -L]
  W₂ := ![![1, -1, 1, -1, -1, -1], ![0, 0, 0, 0, 1, 1], ![0, -1, 0, -1, 0, 0]]
  b₂ := ![0, 0, 1]
  w₃ := ![1, 1, o - z 0 - 1]
  b₃ := L

theorem rampNet_eval (z g w : Point 4) (o L M C : ℝ) (x : Point 4) :
    (rampNet z g w o L M C).eval x = core (x 0 - L) (x 1 - L)
      (z 0 - 1 - L + lin g z x - M * rq z w C x) (2 + M * rq z w C x) (pr L 2 3 x)
      (o - z 0 - 1) + L := by
  rw [eval_eq]
  simp only [rampNet, Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ,
    sub_dotProduct, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, core, pr, rq,
    lin_eq, one_mul, neg_one_mul, zero_mul, add_zero, zero_add]
  ring_nf

/-- Near a sample point where `M |q|` is large, the ramp network drops `x₀` or `x₁`,
according to the sign of `q`. -/
theorem rampNet_sample {z g w s : Point 4} {o L M C : ℝ} (h3 : L < s 3)
    (hM : |z 0 - 1 - L + lin g z s| + |s 0 - L| + |s 1 - L| + 2 < M * |rq z w C s|) :
    (rq z w C s < 0 ∧
      (rampNet z g w o L M C).eval =ᶠ[nhds s] fun x => max (x 1) (max (x 2) (x 3))) ∨
    (0 < rq z w C s ∧
      (rampNet z g w o L M C).eval =ᶠ[nhds s] fun x => max (x 0) (max (x 2) (x 3))) := by
  have hc := continuous_const (b := M) |>.mul (continuous_rq z w C)
  have hu := ((continuous_const (b := z 0 - 1 - L)).add (continuous_lin g z)).sub hc
  have hv := (continuous_const (b := (2 : ℝ))).add hc
  have ha : Continuous fun x : Point 4 => |x 0 - L| :=
    ((continuous_apply 0).sub continuous_const).abs
  have hb : Continuous fun x : Point 4 => |x 1 - L| :=
    ((continuous_apply 1).sub continuous_const).abs
  have e3 := ev_pos ((continuous_apply 3).sub continuous_const) (sub_pos.mpr h3)
  have := le_abs_self (z 0 - 1 - L + lin g z s); have := neg_abs_le_self (z 0 - 1 - L + lin g z s)
  have := abs_nonneg (s 0 - L); have := abs_nonneg (s 1 - L)
  rcases lt_trichotomy (rq z w C s) 0 with hq | hq | hq
  · rw [abs_of_neg hq] at hM
    refine Or.inl ⟨hq, ?_⟩
    filter_upwards [ev_pos (hu.sub (hb.add (continuous_const (b := 1)))) (by linarith),
      ev_pos (ha.neg.sub hv) (by linarith), e3] with x h1 h2 h3
    rw [rampNet_eval, core_sat (pr_nonneg _ _ _ _) (by linarith) (by linarith), pr_eq (by linarith),
      max_sub_sub_right, sub_add_cancel]
  · rw [hq, abs_zero, mul_zero] at hM
    linarith
  · rw [abs_of_pos hq] at hM
    refine Or.inr ⟨hq, ?_⟩
    filter_upwards [ev_pos (hv.sub (ha.add (continuous_const (b := 1)))) (by linarith),
      ev_pos (hb.neg.sub hu) (by linarith), e3] with x h1 h2 h3
    rw [rampNet_eval, core_swap, core_sat (pr_nonneg _ _ _ _) (by linarith) (by linarith),
      pr_eq (by linarith), max_sub_sub_right, sub_add_cancel]

/-- Near a query with `z₀ = z₁ = max4 z`, the ramp network is the prescribed affine map. -/
theorem rampNet_query {z g w : Point 4} {o L M C : ℝ} (h1 : z 1 = z 0) (h2 : z 2 ≤ z 0)
    (h3 : z 3 ≤ z 0) (hL3 : L < z 3) (hL : L < z 0 - 2) :
    (rampNet z g w o L M C).eval =ᶠ[nhds z] fun x => o + ∑ i, g i * (x i - z i) := by
  have hc := continuous_const (b := M) |>.mul (continuous_rq z w C)
  have hu := ((continuous_const (b := z 0 - 1 - L)).add (continuous_lin g z)).sub hc
  have hv := (continuous_const (b := (2 : ℝ))).add hc
  have hq : rq z w C z = 0 := by simp [rq, lin_self, h1]
  have hB : pr L 2 3 z = max (z 2) (z 3) - L := pr_eq hL3.le
  have := max_le h2 h3
  filter_upwards [ev_pos hu (by simp only [hq, lin_self]; linarith),
    ev_pos (((continuous_apply 1).sub (continuous_const (b := L))).sub hu)
      (by simp only [hq, lin_self, h1]; linarith),
    ev_pos hv (by simp only [hq]; linarith),
    ev_pos (((continuous_apply 0).sub (continuous_const (b := L))).sub hv)
      (by simp only [hq]; linarith),
    ev_pos ((hu.add hv).sub (continuous_pr L 2 3)) (by simp only [hq, lin_self, hB]; linarith)]
    with x h1 h2 h3 h4 h5
  rw [rampNet_eval, core_mid h1.le (by linarith) h3.le (by linarith) (pr_nonneg _ _ _ _)
    (by linarith)]
  simp only [lin]
  ring

/-- The theorem when `z₀ = z₁ = max4 z`. -/
theorem patch_tied (S : Finset (Point 4)) {z : Point 4} (hz : z ∉ S) (o : ℝ) (g : Point 4)
    (h1 : z 1 = z 0) (h2 : z 2 ≤ z 0) (h3 : z 3 ≤ z 0) : Patch S z o g := by
  classical
  obtain ⟨w, hw⟩ := exists_separator S hz
  obtain ⟨C, hC⟩ := exists_scale (S.filter fun s => s 0 ≠ s 1) (fun s => s 0 - s 1)
    (fun s => |lin w z s|) (fun s hs => sub_ne_zero.mpr (Finset.mem_filter.mp hs).2)
  -- `q` routes every sample to a largest of its first two coordinates
  have route : ∀ s ∈ S, (rq z w C s < 0 ∧ s 0 ≤ s 1) ∨ (0 < rq z w C s ∧ s 1 ≤ s 0) := by
    intro s hs
    have := le_abs_self (lin w z s)
    have := neg_abs_le_self (lin w z s)
    rcases lt_trichotomy (s 0) (s 1) with h | h | h
    · have hCs := hC s (Finset.mem_filter.mpr ⟨hs, h.ne⟩)
      rw [abs_of_neg (sub_neg.mpr h)] at hCs
      exact Or.inl ⟨by simp only [rq]; linarith, h.le⟩
    · rcases (hw s hs).lt_or_lt with h' | h'
      · exact Or.inl ⟨by simpa [rq, h] using h', h.le⟩
      · exact Or.inr ⟨by simpa [rq, h] using h', h.ge⟩
    · have hCs := hC s (Finset.mem_filter.mpr ⟨hs, h.ne'⟩)
      rw [abs_of_pos (sub_pos.mpr h)] at hCs
      exact Or.inr ⟨by simp only [rq]; linarith, h.le⟩
  obtain ⟨L₀, hL₀⟩ := exists_threshold (insert z S)
  have hL := min_le_left (L₀ - 1) (z 0 - 3)
  have hL' := min_le_right (L₀ - 1) (z 0 - 3)
  set L := min (L₀ - 1) (z 0 - 3)
  obtain ⟨M, hM⟩ := exists_scale S (rq z w C)
    (fun s => |z 0 - 1 - L + lin g z s| + |s 0 - L| + |s 1 - L| + 2)
    (fun s hs => (route s hs).elim (fun h => h.1.ne) (fun h => h.1.ne'))
  have key : ∀ s ∈ S, (rampNet z g w o L M C).eval s = max4 s ∧
      (UniqueWinner s → (rampNet z g w o L M C).eval =ᶠ[nhds s] max4) := by
    intro s hs
    have := hL₀ s (Finset.mem_insert_of_mem hs)
    rcases rampNet_sample (o := o) (by linarith) (hM s hs) with ⟨hq, hf⟩ | ⟨hq, hf⟩
    · exact drop ((continuous_apply 1).max ((continuous_apply 2).max (continuous_apply 3)))
        (fun x => max_assoc _ _ _) (by decide) (le_max_left _ _)
        ((route s hs).elim (fun h => h.2) (fun h => absurd h.1 hq.not_lt)) hf
    · exact drop ((continuous_apply 0).max ((continuous_apply 2).max (continuous_apply 3)))
        (fun x => by rw [max4, max_comm (x 0), max_assoc]) (by decide) (le_max_left _ _)
        ((route s hs).elim (fun h => absurd h.1 hq.not_lt) (fun h => h.2)) hf
  have := hL₀ z (Finset.mem_insert_self z S)
  exact ⟨_, fun s hs => (key s hs).1, fun s hs => (key s hs).2,
    rampNet_query h1 h2 h3 (by linarith) (by linarith)⟩

/-! ## Symmetry and the main theorem -/

/-- Precompose the inputs of a network with a coordinate permutation. -/
def permNet {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) (e : Equiv.Perm (Fin 4)) : Network 4 h₁ h₂ :=
  { net with W₁ := fun j i => net.W₁ j (e.symm i) }

theorem permNet_eval {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) (e : Equiv.Perm (Fin 4))
    (x : Point 4) : (permNet net e).eval x = net.eval (x ∘ e) := by
  have : ∀ j, ∑ i, net.W₁ j (e.symm i) * x i = ∑ i, net.W₁ j i * x (e i) := fun j => by
    rw [← Equiv.sum_comp e]; simp
  simp only [Network.eval, permNet, Function.comp, this]

theorem max4_comp (x : Point 4) (e : Equiv.Perm (Fin 4)) : max4 (x ∘ e) = max4 x := by
  obtain ⟨i, hi⟩ := exists_max4_eq (x ∘ e)
  obtain ⟨j, hj⟩ := exists_max4_eq x
  refine le_antisymm (hi ▸ le_max4 x (e i)) ?_
  rw [hj]; simpa using le_max4 (x ∘ e) (e.symm j)

theorem uniqueWinner_comp {s : Point 4} (h : UniqueWinner s) (e : Equiv.Perm (Fin 4)) :
    UniqueWinner (s ∘ e) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨e.symm i, fun j hj => by simpa using hi (e j) (fun h => hj (by simp [← h]))⟩

/-- Precomposition with a coordinate permutation, as an embedding. -/
def permEmb (e : Equiv.Perm (Fin 4)) : Point 4 ↪ Point 4 :=
  ⟨fun x => x ∘ e, fun x y h => funext fun i => by simpa using congrFun h (e.symm i)⟩

/-- `Patch` is invariant under permuting the coordinates of all data. -/
theorem Patch.of_perm {S : Finset (Point 4)} {z : Point 4} {o : ℝ} {g : Point 4}
    (e : Equiv.Perm (Fin 4)) (h : Patch (S.map (permEmb e)) (z ∘ e) o (g ∘ e)) :
    Patch S z o g := by
  obtain ⟨net, h1, h2, h3⟩ := h
  have hc : Continuous fun x : Point 4 => x ∘ e := continuous_pi fun i => continuous_apply (e i)
  refine ⟨permNet net e, fun x hx => ?_, fun s hs hu => ?_, ?_⟩
  · rw [permNet_eval]
    exact (h1 _ (Finset.mem_map_of_mem _ hx)).trans (max4_comp x e)
  · filter_upwards [(hc.tendsto s).eventually
      (h2 _ (Finset.mem_map_of_mem _ hs) (uniqueWinner_comp hu e))] with x hx
    rw [permNet_eval]
    exact hx.trans (max4_comp x e)
  · filter_upwards [(hc.tendsto z).eventually h3] with x hx
    rw [permNet_eval]
    exact hx.trans (congrArg (o + ·) (Equiv.sum_comp e fun i => g i * (x i - z i)))

end HiddenPatch

open HiddenPatch

/-- For every finite sample `S`, unseen input `z`, value `o` and gradient `g`, some `(6,3)`
network fits `max4` on `S`, agrees with `max4` near every unique-winner sample point, and
equals the affine function `o + g · (x - z)` near `z`. -/
theorem exists_hidden_patch (S : Finset (Point 4)) {z : Point 4} (hz : z ∉ S) (o : ℝ)
    (g : Point 4) :
    ∃ net : Network 4 6 3,
      (∀ x ∈ S, net.eval x = max4 x) ∧
      (∀ s ∈ S, UniqueWinner s → net.eval =ᶠ[nhds s] max4) ∧
      net.eval =ᶠ[nhds z] fun x => o + ∑ i, g i * (x i - z i) := by
  obtain ⟨i, hi⟩ := exists_max4_eq z
  suffices ∃ e : Equiv.Perm (Fin 4), (∀ k, k ≠ 0 → z (e k) < z (e 0)) ∨
      (z (e 1) = z (e 0) ∧ ∀ k, z (e k) ≤ z (e 0)) by
    obtain ⟨e, he⟩ := this
    have hz' : z ∘ e ∉ S.map (permEmb e) := fun h => hz ((Finset.mem_map' _).mp h)
    refine Patch.of_perm e ?_
    rcases he with h | ⟨h1, h⟩
    · exact patch_unique _ hz' o _ (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))
    · exact patch_tied _ hz' o _ h1 (h 2) (h 3)
  by_cases hu : ∀ j, j ≠ i → z j < z i
  · refine ⟨Equiv.swap 0 i, Or.inl fun k hk => ?_⟩
    rw [Equiv.swap_apply_left]
    exact hu _ fun h => hk ((Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm))
  · push_neg at hu
    obtain ⟨j, hji, hj⟩ := hu
    have hj' : Equiv.swap 0 i j ≠ 0 := fun h =>
      hji (by rw [← Equiv.swap_apply_self 0 i j, h, Equiv.swap_apply_left])
    refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j), Or.inr ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self,
      Equiv.swap_apply_of_ne_of_ne (by decide) hj'.symm, Equiv.swap_apply_left, ← hi]
    exact ⟨le_antisymm (le_max4 z j) (hi.trans_le hj), fun k => le_max4 z _⟩

end Max4
