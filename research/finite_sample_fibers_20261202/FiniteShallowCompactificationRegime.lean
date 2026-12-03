import research.finite_sample_fibers_20261202.FiniteShallowCompactificationAffineLimit
import research.finite_sample_fibers_20261202.FiniteShallowTwoScaleOddKernel

/-!
# Uniform two-scale regimes on a finite generic frame

For finitely many limiting normalized affine gates and finitely many generic
directions, two sufficiently small positive radii put every gate into one
common class across all directions: always inactive (`0`), always active
(`2`), or crossing (`1`).  Central limiting gates may cross in different
orientations on different directions; their multiplier is nevertheless the
same `1`.
-/

set_option autoImplicit false
noncomputable section

namespace MaxCaterpillar.FiniteSampleFiber

open Filter Set Topology
open Frontier

variable {N h : ℕ}

/-- Four nonvanishing affine values at the two symmetric scales. -/
def TwoScaleGateNonzero (u : Point N) (β ε₁ ε₂ : ℝ) (v : Point N) : Prop :=
  lin u (ε₁ • v) + β ≠ 0 ∧ lin u ((-ε₁) • v) + β ≠ 0 ∧
  lin u (ε₂ • v) + β ≠ 0 ∧ lin u ((-ε₂) • v) + β ≠ 0

/-- A finite generic direction set admits common small scales and one
direction-independent multiplier for every limiting gate. -/
theorem exists_uniform_twoScaleGateRegime
    (u : Fin h → Point N) (β : Fin h → ℝ)
    (V : Finset (Point N))
    (hgeneric : ∀ j, β j = 0 → ∀ v ∈ V, lin (u j) v ≠ 0) :
    ∃ ε₁ ε₂ : ℝ, ∃ k : Fin h → ℝ,
      0 < ε₁ ∧ ε₁ < ε₂ ∧
      ∀ v ∈ V, ∀ j,
        TwoScaleGateRegime (u j) (β j) ε₁ ε₂ v (k j) ∧
        TwoScaleGateNonzero (u j) (β j) ε₁ ε₂ v := by
  classical
  have hsmallOne (j : Fin h) (v : Point N) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        β j ≠ 0 → |ε * lin (u j) v| < |β j| := by
    by_cases hβ : β j = 0
    · exact eventually_of_forall fun _ hne => (hne hβ).elim
    · exact (eventually_small (lin (u j) v) (abs_pos.mpr hβ)).mono
        fun _ h _ => h
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ j, ∀ v ∈ V, β j ≠ 0 → |ε * lin (u j) v| < |β j| := by
    apply Filter.eventually_all.mpr
    intro j
    induction V using Finset.induction_on with
    | empty => simp
    | @insert v V hv hrec =>
        have hgenericV : ∀ j, β j = 0 → ∀ w ∈ V, lin (u j) w ≠ 0 := by
          intro j hβ w hw
          exact hgeneric j hβ w (Finset.mem_insert_of_mem hw)
        filter_upwards [hsmallOne j v, hrec hgenericV] with ε hvSmall hrest
        intro w hw hβ
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hvSmall hβ
        · exact hrest w hw hβ
  obtain ⟨ε₂, hε₂small, hε₂pos⟩ :=
    (hsmall.and self_mem_nhdsWithin).exists
  have hε₂ : 0 < ε₂ := hε₂pos
  let ε₁ : ℝ := ε₂ / 2
  let k : Fin h → ℝ := fun j =>
    if 0 < β j then 2 else if β j < 0 then 0 else 1
  refine ⟨ε₁, ε₂, k, by dsimp [ε₁]; linarith,
    by dsimp [ε₁]; linarith, ?_⟩
  intro v hv j
  let t := lin (u j) v
  by_cases hβ0 : β j = 0
  · have htne : t ≠ 0 := hgeneric j hβ0 v hv
    have hk : k j = 1 := by simp [k, hβ0]
    rcases lt_or_gt_of_ne htne with htneg | htpos
    · refine ⟨Or.inr <| Or.inr <| Or.inr ⟨hk, ?_⟩, ?_⟩
      · simp only [lin_smul_right, hβ0, add_zero]
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
      · simp only [TwoScaleGateNonzero, lin_smul_right, hβ0, add_zero]
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
    · refine ⟨Or.inr <| Or.inr <| Or.inl ⟨hk, ?_⟩, ?_⟩
      · simp only [lin_smul_right, hβ0, add_zero]
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
      · simp only [TwoScaleGateNonzero, lin_smul_right, hβ0, add_zero]
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
  · have hs2 := abs_lt.mp (hε₂small j v hv hβ0)
    have hs1 : -|β j| < ε₁ * t ∧ ε₁ * t < |β j| := by
      dsimp only [ε₁, t]
      constructor <;> nlinarith [abs_nonneg (β j)]
    rcases lt_or_gt_of_ne hβ0 with hβneg | hβpos
    · have habs : |β j| = -β j := abs_of_neg hβneg
      rw [habs] at hs1 hs2
      have hk : k j = 0 := by simp [k, hβneg, not_lt.mpr hβneg.le]
      refine ⟨Or.inl ⟨hk, ?_⟩, ?_⟩
      · simp only [lin_smul_right]
        dsimp only [ε₁, t] at hs1 ⊢
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
      · simp only [TwoScaleGateNonzero, lin_smul_right]
        dsimp only [ε₁, t] at hs1 ⊢
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
    · have habs : |β j| = β j := abs_of_pos hβpos
      rw [habs] at hs1 hs2
      have hk : k j = 2 := by simp [k, hβpos]
      refine ⟨Or.inr <| Or.inl ⟨hk, ?_⟩, ?_⟩
      · simp only [lin_smul_right]
        dsimp only [ε₁, t] at hs1 ⊢
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith
      · simp only [TwoScaleGateNonzero, lin_smul_right]
        dsimp only [ε₁, t] at hs1 ⊢
        constructor
        · nlinarith
        constructor
        · nlinarith
        constructor <;> nlinarith

/-- Strict sign agreement at the four sampled points transports a limiting
two-scale regime to the corresponding late gate. -/
theorem twoScaleGateRegime_of_strictSignTransfer
    (u uLim : Point N) (β βLim ε₁ ε₂ k : ℝ) (v : Point N)
    (hLim : TwoScaleGateRegime uLim βLim ε₁ ε₂ v k)
    (h1p : 0 < (lin u (ε₁ • v) + β) * (lin uLim (ε₁ • v) + βLim))
    (h1m : 0 < (lin u ((-ε₁) • v) + β) *
      (lin uLim ((-ε₁) • v) + βLim))
    (h2p : 0 < (lin u (ε₂ • v) + β) * (lin uLim (ε₂ • v) + βLim))
    (h2m : 0 < (lin u ((-ε₂) • v) + β) *
      (lin uLim ((-ε₂) • v) + βLim)) :
    TwoScaleGateRegime u β ε₁ ε₂ v k := by
  rcases hLim with hzero | htwo | honePos | honeNeg
  · rcases hzero with ⟨hk, hL1p, hL1m, hL2p, hL2m⟩
    exact Or.inl ⟨hk, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rcases htwo with ⟨hk, hL1p, hL1m, hL2p, hL2m⟩
    exact Or.inr <| Or.inl
      ⟨hk, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rcases honePos with ⟨hk, hL1p, hL1m, hL2p, hL2m⟩
    exact Or.inr <| Or.inr <| Or.inl
      ⟨hk, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rcases honeNeg with ⟨hk, hL1p, hL1m, hL2p, hL2m⟩
    exact Or.inr <| Or.inr <| Or.inr
      ⟨hk, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Convergence of all normalized affine forms freezes the common limiting
two-scale regimes simultaneously on the whole finite direction set. -/
theorem eventually_uniform_twoScaleGateRegime
    {ι : Type*} {l : Filter ι}
    (p : ι → Fin h → Point N × ℝ) (pLim : Fin h → Point N × ℝ)
    (hp : Tendsto p l (nhds pLim))
    (V : Finset (Point N)) (ε₁ ε₂ : ℝ) (k : Fin h → ℝ)
    (hLim : ∀ v ∈ V, ∀ j,
      TwoScaleGateRegime (pLim j).1 (pLim j).2 ε₁ ε₂ v (k j) ∧
      TwoScaleGateNonzero (pLim j).1 (pLim j).2 ε₁ ε₂ v) :
    ∀ᶠ a in l, ∀ v ∈ V, ∀ j,
      TwoScaleGateRegime (p a j).1 (p a j).2 ε₁ ε₂ v (k j) := by
  have hpj (j : Fin h) : Tendsto (fun a => p a j) l (nhds (pLim j)) := by
    exact (tendsto_pi_nhds.mp hp) j
  have hone (v : Point N) (hv : v ∈ V) (j : Fin h) :
      ∀ᶠ a in l,
        TwoScaleGateRegime (p a j).1 (p a j).2 ε₁ ε₂ v (k j) := by
    have hn := (hLim v hv j).2
    have h1p := eventually_same_strict_sign_affineCoefficientEval
      (fun a => p a j) (pLim j) (hpj j) (ε₁ • v) hn.1
    have h1m := eventually_same_strict_sign_affineCoefficientEval
      (fun a => p a j) (pLim j) (hpj j) ((-ε₁) • v) hn.2.1
    have h2p := eventually_same_strict_sign_affineCoefficientEval
      (fun a => p a j) (pLim j) (hpj j) (ε₂ • v) hn.2.2.1
    have h2m := eventually_same_strict_sign_affineCoefficientEval
      (fun a => p a j) (pLim j) (hpj j) ((-ε₂) • v) hn.2.2.2
    filter_upwards [h1p, h1m, h2p, h2m] with a ha1p ha1m ha2p ha2m
    exact twoScaleGateRegime_of_strictSignTransfer
      (p a j).1 (pLim j).1 (p a j).2 (pLim j).2 ε₁ ε₂ (k j) v
      (hLim v hv j).1 ha1p ha1m ha2p ha2m
  exact (Finset.eventually_all V).2 fun v hv =>
    Filter.eventually_all.mpr fun j => hone v hv j

#check @exists_uniform_twoScaleGateRegime
#check @twoScaleGateRegime_of_strictSignTransfer
#check @eventually_uniform_twoScaleGateRegime
#print axioms exists_uniform_twoScaleGateRegime
#print axioms twoScaleGateRegime_of_strictSignTransfer
#print axioms eventually_uniform_twoScaleGateRegime

end MaxCaterpillar.FiniteSampleFiber
