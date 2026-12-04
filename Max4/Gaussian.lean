import Max4.Threshold
import Max4.Global

/-!
# Gaussian mean squared error

Inputs are four independent standard Gaussians. A network with parameters in `[-R, R]`
grows at most linearly, uniformly in the parameters, so its squared residual against
`max4` is dominated by `C (1 + Σᵢ |xᵢ|)²`, which is Gaussian-integrable. Hence:
* zero error means equality everywhere, since both sides are continuous and the
  Gaussian charges every nonempty open set;
* the threshold networks `F_L` have positive error, which tends to `0` as `L → -∞` by
  dominated convergence, because `F_L = max4` as soon as `L ≤ min(x₁, x₃)`;
* the error is continuous in the parameters (dominated convergence again), so on the
  compact set of parameters in `[-R, R]` it attains its minimum, which is positive since no
  `(4,2)` network computes `max4` (`eval_ne_max4`).
-/

namespace Max4

open BigOperators MeasureTheory ProbabilityTheory

/-- Standard Gaussian inputs: four independent `N(0,1)` coordinates. -/
noncomputable def gaussian4 : Measure (Point 4) := Measure.pi fun _ => gaussianReal 0 1

/-- Mean squared error against `max4` under standard Gaussian inputs. -/
noncomputable def mse (f : Point 4 → ℝ) : ℝ := ∫ x, (f x - max4 x) ^ 2 ∂gaussian4

/-- All parameters of `net` lie in `[-R, R]`. -/
def Network.Bounded {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) (R : ℝ) : Prop :=
  (∀ j i, |net.W₁ j i| ≤ R) ∧ (∀ j, |net.b₁ j| ≤ R) ∧ (∀ k j, |net.W₂ k j| ≤ R) ∧
    (∀ k, |net.b₂ k| ≤ R) ∧ (∀ k, |net.w₃ k| ≤ R) ∧ |net.b₃| ≤ R

/-! ## The Gaussian measure -/

instance : IsProbabilityMeasure gaussian4 :=
  ⟨by rw [gaussian4, Measure.pi_univ]; exact Finset.prod_eq_one fun _ _ => measure_univ⟩

instance : gaussian4.IsOpenPosMeasure :=
  haveI := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  Measure.pi.isOpenPosMeasure _

/-- Each coordinate of `gaussian4` is standard Gaussian. -/
private theorem measurePreserving_eval (i : Fin 4) :
    MeasurePreserving (fun x : Point 4 => x i) gaussian4 (gaussianReal 0 1) := by
  refine ⟨measurable_pi_apply i, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_pi_apply i) hs, ← Set.univ_pi_update_univ, gaussian4,
    Measure.pi_pi, Finset.prod_eq_single i (fun j _ hj => by simp [Function.update_noteq hj])
    (by simp)]
  simp

/-- The standard Gaussian has a finite second moment. -/
private theorem integrable_sq_gaussianReal :
    Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPdf 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [gaussianPdf]
  simp_rw [ENNReal.toReal_ofReal (gaussianPdfReal_nonneg 0 1 _), gaussianPdfReal_def]
  convert (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)).const_mul (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ using 1
  funext t
  norm_num
  ring_nf

/-- The gauge `(1 + Σᵢ |xᵢ|)²` is integrable. -/
private theorem integrable_gauge :
    Integrable (fun x : Point 4 => (1 + ∑ i, |x i|) ^ 2) gaussian4 := by
  refine Memℒp.integrable_sq ((memℒp_const 1).add (memℒp_finset_sum _ fun i _ => ?_))
  have h : Memℒp id 2 (gaussianReal 0 1) :=
    (memℒp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 integrable_sq_gaussianReal
  simpa only [Real.norm_eq_abs] using (h.comp_measurePreserving (measurePreserving_eval i)).norm

/-! ## Uniform growth of networks with bounded parameters -/

private theorem abs_relu_le (t : ℝ) : |relu t| ≤ |t| := by
  rw [abs_of_nonneg (relu_nonneg t)]
  exact max_le (abs_nonneg t) (le_abs_self t)

/-- An affine map with coefficients in `[-R, R]` sends inputs of size `≤ M s` to outputs of
size `≤ R (n M + 1) s`, provided `1 ≤ s`. -/
private theorem abs_affine_le {n : ℕ} {a y : Fin n → ℝ} {b R M s : ℝ} (ha : ∀ i, |a i| ≤ R)
    (hb : |b| ≤ R) (hy : ∀ i, |y i| ≤ M * s) (hs : 1 ≤ s) :
    |∑ i, a i * y i + b| ≤ R * (n * M + 1) * s := by
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have h : ∑ i, |a i * y i| ≤ ∑ _i : Fin n, R * (M * s) := Finset.sum_le_sum fun i _ => by
    rw [abs_mul]; exact mul_le_mul (ha i) (hy i) (abs_nonneg _) hR
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  linarith [abs_add (∑ i, a i * y i) b, Finset.abs_sum_le_sum_abs (fun i => a i * y i) .univ,
    mul_le_mul_of_nonneg_left hs hR]

/-- Uniformly over parameters in `[-R, R]`, networks grow at most linearly, so the squared
residual grows at most quadratically. -/
private theorem exists_sq_residual_le (h₁ h₂ : ℕ) (R : ℝ) : ∃ C, ∀ net : Network 4 h₁ h₂,
    net.Bounded R → ∀ x, ‖(net.eval x - max4 x) ^ 2‖ ≤ C * (1 + ∑ i, |x i|) ^ 2 := by
  refine ⟨(R * (h₂ * (R * (h₁ * (R * ((4 : ℕ) * 1 + 1)) + 1)) + 1) + 1) ^ 2,
    fun net h x => ?_⟩
  obtain ⟨hW₁, hb₁, hW₂, hb₂, hw₃, hb₃⟩ := h
  have hx : ∀ i, |x i| ≤ ∑ i, |x i| := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have hs : 1 ≤ 1 + ∑ i, |x i| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have h0 : ∀ i, |x i| ≤ 1 * (1 + ∑ i, |x i|) := fun i => by linarith [hx i]
  have h1 := fun j => (abs_relu_le _).trans (abs_affine_le (hW₁ j) (hb₁ j) h0 hs)
  have h2 := fun k => (abs_relu_le _).trans (abs_affine_le (hW₂ k) (hb₂ k) h1 hs)
  have h3 : |net.eval x| ≤ _ := abs_affine_le hw₃ hb₃ h2 hs
  obtain ⟨i, hi⟩ := exists_max4_eq x
  rw [norm_pow, Real.norm_eq_abs, ← mul_pow, hi]
  exact pow_le_pow_left (abs_nonneg _) (by linarith [abs_sub (net.eval x) (x i), hx i]) 2

/-! ## The parameter space -/

/-- Network parameters as a point of a finite-dimensional normed space (sup norm). -/
private abbrev Params (N h₁ h₂ : ℕ) :=
  (Fin h₁ → Fin N → ℝ) × (Fin h₁ → ℝ) × (Fin h₂ → Fin h₁ → ℝ) × (Fin h₂ → ℝ) × (Fin h₂ → ℝ) × ℝ

private def Params.net {N h₁ h₂ : ℕ} (p : Params N h₁ h₂) : Network N h₁ h₂ :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

private def Network.params {N h₁ h₂ : ℕ} (net : Network N h₁ h₂) : Params N h₁ h₂ :=
  (net.W₁, net.b₁, net.W₂, net.b₂, net.w₃, net.b₃)

/-- Parameters in `[-R, R]` form the closed ball of radius `R`. -/
private theorem Network.bounded_iff {N h₁ h₂ : ℕ} {net : Network N h₁ h₂} {R : ℝ}
    (hR : 0 ≤ R) : net.Bounded R ↔ ‖net.params‖ ≤ R := by
  simp only [Network.Bounded, Network.params, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg hR, Real.norm_eq_abs]

/-- The output at a fixed input is continuous in the parameters. -/
private theorem Params.continuous_eval {N h₁ h₂ : ℕ} (x : Point N) :
    Continuous fun p : Params N h₁ h₂ => p.net.eval x := by
  have e : ∀ {n : ℕ} {β : Type} [TopologicalSpace β] {f : Params N h₁ h₂ → Fin n → β},
      Continuous f → ∀ i, Continuous fun p => f p i := fun h i => (continuous_apply i).comp h
  dsimp only [Params.net, Network.eval]
  refine (continuous_finset_sum _ fun k _ => (e continuous_snd.snd.snd.snd.fst k).mul
    (continuous_relu.comp ((continuous_finset_sum _ fun j _ =>
      (e (e continuous_snd.snd.fst k) j).mul (continuous_relu.comp
        ((continuous_finset_sum _ fun i _ => (e (e continuous_fst j) i).mul continuous_const).add
          (e continuous_snd.fst j)))).add (e continuous_snd.snd.snd.fst k)))).add
    continuous_snd.snd.snd.snd.snd

/-! ## Results -/

/-- The squared residual of every network is integrable. -/
theorem integrable_residual {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) :
    Integrable (fun x => (net.eval x - max4 x) ^ 2) gaussian4 := by
  obtain ⟨C, hC⟩ := exists_sq_residual_le h₁ h₂ ‖net.params‖
  exact (integrable_gauge.const_mul C).mono'
    ((net.continuous_eval.sub continuous_max4).pow 2).aestronglyMeasurable
    (ae_of_all _ (hC net ((Network.bounded_iff (norm_nonneg _)).2 le_rfl)))

theorem mse_nonneg (f : Point 4 → ℝ) : 0 ≤ mse f := integral_nonneg fun _ => sq_nonneg _

/-- **Zero Gaussian error means equality everywhere.** -/
theorem mse_eq_zero_iff {h₁ h₂ : ℕ} (net : Network 4 h₁ h₂) :
    mse net.eval = 0 ↔ net.eval = max4 := by
  refine ⟨fun h => funext fun x => ?_, fun h => by simp [mse, h]⟩
  have := congrFun ((((net.continuous_eval.sub continuous_max4).pow 2).ae_eq_iff_eq gaussian4
    continuous_zero).1 ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (integrable_residual net)).1 h)) x
  simpa [sub_eq_zero] using this

/-- Every threshold network has positive error (it is wrong on part of the diagonal). -/
theorem mse_threshold_pos (L : ℝ) : 0 < mse (threshold L).eval := by
  refine (mse_nonneg _).lt_of_ne fun h => ?_
  have h := congrFun ((mse_eq_zero_iff _).1 h.symm) fun _ => L - 1
  rw [threshold_diagonal, max4] at h
  simp only [max_self] at h
  linarith [le_max_right (L - 1) L]

/-- For `L ≤ 0` the threshold residual is dominated by the gauge. -/
private theorem threshold_residual_le {L : ℝ} (hL : L ≤ 0) (x : Point 4) :
    ‖((threshold L).eval x - max4 x) ^ 2‖ ≤ (1 + ∑ i, |x i|) ^ 2 := by
  rw [norm_pow, Real.norm_eq_abs, sq_abs, threshold_eval_eq_max, Fin.sum_univ_four]
  refine pow_le_pow_left (sub_nonneg.2 (le_max_left _ _))
    (sub_le_iff_le_add.2 (max_le ?_ (max_le ?_ (max_le ?_ ?_)))) 2 <;>
  linarith [le_max4 x 0, le_max4 x 2, neg_abs_le_self (x 0), neg_abs_le_self (x 1),
    neg_abs_le_self (x 3), abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]

/-- **The threshold errors tend to zero** as `L → -∞`. -/
theorem tendsto_mse_threshold :
    Filter.Tendsto (fun L => mse (threshold L).eval) Filter.atBot (nhds 0) := by
  have hlim : ∀ x : Point 4, Filter.Tendsto (fun L => ((threshold L).eval x - max4 x) ^ 2)
      Filter.atBot (nhds 0) := fun x =>
    tendsto_const_nhds.congr' <| (Filter.eventually_le_atBot (min (x 1) (x 3))).mono
      fun L hL => by
        simp [threshold_eq_max4 (hL.trans (min_le_left _ _)) (hL.trans (min_le_right _ _))]
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence _
    (Filter.eventually_of_forall fun L => (integrable_residual _).aestronglyMeasurable)
    ((Filter.eventually_le_atBot 0).mono fun L hL => ae_of_all _ (threshold_residual_le hL))
    integrable_gauge (ae_of_all _ hlim)

/-- Small error forces large parameters: on every bounded set of `(4,2)` parameters the
Gaussian error is bounded away from zero. -/
theorem exists_mse_lower_bound (R : ℝ) :
    ∃ m > 0, ∀ net : Network 4 4 2, net.Bounded R → m ≤ mse net.eval := by
  rcases lt_or_le R 0 with hR | hR
  · exact ⟨1, one_pos, fun net h => absurd ((abs_nonneg _).trans h.2.2.2.2.2) hR.not_le⟩
  obtain ⟨C, hC⟩ := exists_sq_residual_le 4 2 R
  have hcont : ContinuousOn (fun p : Params 4 4 2 => mse p.net.eval) (Metric.closedBall 0 R) :=
    continuousOn_of_dominated
      (fun p _ => ((p.net.continuous_eval.sub continuous_max4).pow 2).aestronglyMeasurable)
      (fun p hp => ae_of_all _
        (hC p.net ((Network.bounded_iff hR).2 (mem_closedBall_zero_iff.1 hp))))
      (integrable_gauge.const_mul C)
      (ae_of_all _ fun x => (((Params.continuous_eval x).sub continuous_const).pow 2).continuousOn)
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : Params 4 4 2) R).exists_isMinOn
    (Metric.nonempty_closedBall.2 hR) hcont
  exact ⟨_, (mse_nonneg _).lt_of_ne fun h => eval_ne_max4 _ ((mse_eq_zero_iff _).1 h.symm),
    fun net h => hp (mem_closedBall_zero_iff.2 ((Network.bounded_iff hR).1 h))⟩

end Max4
