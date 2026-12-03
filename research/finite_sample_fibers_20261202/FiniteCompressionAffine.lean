import research.finite_sample_fibers_20261202.FiniteCompressionClass

/-!
# Affine closure of the finite-compression class

Finite compressibility is preserved by affine input pullback and affine
scalar output change.  Consequently every maximum of four affine functions,
in every finite input dimension, is finitely compressible by a `(4,2)` core
and has arbitrary one-point extension at widths `(6,3)`.
-/

set_option autoImplicit false

namespace MaxCaterpillar.FiniteSampleFiber

open BigOperators

variable {M N a b : ℕ}

/-- An affine map between canonical real input spaces. -/
noncomputable def affineInputMap (A : Fin N → Fin M → ℝ) (d : Fin N → ℝ) :
    Point M → Point N :=
  fun x i => (∑ q, A i q * x q) + d i

/-- Precompose a canonical two-hidden-layer network by an affine input map,
without changing either hidden width. -/
noncomputable def precomposeAffineInput (net : Network N a b)
    (A : Fin N → Fin M → ℝ) (d : Fin N → ℝ) : Network M a b where
  W₁ := fun j q => ∑ i, net.W₁ j i * A i q
  b₁ := fun j => (∑ i, net.W₁ j i * d i) + net.b₁ j
  W₂ := net.W₂
  b₂ := net.b₂
  w₃ := net.w₃
  b₃ := net.b₃

theorem precomposeAffineInput_eval (net : Network N a b)
    (A : Fin N → Fin M → ℝ) (d : Fin N → ℝ) (x : Point M) :
    (precomposeAffineInput net A d).eval x = net.eval (affineInputMap A d x) := by
  unfold Network.eval
  dsimp only [precomposeAffineInput, affineInputMap]
  have hfirst (j : Fin a) :
      (∑ q : Fin M, (∑ i : Fin N, net.W₁ j i * A i q) * x q) +
          ((∑ i : Fin N, net.W₁ j i * d i) + net.b₁ j) =
        (∑ i : Fin N, net.W₁ j i *
          ((∑ q : Fin M, A i q * x q) + d i)) + net.b₁ j := by
    simp_rw [Finset.sum_mul, mul_add, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_add_distrib]
    ring
  simp_rw [hfirst]

/-- Apply `y ↦ αy+β` to the scalar output without changing hidden widths. -/
noncomputable def affineOutputNetwork (net : Network N a b) (α β : ℝ) : Network N a b where
  W₁ := net.W₁
  b₁ := net.b₁
  W₂ := net.W₂
  b₂ := net.b₂
  w₃ := fun k => α * net.w₃ k
  b₃ := α * net.b₃ + β

theorem affineOutput_eval (net : Network N a b) (α β : ℝ) (x : Point N) :
    (affineOutputNetwork net α β).eval x = α * net.eval x + β := by
  unfold Network.eval affineOutputNetwork
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Finite compressibility is stable under affine input pullback. -/
theorem FinitelyCompressibleAt.comp_affineInput
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (A : Fin N → Fin M → ℝ) (d : Fin N → ℝ) :
    FinitelyCompressibleAt (target ∘ affineInputMap A d) a b := by
  intro sample
  obtain ⟨net, hnet⟩ := hcompress (sample.image (affineInputMap A d))
  refine ⟨precomposeAffineInput net A d, ?_⟩
  intro x hx
  rw [precomposeAffineInput_eval]
  exact hnet (affineInputMap A d x)
    (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

/-- Finite compressibility is stable under affine scalar output change. -/
theorem FinitelyCompressibleAt.affineOutput
    {target : Point N → ℝ} (hcompress : FinitelyCompressibleAt target a b)
    (α β : ℝ) :
    FinitelyCompressibleAt (fun x => α * target x + β) a b := by
  intro sample
  obtain ⟨net, hnet⟩ := hcompress sample
  refine ⟨affineOutputNetwork net α β, ?_⟩
  intro x hx
  rw [affineOutput_eval, hnet x hx]

/-- The pointwise maximum of four affine forms on `Point M`. -/
noncomputable def maximumFourAffine (A : Fin 4 → Fin M → ℝ)
    (d : Fin 4 → ℝ) : Point M → ℝ :=
  Maximum 4 ∘ affineInputMap A d

/-- Every maximum of four affine functions has a sample-dependent `(4,2)`
core realization on every finite input set. -/
theorem maximumFourAffine_finitelyCompressibleAt_4_2
    (A : Fin 4 → Fin M → ℝ) (d : Fin 4 → ℝ) :
    FinitelyCompressibleAt (maximumFourAffine A d) 4 2 := by
  exact max4_finitelyCompressibleAt_4_2.comp_affineInput A d

/-- Thus every maximum of four affine functions admits arbitrary one-query
extension at widths `(6,3)`. -/
theorem maximumFourAffine_hasOnePointExtensionAt_6_3
    (A : Fin 4 → Fin M → ℝ) (d : Fin 4 → ℝ) :
    HasOnePointExtensionAt (maximumFourAffine A d) 6 3 := by
  simpa using (maximumFourAffine_finitelyCompressibleAt_4_2 A d).hasOnePointExtensionAt

/-- Affine output changes of maxima of four affine forms remain in the same
finite-compression and one-query-extension class. -/
theorem affineMaximumFourAffine_hasOnePointExtensionAt_6_3
    (A : Fin 4 → Fin M → ℝ) (d : Fin 4 → ℝ) (α β : ℝ) :
    HasOnePointExtensionAt
      (fun x => α * maximumFourAffine A d x + β) 6 3 := by
  simpa using
    ((maximumFourAffine_finitelyCompressibleAt_4_2 A d).affineOutput α β).hasOnePointExtensionAt

#check @precomposeAffineInput_eval
#check @affineOutput_eval
#check @FinitelyCompressibleAt.comp_affineInput
#check @FinitelyCompressibleAt.affineOutput
#check @maximumFourAffine_finitelyCompressibleAt_4_2
#check @maximumFourAffine_hasOnePointExtensionAt_6_3
#check @affineMaximumFourAffine_hasOnePointExtensionAt_6_3

#print axioms precomposeAffineInput_eval
#print axioms affineOutput_eval
#print axioms FinitelyCompressibleAt.comp_affineInput
#print axioms FinitelyCompressibleAt.affineOutput
#print axioms maximumFourAffine_finitelyCompressibleAt_4_2
#print axioms maximumFourAffine_hasOnePointExtensionAt_6_3
#print axioms affineMaximumFourAffine_hasOnePointExtensionAt_6_3

end MaxCaterpillar.FiniteSampleFiber
