module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

/-!
# Krylov Grade, Gram Matrix Characterization, and Hermitian Spectral Resolution

Develops structural, Gram-matrix, and spectral characterizations of the Krylov breakdown index
(Krylov grade) $m(A, v) = \dim_{\mathbb{K}} K_A(v)$ (`Matrix.krylovBreakdownIdx`) and the real
symmetric spectral resolution of Krylov iterates:

1. **Krylov grade and Gram matrix characterizations**: scale invariance of
   `Matrix.krylovBreakdownIdx`, linear-independence and polynomial annihilator-free equivalences
   for $k \le m(A, v)$, degree upper bounds from polynomial annihilation, the Krylov Gram matrix
   `Matrix.krylovGram` with its Hermitian/PSD/quadratic-form/positive-definiteness/continuity
   properties, and the Krylov polynomial inner product `Matrix.krylovPolyInner`.
2. **Real symmetric spectral expansion and active eigenvalues**: polynomial adjoint symmetry of
   `Matrix.krylovPolyInner` for real symmetric $A$, the distinct eigenvalue finset
   `Matrix.IsHermitian.spectrumFinset`, orthogonal spectral projections
   `Matrix.IsHermitian.eigenProjection`, the spectral expansion of `aeval A.toEuclideanLin p`,
   the active eigenvalue support `Matrix.IsHermitian.activeEigenvalues`, canonical unit active
   eigenvectors `Matrix.IsHermitian.activeUnitEigenvector`, the exact grade theorem
   `m(A, v) = |activeEigenvalues(A, v)|`, and upper semicontinuity of active supports at cluster
   points (`Matrix.IsHermitian.activeEigenvalues_mapClusterPt_subset`).
3. **Concrete `Fin 3` witnesses**: explicit diagonal `3 × 3` matrices separating full Krylov
   grade `3` (with positive definite `krylovGram 3`) from degenerate-spectrum grade `2` (with
   singular `krylovGram 3`).

## Main declarations

- `Matrix.krylovBreakdownIdx_smul_of_ne_zero`,
  `Matrix.le_krylovBreakdownIdx_iff_linearIndependent`,
  `Matrix.le_krylovBreakdownIdx_iff_forall_aeval_ne_zero`,
  `Matrix.krylovBreakdownIdx_le_of_aeval_eq_zero`,
  `Matrix.krylovGram`, `Matrix.krylovGram_def`, `Matrix.krylovGram_apply`,
  `Matrix.isHermitian_krylovGram`, `Matrix.posSemidef_krylovGram`,
  `Matrix.dotProduct_mulVec_krylovGram`, `Matrix.posDef_krylovGram_iff_le_krylovBreakdownIdx`,
  `Matrix.continuous_krylovGram`, `Matrix.krylovPolyInner`, `Matrix.krylovPolyInner_def`,
  `Matrix.krylovPolyInner_self_eq_norm_sq`.
- `Matrix.IsHermitian.krylovPolyInner_symm`, `Matrix.IsHermitian.krylovPolyInner_mul_left`,
  `Matrix.IsHermitian.krylovPolyInner_mul_right`, `Matrix.IsHermitian.krylovPolyInner_mul_one`,
  `Matrix.IsHermitian.spectrumFinset`, `Matrix.IsHermitian.eigenProjection`,
  `Matrix.IsHermitian.sum_eigenProjection`,
  `Matrix.IsHermitian.aeval_toEuclideanLin_eq_sum_eigenProjection`,
  `Matrix.IsHermitian.inner_aeval_toEuclideanLin_eq_sum`,
  `Matrix.IsHermitian.norm_sq_aeval_toEuclideanLin_eq_sum`,
  `Matrix.IsHermitian.norm_sq_aeval_le_sup_eval_sq_mul_norm_sq`,
  `Matrix.IsHermitian.activeEigenvalues`, `Matrix.IsHermitian.activeUnitEigenvector`,
  `Matrix.IsHermitian.sum_inner_activeUnitEigenvector`,
  `Matrix.IsHermitian.krylovBreakdownIdx_eq_card_activeEigenvalues`,
  `Matrix.IsHermitian.activeEigenvalues_mapClusterPt_subset`.
- `Matrix.exists_krylovBreakdownIdx_fin_three_witness`.

## References

* Vance Faber, Jarek Liesen, Jörg Liesen, Petr Tichý, *On the cyclic limiting behavior of the
  restarted Arnoldi algorithm for real symmetric matrices with restart length $s=2$*,
  arXiv:2610.16492 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Topology

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

/-! ### 1. Krylov grade, Gram matrix characterizations, and polynomial inner product -/

section KrylovGradeAndGram
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma krylovSubspace_eq_span_fin_range (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (k : ℕ) :
    Module.End.krylovSubspace A.toEuclideanLin v k =
      Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (A.toEuclideanLin ^ (j : ℕ)) v) := by
  rw [Module.End.krylovSubspace_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨j, hx⟩ ↦ ⟨j.val, j.isLt, hx⟩⟩

/-- Scaling a vector by a nonzero scalar preserves its Krylov breakdown index. -/
theorem krylovBreakdownIdx_smul_of_ne_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {c : 𝕜} (hc : c ≠ 0) :
    A.krylovBreakdownIdx (c • v) = A.krylovBreakdownIdx v := by
  have hsub : Module.End.krylovSubmodule A.toEuclideanLin (c • v) =
      Module.End.krylovSubmodule A.toEuclideanLin v := by
    refine le_antisymm ?_ ?_
    · rw [Module.End.krylovSubmodule_le_iff_mem
        (Module.End.krylovSubmodule_mem_invtSubmodule A.toEuclideanLin v)]
      exact Submodule.smul_mem _ c (Module.End.mem_krylovSubmodule_self _ v)
    · rw [Module.End.krylovSubmodule_le_iff_mem
        (Module.End.krylovSubmodule_mem_invtSubmodule A.toEuclideanLin (c • v))]
      simpa [inv_smul_smul₀ hc] using
        Submodule.smul_mem _ c⁻¹ (Module.End.mem_krylovSubmodule_self _ (c • v))
  rw [krylovBreakdownIdx_def, krylovBreakdownIdx_def, hsub]

/-- `k ≤ A.krylovBreakdownIdx v` iff the first `k` Krylov iterates `A^j v` (`j < k`) are
linearly independent. -/
theorem le_krylovBreakdownIdx_iff_linearIndependent (A : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    k ≤ A.krylovBreakdownIdx v ↔
      LinearIndependent 𝕜 (fun j : Fin k ↦ (A.toEuclideanLin ^ (j : ℕ)) v) := by
  constructor
  · intro hk
    refine linearIndependent_iff_card_le_finrank_span.mpr ?_
    change Fintype.card (Fin k) ≤
      Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun j : Fin k ↦ (A.toEuclideanLin ^ (j : ℕ)) v))
    rw [Fintype.card_fin, ← krylovSubspace_eq_span_fin_range]
    exact (krylovSubspace_finrank_eq_of_le A v hk).ge
  · intro hli
    have hfin : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v k) = k := by
      rw [krylovSubspace_eq_span_fin_range]
      exact (finrank_span_eq_card hli).trans (Fintype.card_fin k)
    have hle : Module.End.krylovSubspace A.toEuclideanLin v k ≤
        Module.End.krylovSubmodule A.toEuclideanLin v := by
      rw [Module.End.krylovSubspace_def, Submodule.span_le]
      rintro _ ⟨j, -, rfl⟩
      exact Module.End.pow_apply_mem_krylovSubmodule _ v j
    rw [krylovBreakdownIdx_def, ← hfin]
    exact Submodule.finrank_mono hle

private lemma eq_sum_fin_of_mem_degreeLT {p : 𝕜[X]} {k : ℕ} (hp : p ∈ Polynomial.degreeLT 𝕜 k) :
    p = ∑ j : Fin k, Polynomial.C (p.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (p.coeff j) * Polynomial.X ^ j)]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hdeg : (p.natDegree : WithBot ℕ) < k := by
      rw [← Polynomial.degree_eq_natDegree hp0]
      exact Polynomial.mem_degreeLT.mp hp
    exact (by simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' p k (WithBot.coe_lt_coe.mp hdeg))

/-- `k ≤ A.krylovBreakdownIdx v` iff no nonzero polynomial of degree strictly less than `k`
annihilates `v` under `aeval A.toEuclideanLin`. -/
theorem le_krylovBreakdownIdx_iff_forall_aeval_ne_zero (A : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (k : ℕ) :
    k ≤ A.krylovBreakdownIdx v ↔
      ∀ p ∈ Polynomial.degreeLT 𝕜 k, aeval A.toEuclideanLin p v = 0 → p = 0 := by
  rw [le_krylovBreakdownIdx_iff_linearIndependent, Fintype.linearIndependent_iff]
  have haeval_sum : ∀ (c : Fin k → 𝕜),
      aeval A.toEuclideanLin (∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) v =
        ∑ j : Fin k, c j • (A.toEuclideanLin ^ (j : ℕ)) v := fun c ↦ by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
  constructor
  · intro hli p hp hpv
    have hrepr := eq_sum_fin_of_mem_degreeLT hp
    have hsum : ∑ j : Fin k, p.coeff (j : ℕ) • (A.toEuclideanLin ^ (j : ℕ)) v = 0 := by
      rw [← haeval_sum (fun j : Fin k ↦ p.coeff (j : ℕ)), ← hrepr, hpv]
    have hzero := hli (fun j : Fin k ↦ p.coeff (j : ℕ)) hsum
    rw [hrepr]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]
  · intro hall c hc
    let p : 𝕜[X] := ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
    have hp_deg : p ∈ Polynomial.degreeLT 𝕜 k := by
      refine Submodule.sum_mem _ fun j _ ↦ Polynomial.mem_degreeLT.mpr ?_
      exact (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (c j)).trans_lt
        (WithBot.coe_lt_coe.mpr j.isLt)
    have hpv : aeval A.toEuclideanLin p v = 0 := by
      rw [show p = ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) from rfl,
        haeval_sum c, hc]
    have hp0 := hall p hp_deg hpv
    intro j
    have hcoeff : p.coeff (j : ℕ) = c j := by
      dsimp only [p]; rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Fin.val_ne_of_ne hij.symm]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    rw [← hcoeff, hp0, Polynomial.coeff_zero]

/-- If a nonzero polynomial `p` annihilates `v` under `aeval A.toEuclideanLin`, then the Krylov
breakdown index is at most `p.natDegree`. -/
theorem krylovBreakdownIdx_le_of_aeval_eq_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    {p : 𝕜[X]} (hp0 : p ≠ 0) (hpv : aeval A.toEuclideanLin p v = 0) :
    A.krylovBreakdownIdx v ≤ p.natDegree := by
  by_contra! hlt
  have hmem : p ∈ Polynomial.degreeLT 𝕜 (p.natDegree + 1) := Polynomial.mem_degreeLT.mpr
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
  exact hp0 ((le_krylovBreakdownIdx_iff_forall_aeval_ne_zero A v (p.natDegree + 1)).mp
    hlt p hmem hpv)

/-- The order-$k$ Krylov Gram matrix $G_k(A, v)_{i,j} = \langle A^i v, A^j v \rangle$. -/
def krylovGram (A : Matrix I I 𝕜) (k : ℕ) (v : EuclideanSpace 𝕜 I) :
    Matrix (Fin k) (Fin k) 𝕜 :=
  Matrix.of fun (i j : Fin k) ↦ ⟪(A.toEuclideanLin ^ (i : ℕ)) v, (A.toEuclideanLin ^ (j : ℕ)) v⟫_𝕜

/-- Definitional expansion of `Matrix.krylovGram`. -/
theorem krylovGram_def (A : Matrix I I 𝕜) (k : ℕ) (v : EuclideanSpace 𝕜 I) :
    A.krylovGram k v = Matrix.of fun (i j : Fin k) ↦
      ⟪(A.toEuclideanLin ^ (i : ℕ)) v, (A.toEuclideanLin ^ (j : ℕ)) v⟫_𝕜 := by rfl

/-- Entrywise evaluation of `Matrix.krylovGram`. -/
@[simp, grind =] theorem krylovGram_apply (A : Matrix I I 𝕜) (k : ℕ)
    (v : EuclideanSpace 𝕜 I) (i j : Fin k) :
    A.krylovGram k v i j =
      ⟪(A.toEuclideanLin ^ (i : ℕ)) v, (A.toEuclideanLin ^ (j : ℕ)) v⟫_𝕜 := by rfl

/-- Every Krylov Gram matrix `A.krylovGram k v` is Hermitian. -/
theorem isHermitian_krylovGram (A : Matrix I I 𝕜) (k : ℕ) (v : EuclideanSpace 𝕜 I) :
    (A.krylovGram k v).IsHermitian := by
  ext i j; simp [conjTranspose_apply, RCLike.star_def, inner_conj_symm]

/-- Quadratic-form identity for the Krylov Gram matrix:
$c^* G_k(A, v) c = \bigl\|\sum_{j < k} c_j A^j v\bigr\|_2^2$. -/
theorem dotProduct_mulVec_krylovGram (A : Matrix I I 𝕜) (k : ℕ) (v : EuclideanSpace 𝕜 I)
    (c : Fin k → 𝕜) :
    star c ⬝ᵥ (A.krylovGram k v *ᵥ c) =
      ((‖∑ j : Fin k, c j • (A.toEuclideanLin ^ (j : ℕ)) v‖ ^ 2 : ℝ) : 𝕜) := by
  have hnorm : ((‖∑ j : Fin k, c j • (A.toEuclideanLin ^ (j : ℕ)) v‖ ^ 2 : ℝ) : 𝕜) =
      ⟪∑ j : Fin k, c j • (A.toEuclideanLin ^ (j : ℕ)) v,
        ∑ j : Fin k, c j • (A.toEuclideanLin ^ (j : ℕ)) v⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hnorm, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, dotProduct, mulVec, Pi.star_apply,
    krylovGram_apply, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Every Krylov Gram matrix `A.krylovGram k v` is positive semidefinite. -/
theorem posSemidef_krylovGram (A : Matrix I I 𝕜) (k : ℕ) (v : EuclideanSpace 𝕜 I) :
    (A.krylovGram k v).PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_krylovGram A k v) fun c ↦ by
    rw [dotProduct_mulVec_krylovGram]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The order-$k$ Krylov Gram matrix is positive definite if and only if $k \le m(A, v)$. -/
theorem posDef_krylovGram_iff_le_krylovBreakdownIdx (A : Matrix I I 𝕜) (k : ℕ)
    (v : EuclideanSpace 𝕜 I) :
    (A.krylovGram k v).PosDef ↔ k ≤ A.krylovBreakdownIdx v := by
  rw [posDef_iff_dotProduct_mulVec, le_krylovBreakdownIdx_iff_linearIndependent,
    Fintype.linearIndependent_iff]
  refine ⟨fun ⟨_, hpos⟩ c hc ↦ ?_, fun hli ↦ ⟨isHermitian_krylovGram A k v, fun c hc ↦ ?_⟩⟩
  · by_contra hne
    have hc_ne : c ≠ 0 := fun h ↦ hne fun j ↦ by simp [h]
    have hlt := hpos hc_ne
    rw [dotProduct_mulVec_krylovGram, hc, norm_zero, zero_pow two_ne_zero, RCLike.ofReal_zero]
      at hlt
    exact lt_irrefl 0 hlt
  · rw [dotProduct_mulVec_krylovGram, RCLike.ofReal_pos, sq_pos_iff, norm_ne_zero_iff]
    exact fun hsum ↦ hc (funext (hli c hsum))

/-- For fixed `A` and `k`, the Krylov Gram map `v ↦ A.krylovGram k v` is continuous. -/
@[fun_prop] theorem continuous_krylovGram (A : Matrix I I 𝕜) (k : ℕ) :
    Continuous (A.krylovGram k) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_; simp only [krylovGram_apply]
  have hpow (m : ℕ) : Continuous (fun v : EuclideanSpace 𝕜 I ↦ (A.toEuclideanLin ^ m) v) :=
    LinearMap.continuous_of_finiteDimensional (A.toEuclideanLin ^ m)
  exact (hpow i).inner (hpow j)

/-- The Krylov polynomial inner product
$\langle f, g \rangle_{A, v} = \langle f(A) v, g(A) v \rangle$. -/
noncomputable def krylovPolyInner (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (f g : 𝕜[X]) : 𝕜 :=
  ⟪aeval A.toEuclideanLin f v, aeval A.toEuclideanLin g v⟫_𝕜

/-- Definitional expansion of `Matrix.krylovPolyInner`. -/
theorem krylovPolyInner_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (f g : 𝕜[X]) :
    A.krylovPolyInner v f g = ⟪aeval A.toEuclideanLin f v, aeval A.toEuclideanLin g v⟫_𝕜 := by rfl

@[simp, grind =] theorem krylovPolyInner_zero_left (A : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (g : 𝕜[X]) :
    A.krylovPolyInner v 0 g = 0 := by simp [krylovPolyInner_def]

@[simp, grind =] theorem krylovPolyInner_zero_right (A : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (f : 𝕜[X]) :
    A.krylovPolyInner v f 0 = 0 := by simp [krylovPolyInner_def]

@[simp, grind =] theorem krylovPolyInner_zero_vec (A : Matrix I I 𝕜) (f g : 𝕜[X]) :
    A.krylovPolyInner 0 f g = 0 := by simp [krylovPolyInner_def]

@[simp] theorem krylovPolyInner_add_left (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (f₁ f₂ g : 𝕜[X]) :
    A.krylovPolyInner v (f₁ + f₂) g = A.krylovPolyInner v f₁ g + A.krylovPolyInner v f₂ g := by
  simp [krylovPolyInner_def, inner_add_left]

@[simp] theorem krylovPolyInner_add_right (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (f g₁ g₂ : 𝕜[X]) :
    A.krylovPolyInner v f (g₁ + g₂) = A.krylovPolyInner v f g₁ + A.krylovPolyInner v f g₂ := by
  simp [krylovPolyInner_def, inner_add_right]

@[simp] theorem krylovPolyInner_smul_left (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (c : 𝕜) (f g : 𝕜[X]) :
    A.krylovPolyInner v (c • f) g = star c * A.krylovPolyInner v f g := by
  simp [krylovPolyInner_def, inner_smul_left, RCLike.star_def]

@[simp] theorem krylovPolyInner_smul_right (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (c : 𝕜) (f g : 𝕜[X]) :
    A.krylovPolyInner v f (c • g) = c * A.krylovPolyInner v f g := by
  simp [krylovPolyInner_def, inner_smul_right]

@[simp] theorem krylovPolyInner_neg_left (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (f g : 𝕜[X]) :
    A.krylovPolyInner v (-f) g = -A.krylovPolyInner v f g := by simp [krylovPolyInner_def]

@[simp] theorem krylovPolyInner_neg_right (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (f g : 𝕜[X]) :
    A.krylovPolyInner v f (-g) = -A.krylovPolyInner v f g := by simp [krylovPolyInner_def]

@[simp] theorem krylovPolyInner_self_eq_norm_sq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (f : 𝕜[X]) : A.krylovPolyInner v f f = (‖aeval A.toEuclideanLin f v‖ : 𝕜) ^ 2 := by
  rw [krylovPolyInner_def, inner_self_eq_norm_sq_to_K]

/-- Conjugate symmetry of `Matrix.krylovPolyInner`. -/
theorem krylovPolyInner_conj_symm (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (f g : 𝕜[X]) :
    star (A.krylovPolyInner v f g) = A.krylovPolyInner v g f := by
  rw [krylovPolyInner_def, krylovPolyInner_def, RCLike.star_def, inner_conj_symm]

end KrylovGradeAndGram

/-! ### 2. Real symmetric spectral expansion, eigenprojections, and active eigenvalues -/

section RealSymmetricSpectral
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma isSymmetric_aeval_toEuclideanLin {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) : (aeval A.toEuclideanLin p).IsSymmetric := by
  have hsym : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hpow : ∀ n : ℕ, (A.toEuclideanLin ^ n).IsSymmetric := fun n ↦ by
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      have hcomm : (A.toEuclideanLin ^ n) (A.toEuclideanLin y) =
          A.toEuclideanLin ((A.toEuclideanLin ^ n) y) := by
        simpa only [mul_apply_eq_comp] using
          LinearMap.congr_fun (Commute.pow_left (Commute.refl A.toEuclideanLin) n) y
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hsym, hcomm]
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    intro x y
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, hf x y, hg x y]
  | monomial n c =>
    intro x y
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      hpow n x y]

/-- For real symmetric `A`, polynomial multiplication transfers from the left slot of
`krylovPolyInner` to the right slot:
$\langle f g, h \rangle_{A, v} = \langle f, g h \rangle_{A, v}$. -/
theorem IsHermitian.krylovPolyInner_mul_left {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (f g h : ℝ[X]) :
    A.krylovPolyInner v (f * g) h = A.krylovPolyInner v f (g * h) := by
  rw [krylovPolyInner_def, krylovPolyInner_def, mul_comm f g, map_mul, map_mul,
    mul_apply_eq_comp, mul_apply_eq_comp]
  exact isSymmetric_aeval_toEuclideanLin hA g _ _

/-- For real symmetric `A`, polynomial multiplication transfers from the right slot of
`krylovPolyInner` to the left slot:
$\langle f, g h \rangle_{A, v} = \langle f g, h \rangle_{A, v}$. -/
theorem IsHermitian.krylovPolyInner_mul_right {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (f g h : ℝ[X]) :
    A.krylovPolyInner v f (g * h) = A.krylovPolyInner v (f * g) h :=
  (hA.krylovPolyInner_mul_left v f g h).symm

/-- Evaluating `krylovPolyInner` against `1`:
$\langle f g, 1 \rangle_{A, v} = \langle f, g \rangle_{A, v}$. -/
theorem IsHermitian.krylovPolyInner_mul_one {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (f g : ℝ[X]) :
    A.krylovPolyInner v (f * g) 1 = A.krylovPolyInner v f g := by
  rw [hA.krylovPolyInner_mul_left, mul_one]

/-- Real symmetry of `Matrix.krylovPolyInner` for real symmetric matrices. -/
theorem IsHermitian.krylovPolyInner_symm {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (f g : ℝ[X]) :
    A.krylovPolyInner v f g = A.krylovPolyInner v g f := by
  rw [← hA.krylovPolyInner_mul_one, mul_comm, hA.krylovPolyInner_mul_one]

/-- The finite set of distinct real eigenvalues of a symmetric matrix `A`. -/
noncomputable def IsHermitian.spectrumFinset {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    Finset ℝ :=
  @Finset.image I ℝ (Classical.decEq ℝ) hA.eigenvalues Finset.univ

/-- Definitional expansion of `Matrix.IsHermitian.spectrumFinset`. -/
theorem IsHermitian.spectrumFinset_def {A : Matrix I I ℝ} (hA : A.IsHermitian) :
    hA.spectrumFinset = @Finset.image I ℝ (Classical.decEq ℝ) hA.eigenvalues Finset.univ := by
  rfl

/-- Membership characterization for `Matrix.IsHermitian.spectrumFinset`. -/
@[simp, grind =] theorem IsHermitian.mem_spectrumFinset_iff {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (μ : ℝ) :
    μ ∈ hA.spectrumFinset ↔ ∃ i : I, hA.eigenvalues i = μ := by
  classical
  rw [spectrumFinset_def]
  convert Finset.mem_image using 1
  simp

/-- When `I` is nonempty, `hA.spectrumFinset` is nonempty. -/
theorem IsHermitian.spectrumFinset_nonempty [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.IsHermitian) : hA.spectrumFinset.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨hA.eigenvalues i, (hA.mem_spectrumFinset_iff _).mpr ⟨i, rfl⟩⟩

/-- The orthogonal projection of `v` onto the `μ`-eigenspace of a real symmetric matrix `A`. -/
noncomputable def IsHermitian.eigenProjection {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (v : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  ∑ i ∈ @Finset.filter I (fun i ↦ hA.eigenvalues i = μ) (Classical.decPred _) Finset.univ,
    ⟪hA.eigenvectorBasis i, v⟫_ℝ • hA.eigenvectorBasis i

/-- Definitional expansion of `Matrix.IsHermitian.eigenProjection`. -/
theorem IsHermitian.eigenProjection_def {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (v : EuclideanSpace ℝ I) :
    hA.eigenProjection μ v =
      ∑ i ∈ @Finset.filter I (fun i ↦ hA.eigenvalues i = μ) (Classical.decPred _) Finset.univ,
        ⟪hA.eigenvectorBasis i, v⟫_ℝ • hA.eigenvectorBasis i := by rfl

@[simp, grind =] theorem IsHermitian.eigenProjection_zero {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (μ : ℝ) : hA.eigenProjection μ 0 = 0 := by simp [eigenProjection_def]

@[simp] theorem IsHermitian.eigenProjection_add {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (u v : EuclideanSpace ℝ I) :
    hA.eigenProjection μ (u + v) = hA.eigenProjection μ u + hA.eigenProjection μ v := by
  simp [eigenProjection_def, inner_add_right, add_smul, Finset.sum_add_distrib]

@[simp] theorem IsHermitian.eigenProjection_smul {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ c : ℝ) (v : EuclideanSpace ℝ I) :
    hA.eigenProjection μ (c • v) = c • hA.eigenProjection μ v := by
  simp [eigenProjection_def, inner_smul_right, smul_smul, Finset.smul_sum]

@[simp] theorem IsHermitian.eigenProjection_neg {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (v : EuclideanSpace ℝ I) :
    hA.eigenProjection μ (-v) = -hA.eigenProjection μ v := by simp [eigenProjection_def]

private lemma toEuclideanLin_eigenvectorBasis_real {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (i : I) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  simpa [toEuclideanLin, toLpLin_apply] using hA.mulVec_eigenvectorBasis i

/-- The image of `hA.eigenProjection μ v` lies in the `μ`-eigenspace of `A`. -/
theorem IsHermitian.toEuclideanLin_eigenProjection {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (v : EuclideanSpace ℝ I) :
    A.toEuclideanLin (hA.eigenProjection μ v) = μ • hA.eigenProjection μ v := by
  classical
  rw [eigenProjection_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hμ : hA.eigenvalues i = μ := (Finset.mem_filter.mp hi).2
  rw [map_smul, toEuclideanLin_eigenvectorBasis_real, hμ, smul_comm]

private lemma aeval_toEuclideanLin_eigenvector_of_eq (A : Matrix I I ℝ)
    (u : EuclideanSpace ℝ I) (μ : ℝ) (hu : A.toEuclideanLin u = μ • u) (p : ℝ[X]) :
    aeval A.toEuclideanLin p u = p.eval μ • u := by
  have hpow : ∀ n : ℕ, (A.toEuclideanLin ^ n) u = μ ^ n • u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hu, smul_smul,
        pow_succ', mul_comm μ]
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, eval_add, add_smul, hf, hg]
  | monomial n c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, eval_monomial, hpow n, smul_smul]

/-- Polynomial action on an eigenprojection scales by `p.eval μ`. -/
theorem IsHermitian.aeval_toEuclideanLin_eigenProjection {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (p : ℝ[X]) (v : EuclideanSpace ℝ I) :
    aeval A.toEuclideanLin p (hA.eigenProjection μ v) = p.eval μ • hA.eigenProjection μ v :=
  aeval_toEuclideanLin_eigenvector_of_eq A _ μ (hA.toEuclideanLin_eigenProjection μ v) p

/-- Eigenprojections corresponding to distinct eigenvalues are orthogonal. -/
theorem IsHermitian.inner_eigenProjection_of_ne {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {μ ν : ℝ} (hμν : μ ≠ ν) (u v : EuclideanSpace ℝ I) :
    ⟪hA.eigenProjection μ u, hA.eigenProjection ν v⟫_ℝ = 0 := by
  classical
  rw [eigenProjection_def, eigenProjection_def, sum_inner]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ by
    subst h
    exact hμν ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  rw [inner_smul_left, inner_smul_right, hA.eigenvectorBasis.orthonormal.inner_eq_zero hij,
    mul_zero, mul_zero]

/-- Continuity of the `μ`-eigenprojection map `v ↦ hA.eigenProjection μ v`. -/
@[fun_prop] theorem IsHermitian.continuous_eigenProjection {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (μ : ℝ) : Continuous (hA.eigenProjection μ) := by
  classical
  have hlin : hA.eigenProjection μ =
      (∑ i ∈ @Finset.filter I (fun i ↦ hA.eigenvalues i = μ) (Classical.decPred _) Finset.univ,
        (innerSL ℝ (hA.eigenvectorBasis i)).smulRight (hA.eigenvectorBasis i)) := by
    ext v; simp [eigenProjection_def, Finset.sum_apply]
  rw [hlin]; exact ContinuousLinearMap.continuous _

/-- Outside `hA.spectrumFinset`, the `μ`-eigenprojection vanishes identically. -/
theorem IsHermitian.eigenProjection_eq_zero_of_notMem {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {μ : ℝ} (hμ : μ ∉ hA.spectrumFinset) (v : EuclideanSpace ℝ I) :
    hA.eigenProjection μ v = 0 := by
  classical
  rw [eigenProjection_def, Finset.sum_eq_zero]
  intro i hi
  exact absurd ((hA.mem_spectrumFinset_iff _).mpr ⟨i, (Finset.mem_filter.mp hi).2⟩) hμ

/-- Spectral resolution of a vector `v` as the sum of its eigenprojections over
`hA.spectrumFinset`. -/
theorem IsHermitian.sum_eigenProjection {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) :
    ∑ μ ∈ hA.spectrumFinset, hA.eigenProjection μ v = v := by
  classical
  have hfib : (∑ μ ∈ hA.spectrumFinset, hA.eigenProjection μ v) =
      ∑ i : I, ⟪hA.eigenvectorBasis i, v⟫_ℝ • hA.eigenvectorBasis i := by
    have hcongr : (∑ μ ∈ hA.spectrumFinset, hA.eigenProjection μ v) =
        ∑ μ ∈ hA.spectrumFinset, ∑ i ∈ Finset.univ with hA.eigenvalues i = μ,
          ⟪hA.eigenvectorBasis i, v⟫_ℝ • hA.eigenvectorBasis i := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [eigenProjection_def]
    rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ (hA.mem_spectrumFinset_iff _).mpr ⟨i, rfl⟩)
      (fun i ↦ ⟪hA.eigenvectorBasis i, v⟫_ℝ • hA.eigenvectorBasis i)
  rw [hfib, hA.eigenvectorBasis.sum_repr' v]

/-- Inner product with an eigenprojection in the left slot is idempotent in the right slot. -/
theorem IsHermitian.inner_eigenProjection_left {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (μ : ℝ) (u v : EuclideanSpace ℝ I) :
    ⟪hA.eigenProjection μ u, v⟫_ℝ = ⟪hA.eigenProjection μ u, hA.eigenProjection μ v⟫_ℝ := by
  classical
  conv_lhs => rw [← hA.sum_eigenProjection v]
  rw [inner_sum]
  by_cases hμ : μ ∈ hA.spectrumFinset
  · rw [Finset.sum_eq_single μ]
    · intro ν _ hνμ; exact hA.inner_eigenProjection_of_ne hνμ.symm u v
    · intro h; exact absurd hμ h
  · simp [hA.eigenProjection_eq_zero_of_notMem hμ u]

/-- Spectral expansion of `aeval A.toEuclideanLin p v` over `hA.spectrumFinset`. -/
theorem IsHermitian.aeval_toEuclideanLin_eq_sum_eigenProjection {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) (v : EuclideanSpace ℝ I) :
    aeval A.toEuclideanLin p v =
      ∑ μ ∈ hA.spectrumFinset, p.eval μ • hA.eigenProjection μ v := by
  conv_lhs => rw [← hA.sum_eigenProjection v]; rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ hA.aeval_toEuclideanLin_eigenProjection μ p v

/-- Spectral expansion of the polynomial inner product $\langle f(A) v, g(A) v \rangle$. -/
theorem IsHermitian.inner_aeval_toEuclideanLin_eq_sum {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (f g : ℝ[X]) (v : EuclideanSpace ℝ I) :
    ⟪aeval A.toEuclideanLin f v, aeval A.toEuclideanLin g v⟫_ℝ =
      ∑ μ ∈ hA.spectrumFinset, f.eval μ * g.eval μ * ‖hA.eigenProjection μ v‖ ^ 2 := by
  classical
  rw [hA.aeval_toEuclideanLin_eq_sum_eigenProjection f v,
    hA.aeval_toEuclideanLin_eq_sum_eigenProjection g v, sum_inner]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single μ]
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply,
      star_trivial]; ring
  · intro ν _ hνμ
    rw [inner_smul_left, inner_smul_right, hA.inner_eigenProjection_of_ne hνμ.symm, mul_zero,
      mul_zero]
  · exact fun h ↦ absurd hμ h

/-- Spectral Parseval identity for $\|p(A) v\|_2^2$. -/
theorem IsHermitian.norm_sq_aeval_toEuclideanLin_eq_sum {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) (v : EuclideanSpace ℝ I) :
    ‖aeval A.toEuclideanLin p v‖ ^ 2 =
      ∑ μ ∈ hA.spectrumFinset, p.eval μ ^ 2 * ‖hA.eigenProjection μ v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hA.inner_aeval_toEuclideanLin_eq_sum p p v]
  refine Finset.sum_congr rfl fun μ _ ↦ by ring

/-- Spectral supremum bound $\|p(A) v\|_2^2 \le \bigl(\max_{\mu \in \sigma(A)} p(\mu)^2\bigr)
\|v\|_2^2$ on nonempty index types. -/
theorem IsHermitian.norm_sq_aeval_le_sup_eval_sq_mul_norm_sq [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (p : ℝ[X]) (v : EuclideanSpace ℝ I) :
    ‖aeval A.toEuclideanLin p v‖ ^ 2 ≤
      hA.spectrumFinset.sup' hA.spectrumFinset_nonempty (fun μ ↦ p.eval μ ^ 2) * ‖v‖ ^ 2 := by
  rw [hA.norm_sq_aeval_toEuclideanLin_eq_sum p v]
  have hle : ∑ μ ∈ hA.spectrumFinset, p.eval μ ^ 2 * ‖hA.eigenProjection μ v‖ ^ 2 ≤
      ∑ μ ∈ hA.spectrumFinset, hA.spectrumFinset.sup' hA.spectrumFinset_nonempty
        (fun ν ↦ p.eval ν ^ 2) * ‖hA.eigenProjection μ v‖ ^ 2 :=
    Finset.sum_le_sum fun μ hμ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun ν ↦ p.eval ν ^ 2) hμ) (sq_nonneg _)
  have hv_sq : ‖v‖ ^ 2 = ∑ μ ∈ hA.spectrumFinset, ‖hA.eigenProjection μ v‖ ^ 2 := by
    simpa using hA.norm_sq_aeval_toEuclideanLin_eq_sum 1 v
  rwa [← Finset.mul_sum, ← hv_sq] at hle

/-- The set of active eigenvalues of `v` with respect to real symmetric `A`: those eigenvalues `μ`
on which `v` has nonzero eigenprojection. -/
noncomputable def IsHermitian.activeEigenvalues {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) : Finset ℝ :=
  @Finset.filter ℝ (fun μ ↦ hA.eigenProjection μ v ≠ 0) (Classical.decPred _) hA.spectrumFinset

/-- Definitional expansion of `Matrix.IsHermitian.activeEigenvalues`. -/
theorem IsHermitian.activeEigenvalues_def {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) :
    hA.activeEigenvalues v =
      @Finset.filter ℝ (fun μ ↦ hA.eigenProjection μ v ≠ 0) (Classical.decPred _)
        hA.spectrumFinset := by rfl

/-- An eigenvalue `μ` is active for `v` iff `hA.eigenProjection μ v ≠ 0`. -/
@[simp, grind =] theorem IsHermitian.mem_activeEigenvalues_iff {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (μ : ℝ) :
    μ ∈ hA.activeEigenvalues v ↔ hA.eigenProjection μ v ≠ 0 := by
  classical
  rw [activeEigenvalues_def,
    @Finset.mem_filter ℝ (fun μ ↦ hA.eigenProjection μ v ≠ 0) (Classical.decPred _)]
  refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
  by_contra hnot
  exact hne (hA.eigenProjection_eq_zero_of_notMem hnot v)

/-- Every active eigenvalue belongs to `hA.spectrumFinset`. -/
theorem IsHermitian.activeEigenvalues_subset_spectrumFinset {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) :
    hA.activeEigenvalues v ⊆ hA.spectrumFinset := by
  intro μ hμ
  rw [activeEigenvalues_def,
    @Finset.mem_filter ℝ (fun μ ↦ hA.eigenProjection μ v ≠ 0) (Classical.decPred _)] at hμ
  exact hμ.1

/-- The zero vector has no active eigenvalues. -/
@[simp, grind =] theorem IsHermitian.activeEigenvalues_zero {A : Matrix I I ℝ}
    (hA : A.IsHermitian) : hA.activeEigenvalues 0 = ∅ := by ext μ; simp

/-- Scaling a vector by a nonzero scalar preserves its active eigenvalue set. -/
theorem IsHermitian.activeEigenvalues_smul_of_ne_zero {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) {c : ℝ} (hc : c ≠ 0) :
    hA.activeEigenvalues (c • v) = hA.activeEigenvalues v := by ext μ; simp [hc]

/-- The canonical normalized eigenprojection direction of `v` at eigenvalue `μ`. -/
noncomputable def IsHermitian.activeUnitEigenvector {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (μ : ℝ) : EuclideanSpace ℝ I :=
  ‖hA.eigenProjection μ v‖⁻¹ • hA.eigenProjection μ v

/-- Definitional expansion of `Matrix.IsHermitian.activeUnitEigenvector`. -/
theorem IsHermitian.activeUnitEigenvector_def {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (μ : ℝ) :
    hA.activeUnitEigenvector v μ = ‖hA.eigenProjection μ v‖⁻¹ • hA.eigenProjection μ v := by rfl

/-- On active eigenvalues, `hA.activeUnitEigenvector v μ` has unit norm. -/
theorem IsHermitian.norm_activeUnitEigenvector_eq_one {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ I} {μ : ℝ} (hμ : μ ∈ hA.activeEigenvalues v) :
    ‖hA.activeUnitEigenvector v μ‖ = 1 := by
  have hne : ‖hA.eigenProjection μ v‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((hA.mem_activeEigenvalues_iff v μ).mp hμ)
  rw [activeUnitEigenvector_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]

/-- The active unit eigenvectors of `v` form an orthonormal family indexed by active
eigenvalues. -/
theorem IsHermitian.inner_activeUnitEigenvector_eq {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ I} {μ : ℝ} (hμ : μ ∈ hA.activeEigenvalues v) (ν : ℝ) :
    ⟪hA.activeUnitEigenvector v μ, hA.activeUnitEigenvector v ν⟫_ℝ =
      if μ = ν then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [real_inner_self_eq_norm_sq, hA.norm_activeUnitEigenvector_eq_one hμ, one_pow]
  · rw [activeUnitEigenvector_def, activeUnitEigenvector_def, inner_smul_left, inner_smul_right,
      hA.inner_eigenProjection_of_ne h v v, mul_zero, mul_zero]

/-- `hA.activeUnitEigenvector v μ` is an eigenvector of `A` with eigenvalue `μ` (or zero when `μ`
is inactive). -/
theorem IsHermitian.toEuclideanLin_activeUnitEigenvector {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (μ : ℝ) :
    A.toEuclideanLin (hA.activeUnitEigenvector v μ) = μ • hA.activeUnitEigenvector v μ := by
  rw [activeUnitEigenvector_def, map_smul, hA.toEuclideanLin_eigenProjection, smul_comm]

/-- Polynomial evaluation on `hA.activeUnitEigenvector v μ` scales by `p.eval μ`. -/
theorem IsHermitian.aeval_toEuclideanLin_activeUnitEigenvector {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (μ : ℝ) (p : ℝ[X]) :
    aeval A.toEuclideanLin p (hA.activeUnitEigenvector v μ) =
      p.eval μ • hA.activeUnitEigenvector v μ := by
  rw [activeUnitEigenvector_def, map_smul, hA.aeval_toEuclideanLin_eigenProjection, smul_comm]

/-- The overlap of `hA.activeUnitEigenvector v μ` with `v` equals `‖hA.eigenProjection μ v‖`. -/
theorem IsHermitian.inner_activeUnitEigenvector_eq_norm_eigenProjection {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) (μ : ℝ) :
    ⟪hA.activeUnitEigenvector v μ, v⟫_ℝ = ‖hA.eigenProjection μ v‖ := by
  by_cases h0 : hA.eigenProjection μ v = 0
  · simp [activeUnitEigenvector_def, h0]
  · have hnorm : ‖hA.eigenProjection μ v‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    rw [activeUnitEigenvector_def, inner_smul_left, starRingEnd_apply, star_trivial,
      hA.inner_eigenProjection_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm, one_mul]

/-- Spectral expansion of `v` in the orthonormal basis of its active unit eigenvectors. -/
theorem IsHermitian.sum_inner_activeUnitEigenvector {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) :
    v = ∑ μ ∈ hA.activeEigenvalues v,
      ⟪hA.activeUnitEigenvector v μ, v⟫_ℝ • hA.activeUnitEigenvector v μ := by
  symm
  calc
    (∑ μ ∈ hA.activeEigenvalues v,
        ⟪hA.activeUnitEigenvector v μ, v⟫_ℝ • hA.activeUnitEigenvector v μ)
        = ∑ μ ∈ hA.activeEigenvalues v, hA.eigenProjection μ v := by
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          have hnorm : ‖hA.eigenProjection μ v‖ ≠ 0 :=
            norm_ne_zero_iff.mpr ((hA.mem_activeEigenvalues_iff v μ).mp hμ)
          rw [hA.inner_activeUnitEigenvector_eq_norm_eigenProjection, activeUnitEigenvector_def,
            smul_smul, mul_inv_cancel₀ hnorm, one_smul]
    _ = ∑ μ ∈ hA.spectrumFinset, hA.eigenProjection μ v := by
          refine Finset.sum_subset (hA.activeEigenvalues_subset_spectrumFinset v) ?_
          intro μ _ hnot
          by_contra hne
          exact hnot ((hA.mem_activeEigenvalues_iff v μ).mpr hne)
    _ = v := hA.sum_eigenProjection v

/-- Overlap of `hA.activeUnitEigenvector v μ` with `p(A) v`. -/
theorem IsHermitian.inner_activeUnitEigenvector_aeval {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ I) (μ : ℝ) (p : ℝ[X]) :
    ⟪hA.activeUnitEigenvector v μ, aeval A.toEuclideanLin p v⟫_ℝ =
      p.eval μ * ⟪hA.activeUnitEigenvector v μ, v⟫_ℝ := by
  rw [← isSymmetric_aeval_toEuclideanLin hA p, hA.aeval_toEuclideanLin_activeUnitEigenvector,
    inner_smul_left, starRingEnd_apply, star_trivial]

private lemma eigenProjection_aeval {A : Matrix I I ℝ} (hA : A.IsHermitian) (μ : ℝ)
    (p : ℝ[X]) (v : EuclideanSpace ℝ I) :
    hA.eigenProjection μ (aeval A.toEuclideanLin p v) = p.eval μ • hA.eigenProjection μ v := by
  classical
  rw [IsHermitian.eigenProjection_def, IsHermitian.eigenProjection_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hμ : hA.eigenvalues i = μ := (Finset.mem_filter.mp hi).2
  have hae : aeval A.toEuclideanLin p (hA.eigenvectorBasis i) =
      p.eval μ • hA.eigenvectorBasis i :=
    aeval_toEuclideanLin_eigenvector_of_eq A _ μ
      (by rw [toEuclideanLin_eigenvectorBasis_real, hμ]) p
  rw [← isSymmetric_aeval_toEuclideanLin hA p, hae, inner_smul_left, starRingEnd_apply,
    star_trivial, smul_smul]

/-- Active eigenvalues of `p(A) v` are a subset of the active eigenvalues of `v`. -/
theorem IsHermitian.activeEigenvalues_aeval_subset {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) (v : EuclideanSpace ℝ I) :
    hA.activeEigenvalues (aeval A.toEuclideanLin p v) ⊆ hA.activeEigenvalues v := by
  intro μ hμ
  rw [mem_activeEigenvalues_iff, eigenProjection_aeval, smul_ne_zero_iff] at hμ
  exact (hA.mem_activeEigenvalues_iff v μ).mpr hμ.2

/-- An eigenvalue `μ` is active for `p(A) v` iff it is active for `v` and `p(μ) ≠ 0`. -/
theorem IsHermitian.mem_activeEigenvalues_aeval_iff {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (p : ℝ[X]) (v : EuclideanSpace ℝ I) (μ : ℝ) :
    μ ∈ hA.activeEigenvalues (aeval A.toEuclideanLin p v) ↔
      μ ∈ hA.activeEigenvalues v ∧ p.eval μ ≠ 0 := by
  rw [mem_activeEigenvalues_iff, mem_activeEigenvalues_iff, eigenProjection_aeval,
    smul_ne_zero_iff, and_comm]

/-- For a real symmetric matrix `A`, the Krylov breakdown index `A.krylovBreakdownIdx v` equals
the number of active eigenvalues `(hA.activeEigenvalues v).card`. -/
theorem IsHermitian.krylovBreakdownIdx_eq_card_activeEigenvalues {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (v : EuclideanSpace ℝ I) :
    A.krylovBreakdownIdx v = (hA.activeEigenvalues v).card := by
  classical
  let S := hA.activeEigenvalues v
  refine le_antisymm ?_ ?_
  · let q : ℝ[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
    have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦
      Polynomial.monic_X_sub_C _
    have hq_deg : q.natDegree = S.card := by
      have h := Polynomial.natDegree_prod_of_monic (s := S)
        (f := fun μ : ℝ ↦ Polynomial.X - Polynomial.C μ) (fun _ _ ↦ Polynomial.monic_X_sub_C _)
      simp [q]
    have hq_eval : aeval A.toEuclideanLin q v = 0 := by
      rw [hA.aeval_toEuclideanLin_eq_sum_eigenProjection]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      by_cases hν : ν ∈ S
      · have hq0 : q.eval ν = 0 := by
          dsimp only [q]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hν (by simp)
        rw [hq0, zero_smul]
      · have hproj0 : hA.eigenProjection ν v = 0 := by
          by_contra hne; exact hν ((hA.mem_activeEigenvalues_iff v ν).mpr hne)
        rw [hproj0, smul_zero]
    exact (krylovBreakdownIdx_le_of_aeval_eq_zero A v hq_monic.ne_zero hq_eval).trans_eq hq_deg
  · rw [le_krylovBreakdownIdx_iff_forall_aeval_ne_zero]
    intro p hp hpv
    by_contra hp0
    have hsum : ∑ μ ∈ hA.spectrumFinset, p.eval μ ^ 2 * ‖hA.eigenProjection μ v‖ ^ 2 = 0 := by
      rw [← hA.norm_sq_aeval_toEuclideanLin_eq_sum p v, hpv, norm_zero, zero_pow two_ne_zero]
    have hroots : S ⊆ p.roots.toFinset := by
      intro μ hμ
      have hterm : p.eval μ ^ 2 * ‖hA.eigenProjection μ v‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun ν _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) |>.mp
          hsum μ (hA.activeEigenvalues_subset_spectrumFinset v hμ)
      have hnorm_pos : 0 < ‖hA.eigenProjection μ v‖ ^ 2 := sq_pos_iff.mpr
        (norm_ne_zero_iff.mpr ((hA.mem_activeEigenvalues_iff v μ).mp hμ))
      have hev : p.eval μ = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hnorm_pos.ne')
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hev)
    have hcard_le : S.card ≤ p.natDegree := (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    have hdeg_lt : (p.natDegree : WithBot ℕ) < S.card := by
      rw [← Polynomial.degree_eq_natDegree hp0]; exact Polynomial.mem_degreeLT.mp hp
    have hdeg_nat : p.natDegree < S.card := WithBot.coe_lt_coe.mp hdeg_lt
    omega

/-- Upper semicontinuity of active eigenvalue supports at cluster points: if `vStar` is a cluster
point of `v` along a filter `l` and `hA.activeEigenvalues (v k) ⊆ T` eventually along `l`, then
`hA.activeEigenvalues vStar ⊆ T`. -/
theorem IsHermitian.activeEigenvalues_mapClusterPt_subset {α : Type*} {l : Filter α}
    {A : Matrix I I ℝ} (hA : A.IsHermitian)
    {v : α → EuclideanSpace ℝ I} {vStar : EuclideanSpace ℝ I} {T : Finset ℝ}
    (hclust : MapClusterPt vStar l v) (hsub : ∀ᶠ k in l, hA.activeEigenvalues (v k) ⊆ T) :
    hA.activeEigenvalues vStar ⊆ T := by
  intro μ hμ
  have hmem : {w : EuclideanSpace ℝ I | hA.eigenProjection μ w ≠ 0} ∈ 𝓝 vStar :=
    ((hA.continuous_eigenProjection μ).isOpen_preimage _ isOpen_ne).mem_nhds
      ((hA.mem_activeEigenvalues_iff vStar μ).mp hμ)
  have hfreq : ∃ᶠ k in l, hA.eigenProjection μ (v k) ≠ 0 :=
    mapClusterPt_iff_frequently.mp hclust _ hmem
  obtain ⟨k, hk_ne, hk_sub⟩ := (hfreq.and_eventually hsub).exists
  exact hk_sub ((hA.mem_activeEigenvalues_iff (v k) μ).mpr hk_ne)

end RealSymmetricSpectral

/-! ### 3. Concrete `Fin 3` non-vacuity and sharpness witnesses -/

section FinThreeWitness

private lemma aeval_diagonal_apply {n : ℕ} (d : Fin n → ℝ) (p : ℝ[X])
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (aeval (Matrix.diagonal d).toEuclideanLin p v) i = p.eval (d i) * v i := by
  have hpow : ∀ k : ℕ, ((Matrix.diagonal d).toEuclideanLin ^ k) v i = d i ^ k * v i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      simp [toEuclideanLin, toLpLin_apply, mulVec_diagonal, ih]
      ring
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, add_mul]
  | monomial k c =>
    simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, one_mul, hpow k]
    ring

/-- Concrete `Fin 3` non-vacuity and sharpness witnesses for Krylov grade and Gram positive
definiteness: `A₁ = diag(1, 2, 3)` and `v = (1, 1, 1)` achieve full grade `3` with positive
definite `krylovGram 3`, whereas `A₂ = diag(1, 1, 3)` has repeated eigenvalue `1` so its Krylov
grade drops to `2` and `krylovGram 3` is not positive definite. -/
theorem exists_krylovBreakdownIdx_fin_three_witness :
    ∃ (A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      A₁.krylovBreakdownIdx v = 3 ∧ (A₁.krylovGram 3 v).PosDef ∧
      A₂.krylovBreakdownIdx v = 2 ∧ ¬ (A₂.krylovGram 3 v).PosDef := by
  let d₁ : Fin 3 → ℝ := ![1, 2, 3]
  let d₂ : Fin 3 → ℝ := ![1, 1, 3]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d₁
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d₂
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hA₁ : A₁.IsHermitian := isHermitian_diagonal_of_self_adjoint d₁ (by ext i; simp)
  have hA₂ : A₂.IsHermitian := isHermitian_diagonal_of_self_adjoint d₂ (by ext i; simp)
  have hv_one (i : Fin 3) : v i = 1 := by fin_cases i <;> rfl
  have hgrade₁_ge : 3 ≤ A₁.krylovBreakdownIdx v := by
    rw [le_krylovBreakdownIdx_iff_forall_aeval_ne_zero]
    intro p hp hpv
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hpv
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hpv
    have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hpv
    simp only [A₁, d₁, aeval_diagonal_apply, hv_one, mul_one, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    have hrepr := eq_sum_fin_of_mem_degreeLT hp
    rw [Fin.sum_univ_three] at hrepr
    have heval (x : ℝ) : p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := by
      conv_lhs => rw [hrepr]; simp [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have e0 := heval 1; have e1 := heval 2; have e2 := heval 3
    have hc0 : p.coeff 0 = 0 := by linarith
    have hc1 : p.coeff 1 = 0 := by linarith
    have hc2 : p.coeff 2 = 0 := by linarith
    rw [hrepr]; simp [hc0, hc1, hc2]
  have hgrade₁ : A₁.krylovBreakdownIdx v = 3 :=
    le_antisymm ((krylovBreakdownIdx_le_card A₁ v).trans (by simp)) hgrade₁_ge
  have hgram₁ : (A₁.krylovGram 3 v).PosDef :=
    (posDef_krylovGram_iff_le_krylovBreakdownIdx A₁ 3 v).mpr hgrade₁_ge
  have hgrade₂_le : A₂.krylovBreakdownIdx v ≤ 2 := by
    let p : ℝ[X] := (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3)
    have hp_ne : p ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 3)
    have hp_deg : p.natDegree = 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 3),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hpv : aeval A₂.toEuclideanLin p v = 0 := by
      apply WithLp.ofLp_injective 2; ext i; simp only [A₂, WithLp.ofLp_zero, Pi.zero_apply]
      change (aeval (Matrix.diagonal d₂).toEuclideanLin p v) i = 0
      rw [aeval_diagonal_apply]; fin_cases i <;> simp [p, d₂]
    exact (krylovBreakdownIdx_le_of_aeval_eq_zero A₂ v hp_ne hpv).trans_eq hp_deg
  have hgrade₂_ge : 2 ≤ A₂.krylovBreakdownIdx v := by
    rw [le_krylovBreakdownIdx_iff_forall_aeval_ne_zero]
    intro p hp hpv
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hpv
    have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hpv
    simp only [A₂, d₂, aeval_diagonal_apply, hv_one, mul_one, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h2
    have hrepr := eq_sum_fin_of_mem_degreeLT hp; rw [Fin.sum_univ_two] at hrepr
    have heval (x : ℝ) : p.eval x = p.coeff 0 + p.coeff 1 * x := by
      conv_lhs => rw [hrepr]; simp [eval_add, eval_mul, eval_C, eval_X]
    have e0 := heval 1; have e2 := heval 3
    have hc0 : p.coeff 0 = 0 := by linarith
    have hc1 : p.coeff 1 = 0 := by linarith
    rw [hrepr]; simp [hc0, hc1]
  have hgrade₂ : A₂.krylovBreakdownIdx v = 2 := le_antisymm hgrade₂_le hgrade₂_ge
  have hgram₂ : ¬ (A₂.krylovGram 3 v).PosDef := by
    rw [posDef_krylovGram_iff_le_krylovBreakdownIdx, hgrade₂]; omega
  exact ⟨A₁, A₂, v, hA₁, hA₂, hgrade₁, hgram₁, hgrade₂, hgram₂⟩

end FinThreeWitness

end Matrix
