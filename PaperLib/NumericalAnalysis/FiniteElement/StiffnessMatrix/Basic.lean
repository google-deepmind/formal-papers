module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Galerkin Stiffness and Mass Matrices, Spectral Conditioning, and Preconditioning

This module develops the abstract matrix-theoretic and spectral conditioning foundations of
Galerkin finite element discretizations on real inner product and normed spaces: Galerkin stiffness
matrices, Gram mass matrices, extremal eigenvalues and Euclidean spectral condition numbers of real
symmetric positive definite matrices, positive definiteness criteria, the Rayleigh–Poincaré–inverse
conditioning bound, and congruent preconditioning bounds.

## Main declarations

* `Matrix.galerkinStiffness`, `Matrix.gramMass`: Galerkin stiffness matrix
  `(K_{a, Φ})_{ij} = a(Φ_j, Φ_i)` and Gram mass matrix `(M_{ι, Φ})_{ij} = ⟪ι(Φ_j), ι(Φ_i)⟫_ℝ`.
* `Matrix.IsSymm.minEigenvalue`, `Matrix.IsSymm.maxEigenvalue`, `Matrix.PosDef.spectralCond`:
  extremal eigenvalues and Euclidean spectral condition number `κ₂(A) = λ_max(A) / λ_min(A)`.
* `Matrix.posDef_galerkinStiffness`, `Matrix.posDef_gramMass`,
  `Matrix.minEigenvalue_galerkinStiffness_ge`, `Matrix.maxEigenvalue_galerkinStiffness_le`,
  `Matrix.spectralCond_galerkinStiffness_le`: positive definiteness and Rayleigh–Poincaré–inverse
  conditioning bound `κ₂(K_{a, Φ}) ≤ (C_a C_inv² μ_max) / (α c_P μ_min)`.
* `Matrix.posDef_transpose_mul_mul`, `Matrix.spectralCond_transpose_mul_mul_le`: positive
  definiteness and spectral conditioning bound for congruent preconditioned matrices `Rᵀ K R`.
* `Matrix.exists_galerkinStiffness_gramMass_spectralCond_witness`: non-degenerate witness on
  `EuclideanSpace ℝ (Fin 2)` computing `galerkinStiffness`, `gramMass`, and `PosDef.spectralCond`.

## References

* Jacek Gondzio, Matti Lassas, Salla-Maaria Latva-Äijö, Samuli Siltanen, Filippo Zanetti,
  *Material-separating regularizer for multi-energy X-ray tomography*, arXiv:2107.03535 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Matrix

/-! ### Galerkin Stiffness Matrix, Gram Mass Matrix, and Spectral Condition Number -/

section GalerkinAndMass

variable {I V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Galerkin stiffness matrix** associated with a real bilinear form
`a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` and an indexed family `Φ : I → V`, with entries
`(K_{a, Φ})_{ij} = a (Φ j) (Φ i)` so that `(K_{a, Φ} d)_i = a (∑_j d_j Φ_j) (Φ_i)`. -/
def galerkinStiffness (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ a (Φ j) (Φ i)

/-- Definitional unfolding of `Matrix.galerkinStiffness`. -/
theorem galerkinStiffness_def (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) :
    galerkinStiffness a Φ = Matrix.of fun i j ↦ a (Φ j) (Φ i) :=
  rfl

/-- Entry formula `(K_{a, Φ})_{ij} = a (Φ j) (Φ i)` for `Matrix.galerkinStiffness`. -/
@[simp, grind =]
theorem galerkinStiffness_apply (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (i j : I) :
    galerkinStiffness a Φ i j = a (Φ j) (Φ i) :=
  rfl

/-- If `a` is symmetric on `Submodule.span ℝ (Set.range Φ)`, then `Matrix.galerkinStiffness a Φ`
is a symmetric matrix. -/
theorem isSymm_galerkinStiffness_of_span {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u) :
    (galerkinStiffness a Φ).IsSymm :=
  IsSymm.ext fun i j ↦ hsym (Φ i) (Submodule.subset_span ⟨i, rfl⟩)
    (Φ j) (Submodule.subset_span ⟨j, rfl⟩)

/-- If `a` is symmetric (`∀ u v, a u v = a v u`), then `Matrix.galerkinStiffness a Φ` is a
symmetric matrix. -/
theorem isSymm_galerkinStiffness {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (Φ : I → V)
    (hsym : ∀ u v, a u v = a v u) :
    (galerkinStiffness a Φ).IsSymm :=
  isSymm_galerkinStiffness_of_span fun u _ v _ ↦ hsym u v

/-- The **Gram mass matrix** associated with a linear map `ι : V →ₗ[ℝ] H` into a real inner product
space `H` and an indexed family `Φ : I → V`, with entries
`(M_{ι, Φ})_{ij} = ⟪ι (Φ j), ι (Φ i)⟫_ℝ`. -/
noncomputable def gramMass (ι : V →ₗ[ℝ] H) (Φ : I → V) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ⟪ι (Φ j), ι (Φ i)⟫

/-- Definitional unfolding of `Matrix.gramMass`. -/
theorem gramMass_def (ι : V →ₗ[ℝ] H) (Φ : I → V) :
    gramMass ι Φ = Matrix.of fun i j ↦ ⟪ι (Φ j), ι (Φ i)⟫ :=
  rfl

/-- Entry formula `(M_{ι, Φ})_{ij} = ⟪ι (Φ j), ι (Φ i)⟫_ℝ` for `Matrix.gramMass`. -/
@[simp, grind =]
theorem gramMass_apply (ι : V →ₗ[ℝ] H) (Φ : I → V) (i j : I) :
    gramMass ι Φ i j = ⟪ι (Φ j), ι (Φ i)⟫ :=
  rfl

/-- The Gram mass matrix `Matrix.gramMass ι Φ` is symmetric. -/
theorem isSymm_gramMass (ι : V →ₗ[ℝ] H) (Φ : I → V) : (gramMass ι Φ).IsSymm :=
  IsSymm.ext fun i j ↦ by simp [real_inner_comm]

section Fintype

variable [Fintype I]

/-- Matrix-vector evaluation of `Matrix.galerkinStiffness`: row `i` of `K_{a, Φ} *ᵥ d` evaluates
`a (∑ j, d j • Φ j) (Φ i)`. -/
theorem mulVec_galerkinStiffness_apply (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (d : I → ℝ) (i : I) :
    (galerkinStiffness a Φ *ᵥ d) i = a (∑ j, d j • Φ j) (Φ i) := by
  simp only [mulVec, dotProduct, galerkinStiffness_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

/-- Bilinear form identity for `Matrix.galerkinStiffness`:
`c ⬝ᵥ (K_{a, Φ} *ᵥ d) = a (∑ j, d j • Φ j) (∑ i, c i • Φ i)`. -/
theorem dotProduct_mulVec_galerkinStiffness (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (c d : I → ℝ) :
    dotProduct c (galerkinStiffness a Φ *ᵥ d) = a (∑ j, d j • Φ j) (∑ i, c i • Φ i) := by
  simp only [dotProduct, mulVec_galerkinStiffness_apply, map_sum, map_smul, smul_eq_mul]

/-- Inner-product identity for `Matrix.gramMass`:
`c ⬝ᵥ (M_{ι, Φ} *ᵥ d) = ⟪ι (∑ j, d j • Φ j), ι (∑ i, c i • Φ i)⟫_ℝ`. -/
theorem dotProduct_mulVec_gramMass (ι : V →ₗ[ℝ] H) (Φ : I → V) (c d : I → ℝ) :
    dotProduct c (gramMass ι Φ *ᵥ d) = ⟪ι (∑ j, d j • Φ j), ι (∑ i, c i • Φ i)⟫ := by
  simp only [dotProduct, mulVec, gramMass_apply, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic-form norm identity for `Matrix.gramMass`:
`c ⬝ᵥ (M_{ι, Φ} *ᵥ c) = ‖ι (∑ i, c i • Φ i)‖ ^ 2`. -/
theorem dotProduct_mulVec_gramMass_self (ι : V →ₗ[ℝ] H) (Φ : I → V) (c : I → ℝ) :
    dotProduct c (gramMass ι Φ *ᵥ c) = ‖ι (∑ i, c i • Φ i)‖ ^ 2 := by
  rw [dotProduct_mulVec_gramMass, real_inner_self_eq_norm_sq]

end Fintype

/-- Every Gram mass matrix `Matrix.gramMass ι Φ` on a finite index type is positive semidefinite. -/
theorem posSemidef_gramMass [Finite I] (ι : V →ₗ[ℝ] H) (Φ : I → V) :
    (gramMass ι Φ).PosSemidef := by
  cases nonempty_fintype I
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_gramMass ι Φ)) fun c ↦ ?_
  rw [star_trivial, dotProduct_mulVec_gramMass_self]
  exact sq_nonneg _

end GalerkinAndMass

section SpectralConditionNumber

variable {I : Type*} [Fintype I] {A : Matrix I I ℝ}

/-- The **smallest eigenvalue** `λ_min(A)` of a real symmetric matrix `A : Matrix I I ℝ`, defined as
the infimum of the range of its real spectral eigenvalues. -/
noncomputable def IsSymm.minEigenvalue (hA : A.IsSymm) : ℝ :=
  sInf (Set.range (by classical exact (isHermitian_iff_isSymm.mpr hA).eigenvalues : I → ℝ))

/-- Definitional unfolding of `Matrix.IsSymm.minEigenvalue`. -/
theorem IsSymm.minEigenvalue_def (hA : A.IsSymm) :
    hA.minEigenvalue =
      sInf (Set.range (by classical exact (isHermitian_iff_isSymm.mpr hA).eigenvalues : I → ℝ)) :=
  rfl

/-- The **largest eigenvalue** `λ_max(A)` of a real symmetric matrix `A : Matrix I I ℝ`, defined as
the supremum of the range of its real spectral eigenvalues. -/
noncomputable def IsSymm.maxEigenvalue (hA : A.IsSymm) : ℝ :=
  sSup (Set.range (by classical exact (isHermitian_iff_isSymm.mpr hA).eigenvalues : I → ℝ))

/-- Definitional unfolding of `Matrix.IsSymm.maxEigenvalue`. -/
theorem IsSymm.maxEigenvalue_def (hA : A.IsSymm) :
    hA.maxEigenvalue =
      sSup (Set.range (by classical exact (isHermitian_iff_isSymm.mpr hA).eigenvalues : I → ℝ)) :=
  rfl

private lemma IsSymm.spectral_quad_expansion [DecidableEq I] (hA : A.IsSymm) (c : I → ℝ) :
    let hH := isHermitian_iff_isSymm.mpr hA
    let b := hH.eigenvectorBasis
    let x : EuclideanSpace ℝ I := WithLp.toLp 2 c
    dotProduct c c = ∑ i, (b.repr x i) ^ 2 ∧
      dotProduct c (A *ᵥ c) = ∑ i, hH.eigenvalues i * (b.repr x i) ^ 2 := by
  intro hH b x
  have h_inner_x : dotProduct c c = ∑ i, (b.repr x i) ^ 2 := by
    calc dotProduct c c = ∑ i, c i ^ 2 := by simp [dotProduct, sq]
      _ = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
      _ = ‖b.repr x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i, (b.repr x i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr x)
  have hrepr : ∀ i, b.repr (WithLp.toLp 2 (A *ᵥ c)) i = hH.eigenvalues i * b.repr x i := by
    intro i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
    rw [dotProduct_comm, ← hA.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis,
      dotProduct_smul, smul_eq_mul]
  refine ⟨h_inner_x, ?_⟩
  calc dotProduct c (A *ᵥ c) = ⟪x, WithLp.toLp 2 (A *ᵥ c)⟫ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    _ = ⟪b.repr x, b.repr (WithLp.toLp 2 (A *ᵥ c))⟫ := (b.repr.inner_map_map _ _).symm
    _ = ∑ i, hH.eigenvalues i * (b.repr x i) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Rayleigh lower bound: for any real symmetric matrix `A` on a finite index type `I`
and any vector `c : I → ℝ`, `λ_min(A) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (A *ᵥ c)`. -/
theorem IsSymm.minEigenvalue_mul_dotProduct_le (hA : A.IsSymm) (c : I → ℝ) :
    hA.minEigenvalue * dotProduct c c ≤ dotProduct c (A *ᵥ c) := by
  classical
  have ⟨hx, hq⟩ := hA.spectral_quad_expansion c
  rw [hx, hq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [IsSymm.minEigenvalue_def]
  exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩

/-- Rayleigh upper bound: for any real symmetric matrix `A` on a finite index type `I`
and any vector `c : I → ℝ`, `c ⬝ᵥ (A *ᵥ c) ≤ λ_max(A) * (c ⬝ᵥ c)`. -/
theorem IsSymm.dotProduct_mulVec_le_maxEigenvalue_mul (hA : A.IsSymm) (c : I → ℝ) :
    dotProduct c (A *ᵥ c) ≤ hA.maxEigenvalue * dotProduct c c := by
  classical
  have ⟨hx, hq⟩ := hA.spectral_quad_expansion c
  rw [hx, hq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [IsSymm.maxEigenvalue_def]
  exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- Every eigenvalue `μ` with a nonzero real eigenvector `v` (`A *ᵥ v = μ • v`) lies in the
interval `[λ_min(A), λ_max(A)]`. -/
theorem IsSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul (hA : A.IsSymm) {μ : ℝ} {v : I → ℝ}
    (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ ∈ Set.Icc hA.minEigenvalue hA.maxEigenvalue := by
  have hvpos : 0 < dotProduct v v := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
  have hlo := hA.minEigenvalue_mul_dotProduct_le v
  have hhi := hA.dotProduct_mulVec_le_maxEigenvalue_mul v
  rw [heig, dotProduct_smul, smul_eq_mul] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hvpos, le_of_mul_le_mul_right hhi hvpos⟩

/-- The **Euclidean spectral condition number** `κ₂(A) = λ_max(A) / λ_min(A)` of a real symmetric
positive definite matrix `A : Matrix I I ℝ` on a finite index type `I`. -/
noncomputable def PosDef.spectralCond (hA : A.PosDef) : ℝ :=
  hA.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue

/-- Definitional unfolding of `Matrix.PosDef.spectralCond`. -/
theorem PosDef.spectralCond_def (hA : A.PosDef) :
    hA.spectralCond =
      hA.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue :=
  rfl

private lemma IsSymm.unit_eigenvector_of_mem_range [DecidableEq I] (hA : A.IsSymm) {μ : ℝ}
    (hmem : μ ∈ Set.range (isHermitian_iff_isSymm.mpr hA).eigenvalues) :
    ∃ v : I → ℝ, dotProduct v v = 1 ∧ A *ᵥ v = μ • v := by
  let hH := isHermitian_iff_isSymm.mpr hA
  obtain ⟨i, hi⟩ := hmem
  refine ⟨⇑(hH.eigenvectorBasis i), ?_, hi ▸ hH.mulVec_eigenvectorBasis i⟩
  calc dotProduct ⇑(hH.eigenvectorBasis i) ⇑(hH.eigenvectorBasis i)
      = ∑ j, (hH.eigenvectorBasis i j) ^ 2 := by simp [dotProduct, sq]
    _ = ‖hH.eigenvectorBasis i‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
    _ = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]

section Nonempty

variable [Nonempty I]

/-- Attainment of `Matrix.IsSymm.minEigenvalue` by a Euclidean unit eigenvector. -/
theorem IsSymm.exists_unit_eigenvector_minEigenvalue (hA : A.IsSymm) :
    ∃ v : I → ℝ, dotProduct v v = 1 ∧ A *ᵥ v = hA.minEigenvalue • v := by
  classical
  refine hA.unit_eigenvector_of_mem_range ?_
  rw [IsSymm.minEigenvalue_def]
  exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)

/-- Attainment of `Matrix.IsSymm.maxEigenvalue` by a Euclidean unit eigenvector. -/
theorem IsSymm.exists_unit_eigenvector_maxEigenvalue (hA : A.IsSymm) :
    ∃ v : I → ℝ, dotProduct v v = 1 ∧ A *ᵥ v = hA.maxEigenvalue • v := by
  classical
  refine hA.unit_eigenvector_of_mem_range ?_
  rw [IsSymm.maxEigenvalue_def]
  exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)

/-- If `lo * (c ⬝ᵥ c) ≤ c ⬝ᵥ (A *ᵥ c)` for all `c : I → ℝ`, then `lo ≤ hA.minEigenvalue`. -/
theorem IsSymm.le_minEigenvalue_of_forall_dotProduct_le (hA : A.IsSymm) {lo : ℝ}
    (hlo : ∀ c : I → ℝ, lo * dotProduct c c ≤ dotProduct c (A *ᵥ c)) :
    lo ≤ hA.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  have h := hlo v
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h

/-- If `c ⬝ᵥ (A *ᵥ c) ≤ hi * (c ⬝ᵥ c)` for all `c : I → ℝ`, then `hA.maxEigenvalue ≤ hi`. -/
theorem IsSymm.maxEigenvalue_le_of_forall_le_dotProduct (hA : A.IsSymm) {hi : ℝ}
    (hhi : ∀ c : I → ℝ, dotProduct c (A *ᵥ c) ≤ hi * dotProduct c c) :
    hA.maxEigenvalue ≤ hi := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
  have h := hhi v
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h

/-- On a nonempty finite index type, `λ_min(A) ≤ λ_max(A)`. -/
theorem IsSymm.minEigenvalue_le_maxEigenvalue (hA : A.IsSymm) :
    hA.minEigenvalue ≤ hA.maxEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  have h := hA.dotProduct_mulVec_le_maxEigenvalue_mul v
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h

/-- The smallest eigenvalue of a real symmetric positive definite matrix on a nonempty finite index
type is strictly positive. -/
theorem PosDef.isSymm_minEigenvalue_pos (hA : A.PosDef) :
    0 < hA.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hpos : 0 < dotProduct v (A *ᵥ v) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hv_ne
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos

/-- The largest eigenvalue of a real symmetric positive definite matrix on a nonempty finite index
type is strictly positive. -/
theorem PosDef.maxEigenvalue_pos (hA : A.PosDef) :
    0 < hA.isHermitian.isSymm.maxEigenvalue :=
  lt_of_lt_of_le hA.isSymm_minEigenvalue_pos hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue

/-- For every real symmetric positive definite matrix `A` on a nonempty finite index type,
`1 ≤ κ₂(A)`. -/
theorem PosDef.one_le_spectralCond (hA : A.PosDef) : 1 ≤ hA.spectralCond := by
  rw [PosDef.spectralCond_def, one_le_div hA.isSymm_minEigenvalue_pos]
  exact hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue

/-- Two-sided Rayleigh sandwich bound for the Euclidean spectral condition number: if
`0 < lo`, `lo * (c ⬝ᵥ c) ≤ c ⬝ᵥ (A *ᵥ c)`, and `c ⬝ᵥ (A *ᵥ c) ≤ hi * (c ⬝ᵥ c)` for all `c`,
then `κ₂(A) ≤ hi / lo`. -/
theorem PosDef.spectralCond_le_of_rayleigh_bounds (hA : A.PosDef) {lo hi : ℝ}
    (hlo_pos : 0 < lo)
    (hlo : ∀ c : I → ℝ, lo * dotProduct c c ≤ dotProduct c (A *ᵥ c))
    (hhi : ∀ c : I → ℝ, dotProduct c (A *ᵥ c) ≤ hi * dotProduct c c) :
    hA.spectralCond ≤ hi / lo := by
  have hmin := hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le hlo
  have hmax := hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct hhi
  exact div_le_div₀ (le_trans hA.maxEigenvalue_pos.le hmax) hmax hlo_pos hmin

/-- Nonnegative scalar scaling equivariance of `Matrix.IsSymm.minEigenvalue`. -/
theorem IsSymm.minEigenvalue_smul (hA : A.IsSymm) {s : ℝ} (hs : 0 ≤ s) :
    (hA.smul s).minEigenvalue = s * hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := (hA.smul s).minEigenvalue_mul_dotProduct_le v
    rwa [smul_mulVec, heig, smul_smul, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h
  · refine IsSymm.le_minEigenvalue_of_forall_dotProduct_le (hA.smul s) fun c ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.minEigenvalue_mul_dotProduct_le c) hs

/-- Nonnegative scalar scaling equivariance of `Matrix.IsSymm.maxEigenvalue`. -/
theorem IsSymm.maxEigenvalue_smul (hA : A.IsSymm) {s : ℝ} (hs : 0 ≤ s) :
    (hA.smul s).maxEigenvalue = s * hA.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine IsSymm.maxEigenvalue_le_of_forall_le_dotProduct (hA.smul s) fun c ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.dotProduct_mulVec_le_maxEigenvalue_mul c) hs
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have h := (hA.smul s).dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [smul_mulVec, heig, smul_smul, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at h

/-- Positive scalar scaling invariance of `Matrix.PosDef.spectralCond`:
`κ₂(s • A) = κ₂(A)` for every `s > 0`. -/
@[simp]
theorem PosDef.spectralCond_smul (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    (hA.smul hs).spectralCond = hA.spectralCond := by
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def]
  have hmin : (hA.smul hs).isHermitian.isSymm.minEigenvalue =
      s * hA.isHermitian.isSymm.minEigenvalue :=
    hA.isHermitian.isSymm.minEigenvalue_smul hs.le
  have hmax : (hA.smul hs).isHermitian.isSymm.maxEigenvalue =
      s * hA.isHermitian.isSymm.maxEigenvalue :=
    hA.isHermitian.isSymm.maxEigenvalue_smul hs.le
  rw [hmin, hmax, mul_div_mul_left _ _ hs.ne']

end Nonempty

end SpectralConditionNumber

/-! ### Positive Definiteness, Rayleigh–Inverse Conditioning, and Preconditioning -/

section Conditioning

variable {I V H : Type*} [Fintype I]

section Normed

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma sum_smul_ne_zero_of_linearIndependent {Φ : I → V}
    (hli : LinearIndependent ℝ Φ) {c : I → ℝ} (hc : c ≠ 0) :
    ∑ i, c i • Φ i ≠ 0 :=
  fun hsum ↦ hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c hsum i)

private lemma sum_smul_mem_span (Φ : I → V) (c : I → ℝ) :
    ∑ i, c i • Φ i ∈ Submodule.span ℝ (Set.range Φ) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coercivity of `a` on `Submodule.span ℝ (Set.range Φ)` and linear independence of `Φ` ensure
strict positivity of the Galerkin quadratic form `c ⬝ᵥ (K_{a, Φ} *ᵥ c)` for every `c ≠ 0`. -/
theorem dotProduct_mulVec_galerkinStiffness_pos {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V}
    (hli : LinearIndependent ℝ Φ) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    {c : I → ℝ} (hc : c ≠ 0) :
    0 < dotProduct c (galerkinStiffness a Φ *ᵥ c) := by
  rw [dotProduct_mulVec_galerkinStiffness]
  have hw_pos : 0 < ‖∑ i, c i • Φ i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sum_smul_ne_zero_of_linearIndependent hli hc))
  exact lt_of_lt_of_le (mul_pos hα hw_pos) (hcoer _ (sum_smul_mem_span Φ c))

/-- Nonsingularity (`IsUnit`) of `Matrix.galerkinStiffness a Φ` for any linearly independent family
`Φ` and any (not necessarily symmetric) bilinear form `a` coercive on `span(Φ)`. -/
theorem isUnit_galerkinStiffness [DecidableEq I] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V}
    (hli : LinearIndependent ℝ Φ) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w) :
    IsUnit (galerkinStiffness a Φ) := by
  refine mulVec_injective_iff_isUnit.mp fun c d hcd ↦ ?_
  by_contra hne
  have hpos := dotProduct_mulVec_galerkinStiffness_pos hli hα hcoer (sub_ne_zero.mpr hne)
  rw [mulVec_sub, hcd, sub_self, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

omit [Fintype I] in
/-- Symmetric positive definiteness of `Matrix.galerkinStiffness a Φ` when `Φ` is linearly
independent and `a` is symmetric and coercive on `Submodule.span ℝ (Set.range Φ)`. -/
theorem posDef_galerkinStiffness [Finite I] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V}
    (hli : LinearIndependent ℝ Φ)
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w) :
    (galerkinStiffness a Φ).PosDef := by
  cases nonempty_fintype I
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_galerkinStiffness_of_span hsym)) fun c hc ↦ ?_
  simpa only [star_trivial] using dotProduct_mulVec_galerkinStiffness_pos hli hα hcoer hc

end Normed

section MassPosDef

variable [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype I] in
/-- Symmetric positive definiteness of the Gram mass matrix `Matrix.gramMass ι Φ` when `Φ` is
linearly independent and the restriction of `ι` to `Submodule.span ℝ (Set.range Φ)` is injective. -/
theorem posDef_gramMass [Finite I] {ι : V →ₗ[ℝ] H} {Φ : I → V}
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    (gramMass ι Φ).PosDef := by
  cases nonempty_fintype I
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_gramMass ι Φ)) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_gramMass_self]
  have hw_mem : ∑ i, c i • Φ i ∈ Submodule.span ℝ (Set.range Φ) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hw_ne : ∑ i, c i • Φ i ≠ 0 :=
    fun hsum ↦ hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c hsum i)
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hw_ne ?_)
  exact congr_arg Subtype.val (hinj (a₁ := ⟨∑ i, c i • Φ i, hw_mem⟩) (a₂ := 0) (by simpa using h0))

end MassPosDef

section RayleighInverse

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma rayleigh_lower_galerkinStiffness {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ι : V →ₗ[ℝ] H}
    {Φ : I → V} {α c_P μ_min : ℝ} (hα : 0 ≤ α) (hcP : 0 ≤ c_P)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    (hpoinc : ∀ w ∈ Submodule.span ℝ (Set.range Φ), c_P * ‖ι w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hriesz_lo : ∀ c : I → ℝ, μ_min * dotProduct c c ≤ ‖ι (∑ i, c i • Φ i)‖ ^ 2) (c : I → ℝ) :
    α * c_P * μ_min * dotProduct c c ≤ dotProduct c (galerkinStiffness a Φ *ᵥ c) := by
  rw [dotProduct_mulVec_galerkinStiffness]
  have hw_mem := sum_smul_mem_span Φ c
  calc α * c_P * μ_min * dotProduct c c
      = α * (c_P * (μ_min * dotProduct c c)) := by ring
    _ ≤ α * (c_P * ‖ι (∑ i, c i • Φ i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hriesz_lo c) hcP) hα
    _ ≤ α * ‖∑ i, c i • Φ i‖ ^ 2 := mul_le_mul_of_nonneg_left (hpoinc _ hw_mem) hα
    _ ≤ a (∑ i, c i • Φ i) (∑ i, c i • Φ i) := hcoer _ hw_mem

private lemma rayleigh_upper_galerkinStiffness {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ι : V →ₗ[ℝ] H}
    {Φ : I → V} {C_a C_inv μ_max : ℝ} (hCa : 0 ≤ C_a)
    (hcont : ∀ w ∈ Submodule.span ℝ (Set.range Φ), a w w ≤ C_a * ‖w‖ ^ 2)
    (hinv : ∀ w ∈ Submodule.span ℝ (Set.range Φ), ‖w‖ ^ 2 ≤ C_inv ^ 2 * ‖ι w‖ ^ 2)
    (hriesz_hi : ∀ c : I → ℝ, ‖ι (∑ i, c i • Φ i)‖ ^ 2 ≤ μ_max * dotProduct c c) (c : I → ℝ) :
    dotProduct c (galerkinStiffness a Φ *ᵥ c) ≤ C_a * C_inv ^ 2 * μ_max * dotProduct c c := by
  rw [dotProduct_mulVec_galerkinStiffness]
  have hw_mem := sum_smul_mem_span Φ c
  calc a (∑ i, c i • Φ i) (∑ i, c i • Φ i)
      ≤ C_a * ‖∑ i, c i • Φ i‖ ^ 2 := hcont _ hw_mem
    _ ≤ C_a * (C_inv ^ 2 * ‖ι (∑ i, c i • Φ i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hinv _ hw_mem) hCa
    _ ≤ C_a * (C_inv ^ 2 * (μ_max * dotProduct c c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hriesz_hi c) (sq_nonneg _)) hCa
    _ = C_a * C_inv ^ 2 * μ_max * dotProduct c c := by ring

variable [Nonempty I]

/-- Lower bound on the smallest eigenvalue of `Matrix.galerkinStiffness a Φ` from subspace
coercivity, a pivot Poincaré inequality, and a lower mass Riesz frame bound. -/
theorem minEigenvalue_galerkinStiffness_ge {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ι : V →ₗ[ℝ] H} {Φ : I → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α c_P μ_min : ℝ} (hα : 0 ≤ α) (hcP : 0 ≤ c_P)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    (hpoinc : ∀ w ∈ Submodule.span ℝ (Set.range Φ), c_P * ‖ι w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hriesz_lo : ∀ c : I → ℝ, μ_min * dotProduct c c ≤ ‖ι (∑ i, c i • Φ i)‖ ^ 2) :
    α * c_P * μ_min ≤ (isSymm_galerkinStiffness_of_span hsym).minEigenvalue :=
  IsSymm.le_minEigenvalue_of_forall_dotProduct_le (isSymm_galerkinStiffness_of_span hsym)
    (rayleigh_lower_galerkinStiffness hα hcP hcoer hpoinc hriesz_lo)

/-- Upper bound on the largest eigenvalue of `Matrix.galerkinStiffness a Φ` from subspace
continuity, a discrete inverse inequality, and an upper mass Riesz frame bound. -/
theorem maxEigenvalue_galerkinStiffness_le {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {ι : V →ₗ[ℝ] H} {Φ : I → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {C_a C_inv μ_max : ℝ} (hCa : 0 ≤ C_a)
    (hcont : ∀ w ∈ Submodule.span ℝ (Set.range Φ), a w w ≤ C_a * ‖w‖ ^ 2)
    (hinv : ∀ w ∈ Submodule.span ℝ (Set.range Φ), ‖w‖ ^ 2 ≤ C_inv ^ 2 * ‖ι w‖ ^ 2)
    (hriesz_hi : ∀ c : I → ℝ, ‖ι (∑ i, c i • Φ i)‖ ^ 2 ≤ μ_max * dotProduct c c) :
    (isSymm_galerkinStiffness_of_span hsym).maxEigenvalue ≤ C_a * C_inv ^ 2 * μ_max :=
  IsSymm.maxEigenvalue_le_of_forall_le_dotProduct (isSymm_galerkinStiffness_of_span hsym)
    (rayleigh_upper_galerkinStiffness hCa hcont hinv hriesz_hi)

/-- **Rayleigh–Poincaré–inverse spectral conditioning bound** for Galerkin stiffness matrices:
if `a` is symmetric, `α`-coercive, and `C_a`-bounded on `W = span(Φ)`, `ι` satisfies the pivot
Poincaré bound `c_P ‖ι w‖² ≤ ‖w‖²` and discrete inverse inequality `‖w‖² ≤ C_inv² ‖ι w‖²` on `W`,
and `Φ` satisfies mass Riesz frame bounds `[μ_min, μ_max]`, then
`κ₂(K_{a, Φ}) ≤ (C_a * C_inv ^ 2 * μ_max) / (α * c_P * μ_min)`. -/
theorem spectralCond_galerkinStiffness_le {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (ι : V →ₗ[ℝ] H) {Φ : I → V}
    (hli : LinearIndependent ℝ Φ)
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α C_a c_P C_inv μ_min μ_max : ℝ} (hα : 0 < α) (hcP : 0 < c_P) (hμ : 0 < μ_min)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    (hcont : ∀ w ∈ Submodule.span ℝ (Set.range Φ), a w w ≤ C_a * ‖w‖ ^ 2)
    (hpoinc : ∀ w ∈ Submodule.span ℝ (Set.range Φ), c_P * ‖ι w‖ ^ 2 ≤ ‖w‖ ^ 2)
    (hinv : ∀ w ∈ Submodule.span ℝ (Set.range Φ), ‖w‖ ^ 2 ≤ C_inv ^ 2 * ‖ι w‖ ^ 2)
    (hriesz_lo : ∀ c : I → ℝ, μ_min * dotProduct c c ≤ ‖ι (∑ i, c i • Φ i)‖ ^ 2)
    (hriesz_hi : ∀ c : I → ℝ, ‖ι (∑ i, c i • Φ i)‖ ^ 2 ≤ μ_max * dotProduct c c) :
    (posDef_galerkinStiffness hli hsym hα hcoer).spectralCond ≤
      (C_a * C_inv ^ 2 * μ_max) / (α * c_P * μ_min) := by
  have hCa_nonneg : 0 ≤ C_a := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hΦ_mem : Φ i₀ ∈ Submodule.span ℝ (Set.range Φ) := Submodule.subset_span ⟨i₀, rfl⟩
    have h1 := (hcoer (Φ i₀) hΦ_mem).trans (hcont (Φ i₀) hΦ_mem)
    exact le_trans hα.le (le_of_mul_le_mul_right h1
      (sq_pos_of_pos (norm_pos_iff.mpr (hli.ne_zero i₀))))
  exact (posDef_galerkinStiffness hli hsym hα hcoer).spectralCond_le_of_rayleigh_bounds
    (by positivity) (rayleigh_lower_galerkinStiffness hα.le hcP.le hcoer hpoinc hriesz_lo)
    (rayleigh_upper_galerkinStiffness hCa_nonneg hcont hinv hriesz_hi)

end RayleighInverse

section Preconditioning

private lemma dotProduct_mulVec_transpose_mul_mul (K R : Matrix I I ℝ) (y : I → ℝ) :
    dotProduct y ((Rᵀ * K * R) *ᵥ y) = dotProduct (R *ᵥ y) (K *ᵥ (R *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma isSymm_transpose_mul_mul {K : Matrix I I ℝ} (hK : K.IsSymm) (R : Matrix I I ℝ) :
    (Rᵀ * K * R).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hK.eq, mul_assoc]

/-- If `K` is symmetric and `γ_min * (y ⬝ᵥ y) ≤ (R *ᵥ y) ⬝ᵥ (K *ᵥ (R *ᵥ y))` with `γ_min > 0`,
then the congruent preconditioned matrix `Rᵀ * K * R` is symmetric positive definite. -/
theorem posDef_transpose_mul_mul {K R : Matrix I I ℝ} (hK : K.IsSymm)
    {γ_min : ℝ} (hγ : 0 < γ_min)
    (hlo : ∀ y : I → ℝ, γ_min * dotProduct y y ≤ dotProduct (R *ᵥ y) (K *ᵥ (R *ᵥ y))) :
    (Rᵀ * K * R).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_transpose_mul_mul hK R)) fun y hy ↦ ?_
  rw [star_trivial, dotProduct_mulVec_transpose_mul_mul]
  have hy_pos : 0 < dotProduct y y := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := y)).mpr hy
  exact lt_of_lt_of_le (mul_pos hγ hy_pos) (hlo y)

/-- Spectral condition number bound for congruence preconditioning `Rᵀ * K * R`: if
`0 < γ_min` and `(R *ᵥ y) ⬝ᵥ (K *ᵥ (R *ᵥ y)) ∈ [γ_min ‖y‖₂², γ_max ‖y‖₂²]` for all `y`, then
`κ₂(Rᵀ * K * R) ≤ γ_max / γ_min`. -/
theorem spectralCond_transpose_mul_mul_le [Nonempty I] {K R : Matrix I I ℝ} (hK : K.IsSymm)
    {γ_min γ_max : ℝ} (hγ : 0 < γ_min)
    (hlo : ∀ y : I → ℝ, γ_min * dotProduct y y ≤ dotProduct (R *ᵥ y) (K *ᵥ (R *ᵥ y)))
    (hhi : ∀ y : I → ℝ, dotProduct (R *ᵥ y) (K *ᵥ (R *ᵥ y)) ≤ γ_max * dotProduct y y) :
    (posDef_transpose_mul_mul hK hγ hlo).spectralCond ≤ γ_max / γ_min :=
  (posDef_transpose_mul_mul hK hγ hlo).spectralCond_le_of_rayleigh_bounds hγ
    (fun y ↦ (dotProduct_mulVec_transpose_mul_mul K R y).symm ▸ hlo y)
    (fun y ↦ (dotProduct_mulVec_transpose_mul_mul K R y).symm ▸ hhi y)

end Preconditioning

end Conditioning

/-! ### Domain-Authentic Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-degenerate witness for `Matrix.galerkinStiffness`, `Matrix.gramMass`,
`Matrix.posDef_galerkinStiffness`, `Matrix.posDef_gramMass`, and `Matrix.PosDef.spectralCond` on
`EuclideanSpace ℝ (Fin 2)`: with the standard basis `Φ` and the anisotropic symmetric form
`a(x, y) = x 0 * y 0 + 4 * (x 1 * y 1)`, the stiffness matrix is `diagonal ![1, 4]` with
`spectralCond = 4 > 1`, while the Gram mass matrix is `1` with `spectralCond = 1`. -/
theorem exists_galerkinStiffness_gramMass_spectralCond_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Φ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (hK : (galerkinStiffness a Φ).PosDef)
      (hM : (gramMass ι Φ).PosDef),
      galerkinStiffness a Φ = Matrix.diagonal ![1, 4] ∧
      gramMass ι Φ = 1 ∧
      hK.spectralCond = 4 ∧
      hM.spectralCond = 1 := by
  let a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + 4 * (x 1 * y 1))
      (fun x₁ x₂ y ↦ by simp only [PiLp.add_apply]; ring)
      (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ ↦ by simp only [PiLp.add_apply]; ring)
      (fun r x y ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  let ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun (congrArg WithLp.ofLp hc) i
    fin_cases i <;> simpa [Φ, Fin.sum_univ_two] using hi
  have hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u := fun u _ v _ ↦ by
    change u 0 * v 0 + 4 * (u 1 * v 1) = v 0 * u 0 + 4 * (v 1 * u 1)
    ring
  have hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), (1 : ℝ) * ‖w‖ ^ 2 ≤ a w w := fun w _ ↦ by
    change 1 * ‖w‖ ^ 2 ≤ w 0 * w 0 + 4 * (w 1 * w 1)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_nonneg (w 1)]
  have hK : (galerkinStiffness a Φ).PosDef := posDef_galerkinStiffness hli hsym one_pos hcoer
  have hM : (gramMass ι Φ).PosDef := posDef_gramMass hli fun x y hxy ↦
    Subtype.ext (by simpa [ι] using hxy)
  have hK_eq : galerkinStiffness a Φ = Matrix.diagonal ![1, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [galerkinStiffness_apply, a, Φ]
  have hM_eq : gramMass ι Φ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gramMass_apply, ι, Φ, PiLp.inner_apply]
  have hK_quad : ∀ c : Fin 2 → ℝ,
      dotProduct c (galerkinStiffness a Φ *ᵥ c) = c 0 ^ 2 + 4 * c 1 ^ 2 := fun c ↦ by
    rw [hK_eq]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hmin_ge : 1 ≤ hK.isHermitian.isSymm.minEigenvalue :=
    hK.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hK_quad c]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 1)]
  have hmin_le : hK.isHermitian.isSymm.minEigenvalue ≤ 1 := by
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (0 : Fin 2)
      norm_num at this
    have heig : galerkinStiffness a Φ *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] := by
      rw [hK_eq]
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    exact (hK.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  have hmax_le : hK.isHermitian.isSymm.maxEigenvalue ≤ 4 :=
    hK.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hK_quad c]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0)]
  have hmax_ge : 4 ≤ hK.isHermitian.isSymm.maxEigenvalue := by
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (1 : Fin 2)
      norm_num at this
    have heig : galerkinStiffness a Φ *ᵥ ![0, 1] = (4 : ℝ) • ![0, 1] := by
      rw [hK_eq]
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    exact (hK.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  have hK_cond : hK.spectralCond = 4 := by
    rw [PosDef.spectralCond_def, le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge, div_one]
  have hM_cond : hM.spectralCond = 1 := by
    refine le_antisymm ?_ hM.one_le_spectralCond
    have hle := hM.spectralCond_le_of_rayleigh_bounds (lo := 1) (hi := 1) one_pos
      (fun c ↦ by rw [hM_eq, one_mulVec, one_mul])
      (fun c ↦ by rw [hM_eq, one_mulVec, one_mul])
    simpa using hle
  exact ⟨a, ι, Φ, hK, hM, hK_eq, hM_eq, hK_cond, hM_cond⟩

end Witnesses

end Matrix
