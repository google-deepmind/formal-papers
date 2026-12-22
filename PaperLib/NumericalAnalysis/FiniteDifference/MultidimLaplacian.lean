module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Anisotropic Multidimensional Dirichlet Laplacians and Tensor-Product Sine Diagonalization

This module develops the anisotropic `d`-dimensional finite-difference Dirichlet Laplacian on the
tensor-product interior grid `∀ j : Fin d, Fin (m j)` with directional mesh spacings
`h : Fin d → ℝ`, its exact orthonormal tensor-product Discrete Sine Transform Type I (DST-I)
spectral diagonalization, general reaction-shift conditioning monotonicity for real symmetric
positive definite matrices, and the anisotropic `(m₀, 1, …, 1)` dimension reduction to a reaction-
shifted one-dimensional Dirichlet Laplacian under standard Lean axioms.

## Main declarations

* `Matrix.multidimDirichletLaplacian`, `Matrix.multidimDirichletLaplacian_apply_same`,
  `Matrix.multidimDirichletLaplacian_mulVec`: anisotropic `d`-dimensional finite-difference
  Dirichlet Laplacian, diagonal entry formula `∑ k, 2 / (h k) ^ 2`, and coordinate-line stencil
  action.
* `Matrix.multidimDstOne`, `Matrix.multidimDirichletEig`, `Matrix.isSymm_multidimDstOne`,
  `Matrix.multidimDstOne_mul_self`, `Matrix.multidimDstOne_mem_orthogonalGroup`,
  `Matrix.multidimDirichletLaplacian_mulVec_multidimDstOne`,
  `Matrix.multidimDirichletLaplacian_eq_multidimDstOne_mul_diagonal`,
  `Matrix.isSymm_multidimDirichletLaplacian`, `Matrix.multidimDirichletEig_pos`,
  `Matrix.posDef_multidimDirichletLaplacian`: tensor-product DST-I orthogonal involution, exact
  eigenpairs and diagonalization, unconditional symmetry, and positive definiteness for `1 ≤ d`
  with positive mesh spacings.
* `Matrix.IsSymm.minEigenvalue_submatrix_equiv`, `Matrix.IsSymm.maxEigenvalue_submatrix_equiv`,
  `Matrix.PosDef.spectralCond_submatrix_equiv`, `Matrix.PosDef.add_smul_one`,
  `Matrix.IsSymm.minEigenvalue_add_smul_one`, `Matrix.IsSymm.maxEigenvalue_add_smul_one`,
  `Matrix.PosDef.minEigenvalue_add_smul_one`, `Matrix.PosDef.maxEigenvalue_add_smul_one`,
  `Matrix.PosDef.spectralCond_add_smul_one_le`, `Matrix.PosDef.spectralCond_add_smul_one_lt`:
  bijective reindexing invariance and reaction-shift conditioning monotonicity (`≤` and strict
  `<`) for real symmetric positive definite matrices.
* `Matrix.anisoOneGridEquiv`, `Matrix.multidimDirichletLaplacian_submatrix_anisoOneGridEquiv_cons`,
  `Matrix.multidimDirichletLaplacian_submatrix_anisoOneGridEquiv`,
  `Matrix.spectralCond_multidimDirichletLaplacian_anisoOne_cons_le`,
  `Matrix.spectralCond_multidimDirichletLaplacian_anisoOne_le`,
  `Matrix.spectralCond_multidimDirichletLaplacian_anisoOne_lt`: anisotropic `(m₀, 1, …, 1)` grid
  equivalence, reaction-shifted 1D submatrix reduction (`L_{m₀,h₀} + (8 * d) • 1` at transverse
  spacing `1 / 2`), and spectral conditioning improvement.
* `Matrix.not_posDef_multidimDirichletLaplacian_zero`,
  `Matrix.not_posDef_multidimDirichletLaplacian_of_forall_eq_zero`,
  `Matrix.posDef_multidimDirichletLaplacian_two_witness`,
  `Matrix.not_posDef_multidimDirichletLaplacian_two_zero`: sharpness and concrete `d = 2`
  witnesses.

## References

* Michael Griebel, Marc Alexander Schweitzer, Lukas Troska, *A Dimension-Oblivious Domain
  Decomposition Method Based on Space-Filling Curves*, arXiv:2110.11211 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Anisotropic `d`-Dimensional Finite-Difference Dirichlet Laplacian -/

section MultidimStencil

/-- The anisotropic `d`-dimensional finite-difference Dirichlet Laplacian on the tensor-product
interior grid `∀ j : Fin d, Fin (m j)` with coordinate mesh spacings `h : Fin d → ℝ`, summing the
1D scaled Dirichlet Laplacian `dirichletLaplacian1D (m k) (h k)` along each coordinate axis `k`. -/
noncomputable def multidimDirichletLaplacian {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ) :
    Matrix (∀ j : Fin d, Fin (m j)) (∀ j : Fin d, Fin (m j)) ℝ :=
  Matrix.of fun x y ↦
    ∑ k : Fin d,
      if ∀ j ≠ k, x j = y j then dirichletLaplacian1D (m k) (h k) (x k) (y k) else 0

/-- Definitional unfolding of `Matrix.multidimDirichletLaplacian`. -/
theorem multidimDirichletLaplacian_def {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ) :
    multidimDirichletLaplacian m h =
      Matrix.of fun x y ↦
        ∑ k : Fin d,
          if ∀ j ≠ k, x j = y j then dirichletLaplacian1D (m k) (h k) (x k) (y k) else 0 := by
  rfl

/-- Entry formula for `Matrix.multidimDirichletLaplacian`. -/
@[simp, grind =]
theorem multidimDirichletLaplacian_apply {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ)
    (x y : ∀ j : Fin d, Fin (m j)) :
    multidimDirichletLaplacian m h x y =
      ∑ k : Fin d,
        if ∀ j ≠ k, x j = y j then dirichletLaplacian1D (m k) (h k) (x k) (y k) else 0 := by
  rfl

/-- Diagonal entry formula for `Matrix.multidimDirichletLaplacian`: every interior grid point `x`
has diagonal entry `∑ k : Fin d, 2 / (h k) ^ 2`. -/
theorem multidimDirichletLaplacian_apply_same {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ)
    (x : ∀ j : Fin d, Fin (m j)) :
    multidimDirichletLaplacian m h x x = ∑ k : Fin d, 2 / (h k) ^ 2 := by
  rw [multidimDirichletLaplacian_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left_iff.mpr fun hc ↦ (hc fun _ _ ↦ rfl).elim, dirichletLaplacian1D_apply,
    poissonTridiag_apply, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
  ring

private lemma forall_ne_eq_iff_eq_update {d : ℕ} {m : Fin d → ℕ}
    (x y : ∀ j : Fin d, Fin (m j)) (k : Fin d) :
    (∀ j ≠ k, x j = y j) ↔ y = Function.update x k (y k) := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j hjk ↦ ?_⟩
  · by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_of_ne hjk, h j hjk]
  · conv_rhs => rw [h]
    rw [Function.update_of_ne hjk]

/-- Directional matrix-vector action of `Matrix.multidimDirichletLaplacian`: at each interior grid
node `x`, `(L_{m,h} *ᵥ u) x` sums the 1D stencil action along every coordinate line through `x`. -/
theorem multidimDirichletLaplacian_mulVec {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ)
    (u : (∀ j : Fin d, Fin (m j)) → ℝ) (x : ∀ j : Fin d, Fin (m j)) :
    (multidimDirichletLaplacian m h *ᵥ u) x =
      ∑ k : Fin d, ∑ z : Fin (m k),
        dirichletLaplacian1D (m k) (h k) (x k) z * u (Function.update x k z) := by
  simp only [mulVec, dotProduct, multidimDirichletLaplacian_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ z : Fin (m k),
      dirichletLaplacian1D (m k) (h k) (x k) z * u (Function.update x k z) =
        ∑ y : (∀ j : Fin d, Fin (m j)),
          if y = Function.update x k z then
            dirichletLaplacian1D (m k) (h k) (x k) (y k) * u y
          else 0 := fun z ↦ by
    rw [Finset.sum_eq_single (Function.update x k z)]
    · simp
    · intro y _ hy; exact ite_eq_right_iff.mpr fun hc ↦ (hy hc).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ j ≠ k, x j = y j
  · have hy_eq : y = Function.update x k (y k) := (forall_ne_eq_iff_eq_update x y k).mp hy
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc hy).elim, Finset.sum_eq_single (y k)]
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hy_eq).elim]
    · intro z _ hzy
      refine ite_eq_right_iff.mpr fun hyz ↦ (hzy ?_).elim
      have hk := congr_fun hyz k
      simpa using hk.symm
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hy hc).elim, zero_mul]
    symm
    refine Finset.sum_eq_zero fun z _ ↦
      ite_eq_right_iff.mpr fun hyz ↦ (hy fun j hjk ↦ ?_).elim
    rw [hyz, Function.update_of_ne hjk]

end MultidimStencil

/-! ### 2. Tensor-Product DST-I Diagonalization, Spectrum, and Positive Definiteness -/

section MultidimDSTOne

/-- The `d`-dimensional orthonormal tensor-product Discrete Sine Transform Type I (DST-I) matrix
on `∀ j : Fin d, Fin (m j)`, with `(x, y)`-entry `∏ j : Fin d, dstOneMatrix (m j) (x j) (y j)`. -/
noncomputable def multidimDstOne {d : ℕ} (m : Fin d → ℕ) :
    Matrix (∀ j : Fin d, Fin (m j)) (∀ j : Fin d, Fin (m j)) ℝ :=
  Matrix.of fun x y ↦ ∏ j : Fin d, dstOneMatrix (m j) (x j) (y j)

/-- Definitional unfolding of `Matrix.multidimDstOne`. -/
theorem multidimDstOne_def {d : ℕ} (m : Fin d → ℕ) :
    multidimDstOne m = Matrix.of fun x y ↦ ∏ j : Fin d, dstOneMatrix (m j) (x j) (y j) := by
  rfl

/-- Entry formula for `Matrix.multidimDstOne`. -/
@[simp, grind =]
theorem multidimDstOne_apply {d : ℕ} (m : Fin d → ℕ) (x y : ∀ j : Fin d, Fin (m j)) :
    multidimDstOne m x y = ∏ j : Fin d, dstOneMatrix (m j) (x j) (y j) := by
  rfl

/-- The `k`-th eigenvalue of `Matrix.multidimDirichletLaplacian m h`:
`Λ_{m,h}(k) = ∑ j : Fin d, (h j)⁻¹ ^ 2 * poissonTridiagEig (m j) (k j)`. -/
noncomputable def multidimDirichletEig {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ)
    (k : ∀ j : Fin d, Fin (m j)) : ℝ :=
  ∑ j : Fin d, (h j)⁻¹ ^ 2 * poissonTridiagEig (m j) (k j)

/-- Definitional unfolding of `Matrix.multidimDirichletEig`. -/
theorem multidimDirichletEig_def {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ)
    (k : ∀ j : Fin d, Fin (m j)) :
    multidimDirichletEig m h k = ∑ j : Fin d, (h j)⁻¹ ^ 2 * poissonTridiagEig (m j) (k j) := by
  rfl

/-- Mode evaluation formula for `Matrix.multidimDirichletEig`. -/
@[simp, grind =]
theorem multidimDirichletEig_apply {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ)
    (k : ∀ j : Fin d, Fin (m j)) :
    multidimDirichletEig m h k = ∑ j : Fin d, (h j)⁻¹ ^ 2 * poissonTridiagEig (m j) (k j) := by
  rfl

/-- `Matrix.multidimDstOne m` is symmetric. -/
theorem isSymm_multidimDstOne {d : ℕ} (m : Fin d → ℕ) : (multidimDstOne m).IsSymm := by
  refine IsSymm.ext fun x y ↦ ?_
  simp only [multidimDstOne_apply]
  exact Finset.prod_congr rfl fun j _ ↦ (isSymm_dstOneMatrix (m j)).apply (x j) (y j)

/-- The tensor-product DST-I matrix is an involution:
`multidimDstOne m * multidimDstOne m = 1`. -/
@[simp]
theorem multidimDstOne_mul_self {d : ℕ} (m : Fin d → ℕ) :
    multidimDstOne m * multidimDstOne m = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [multidimDstOne_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun j z ↦ dstOneMatrix (m j) (x j) z * dstOneMatrix (m j) z (y j))]
  have hfac : ∀ j : Fin d,
      (∑ z : Fin (m j), dstOneMatrix (m j) (x j) z * dstOneMatrix (m j) z (y j)) =
        if x j = y j then 1 else 0 := fun j ↦ by
    rw [← Matrix.mul_apply, dstOneMatrix_mul_self, Matrix.one_apply]
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy; simp
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    rw [ite_eq_right_iff.mpr fun hc ↦ (hxy hc).elim]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀)
      (ite_eq_right_iff.mpr fun hc ↦ (hj₀ hc).elim)

/-- `Matrix.multidimDstOne m` belongs to the real orthogonal group on `∀ j : Fin d, Fin (m j)`. -/
theorem multidimDstOne_mem_orthogonalGroup {d : ℕ} (m : Fin d → ℕ) :
    multidimDstOne m ∈ orthogonalGroup (∀ j : Fin d, Fin (m j)) ℝ := by
  rw [mem_orthogonalGroup_iff, (isSymm_multidimDstOne m).eq, multidimDstOne_mul_self]

/-- `Matrix.multidimDstOne m` is invertible (`IsUnit`). -/
theorem isUnit_multidimDstOne {d : ℕ} (m : Fin d → ℕ) : IsUnit (multidimDstOne m) :=
  ⟨⟨multidimDstOne m, multidimDstOne m, multidimDstOne_mul_self m, multidimDstOne_mul_self m⟩, rfl⟩

/-- `Matrix.multidimDstOne m` equals its own matrix inverse. -/
@[simp]
theorem multidimDstOne_inv {d : ℕ} (m : Fin d → ℕ) :
    (multidimDstOne m)⁻¹ = multidimDstOne m :=
  inv_eq_right_inv (multidimDstOne_mul_self m)

private lemma dirichletLaplacian1D_mul_dstOneMatrix_apply (m : ℕ) (h : ℝ) (a b : Fin m) :
    (∑ z : Fin m, dirichletLaplacian1D m h a z * dstOneMatrix m z b) =
      (h⁻¹ ^ 2 * poissonTridiagEig m b) * dstOneMatrix m a b := by
  have hmul : dirichletLaplacian1D m h * dstOneMatrix m =
      dstOneMatrix m * diagonal (fun l ↦ (1 / h ^ 2) * poissonTridiagEig m l) := by
    rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, Matrix.mul_assoc,
      dstOneMatrix_mul_self, Matrix.mul_one]
  have hentry := congr_fun (congr_fun hmul a) b
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hentry
  rw [hentry, one_div, inv_pow]
  ring

/-- **Exact tensor-product sine eigenvector equation** for `Matrix.multidimDirichletLaplacian`:
every `k`-th column of `multidimDstOne m` is an eigenvector with eigenvalue
`multidimDirichletEig m h k`. -/
theorem multidimDirichletLaplacian_mulVec_multidimDstOne {d : ℕ} (m : Fin d → ℕ)
    (h : Fin d → ℝ) (k : ∀ j : Fin d, Fin (m j)) :
    multidimDirichletLaplacian m h *ᵥ (fun x ↦ multidimDstOne m x k) =
      multidimDirichletEig m h k • (fun x ↦ multidimDstOne m x k) := by
  ext x
  rw [multidimDirichletLaplacian_mulVec, Pi.smul_apply, smul_eq_mul, multidimDirichletEig_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hprod : ∀ z : Fin (m r),
      multidimDstOne m (Function.update x r z) k =
        dstOneMatrix (m r) z (k r) *
          ∏ j ∈ Finset.univ.erase r, dstOneMatrix (m j) (x j) (k j) := fun z ↦ by
    rw [multidimDstOne_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfactor :
      (∑ z : Fin (m r),
        dirichletLaplacian1D (m r) (h r) (x r) z * multidimDstOne m (Function.update x r z) k) =
      (∑ z : Fin (m r), dirichletLaplacian1D (m r) (h r) (x r) z * dstOneMatrix (m r) z (k r)) *
        ∏ j ∈ Finset.univ.erase r, dstOneMatrix (m j) (x j) (k j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hprod z, mul_assoc]
  rw [hfactor, dirichletLaplacian1D_mul_dstOneMatrix_apply, mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun j ↦ dstOneMatrix (m j) (x j) (k j))
      (Finset.mem_univ r),
    ← multidimDstOne_apply]

/-- **Exact tensor-product DST-I spectral diagonalization** of `Matrix.multidimDirichletLaplacian`:
`L_{m,h} = Q_m * diagonal (multidimDirichletEig m h) * Q_m`. -/
theorem multidimDirichletLaplacian_eq_multidimDstOne_mul_diagonal {d : ℕ} (m : Fin d → ℕ)
    (h : Fin d → ℝ) :
    multidimDirichletLaplacian m h =
      multidimDstOne m * diagonal (multidimDirichletEig m h) * multidimDstOne m := by
  have hmul : multidimDirichletLaplacian m h * multidimDstOne m =
      multidimDstOne m * diagonal (multidimDirichletEig m h) := by
    ext x k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hcol := congr_fun (multidimDirichletLaplacian_mulVec_multidimDstOne m h k) x
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
    rw [hcol, mul_comm]
  calc multidimDirichletLaplacian m h
      = multidimDirichletLaplacian m h * (multidimDstOne m * multidimDstOne m) := by
          rw [multidimDstOne_mul_self, Matrix.mul_one]
    _ = (multidimDirichletLaplacian m h * multidimDstOne m) * multidimDstOne m := by
          rw [Matrix.mul_assoc]
    _ = multidimDstOne m * diagonal (multidimDirichletEig m h) * multidimDstOne m := by
          rw [hmul]

/-- `Matrix.multidimDirichletLaplacian m h` is symmetric for every `d`, `m`, and `h`. -/
theorem isSymm_multidimDirichletLaplacian {d : ℕ} (m : Fin d → ℕ) (h : Fin d → ℝ) :
    (multidimDirichletLaplacian m h).IsSymm := by
  rw [IsSymm, multidimDirichletLaplacian_eq_multidimDstOne_mul_diagonal, transpose_mul,
    transpose_mul, diagonal_transpose, (isSymm_multidimDstOne m).eq, Matrix.mul_assoc]

/-- Every eigenvalue `multidimDirichletEig m h k` is strictly positive whenever `1 ≤ d` and all
coordinate mesh spacings `h j` are strictly positive. -/
theorem multidimDirichletEig_pos {d : ℕ} {m : Fin d → ℕ} {h : Fin d → ℝ} (hd : 1 ≤ d)
    (hh : ∀ j, 0 < h j) (k : ∀ j : Fin d, Fin (m j)) :
    0 < multidimDirichletEig m h k := by
  rw [multidimDirichletEig_def]
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos
    (fun j _ ↦ mul_pos (pow_pos (inv_pos.mpr (hh j)) 2) (poissonTridiagEig_pos (m j) (k j))) hne

/-- `Matrix.multidimDirichletLaplacian m h` is symmetric positive definite whenever `1 ≤ d` and all
coordinate mesh spacings `h j` are strictly positive. -/
theorem posDef_multidimDirichletLaplacian {d : ℕ} (m : Fin d → ℕ) {h : Fin d → ℝ} (hd : 1 ≤ d)
    (hh : ∀ j, 0 < h j) :
    (multidimDirichletLaplacian m h).PosDef := by
  have hinj : Function.Injective (multidimDstOne m).mulVec := fun x y hxy ↦ by
    have h1 := congr_arg (multidimDstOne m).mulVec hxy
    simpa only [mulVec_mulVec, multidimDstOne_mul_self, one_mulVec] using h1
  have hdiag : (diagonal (multidimDirichletEig m h)).PosDef :=
    PosDef.diagonal (multidimDirichletEig_pos hd hh)
  have hcongr := hdiag.conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial, (isSymm_multidimDstOne m).eq,
    ← multidimDirichletLaplacian_eq_multidimDstOne_mul_diagonal] at hcongr

end MultidimDSTOne

/-! ### 3. Reaction-Shift Conditioning Monotonicity and Anisotropic `(m₀, 1, …, 1)` Reduction -/

section ReactionShiftConditioning

section Reindexing

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma dotProduct_comp_equiv_symm (e : m ≃ n) (c : m → ℝ) :
    dotProduct (c ∘ e.symm) (c ∘ e.symm) = dotProduct c c := by
  simp only [dotProduct, Function.comp_apply]
  exact (Fintype.sum_equiv e (fun i ↦ c i * c i)
    (fun j ↦ c (e.symm j) * c (e.symm j)) fun i ↦ by simp).symm

private lemma dotProduct_submatrix_equiv_mulVec (A : Matrix n n ℝ) (e : m ≃ n) (c : m → ℝ) :
    dotProduct c (A.submatrix e e *ᵥ c) = dotProduct (c ∘ e.symm) (A *ᵥ (c ∘ e.symm)) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [e.symm_apply_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ fun k ↦ by rw [e.symm_apply_apply]

/-- Bijective reindexing invariance of `Matrix.IsSymm.minEigenvalue` along `e : m ≃ n`. -/
theorem IsSymm.minEigenvalue_submatrix_equiv {A : Matrix n n ℝ} (hA : A.IsSymm) (e : m ≃ n) :
    (hA.submatrix e).minEigenvalue = hA.minEigenvalue := by
  by_cases hne : Nonempty m
  · have : Nonempty n := hne.map e
    refine le_antisymm ?_ ?_
    · refine hA.le_minEigenvalue_of_forall_dotProduct_le fun d ↦ ?_
      have h := (hA.submatrix e).minEigenvalue_mul_dotProduct_le (d ∘ e)
      have hd : (d ∘ e) ∘ e.symm = d := funext fun j ↦ by simp
      rwa [dotProduct_submatrix_equiv_mulVec, ← dotProduct_comp_equiv_symm e (d ∘ e), hd] at h
    · refine (hA.submatrix e).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have h := hA.minEigenvalue_mul_dotProduct_le (c ∘ e.symm)
      rwa [dotProduct_comp_equiv_symm, ← dotProduct_submatrix_equiv_mulVec] at h
  · have hm : IsEmpty m := not_nonempty_iff.mp hne
    have hn : IsEmpty n := e.symm.isEmpty
    rw [IsSymm.minEigenvalue_def, IsSymm.minEigenvalue_def,
      Set.range_eq_empty, Set.range_eq_empty]

/-- Bijective reindexing invariance of `Matrix.IsSymm.maxEigenvalue` along `e : m ≃ n`. -/
theorem IsSymm.maxEigenvalue_submatrix_equiv {A : Matrix n n ℝ} (hA : A.IsSymm) (e : m ≃ n) :
    (hA.submatrix e).maxEigenvalue = hA.maxEigenvalue := by
  by_cases hne : Nonempty m
  · have : Nonempty n := hne.map e
    refine le_antisymm ?_ ?_
    · refine (hA.submatrix e).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have h := hA.dotProduct_mulVec_le_maxEigenvalue_mul (c ∘ e.symm)
      rwa [dotProduct_comp_equiv_symm, ← dotProduct_submatrix_equiv_mulVec] at h
    · refine hA.maxEigenvalue_le_of_forall_le_dotProduct fun d ↦ ?_
      have h := (hA.submatrix e).dotProduct_mulVec_le_maxEigenvalue_mul (d ∘ e)
      have hd : (d ∘ e) ∘ e.symm = d := funext fun j ↦ by simp
      rwa [dotProduct_submatrix_equiv_mulVec, ← dotProduct_comp_equiv_symm e (d ∘ e), hd] at h
  · have hm : IsEmpty m := not_nonempty_iff.mp hne
    have hn : IsEmpty n := e.symm.isEmpty
    rw [IsSymm.maxEigenvalue_def, IsSymm.maxEigenvalue_def,
      Set.range_eq_empty, Set.range_eq_empty]

/-- Bijective reindexing invariance of `Matrix.PosDef.spectralCond` along `e : m ≃ n`. -/
theorem PosDef.spectralCond_submatrix_equiv {A : Matrix n n ℝ} (hA : A.PosDef) (e : m ≃ n) :
    (hA.submatrix e.injective).spectralCond = hA.spectralCond := by
  have hsym : (hA.submatrix e.injective).isHermitian.isSymm = hA.isHermitian.isSymm.submatrix e :=
    rfl
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def, hsym,
    hA.isHermitian.isSymm.maxEigenvalue_submatrix_equiv e,
    hA.isHermitian.isSymm.minEigenvalue_submatrix_equiv e]

end Reindexing

private lemma posDef_isSymm_minEigenvalue_pos {I : Type*} [Fintype I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) :
    0 < hA.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hpos : 0 < dotProduct v (A *ᵥ v) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hv_ne
  rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hpos

section IdentityShift

variable {n : Type*} [DecidableEq n]

/-- Shifting a positive definite real matrix `A` by `c • 1` with `0 ≤ c` preserves positive
definiteness. -/
theorem PosDef.add_smul_one {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    (A + c • (1 : Matrix n n ℝ)).PosDef :=
  hA.add_posSemidef (PosSemidef.one.smul hc)

variable [Fintype n] [Nonempty n]

/-- Shifting a symmetric real matrix `A` by `c • 1` on a nonempty finite index type shifts its
smallest eigenvalue by `c`: `λ_min(A + c • 1) = λ_min(A) + c`. -/
private theorem IsSymm.minEigenvalue_add_smul_one {A : Matrix n n ℝ} (hA : A.IsSymm) (c : ℝ) :
    (hA.add (isSymm_one.smul c)).minEigenvalue = hA.minEigenvalue + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := (hA.add (isSymm_one.smul c)).minEigenvalue_mul_dotProduct_le v
    rwa [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h
  · refine (hA.add (isSymm_one.smul c)).le_minEigenvalue_of_forall_dotProduct_le fun u ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    exact add_le_add (hA.minEigenvalue_mul_dotProduct_le u) le_rfl

/-- Shifting a symmetric real matrix `A` by `c • 1` on a nonempty finite index type shifts its
largest eigenvalue by `c`: `λ_max(A + c • 1) = λ_max(A) + c`. -/
private theorem IsSymm.maxEigenvalue_add_smul_one {A : Matrix n n ℝ} (hA : A.IsSymm) (c : ℝ) :
    (hA.add (isSymm_one.smul c)).maxEigenvalue = hA.maxEigenvalue + c := by
  refine le_antisymm ?_ ?_
  · refine (hA.add (isSymm_one.smul c)).maxEigenvalue_le_of_forall_le_dotProduct fun u ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_mul]
    exact add_le_add (hA.dotProduct_mulVec_le_maxEigenvalue_mul u) le_rfl
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have h := (hA.add (isSymm_one.smul c)).dotProduct_mulVec_le_maxEigenvalue_mul v
    rwa [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h

/-- Smallest-eigenvalue shift formula for a positive definite matrix `A + c • 1` (`0 ≤ c`). -/
theorem PosDef.minEigenvalue_add_smul_one {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 ≤ c) :
    (hA.add_smul_one hc).isHermitian.isSymm.minEigenvalue =
      hA.isHermitian.isSymm.minEigenvalue + c :=
  hA.isHermitian.isSymm.minEigenvalue_add_smul_one c

/-- Largest-eigenvalue shift formula for a positive definite matrix `A + c • 1` (`0 ≤ c`). -/
theorem PosDef.maxEigenvalue_add_smul_one {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 ≤ c) :
    (hA.add_smul_one hc).isHermitian.isSymm.maxEigenvalue =
      hA.isHermitian.isSymm.maxEigenvalue + c :=
  hA.isHermitian.isSymm.maxEigenvalue_add_smul_one c

/-- **Reaction-shift conditioning monotonicity**: adding a nonnegative reaction shift `c • 1`
(`0 ≤ c`) to a symmetric positive definite matrix `A` does not increase its spectral condition
number: `κ₂(A + c • 1) ≤ κ₂(A)`. -/
theorem PosDef.spectralCond_add_smul_one_le {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 ≤ c) :
    (hA.add_smul_one hc).spectralCond ≤ hA.spectralCond := by
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def, hA.minEigenvalue_add_smul_one hc,
    hA.maxEigenvalue_add_smul_one hc]
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := posDef_isSymm_minEigenvalue_pos hA
  have hle : hA.isHermitian.isSymm.minEigenvalue ≤ hA.isHermitian.isSymm.maxEigenvalue :=
    hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  rw [div_le_div_iff₀ (by linarith) hmin_pos]
  nlinarith

/-- **Strict reaction-shift conditioning improvement**: adding a strictly positive reaction shift
`c • 1` (`0 < c`) to a symmetric positive definite matrix `A` with `1 < κ₂(A)` strictly reduces
its spectral condition number: `κ₂(A + c • 1) < κ₂(A)`. -/
theorem PosDef.spectralCond_add_smul_one_lt {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) (hcond : 1 < hA.spectralCond) :
    (hA.add_smul_one hc.le).spectralCond < hA.spectralCond := by
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := posDef_isSymm_minEigenvalue_pos hA
  have hlt : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue := by
    rwa [PosDef.spectralCond_def, one_lt_div hmin_pos] at hcond
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def, hA.minEigenvalue_add_smul_one hc.le,
    hA.maxEigenvalue_add_smul_one hc.le, div_lt_div_iff₀ (by linarith) hmin_pos]
  nlinarith

end IdentityShift

end ReactionShiftConditioning

section AnisoOneReduction

/-- Canonical equivalence between the `(d + 1)`-dimensional anisotropic grid with interior counts
`(m₀, 1, …, 1)` and the 1D grid `Fin m₀`, projecting `x ↦ x 0` with inverse
`i ↦ Fin.cons i (fun _ ↦ 0)`. -/
def anisoOneGridEquiv (m₀ d : ℕ) :
    (∀ j : Fin (d + 1), Fin (Fin.cons (α := fun _ ↦ ℕ) m₀ (fun _ ↦ 1) j)) ≃ Fin m₀ where
  toFun x := x 0
  invFun i := Fin.cons (α := fun j ↦ Fin (Fin.cons (α := fun _ ↦ ℕ) m₀ (fun _ ↦ 1) j)) i
    (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
  left_inv x := by
    funext j
    refine Fin.cases ?_ (fun r ↦ ?_) j
    · simp
    · change (⟨0, Nat.zero_lt_one⟩ : Fin 1) = x r.succ
      exact Subsingleton.elim _ _
  right_inv _ := rfl

/-- Definitional forward map of `Matrix.anisoOneGridEquiv`. -/
theorem anisoOneGridEquiv_def (m₀ d : ℕ) :
    ⇑(anisoOneGridEquiv m₀ d) = fun x ↦ x 0 := by
  ext x
  rfl

/-- Forward evaluation of `Matrix.anisoOneGridEquiv` extracts coordinate `0`. -/
@[simp, grind =]
theorem anisoOneGridEquiv_apply (m₀ d : ℕ)
    (x : ∀ j : Fin (d + 1), Fin (Fin.cons (α := fun _ ↦ ℕ) m₀ (fun _ ↦ 1) j)) :
    anisoOneGridEquiv m₀ d x = x 0 := by
  rfl

/-- Inverse evaluation of `Matrix.anisoOneGridEquiv` embeds `i : Fin m₀` as `(i, 0, …, 0)`. -/
@[simp, grind =]
theorem anisoOneGridEquiv_symm_apply (m₀ d : ℕ) (i : Fin m₀) (j : Fin (d + 1)) :
    (anisoOneGridEquiv m₀ d).symm i j =
      Fin.cons (n := d) (α := fun k ↦ Fin (Fin.cons (α := fun _ ↦ ℕ) m₀ (fun _ ↦ 1) k)) i
        (fun _ ↦ ⟨0, Nat.zero_lt_one⟩) j := by
  rfl

/-- **General transverse-spacing `(m₀, 1, …, 1)` dimension reduction**: pulling back
`multidimDirichletLaplacian (Fin.cons m₀ (fun _ ↦ 1)) (Fin.cons h₀ h_tail)` along
`(anisoOneGridEquiv m₀ d).symm` yields `dirichletLaplacian1D m₀ h₀` shifted by the diagonal
reaction constant `∑ r : Fin d, 2 / (h_tail r) ^ 2`. -/
theorem multidimDirichletLaplacian_submatrix_anisoOneGridEquiv_cons (d m₀ : ℕ) (h₀ : ℝ)
    (h_tail : Fin d → ℝ) :
    (multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ 1))
        (Fin.cons h₀ h_tail)).submatrix
        (anisoOneGridEquiv m₀ d).symm (anisoOneGridEquiv m₀ d).symm =
      dirichletLaplacian1D m₀ h₀ + (∑ r : Fin d, 2 / (h_tail r) ^ 2) • 1 := by
  let m : Fin (d + 1) → ℕ := Fin.cons m₀ (fun _ : Fin d ↦ 1)
  let h : Fin (d + 1) → ℝ := Fin.cons h₀ h_tail
  let e := (anisoOneGridEquiv m₀ d).symm
  ext i i'
  simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [multidimDirichletLaplacian_apply, Fin.sum_univ_succ]
  have h0_cond : ∀ j : Fin (d + 1), j ≠ 0 → e i j = e i' j := fun j hj ↦ by
    refine Fin.cases (fun h0 ↦ (h0 rfl).elim) (fun r _ ↦ ?_) j hj
    rfl
  have h0_term :
      (if ∀ j ≠ (0 : Fin (d + 1)), e i j = e i' j then
        dirichletLaplacian1D (m 0) (h 0) (e i 0) (e i' 0) else 0) =
      dirichletLaplacian1D m₀ h₀ i i' := by
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h0_cond).elim]
    rfl
  have htail_term : ∀ r : Fin d,
      (if ∀ j ≠ r.succ, e i j = e i' j then
        dirichletLaplacian1D (m r.succ) (h r.succ) (e i r.succ) (e i' r.succ) else 0) =
      if i = i' then 2 / (h_tail r) ^ 2 else 0 := fun r ↦ by
    by_cases hii : i = i'
    · subst hii
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc fun _ _ ↦ rfl).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
      change dirichletLaplacian1D 1 (h_tail r) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
        2 / (h_tail r) ^ 2
      rw [dirichletLaplacian1D_apply, poissonTridiag_apply,
        ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]
      ring
    · have hnot : ¬ ∀ j ≠ r.succ, e i j = e i' j := fun hall ↦
        hii (hall 0 (Fin.succ_ne_zero r).symm)
      rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hii hc).elim]
  change (if ∀ j ≠ (0 : Fin (d + 1)), e i j = e i' j then
      dirichletLaplacian1D (m 0) (h 0) (e i 0) (e i' 0) else 0) +
    (∑ r : Fin d, if ∀ j ≠ r.succ, e i j = e i' j then
      dirichletLaplacian1D (m r.succ) (h r.succ) (e i r.succ) (e i' r.succ) else 0) = _
  rw [h0_term, Finset.sum_congr rfl fun r _ ↦ htail_term r]
  congr 1
  by_cases hii : i = i'
  · simp [hii]
  · simp [hii]

/-- **Anisotropic `(m₀, 1, …, 1)` dimension reduction at transverse spacing `1 / 2`**:
pulling back `multidimDirichletLaplacian` with grid counts `(m₀, 1, …, 1)` and spacings
`(h₀, 1 / 2, …, 1 / 2)` along `(anisoOneGridEquiv m₀ d).symm` equals
`dirichletLaplacian1D m₀ h₀ + (8 * (d : ℝ)) • 1`. -/
theorem multidimDirichletLaplacian_submatrix_anisoOneGridEquiv (d m₀ : ℕ) (h₀ : ℝ) :
    (multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ)))
        (Fin.cons h₀ (fun _ : Fin d ↦ (1 / 2 : ℝ)))).submatrix
        (anisoOneGridEquiv m₀ d).symm (anisoOneGridEquiv m₀ d).symm =
      dirichletLaplacian1D m₀ h₀ + (8 * (d : ℝ)) • 1 := by
  rw [multidimDirichletLaplacian_submatrix_anisoOneGridEquiv_cons]
  have hsum : (∑ _ : Fin d, (2 : ℝ) / (1 / 2 : ℝ) ^ 2) = 8 * (d : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum]

private lemma one_lt_spectralCond_dirichletLaplacian1D {m₀ : ℕ} (hm₀ : 2 ≤ m₀) {h₀ : ℝ}
    (hh₀ : h₀ ≠ 0) :
    1 < (posDef_dirichletLaplacian1D m₀ hh₀).spectralCond := by
  have : NeZero m₀ := ⟨by omega⟩
  have : Nonempty (Fin m₀) := ⟨⟨0, by omega⟩⟩
  have hscale1 : (posDef_dirichletLaplacian1D m₀ hh₀).spectralCond =
      (posDef_poissonTridiag m₀).spectralCond :=
    (posDef_poissonTridiag m₀).spectralCond_smul (by positivity : (0 : ℝ) < 1 / h₀ ^ 2)
  have hscale2 : (posDef_poissonP1Stiffness m₀).spectralCond =
      (posDef_poissonTridiag m₀).spectralCond :=
    (posDef_poissonTridiag m₀).spectralCond_smul (by positivity : (0 : ℝ) < (m₀ : ℝ) + 1)
  have hlo := four_div_pi_sq_mul_sq_sub_one_le_spectralCond_poissonP1Stiffness m₀
  let hmesh : ℝ := 1 / ((m₀ : ℝ) + 1)
  change 4 / (Real.pi ^ 2 * hmesh ^ 2) - 1 ≤ (posDef_poissonP1Stiffness m₀).spectralCond at hlo
  have hm3 : (3 : ℝ) ≤ (m₀ : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
    linarith
  have hpi_sq_lt : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hhmesh_le : hmesh ^ 2 ≤ 1 / 9 := by
    dsimp [hmesh]
    calc (1 / ((m₀ : ℝ) + 1)) ^ 2
        ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (by norm_num) hm3) 2
      _ = 1 / 9 := by norm_num
  have hprod_lt : Real.pi ^ 2 * hmesh ^ 2 < 2 := by nlinarith [sq_nonneg Real.pi]
  have hgt_two : 2 < 4 / (Real.pi ^ 2 * hmesh ^ 2) := by
    rw [lt_div_iff₀ (by dsimp [hmesh]; positivity)]
    linarith
  rw [hscale1, ← hscale2]
  linarith

/-- **Conditioning monotonicity for the general `(m₀, 1, …, 1)` anisotropic Laplacian**:
for `1 ≤ m₀`, `0 < h₀`, and positive transverse spacings `h_tail`, the `(d + 1)`-dimensional
Dirichlet Laplacian on `(m₀, 1, …, 1)` has spectral condition number at most that of the 1D
Dirichlet Laplacian `dirichletLaplacian1D m₀ h₀`. -/
theorem spectralCond_multidimDirichletLaplacian_anisoOne_cons_le {d m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {h₀ : ℝ} (hh₀ : 0 < h₀) {h_tail : Fin d → ℝ} (hh_tail : ∀ r, 0 < h_tail r) :
    (posDef_multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ))) (Nat.succ_pos d)
        (Fin.cases (motive := fun j ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) h₀ h_tail j)
          hh₀ hh_tail)).spectralCond ≤
      (posDef_dirichletLaplacian1D m₀ hh₀.ne').spectralCond := by
  have : Nonempty (Fin m₀) := ⟨⟨0, hm₀⟩⟩
  let hL := posDef_multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ)))
    (Nat.succ_pos d)
    (Fin.cases (motive := fun j ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) h₀ h_tail j) hh₀ hh_tail)
  let hL1 := posDef_dirichletLaplacian1D m₀ hh₀.ne'
  let e := (anisoOneGridEquiv m₀ d).symm
  have hc_nn : 0 ≤ ∑ r : Fin d, 2 / (h_tail r) ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ by have := hh_tail r; positivity
  have hsub := multidimDirichletLaplacian_submatrix_anisoOneGridEquiv_cons d m₀ h₀ h_tail
  have hcond_eq : (hL.submatrix e.injective).spectralCond =
      (hL1.add_smul_one hc_nn).spectralCond := by
    have hcongr : ∀ {B₁ B₂ : Matrix (Fin m₀) (Fin m₀) ℝ} (h₁ : B₁.PosDef) (h₂ : B₂.PosDef),
        B₁ = B₂ → h₁.spectralCond = h₂.spectralCond := by
      intro B₁ B₂ h₁ h₂ hB; subst hB; rfl
    exact hcongr (hL.submatrix e.injective) (hL1.add_smul_one hc_nn) hsub
  rw [← hL.spectralCond_submatrix_equiv e, hcond_eq]
  exact hL1.spectralCond_add_smul_one_le hc_nn

/-- **Strict conditioning improvement for the `(m₀, 1, …, 1)` anisotropic Laplacian** whenever
`1 ≤ d` and `2 ≤ m₀`. -/
theorem spectralCond_multidimDirichletLaplacian_anisoOne_cons_lt {d m₀ : ℕ} (hd : 1 ≤ d)
    (hm₀ : 2 ≤ m₀) {h₀ : ℝ} (hh₀ : 0 < h₀) {h_tail : Fin d → ℝ} (hh_tail : ∀ r, 0 < h_tail r) :
    (posDef_multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ))) (Nat.succ_pos d)
        (Fin.cases (motive := fun j ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) h₀ h_tail j)
          hh₀ hh_tail)).spectralCond <
      (posDef_dirichletLaplacian1D m₀ hh₀.ne').spectralCond := by
  have : Nonempty (Fin m₀) := ⟨⟨0, by omega⟩⟩
  let hL := posDef_multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ)))
    (Nat.succ_pos d)
    (Fin.cases (motive := fun j ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) h₀ h_tail j) hh₀ hh_tail)
  let hL1 := posDef_dirichletLaplacian1D m₀ hh₀.ne'
  let e := (anisoOneGridEquiv m₀ d).symm
  have hc_pos : 0 < ∑ r : Fin d, 2 / (h_tail r) ^ 2 :=
    Finset.sum_pos (fun r _ ↦ by have := hh_tail r; positivity) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hsub := multidimDirichletLaplacian_submatrix_anisoOneGridEquiv_cons d m₀ h₀ h_tail
  have hcond_eq : (hL.submatrix e.injective).spectralCond =
      (hL1.add_smul_one hc_pos.le).spectralCond := by
    have hcongr : ∀ {B₁ B₂ : Matrix (Fin m₀) (Fin m₀) ℝ} (h₁ : B₁.PosDef) (h₂ : B₂.PosDef),
        B₁ = B₂ → h₁.spectralCond = h₂.spectralCond := by
      intro B₁ B₂ h₁ h₂ hB; subst hB; rfl
    exact hcongr (hL.submatrix e.injective) (hL1.add_smul_one hc_pos.le) hsub
  rw [← hL.spectralCond_submatrix_equiv e, hcond_eq]
  exact hL1.spectralCond_add_smul_one_lt hc_pos
    (one_lt_spectralCond_dirichletLaplacian1D hm₀ hh₀.ne')

/-- **Conditioning bound for the `(m₀, 1, …, 1)` anisotropic Laplacian at transverse spacing
`1 / 2`**: whenever `1 ≤ m₀` and `0 < h₀`,
`κ₂(multidimDirichletLaplacian m h) ≤ κ₂(dirichletLaplacian1D m₀ h₀)`. -/
theorem spectralCond_multidimDirichletLaplacian_anisoOne_le (d : ℕ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (posDef_multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ))) (Nat.succ_pos d)
        (Fin.cases
          (motive := fun j ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) h₀ (fun _ ↦ (1 / 2 : ℝ)) j)
          hh₀ (fun _ ↦ by norm_num))).spectralCond ≤
      (posDef_dirichletLaplacian1D m₀ hh₀.ne').spectralCond :=
  spectralCond_multidimDirichletLaplacian_anisoOne_cons_le hm₀ hh₀ fun _ ↦ by norm_num

/-- **Strict conditioning improvement for the `(m₀, 1, …, 1)` anisotropic Laplacian at transverse
spacing `1 / 2`** whenever `1 ≤ d`, `2 ≤ m₀`, and `0 < h₀`. -/
theorem spectralCond_multidimDirichletLaplacian_anisoOne_lt {d m₀ : ℕ} (hd : 1 ≤ d)
    (hm₀ : 2 ≤ m₀) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    (posDef_multidimDirichletLaplacian (Fin.cons m₀ (fun _ : Fin d ↦ (1 : ℕ))) (Nat.succ_pos d)
        (Fin.cases
          (motive := fun j ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) h₀ (fun _ ↦ (1 / 2 : ℝ)) j)
          hh₀ (fun _ ↦ by norm_num))).spectralCond <
      (posDef_dirichletLaplacian1D m₀ hh₀.ne').spectralCond :=
  spectralCond_multidimDirichletLaplacian_anisoOne_cons_lt hd hm₀ hh₀ fun _ ↦ by norm_num

end AnisoOneReduction

/-! ### 4. Hypothesis-Sharpness and Concrete `d = 2` Witnesses -/

section Witnesses

/-- Sharpness of `1 ≤ d` in `Matrix.posDef_multidimDirichletLaplacian`: at `d = 0`, the interior
grid `∀ j : Fin 0, Fin (m j)` has one element (`Fin.elim0`), `∀ j, 0 < h j` holds vacuously, and
`multidimDirichletLaplacian m h` is the `1 × 1` zero matrix and hence not positive definite. -/
theorem not_posDef_multidimDirichletLaplacian_zero (m : Fin 0 → ℕ) (h : Fin 0 → ℝ) :
    ¬ (multidimDirichletLaplacian m h).PosDef := by
  intro hpd
  let x₀ : ∀ j : Fin 0, Fin (m j) := fun j ↦ Fin.elim0 j
  have hdiag : 0 < multidimDirichletLaplacian m h x₀ x₀ := hpd.diag_pos
  rw [multidimDirichletLaplacian_apply_same] at hdiag
  simp at hdiag

/-- Sharpness of positive mesh spacings: on any nonempty interior grid (`∀ j, 0 < m j`), if all
mesh spacings vanish (`∀ k, h k = 0`), then `multidimDirichletLaplacian m h` has zero diagonal and
is not positive definite. -/
theorem not_posDef_multidimDirichletLaplacian_of_forall_eq_zero {d : ℕ} {m : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) {h : Fin d → ℝ} (hh : ∀ k, h k = 0) :
    ¬ (multidimDirichletLaplacian m h).PosDef := by
  intro hpd
  let x₀ : ∀ j : Fin d, Fin (m j) := fun j ↦ ⟨0, hm j⟩
  have hdiag : 0 < multidimDirichletLaplacian m h x₀ x₀ := hpd.diag_pos
  rw [multidimDirichletLaplacian_apply_same] at hdiag
  simp [hh] at hdiag

/-- Concrete `d = 2` positive witness on the `4`-node grid `∀ j : Fin 2, Fin (![2, 2] j)`:
the anisotropic 2D Dirichlet Laplacian with spacings `![1, 1 / 2]` is symmetric positive
definite. -/
theorem posDef_multidimDirichletLaplacian_two_witness :
    (multidimDirichletLaplacian ![2, 2] ![1, 1 / 2]).PosDef := by
  refine posDef_multidimDirichletLaplacian ![2, 2] (by omega) fun j ↦ ?_
  fin_cases j <;> norm_num

/-- Concrete `d = 2` negative witness on the `4`-node grid `∀ j : Fin 2, Fin (![2, 2] j)`:
at zero mesh spacings `![0, 0]`, `multidimDirichletLaplacian ![2, 2] ![0, 0]` is not positive
definite. -/
theorem not_posDef_multidimDirichletLaplacian_two_zero :
    ¬ (multidimDirichletLaplacian ![2, 2] ![0, 0]).PosDef := by
  refine not_posDef_multidimDirichletLaplacian_of_forall_eq_zero (fun j ↦ ?_) (fun k ↦ ?_)
  · fin_cases j <;> simp
  · fin_cases k <;> simp

end Witnesses

end Matrix
