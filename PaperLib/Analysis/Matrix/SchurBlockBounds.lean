module

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Schur Complement Eigenvalue Bounds for Hermitian Block Matrices

This module develops positive-definiteness and positive-semidefiniteness criteria for `2 × 2`
Hermitian and real symmetric block matrices via Schur complements and extremal eigenvalue bounds.

## Main declarations

- `Matrix.IsHermitian.posDef_fromBlocks₁₁_iff`, `Matrix.IsHermitian.posDef_fromBlocks₂₂_iff`,
  `Matrix.IsHermitian.posDef_fromBlocks₁₁_iff_of_field`: exact Schur complement equivalences for
  positive definiteness of `Matrix.fromBlocks A B Bᴴ D`.
- `Matrix.IsHermitian.posDef_sub_smul_one`, `Matrix.IsHermitian.posSemidef_sub_smul_one`:
  spectral shift criteria `μ < λ_min(A)` and `μ ≤ λ_min(A)` for `A - μ • 1`.
- `Matrix.IsHermitian.le_minEigenvalue_diagonal`,
  `Matrix.IsHermitian.minEigenvalue_diagonal_add_ge`, `Matrix.IsHermitian.posDef_diagonal_add`,
  `Matrix.IsHermitian.posSemidef_diagonal_add`: minimum-eigenvalue lower bounds and definiteness
  criteria for `diagonal lam + R`.
- `Matrix.IsHermitian.posDef_fromBlocks_diagonal_add`,
  `Matrix.IsHermitian.posSemidef_fromBlocks_diagonal_add_sub_smul_one`: block Schur complement
  definiteness for `Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R)` and its scalar shift
  `Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R) - μ • 1` (covering both empty and nonempty
  second index types).
- `Matrix.schurBlockBounds_strict_posDef_witness_fin_three`,
  `Matrix.schurBlockBounds_boundary_psd_not_posDef_witness_fin_three`,
  `Matrix.schurBlockBounds_empty_second_block_witness`: concrete `Fin 3` (`Fin 1 ⊕ Fin 2`) and
  `Fin 2 ⊕ Empty` non-vacuity and sharpness witnesses under standard Lean axioms.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Schur Complement Positive Definiteness Equivalences -/

section SchurComplementPosDef

/-- **Positive definiteness of a `2 × 2` Hermitian block matrix via its `(1, 1)` Schur complement**:
for `A.PosDef` with `[Invertible A]`, `Matrix.fromBlocks A B Bᴴ D` is positive definite if and only
if `D - Bᴴ * A⁻¹ * B` is positive definite. -/
theorem IsHermitian.posDef_fromBlocks₁₁_iff {𝕜 m p : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype m] [DecidableEq m] [Finite p]
    {A : Matrix m m 𝕜} (B : Matrix m p 𝕜) (D : Matrix p p 𝕜) (hA : A.PosDef) [Invertible A] :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  have := Fintype.ofFinite p
  rw [posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec,
    IsHermitian.fromBlocks₁₁ B D hA.isHermitian]
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨hH, fun y hy ↦ ?_⟩, fun ⟨hH, hpos⟩ ↦ ⟨hH, fun z hz ↦ ?_⟩⟩
  · have hne : -((A⁻¹ * B) *ᵥ y) ⊕ᵥ y ≠ 0 := fun h0 ↦ hy (congrArg (· ∘ Sum.inr) h0)
    have hq := hpos hne
    rw [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA.isHermitian, neg_add_cancel,
      dotProduct_zero, zero_add, ← dotProduct_mulVec] at hq
    exact hq
  · rw [dotProduct_mulVec, ← Sum.elim_comp_inl_inr z, schur_complement_eq₁₁ B D _ _ hA.isHermitian]
    set x := z ∘ Sum.inl
    set y := z ∘ Sum.inr
    set u := x + (A⁻¹ * B) *ᵥ y
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx0 ↦
        hz (by rw [← Sum.elim_comp_inl_inr z]; simp [x, y, hx0, hy])
      have hu : u ≠ 0 := by simpa [u, hy] using hx
      rw [hy, star_zero, zero_vecMul, zero_dotProduct, add_zero, ← dotProduct_mulVec]
      exact hA.dotProduct_mulVec_pos hu
    · refine add_pos_of_nonneg_of_pos ?_ ?_
      · rw [← dotProduct_mulVec]
        exact hA.posSemidef.dotProduct_mulVec_nonneg u
      · rw [← dotProduct_mulVec]
        exact hpos hy

/-- **Positive definiteness of a `2 × 2` Hermitian block matrix via its `(2, 2)` Schur complement**:
for `D.PosDef` with `[Invertible D]`, `Matrix.fromBlocks A B Bᴴ D` is positive definite if and only
if `A - B * D⁻¹ * Bᴴ` is positive definite. -/
theorem IsHermitian.posDef_fromBlocks₂₂_iff {𝕜 m p : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Finite m] [Fintype p] [DecidableEq p]
    (A : Matrix m m 𝕜) (B : Matrix m p 𝕜) {D : Matrix p p 𝕜} (hD : D.PosDef) [Invertible D] :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  have := Fintype.ofFinite m
  let e := Equiv.sumComm p m
  have hsub : ((Matrix.fromBlocks A B Bᴴ D).submatrix e e).PosDef ↔
      (Matrix.fromBlocks A B Bᴴ D).PosDef :=
    ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩
  rw [← hsub]
  have hblk : (Matrix.fromBlocks A B Bᴴ D).submatrix e e =
      Matrix.fromBlocks D Bᴴ (Bᴴ)ᴴ A := by
    ext (i | i) (j | j) <;> simp [e]
  rw [hblk]
  convert IsHermitian.posDef_fromBlocks₁₁_iff Bᴴ A hD
  simp

/-- Over an ordered `⋆`-field `𝕜` (such as `ℝ` or `ℂ`), `Matrix.fromBlocks A B Bᴴ D` with
`A.PosDef` is positive definite if and only if `D - Bᴴ * A⁻¹ * B` is positive definite, without
requiring an explicit `[Invertible A]` instance. -/
theorem IsHermitian.posDef_fromBlocks₁₁_iff_of_field {𝕜 m p : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype m] [DecidableEq m] [Finite p]
    {A : Matrix m m 𝕜} (B : Matrix m p 𝕜) (D : Matrix p p 𝕜) (hA : A.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  let _ := hA.isUnit.invertible
  exact IsHermitian.posDef_fromBlocks₁₁_iff B D hA

end SchurComplementPosDef

/-! ### Scalar Shifts and Diagonal-Plus-Hermitian Eigenvalue Bounds -/

section SpectralShiftAndDiagonalPerturbation

private lemma isHermitian_sub_real_smul_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    (A - μ • (1 : Matrix n n 𝕜)).IsHermitian := by
  refine hA.sub ?_
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one]
  simp only [star_trivial]

private lemma re_dotProduct_sub_real_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (μ : ℝ) (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x) =
      RCLike.re ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫_𝕜 -
        μ * ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ ^ 2 := by
  set v : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x =
      ⟪v, A.toEuclideanLin v⟫_𝕜 - (μ : 𝕜) * ⟪v, v⟫_𝕜 := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      RCLike.real_smul_eq_coe_mul, dotProduct_comm (star x) (A *ᵥ x),
      dotProduct_comm (star x) x]
    rfl
  rw [h1, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

/-- **Scalar-shift positive definiteness**: for Hermitian `A : Matrix n n 𝕜` on a nonempty
index type and real `μ < λ_min(A)`, `A - μ • 1` is positive definite. -/
theorem IsHermitian.posDef_sub_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : μ < hA.minEigenvalue) : (A - μ • (1 : Matrix n n 𝕜)).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  have hH := isHermitian_sub_real_smul_one hA μ
  refine ⟨hH, fun x hx ↦ ?_⟩
  set v : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hre : 0 < RCLike.re (star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x) := by
    rw [re_dotProduct_sub_real_smul_one]
    have hmin := hA.minEigenvalue_mul_norm_sq_le_re_inner v
    nlinarith
  have hsa : star (star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x) =
      star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x :=
    hH.star_dotProduct_mulVec_comm x x
  rw [← RCLike.conj_eq_iff_re.mp hsa]
  exact RCLike.ofReal_pos.mpr hre

/-- **Scalar-shift positive semidefiniteness**: for Hermitian `A : Matrix n n 𝕜` on a nonempty
index type and real `μ ≤ λ_min(A)`, `A - μ • 1` is positive semidefinite. -/
theorem IsHermitian.posSemidef_sub_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {μ : ℝ}
    (hμ : μ ≤ hA.minEigenvalue) : (A - μ • (1 : Matrix n n 𝕜)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hH := isHermitian_sub_real_smul_one hA μ
  refine ⟨hH, fun x ↦ ?_⟩
  set v : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have hre : 0 ≤ RCLike.re (star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x) := by
    rw [re_dotProduct_sub_real_smul_one]
    have hmin := hA.minEigenvalue_mul_norm_sq_le_re_inner v
    nlinarith [sq_nonneg ‖v‖]
  have hsa : star (star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x) =
      star x ⬝ᵥ (A - μ • (1 : Matrix n n 𝕜)) *ᵥ x :=
    hH.star_dotProduct_mulVec_comm x x
  rw [← RCLike.conj_eq_iff_re.mp hsa]
  exact RCLike.ofReal_nonneg.mpr hre

/-- **Diagonal matrix minimum eigenvalue lower bound**: if `∀ k, c ≤ lam k` on a nonempty
finite index type `p`, then `c ≤ λ_min(diagonal lam)`. -/
theorem IsHermitian.le_minEigenvalue_diagonal {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] (lam : p → ℝ) {c : ℝ} (hc : ∀ k, c ≤ lam k) :
    c ≤ (isHermitian_diagonal lam).minEigenvalue := by
  have hD := isHermitian_diagonal lam
  obtain ⟨i, hi⟩ := hD.isLeast_range_eigenvalues_minEigenvalue.1
  let v : p → ℝ := (hD.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hD.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hD.eigenvectorBasis.norm_eq_one i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, dotProduct, Real.norm_eq_abs, sq] using h1
  have hv_eig : diagonal lam *ᵥ v = hD.minEigenvalue • v := by
    have h1 := hD.mulVec_eigenvectorBasis i
    simpa [v, hi] using h1
  have hquad : c * (v ⬝ᵥ v) ≤ v ⬝ᵥ diagonal lam *ᵥ v := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      have hk := hc k
      nlinarith [sq_nonneg (v k)]
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at hquad
  exact hquad

/-- **Minimum eigenvalue lower bound for diagonal-plus-Hermitian matrices**: if `R` is real
symmetric on a nonempty finite index type `p` and `∀ k, c ≤ lam k`, then
`c + λ_min(R) ≤ λ_min(diagonal lam + R)`. -/
theorem IsHermitian.minEigenvalue_diagonal_add_ge {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ) {c : ℝ}
    (hc : ∀ k, c ≤ lam k) :
    c + hR.minEigenvalue ≤ ((isHermitian_diagonal lam).add hR).minEigenvalue :=
  (add_le_add_left (IsHermitian.le_minEigenvalue_diagonal lam hc) hR.minEigenvalue).trans
    ((isHermitian_diagonal lam).le_minEigenvalue_add hR)

/-- **Positive definiteness of diagonal-plus-Hermitian matrices** (handling both empty and
nonempty index types `p`): if `R` is real symmetric and `∀ (_hp : Nonempty p) k, -λ_min(R) < lam k`,
then `diagonal lam + R` is positive definite. -/
theorem IsHermitian.posDef_diagonal_add {p : Type*} [Fintype p] [DecidableEq p]
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    (hlam : ∀ (_hp : Nonempty p) (k : p), -hR.minEigenvalue < lam k) :
    (diagonal lam + R).PosDef := by
  by_cases hp : Nonempty p
  · have := hp
    set c := Finset.univ.inf' Finset.univ_nonempty lam
    have hc : ∀ k, c ≤ lam k := fun k ↦ Finset.inf'_le lam (Finset.mem_univ k)
    have hc_gt : -hR.minEigenvalue < c :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hlam hp k
    have hmin := hR.minEigenvalue_diagonal_add_ge lam hc
    exact ((isHermitian_diagonal lam).add hR).posDef_iff_minEigenvalue_pos.mpr (by linarith)
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_diagonal lam).add hR, fun x hx ↦ ?_⟩
    have hEmpty : IsEmpty p := not_nonempty_iff.mp hp
    exact False.elim (hx (Subsingleton.elim x 0))

/-- **Positive semidefiniteness of diagonal-plus-Hermitian matrices** (handling both empty and
nonempty index types `p`): if `R` is real symmetric and `∀ (_hp : Nonempty p) k, -λ_min(R) ≤ lam k`,
then `diagonal lam + R` is positive semidefinite. -/
theorem IsHermitian.posSemidef_diagonal_add {p : Type*} [Fintype p] [DecidableEq p]
    {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    (hlam : ∀ (_hp : Nonempty p) (k : p), -hR.minEigenvalue ≤ lam k) :
    (diagonal lam + R).PosSemidef := by
  by_cases hp : Nonempty p
  · have := hp
    set c := Finset.univ.inf' Finset.univ_nonempty lam
    have hc : ∀ k, c ≤ lam k := fun k ↦ Finset.inf'_le lam (Finset.mem_univ k)
    have hc_ge : -hR.minEigenvalue ≤ c :=
      (Finset.le_inf'_iff Finset.univ_nonempty lam).mpr fun k _ ↦ hlam hp k
    have hmin := hR.minEigenvalue_diagonal_add_ge lam hc
    exact ((isHermitian_diagonal lam).add hR).posSemidef_iff_minEigenvalue_nonneg.mpr
      (by linarith)
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨(isHermitian_diagonal lam).add hR, fun x ↦ ?_⟩
    have hEmpty : IsEmpty p := not_nonempty_iff.mp hp
    simp [Subsingleton.elim x 0]

end SpectralShiftAndDiagonalPerturbation

/-! ### Block Matrix Schur Complement Definiteness with Diagonal-Plus-Hermitian Blocks -/

section BlockDiagonalSchur

/-- **Positive definiteness of a `2 × 2` real symmetric block matrix with diagonal-plus-Hermitian
`(2, 2)` block**: if `M₁₁` is positive definite with `[Invertible M₁₁]`, `R` is real symmetric,
and `∀ (_hp : Nonempty p) k, -λ_min(R - M₁₂ᵀ * M₁₁⁻¹ * M₁₂) < lam k`, then
`Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R)` is positive definite. -/
theorem IsHermitian.posDef_fromBlocks_diagonal_add {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] {M₁₁ : Matrix m m ℝ} (hM₁₁ : M₁₁.PosDef) [Invertible M₁₁]
    (M₁₂ : Matrix m p ℝ) {R : Matrix p p ℝ} (hR : R.IsHermitian) (lam : p → ℝ)
    (hlam : ∀ (_hp : Nonempty p) (k : p),
      -((hR.sub (isHermitian_conjTranspose_mul_mul M₁₂ hM₁₁.inv.isHermitian)).minEigenvalue) <
        lam k) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R)).PosDef := by
  have hconj : M₁₂ᴴ = M₁₂ᵀ := conjTranspose_eq_transpose_of_trivial M₁₂
  rw [← hconj, IsHermitian.posDef_fromBlocks₁₁_iff M₁₂ (diagonal lam + R) hM₁₁, hconj,
    add_sub_assoc]
  exact (hR.sub (isHermitian_conjTranspose_mul_mul M₁₂ hM₁₁.inv.isHermitian)).posDef_diagonal_add
    lam hlam

/-- **Positive semidefiniteness of a shifted `2 × 2` real symmetric block matrix**: if `M₁₁` is
positive definite on a nonempty index type `m`, `R` is real symmetric, `μ < λ_min(M₁₁)`, and
`∀ (_hp : Nonempty p) k, μ - λ_min(R - M₁₂ᵀ * (M₁₁ - μ • 1)⁻¹ * M₁₂) ≤ lam k`, then
`Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R) - μ • 1` is positive semidefinite. -/
theorem IsHermitian.posSemidef_fromBlocks_diagonal_add_sub_smul_one {m p : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] [Fintype p] [DecidableEq p] {M₁₁ : Matrix m m ℝ}
    (hM₁₁ : M₁₁.PosDef) (M₁₂ : Matrix m p ℝ) {R : Matrix p p ℝ} (hR : R.IsHermitian)
    (lam : p → ℝ) {μ : ℝ} (hμ : μ < hM₁₁.isHermitian.minEigenvalue)
    (hlam : ∀ (_hp : Nonempty p) (k : p),
      μ - ((hR.sub (isHermitian_conjTranspose_mul_mul M₁₂
        (hM₁₁.isHermitian.posDef_sub_smul_one hμ).inv.isHermitian)).minEigenvalue) ≤
        lam k) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R) -
      μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ)).PosSemidef := by
  have hAμ : (M₁₁ - μ • (1 : Matrix m m ℝ)).PosDef :=
    hM₁₁.isHermitian.posDef_sub_smul_one hμ
  let _ := hAμ.isUnit.invertible
  have hsplit : Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R) -
      μ • (1 : Matrix (m ⊕ p) (m ⊕ p) ℝ) =
      Matrix.fromBlocks (M₁₁ - μ • 1) M₁₂ M₁₂ᴴ (diagonal (fun k ↦ lam k - μ) + R) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [hij]
    · simp
    · simp
    · by_cases hij : i = j <;> simp [hij]; ring
  rw [hsplit, PosDef.fromBlocks₁₁ M₁₂ (diagonal (fun k ↦ lam k - μ) + R) hAμ,
    conjTranspose_eq_transpose_of_trivial, add_sub_assoc]
  refine (hR.sub (isHermitian_conjTranspose_mul_mul M₁₂ hAμ.inv.isHermitian))
    |>.posSemidef_diagonal_add (fun k ↦ lam k - μ) fun hp k ↦ ?_
  linarith [hlam hp k]

end BlockDiagonalSchur

/-! ### Concrete Low-Dimensional Positive and Boundary Witnesses -/

section Witnesses

private lemma finTwo_allOnes_neg_props :
    let R0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), -1], ![-1, -1]]
    ∃ hR0 : R0.IsHermitian, hR0.minEigenvalue = -2 := by
  dsimp only
  set R0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), -1], ![-1, -1]]
  have hSymm : R0.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [R0]
  have hH : R0.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  have htr : R0.trace = -2 := by simp [R0, trace_fin_two]; ring
  have hdet : R0.det = 0 := by simp [R0, det_fin_two]
  refine ⟨hH, ?_⟩
  rw [hH.minEigenvalue_congr rfl (isHermitian_iff_isSymm.mpr hSymm),
    minEigenvalue_fin_two_of_isSymm hSymm, htr, hdet]
  have hsq : (-2 : ℝ) ^ 2 - 4 * 0 = 2 ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Strict positive-definiteness witness on `Fin 1 ⊕ Fin 2`**: for `M₁₁ = !![2]`,
`M₁₂ = !![2, 2]`, `R = !![1, 1; 1, 1]`, and `lam = ![3, 3]`, the Schur complement residual
`R - M₁₂ᵀ * M₁₁⁻¹ * M₁₂ = !![-1, -1; -1, -1]` has minimum eigenvalue `-2`, so `lam k = 3 > 2`
certifies `(Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R)).PosDef`. -/
theorem schurBlockBounds_strict_posDef_witness_fin_three :
    let M₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let M₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 2]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let lam : Fin 2 → ℝ := ![3, 3]
    M₁₁.PosDef ∧ R.IsHermitian ∧
      (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R)).PosDef := by
  dsimp only
  set M₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  set M₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 2]]
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  set lam : Fin 2 → ℝ := ![3, 3]
  have hM₁₁_eq : M₁₁ = diagonal ![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [M₁₁]
  have hM₁₁ : M₁₁.PosDef := by
    rw [hM₁₁_eq]
    exact PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  let _ := hM₁₁.isUnit.invertible
  have hM₁₁_inv : M₁₁⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i; fin_cases j
    simp [M₁₁]
  have hRK_eq : R - M₁₂ᴴ * M₁₁⁻¹ * M₁₂ = Matrix.of ![![(-1 : ℝ), -1], ![-1, -1]] := by
    rw [conjTranspose_eq_transpose_of_trivial, hM₁₁_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, M₁₂, Matrix.mul_apply] <;> norm_num
  have hR : R.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  obtain ⟨hR0, hR0_min⟩ := finTwo_allOnes_neg_props
  refine ⟨hM₁₁, hR, hR.posDef_fromBlocks_diagonal_add hM₁₁ M₁₂ lam fun _ k ↦ ?_⟩
  have hmin_eq :
      (hR.sub (isHermitian_conjTranspose_mul_mul M₁₂ hM₁₁.inv.isHermitian)).minEigenvalue =
        -2 := by
    rw [IsHermitian.minEigenvalue_congr hRK_eq _ hR0, hR0_min]
  rw [hmin_eq]
  fin_cases k <;> simp [lam] <;> norm_num

/-- **Boundary sharpness witness at equality `lam k = μ - λ_min(R - K_μ)` on `Fin 1 ⊕ Fin 2`**:
with `M₁₁ = !![2]`, `M₁₂ = !![2, 2]`, `R = !![1, 1; 1, 1]`, `μ = 0`, and `lam = ![2, 2]`, the
block matrix is positive semidefinite yet fails to be positive definite. -/
theorem schurBlockBounds_boundary_psd_not_posDef_witness_fin_three :
    let M₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let M₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 2]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let lam : Fin 2 → ℝ := ![2, 2]
    (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R) -
        (0 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)).PosSemidef ∧
      ¬ (Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᵀ (diagonal lam + R)).PosDef := by
  dsimp only
  set M₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  set M₁₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![2, 2]]
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  set lam : Fin 2 → ℝ := ![2, 2]
  have hM₁₁_eq : M₁₁ = diagonal ![(2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [M₁₁]
  have hM₁₁ : M₁₁.PosDef := by
    rw [hM₁₁_eq]
    exact PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hM₁₁_min : hM₁₁.isHermitian.minEigenvalue = 2 := by
    have hdiag : (diagonal ![(2 : ℝ)]).IsHermitian := isHermitian_diagonal _
    have hle : 2 ≤ hdiag.minEigenvalue :=
      IsHermitian.le_minEigenvalue_diagonal ![(2 : ℝ)] fun i ↦ by fin_cases i; norm_num
    have hge := hdiag.minEigenvalue_mul_dotProduct_le ![(1 : ℝ)]
    simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one,
      one_mul] at hge
    rw [IsHermitian.minEigenvalue_congr hM₁₁_eq hM₁₁.isHermitian hdiag]
    linarith
  let _ := hM₁₁.isUnit.invertible
  have hM₁₁_inv : M₁₁⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i; fin_cases j
    simp [M₁₁]
  have hR : R.IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  have hμ0 : (0 : ℝ) < hM₁₁.isHermitian.minEigenvalue := by rw [hM₁₁_min]; norm_num
  have hRK_eq : R - M₁₂ᴴ * (M₁₁ - (0 : ℝ) • 1)⁻¹ * M₁₂ =
      Matrix.of ![![(-1 : ℝ), -1], ![-1, -1]] := by
    rw [conjTranspose_eq_transpose_of_trivial, zero_smul, sub_zero, hM₁₁_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, M₁₂, Matrix.mul_apply] <;> norm_num
  obtain ⟨hR0, hR0_min⟩ := finTwo_allOnes_neg_props
  refine ⟨?_, ?_⟩
  · refine hR.posSemidef_fromBlocks_diagonal_add_sub_smul_one hM₁₁ M₁₂ lam hμ0 fun _ k ↦ ?_
    have hmin_eq : (hR.sub (isHermitian_conjTranspose_mul_mul M₁₂
        (hM₁₁.isHermitian.posDef_sub_smul_one hμ0).inv.isHermitian)).minEigenvalue = -2 := by
      rw [IsHermitian.minEigenvalue_congr hRK_eq _ hR0, hR0_min]
    rw [hmin_eq]
    fin_cases k <;> simp [lam]
  · intro hpd
    have hconj : M₁₂ᴴ = M₁₂ᵀ := conjTranspose_eq_transpose_of_trivial M₁₂
    have hschur : (diagonal lam + R - M₁₂ᵀ * M₁₁⁻¹ * M₁₂).PosDef := by
      rw [← hconj]
      exact (IsHermitian.posDef_fromBlocks₁₁_iff M₁₂ (diagonal lam + R) hM₁₁).mp
        (by simpa only [hconj] using hpd)
    have hq := hschur.dotProduct_mulVec_pos (x := ![(1 : ℝ), 1]) (by
      intro h0
      have h00 := congrFun h0 0
      simp at h00)
    have hval :
        (![(1 : ℝ), 1]) ⬝ᵥ (diagonal lam + R - M₁₂ᵀ * M₁₁⁻¹ * M₁₂) *ᵥ ![(1 : ℝ), 1] = 0 := by
      rw [hM₁₁_inv]
      simp [lam, R, M₁₂, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    simp only [star_trivial] at hq
    linarith

/-- **Empty second-block witness on `Fin 2 ⊕ Empty`**: for `M₁₁ = !![2, 1; 1, 2]`,
`Matrix.fromBlocks M₁₁ 0 0 (diagonal Empty.elim + 0)` is positive definite and its shift by
`μ = 1 / 2 < λ_min(M₁₁) = 1` is positive semidefinite without requiring `[Nonempty Empty]`. -/
theorem schurBlockBounds_empty_second_block_witness :
    let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    (Matrix.fromBlocks M₁₁ (0 : Matrix (Fin 2) Empty ℝ) 0 (diagonal Empty.elim + 0)).PosDef ∧
      (Matrix.fromBlocks M₁₁ (0 : Matrix (Fin 2) Empty ℝ) 0 (diagonal Empty.elim + 0) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2 ⊕ Empty) (Fin 2 ⊕ Empty) ℝ)).PosSemidef := by
  dsimp only
  set M₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hSymm : M₁₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M₁₁]
  have hH : M₁₁.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  have htr : M₁₁.trace = 4 := by simp [M₁₁, trace_fin_two]; ring
  have hdet : M₁₁.det = 3 := by simp [M₁₁, det_fin_two]; norm_num
  have hM₁₁ : M₁₁.PosDef :=
    hH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; norm_num)
  have hM₁₁_min : hM₁₁.isHermitian.minEigenvalue = 1 := by
    rw [hM₁₁.isHermitian.minEigenvalue_congr rfl hH,
      minEigenvalue_fin_two_of_isSymm hSymm, htr, hdet]
    have hsq : (4 : ℝ) ^ 2 - 4 * 3 = 2 ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  let _ := hM₁₁.isUnit.invertible
  have hR : (0 : Matrix Empty Empty ℝ).IsHermitian := isHermitian_zero
  have hzero : (0 : Matrix (Fin 2) Empty ℝ)ᵀ = 0 := transpose_zero
  have hμ : (1 / 2 : ℝ) < hM₁₁.isHermitian.minEigenvalue := by rw [hM₁₁_min]; norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hzero] using
      hR.posDef_fromBlocks_diagonal_add hM₁₁ 0 Empty.elim fun _ k ↦ k.elim
  · simpa only [hzero] using
      hR.posSemidef_fromBlocks_diagonal_add_sub_smul_one hM₁₁ 0 Empty.elim hμ fun _ k ↦ k.elim

end Witnesses

end Matrix
