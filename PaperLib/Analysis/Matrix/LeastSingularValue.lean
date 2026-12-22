module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.MoorePenrose

import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Least Singular Value Estimates and Pseudoinverse Perturbation Bounds

Using the canonical upstream minimal stretch `LinearMap.minimalStretch` (for a finite rectangular
matrix `M : Matrix n m 𝕜`, `Mᴴ.toEuclideanLin.minimalStretch` is its row-action least singular
value `σ_min(M) = √(λ_min(M * Mᴴ))`) and the canonical Moore–Penrose inverse
`Matrix.moorePenroseInverse`, this module develops matrix-level spectral, rank, block-column,
scaling, complex-embedding, and full-row-rank pseudoinverse perturbation bounds over
`[RCLike 𝕜]`.

## Main declarations

- **Gram eigenvalue bridges**:
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_eq_sqrt_eigenvalues₀`,
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_sq`,
  `Matrix.PosSemidef.minimalStretch_toEuclideanLin_eq_eigenvalues₀_last`.
- **Full-row-rank and Gram positive-definiteness equivalences**:
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_pos_iff_posDef`,
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_pos_iff_rank_eq_card`,
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_eq_zero_iff_rank_lt`.
- **Full-row-rank Moore–Penrose pseudoinverse `ℓ²` operator-norm and Wedin Lipschitz bounds**:
  `Matrix.l2_opNorm_moorePenroseInverse_eq_inv_minimalStretch`,
  `Matrix.l2_opNorm_moorePenroseInverse_sub_le_of_minimalStretch_pos`.
- **Column-augmentation monotonicity and left invertible scaling**:
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_le_fromCols_left`,
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_le_fromCols_right`,
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_le_l2_opNorm_mul_inv_mul`.
- **Real-to-complex embedding compatibility**:
  `Matrix.minimalStretch_toEuclideanLin_map_ofReal`,
  `Matrix.minimalStretch_toEuclideanLin_conjTranspose_map_ofReal`.
- **Concrete `Fin 2` non-vacuity and singularity witnesses**:
  `Matrix.exists_minimalStretch_toEuclideanLin_conjTranspose_pos_fin_two`,
  `Matrix.exists_minimalStretch_toEuclideanLin_conjTranspose_zero_fin_two`.

## References

* Alexey Peregudin, Ngoc Tuan Dinh, *Minimal Experiments for Robust Stabilization: Information,
  Spectral Geometry, and Duration*, arXiv:2610.02187 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Module
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Gram Eigenvalue Bridges -/

section EigenvalueBridge

private lemma adjoint_comp_toEuclideanLin_conjTranspose
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m 𝕜) :
    Mᴴ.toEuclideanLin.adjoint ∘ₗ Mᴴ.toEuclideanLin = (M * Mᴴ).toEuclideanLin := by
  refine LinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  nth_rw 2 [← WithLp.toLp_ofLp 2 y]
  simp only [toLpLin_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, mulVec,
    Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul, RCLike.star_def,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset m))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- When `n` is nonempty, the minimal stretch of `Mᴴ.toEuclideanLin` equals the square root of the
smallest eigenvalue of the positive-semidefinite Gram matrix `M * Mᴴ`. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_eq_sqrt_eigenvalues₀
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) :
    Mᴴ.toEuclideanLin.minimalStretch =
      Real.sqrt ((posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let idx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hdef : Mᴴ.toEuclideanLin.minimalStretch = Mᴴ.toEuclideanLin.singularValues idx := by
    rw [LinearMap.minimalStretch_def, finrank_euclideanSpace]
  rw [hdef, Mᴴ.toEuclideanLin.singularValues_fin finrank_euclideanSpace idx]
  congr 1
  have hcomp := adjoint_comp_toEuclideanLin_conjTranspose M
  have heig :
      ∀ {T₁ T₂ : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n}
        (hT₁ : T₁.IsSymmetric) (hT₂ : T₂.IsSymmetric), T₁ = T₂ →
          hT₁.eigenvalues finrank_euclideanSpace idx =
            hT₂.eigenvalues finrank_euclideanSpace idx := by
    rintro T _ hT₁ hT₂ rfl
    rfl
  exact heig Mᴴ.toEuclideanLin.isSymmetric_adjoint_comp_self
    (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_self_mul_conjTranspose M).isHermitian) hcomp

/-- When `n` is nonempty, the square of `Mᴴ.toEuclideanLin.minimalStretch` equals the smallest
eigenvalue of `M * Mᴴ`. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_sq
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) :
    Mᴴ.toEuclideanLin.minimalStretch ^ 2 =
      (posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [minimalStretch_toEuclideanLin_conjTranspose_eq_sqrt_eigenvalues₀,
    Real.sq_sqrt ((posSemidef_self_mul_conjTranspose M).eigenvalues₀_nonneg _)]

/-- For a positive-semidefinite matrix `A : Matrix n n 𝕜` on a nonempty index type, the minimal
stretch of `A.toEuclideanLin` equals its smallest eigenvalue `A.eigenvalues₀ (card n - 1)`. -/
theorem PosSemidef.minimalStretch_toEuclideanLin_eq_eigenvalues₀_last
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.toEuclideanLin.minimalStretch =
      hA.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  set hH := hA.isHermitian
  set hT := isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hle : A.toEuclideanLin.minimalStretch ≤ hH.eigenvalues₀ idx := by
    have h1 := A.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply (b idx)
    have heig : A.toEuclideanLin (b idx) = (hH.eigenvalues₀ idx : 𝕜) • b idx :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    rw [b.orthonormal.1 idx, mul_one, heig, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (hA.eigenvalues₀_nonneg idx), b.orthonormal.1 idx, mul_one] at h1
    exact h1
  have hge : hH.eigenvalues₀ idx ≤ A.toEuclideanLin.minimalStretch := by
    refine (LinearMap.le_minimalStretch_iff A.toEuclideanLin).mpr fun v ↦ ?_
    have hsq : (hH.eigenvalues₀ idx * ‖v‖) ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 := by
      rw [mul_pow, ← b.sum_sq_norm_inner_right v,
        ← b.sum_sq_norm_inner_right (A.toEuclideanLin v), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have heig : A.toEuclideanLin (b k) = (hH.eigenvalues₀ k : 𝕜) • b k :=
        hT.apply_eigenvectorBasis finrank_euclideanSpace k
      have hinner :
          ⟪b k, A.toEuclideanLin v⟫_𝕜 =
            (hH.eigenvalues₀ k : 𝕜) * ⟪b k, v⟫_𝕜 := by
        rw [← hT (b k) v, heig, inner_smul_left, RCLike.conj_ofReal]
      rw [hinner, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hA.eigenvalues₀_nonneg k), mul_pow]
      have hmono : hH.eigenvalues₀ idx ≤ hH.eigenvalues₀ k :=
        hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hA.eigenvalues₀_nonneg idx) hmono 2) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  exact le_antisymm hle hge

end EigenvalueBridge

/-! ### 2. Full-Row-Rank and Gram Positive-Definiteness Equivalences -/

section RankAndPosDef

private lemma nonempty_of_minimalStretch_pos
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m 𝕜} (hM : 0 < Mᴴ.toEuclideanLin.minimalStretch) : Nonempty n := by
  by_contra hn
  have : IsEmpty n := not_nonempty_iff.mp hn
  have h0 : Mᴴ.toEuclideanLin.minimalStretch = 0 :=
    Mᴴ.toEuclideanLin.minimalStretch_of_subsingleton
  exact lt_irrefl 0 (h0 ▸ hM)

private lemma injective_conjTranspose_toEuclideanLin_iff_vecMul
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : Matrix n m 𝕜) :
    Function.Injective Mᴴ.toEuclideanLin ↔ Function.Injective M.vecMul := by
  rw [injective_toEuclideanLin_iff]
  have hstar : ∀ v : n → 𝕜, Mᴴ *ᵥ star v = star (v ᵥ* M) := fun v ↦ by
    ext j
    simp only [mulVec, vecMul, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul]
  constructor
  · intro hinj v w hvw
    apply star_injective
    apply hinj
    rw [hstar, hstar]
    exact congrArg star hvw
  · intro hinj v w hvw
    have hv : Mᴴ *ᵥ star (star v) = Mᴴ *ᵥ star (star w) := by
      simpa only [star_star] using hvw
    rw [hstar, hstar] at hv
    exact star_injective (hinj (star_injective hv))

/-- When `n` is nonempty, `0 < Mᴴ.toEuclideanLin.minimalStretch` if and only if `M * Mᴴ` is
positive definite. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_pos_iff_posDef
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) :
    0 < Mᴴ.toEuclideanLin.minimalStretch ↔ (M * Mᴴ).PosDef := by
  rw [LinearMap.minimalStretch_pos_iff]
  constructor
  · intro hinj
    exact PosDef.mul_conjTranspose_self M
      ((injective_conjTranspose_toEuclideanLin_iff_vecMul M).mp hinj)
  · intro hpd
    rw [injective_toEuclideanLin_iff]
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hpd.dotProduct_mulVec_pos hsub
    have hzero : (M * Mᴴ) *ᵥ (x - y) = 0 := by
      rw [← mulVec_mulVec, mulVec_sub, hxy, sub_self, mulVec_zero]
    rw [hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- When `n` is nonempty, `0 < Mᴴ.toEuclideanLin.minimalStretch` if and only if `M` has full row
rank `M.rank = Fintype.card n`. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_pos_iff_rank_eq_card
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) :
    0 < Mᴴ.toEuclideanLin.minimalStretch ↔ M.rank = Fintype.card n := by
  rw [LinearMap.minimalStretch_pos_iff, injective_conjTranspose_toEuclideanLin_iff_vecMul,
    M.rank_eq_card_iff_vecMul_injective]

/-- When `n` is nonempty, `Mᴴ.toEuclideanLin.minimalStretch = 0` if and only if `M` is row-rank
deficient (`M.rank < Fintype.card n`). -/
theorem minimalStretch_toEuclideanLin_conjTranspose_eq_zero_iff_rank_lt
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) :
    Mᴴ.toEuclideanLin.minimalStretch = 0 ↔ M.rank < Fintype.card n := by
  have hle :
      Mᴴ.toEuclideanLin.minimalStretch = 0 ↔ ¬ (0 < Mᴴ.toEuclideanLin.minimalStretch) :=
    ⟨fun h ↦ by rw [h]; exact lt_irrefl 0,
      fun h ↦ le_antisymm (not_lt.mp h) Mᴴ.toEuclideanLin.minimalStretch_nonneg⟩
  rw [hle, minimalStretch_toEuclideanLin_conjTranspose_pos_iff_rank_eq_card]
  have hcard := M.rank_le_card_height
  omega

end RankAndPosDef

/-! ### 3. Full-Row-Rank Moore–Penrose Pseudoinverse Norm and Wedin Perturbation Bounds -/

section MoorePenroseBounds

open scoped Matrix.Norms.L2Operator

private lemma isUnit_self_mul_conjTranspose_of_minimalStretch_pos
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m 𝕜} (hM : 0 < Mᴴ.toEuclideanLin.minimalStretch) :
    IsUnit (M * Mᴴ) := by
  have : Nonempty n := nonempty_of_minimalStretch_pos hM
  exact ((minimalStretch_toEuclideanLin_conjTranspose_pos_iff_posDef M).mp hM).isUnit

private lemma mul_moorePenroseInverse_eq_one_of_minimalStretch_pos
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : Matrix n m 𝕜} (hM : 0 < Mᴴ.toEuclideanLin.minimalStretch) :
    M * M.moorePenroseInverse = 1 := by
  have hunit := isUnit_self_mul_conjTranspose_of_minimalStretch_pos hM
  have hdet : IsUnit (M * Mᴴ).det := (isUnit_iff_isUnit_det _).mp hunit
  rw [moorePenroseInverse_eq_conjTranspose_mul_inv hunit, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hdet]

/-- **Full-row-rank pseudoinverse operator norm**: if `0 < Mᴴ.toEuclideanLin.minimalStretch`, then
`‖M.moorePenroseInverse‖ = (Mᴴ.toEuclideanLin.minimalStretch)⁻¹`. -/
theorem l2_opNorm_moorePenroseInverse_eq_inv_minimalStretch
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : Matrix n m 𝕜} (hM : 0 < Mᴴ.toEuclideanLin.minimalStretch) :
    ‖M.moorePenroseInverse‖ = (Mᴴ.toEuclideanLin.minimalStretch)⁻¹ := by
  have : Nonempty n := nonempty_of_minimalStretch_pos hM
  have hpd : (M * Mᴴ).PosDef :=
    (minimalStretch_toEuclideanLin_conjTranspose_pos_iff_posDef M).mp hM
  have hunit : IsUnit (M * Mᴴ) := hpd.isUnit
  have hdet : IsUnit (M * Mᴴ).det := (isUnit_iff_isUnit_det _).mp hunit
  have hgram : M.moorePenroseInverseᴴ * M.moorePenroseInverse = (M * Mᴴ)⁻¹ := by
    rw [moorePenroseInverse_eq_conjTranspose_mul_inv hunit, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hpd.isHermitian.eq]
    calc ((M * Mᴴ)⁻¹ * M) * (Mᴴ * (M * Mᴴ)⁻¹)
        = ((M * Mᴴ)⁻¹ * (M * Mᴴ)) * (M * Mᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (M * Mᴴ)⁻¹ := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hinv_norm : ‖(M * Mᴴ)⁻¹‖ = (M * Mᴴ).toEuclideanLin.minimalStretch⁻¹ := by
    let e : EuclideanSpace 𝕜 n ≃ₗ[𝕜] EuclideanSpace 𝕜 n :=
      LinearEquiv.ofLinearMap (M * Mᴴ).toEuclideanLin (M * Mᴴ)⁻¹.toEuclideanLin
        (by rw [← toLpLin_mul_same 2, mul_nonsing_inv _ hdet, toLpLin_one])
        (by rw [← toLpLin_mul_same 2, nonsing_inv_mul _ hdet, toLpLin_one])
    have he :
        (e : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) =
          (M * Mᴴ).toEuclideanLin := rfl
    have hinv :
        LinearMap.toContinuousLinearMap (e.symm : EuclideanSpace 𝕜 n →ₗ[𝕜] _) =
          toEuclideanCLM (n := n) (𝕜 := 𝕜) (M * Mᴴ)⁻¹ := by
      apply ContinuousLinearMap.coe_injective
      ext x
      rfl
    have h := LinearMap.minimalStretch_mul_norm_symm e
    rw [he, hinv, l2_opNorm_toEuclideanCLM] at h
    exact eq_inv_of_mul_eq_one_right h
  have hsq : ‖M.moorePenroseInverse‖ ^ 2 = (Mᴴ.toEuclideanLin.minimalStretch⁻¹) ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hgram, hinv_norm,
      hpd.posSemidef.minimalStretch_toEuclideanLin_eq_eigenvalues₀_last,
      ← minimalStretch_toEuclideanLin_conjTranspose_sq M, inv_pow]
  have hle1 : ‖M.moorePenroseInverse‖ ≤ (Mᴴ.toEuclideanLin.minimalStretch)⁻¹ :=
    le_of_pow_le_pow_left₀ two_ne_zero (inv_nonneg.mpr hM.le) hsq.le
  have hle2 : (Mᴴ.toEuclideanLin.minimalStretch)⁻¹ ≤ ‖M.moorePenroseInverse‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge
  exact le_antisymm hle1 hle2

private lemma toEuclideanCLM_moorePenroseInverse_mul_self
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n m 𝕜) :
    toEuclideanCLM (n := m) (𝕜 := 𝕜) (M.moorePenroseInverse * M) =
      (LinearMap.range M.moorePenroseInverse.toEuclideanLin).starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [toEuclideanCLM_apply]
  have hx_mem :
      (M.moorePenroseInverse * M).toEuclideanLin x ∈
        LinearMap.range M.moorePenroseInverse.toEuclideanLin :=
    ⟨M.toEuclideanLin x, by
      apply WithLp.ofLp_injective 2
      simp only [toLpLin_apply, mulVec_mulVec]⟩
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hx_mem ?_).symm
  rintro _ ⟨z, rfl⟩
  have hidem :
      (M.moorePenroseInverse * M).toEuclideanLin (M.moorePenroseInverse.toEuclideanLin z) =
        M.moorePenroseInverse.toEuclideanLin z := by
    apply WithLp.ofLp_injective 2
    simp only [toLpLin_apply, mulVec_mulVec, moorePenroseInverse_mul_self_mul]
  have hsymm : ((M.moorePenroseInverse * M).toEuclideanLin).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_moorePenroseInverse_mul M)
  calc ⟪x - (M.moorePenroseInverse * M).toEuclideanLin x,
          M.moorePenroseInverse.toEuclideanLin z⟫_𝕜
      = ⟪x - (M.moorePenroseInverse * M).toEuclideanLin x,
          (M.moorePenroseInverse * M).toEuclideanLin
            (M.moorePenroseInverse.toEuclideanLin z)⟫_𝕜 := by rw [hidem]
    _ = ⟪(M.moorePenroseInverse * M).toEuclideanLin
            (x - (M.moorePenroseInverse * M).toEuclideanLin x),
          M.moorePenroseInverse.toEuclideanLin z⟫_𝕜 := (hsymm _ _).symm
    _ = 0 := by
        have hzero :
            (M.moorePenroseInverse * M).toEuclideanLin
              (x - (M.moorePenroseInverse * M).toEuclideanLin x) = 0 := by
          rw [map_sub, sub_eq_zero]
          apply WithLp.ofLp_injective 2
          have hmul :
              (M.moorePenroseInverse * M) * (M.moorePenroseInverse * M) =
                M.moorePenroseInverse * M := by
            rw [← Matrix.mul_assoc, moorePenroseInverse_mul_self_mul]
          simp only [toLpLin_apply, mulVec_mulVec, hmul]
        rw [hzero, inner_zero_left]

private lemma finrank_range_moorePenroseInverse_toEuclideanLin_of_pos
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : Matrix n m 𝕜} (hM : 0 < Mᴴ.toEuclideanLin.minimalStretch) :
    Module.finrank 𝕜 (LinearMap.range M.moorePenroseInverse.toEuclideanLin) =
      Fintype.card n := by
  have hinj : Function.Injective M.moorePenroseInverse.toEuclideanLin := by
    intro x y hxy
    have hcomp : M.toEuclideanLin ∘ₗ M.moorePenroseInverse.toEuclideanLin = LinearMap.id := by
      rw [← toLpLin_mul_same 2, mul_moorePenroseInverse_eq_one_of_minimalStretch_pos hM,
        toLpLin_one]
    have h1 :=
      congrArg (fun f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n ↦ f x) hcomp
    have h2 :=
      congrArg (fun f : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n ↦ f y) hcomp
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, hxy, h2]
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace]

private lemma l2_opNorm_one_sub_mp_mul_mul_mp_mul
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A B : Matrix n m 𝕜}
    (hA : 0 < Aᴴ.toEuclideanLin.minimalStretch)
    (hB : 0 < Bᴴ.toEuclideanLin.minimalStretch) :
    ‖(1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A)‖ ≤
      (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by
  set U : Submodule 𝕜 (EuclideanSpace 𝕜 m) :=
    LinearMap.range A.moorePenroseInverse.toEuclideanLin
  set V : Submodule 𝕜 (EuclideanSpace 𝕜 m) :=
    LinearMap.range B.moorePenroseInverse.toEuclideanLin
  have hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 V :=
    (finrank_range_moorePenroseInverse_toEuclideanLin_of_pos hA).trans
      (finrank_range_moorePenroseInverse_toEuclideanLin_of_pos hB).symm
  have hproj_swap :
      ‖(1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A)‖ =
        ‖(1 - A.moorePenroseInverse * A) * (B.moorePenroseInverse * B)‖ := by
    have h1 :
        toEuclideanCLM (n := m) (𝕜 := 𝕜)
            ((1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A)) =
          Vᗮ.starProjection ∘L U.starProjection := by
      rw [map_mul, map_sub, map_one, toEuclideanCLM_moorePenroseInverse_mul_self B,
        toEuclideanCLM_moorePenroseInverse_mul_self A, ContinuousLinearMap.mul_def,
        Submodule.starProjection_orthogonal']
    have h2 :
        toEuclideanCLM (n := m) (𝕜 := 𝕜)
            ((1 - A.moorePenroseInverse * A) * (B.moorePenroseInverse * B)) =
          Uᗮ.starProjection ∘L V.starProjection := by
      rw [map_mul, map_sub, map_one, toEuclideanCLM_moorePenroseInverse_mul_self A,
        toEuclideanCLM_moorePenroseInverse_mul_self B, ContinuousLinearMap.mul_def,
        Submodule.starProjection_orthogonal']
    rw [cstar_norm_def, h1, cstar_norm_def, h2]
    simpa only [Submodule.directedProjectionGap_def] using
      Submodule.directedProjectionGap_comm_of_finrank_eq U V hdim
  have hBB : B.moorePenroseInverse * B = Bᴴ * B.moorePenroseInverseᴴ := by
    have hsymm : (B.moorePenroseInverse * B)ᴴ = B.moorePenroseInverse * B :=
      (isHermitian_moorePenroseInverse_mul B).eq
    rw [← hsymm, conjTranspose_mul]
  have hAA : (1 - A.moorePenroseInverse * A) * Aᴴ = 0 := by
    have hsymm : (A.moorePenroseInverse * A)ᴴ = A.moorePenroseInverse * A :=
      (isHermitian_moorePenroseInverse_mul A).eq
    rw [Matrix.sub_mul, Matrix.one_mul, ← hsymm, ← conjTranspose_mul, ← Matrix.mul_assoc,
      mul_moorePenroseInverse_mul_self, sub_self]
  have hfactor :
      (1 - A.moorePenroseInverse * A) * (B.moorePenroseInverse * B) =
        (1 - A.moorePenroseInverse * A) * (Bᴴ - Aᴴ) * B.moorePenroseInverseᴴ := by
    calc (1 - A.moorePenroseInverse * A) * (B.moorePenroseInverse * B)
        = (1 - A.moorePenroseInverse * A) * Bᴴ * B.moorePenroseInverseᴴ := by
            rw [hBB, Matrix.mul_assoc]
      _ = ((1 - A.moorePenroseInverse * A) * Bᴴ - (1 - A.moorePenroseInverse * A) * Aᴴ) *
            B.moorePenroseInverseᴴ := by rw [hAA, sub_zero]
      _ = (1 - A.moorePenroseInverse * A) * (Bᴴ - Aᴴ) * B.moorePenroseInverseᴴ := by
            rw [← Matrix.mul_sub]
  have hproj_le : ‖1 - A.moorePenroseInverse * A‖ ≤ 1 := by
    rw [cstar_norm_def, map_sub, map_one, toEuclideanCLM_moorePenroseInverse_mul_self A,
      ← Submodule.starProjection_orthogonal']
    exact Submodule.starProjection_norm_le Uᗮ
  rw [hproj_swap, hfactor]
  calc ‖(1 - A.moorePenroseInverse * A) * (Bᴴ - Aᴴ) * B.moorePenroseInverseᴴ‖
      ≤ ‖(1 - A.moorePenroseInverse * A) * (Bᴴ - Aᴴ)‖ * ‖B.moorePenroseInverseᴴ‖ :=
        l2_opNorm_mul _ _
    _ ≤ (‖1 - A.moorePenroseInverse * A‖ * ‖Bᴴ - Aᴴ‖) *
          ‖B.moorePenroseInverseᴴ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Bᴴ - Aᴴ‖) * ‖B.moorePenroseInverseᴴ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hproj_le (norm_nonneg _)) (norm_nonneg _)
    _ = ‖B - A‖ * ‖B.moorePenroseInverse‖ := by
        rw [one_mul, ← conjTranspose_sub, l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
    _ = (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by
        rw [l2_opNorm_moorePenroseInverse_eq_inv_minimalStretch hB, mul_comm]

/-- **Full-row-rank pseudoinverse Lipschitz (Wedin) bound**: if
`0 < Aᴴ.toEuclideanLin.minimalStretch` and `0 < Bᴴ.toEuclideanLin.minimalStretch`, then
`‖B.moorePenroseInverse - A.moorePenroseInverse‖` is at most
`2 * ℓ(Aᴴ)⁻¹ * ℓ(Bᴴ)⁻¹ * ‖B - A‖`. -/
theorem l2_opNorm_moorePenroseInverse_sub_le_of_minimalStretch_pos
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A B : Matrix n m 𝕜}
    (hA : 0 < Aᴴ.toEuclideanLin.minimalStretch)
    (hB : 0 < Bᴴ.toEuclideanLin.minimalStretch) :
    ‖B.moorePenroseInverse - A.moorePenroseInverse‖ ≤
      2 * (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
        (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by
  have hAA : A * A.moorePenroseInverse = 1 :=
    mul_moorePenroseInverse_eq_one_of_minimalStretch_pos hA
  have hdecomp :
      B.moorePenroseInverse - A.moorePenroseInverse =
        B.moorePenroseInverse * (A - B) * A.moorePenroseInverse -
          (1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A) *
            A.moorePenroseInverse := by
    have h1 :
        B.moorePenroseInverse * (A - B) * A.moorePenroseInverse =
          B.moorePenroseInverse - B.moorePenroseInverse * B * A.moorePenroseInverse := by
      rw [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc B.moorePenroseInverse A A.moorePenroseInverse, hAA, Matrix.mul_one]
    have h2 :
        (1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A) * A.moorePenroseInverse =
          A.moorePenroseInverse - B.moorePenroseInverse * B * A.moorePenroseInverse := by
      rw [Matrix.mul_assoc (1 - B.moorePenroseInverse * B) (A.moorePenroseInverse * A)
          A.moorePenroseInverse,
        moorePenroseInverse_mul_self_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [h1, h2]
    abel
  have hterm1 :
      ‖B.moorePenroseInverse * (A - B) * A.moorePenroseInverse‖ ≤
        (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
          (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by
    calc ‖B.moorePenroseInverse * (A - B) * A.moorePenroseInverse‖
        ≤ ‖B.moorePenroseInverse * (A - B)‖ * ‖A.moorePenroseInverse‖ := l2_opNorm_mul _ _
      _ ≤ (‖B.moorePenroseInverse‖ * ‖A - B‖) * ‖A.moorePenroseInverse‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
            (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by
          rw [l2_opNorm_moorePenroseInverse_eq_inv_minimalStretch hA,
            l2_opNorm_moorePenroseInverse_eq_inv_minimalStretch hB, norm_sub_rev]
          ring
  have hterm2 :
      ‖(1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A) *
          A.moorePenroseInverse‖ ≤
        (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
          (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by
    calc ‖(1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A) *
            A.moorePenroseInverse‖
        ≤ ‖(1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A)‖ *
            ‖A.moorePenroseInverse‖ := l2_opNorm_mul _ _
      _ ≤ ((Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖) *
            (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ := by
          rw [l2_opNorm_moorePenroseInverse_eq_inv_minimalStretch hA]
          exact mul_le_mul_of_nonneg_right (l2_opNorm_one_sub_mp_mul_mul_mp_mul hA hB)
            (inv_nonneg.mpr hA.le)
      _ = (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
            (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by ring
  rw [hdecomp]
  calc ‖B.moorePenroseInverse * (A - B) * A.moorePenroseInverse -
          (1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A) *
            A.moorePenroseInverse‖
      ≤ ‖B.moorePenroseInverse * (A - B) * A.moorePenroseInverse‖ +
          ‖(1 - B.moorePenroseInverse * B) * (A.moorePenroseInverse * A) *
            A.moorePenroseInverse‖ := norm_sub_le _ _
    _ ≤ (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
            (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ +
          (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
            (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := add_le_add hterm1 hterm2
    _ = 2 * (Aᴴ.toEuclideanLin.minimalStretch)⁻¹ *
          (Bᴴ.toEuclideanLin.minimalStretch)⁻¹ * ‖B - A‖ := by ring

end MoorePenroseBounds

/-! ### 4. Column-Augmentation Monotonicity and Left Invertible Scaling -/

section BlockAndScaling

open scoped Matrix.Norms.L2Operator

private lemma norm_sq_conjTranspose_fromCols_mulVec
    {𝕜 n m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n] [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix n m₁ 𝕜) (M₂ : Matrix n m₂ 𝕜) (q : n → 𝕜) :
    ‖WithLp.toLp 2 ((fromCols M₁ M₂)ᴴ *ᵥ q)‖ ^ 2 =
      ‖WithLp.toLp 2 (M₁ᴴ *ᵥ q)‖ ^ 2 + ‖WithLp.toLp 2 (M₂ᴴ *ᵥ q)‖ ^ 2 := by
  have hct : (fromCols M₁ M₂)ᴴ = fromRows M₁ᴴ M₂ᴴ := by
    ext (j | j) i <;> rfl
  rw [hct, fromRows_mulVec, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [Fintype.sum_sum_type]

/-- **Column-augmentation monotonicity (left)**: appending columns on the right cannot decrease
the row-action least singular value. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_le_fromCols_left
    {𝕜 n m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m₁] [Fintype m₂] (M₁ : Matrix n m₁ 𝕜) (M₂ : Matrix n m₂ 𝕜) :
    M₁ᴴ.toEuclideanLin.minimalStretch ≤
      (fromCols M₁ M₂)ᴴ.toEuclideanLin.minimalStretch := by
  by_cases hn : Nonempty n
  · refine (LinearMap.le_minimalStretch_iff (fromCols M₁ M₂)ᴴ.toEuclideanLin).mpr
      fun q ↦ ?_
    have hnorm :
        ‖M₁ᴴ.toEuclideanLin q‖ ≤ ‖(fromCols M₁ M₂)ᴴ.toEuclideanLin q‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      simpa only [toLpLin_apply] using
        (norm_sq_conjTranspose_fromCols_mulVec M₁ M₂ q.ofLp ▸
          le_add_of_nonneg_right (sq_nonneg ‖WithLp.toLp 2 (M₂ᴴ *ᵥ q.ofLp)‖))
    exact (M₁ᴴ.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply q).trans hnorm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [M₁ᴴ.toEuclideanLin.minimalStretch_of_subsingleton,
      (fromCols M₁ M₂)ᴴ.toEuclideanLin.minimalStretch_of_subsingleton]

/-- **Column-augmentation monotonicity (right)**: prepending columns on the left cannot decrease
the row-action least singular value. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_le_fromCols_right
    {𝕜 n m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m₁] [Fintype m₂] (M₁ : Matrix n m₁ 𝕜) (M₂ : Matrix n m₂ 𝕜) :
    M₂ᴴ.toEuclideanLin.minimalStretch ≤
      (fromCols M₁ M₂)ᴴ.toEuclideanLin.minimalStretch := by
  by_cases hn : Nonempty n
  · refine (LinearMap.le_minimalStretch_iff (fromCols M₁ M₂)ᴴ.toEuclideanLin).mpr
      fun q ↦ ?_
    have hnorm :
        ‖M₂ᴴ.toEuclideanLin q‖ ≤ ‖(fromCols M₁ M₂)ᴴ.toEuclideanLin q‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      simpa only [toLpLin_apply] using
        (norm_sq_conjTranspose_fromCols_mulVec M₁ M₂ q.ofLp ▸
          le_add_of_nonneg_left (sq_nonneg ‖WithLp.toLp 2 (M₁ᴴ *ᵥ q.ofLp)‖))
    exact (M₂ᴴ.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply q).trans hnorm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [M₂ᴴ.toEuclideanLin.minimalStretch_of_subsingleton,
      (fromCols M₁ M₂)ᴴ.toEuclideanLin.minimalStretch_of_subsingleton]

/-- **Left invertible scaling bound**: if `R : Matrix n n 𝕜` is a unit, then
`Mᴴ.toEuclideanLin.minimalStretch ≤ ‖R‖ * (R⁻¹ * M)ᴴ.toEuclideanLin.minimalStretch`. -/
theorem minimalStretch_toEuclideanLin_conjTranspose_le_l2_opNorm_mul_inv_mul
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    {R : Matrix n n 𝕜} (hR : IsUnit R) (M : Matrix n m 𝕜) :
    Mᴴ.toEuclideanLin.minimalStretch ≤
      ‖R‖ * (R⁻¹ * M)ᴴ.toEuclideanLin.minimalStretch := by
  by_cases hn : Nonempty n
  · obtain ⟨q, hq_mem, hq_eq⟩ :=
      (R⁻¹ * M)ᴴ.toEuclideanLin.exists_mem_sphere_norm_apply_eq_minimalStretch
    have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq_mem
    let p : EuclideanSpace 𝕜 n := (Rᴴ)⁻¹.toEuclideanLin q
    have hRh_det : IsUnit Rᴴ.det := by
      rw [det_conjTranspose]
      exact IsUnit.star ((isUnit_iff_isUnit_det R).mp hR)
    have hMp : Mᴴ.toEuclideanLin p = (R⁻¹ * M)ᴴ.toEuclideanLin q := by
      apply WithLp.ofLp_injective 2
      simp only [p, toLpLin_apply, mulVec_mulVec, conjTranspose_mul, conjTranspose_nonsing_inv]
    have hRp : Rᴴ.toEuclideanLin p = q := by
      apply WithLp.ofLp_injective 2
      simp only [p, toLpLin_apply, mulVec_mulVec, mul_nonsing_inv Rᴴ hRh_det, one_mulVec]
    have hp_norm : 1 ≤ ‖R‖ * ‖p‖ := by
      calc 1 = ‖q‖ := hq_norm.symm
        _ = ‖Rᴴ.toEuclideanLin p‖ := by rw [hRp]
        _ ≤ ‖Rᴴ‖ * ‖p‖ := by
            simpa only [toLpLin_apply] using Rᴴ.l2_opNorm_mulVec p
        _ = ‖R‖ * ‖p‖ := by rw [l2_opNorm_conjTranspose]
    have hlow :
        Mᴴ.toEuclideanLin.minimalStretch * ‖p‖ ≤
          (R⁻¹ * M)ᴴ.toEuclideanLin.minimalStretch :=
      calc Mᴴ.toEuclideanLin.minimalStretch * ‖p‖
          ≤ ‖Mᴴ.toEuclideanLin p‖ :=
            Mᴴ.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply p
        _ = ‖(R⁻¹ * M)ᴴ.toEuclideanLin q‖ := by rw [hMp]
        _ = (R⁻¹ * M)ᴴ.toEuclideanLin.minimalStretch := hq_eq
    calc Mᴴ.toEuclideanLin.minimalStretch
        = Mᴴ.toEuclideanLin.minimalStretch * 1 := (mul_one _).symm
      _ ≤ Mᴴ.toEuclideanLin.minimalStretch * (‖R‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_left hp_norm Mᴴ.toEuclideanLin.minimalStretch_nonneg
      _ = ‖R‖ * (Mᴴ.toEuclideanLin.minimalStretch * ‖p‖) := by ring
      _ ≤ ‖R‖ * (R⁻¹ * M)ᴴ.toEuclideanLin.minimalStretch :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg R)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [Mᴴ.toEuclideanLin.minimalStretch_of_subsingleton,
      (R⁻¹ * M)ᴴ.toEuclideanLin.minimalStretch_of_subsingleton, mul_zero]

end BlockAndScaling

/-! ### 5. Real-to-Complex Embedding Compatibility -/

section ComplexEmbedding

private lemma norm_sq_complex_eq_re_add_im {k : Type*} [Fintype k] (v : k → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖WithLp.toLp 2 (Complex.re ∘ v)‖ ^ 2 + ‖WithLp.toLp 2 (Complex.im ∘ v)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Embedding a real matrix `M : Matrix m n ℝ` into `Matrix m n ℂ` preserves the minimal stretch
of its Euclidean linear map. -/
@[simp]
theorem minimalStretch_toEuclideanLin_map_ofReal
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    (M.map Complex.ofRealHom).toEuclideanLin.minimalStretch =
      M.toEuclideanLin.minimalStretch := by
  by_cases hn : Nonempty n
  · set Mc : Matrix m n ℂ := M.map Complex.ofRealHom
    have hle1 : Mc.toEuclideanLin.minimalStretch ≤ M.toEuclideanLin.minimalStretch := by
      refine (LinearMap.le_minimalStretch_iff M.toEuclideanLin).mpr fun q ↦ ?_
      let qc : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ (q.ofLp i : ℂ)
      have hq_norm : ‖qc‖ = ‖q‖ := by
        refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
          (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
          simp [EuclideanSpace.norm_sq_eq, qc]
      have hMq_norm : ‖Mc.toEuclideanLin qc‖ = ‖M.toEuclideanLin q‖ := by
        have hvec : Mc *ᵥ qc.ofLp = fun j ↦ ((M *ᵥ q.ofLp) j : ℂ) := by
          ext j
          simp [Mc, qc, mulVec, dotProduct]
        simp only [toLpLin_apply, hvec]
        refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
          (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
          simp [EuclideanSpace.norm_sq_eq]
      have h := Mc.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply qc
      rwa [hq_norm, hMq_norm] at h
    have hle2 : M.toEuclideanLin.minimalStretch ≤ Mc.toEuclideanLin.minimalStretch := by
      refine (LinearMap.le_minimalStretch_iff Mc.toEuclideanLin).mpr fun qc ↦ ?_
      have hre_vec : Complex.re ∘ (Mc *ᵥ qc.ofLp) = M *ᵥ (Complex.re ∘ qc.ofLp) := by
        ext j
        simp [Mc, mulVec, dotProduct]
      have him_vec : Complex.im ∘ (Mc *ᵥ qc.ofLp) = M *ᵥ (Complex.im ∘ qc.ofLp) := by
        ext j
        simp [Mc, mulVec, dotProduct]
      have hsq1 :
          M.toEuclideanLin.minimalStretch ^ 2 * ‖WithLp.toLp 2 (Complex.re ∘ qc.ofLp)‖ ^ 2 ≤
            ‖WithLp.toLp 2 (M *ᵥ (Complex.re ∘ qc.ofLp))‖ ^ 2 := by
        rw [← mul_pow]
        simpa only [toLpLin_apply] using pow_le_pow_left₀
          (mul_nonneg M.toEuclideanLin.minimalStretch_nonneg (norm_nonneg _))
          (M.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply
            (WithLp.toLp 2 (Complex.re ∘ qc.ofLp))) 2
      have hsq2 :
          M.toEuclideanLin.minimalStretch ^ 2 * ‖WithLp.toLp 2 (Complex.im ∘ qc.ofLp)‖ ^ 2 ≤
            ‖WithLp.toLp 2 (M *ᵥ (Complex.im ∘ qc.ofLp))‖ ^ 2 := by
        rw [← mul_pow]
        simpa only [toLpLin_apply] using pow_le_pow_left₀
          (mul_nonneg M.toEuclideanLin.minimalStretch_nonneg (norm_nonneg _))
          (M.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply
            (WithLp.toLp 2 (Complex.im ∘ qc.ofLp))) 2
      have hsq :
          (M.toEuclideanLin.minimalStretch * ‖qc‖) ^ 2 ≤ ‖Mc.toEuclideanLin qc‖ ^ 2 := by
        simp only [toLpLin_apply]
        rw [mul_pow, ← WithLp.toLp_ofLp 2 qc, norm_sq_complex_eq_re_add_im qc.ofLp, mul_add,
          norm_sq_complex_eq_re_add_im (Mc *ᵥ qc.ofLp), hre_vec, him_vec]
        exact add_le_add hsq1 hsq2
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    exact le_antisymm hle1 hle2
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [(M.map Complex.ofRealHom).toEuclideanLin.minimalStretch_of_subsingleton,
      M.toEuclideanLin.minimalStretch_of_subsingleton]

/-- Embedding a real matrix `M : Matrix n m ℝ` into `Matrix n m ℂ` preserves its row-action
least singular value `(M.map Complex.ofRealHom)ᴴ.toEuclideanLin.minimalStretch`. -/
@[simp]
theorem minimalStretch_toEuclideanLin_conjTranspose_map_ofReal
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) :
    (M.map Complex.ofRealHom)ᴴ.toEuclideanLin.minimalStretch =
      Mᵀ.toEuclideanLin.minimalStretch := by
  have hct : (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
    ext j i
    simp [conjTranspose_apply]
  rw [hct, minimalStretch_toEuclideanLin_map_ofReal]

end ComplexEmbedding

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Singularity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` full-row-rank witness `M = diagonal ![2, 5]`, with minimal stretch `2`,
positive definite `M * Mᴴ`, and full rank `M.rank = 2`. -/
theorem exists_minimalStretch_toEuclideanLin_conjTranspose_pos_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      0 < Mᴴ.toEuclideanLin.minimalStretch ∧ Mᴴ.toEuclideanLin.minimalStretch = 2 ∧
        (M * Mᴴ).PosDef ∧ M.rank = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
  have hge : 2 ≤ Mᴴ.toEuclideanLin.minimalStretch := by
    refine (LinearMap.le_minimalStretch_iff Mᴴ.toEuclideanLin).mpr fun q ↦ ?_
    have hsq : (2 * ‖q‖) ^ 2 ≤ ‖Mᴴ.toEuclideanLin q‖ ^ 2 := by
      simp only [toLpLin_apply]
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [M, mulVec, dotProduct, Fin.sum_univ_two, mul_pow, sq_abs]
      nlinarith [sq_nonneg (q.ofLp 0), sq_nonneg (q.ofLp 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hle : Mᴴ.toEuclideanLin.minimalStretch ≤ 2 := by
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    have hq := Mᴴ.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply q
    have hnorm1 : ‖q‖ = 1 := by
      refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
        simp [q, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hnorm2 : ‖Mᴴ.toEuclideanLin q‖ = 2 := by
      simp only [toLpLin_apply]
      refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
        simp [M, q, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVec, dotProduct]
    rwa [hnorm1, mul_one, hnorm2] at hq
  have heq : Mᴴ.toEuclideanLin.minimalStretch = 2 := le_antisymm hle hge
  have hpos : 0 < Mᴴ.toEuclideanLin.minimalStretch := by rw [heq]; norm_num
  exact ⟨M, hpos, heq,
    (minimalStretch_toEuclideanLin_conjTranspose_pos_iff_posDef M).mp hpos,
    by simpa only [Fintype.card_fin] using
      (minimalStretch_toEuclideanLin_conjTranspose_pos_iff_rank_eq_card M).mp hpos⟩

/-- Concrete `Fin 2` nonzero rank-deficient witness `M = Matrix.of ![![1, 2], ![2, 4]]`, with
`M ≠ 0`, minimal stretch `0`, `¬ (M * Mᴴ).PosDef`, and `M.rank < 2`. -/
theorem exists_minimalStretch_toEuclideanLin_conjTranspose_zero_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M ≠ 0 ∧ Mᴴ.toEuclideanLin.minimalStretch = 0 ∧
        ¬ (M * Mᴴ).PosDef ∧ M.rank < 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 4]]
  have hne : M ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    simp [M] at h00
  have hzero : Mᴴ.toEuclideanLin.minimalStretch = 0 := by
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 1]
    have hq := Mᴴ.toEuclideanLin.minimalStretch_mul_norm_le_norm_apply q
    have hker : Mᴴ *ᵥ q.ofLp = 0 := by
      ext i
      fin_cases i <;> simp [M, q, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hnorm_pos : 0 < ‖q‖ := by
      rw [norm_pos_iff]
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [q] at h00
    simp only [toLpLin_apply, hker, WithLp.toLp_zero, norm_zero] at hq
    exact le_antisymm (nonpos_of_mul_nonpos_left hq hnorm_pos)
      Mᴴ.toEuclideanLin.minimalStretch_nonneg
  refine ⟨M, hne, hzero, ?_, ?_⟩
  · rw [← minimalStretch_toEuclideanLin_conjTranspose_pos_iff_posDef, hzero]
    exact lt_irrefl 0
  · simpa only [Fintype.card_fin] using
      (minimalStretch_toEuclideanLin_conjTranspose_eq_zero_iff_rank_lt M).mp hzero

end Witnesses

end Matrix
