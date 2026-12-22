module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Conditioning, Weyl Extremal Bounds, and Hessian Condition Numbers

This module develops spectral conditioning calculus for Hermitian and positive semidefinite
matrices over `[RCLike 𝕜]` and `ℝ` using canonical `Matrix.IsHermitian.minEigenvalue`,
`Matrix.IsHermitian.maxEigenvalue`, `CFC.sqrt`, and `Matrix.l2CondNumber`, verified under
standard Lean axioms:

1. **Scaling, identity shifts, rank deficiency, and squaring**:
   - `Matrix.IsHermitian.maxEigenvalue_smul_of_nonneg` and
     `Matrix.IsHermitian.minEigenvalue_smul_of_nonneg`: nonnegative scalar multiplication scales
     both extreme eigenvalues by `c`.
   - `Matrix.IsHermitian.maxEigenvalue_one_add` and `Matrix.IsHermitian.minEigenvalue_one_add`:
     adding the identity matrix shifts both extreme eigenvalues by `1`.
   - `Matrix.PosSemidef.minEigenvalue_eq_zero_of_rank_lt` and
     `Matrix.PosSemidef.minEigenvalue_eq_zero_of_not_injective`: rank deficiency or
     non-injectivity of `A.mulVec` forces `minEigenvalue = 0` for positive semidefinite `A`.
   - `Matrix.PosSemidef.maxEigenvalue_pow_two` and `Matrix.PosSemidef.minEigenvalue_pow_two`:
     squaring a real positive semidefinite matrix squares both extreme eigenvalues.
2. **Reindexing invariance**:
   - `Matrix.IsHermitian.eigenvalues₀_submatrix`, `Matrix.IsHermitian.maxEigenvalue_reindex`,
     `Matrix.IsHermitian.minEigenvalue_reindex`, and `Matrix.PosDef.l2CondNumber_reindex`:
     invariance of sorted eigenvalues, extreme eigenvalues, and Euclidean condition number under
     index equivalences.
3. **Weyl's additive eigenvalue inequalities**:
   - `Matrix.IsHermitian.eigenvalues₀_add_le_add_maxEigenvalue` and
     `Matrix.IsHermitian.minEigenvalue_add_eigenvalues₀_le_add`: indexwise Weyl shifts.
   - `Matrix.IsHermitian.maxEigenvalue_add_ge_max` and
     `Matrix.IsHermitian.minEigenvalue_add_le_min`: two-branch extremal Weyl bounds for sums of
     Hermitian matrices.
4. **Wang–Zhang product eigenvalue bounds**:
   - `Matrix.PosSemidef.maxEigenvalue_sqrt_sandwich_comm`,
     `Matrix.PosSemidef.maxEigenvalue_sqrt_mul_mul_sqrt_le`, and
     `Matrix.PosSemidef.le_maxEigenvalue_sqrt_mul_mul_sqrt`: commutativity and upper/lower
     bounds on the largest eigenvalue of `CFC.sqrt A₁ * A₂ * CFC.sqrt A₁`.
5. **Rectangular congruence spectral identity and bounds**:
   - `Matrix.PosSemidef.maxEigenvalue_conjTranspose_mul_mul_eq`,
     `Matrix.PosSemidef.maxEigenvalue_conjTranspose_mul_mul_le`, and
     `Matrix.PosSemidef.maxEigenvalue_conjTranspose_mul_mul_ge`: identification of
     `λ_max(Uᴴ K U)` with `λ_max(CFC.sqrt (U Uᴴ) * K * CFC.sqrt (U Uᴴ))` and its
     multiplicative eigenvalue bounds.
6. **Hessian spectral condition-number bounds**:
   - `Matrix.PosSemidef.l2CondNumber_one_add_of_minEigenvalue_eq_zero`: exact identity
     `κ₂(1 + M) = 1 + λ_max(M)` for singular positive semidefinite `M`.
   - `Matrix.PosDef.l2CondNumber_inv_add_conjTranspose_mul_mul_le`,
     `Matrix.PosDef.l2CondNumber_inv_add_conjTranspose_mul_mul_ge_general`, and
     `Matrix.PosDef.l2CondNumber_inv_add_conjTranspose_mul_mul_ge`: upper and lower bounds on
     `κ₂(B⁻¹ + Hᴴ R⁻¹ H)` in terms of `κ₂(B)` and extreme eigenvalues of `B` and `Hᴴ R⁻¹ H`.

## References

* Shaerdan Shataer, Amos S. Lawless, Nancy K. Nichols, *The Conditioning of Hybrid Variational
  Data Assimilation*, arXiv:2306.11869 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Scaling, Identity Shifts, Rank Deficiency, and Squaring -/

section ScalingAndShifts

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [Nonempty ι] in
private lemma eigenvalues₀_smul_of_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (k : Fin (Fintype.card ι)) :
    (hA.smul (RCLike.conj_ofReal (K := 𝕜) c)).eigenvalues₀ k = c * hA.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : ∀ j, ((c : 𝕜) • A).toEuclideanLin (b j) =
      ((c * hA.eigenvalues₀ j : ℝ) : 𝕜) • b j := fun j ↦ by
    have hbj := hT.apply_eigenvectorBasis finrank_euclideanSpace j
    rw [map_smul, LinearMap.smul_apply, hbj, smul_smul, ← RCLike.ofReal_mul]
    simp only [Matrix.IsHermitian.eigenvalues₀]
    rfl
  have hanti : Antitone (fun j ↦ c * hA.eigenvalues₀ j) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.smul (RCLike.conj_ofReal (K := 𝕜) c)))
    finrank_euclideanSpace b.toBasis hanti heig) k

/-- Scaling a Hermitian matrix by a nonnegative real scalar `c` scales `maxEigenvalue` by `c`. -/
theorem IsHermitian.maxEigenvalue_smul_of_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    (hA.smul (RCLike.conj_ofReal (K := 𝕜) c)).maxEigenvalue = c * hA.maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def,
    eigenvalues₀_smul_of_nonneg hA hc]

/-- Scaling a Hermitian matrix by a nonnegative real scalar `c` scales `minEigenvalue` by `c`. -/
theorem IsHermitian.minEigenvalue_smul_of_nonneg {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    (hA.smul (RCLike.conj_ofReal (K := 𝕜) c)).minEigenvalue = c * hA.minEigenvalue := by
  rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last, eigenvalues₀_smul_of_nonneg hA hc]

omit [Nonempty ι] in
private lemma eigenvalues₀_one_add {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    (isHermitian_one.add hA).eigenvalues₀ k = 1 + hA.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : ∀ j, (1 + A).toEuclideanLin (b j) =
      ((1 + hA.eigenvalues₀ j : ℝ) : 𝕜) • b j := fun j ↦ by
    have hbj := hT.apply_eigenvectorBasis finrank_euclideanSpace j
    have h1 : (1 : Matrix ι ι 𝕜).toEuclideanLin (b j) = b j := by simp [toEuclideanLin]
    rw [map_add, LinearMap.add_apply, h1, hbj]
    nth_rewrite 1 [← one_smul 𝕜 (b j)]
    rw [← add_smul]
    push_cast
    simp only [Matrix.IsHermitian.eigenvalues₀]
  have hanti : Antitone (fun j ↦ 1 + hA.eigenvalues₀ j) :=
    fun _ _ hij ↦ add_le_add_right (hA.eigenvalues₀_antitone hij) 1
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_one.add hA))
    finrank_euclideanSpace b.toBasis hanti heig) k

/-- Adding the identity matrix on the left shifts `maxEigenvalue` by `1`. -/
theorem IsHermitian.maxEigenvalue_one_add {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (isHermitian_one.add hA).maxEigenvalue = 1 + hA.maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def, eigenvalues₀_one_add hA]

/-- Adding the identity matrix on the left shifts `minEigenvalue` by `1`. -/
theorem IsHermitian.minEigenvalue_one_add {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (isHermitian_one.add hA).minEigenvalue = 1 + hA.minEigenvalue := by
  rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last, eigenvalues₀_one_add hA]

/-- A rank-deficient positive semidefinite matrix has `minEigenvalue = 0`. -/
theorem PosSemidef.minEigenvalue_eq_zero_of_rank_lt {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hrank : A.rank < Fintype.card ι) :
    hA.isHermitian.minEigenvalue = 0 := by
  rw [hA.isHermitian.minEigenvalue_eq_eigenvalues₀_last]
  exact hA.eigenvalues₀_eq_zero_of_rank_le (Nat.le_pred_of_lt hrank) _ le_rfl

/-- A positive semidefinite matrix whose `mulVec` map is not injective has `minEigenvalue = 0`. -/
theorem PosSemidef.minEigenvalue_eq_zero_of_not_injective {A : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hinj : ¬ Function.Injective A.mulVec) :
    hA.isHermitian.minEigenvalue = 0 := by
  have hne : A.rank ≠ Fintype.card ι :=
    mt (Matrix.rank_eq_card_iff_mulVec_injective A).mp hinj
  exact hA.minEigenvalue_eq_zero_of_rank_lt (lt_of_le_of_ne A.rank_le_card_width hne)

omit [Nonempty ι] in
private lemma eigenvalues₀_pow_two {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (k : Fin (Fintype.card ι)) :
    (hA.pow 2).isHermitian.eigenvalues₀ k = hA.isHermitian.eigenvalues₀ k ^ 2 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : ∀ j, (A ^ 2).toEuclideanLin (b j) =
      (hA.isHermitian.eigenvalues₀ j ^ 2) • b j := fun j ↦ by
    have hbj := hT.apply_eigenvectorBasis finrank_euclideanSpace j
    have hmul : (A ^ 2).toEuclideanLin (b j) = A.toEuclideanLin (A.toEuclideanLin (b j)) := by
      apply WithLp.ofLp_injective 2
      simp only [pow_two, toLpLin_apply, mulVec_mulVec]
    rw [hmul, hbj, map_smul, hbj, smul_smul, ← pow_two]
    simp only [Matrix.IsHermitian.eigenvalues₀]
    rfl
  have hanti : Antitone (fun j ↦ hA.isHermitian.eigenvalues₀ j ^ 2) := fun i j hij ↦
    (sq_le_sq₀ (hA.eigenvalues₀_nonneg j) (hA.eigenvalues₀_nonneg i)).mpr
      (hA.isHermitian.eigenvalues₀_antitone hij)
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.pow 2).isHermitian)
    finrank_euclideanSpace b.toBasis hanti heig) k

/-- Squaring a real positive semidefinite matrix squares `maxEigenvalue`. -/
theorem PosSemidef.maxEigenvalue_pow_two {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (hA.pow 2).isHermitian.maxEigenvalue = hA.isHermitian.maxEigenvalue ^ 2 := by
  rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def, eigenvalues₀_pow_two hA]

/-- Squaring a real positive semidefinite matrix squares `minEigenvalue`. -/
theorem PosSemidef.minEigenvalue_pow_two {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (hA.pow 2).isHermitian.minEigenvalue = hA.isHermitian.minEigenvalue ^ 2 := by
  rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last, eigenvalues₀_pow_two hA]

end ScalingAndShifts

/-! ### Reindexing Invariance -/

section ReindexingInvariance

/-- Reindexing a Hermitian matrix by an equivalence `e : ι ≃ κ` preserves its sorted eigenvalues
`eigenvalues₀` up to `Fin.cast (Fintype.card_congr e.symm)`. -/
theorem IsHermitian.eigenvalues₀_submatrix {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (k : Fin (Fintype.card κ)) :
    (hA.submatrix e.symm).eigenvalues₀ k =
      hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e.symm) k) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let U : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e
  let w : OrthonormalBasis (Fin (Fintype.card κ)) 𝕜 (EuclideanSpace 𝕜 κ) :=
    (OrthonormalBasis.ofRepr (U.symm.trans b.repr)).reindex (finCongr (Fintype.card_congr e))
  have hconj : ∀ x : EuclideanSpace 𝕜 ι,
      (A.submatrix e.symm e.symm).toEuclideanLin (U x) = U (A.toEuclideanLin x) := by
    intro x
    apply WithLp.ofLp_injective 2
    ext j
    simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, U,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    exact e.symm.sum_comp (fun i ↦ A (e.symm j) i * x i)
  have heig : ∀ j : Fin (Fintype.card κ),
      (A.submatrix e.symm e.symm).toEuclideanLin (w j) =
        ((hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e.symm) j) : ℝ) : 𝕜) • w j := by
    intro j
    have hwj : w j = U (b (Fin.cast (Fintype.card_congr e.symm) j)) := by
      dsimp [w]
      rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_ofRepr]
      apply (U.symm.trans b.repr).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      change EuclideanSpace.single ((finCongr (Fintype.card_congr e)).symm j) 1 =
        b.repr (U.symm (U (b (Fin.cast (Fintype.card_congr e.symm) j))))
      rw [U.symm_apply_apply, b.repr_self]
      rfl
    rw [hwj, hconj, hT.apply_eigenvectorBasis finrank_euclideanSpace, map_smul, ← hwj]
    simp only [Matrix.IsHermitian.eigenvalues₀]
  have hanti : Antitone (fun j : Fin (Fintype.card κ) ↦
      hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e.symm) j)) :=
    fun _ _ hij ↦ hA.eigenvalues₀_antitone hij
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hA.submatrix e.symm))
    finrank_euclideanSpace w.toBasis hanti heig) k

/-- Reindexing a Hermitian matrix by an equivalence `e : ι ≃ κ` preserves `maxEigenvalue`. -/
theorem IsHermitian.maxEigenvalue_reindex {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (hA.submatrix e.symm).maxEigenvalue = hA.maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def, hA.eigenvalues₀_submatrix e]
  exact congrArg hA.eigenvalues₀ (Fin.ext rfl)

/-- Reindexing a Hermitian matrix by an equivalence `e : ι ≃ κ` preserves `minEigenvalue`. -/
theorem IsHermitian.minEigenvalue_reindex {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (hA.submatrix e.symm).minEigenvalue = hA.minEigenvalue := by
  rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last, hA.eigenvalues₀_submatrix e]
  refine congrArg hA.eigenvalues₀ (Fin.ext ?_)
  simp only [Fin.val_cast, Fintype.card_congr e.symm]

/-- Reindexing a positive definite matrix by an equivalence `e : ι ≃ κ` preserves its Euclidean
spectral condition number `l2CondNumber`. -/
theorem PosDef.l2CondNumber_reindex {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (A.reindex e e).l2CondNumber = A.l2CondNumber := by
  have hAe : (A.reindex e e).PosDef := hA.submatrix e.symm.injective
  have hmax : hAe.isHermitian.maxEigenvalue = hA.isHermitian.maxEigenvalue :=
    hA.isHermitian.maxEigenvalue_reindex e
  have hmin : hAe.isHermitian.minEigenvalue = hA.isHermitian.minEigenvalue :=
    hA.isHermitian.minEigenvalue_reindex e
  rw [hAe.l2CondNumber_eq_div_eigenvalues, hA.l2CondNumber_eq_div_eigenvalues, hmax, hmin]

end ReindexingInvariance

/-! ### Weyl's Additive Eigenvalue Inequalities -/

section WeylBounds

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Indexwise upper Weyl bound: `λ_k(A₁ + A₂) ≤ λ_k(A₁) + λ_max(A₂)`. -/
theorem IsHermitian.eigenvalues₀_add_le_add_maxEigenvalue {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (k : Fin (Fintype.card ι)) :
    (hA₁.add hA₂).eigenvalues₀ k ≤ hA₁.eigenvalues₀ k + hA₂.maxEigenvalue := by
  rw [hA₂.maxEigenvalue_def]
  exact hA₁.eigenvalues₀_add_le hA₂ (by simp)

/-- Indexwise lower Weyl bound: `λ_min(A₁) + λ_k(A₂) ≤ λ_k(A₁ + A₂)`. -/
theorem IsHermitian.minEigenvalue_add_eigenvalues₀_le_add {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (k : Fin (Fintype.card ι)) :
    hA₁.minEigenvalue + hA₂.eigenvalues₀ k ≤ (hA₁.add hA₂).eigenvalues₀ k := by
  rw [hA₁.minEigenvalue_eq_eigenvalues₀_last]
  refine hA₁.le_eigenvalues₀_add hA₂ ?_
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  dsimp
  omega

/-- Two-branch lower Weyl bound for `maxEigenvalue` of a Hermitian sum. -/
theorem IsHermitian.maxEigenvalue_add_ge_max {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    max (hA₁.maxEigenvalue + hA₂.minEigenvalue) (hA₁.minEigenvalue + hA₂.maxEigenvalue) ≤
      (hA₁.add hA₂).maxEigenvalue := by
  refine max_le ?_ ?_
  · have h := hA₂.minEigenvalue_add_eigenvalues₀_le_add hA₁ ⟨0, Fintype.card_pos⟩
    have hcongr : (hA₂.add hA₁).maxEigenvalue = (hA₁.add hA₂).maxEigenvalue := by
      simp only [add_comm]
    rw [← hA₁.maxEigenvalue_def, ← (hA₂.add hA₁).maxEigenvalue_def, hcongr, add_comm] at h
    exact h
  · simpa only [← hA₂.maxEigenvalue_def, ← (hA₁.add hA₂).maxEigenvalue_def] using
      hA₁.minEigenvalue_add_eigenvalues₀_le_add hA₂ ⟨0, Fintype.card_pos⟩

/-- Two-branch upper Weyl bound for `minEigenvalue` of a Hermitian sum. -/
theorem IsHermitian.minEigenvalue_add_le_min {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    (hA₁.add hA₂).minEigenvalue ≤
      min (hA₁.minEigenvalue + hA₂.maxEigenvalue) (hA₁.maxEigenvalue + hA₂.minEigenvalue) := by
  refine le_min ?_ ?_
  · rw [(hA₁.add hA₂).minEigenvalue_eq_eigenvalues₀_last, hA₁.minEigenvalue_eq_eigenvalues₀_last]
    exact hA₁.eigenvalues₀_add_le_add_maxEigenvalue hA₂ _
  · have hcongr : (hA₁.add hA₂).minEigenvalue = (hA₂.add hA₁).minEigenvalue :=
      IsHermitian.minEigenvalue_congr (add_comm A₁ A₂) _ _
    rw [hcongr, (hA₂.add hA₁).minEigenvalue_eq_eigenvalues₀_last,
      hA₂.minEigenvalue_eq_eigenvalues₀_last]
    exact (hA₂.eigenvalues₀_add_le_add_maxEigenvalue hA₁ _).trans_eq (add_comm _ _)

end WeylBounds

/-! ### Wang–Zhang Product Eigenvalue Bounds -/

section WangZhangProduct

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [Nonempty ι] in
private lemma charpoly_mul_eq_sqrt_mul_mul_sqrt {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    (A * B).charpoly = (CFC.sqrt A * B * CFC.sqrt A).charpoly := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  calc
    (A * B).charpoly = ((CFC.sqrt A * CFC.sqrt A) * B).charpoly := by rw [hsq]
    _ = (CFC.sqrt A * (CFC.sqrt A * B)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((CFC.sqrt A * B) * CFC.sqrt A).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (CFC.sqrt A * B * CFC.sqrt A).charpoly := by rw [Matrix.mul_assoc]

/-- Commutativity of the largest eigenvalue of the symmetric sandwich
`CFC.sqrt A₁ * A₂ * CFC.sqrt A₁` for positive semidefinite matrices `A₁` and `A₂`. -/
theorem PosSemidef.maxEigenvalue_sqrt_sandwich_comm {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt A₁ hA₂.isHermitian).maxEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt A₂ hA₁.isHermitian).maxEigenvalue := by
  have hchar :
      (CFC.sqrt A₁ * A₂ * CFC.sqrt A₁).charpoly = (CFC.sqrt A₂ * A₁ * CFC.sqrt A₂).charpoly := by
    rw [← charpoly_mul_eq_sqrt_mul_mul_sqrt hA₁, Matrix.charpoly_mul_comm A₁ A₂,
      charpoly_mul_eq_sqrt_mul_mul_sqrt hA₂]
  have heig :
      (isHermitian_sqrt_mul_mul_sqrt A₁ hA₂.isHermitian).eigenvalues =
        (isHermitian_sqrt_mul_mul_sqrt A₂ hA₁.isHermitian).eigenvalues :=
    (IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr hchar
  rw [IsHermitian.maxEigenvalue_eq_sSup_range, IsHermitian.maxEigenvalue_eq_sSup_range, heig]

/-- Upper bound on the largest eigenvalue of `CFC.sqrt A₁ * A₂ * CFC.sqrt A₁`:
`λ_max(CFC.sqrt A₁ * A₂ * CFC.sqrt A₁) ≤ λ_max(A₁) * λ_max(A₂)`. -/
theorem PosSemidef.maxEigenvalue_sqrt_mul_mul_sqrt_le {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) :
    (isHermitian_sqrt_mul_mul_sqrt A₁ hA₂.isHermitian).maxEigenvalue ≤
      hA₁.isHermitian.maxEigenvalue * hA₂.isHermitian.maxEigenvalue := by
  refine IsHermitian.maxEigenvalue_le_of_forall_re_inner_le _ fun x ↦ ?_
  set y : EuclideanSpace 𝕜 ι := toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A₁) x
  have hy_norm : ‖y‖ ^ 2 = RCLike.re ⟪x, A₁.toEuclideanLin x⟫_𝕜 := by
    have h1 := congrArg (RCLike.re (K := 𝕜))
      (Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A₁ (1 : Matrix ι ι 𝕜) x)
    have hsq : CFC.sqrt A₁ * (1 : Matrix ι ι 𝕜) * CFC.sqrt A₁ = A₁ := by
      rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A₁ hA₁.nonneg]
    rw [hsq, Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq] at h1
    exact h1
  have hA₂_nn : 0 ≤ hA₂.isHermitian.maxEigenvalue :=
    (hA₂.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA₂).trans
      hA₂.isHermitian.minEigenvalue_le_maxEigenvalue
  calc
    RCLike.re ⟪x, (CFC.sqrt A₁ * A₂ * CFC.sqrt A₁).toEuclideanLin x⟫_𝕜
        = RCLike.re ⟪y, A₂.toEuclideanLin y⟫_𝕜 := by
          rw [← Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin A₁ A₂ x]
    _ ≤ hA₂.isHermitian.maxEigenvalue * ‖y‖ ^ 2 :=
          hA₂.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq y
    _ = hA₂.isHermitian.maxEigenvalue * RCLike.re ⟪x, A₁.toEuclideanLin x⟫_𝕜 := by
          rw [hy_norm]
    _ ≤ hA₂.isHermitian.maxEigenvalue * (hA₁.isHermitian.maxEigenvalue * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hA₁.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x) hA₂_nn
    _ = hA₁.isHermitian.maxEigenvalue * hA₂.isHermitian.maxEigenvalue * ‖x‖ ^ 2 := by
          ring

/-- Lower bound on the largest eigenvalue of `CFC.sqrt A₁ * A₂ * CFC.sqrt A₁`:
`max (λ_max(A₁) * λ_min(A₂)) (λ_min(A₁) * λ_max(A₂)) ≤ λ_max(CFC.sqrt A₁ * A₂ * CFC.sqrt A₁)`. -/
theorem PosSemidef.le_maxEigenvalue_sqrt_mul_mul_sqrt {A₁ A₂ : Matrix ι ι 𝕜}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) :
    max (hA₁.isHermitian.maxEigenvalue * hA₂.isHermitian.minEigenvalue)
        (hA₁.isHermitian.minEigenvalue * hA₂.isHermitian.maxEigenvalue) ≤
      (isHermitian_sqrt_mul_mul_sqrt A₁ hA₂.isHermitian).maxEigenvalue := by
  have hsingle : ∀ {P Q : Matrix ι ι 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef),
      hP.isHermitian.maxEigenvalue * hQ.isHermitian.minEigenvalue ≤
        (isHermitian_sqrt_mul_mul_sqrt P hQ.isHermitian).maxEigenvalue := by
    intro P Q hP hQ
    obtain ⟨i, hi⟩ := hP.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    set v : EuclideanSpace 𝕜 ι := hP.isHermitian.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hP.isHermitian.eigenvectorBasis.norm_eq_one i
    have hv_eig : P.toEuclideanLin v = (hP.isHermitian.maxEigenvalue : 𝕜) • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), v,
        hi] using hP.isHermitian.mulVec_eigenvectorBasis i
    set y : EuclideanSpace 𝕜 ι := toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt P) v
    have hy_norm : ‖y‖ ^ 2 = hP.isHermitian.maxEigenvalue := by
      have h1 := congrArg (RCLike.re (K := 𝕜))
        (Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin P (1 : Matrix ι ι 𝕜) v)
      have hsq : CFC.sqrt P * (1 : Matrix ι ι 𝕜) * CFC.sqrt P = P := by
        rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self P hP.nonneg]
      rw [hsq, Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq, hv_eig,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at h1
      simpa [y, Matrix.toEuclideanCLM_apply] using h1
    calc
      hP.isHermitian.maxEigenvalue * hQ.isHermitian.minEigenvalue
          = hQ.isHermitian.minEigenvalue * ‖y‖ ^ 2 := by rw [hy_norm, mul_comm]
      _ ≤ RCLike.re ⟪y, Q.toEuclideanLin y⟫_𝕜 :=
            hQ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner y
      _ = RCLike.re ⟪v, (CFC.sqrt P * Q * CFC.sqrt P).toEuclideanLin v⟫_𝕜 := by
            rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin P Q v]
      _ ≤ (isHermitian_sqrt_mul_mul_sqrt P hQ.isHermitian).maxEigenvalue * ‖v‖ ^ 2 :=
            (isHermitian_sqrt_mul_mul_sqrt P hQ.isHermitian).re_inner_le_maxEigenvalue_mul_norm_sq v
      _ = (isHermitian_sqrt_mul_mul_sqrt P hQ.isHermitian).maxEigenvalue := by
            rw [hv_norm, one_pow, mul_one]
  refine max_le (hsingle hA₁ hA₂) ?_
  rw [hA₁.maxEigenvalue_sqrt_sandwich_comm hA₂, mul_comm]
  exact hsingle hA₂ hA₁

end WangZhangProduct

/-! ### Rectangular Congruence Spectral Identity and Bounds -/

section RectangularCongruence

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- Largest eigenvalue of a rectangular congruence `Uᴴ K U` equals the largest eigenvalue of
`CFC.sqrt (U Uᴴ) * K * CFC.sqrt (U Uᴴ)`. -/
theorem PosSemidef.maxEigenvalue_conjTranspose_mul_mul_eq {K : Matrix ι ι 𝕜} (hK : K.PosSemidef)
    (U : Matrix ι κ 𝕜) :
    (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue =
      (isHermitian_sqrt_mul_mul_sqrt (U * Uᴴ) hK.isHermitian).maxEigenvalue := by
  set M : Matrix ι κ 𝕜 := CFC.sqrt K * U
  have hS_herm : (CFC.sqrt K).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian
  have hM_left : Mᴴ * M = Uᴴ * K * U := by
    calc Mᴴ * M
        = Uᴴ * (CFC.sqrt K)ᴴ * (CFC.sqrt K * U) := by simp [M, Matrix.mul_assoc]
      _ = Uᴴ * (CFC.sqrt K * CFC.sqrt K) * U := by
          rw [hS_herm.eq]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * K * U := by rw [CFC.sqrt_mul_sqrt_self K hK.nonneg]
  have hM_right : M * Mᴴ = CFC.sqrt K * (U * Uᴴ) * CFC.sqrt K := by
    calc M * Mᴴ
        = CFC.sqrt K * U * (Uᴴ * (CFC.sqrt K)ᴴ) := by simp [M]
      _ = CFC.sqrt K * (U * Uᴴ) * CFC.sqrt K := by
          rw [hS_herm.eq]; simp only [Matrix.mul_assoc]
  have hnorm_eq : ‖Mᴴ * M‖ = ‖M * Mᴴ‖ := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self M]
    have h2 : ‖M * Mᴴ‖ = ‖Mᴴ‖ * ‖Mᴴ‖ := by
      simpa using Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [h2, Matrix.l2_opNorm_conjTranspose]
  have hL : (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue = ‖Mᴴ * M‖ := by
    rw [hM_left, (hK.conjTranspose_mul_mul_same U).l2_opNorm_eq_maxEigenvalue]
  have hU_psd : (CFC.sqrt K * (U * Uᴴ) * CFC.sqrt K).PosSemidef := by
    simpa only [hS_herm.eq] using
      (Matrix.posSemidef_self_mul_conjTranspose U).mul_mul_conjTranspose_same (CFC.sqrt K)
  have hR :
      (isHermitian_sqrt_mul_mul_sqrt (U * Uᴴ) hK.isHermitian).maxEigenvalue = ‖M * Mᴴ‖ := by
    rw [(Matrix.posSemidef_self_mul_conjTranspose U).maxEigenvalue_sqrt_sandwich_comm hK,
      ← hU_psd.l2_opNorm_eq_maxEigenvalue, ← hM_right]
  rw [hL, hR, hnorm_eq]

/-- Upper bound on the largest eigenvalue of a rectangular congruence `Uᴴ K U`:
`λ_max(Uᴴ K U) ≤ λ_max(U Uᴴ) * λ_max(K)`. -/
theorem PosSemidef.maxEigenvalue_conjTranspose_mul_mul_le {K : Matrix ι ι 𝕜} (hK : K.PosSemidef)
    (U : Matrix ι κ 𝕜) :
    (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue ≤
      (Matrix.posSemidef_self_mul_conjTranspose U).isHermitian.maxEigenvalue *
        hK.isHermitian.maxEigenvalue := by
  rw [PosSemidef.maxEigenvalue_conjTranspose_mul_mul_eq hK U]
  exact (Matrix.posSemidef_self_mul_conjTranspose U).maxEigenvalue_sqrt_mul_mul_sqrt_le hK

/-- Lower bound on the largest eigenvalue of a rectangular congruence `Uᴴ K U`:
`max (λ_max(U Uᴴ) * λ_min(K)) (λ_min(U Uᴴ) * λ_max(K)) ≤ λ_max(Uᴴ K U)`. -/
theorem PosSemidef.maxEigenvalue_conjTranspose_mul_mul_ge {K : Matrix ι ι 𝕜} (hK : K.PosSemidef)
    (U : Matrix ι κ 𝕜) :
    max ((Matrix.posSemidef_self_mul_conjTranspose U).isHermitian.maxEigenvalue *
          hK.isHermitian.minEigenvalue)
        ((Matrix.posSemidef_self_mul_conjTranspose U).isHermitian.minEigenvalue *
          hK.isHermitian.maxEigenvalue) ≤
      (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue := by
  rw [PosSemidef.maxEigenvalue_conjTranspose_mul_mul_eq hK U]
  exact (Matrix.posSemidef_self_mul_conjTranspose U).le_maxEigenvalue_sqrt_mul_mul_sqrt hK

end RectangularCongruence

/-! ### Hessian Spectral Condition-Number Bounds -/

section HessianConditioning

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- For a positive semidefinite matrix `M` with `λ_min(M) = 0`,
`(1 + M).l2CondNumber = 1 + λ_max(M)`. -/
theorem PosSemidef.l2CondNumber_one_add_of_minEigenvalue_eq_zero {M : Matrix ι ι 𝕜}
    (hM : M.PosSemidef) (hmin : hM.isHermitian.minEigenvalue = 0) :
    (1 + M).l2CondNumber = 1 + hM.isHermitian.maxEigenvalue := by
  have h1M : (1 + M).PosDef := PosDef.one.add_posSemidef hM
  rw [h1M.l2CondNumber_eq_div_eigenvalues, hM.isHermitian.maxEigenvalue_one_add,
    hM.isHermitian.minEigenvalue_one_add, hmin, add_zero, div_one]

variable [Fintype κ] [DecidableEq κ]

/-- Upper spectral condition-number bound for the Gauss–Newton / data-assimilation Hessian
`B⁻¹ + Hᴴ * R⁻¹ * H`:
`κ₂(B⁻¹ + Hᴴ * R⁻¹ * H) ≤ (1 + λ_min(B) * λ_max(Hᴴ * R⁻¹ * H)) * κ₂(B)`. -/
theorem PosDef.l2CondNumber_inv_add_conjTranspose_mul_mul_le
    {B : Matrix ι ι 𝕜} (hB : B.PosDef) (H : Matrix κ ι 𝕜) {R : Matrix κ κ 𝕜} (hR : R.PosDef) :
    (B⁻¹ + Hᴴ * R⁻¹ * H).l2CondNumber ≤
      (1 + hB.isHermitian.minEigenvalue *
        (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.maxEigenvalue) *
        B.l2CondNumber := by
  set M : Matrix ι ι 𝕜 := Hᴴ * R⁻¹ * H
  have hM : M.PosSemidef := hR.inv.posSemidef.conjTranspose_mul_mul_same H
  have hA : (B⁻¹ + M).PosDef := hB.inv.add_posSemidef hM
  have hBmin_pos : 0 < hB.isHermitian.minEigenvalue := hB.minEigenvalue_pos
  have hBmax_pos : 0 < hB.isHermitian.maxEigenvalue :=
    hBmin_pos.trans_le hB.isHermitian.minEigenvalue_le_maxEigenvalue
  have hMmin_nn : 0 ≤ hM.isHermitian.minEigenvalue :=
    hM.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hM
  have hnum : hA.isHermitian.maxEigenvalue ≤
      hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue := by
    simpa only [hB.maxEigenvalue_inv] using
      hB.inv.isHermitian.maxEigenvalue_add_le hM.isHermitian
  have hden : hB.isHermitian.maxEigenvalue⁻¹ ≤ hA.isHermitian.minEigenvalue := by
    have h1 := hB.inv.isHermitian.le_minEigenvalue_add hM.isHermitian
    rw [hB.minEigenvalue_inv] at h1
    linarith
  have hle := hA.l2CondNumber_le_of_bounds (inv_pos.mpr hBmax_pos) hden hnum
  have hid :
      (hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue) /
          hB.isHermitian.maxEigenvalue⁻¹ =
        (1 + hB.isHermitian.minEigenvalue * hM.isHermitian.maxEigenvalue) * B.l2CondNumber := by
    rw [hB.l2CondNumber_eq_div_eigenvalues]
    field_simp
  exact hle.trans_eq hid

/-- Unconditional two-branch lower spectral condition-number bound for `B⁻¹ + Hᴴ * R⁻¹ * H`. -/
theorem PosDef.l2CondNumber_inv_add_conjTranspose_mul_mul_ge_general
    {B : Matrix ι ι 𝕜} (hB : B.PosDef) (H : Matrix κ ι 𝕜) {R : Matrix κ κ 𝕜} (hR : R.PosDef) :
    max
      ((1 + hB.isHermitian.maxEigenvalue *
        (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.maxEigenvalue) /
        (B.l2CondNumber * (1 + hB.isHermitian.minEigenvalue *
          (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.minEigenvalue)))
      (B.l2CondNumber * (1 + hB.isHermitian.minEigenvalue *
        (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.minEigenvalue) /
        (1 + hB.isHermitian.maxEigenvalue *
          (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.maxEigenvalue)) ≤
      (B⁻¹ + Hᴴ * R⁻¹ * H).l2CondNumber := by
  set M : Matrix ι ι 𝕜 := Hᴴ * R⁻¹ * H
  have hM : M.PosSemidef := hR.inv.posSemidef.conjTranspose_mul_mul_same H
  have hA : (B⁻¹ + M).PosDef := hB.inv.add_posSemidef hM
  have hBmin_pos : 0 < hB.isHermitian.minEigenvalue := hB.minEigenvalue_pos
  have hBmax_pos : 0 < hB.isHermitian.maxEigenvalue :=
    hBmin_pos.trans_le hB.isHermitian.minEigenvalue_le_maxEigenvalue
  have hMmin_nn : 0 ≤ hM.isHermitian.minEigenvalue :=
    hM.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hM
  have hMmax_nn : 0 ≤ hM.isHermitian.maxEigenvalue :=
    hMmin_nn.trans hM.isHermitian.minEigenvalue_le_maxEigenvalue
  have hAmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hAmax_nn : 0 ≤ hA.isHermitian.maxEigenvalue :=
    hAmin_pos.le.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hmax_ge := hB.inv.isHermitian.maxEigenvalue_add_ge_max hM.isHermitian
  have hmin_le := hB.inv.isHermitian.minEigenvalue_add_le_min hM.isHermitian
  rw [hB.maxEigenvalue_inv, hB.minEigenvalue_inv] at hmax_ge hmin_le
  rw [hA.l2CondNumber_eq_div_eigenvalues, hB.l2CondNumber_eq_div_eigenvalues]
  refine max_le ?_ ?_
  · have hnum : hB.isHermitian.maxEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue ≤
        hA.isHermitian.maxEigenvalue := (le_max_right _ _).trans hmax_ge
    have hden : hA.isHermitian.minEigenvalue ≤
        hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.minEigenvalue :=
      hmin_le.trans (min_le_right _ _)
    have hdiv :
        (hB.isHermitian.maxEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue) /
            (hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.minEigenvalue) ≤
          hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue :=
      div_le_div₀ hAmax_nn hnum hAmin_pos hden
    have hid :
        (1 + hB.isHermitian.maxEigenvalue * hM.isHermitian.maxEigenvalue) /
            (hB.isHermitian.maxEigenvalue / hB.isHermitian.minEigenvalue *
              (1 + hB.isHermitian.minEigenvalue * hM.isHermitian.minEigenvalue)) =
          (hB.isHermitian.maxEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue) /
            (hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.minEigenvalue) := by
      field_simp
    exact hid.le.trans hdiv
  · have hnum : hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.minEigenvalue ≤
        hA.isHermitian.maxEigenvalue := (le_max_left _ _).trans hmax_ge
    have hden : hA.isHermitian.minEigenvalue ≤
        hB.isHermitian.maxEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue :=
      hmin_le.trans (min_le_left _ _)
    have hdiv :
        (hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.minEigenvalue) /
            (hB.isHermitian.maxEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue) ≤
          hA.isHermitian.maxEigenvalue / hA.isHermitian.minEigenvalue :=
      div_le_div₀ hAmax_nn hnum hAmin_pos hden
    have hid :
        hB.isHermitian.maxEigenvalue / hB.isHermitian.minEigenvalue *
            (1 + hB.isHermitian.minEigenvalue * hM.isHermitian.minEigenvalue) /
            (1 + hB.isHermitian.maxEigenvalue * hM.isHermitian.maxEigenvalue) =
          (hB.isHermitian.minEigenvalue⁻¹ + hM.isHermitian.minEigenvalue) /
            (hB.isHermitian.maxEigenvalue⁻¹ + hM.isHermitian.maxEigenvalue) := by
      field_simp
    exact hid.le.trans hdiv

/-- Two-branch lower spectral condition-number bound for `B⁻¹ + Hᴴ * R⁻¹ * H` when
`λ_min(Hᴴ * R⁻¹ * H) = 0`. -/
theorem PosDef.l2CondNumber_inv_add_conjTranspose_mul_mul_ge
    {B : Matrix ι ι 𝕜} (hB : B.PosDef) (H : Matrix κ ι 𝕜) {R : Matrix κ κ 𝕜} (hR : R.PosDef)
    (hRank : (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.minEigenvalue = 0) :
    max
      ((1 + hB.isHermitian.maxEigenvalue *
        (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.maxEigenvalue) /
        B.l2CondNumber)
      (B.l2CondNumber /
        (1 + hB.isHermitian.maxEigenvalue *
          (hR.inv.posSemidef.conjTranspose_mul_mul_same H).isHermitian.maxEigenvalue)) ≤
      (B⁻¹ + Hᴴ * R⁻¹ * H).l2CondNumber := by
  simpa only [hRank, mul_zero, add_zero, mul_one] using
    hB.l2CondNumber_inv_add_conjTranspose_mul_mul_ge_general H hR

end HessianConditioning

end Matrix

end
