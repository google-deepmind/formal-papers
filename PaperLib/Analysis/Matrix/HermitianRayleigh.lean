module

public import PaperLib.Analysis.Matrix.HermitianInverse

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rayleigh Quotient Bounds, Elliptic Constraints, and Eigenvector Equality

For finite Hermitian matrices on an index type `n` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops:

1. Coordinate-vector Rayleigh quotient bounds and elliptic-constraint norm and residual estimates
   for positive-definite matrices (`star x ⬝ᵥ (A *ᵥ x) = 1`).
2. Eigenvector characterizations of zero quadratic forms for positive-semidefinite matrices and of
   Rayleigh quotient and elliptic-constraint equality at `minEigenvalue` and `maxEigenvalue`.
3. Rank-one outer-product decomposition `M = ∑ k, vecMulVec (w k) (star (w k))` for Hermitian
   positive-semidefinite matrices and `Fin 2` non-vacuity and sharpness witnesses.

## Main declarations

- `Matrix.IsHermitian.minEigenvalue_mul_sum_norm_sq_le`,
  `Matrix.IsHermitian.sum_norm_sq_le_maxEigenvalue_mul`,
  `Matrix.PosDef.inv_maxEigenvalue_le_sum_norm_sq`,
  `Matrix.PosDef.sum_norm_sq_le_inv_minEigenvalue`,
  `Matrix.PosDef.one_sub_minEigenvalue_mul_sum_norm_sq_nonneg`,
  `Matrix.PosDef.one_sub_minEigenvalue_mul_sum_norm_sq_le`.
- `Matrix.PosSemidef.mulVec_eq_zero_of_re_dotProduct_eq_zero`,
  `Matrix.IsHermitian.mulVec_eq_minEigenvalue_smul_of_re_dotProduct_eq`,
  `Matrix.IsHermitian.mulVec_eq_maxEigenvalue_smul_of_re_dotProduct_eq`,
  `Matrix.PosDef.mulVec_eq_minEigenvalue_smul_of_sum_norm_sq_eq`,
  `Matrix.PosDef.mulVec_eq_maxEigenvalue_smul_of_sum_norm_sq_eq`.
- `Matrix.PosSemidef.eq_sum_vecMulVec_mul_star`,
  `Matrix.exists_posSemidef_not_posDef_rankOne_sum_fin_two`,
  `Matrix.rayleigh_elliptic_sharpness_witness_fin_two`.

## References

* Hüseyin Talha Şenyaşa, Gokhan Torun, *Golden states in resource theory of superposition*,
  arXiv:2111.05690 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### Rayleigh Quotient and Elliptic-Constraint Bounds -/

section RayleighAndEllipticBounds

private lemma inner_toEuclideanLin_toLp {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (x y : n → 𝕜) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 y)⟫_𝕜 = star x ⬝ᵥ (A *ᵥ y) := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct, mulVec,
    Pi.star_apply, RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma norm_sq_toLp {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (x : n → 𝕜) :
    ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Lower Hermitian Rayleigh bound** on coordinate vectors `x : n → 𝕜`. -/
theorem IsHermitian.minEigenvalue_mul_sum_norm_sq_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n → 𝕜) : hA.minEigenvalue * (∑ i, ‖x i‖ ^ 2) ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
  simpa only [inner_toEuclideanLin_toLp, norm_sq_toLp] using
    hA.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 x)

/-- **Upper Hermitian Rayleigh bound** on coordinate vectors `x : n → 𝕜`. -/
theorem IsHermitian.sum_norm_sq_le_maxEigenvalue_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n → 𝕜) : RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤ hA.maxEigenvalue * (∑ i, ‖x i‖ ^ 2) := by
  simpa only [inner_toEuclideanLin_toLp, norm_sq_toLp] using
    hA.re_inner_le_maxEigenvalue_mul_norm_sq (WithLp.toLp 2 x)

/-- **Elliptic-constraint lower norm bound**: for `A.PosDef` and `star x ⬝ᵥ (A *ᵥ x) = 1`,
`λ_max(A)⁻¹ ≤ ∑ i, ‖x i‖ ^ 2`. -/
theorem PosDef.inv_maxEigenvalue_le_sum_norm_sq {A : Matrix n n 𝕜} (hA : A.PosDef)
    {x : n → 𝕜} (hx : star x ⬝ᵥ (A *ᵥ x) = 1) :
    (hA.isHermitian.maxEigenvalue)⁻¹ ≤ ∑ i, ‖x i‖ ^ 2 := by
  have hmax : 0 < hA.isHermitian.maxEigenvalue :=
    hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hle := hA.isHermitian.sum_norm_sq_le_maxEigenvalue_mul x
  rw [hx, RCLike.one_re] at hle
  rw [← one_div, div_le_iff₀' hmax]
  exact hle

/-- **Elliptic-constraint upper norm bound**: for `A.PosDef` and `star x ⬝ᵥ (A *ᵥ x) = 1`,
`∑ i, ‖x i‖ ^ 2 ≤ λ_min(A)⁻¹`. -/
theorem PosDef.sum_norm_sq_le_inv_minEigenvalue {A : Matrix n n 𝕜} (hA : A.PosDef)
    {x : n → 𝕜} (hx : star x ⬝ᵥ (A *ᵥ x) = 1) :
    ∑ i, ‖x i‖ ^ 2 ≤ (hA.isHermitian.minEigenvalue)⁻¹ := by
  have hle := hA.isHermitian.minEigenvalue_mul_sum_norm_sq_le x
  rw [hx, RCLike.one_re] at hle
  rw [← one_div, le_div_iff₀' hA.minEigenvalue_pos]
  exact hle

/-- **Elliptic-constraint residual nonnegativity**: for `A.PosDef` and `star x ⬝ᵥ (A *ᵥ x) = 1`,
`0 ≤ 1 - λ_min(A) * ∑ i, ‖x i‖ ^ 2`. -/
theorem PosDef.one_sub_minEigenvalue_mul_sum_norm_sq_nonneg {A : Matrix n n 𝕜} (hA : A.PosDef)
    {x : n → 𝕜} (hx : star x ⬝ᵥ (A *ᵥ x) = 1) :
    0 ≤ 1 - hA.isHermitian.minEigenvalue * (∑ i, ‖x i‖ ^ 2) := by
  have hle := hA.isHermitian.minEigenvalue_mul_sum_norm_sq_le x
  rw [hx, RCLike.one_re] at hle
  linarith

/-- **Elliptic-constraint residual upper bound**: for `A.PosDef` and `star x ⬝ᵥ (A *ᵥ x) = 1`,
`1 - λ_min(A) * ∑ i, ‖x i‖ ^ 2 ≤ 1 - λ_min(A) / λ_max(A)`. -/
theorem PosDef.one_sub_minEigenvalue_mul_sum_norm_sq_le {A : Matrix n n 𝕜} (hA : A.PosDef)
    {x : n → 𝕜} (hx : star x ⬝ᵥ (A *ᵥ x) = 1) :
    1 - hA.isHermitian.minEigenvalue * (∑ i, ‖x i‖ ^ 2) ≤
      1 - hA.isHermitian.minEigenvalue / hA.isHermitian.maxEigenvalue := by
  have hinv := hA.inv_maxEigenvalue_le_sum_norm_sq hx
  have hmul := mul_le_mul_of_nonneg_left hinv hA.minEigenvalue_pos.le
  rw [← div_eq_mul_inv] at hmul
  linarith

end RayleighAndEllipticBounds

/-! ### Eigenvector Characterization of Rayleigh Quotient Equality -/

section RayleighEqualityCharacterization

/-- For a positive-semidefinite matrix `B`, `RCLike.re (star x ⬝ᵥ (B *ᵥ x)) = 0` implies
`B *ᵥ x = 0`. -/
theorem PosSemidef.mulVec_eq_zero_of_re_dotProduct_eq_zero
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] {B : Matrix n n 𝕜} (hB : B.PosSemidef)
    {x : n → 𝕜} (hx : RCLike.re (star x ⬝ᵥ (B *ᵥ x)) = 0) : B *ᵥ x = 0 := by
  refine hB.dotProduct_mulVec_zero_iff.mp ?_
  apply RCLike.ext
  · simpa only [map_zero] using hx
  · simpa only [map_zero] using hB.isHermitian.im_star_dotProduct_mulVec_self x

private lemma star_dotProduct_self_eq_sum_norm_sq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (y : n → 𝕜) : star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
    RCLike.ofReal_pow]

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **Minimum-eigenvalue Rayleigh equality characterization**: if `A` is Hermitian and
`RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = λ_min(A) * ∑ i, ‖x i‖ ^ 2`, then `A *ᵥ x = λ_min(A) • x`. -/
theorem IsHermitian.mulVec_eq_minEigenvalue_smul_of_re_dotProduct_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {x : n → 𝕜}
    (hx : RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = hA.minEigenvalue * (∑ i, ‖x i‖ ^ 2)) :
    A *ᵥ x = (hA.minEigenvalue : 𝕜) • x := by
  set μ : ℝ := hA.minEigenvalue
  set B : Matrix n n 𝕜 := A - (μ : 𝕜) • (1 : Matrix n n 𝕜)
  have hBH : B.IsHermitian := hA.sub (isHermitian_one.smul (RCLike.conj_ofReal μ))
  have hquad : ∀ y : n → 𝕜,
      star y ⬝ᵥ (B *ᵥ y) =
        ((RCLike.re (star y ⬝ᵥ (A *ᵥ y)) - μ * ∑ i, ‖y i‖ ^ 2 : ℝ) : 𝕜) := by
    intro y
    have hre : star y ⬝ᵥ (A *ᵥ y) = ((RCLike.re (star y ⬝ᵥ (A *ᵥ y)) : ℝ) : 𝕜) :=
      RCLike.ext (RCLike.ofReal_re _).symm
        (by simpa only [RCLike.ofReal_im] using hA.im_star_dotProduct_mulVec_self y)
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_dotProduct_self_eq_sum_norm_sq, hre, RCLike.ofReal_re, ← RCLike.ofReal_mul,
      ← RCLike.ofReal_sub]
  have hBpsd : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hBH fun y ↦ ?_
    rw [hquad y, RCLike.ofReal_nonneg, sub_nonneg]
    exact hA.minEigenvalue_mul_sum_norm_sq_le y
  have hBx0 : RCLike.re (star x ⬝ᵥ (B *ᵥ x)) = 0 := by
    rw [hquad x, RCLike.ofReal_re, hx, sub_self]
  have hmul0 := hBpsd.mulVec_eq_zero_of_re_dotProduct_eq_zero hBx0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmul0
  exact hmul0

/-- **Maximum-eigenvalue Rayleigh equality characterization**: if `A` is Hermitian and
`RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = λ_max(A) * ∑ i, ‖x i‖ ^ 2`, then `A *ᵥ x = λ_max(A) • x`. -/
theorem IsHermitian.mulVec_eq_maxEigenvalue_smul_of_re_dotProduct_eq
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {x : n → 𝕜}
    (hx : RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = hA.maxEigenvalue * (∑ i, ‖x i‖ ^ 2)) :
    A *ᵥ x = (hA.maxEigenvalue : 𝕜) • x := by
  have hneg : RCLike.re (star x ⬝ᵥ ((-A) *ᵥ x)) =
      hA.neg.minEigenvalue * (∑ i, ‖x i‖ ^ 2) := by
    rw [neg_mulVec, dotProduct_neg, map_neg, hA.minEigenvalue_neg, hx, neg_mul]
  have hres := hA.neg.mulVec_eq_minEigenvalue_smul_of_re_dotProduct_eq hneg
  rw [neg_mulVec, hA.minEigenvalue_neg, RCLike.ofReal_neg, neg_smul] at hres
  exact neg_injective hres

/-- **Elliptic-constraint minimum-eigenvalue attainment**: if `A.PosDef`, `star x ⬝ᵥ (A *ᵥ x) = 1`,
and `∑ i, ‖x i‖ ^ 2 = λ_min(A)⁻¹`, then `A *ᵥ x = λ_min(A) • x`. -/
theorem PosDef.mulVec_eq_minEigenvalue_smul_of_sum_norm_sq_eq
    {A : Matrix n n 𝕜} (hA : A.PosDef) {x : n → 𝕜}
    (hx : star x ⬝ᵥ (A *ᵥ x) = 1)
    (hnorm : ∑ i, ‖x i‖ ^ 2 = (hA.isHermitian.minEigenvalue)⁻¹) :
    A *ᵥ x = (hA.isHermitian.minEigenvalue : 𝕜) • x := by
  refine hA.isHermitian.mulVec_eq_minEigenvalue_smul_of_re_dotProduct_eq ?_
  rw [hx, RCLike.one_re, hnorm, mul_inv_cancel₀ hA.minEigenvalue_pos.ne']

/-- **Elliptic-constraint maximum-eigenvalue attainment**: if `A.PosDef`, `star x ⬝ᵥ (A *ᵥ x) = 1`,
and `∑ i, ‖x i‖ ^ 2 = λ_max(A)⁻¹`, then `A *ᵥ x = λ_max(A) • x`. -/
theorem PosDef.mulVec_eq_maxEigenvalue_smul_of_sum_norm_sq_eq
    {A : Matrix n n 𝕜} (hA : A.PosDef) {x : n → 𝕜}
    (hx : star x ⬝ᵥ (A *ᵥ x) = 1)
    (hnorm : ∑ i, ‖x i‖ ^ 2 = (hA.isHermitian.maxEigenvalue)⁻¹) :
    A *ᵥ x = (hA.isHermitian.maxEigenvalue : 𝕜) • x := by
  have hmax : hA.isHermitian.maxEigenvalue ≠ 0 :=
    (hA.minEigenvalue_pos.trans_le hA.isHermitian.minEigenvalue_le_maxEigenvalue).ne'
  refine hA.isHermitian.mulVec_eq_maxEigenvalue_smul_of_re_dotProduct_eq ?_
  rw [hx, RCLike.one_re, hnorm, mul_inv_cancel₀ hmax]

end RayleighEqualityCharacterization

/-! ### Rank-One Outer-Product Decomposition and Witnesses -/

section RankOneDecompositionAndWitnesses

/-- **Rank-one outer-product decomposition** of any finite Hermitian positive-semidefinite matrix:
`M = ∑ k, vecMulVec (w k) (star (w k))`. -/
theorem PosSemidef.eq_sum_vecMulVec_mul_star
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ∃ w : n → n → 𝕜, M = ∑ k : n, Matrix.vecMulVec (w k) (star (w k)) := by
  classical
  set U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  refine ⟨fun k i ↦ (Real.sqrt (hM.isHermitian.eigenvalues k) : 𝕜) * U i k, ?_⟩
  ext i j
  rw [hM.isHermitian.apply_eq_sum_eigenvalues i j, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul, RCLike.star_def, RCLike.conj_ofReal]
  calc (hM.isHermitian.eigenvalues k : 𝕜) * U i k * (starRingEnd 𝕜) (U j k)
      = ((Real.sqrt (hM.isHermitian.eigenvalues k) *
          Real.sqrt (hM.isHermitian.eigenvalues k) : ℝ) : 𝕜) *
          U i k * (starRingEnd 𝕜) (U j k) := by
        rw [Real.mul_self_sqrt (hM.eigenvalues_nonneg k)]
    _ = (Real.sqrt (hM.isHermitian.eigenvalues k) : 𝕜) * U i k *
          ((starRingEnd 𝕜) (U j k) * (Real.sqrt (hM.isHermitian.eigenvalues k) : 𝕜)) := by
        rw [RCLike.ofReal_mul]
        ring

/-- **Singular positive-semidefinite witness for zero-quadratic-form rigidity and rank-one
decomposition on `Fin 2`**: the real symmetric matrix `B = ![![1, 1], ![1, 1]]` is positive
semidefinite yet not positive definite, annihilates `z = ![1, -1]` (`star z ⬝ᵥ (B *ᵥ z) = 0` and
`B *ᵥ z = 0`), and decomposes into a rank-one outer-product sum. -/
theorem exists_posSemidef_not_posDef_rankOne_sum_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let z : Fin 2 → ℝ := ![1, -1]
    B.PosSemidef ∧ ¬ B.PosDef ∧
      star z ⬝ᵥ (B *ᵥ z) = 0 ∧ B *ᵥ z = 0 ∧
      ∃ w : Fin 2 → Fin 2 → ℝ, B = ∑ k : Fin 2, Matrix.vecMulVec (w k) (star (w k)) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  set z : Fin 2 → ℝ := ![1, -1]
  have hBsymm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hBH : B.IsHermitian := isHermitian_iff_isSymm.mpr hBsymm
  have hBpsd : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hBH fun u ↦ ?_
    have hquad : star u ⬝ᵥ (B *ᵥ u) = (u 0 + u 1) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, B, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    exact sq_nonneg (u 0 + u 1)
  have hzquad : star z ⬝ᵥ (B *ᵥ z) = 0 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, B, z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by simpa [z] using congrFun h0 0
  have hB_not_pd : ¬ B.PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos hz_ne
    rw [hzquad] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hBpsd, hB_not_pd, hzquad,
    hBpsd.mulVec_eq_zero_of_re_dotProduct_eq_zero (by simpa using hzquad),
    hBpsd.eq_sum_vecMulVec_mul_star⟩

/-- **Sharpness witness for elliptic-constraint Rayleigh bounds on `Fin 2`**: on
`A = ![![2, 1], ![1, 2]]` (`λ_min = 1`, `λ_max = 3`), unit elliptic vectors attain both
`∑ i, ‖x i‖ ^ 2 = λ_min⁻¹` and `∑ i, ‖y i‖ ^ 2 = λ_max⁻¹`, together with the residual bounds
`0` and `1 - λ_min / λ_max` and eigenvector equations. -/
theorem rayleigh_elliptic_sharpness_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let x : Fin 2 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    let y : Fin 2 → ℝ := ![1 / Real.sqrt 6, 1 / Real.sqrt 6]
    ∃ hA : A.PosDef,
      hA.isHermitian.minEigenvalue = 1 ∧ hA.isHermitian.maxEigenvalue = 3 ∧
      star x ⬝ᵥ (A *ᵥ x) = 1 ∧
      ∑ i, ‖x i‖ ^ 2 = (hA.isHermitian.minEigenvalue)⁻¹ ∧
      1 - hA.isHermitian.minEigenvalue * (∑ i, ‖x i‖ ^ 2) = 0 ∧
      A *ᵥ x = (hA.isHermitian.minEigenvalue : ℝ) • x ∧
      star y ⬝ᵥ (A *ᵥ y) = 1 ∧
      (hA.isHermitian.maxEigenvalue)⁻¹ = ∑ i, ‖y i‖ ^ 2 ∧
      1 - hA.isHermitian.minEigenvalue * (∑ i, ‖y i‖ ^ 2) =
        1 - hA.isHermitian.minEigenvalue / hA.isHermitian.maxEigenvalue ∧
      A *ᵥ y = (hA.isHermitian.maxEigenvalue : ℝ) • y := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set x : Fin 2 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  set y : Fin 2 → ℝ := ![1 / Real.sqrt 6, 1 / Real.sqrt 6]
  have hAsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAH : A.IsHermitian := isHermitian_iff_isSymm.mpr hAsymm
  have hAtr : A.trace = 4 := by simp [A, trace_fin_two]; norm_num
  have hAdet : A.det = 3 := by simp [A, det_fin_two]; norm_num
  have hA : A.PosDef :=
    hAH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [hAtr, hAdet]; norm_num)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmin : hA.isHermitian.minEigenvalue = 1 := by
    rw [hA.isHermitian.minEigenvalue_fin_two, RCLike.re_to_real, RCLike.re_to_real, hAtr, hAdet]
    norm_num [hsqrt4]
  have hmax : hA.isHermitian.maxEigenvalue = 3 := by
    rw [hA.isHermitian.maxEigenvalue_fin_two, RCLike.re_to_real, RCLike.re_to_real, hAtr, hAdet]
    norm_num [hsqrt4]
  have hxquad : star x ⬝ᵥ (A *ᵥ x) = 1 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, A, x, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  have hxnorm : ∑ i, ‖x i‖ ^ 2 = (hA.isHermitian.minEigenvalue)⁻¹ := by
    rw [hmin, inv_one, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  have hyquad : star y ⬝ᵥ (A *ᵥ y) = 1 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, A, y, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  have hynorm : (hA.isHermitian.maxEigenvalue)⁻¹ = ∑ i, ‖y i‖ ^ 2 := by
    rw [hmax, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  refine ⟨hA, hmin, hmax, hxquad, hxnorm, ?_,
    hA.mulVec_eq_minEigenvalue_smul_of_sum_norm_sq_eq hxquad hxnorm,
    hyquad, hynorm, ?_,
    hA.mulVec_eq_maxEigenvalue_smul_of_sum_norm_sq_eq hyquad hynorm.symm⟩
  · rw [hxnorm, mul_inv_cancel₀ hA.minEigenvalue_pos.ne', sub_self]
  · rw [← hynorm, div_eq_mul_inv]

end RankOneDecompositionAndWitnesses

end Matrix
