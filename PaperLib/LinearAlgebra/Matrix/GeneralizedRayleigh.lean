module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hermitian Generalized Rayleigh Quotients

Variational theory, continuous-functional-calculus square-root congruence reduction, unit-sphere
attainment, and rank-one closed-form maximizers for the Hermitian generalized Rayleigh quotient
`RCLike.re (star u ⬝ᵥ (A *ᵥ u)) / RCLike.re (star u ⬝ᵥ (B *ᵥ u))` over `𝕜 = ℝ` or `ℂ`:

1. **Definition and algebraic/order API**: `PaperLib.Matrix.genRayleigh`,
   `PaperLib.Matrix.genRayleigh_def`, `PaperLib.Matrix.genRayleigh_zero`,
   `PaperLib.Matrix.genRayleigh_neg`, `PaperLib.Matrix.genRayleigh_smul`,
   `PaperLib.Matrix.genRayleigh_smul_left`, `PaperLib.Matrix.PosDef.genRayleigh_le_iff`, and
   `PaperLib.Matrix.PosDef.le_genRayleigh_iff`.
2. **Square-root congruence reduction**: `PaperLib.Matrix.genRayleigh_one_eq_rayleighQuotient`,
   `PaperLib.Matrix.genRayleigh_one_eq_re_inner`,
   `PaperLib.Matrix.genRayleigh_eq_genRayleigh_sqrt`,
   `PaperLib.Matrix.genRayleigh_eq_rayleighQuotient_sqrt`,
   `PaperLib.Matrix.genRayleigh_eq_re_inner_sqrt`, `PaperLib.Matrix.IsHermitian.invSqrtMul`,
   `PaperLib.Matrix.PosDef.inv_cfcSqrt_mulVec_eq_zero_iff`, and
   `PaperLib.Matrix.PosDef.genEigenvec_iff_inv_sqrt_mulVec`.
3. **Variational bounds and unit-sphere attainment**:
   `PaperLib.Matrix.IsHermitian.genRayleigh_eq_of_genEigenvec`,
   `PaperLib.Matrix.IsHermitian.posSemidef_smul_sub_of_eigenvalues_le`,
   `PaperLib.Matrix.IsHermitian.isMaxOn_genRayleigh_of_genEigenvec`, and
   `PaperLib.Matrix.IsHermitian.exists_unit_genEigenvec_isMaxOn_genRayleigh`.
4. **Rank-one Hermitian closed-form theorem**: `PaperLib.Matrix.PosDef.genRayleigh_rankOne_le`,
   `PaperLib.Matrix.PosDef.isGenEigenvec_rankOne_inv_mulVec`,
   `PaperLib.Matrix.PosDef.genRayleigh_rankOne_inv_mulVec`,
   `PaperLib.Matrix.PosDef.norm_inv_mulVec_unit`,
   `PaperLib.Matrix.PosDef.isGenEigenvec_rankOne_unit`, and
   `PaperLib.Matrix.PosDef.genRayleigh_rankOne_unit`.
5. **Witnesses and sharpness**: `PaperLib.Matrix.exists_fin2_complex_genRayleigh_max` and
   `PaperLib.Matrix.exists_not_posDef_genRayleigh_unbounded`.

## Main declarations

- `PaperLib.Matrix.genRayleigh`, `PaperLib.Matrix.genRayleigh_def`,
  `PaperLib.Matrix.genRayleigh_zero`, `PaperLib.Matrix.genRayleigh_neg`,
  `PaperLib.Matrix.genRayleigh_smul`, `PaperLib.Matrix.genRayleigh_smul_left`,
  `PaperLib.Matrix.PosDef.genRayleigh_le_iff`, `PaperLib.Matrix.PosDef.le_genRayleigh_iff`.
- `PaperLib.Matrix.genRayleigh_one_eq_rayleighQuotient`,
  `PaperLib.Matrix.genRayleigh_one_eq_re_inner`,
  `PaperLib.Matrix.genRayleigh_eq_genRayleigh_sqrt`,
  `PaperLib.Matrix.genRayleigh_eq_rayleighQuotient_sqrt`,
  `PaperLib.Matrix.genRayleigh_eq_re_inner_sqrt`, `PaperLib.Matrix.IsHermitian.invSqrtMul`,
  `PaperLib.Matrix.PosDef.inv_cfcSqrt_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.PosDef.genEigenvec_iff_inv_sqrt_mulVec`.
- `PaperLib.Matrix.IsHermitian.genRayleigh_eq_of_genEigenvec`,
  `PaperLib.Matrix.IsHermitian.posSemidef_smul_sub_of_eigenvalues_le`,
  `PaperLib.Matrix.IsHermitian.isMaxOn_genRayleigh_of_genEigenvec`,
  `PaperLib.Matrix.IsHermitian.exists_unit_genEigenvec_isMaxOn_genRayleigh`.
- `PaperLib.Matrix.PosDef.genRayleigh_rankOne_le`,
  `PaperLib.Matrix.PosDef.isGenEigenvec_rankOne_inv_mulVec`,
  `PaperLib.Matrix.PosDef.genRayleigh_rankOne_inv_mulVec`,
  `PaperLib.Matrix.PosDef.norm_inv_mulVec_unit`,
  `PaperLib.Matrix.PosDef.isGenEigenvec_rankOne_unit`,
  `PaperLib.Matrix.PosDef.genRayleigh_rankOne_unit`.
- `PaperLib.Matrix.exists_fin2_complex_genRayleigh_max`,
  `PaperLib.Matrix.exists_not_posDef_genRayleigh_unbounded`.

## References

* Manijeh Bashar, Kanapathippillai Cumanan, Alister G. Burr, Merouane Debbah, Hien Quoc Ngo,
  *Enhanced Max-Min SINR for Uplink Cell-Free Massive MIMO Systems*, arXiv:1801.10188 (2018)
  (source licensed under CC0 1.0).
-/

public section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-! ### 1. Generalized Rayleigh quotient and basic algebraic/order API -/

/-- The generalized Rayleigh quotient of a matrix pair `(A, B)` at a vector `u : ι → 𝕜`, defined as
`RCLike.re (star u ⬝ᵥ (A *ᵥ u)) / RCLike.re (star u ⬝ᵥ (B *ᵥ u))`. -/
@[expose] noncomputable def genRayleigh (A B : Matrix ι ι 𝕜) (u : ι → 𝕜) : ℝ :=
  RCLike.re (star u ⬝ᵥ (A *ᵥ u)) / RCLike.re (star u ⬝ᵥ (B *ᵥ u))

/-- Definitional unfolding of `PaperLib.Matrix.genRayleigh`. -/
theorem genRayleigh_def (A B : Matrix ι ι 𝕜) (u : ι → 𝕜) :
    genRayleigh A B u = RCLike.re (star u ⬝ᵥ (A *ᵥ u)) / RCLike.re (star u ⬝ᵥ (B *ᵥ u)) :=
  rfl

/-- The generalized Rayleigh quotient vanishes at `0`. -/
@[simp, grind =]
theorem genRayleigh_zero (A B : Matrix ι ι 𝕜) : genRayleigh A B 0 = 0 := by
  simp [genRayleigh]

/-- Negating the vector leaves `PaperLib.Matrix.genRayleigh` unchanged. -/
@[simp, grind =]
theorem genRayleigh_neg (A B : Matrix ι ι 𝕜) (u : ι → 𝕜) :
    genRayleigh A B (-u) = genRayleigh A B u := by
  simp [genRayleigh, mulVec_neg]

private lemma re_star_smul_dotProduct_mulVec (M : Matrix ι ι 𝕜) (u : ι → 𝕜) (c : 𝕜) :
    RCLike.re (star (c • u) ⬝ᵥ (M *ᵥ (c • u))) = ‖c‖ ^ 2 * RCLike.re (star u ⬝ᵥ (M *ᵥ u)) := by
  have hmul : star (c • u) ⬝ᵥ (M *ᵥ (c • u)) =
      ((‖c‖ ^ 2 : ℝ) : 𝕜) * (star u ⬝ᵥ (M *ᵥ u)) := by
    rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
  rw [hmul, RCLike.re_ofReal_mul]

/-- Scaling the vector by a nonzero scalar `c : 𝕜` leaves `PaperLib.Matrix.genRayleigh`
invariant. -/
theorem genRayleigh_smul (A B : Matrix ι ι 𝕜) (u : ι → 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    genRayleigh A B (c • u) = genRayleigh A B u := by
  rw [genRayleigh_def, genRayleigh_def, re_star_smul_dotProduct_mulVec A u c,
    re_star_smul_dotProduct_mulVec B u c]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

/-- Scaling the numerator matrix `A` by a real scalar `r : ℝ` scales
`PaperLib.Matrix.genRayleigh` by `r`. -/
theorem genRayleigh_smul_left (r : ℝ) (A B : Matrix ι ι 𝕜) (u : ι → 𝕜) :
    genRayleigh (r • A) B u = r * genRayleigh A B u := by
  have hnum : RCLike.re (star u ⬝ᵥ ((r • A) *ᵥ u)) = r * RCLike.re (star u ⬝ᵥ (A *ᵥ u)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, dotProduct_smul, smul_eq_mul,
      RCLike.re_ofReal_mul]
  rw [genRayleigh_def, genRayleigh_def, hnum, mul_div_assoc]

/-- Guarded upper bound characterization for `PaperLib.Matrix.genRayleigh` when `B` is positive
definite and `u ≠ 0`. -/
theorem PosDef.genRayleigh_le_iff {B : Matrix ι ι 𝕜} (hB : B.PosDef) (A : Matrix ι ι 𝕜)
    {u : ι → 𝕜} (hu : u ≠ 0) (μ : ℝ) :
    genRayleigh A B u ≤ μ ↔
      RCLike.re (star u ⬝ᵥ (A *ᵥ u)) ≤ μ * RCLike.re (star u ⬝ᵥ (B *ᵥ u)) :=
  div_le_iff₀ (hB.re_dotProduct_pos hu)

/-- Guarded lower bound characterization for `PaperLib.Matrix.genRayleigh` when `B` is positive
definite and `u ≠ 0`. -/
theorem PosDef.le_genRayleigh_iff {B : Matrix ι ι 𝕜} (hB : B.PosDef) (A : Matrix ι ι 𝕜)
    {u : ι → 𝕜} (hu : u ≠ 0) (μ : ℝ) :
    μ ≤ genRayleigh A B u ↔
      μ * RCLike.re (star u ⬝ᵥ (B *ᵥ u)) ≤ RCLike.re (star u ⬝ᵥ (A *ᵥ u)) :=
  le_div_iff₀ (hB.re_dotProduct_pos hu)

private lemma IsHermitian.coe_re_star_dotProduct_mulVec {M : Matrix ι ι 𝕜} (hM : M.IsHermitian)
    (u : ι → 𝕜) :
    ((RCLike.re (star u ⬝ᵥ (M *ᵥ u)) : ℝ) : 𝕜) = star u ⬝ᵥ (M *ᵥ u) := by
  conv_rhs => rw [← RCLike.re_add_im (star u ⬝ᵥ (M *ᵥ u))]
  rw [hM.im_star_dotProduct_mulVec_self u, RCLike.ofReal_zero, zero_mul, add_zero]

private lemma star_mulVec_dotProduct_mulVec {S : Matrix ι ι 𝕜} (hS : S.IsHermitian)
    (M : Matrix ι ι 𝕜) (u : ι → 𝕜) :
    star (S *ᵥ u) ⬝ᵥ (M *ᵥ (S *ᵥ u)) = star u ⬝ᵥ ((S * M * S) *ᵥ u) := by
  rw [star_mulVec, hS.eq, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

end Basic

/-! ### 2. Congruence reduction via `CFC.sqrt B` and Euclidean inner products -/

section Congruence

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isHermitian_inv_cfcSqrt (B : Matrix ι ι 𝕜) : ((CFC.sqrt B)⁻¹).IsHermitian := by
  have hS : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  rw [IsHermitian, conjTranspose_nonsing_inv, hS.eq]

private lemma inv_cfcSqrt_mul_B {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * B = CFC.sqrt B := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  calc
    (CFC.sqrt B)⁻¹ * B = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B) := by
      rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    _ = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * CFC.sqrt B := (Matrix.mul_assoc _ _ _).symm
    _ = CFC.sqrt B := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma cfcSqrt_conj_inv_sqrt_mul_mul_inv_sqrt (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜}
    (hB : B.PosDef) :
    CFC.sqrt B * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * CFC.sqrt B = A := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  calc
    CFC.sqrt B * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * CFC.sqrt B
      = (CFC.sqrt B * (CFC.sqrt B)⁻¹) * A * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * A * 1 := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]
    _ = A := by rw [Matrix.one_mul, Matrix.mul_one]

/-- Conjugating a Hermitian matrix `A` by `(CFC.sqrt B)⁻¹` produces a Hermitian matrix. -/
theorem IsHermitian.invSqrtMul {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).IsHermitian := by
  simpa only [(isHermitian_inv_cfcSqrt B).eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt B)⁻¹ hA

/-- When `B` is positive definite, `(CFC.sqrt B)⁻¹ *ᵥ w = 0` if and only if `w = 0`. -/
theorem PosDef.inv_cfcSqrt_mulVec_eq_zero_iff {B : Matrix ι ι 𝕜} (hB : B.PosDef) (w : ι → 𝕜) :
    (CFC.sqrt B)⁻¹ *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  calc
    w = 1 *ᵥ w := (one_mulVec w).symm
    _ = (CFC.sqrt B * (CFC.sqrt B)⁻¹) *ᵥ w := by rw [Matrix.mul_nonsing_inv _ hdet]
    _ = CFC.sqrt B *ᵥ ((CFC.sqrt B)⁻¹ *ᵥ w) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h, mulVec_zero]

/-- A vector `u` is a generalized eigenvector of `(A, B)` with scalar `μ` if and only if
`CFC.sqrt B *ᵥ u` is an ordinary eigenvector of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹` with `μ`. -/
theorem PosDef.genEigenvec_iff_inv_sqrt_mulVec (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜}
    (hB : B.PosDef) (u : ι → 𝕜) (μ : 𝕜) :
    A *ᵥ u = μ • (B *ᵥ u) ↔
      ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) *ᵥ (CFC.sqrt B *ᵥ u) = μ • (CFC.sqrt B *ᵥ u) := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  have hleft :
      ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) *ᵥ (CFC.sqrt B *ᵥ u) = (CFC.sqrt B)⁻¹ *ᵥ (A *ᵥ u) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hleft]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mulVec_smul, mulVec_mulVec, inv_cfcSqrt_mul_B hB]
  · calc
      A *ᵥ u = (CFC.sqrt B * (CFC.sqrt B)⁻¹) *ᵥ (A *ᵥ u) := by
        rw [Matrix.mul_nonsing_inv _ hdet, one_mulVec]
      _ = CFC.sqrt B *ᵥ ((CFC.sqrt B)⁻¹ *ᵥ (A *ᵥ u)) := (mulVec_mulVec _ _ _).symm
      _ = CFC.sqrt B *ᵥ (μ • (CFC.sqrt B *ᵥ u)) := by rw [h]
      _ = μ • (B *ᵥ u) := by
        rw [mulVec_smul, mulVec_mulVec, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]

/-- For `B = 1`, `PaperLib.Matrix.genRayleigh M 1 v` coincides with
`ContinuousLinearMap.rayleighQuotient` of `Matrix.toEuclideanCLM M` at `WithLp.toLp 2 v`. -/
theorem genRayleigh_one_eq_rayleighQuotient (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    genRayleigh M 1 v =
      (toEuclideanCLM (𝕜 := 𝕜) M).rayleighQuotient (WithLp.toLp 2 v) := by
  have hinner : ⟪WithLp.toLp 2 v, WithLp.toLp 2 (M *ᵥ v)⟫_𝕜 = star v ⬝ᵥ (M *ᵥ v) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hnum : RCLike.re (star v ⬝ᵥ (M *ᵥ v)) =
      (toEuclideanCLM (𝕜 := 𝕜) M).reApplyInnerSelf (WithLp.toLp 2 v) := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, toEuclideanCLM_apply, inner_re_symm (𝕜 := 𝕜)]
    exact (congrArg RCLike.re hinner).symm
  have hden : RCLike.re (star v ⬝ᵥ ((1 : Matrix ι ι 𝕜) *ᵥ v)) = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [one_mulVec, norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp,
      dotProduct_comm]
  rw [genRayleigh_def, hnum, hden, ContinuousLinearMap.rayleighQuotient]

/-- For `B = 1`, `PaperLib.Matrix.genRayleigh M 1 v` expressed directly in terms of Euclidean inner
products and squared norm. -/
theorem genRayleigh_one_eq_re_inner (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    genRayleigh M 1 v =
      RCLike.re ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_𝕜 /
        ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [genRayleigh_one_eq_rayleighQuotient, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, toEuclideanCLM_apply, inner_re_symm]

/-- Congruence reduction of `PaperLib.Matrix.genRayleigh A B u` to unit denominator `B = 1` along
`CFC.sqrt B *ᵥ u`. -/
theorem genRayleigh_eq_genRayleigh_sqrt (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (u : ι → 𝕜) :
    genRayleigh A B u =
      genRayleigh ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) 1 (CFC.sqrt B *ᵥ u) := by
  have hS : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hnum :
      star (CFC.sqrt B *ᵥ u) ⬝ᵥ (((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) *ᵥ (CFC.sqrt B *ᵥ u)) =
        star u ⬝ᵥ (A *ᵥ u) := by
    rw [star_mulVec_dotProduct_mulVec hS ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) u,
      cfcSqrt_conj_inv_sqrt_mul_mul_inv_sqrt A hB]
  have hden :
      star (CFC.sqrt B *ᵥ u) ⬝ᵥ ((1 : Matrix ι ι 𝕜) *ᵥ (CFC.sqrt B *ᵥ u)) =
        star u ⬝ᵥ (B *ᵥ u) := by
    rw [star_mulVec_dotProduct_mulVec hS 1 u, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  rw [genRayleigh_def, genRayleigh_def, hnum, hden]

/-- Congruence reduction relating `PaperLib.Matrix.genRayleigh A B u` to the Euclidean operator
`ContinuousLinearMap.rayleighQuotient` of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹`. -/
theorem genRayleigh_eq_rayleighQuotient_sqrt (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜}
    (hB : B.PosDef) (u : ι → 𝕜) :
    genRayleigh A B u =
      (toEuclideanCLM (𝕜 := 𝕜) ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹)).rayleighQuotient
        (WithLp.toLp 2 (CFC.sqrt B *ᵥ u)) := by
  rw [genRayleigh_eq_genRayleigh_sqrt A hB u, genRayleigh_one_eq_rayleighQuotient]

/-- Congruence reduction relating `PaperLib.Matrix.genRayleigh A B u` directly to Euclidean space
inner products along `CFC.sqrt B *ᵥ u`. -/
theorem genRayleigh_eq_re_inner_sqrt (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (u : ι → 𝕜) :
    genRayleigh A B u =
      RCLike.re ⟪WithLp.toLp 2 (CFC.sqrt B *ᵥ u),
        ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹).toEuclideanLin
          (WithLp.toLp 2 (CFC.sqrt B *ᵥ u))⟫_𝕜 /
        ‖WithLp.toLp 2 (CFC.sqrt B *ᵥ u)‖ ^ 2 := by
  rw [genRayleigh_eq_genRayleigh_sqrt A hB u, genRayleigh_one_eq_re_inner]

/-- If all eigenvalues of `(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹` are at most `μ`, then
`(μ : 𝕜) • B - A` is positive semidefinite. -/
theorem IsHermitian.posSemidef_smul_sub_of_eigenvalues_le {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {μ : ℝ}
    (hle : ∀ i, (IsHermitian.invSqrtMul hA (B := B)).eigenvalues i ≤ μ) :
    ((μ : 𝕜) • B - A).PosSemidef := by
  set S : Matrix ι ι 𝕜 := CFC.sqrt B
  set M : Matrix ι ι 𝕜 := S⁻¹ * A * S⁻¹
  have hM : M.IsHermitian := IsHermitian.invSqrtMul hA
  set U : Matrix ι ι 𝕜 := (hM.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U :=
    hM.spectral_theorem
  have hμ1 : (μ : 𝕜) • (1 : Matrix ι ι 𝕜) = U * diagonal (fun _ ↦ (μ : 𝕜)) * star U := by
    have hdiag : (diagonal fun _ : ι ↦ (μ : 𝕜)) = (μ : 𝕜) • (1 : Matrix ι ι 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hdiff : (μ : 𝕜) • (1 : Matrix ι ι 𝕜) - M =
      U * diagonal (fun i ↦ ((μ - hM.eigenvalues i : ℝ) : 𝕜)) * star U := by
    conv_lhs => rw [hμ1, hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    refine congrArg (fun D ↦ U * D * star U) ?_
    ext i j
    by_cases hij : i = j <;> simp [hij, RCLike.ofReal_sub]
  have hdiag_psd : (diagonal fun i : ι ↦ ((μ - hM.eigenvalues i : ℝ) : 𝕜)).PosSemidef :=
    PosSemidef.diagonal fun i ↦
      RCLike.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr (hle i), RCLike.ofReal_im _⟩
  have h1M_psd : ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - M).PosSemidef := by
    rw [hdiff]
    exact hdiag_psd.mul_mul_conjTranspose_same U
  have hcong : (μ : 𝕜) • B - A = S * ((μ : 𝕜) • (1 : Matrix ι ι 𝕜) - M) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg,
      cfcSqrt_conj_inv_sqrt_mul_mul_inv_sqrt A hB]
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  rw [hcong]
  nth_rw 2 [← hS_herm.eq]
  exact h1M_psd.mul_mul_conjTranspose_same S

end Congruence

/-! ### 3. Variational bounds and unit-sphere attainment -/

section Variational

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-- At any nonzero generalized eigenvector `A *ᵥ u = (μ : 𝕜) • (B *ᵥ u)` with `B.PosDef`,
the generalized Rayleigh quotient equals `μ`. -/
theorem IsHermitian.genRayleigh_eq_of_genEigenvec {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (hB : B.PosDef) {u : ι → 𝕜} (hu : u ≠ 0) {μ : ℝ}
    (heig : A *ᵥ u = (μ : 𝕜) • (B *ᵥ u)) :
    genRayleigh A B u = μ := by
  have hden : 0 < RCLike.re (star u ⬝ᵥ (B *ᵥ u)) := hB.re_dotProduct_pos hu
  have hcoe : ((RCLike.re (star u ⬝ᵥ (A *ᵥ u)) : ℝ) : 𝕜) =
      ((μ * RCLike.re (star u ⬝ᵥ (B *ᵥ u)) : ℝ) : 𝕜) := by
    conv_lhs =>
      rw [IsHermitian.coe_re_star_dotProduct_mulVec hA u, heig, dotProduct_smul, smul_eq_mul,
        ← IsHermitian.coe_re_star_dotProduct_mulVec hB.isHermitian u, ← RCLike.ofReal_mul]
  have hnum : RCLike.re (star u ⬝ᵥ (A *ᵥ u)) = μ * RCLike.re (star u ⬝ᵥ (B *ᵥ u)) :=
    RCLike.ofReal_injective hcoe
  rw [genRayleigh_def, hnum, mul_div_cancel_right₀ μ hden.ne']

/-- Sufficient optimality condition: if `u ≠ 0` is a generalized eigenvector
`A *ᵥ u = (μ : 𝕜) • (B *ᵥ u)` and `(μ : 𝕜) • B - A` is positive semidefinite, then `u`
maximizes `Matrix.genRayleigh A B` over all nonzero vectors. -/
theorem IsHermitian.isMaxOn_genRayleigh_of_genEigenvec {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.PosDef) {u : ι → 𝕜} (hu : u ≠ 0) {μ : ℝ}
    (heig : A *ᵥ u = (μ : 𝕜) • (B *ᵥ u))
    (hpsd : ((μ : 𝕜) • B - A).PosSemidef) :
    ∀ v : ι → 𝕜, v ≠ 0 → genRayleigh A B v ≤ genRayleigh A B u := by
  intro v hv
  rw [IsHermitian.genRayleigh_eq_of_genEigenvec hA hB hu heig, PosDef.genRayleigh_le_iff hB A hv μ]
  have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ (((μ : 𝕜) • B - A) *ᵥ v)) :=
    hpsd.re_dotProduct_nonneg v
  have hsub : RCLike.re (star v ⬝ᵥ (((μ : 𝕜) • B - A) *ᵥ v)) =
      μ * RCLike.re (star v ⬝ᵥ (B *ᵥ v)) - RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, map_sub,
      RCLike.re_ofReal_mul]
  linarith

/-- **Unit-sphere attainment of the generalized Rayleigh maximum**: for a Hermitian matrix `A`
and positive-definite matrix `B` on a nonempty finite index type, there exist a unit vector
`u : ι → 𝕜` (`‖WithLp.toLp 2 u‖ = 1`) and a real generalized eigenvalue `μ : ℝ` satisfying
`A *ᵥ u = (μ : 𝕜) • (B *ᵥ u)`, `genRayleigh A B u = μ`, and
`∀ v : ι → 𝕜, v ≠ 0 → genRayleigh A B v ≤ genRayleigh A B u`. -/
theorem IsHermitian.exists_unit_genEigenvec_isMaxOn_genRayleigh [Nonempty ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.PosDef) :
    ∃ (u : ι → 𝕜) (μ : ℝ),
      ‖WithLp.toLp 2 u‖ = 1 ∧
      A *ᵥ u = (μ : 𝕜) • (B *ᵥ u) ∧
      genRayleigh A B u = μ ∧
      ∀ v : ι → 𝕜, v ≠ 0 → genRayleigh A B v ≤ genRayleigh A B u := by
  classical
  set S : Matrix ι ι 𝕜 := CFC.sqrt B
  set M : Matrix ι ι 𝕜 := S⁻¹ * A * S⁻¹
  have hM : M.IsHermitian := IsHermitian.invSqrtMul hA
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ hM.eigenvalues Finset.univ_nonempty
  set μ : ℝ := hM.eigenvalues i₀
  have hle : ∀ i, hM.eigenvalues i ≤ μ := fun i ↦ hi₀ i (Finset.mem_univ i)
  set w : ι → 𝕜 := ⇑(hM.eigenvectorBasis i₀)
  have hw_eig : M *ᵥ w = (μ : 𝕜) • w := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hM.mulVec_eigenvectorBasis i₀
  have hw_ne : w ≠ 0 := by
    have hnorm : ‖WithLp.toLp 2 w‖ = 1 := by simp [w]
    intro hw0
    simp [hw0] at hnorm
  set u₀ : ι → 𝕜 := S⁻¹ *ᵥ w
  have hdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  have hSu₀ : S *ᵥ u₀ = w := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hw_ne (by rw [← hSu₀, h, mulVec_zero])
  have hu₀_eig : A *ᵥ u₀ = (μ : 𝕜) • (B *ᵥ u₀) := by
    dsimp only [M, S] at hw_eig
    dsimp only [S] at hSu₀
    rw [← hSu₀] at hw_eig
    exact (PosDef.genEigenvec_iff_inv_sqrt_mulVec A hB u₀ (μ : 𝕜)).2 hw_eig
  set r : ℝ := ‖WithLp.toLp 2 u₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦ hu₀_ne (by
    ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  set u : ι → 𝕜 := ((r⁻¹ : ℝ) : 𝕜) • u₀
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    have hlp : WithLp.toLp 2 u = ((r⁻¹ : ℝ) : 𝕜) • WithLp.toLp 2 u₀ := rfl
    rw [hlp, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr_pos),
      inv_mul_cancel₀ hr_pos.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hu_eig : A *ᵥ u = (μ : 𝕜) • (B *ᵥ u) := by
    rw [mulVec_smul, hu₀_eig, smul_comm, ← mulVec_smul]
  have hval : genRayleigh A B u = μ := IsHermitian.genRayleigh_eq_of_genEigenvec hA hB hu_ne hu_eig
  have hpsd : ((μ : 𝕜) • B - A).PosSemidef :=
    IsHermitian.posSemidef_smul_sub_of_eigenvalues_le hA hB hle
  exact ⟨u, μ, hu_norm, hu_eig, hval,
    IsHermitian.isMaxOn_genRayleigh_of_genEigenvec hA hB hu_ne hu_eig hpsd⟩

end Variational

/-! ### 4. Rank-one Hermitian generalized Rayleigh closed-form theorem -/

section RankOne

private lemma isHermitian_real_smul_vecMulVec {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (c : ℝ) (γ : ι → 𝕜) :
    (c • vecMulVec γ (star γ)).IsHermitian := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), IsHermitian, conjTranspose_smul,
    conjTranspose_vecMulVec, star_star, RCLike.star_def, RCLike.conj_ofReal]

private lemma mulVec_vecMulVec_eq {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (a b x : ι → R) :
    vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma re_star_dotProduct_rankOne_mulVec {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (c : ℝ) (γ u : ι → 𝕜) :
    RCLike.re (star u ⬝ᵥ ((c • vecMulVec γ (star γ)) *ᵥ u)) =
      c * ‖star u ⬝ᵥ γ‖ ^ 2 := by
  have hmul : star u ⬝ᵥ ((c • vecMulVec γ (star γ)) *ᵥ u) =
      ((c : 𝕜) * ((star (star u ⬝ᵥ γ)) * (star u ⬝ᵥ γ))) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, mulVec_vecMulVec_eq, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, star_dotProduct]
  have hsq : star (star u ⬝ᵥ γ) * (star u ⬝ᵥ γ) = ((‖star u ⬝ᵥ γ‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow]
  rw [hmul, hsq, ← RCLike.ofReal_mul, RCLike.ofReal_re]

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_cfcSqrt_mul_self_eq_inv {B : Matrix ι ι 𝕜} (hB : B.PosDef) :
    (CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹ = B⁻¹ := by
  have hdet : IsUnit (CFC.sqrt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc
    B * ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹)
      = (CFC.sqrt B * CFC.sqrt B) * ((CFC.sqrt B)⁻¹ * (CFC.sqrt B)⁻¹) := by rw [hsq]
    _ = CFC.sqrt B * (CFC.sqrt B * (CFC.sqrt B)⁻¹) * (CFC.sqrt B)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]

private lemma PosDef.inv_mulVec_ne_zero {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    {γ : ι → 𝕜} (hγ : γ ≠ 0) : B⁻¹ *ᵥ γ ≠ 0 := by
  intro h
  apply hγ
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  rw [← one_mulVec γ, ← Matrix.mul_nonsing_inv B hdet, ← mulVec_mulVec, h, mulVec_zero]

/-- **Rank-one generalized Rayleigh upper bound**: for `B.PosDef`, `0 ≤ c`, and any `γ : ι → 𝕜`,
`genRayleigh (c • vecMulVec γ (star γ)) B u ≤ c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ))` for all
`u ≠ 0`. -/
theorem PosDef.genRayleigh_rankOne_le {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (γ : ι → 𝕜) {u : ι → 𝕜} (hu : u ≠ 0) :
    genRayleigh (c • vecMulVec γ (star γ)) B u ≤ c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) := by
  rw [PosDef.genRayleigh_le_iff hB _ hu, re_star_dotProduct_rankOne_mulVec]
  set S : Matrix ι ι 𝕜 := CFC.sqrt B
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)).isHermitian
  have hdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  set x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (S *ᵥ u)
  set y : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (S⁻¹ *ᵥ γ)
  have hinner : ⟪x, y⟫_𝕜 = star u ⬝ᵥ γ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_mulVec, hS.eq,
      ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hx_sq : ‖x‖ ^ 2 = RCLike.re (star u ⬝ᵥ (B *ᵥ u)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
      star_mulVec, hS.eq, ← dotProduct_mulVec, mulVec_mulVec,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hy_sq : ‖y‖ ^ 2 = RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
      star_mulVec, (isHermitian_inv_cfcSqrt B).eq, ← dotProduct_mulVec, mulVec_mulVec,
      inv_cfcSqrt_mul_self_eq_inv hB]
  have hcs : ‖star u ⬝ᵥ γ‖ ^ 2 ≤
      RCLike.re (star u ⬝ᵥ (B *ᵥ u)) * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) := by
    rw [← hinner, ← hx_sq, ← hy_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) 2
  calc
    c * ‖star u ⬝ᵥ γ‖ ^ 2
      ≤ c * (RCLike.re (star u ⬝ᵥ (B *ᵥ u)) * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ))) :=
          mul_le_mul_of_nonneg_left hcs hc
    _ = c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) * RCLike.re (star u ⬝ᵥ (B *ᵥ u)) := by ring

/-- The vector `B⁻¹ *ᵥ γ` is a generalized eigenvector of `(c • vecMulVec γ (star γ), B)` with
eigenvalue `c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ))`. -/
theorem PosDef.isGenEigenvec_rankOne_inv_mulVec {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (c : ℝ) (γ : ι → 𝕜) :
    (c • vecMulVec γ (star γ)) *ᵥ (B⁻¹ *ᵥ γ) =
      ((c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) : ℝ) : 𝕜) • (B *ᵥ (B⁻¹ *ᵥ γ)) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hBinv : B *ᵥ (B⁻¹ *ᵥ γ) = γ := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [hBinv]
  conv_lhs =>
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, mulVec_vecMulVec_eq, smul_smul,
      ← IsHermitian.coe_re_star_dotProduct_mulVec hB.inv.isHermitian γ, ← RCLike.ofReal_mul]

/-- When `γ ≠ 0` and `B.PosDef`, `B⁻¹ *ᵥ γ` attains the exact rank-one generalized Rayleigh value
`c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ))`. -/
theorem PosDef.genRayleigh_rankOne_inv_mulVec {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (c : ℝ) {γ : ι → 𝕜} (hγ : γ ≠ 0) :
    genRayleigh (c • vecMulVec γ (star γ)) B (B⁻¹ *ᵥ γ) =
      c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) :=
  IsHermitian.genRayleigh_eq_of_genEigenvec (isHermitian_real_smul_vecMulVec c γ) hB
    (PosDef.inv_mulVec_ne_zero hB hγ) (PosDef.isGenEigenvec_rankOne_inv_mulVec hB c γ)

/-- When `γ ≠ 0` and `B.PosDef`, the L2-normalized vector
`(‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ)` has Euclidean norm `1`. -/
theorem PosDef.norm_inv_mulVec_unit {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    {γ : ι → 𝕜} (hγ : γ ≠ 0) :
    ‖WithLp.toLp 2 ((‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ))‖ = 1 := by
  have hu : B⁻¹ *ᵥ γ ≠ 0 := PosDef.inv_mulVec_ne_zero hB hγ
  set r : ℝ := ‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖
  have hr : 0 < r := norm_pos_iff.mpr fun h ↦ hu (by
    ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  have hlp : WithLp.toLp 2 ((r⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ)) =
      (r⁻¹ : 𝕜) • WithLp.toLp 2 (B⁻¹ *ᵥ γ) := rfl
  rw [hlp, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr, inv_mul_cancel₀ hr.ne']

/-- The L2-normalized vector `(‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ)` is a generalized
eigenvector of `(c • vecMulVec γ (star γ), B)` with eigenvalue
`c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ))`. -/
theorem PosDef.isGenEigenvec_rankOne_unit {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (c : ℝ) (γ : ι → 𝕜) :
    (c • vecMulVec γ (star γ)) *ᵥ ((‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ)) =
      ((c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) : ℝ) : 𝕜) •
        (B *ᵥ ((‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ))) := by
  rw [mulVec_smul, PosDef.isGenEigenvec_rankOne_inv_mulVec hB c γ, smul_comm, ← mulVec_smul]

/-- When `γ ≠ 0` and `B.PosDef`, the unit-norm vector
`(‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ)` attains the rank-one generalized Rayleigh
maximum `c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ))`. -/
theorem PosDef.genRayleigh_rankOne_unit {B : Matrix ι ι 𝕜} (hB : B.PosDef)
    (c : ℝ) {γ : ι → 𝕜} (hγ : γ ≠ 0) :
    genRayleigh (c • vecMulVec γ (star γ)) B
        ((‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖⁻¹ : 𝕜) • (B⁻¹ *ᵥ γ)) =
      c * RCLike.re (star γ ⬝ᵥ (B⁻¹ *ᵥ γ)) := by
  have hu : B⁻¹ *ᵥ γ ≠ 0 := PosDef.inv_mulVec_ne_zero hB hγ
  set r : ℝ := ‖WithLp.toLp 2 (B⁻¹ *ᵥ γ)‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h ↦ hu (by
    ext i; exact congrFun (congrArg WithLp.ofLp h) i)
  have hr_ne : (r⁻¹ : 𝕜) ≠ 0 := inv_ne_zero (RCLike.ofReal_ne_zero.mpr hr_pos.ne')
  rw [genRayleigh_smul _ _ _ hr_ne, PosDef.genRayleigh_rankOne_inv_mulVec hB c hγ]

end RankOne

/-! ### 5. Concrete `Fin 2` complex witness and sharpness counterexample -/

section Witnesses

/-- Concrete `Fin 2` complex Hermitian witness with non-real off-diagonal entries attaining its
maximum generalized Rayleigh quotient `3` on the unit sphere. -/
theorem exists_fin2_complex_genRayleigh_max :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) (μ : ℝ),
      A.IsHermitian ∧ B.PosDef ∧ Complex.im (A 0 1) ≠ 0 ∧ Complex.im (B 0 1) ≠ 0 ∧
      ‖WithLp.toLp 2 u‖ = 1 ∧ A *ᵥ u = (μ : ℂ) • (B *ᵥ u) ∧ genRayleigh A B u = μ ∧
      ∀ v : Fin 2 → ℂ, v ≠ 0 → genRayleigh A B v ≤ μ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![5, 4 * Complex.I; -4 * Complex.I, 5]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![2, Complex.I; -Complex.I, 2]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB : B.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hB_herm, fun x hx ↦ ?_⟩
    rw [Complex.pos_iff]
    refine ⟨?_, (hB_herm.im_star_dotProduct_mulVec_self x).symm⟩
    have hre : (star x ⬝ᵥ (B *ᵥ x)).re =
        Complex.normSq (x 0) + Complex.normSq (x 1) +
          Complex.normSq (x 0 + Complex.I * x 1) := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two, Complex.normSq_apply, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hre]
    have h01 : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      fin_cases i
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hi) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hi)
    linarith [Complex.normSq_nonneg (x 0 + Complex.I * x 1)]
  let u₀ : Fin 2 → ℂ := ![1, -Complex.I]
  let u : Fin 2 → ℂ := ((Real.sqrt 2)⁻¹ : ℂ) • u₀
  have hu₀_norm : ‖WithLp.toLp 2 u₀‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₀, Fin.sum_univ_two]
    norm_num
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    have hlp : WithLp.toLp 2 u = ((Real.sqrt 2)⁻¹ : ℂ) • WithLp.toLp 2 u₀ := rfl
    rw [hlp, norm_smul, hu₀_norm, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_mul_cancel₀ (by positivity)]
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hu₀_eig : A *ᵥ u₀ = (3 : ℂ) • (B *ᵥ u₀) := by
    ext i
    fin_cases i
    · simp [A, B, u₀, mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf
      rw [Complex.I_sq]
      norm_num
    · simp [A, B, u₀, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hu_eig : A *ᵥ u = (3 : ℂ) • (B *ᵥ u) := by
    dsimp [u]
    rw [mulVec_smul, hu₀_eig, smul_comm, ← mulVec_smul]
  have hpsd : ((3 : ℂ) • B - A).PosSemidef := by
    have hdiff : (3 : ℂ) • B - A = vecMulVec ![1, Complex.I] (star ![1, Complex.I]) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp [A, B, vecMulVec_apply]
          ring
    rw [hdiff]
    exact posSemidef_vecMulVec_self_star ![1, Complex.I]
  have hval : genRayleigh A B u = 3 :=
    IsHermitian.genRayleigh_eq_of_genEigenvec hA hB hu_ne hu_eig
  have hmax : ∀ v : Fin 2 → ℂ, v ≠ 0 → genRayleigh A B v ≤ 3 := fun v hv ↦ by
    simpa only [hval] using
      IsHermitian.isMaxOn_genRayleigh_of_genEigenvec hA hB hu_ne hu_eig hpsd v hv
  refine ⟨A, B, u, 3, hA, hB, ?_, ?_, hu_norm, hu_eig, hval, hmax⟩
  · simp [A]
  · simp [B]

/-- Sharpness counterexample for positive definiteness of `B`: for `A = 1` and the invertible
indefinite Hermitian matrix `B = diag(1, -1)`, `genRayleigh A B` is unbounded above even on
vectors with strictly positive denominator `RCLike.re (star u ⬝ᵥ (B *ᵥ u)) > 0`. -/
theorem exists_not_posDef_genRayleigh_unbounded {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.IsHermitian ∧ B.IsHermitian ∧ IsUnit B ∧ ¬ B.PosDef ∧
      ∀ M : ℝ, ∃ u : Fin 2 → 𝕜,
        u ≠ 0 ∧ 0 < RCLike.re (star u ⬝ᵥ (B *ᵥ u)) ∧ M < genRayleigh A B u := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, -1]
  have hA : A.IsHermitian := isHermitian_one
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_sq : B * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_unit : IsUnit B := ⟨⟨B, B, hB_sq, hB_sq⟩, rfl⟩
  have hB_not : ¬ B.PosDef := by
    intro hB
    have hdiag : (0 : 𝕜) < B 1 1 := hB.diag_pos
    have hre : (0 : ℝ) < RCLike.re (B 1 1) := (RCLike.pos_iff.mp hdiag).1
    simp [B] at hre
    linarith
  refine ⟨A, B, hA, hB_herm, hB_unit, hB_not, fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge M
  let u : Fin 2 → 𝕜 := ![(((k + 1 : ℕ) : ℝ) : 𝕜), ((k : ℝ) : 𝕜)]
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 : RCLike.re (u 0) = RCLike.re (0 : 𝕜) := congrArg RCLike.re (congrFun h 0)
    simp [u] at h0
    linarith
  have hnum_eq : star u ⬝ᵥ (A *ᵥ u) =
      ((((k + 1 : ℝ) ^ 2 + (k : ℝ) ^ 2) : ℝ) : 𝕜) := by
    simp [A, u, dotProduct, Fin.sum_univ_two]
    ring
  have hden_eq : star u ⬝ᵥ (B *ᵥ u) =
      ((((k + 1 : ℝ) ^ 2 - (k : ℝ) ^ 2) : ℝ) : 𝕜) := by
    simp [B, u, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    ring
  have hnum : RCLike.re (star u ⬝ᵥ (A *ᵥ u)) = (k + 1 : ℝ) ^ 2 + (k : ℝ) ^ 2 := by
    rw [hnum_eq, RCLike.ofReal_re]
  have hden : RCLike.re (star u ⬝ᵥ (B *ᵥ u)) = 2 * (k : ℝ) + 1 := by
    rw [hden_eq, RCLike.ofReal_re]
    ring
  have hden_pos : 0 < RCLike.re (star u ⬝ᵥ (B *ᵥ u)) := by
    rw [hden]; positivity
  have hden_pos' : 0 < 2 * (k : ℝ) + 1 := by positivity
  refine ⟨u, hu_ne, hden_pos, ?_⟩
  rw [genRayleigh_def, hnum, hden, lt_div_iff₀ hden_pos']
  nlinarith [hk]

end Witnesses

end PaperLib.Matrix
