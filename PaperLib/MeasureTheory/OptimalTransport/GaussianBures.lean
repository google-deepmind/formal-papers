module

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Degenerate Gaussian Bures–Wasserstein Distance, Contraction Couplings, and the Gelbrich Bound

General (possibly singular) multivariate Gaussian quadratic Wasserstein (`W_2`) theory and the
Gelbrich lower bound on `EuclideanSpace ℝ ι`, extending
`TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two` from `PosDef × PosSemidef` to arbitrary
`PosSemidef × PosSemidef` covariance matrices directly via generalized Schur complements and
`Matrix.covariancePseudoInverse` (without regularization limits).

## Main declarations

- **Block PSD contraction & Bures algebra**: `exists_contraction_of_posSemidef_fromBlocks`,
  `exists_contraction_sqrt_of_posSemidef_fromBlocks`,
  `abs_trace_le_nuclearNorm_of_posSemidef_fromBlocks`,
  `abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks`, `gaussianWassersteinSq_nonneg_of_posSemidef`,
  `gaussianWassersteinSq_comm`, `gaussianWassersteinSq_self`.
- **Gelbrich lower bound**: `posSemidef_fromBlocks_covMatrix_of_isCoupling`,
  `abs_trace_crossCovMatrix_le_trace_sqrt`, `integral_norm_sub_sq_eq_of_isCoupling`,
  `wassersteinEDist_two_ne_top_of_memLp`, `gelbrich_le_integral_norm_sub_sq`,
  `gelbrich_eq_integral_norm_sub_sq_iff`, `gelbrich_le_wassersteinEDist_sq`,
  `gelbrich_sqrt_le_wassersteinEDist`, `gelbrich_le_wassersteinEDist_toReal_sq`,
  `gelbrich_le_wassersteinEDist_sq_of_hasFiniteMoment`.
- **White-noise, factor, and orthogonal couplings**: `gaussianWhiteNoisePair`,
  `gaussianWhiteNoisePair_def`, `isCoupling_gaussianWhiteNoisePair`,
  `crossSecondMomentMatrix_gaussianWhiteNoisePair`,
  `crossSecondMomentMatrix_gaussianWhiteNoisePair_swap`, `gaussianFactorCoupling`,
  `gaussianFactorCoupling_def`, `isCoupling_map_factor`, `isCoupling_gaussianFactorCoupling`,
  `integral_norm_sub_sq_map_factor`, `integral_norm_sub_sq_gaussianFactorCoupling`,
  `gaussianOrthogonalCoupling`, `gaussianOrthogonalCoupling_def`,
  `map_pair_orthogonal_stdGaussian_eq_gaussianWhiteNoisePair`,
  `gaussianOrthogonalCoupling_eq_gaussianFactorCoupling`, `isCoupling_gaussianOrthogonalCoupling`,
  `integral_norm_sub_sq_gaussianOrthogonalCoupling`.
- **Degenerate Gaussian `W_2` formula & optimality**:
  `wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef`,
  `wassersteinEDist_two_multivariateGaussian_of_posSemidef`,
  `wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef`,
  `wassersteinEDist_sq_multivariateGaussian_mul_transpose`,
  `wassersteinEDist_toReal_sq_multivariateGaussian_mul_transpose`,
  `isOptimalCoupling_map_factor_iff`, `isOptimalCoupling_gaussianFactorCoupling_iff`,
  `isOptimalCoupling_gaussianOrthogonalCoupling_iff`,
  `exists_isOptimalCoupling_gaussianFactorCoupling`,
  `isLeast_integral_norm_sub_sq_gaussianOrthogonalCoupling`,
  `wassersteinEDist_two_multivariateGaussian_minimalCholesky_rpow_two`,
  `exists_orthogonal_minimalCholesky_isOptimalCoupling`.
- **Non-vacuity & sharpness witnesses (`Fin 2`)**:
  `wassersteinEDist_two_rankOne_orthogonal_fin_two`, `strict_gelbrich_gap_fin_two`,
  `gaussianFactorCoupling_transpose_sharpness_fin_two`.

## Transpose convention

For the joint Gaussian white-noise coupling with covariance `fromBlocks 1 P Pᵀ 1` (`‖P‖_op ≤ 1`),
`E[ε_X ε_Yᵀ] = P` and `E[ε_Y ε_Xᵀ] = Pᵀ`. Hence `gaussianFactorCoupling m₁ m₂ L M P` has squared
cost involving `(Lᵀ * M * Pᵀ).trace` and is optimal iff `Pᵀ ∈ Matrix.traceMaximizerSet (Lᵀ * M)`.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder

namespace MeasureTheory

/-! ### 1. Block PSD Contraction Factorization and Bures Algebra -/

section BlockContraction

private lemma posSemidef_self_mul_transpose {m n : Type*} [Fintype n]
    (L : Matrix m n ℝ) : (L * Lᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose L

private lemma posSemidef_fromBlocks_topLeft {m p : Type*} {A : Matrix m m ℝ} {B : Matrix p p ℝ}
    {C : Matrix m p ℝ} (h : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) : A.PosSemidef := by
  convert h.submatrix Sum.inl using 1; ext i j; simp

private lemma posSemidef_fromBlocks_botRight {m p : Type*} {A : Matrix m m ℝ} {B : Matrix p p ℝ}
    {C : Matrix m p ℝ} (h : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) : B.PosSemidef := by
  convert h.submatrix Sum.inr using 1; ext i j; simp

open scoped Matrix.Norms.L2Operator in
/-- **Block PSD contraction factorization**: if `fromBlocks (L * Lᵀ) C Cᵀ (M * Mᵀ)` is positive
semidefinite for arbitrary rectangular `L, M`, then `∃ P, ‖P‖ ≤ 1 ∧ C = L * P * Mᵀ`. -/
theorem exists_contraction_of_posSemidef_fromBlocks {m n p q : Type*}
    [Finite m] [Fintype n] [Finite p] [Fintype q] [DecidableEq q]
    (L : Matrix m n ℝ) (M : Matrix p q ℝ) {C : Matrix m p ℝ}
    (h : (Matrix.fromBlocks (L * Lᵀ) C Cᵀ (M * Mᵀ)).PosSemidef) :
    ∃ P : Matrix n q ℝ, ‖P‖ ≤ 1 ∧ C = L * P * Mᵀ := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite p; classical
  set A := L * Lᵀ; set B := M * Mᵀ
  set Ai := A.covariancePseudoInverse; set Bi := B.covariancePseudoInverse
  have hAit : Aiᵀ = Ai := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_covariancePseudoInverse A).isHermitian.eq
  have hBit : Biᵀ = Bi := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_covariancePseudoInverse B).isHermitian.eq
  have hpenA : Ai * A * Ai = Ai := Matrix.covariancePseudoInverse_mul_self_mul A
  have hpenB : Bi * B * Bi = Bi := Matrix.covariancePseudoInverse_mul_self_mul B
  have hCB : C * Bi * B = C := by
    have h1 := h.toBlocks₁₂_mul_covariancePseudoInverse_mul
    rwa [show (Matrix.fromBlocks A C Cᵀ B).toBlocks₁₂ = C by ext i j; rfl,
      show (Matrix.fromBlocks A C Cᵀ B).toBlocks₂₂ = B by ext i j; rfl] at h1
  have hAC : A * Ai * C = C := by
    have hswap : (Matrix.fromBlocks B Cᵀ C A).PosSemidef := by
      convert h.submatrix Sum.swap using 1; ext (i | i) (j | j) <;> simp
    have h1 := hswap.toBlocks₁₂_mul_covariancePseudoInverse_mul
    rw [show (Matrix.fromBlocks B Cᵀ C A).toBlocks₁₂ = Cᵀ by ext i j; rfl,
      show (Matrix.fromBlocks B Cᵀ C A).toBlocks₂₂ = A by ext i j; rfl] at h1
    have h2 := congrArg Matrix.transpose h1
    change (Cᵀ * Ai * A)ᵀ = Cᵀᵀ at h2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hAit,
      show Aᵀ = A by simp [A]] at h2
    rwa [← Matrix.mul_assoc] at h2
  let P : Matrix n q ℝ := Lᵀ * Ai * C * Bi * M
  refine ⟨P, ?_, by calc C = A * Ai * (C * Bi * B) := by rw [hCB, hAC]
    _ = L * P * Mᵀ := by simp only [A, B, P, Matrix.mul_assoc]⟩
  rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  set Q := Mᵀ * Bi * M
  have hQt : Qᵀ = Q := by simp [Q, Matrix.transpose_mul, hBit, Matrix.mul_assoc]
  have hQq : Q * Q = Q := by
    calc Q * Q = Mᵀ * (Bi * B * Bi) * M := by simp only [Q, B, Matrix.mul_assoc]
      _ = Q := by rw [hpenB]
  have hproj : (1 - Q).PosSemidef := by
    have heq : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
        hQt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQq]
      simp only [Matrix.one_mul, Matrix.mul_one]; abel
    rw [← heq]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
  have hPtP : Pᵀ * P = Mᵀ * Bi * Cᵀ * Ai * C * Bi * M := by
    have hPt : Pᵀ = Mᵀ * Bi * Cᵀ * Ai * L := by
      simp [P, Matrix.transpose_mul, hAit, hBit, Matrix.mul_assoc]
    calc Pᵀ * P = Mᵀ * Bi * Cᵀ * (Ai * A * Ai) * C * Bi * M := by
          rw [hPt]; simp only [P, A, Matrix.mul_assoc]
      _ = Mᵀ * Bi * Cᵀ * Ai * C * Bi * M := by rw [hpenA]
  have hschur : (B - Cᵀ * Ai * C).PosSemidef := by
    have h' : (Matrix.fromBlocks A C Cᴴ B).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h'.schur_complement₁₁_covariancePseudoInverse
  have hconj : (Q - Pᵀ * P).PosSemidef := by
    have heq : (Mᵀ * Bi) * (B - Cᵀ * Ai * C) * (Mᵀ * Bi)ᴴ = Q - Pᵀ * P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hBit, Matrix.mul_sub, Matrix.sub_mul, hPtP,
        show (Mᵀ * Bi) * B * (Bi * M) = Q by
          calc (Mᵀ * Bi) * B * (Bi * M) = Mᵀ * (Bi * B * Bi) * M := by simp only [Matrix.mul_assoc]
            _ = Q := by rw [hpenB]]
      simp only [Matrix.mul_assoc]
    rw [← heq]; exact hschur.mul_mul_conjTranspose_same (Mᵀ * Bi)
  rw [show (1 : Matrix q q ℝ) - Pᵀ * P = (1 - Q) + (Q - Pᵀ * P) by abel]
  exact hproj.add hconj

/-- **Cross-trace nuclear norm bound**: if `fromBlocks (L * Lᵀ) C Cᵀ (M * Mᵀ)` is positive
semidefinite, then `|C.trace| ≤ Matrix.nuclearNorm (Lᵀ * M)`. -/
theorem abs_trace_le_nuclearNorm_of_posSemidef_fromBlocks {m n q : Type*}
    [Fintype m] [Fintype n] [Fintype q] [DecidableEq q]
    (L : Matrix m n ℝ) (M : Matrix m q ℝ) {C : Matrix m m ℝ}
    (h : (Matrix.fromBlocks (L * Lᵀ) C Cᵀ (M * Mᵀ)).PosSemidef) :
    |C.trace| ≤ Matrix.nuclearNorm (Lᵀ * M) := by
  classical
  obtain ⟨P, hP, rfl⟩ := exists_contraction_of_posSemidef_fromBlocks L M h
  have hnuc : Matrix.nuclearNorm (Mᵀ * L) = Matrix.nuclearNorm (Lᵀ * M) := by
    rw [← Matrix.nuclearNorm_transpose (Lᵀ * M), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.trace_mul_comm (L * P) Mᵀ, ← Matrix.mul_assoc, ← hnuc]
  exact Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one hP

section SqrtHelpers
attribute [local instance] Classical.decEq

private lemma sqrt_transpose_eq {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma sqrt_mul_transpose_self {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [sqrt_transpose_eq]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg

open scoped Matrix.Norms.L2Operator in
/-- **Square-root contraction factorization**: if `fromBlocks A C Cᵀ B` is positive semidefinite,
then there exists a contraction `P` (`‖P‖ ≤ 1`) with `C = CFC.sqrt A * P * CFC.sqrt B`. -/
theorem exists_contraction_sqrt_of_posSemidef_fromBlocks {m p : Type*} [Fintype m] [Fintype p]
    {A : Matrix m m ℝ} {B : Matrix p p ℝ} {C : Matrix m p ℝ}
    (h : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) :
    ∃ P : Matrix m p ℝ, ‖P‖ ≤ 1 ∧ C = CFC.sqrt A * P * CFC.sqrt B := by
  have hA := sqrt_mul_transpose_self (posSemidef_fromBlocks_topLeft h)
  have hB := sqrt_mul_transpose_self (posSemidef_fromBlocks_botRight h)
  obtain ⟨P, hP, hC⟩ := exists_contraction_of_posSemidef_fromBlocks (CFC.sqrt A) (CFC.sqrt B)
    (show (Matrix.fromBlocks (CFC.sqrt A * (CFC.sqrt A)ᵀ) C Cᵀ
      (CFC.sqrt B * (CFC.sqrt B)ᵀ)).PosSemidef by rwa [hA, hB])
  exact ⟨P, hP, by simpa only [sqrt_transpose_eq] using hC⟩

/-- **Cross-trace Bures square-root bound**: if `fromBlocks A C Cᵀ B` is positive semidefinite,
then `|C.trace| ≤ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace`. -/
theorem abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks {m : Type*} [Fintype m]
    {A B C : Matrix m m ℝ} (h : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) :
    |C.trace| ≤ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := by
  have hA := sqrt_mul_transpose_self (posSemidef_fromBlocks_topLeft h)
  have hB := sqrt_mul_transpose_self (posSemidef_fromBlocks_botRight h)
  have hbound := abs_trace_le_nuclearNorm_of_posSemidef_fromBlocks (CFC.sqrt A) (CFC.sqrt B)
    (show (Matrix.fromBlocks (CFC.sqrt A * (CFC.sqrt A)ᵀ) C Cᵀ
      (CFC.sqrt B * (CFC.sqrt B)ᵀ)).PosSemidef by rwa [hA, hB])
  have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm (CFC.sqrt A) (CFC.sqrt B)
  rw [hA, hB] at hbr; rwa [← hbr] at hbound

end SqrtHelpers

section BuresAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Nonnegativity of `TauCeti.gaussianWassersteinSq` for arbitrary PSD covariances**. -/
theorem gaussianWassersteinSq_nonneg_of_posSemidef {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (m₁ m₂ : EuclideanSpace ℝ ι) :
    0 ≤ TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  open scoped Matrix.Norms.Frobenius in
  rw [← sqrt_mul_transpose_self hS₁, ← sqrt_mul_transpose_self hS₂,
    Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm]
  linarith [sq_nonneg ‖m₁ - m₂‖,
    Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq (CFC.sqrt S₁) (CFC.sqrt S₂)]

/-- **Symmetry of `TauCeti.gaussianWassersteinSq` for arbitrary PSD covariances**. -/
theorem gaussianWassersteinSq_comm {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (m₁ m₂ : EuclideanSpace ℝ ι) :
    TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ = TauCeti.gaussianWassersteinSq m₂ m₁ S₂ S₁ := by
  rw [← sqrt_mul_transpose_self hS₁, ← sqrt_mul_transpose_self hS₂,
    Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm,
    Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm, norm_sub_rev,
    ← Matrix.nuclearNorm_transpose ((CFC.sqrt S₁)ᵀ * CFC.sqrt S₂), Matrix.transpose_mul,
    Matrix.transpose_transpose]; ring

/-- `TauCeti.gaussianWassersteinSq` vanishes on the diagonal for every PSD covariance matrix. -/
@[simp]
theorem gaussianWassersteinSq_self {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (m : EuclideanSpace ℝ ι) : TauCeti.gaussianWassersteinSq m m S S = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← sqrt_mul_transpose_self hS, Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  have hpsd : ((CFC.sqrt S)ᵀ * CFC.sqrt S).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (CFC.sqrt S)
  rw [Matrix.nuclearNorm_of_posSemidef hpsd,
    ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self (CFC.sqrt S)]; ring

end BuresAlgebra

end BlockContraction

/-! ### 2. Gelbrich Lower Bound for General Finite-Second-Moment Measures -/

section GelbrichBound

private lemma isProb_of_isCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) : IsProbabilityMeasure π := ⟨by
  calc π Set.univ = π.fst Set.univ := (Measure.map_apply measurable_fst MeasurableSet.univ).symm
    _ = 1 := by rw [hπ.fst_eq, measure_univ]⟩

private lemma integral_coord_eq {α : Type*} [Fintype α] {μ : Measure (EuclideanSpace ℝ α)}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (k : α) : (∫ x, x ∂μ) k = ∫ x, x k ∂μ := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hμ.integrable one_le_two)).symm

private lemma secondMoment_centered_fst {α β : Type*} [Fintype α]
    {μ : Measure (EuclideanSpace ℝ α)} {ν : Measure (EuclideanSpace ℝ β)} [IsFiniteMeasure μ]
    {π : Measure (EuclideanSpace ℝ α × EuclideanSpace ℝ β)}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) :
    secondMomentMatrix π (fun z ↦ z.1 - ∫ x, x ∂μ) = TauCeti.covMatrix μ := by
  ext i j; rw [secondMomentMatrix_apply, TauCeti.covMatrix_apply, covariance]
  simpa only [PiLp.sub_apply, integral_coord_eq hμ] using hπ.integral_comp_fst
    (f := fun x : EuclideanSpace ℝ α ↦ (x i - (∫ y, y ∂μ) i) * (x j - (∫ y, y ∂μ) j)) (by fun_prop)

private lemma secondMoment_centered_snd {α β : Type*} [Fintype β]
    {μ : Measure (EuclideanSpace ℝ α)} {ν : Measure (EuclideanSpace ℝ β)} [IsFiniteMeasure ν]
    {π : Measure (EuclideanSpace ℝ α × EuclideanSpace ℝ β)}
    (hπ : TauCeti.IsCoupling π μ ν) (hν : MemLp id 2 ν) :
    secondMomentMatrix π (fun z ↦ z.2 - ∫ y, y ∂ν) = TauCeti.covMatrix ν := by
  ext i j; rw [secondMomentMatrix_apply, TauCeti.covMatrix_apply, covariance]
  simpa only [PiLp.sub_apply, integral_coord_eq hν] using hπ.integral_comp_snd
    (f := fun y : EuclideanSpace ℝ β ↦ (y i - (∫ w, w ∂ν) i) * (y j - (∫ w, w ∂ν) j)) (by fun_prop)

private lemma crossSecondMoment_centered_eq_crossCov {α β : Type*} [Fintype α] [Fintype β]
    {μ : Measure (EuclideanSpace ℝ α)} {ν : Measure (EuclideanSpace ℝ β)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Measure (EuclideanSpace ℝ α × EuclideanSpace ℝ β)}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    crossSecondMomentMatrix π (fun z ↦ z.1 - ∫ x, x ∂μ) (fun z ↦ z.2 - ∫ y, y ∂ν) =
      crossCovMatrix π Prod.fst Prod.snd := by
  ext i j
  have hm₁ : (∫ x, x ∂μ) i = ∫ z, z.1 i ∂π := by
    rw [integral_coord_eq hμ, hπ.integral_comp_fst (f := fun x : EuclideanSpace ℝ α ↦ x i)
      (by fun_prop)]
  have hm₂ : (∫ y, y ∂ν) j = ∫ z, z.2 j ∂π := by
    rw [integral_coord_eq hν, hπ.integral_comp_snd (f := fun y : EuclideanSpace ℝ β ↦ y j)
      (by fun_prop)]
  simp only [crossSecondMomentMatrix_apply, crossCovMatrix_apply, covariance, PiLp.sub_apply,
    hm₁, hm₂]

variable {ι : Type*} [Fintype ι] {μ ν : Measure (EuclideanSpace ℝ ι)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}

/-- For any coupling `π` of finite-second-moment probability measures `μ, ν`, the joint `2 × 2`
block covariance matrix `fromBlocks (covMatrix μ) C Cᵀ (covMatrix ν)` is positive semidefinite. -/
theorem posSemidef_fromBlocks_covMatrix_of_isCoupling
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (Matrix.fromBlocks (TauCeti.covMatrix μ) (crossCovMatrix π Prod.fst Prod.snd)
      (crossCovMatrix π Prod.fst Prod.snd)ᵀ (TauCeti.covMatrix ν)).PosSemidef := by
  have _ := isProb_of_isCoupling hπ
  have hX₀ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - ∫ x, x ∂μ) 2 π :=
    (hμ.comp_measurePreserving hπ.measurePreserving_fst).sub (memLp_const (∫ x, x ∂μ))
  have hY₀ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 - ∫ y, y ∂ν) 2 π :=
    (hν.comp_measurePreserving hπ.measurePreserving_snd).sub (memLp_const (∫ y, y ∂ν))
  have hblk := posSemidef_fromBlocks_secondMoment hX₀ hY₀
  have h12 := crossSecondMoment_centered_eq_crossCov hπ hμ hν
  have h21 : crossSecondMomentMatrix π
      (fun z ↦ z.2 - ∫ y, y ∂ν) (fun z ↦ z.1 - ∫ x, x ∂μ) =
      (crossCovMatrix π Prod.fst Prod.snd)ᵀ := by rw [← crossSecondMomentMatrix_transpose, h12]
  rwa [secondMoment_centered_fst hπ hμ, secondMoment_centered_snd hπ hν, h12, h21] at hblk

section CrossTrace
attribute [local instance] Classical.decEq

/-- **Cross-covariance trace upper bound**:
`|tr (Cov_π(X, Y))| ≤ tr (√(√(Cov μ) · Cov ν · √(Cov μ)))`. -/
theorem abs_trace_crossCovMatrix_le_trace_sqrt
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    |(crossCovMatrix π Prod.fst Prod.snd).trace| ≤
      (CFC.sqrt (CFC.sqrt (TauCeti.covMatrix μ) * TauCeti.covMatrix ν *
        CFC.sqrt (TauCeti.covMatrix μ))).trace :=
  abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks
    (posSemidef_fromBlocks_covMatrix_of_isCoupling hπ hμ hν)

end CrossTrace

/-- **Exact quadratic cost decomposition** for any coupling `π` of `μ, ν`. -/
theorem integral_norm_sub_sq_eq_of_isCoupling
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π =
      ‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ^ 2 + (TauCeti.covMatrix μ).trace +
        (TauCeti.covMatrix ν).trace - 2 * (crossCovMatrix π Prod.fst Prod.snd).trace := by
  classical
  have _ := isProb_of_isCoupling hπ
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 π :=
    hμ.comp_measurePreserving hπ.measurePreserving_fst
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 π :=
    hν.comp_measurePreserving hπ.measurePreserving_snd
  have hm₁ : ∫ z, z.1 ∂π = ∫ x, x ∂μ := by
    simpa only [id_eq] using hπ.integral_comp_fst (f := id) aestronglyMeasurable_id
  have hm₂ : ∫ z, z.2 ∂π = ∫ y, y ∂ν := by
    simpa only [id_eq] using hπ.integral_comp_snd (f := id) aestronglyMeasurable_id
  have hcent := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered hfst hsnd
  rw [hm₁, hm₂] at hcent
  have hX₀ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - ∫ x, x ∂μ) 2 π :=
    hfst.sub (memLp_const (∫ x, x ∂μ))
  have hY₀ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 - ∫ y, y ∂ν) 2 π :=
    hsnd.sub (memLp_const (∫ y, y ∂ν))
  have hquad := integral_norm_mulVec_sub_sq hX₀ hY₀ (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one, Matrix.one_mul] at hquad
  have h21 : (crossSecondMomentMatrix π
      (fun z ↦ z.2 - ∫ y, y ∂ν) (fun z ↦ z.1 - ∫ x, x ∂μ)).trace =
      (crossCovMatrix π Prod.fst Prod.snd).trace := by
    rw [← crossSecondMomentMatrix_transpose,
      crossSecondMoment_centered_eq_crossCov hπ hμ hν, Matrix.trace_transpose]
  rw [secondMoment_centered_fst hπ hμ, secondMoment_centered_snd hπ hν, h21] at hquad
  rw [hcent, hquad]; ring

/-- Two finite-second-moment probability measures on `EuclideanSpace ℝ ι` have finite `W_2`. -/
theorem wassersteinEDist_two_ne_top_of_memLp (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.wassersteinEDist 2 μ ν ≠ ∞ := by
  have hπ := TauCeti.isCoupling_prod μ ν
  have hsub := (hμ.comp_measurePreserving hπ.measurePreserving_fst).sub
    (hν.comp_measurePreserving hπ.measurePreserving_snd)
  have hlt : eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2) 2
      (μ.prod ν) < ∞ := by
    rw [eLpNorm_congr_eNorm_ae (g := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2)
      (by fun_prop) (by fun_prop) (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])]
    exact hsub.eLpNorm_lt_top
  exact ((TauCeti.wassersteinEDist_le hπ 2).trans_lt hlt).ne

variable [DecidableEq ι]

/-- **Gelbrich lower bound (coupling form)**. -/
theorem gelbrich_le_integral_norm_sub_sq
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
  rw [TauCeti.gaussianWassersteinSq_def, integral_norm_sub_sq_eq_of_isCoupling hπ hμ hν]
  linarith [(le_abs_self _).trans (abs_trace_crossCovMatrix_le_trace_sqrt hπ hμ hν)]

/-- **Equality characterization in the Gelbrich bound**. -/
theorem gelbrich_eq_integral_norm_sub_sq_iff
    (hπ : TauCeti.IsCoupling π μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
          (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) ↔
      (crossCovMatrix π Prod.fst Prod.snd).trace =
        (CFC.sqrt (CFC.sqrt (TauCeti.covMatrix μ) * TauCeti.covMatrix ν *
          CFC.sqrt (TauCeti.covMatrix μ))).trace := by
  rw [TauCeti.gaussianWassersteinSq_def, integral_norm_sub_sq_eq_of_isCoupling hπ hμ hν]
  constructor <;> intro h <;> linarith

/-- **Gelbrich lower bound (`ENNReal` squared form)**. -/
theorem gelbrich_le_wassersteinEDist_sq (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ENNReal.ofReal (TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν)) ≤
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
    TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hsub := (hμ.comp_measurePreserving hπ.measurePreserving_fst).sub
    (hν.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have heq : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂π =
      ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
  rw [heq]; exact ENNReal.ofReal_le_ofReal (gelbrich_le_integral_norm_sub_sq hπ hμ hν)

/-- **Gelbrich lower bound (`ENNReal` distance form)**. -/
theorem gelbrich_sqrt_le_wassersteinEDist (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν))) ≤ TauCeti.wassersteinEDist 2 μ ν := by
  have hnn := gaussianWassersteinSq_nonneg_of_posSemidef
    (TauCeti.posSemidef_covMatrix μ hμ) (TauCeti.posSemidef_covMatrix ν hν)
    (∫ x, x ∂μ) (∫ y, y ∂ν)
  calc ENNReal.ofReal (Real.sqrt _)
      = ENNReal.ofReal (TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
          (TauCeti.covMatrix μ) (TauCeti.covMatrix ν)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
    _ ≤ (TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (gelbrich_le_wassersteinEDist_sq hμ hν) (by norm_num)
    _ = TauCeti.wassersteinEDist 2 μ ν := by rw [← ENNReal.rpow_mul]; norm_num

/-- **Gelbrich lower bound (real squared form)**. -/
theorem gelbrich_le_wassersteinEDist_toReal_sq (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hpow : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) =
      ENNReal.ofReal ((TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2) := by
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (wassersteinEDist_two_ne_top_of_memLp hμ hν)]
  have hle := gelbrich_le_wassersteinEDist_sq hμ hν; rw [hpow] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle

/-- **Gelbrich lower bound (`HasFiniteMoment 2` form)**. -/
theorem gelbrich_le_wassersteinEDist_sq_of_hasFiniteMoment
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    ENNReal.ofReal (TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν)) ≤
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) :=
  gelbrich_le_wassersteinEDist_sq hμ.memLp_id hν.memLp_id

end GelbrichBound

/-! ### 3. Gaussian White-Noise, Factor, and Orthogonal Couplings -/

section WhiteNoisePair
variable {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]

/-- Joint centered Gaussian white-noise coupling on `EuclideanSpace ℝ κ × EuclideanSpace ℝ τ` with
block covariance `fromBlocks 1 P Pᵀ 1` (`E[ε_X ε_Yᵀ] = P`, `E[ε_Y ε_Xᵀ] = Pᵀ` when `‖P‖_op ≤ 1`). -/
def gaussianWhiteNoisePair (P : Matrix κ τ ℝ) :
    Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ τ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (κ ⊕ τ))
    (Matrix.fromBlocks (1 : Matrix κ κ ℝ) P Pᵀ (1 : Matrix τ τ ℝ))).map
    EuclideanSpace.sumEquivProd

/-- Definitional expansion of `gaussianWhiteNoisePair`. -/
theorem gaussianWhiteNoisePair_def (P : Matrix κ τ ℝ) :
    gaussianWhiteNoisePair P =
      (multivariateGaussian (0 : EuclideanSpace ℝ (κ ⊕ τ))
        (Matrix.fromBlocks (1 : Matrix κ κ ℝ) P Pᵀ (1 : Matrix τ τ ℝ))).map
        EuclideanSpace.sumEquivProd := rfl

instance instIsProbabilityMeasureGaussianWhiteNoisePair (P : Matrix κ τ ℝ) :
    IsProbabilityMeasure (gaussianWhiteNoisePair P) := by
  rw [gaussianWhiteNoisePair_def]; infer_instance

instance instIsGaussianGaussianWhiteNoisePair (P : Matrix κ τ ℝ) :
    IsGaussian (gaussianWhiteNoisePair P) := by
  rw [gaussianWhiteNoisePair_def]
  change IsGaussian ((multivariateGaussian _ _).map (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (κ ⊕ τ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ τ))
  infer_instance

open scoped Matrix.Norms.L2Operator in
/-- When `‖P‖ ≤ 1`, `gaussianWhiteNoisePair P` couples `stdGaussian` and `stdGaussian`. -/
theorem isCoupling_gaussianWhiteNoisePair {P : Matrix κ τ ℝ} (hP : ‖P‖ ≤ 1) :
    TauCeti.IsCoupling (gaussianWhiteNoisePair P)
      (stdGaussian (EuclideanSpace ℝ κ)) (stdGaussian (EuclideanSpace ℝ τ)) := by
  have hpsd := (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one P).mpr hP
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, gaussianWhiteNoisePair_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hpsd Sum.inl]
    convert multivariateGaussian_zero_one (ι := κ) using 2 <;> ext <;> simp
  · rw [Measure.snd, gaussianWhiteNoisePair_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun t ↦ x (Sum.inr t)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hpsd Sum.inr]
    convert multivariateGaussian_zero_one (ι := τ) using 2 <;> ext <;> simp

open scoped Matrix.Norms.L2Operator in
/-- Under `gaussianWhiteNoisePair P` (`‖P‖ ≤ 1`), `E[ε_X ε_Yᵀ] = P`. -/
theorem crossSecondMomentMatrix_gaussianWhiteNoisePair {P : Matrix κ τ ℝ} (hP : ‖P‖ ≤ 1) :
    crossSecondMomentMatrix (gaussianWhiteNoisePair P) Prod.fst Prod.snd = P := by
  have hpsd := (Matrix.posSemidef_fromBlocks_one_iff_opNorm_le_one P).mpr hP
  ext i j
  rw [crossSecondMomentMatrix_apply, gaussianWhiteNoisePair_def,
    integral_map EuclideanSpace.sumEquivProd.continuous.aemeasurable (by fun_prop)]
  have hentry := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (κ ⊕ τ)))
    hpsd (Sum.inl i) (Sum.inr j)
  have hm₁ : ∫ x : EuclideanSpace ℝ (κ ⊕ τ), x (Sum.inl i) ∂multivariateGaussian 0
      (Matrix.fromBlocks (1 : Matrix κ κ ℝ) P Pᵀ (1 : Matrix τ τ ℝ)) = 0 := by simp
  have hm₂ : ∫ x : EuclideanSpace ℝ (κ ⊕ τ), x (Sum.inr j) ∂multivariateGaussian 0
      (Matrix.fromBlocks (1 : Matrix κ κ ℝ) P Pᵀ (1 : Matrix τ τ ℝ)) = 0 := by simp
  rw [covariance, hm₁, hm₂] at hentry
  simp only [sub_zero, Matrix.fromBlocks_apply₁₂] at hentry
  exact (integral_congr_ae (.of_forall fun _ ↦ rfl)).trans hentry

open scoped Matrix.Norms.L2Operator in
/-- Under `gaussianWhiteNoisePair P` (`‖P‖ ≤ 1`), `E[ε_Y ε_Xᵀ] = Pᵀ`. -/
theorem crossSecondMomentMatrix_gaussianWhiteNoisePair_swap {P : Matrix κ τ ℝ} (hP : ‖P‖ ≤ 1) :
    crossSecondMomentMatrix (gaussianWhiteNoisePair P) Prod.snd Prod.fst = Pᵀ := by
  rw [← crossSecondMomentMatrix_transpose, crossSecondMomentMatrix_gaussianWhiteNoisePair hP]

end WhiteNoisePair

section FactorAndOrthogonalCouplings

private lemma secondMoment_stdGaussian_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {π : Measure (EuclideanSpace ℝ α × EuclideanSpace ℝ β)}
    (hπ : TauCeti.IsCoupling π (stdGaussian (EuclideanSpace ℝ α))
      (stdGaussian (EuclideanSpace ℝ β))) : secondMomentMatrix π Prod.fst = 1 := by
  have hs := secondMoment_centered_fst hπ IsGaussian.memLp_two_id
  rw [integral_id_stdGaussian] at hs
  simpa only [sub_zero, ← multivariateGaussian_zero_one,
    TauCeti.Probability.covMatrix_multivariateGaussian _ Matrix.PosSemidef.one] using hs

private lemma secondMoment_stdGaussian_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {π : Measure (EuclideanSpace ℝ α × EuclideanSpace ℝ β)}
    (hπ : TauCeti.IsCoupling π (stdGaussian (EuclideanSpace ℝ α))
      (stdGaussian (EuclideanSpace ℝ β))) : secondMomentMatrix π Prod.snd = 1 := by
  have hs := secondMoment_centered_snd hπ IsGaussian.memLp_two_id
  rw [integral_id_stdGaussian] at hs
  simpa only [sub_zero, ← multivariateGaussian_zero_one,
    TauCeti.Probability.covMatrix_multivariateGaussian _ Matrix.PosSemidef.one] using hs

private lemma map_affine_add_left_stdGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m : EuclideanSpace ℝ ι) (L : Matrix ι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun x ↦ m + L.toEuclideanLin x) =
      multivariateGaussian m (L * Lᵀ) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ κ) Matrix.PosSemidef.one L m
  simp only [multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one] at h
  simpa only [add_comm] using h

private lemma l2_opNorm_le_one_of_orth {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Qᵀ * Q = 1) :
    @Norm.norm (Matrix κ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Q ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, hQ, sub_self]; exact Matrix.PosSemidef.zero

private lemma l2_opNorm_transpose_le_one_of_orth {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Qᵀ * Q = 1) :
    @Norm.norm (Matrix κ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Qᵀ ≤ 1 :=
  l2_opNorm_le_one_of_orth <| by simpa only [Matrix.transpose_transpose] using mul_eq_one_comm.mp hQ

section FactorDefs
variable {ι κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]

/-- Affine pushforward of `gaussianWhiteNoisePair P` along `(x, y) ↦ (m₁ + L x, m₂ + M y)`. -/
def gaussianFactorCoupling (m₁ m₂ : EuclideanSpace ℝ ι)
    (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) (P : Matrix κ τ ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (gaussianWhiteNoisePair P).map fun z ↦ (m₁ + L.toEuclideanLin z.1, m₂ + M.toEuclideanLin z.2)

/-- Definitional expansion of `gaussianFactorCoupling`. -/
theorem gaussianFactorCoupling_def (m₁ m₂ : EuclideanSpace ℝ ι)
    (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) (P : Matrix κ τ ℝ) :
    gaussianFactorCoupling m₁ m₂ L M P =
      (gaussianWhiteNoisePair P).map fun z ↦
        (m₁ + L.toEuclideanLin z.1, m₂ + M.toEuclideanLin z.2) := rfl

instance instIsProbabilityMeasureGaussianFactorCoupling (m₁ m₂ : EuclideanSpace ℝ ι)
    (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) (P : Matrix κ τ ℝ) :
    IsProbabilityMeasure (gaussianFactorCoupling m₁ m₂ L M P) := by
  rw [gaussianFactorCoupling_def]; infer_instance

variable [Fintype ι]

/-- Pushing forward any coupling `π` of `stdGaussian` and `stdGaussian` along
`(x, y) ↦ (m₁ + L x, m₂ + M y)` couples `N(m₁, L Lᵀ)` and `N(m₂, M Mᵀ)`. -/
theorem isCoupling_map_factor [DecidableEq ι]
    {π : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ τ)}
    (hπ : TauCeti.IsCoupling π (stdGaussian (EuclideanSpace ℝ κ))
      (stdGaussian (EuclideanSpace ℝ τ)))
    (m₁ m₂ : EuclideanSpace ℝ ι) (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) :
    TauCeti.IsCoupling (π.map fun z ↦ (m₁ + L.toEuclideanLin z.1, m₂ + M.toEuclideanLin z.2))
      (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) := by
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map (by fun_prop) (by fun_prop)]
    change π.map ((fun x ↦ m₁ + L.toEuclideanLin x) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst, ← Measure.fst, hπ.fst_eq,
      map_affine_add_left_stdGaussian]
  · rw [Measure.snd, Measure.map_map (by fun_prop) (by fun_prop)]
    change π.map ((fun y ↦ m₂ + M.toEuclideanLin y) ∘ Prod.snd) = _
    rw [← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd, hπ.snd_eq,
      map_affine_add_left_stdGaussian]

open scoped Matrix.Norms.L2Operator in
/-- When `‖P‖ ≤ 1`, `gaussianFactorCoupling m₁ m₂ L M P` couples `N(m₁, L Lᵀ)` and `N(m₂, M Mᵀ)`. -/
theorem isCoupling_gaussianFactorCoupling [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι)
    (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) {P : Matrix κ τ ℝ} (hP : ‖P‖ ≤ 1) :
    TauCeti.IsCoupling (gaussianFactorCoupling m₁ m₂ L M P)
      (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) :=
  isCoupling_map_factor (isCoupling_gaussianWhiteNoisePair hP) m₁ m₂ L M

open scoped Matrix.Norms.Frobenius in
/-- Exact squared transport cost of an arbitrary white-noise coupling pushed forward by
`(x, y) ↦ (m₁ + L x, m₂ + M y)`. -/
theorem integral_norm_sub_sq_map_factor {π : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ τ)}
    (hπ : TauCeti.IsCoupling π (stdGaussian (EuclideanSpace ℝ κ))
      (stdGaussian (EuclideanSpace ℝ τ)))
    (m₁ m₂ : EuclideanSpace ℝ ι) (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(π.map fun z ↦ (m₁ + L.toEuclideanLin z.1, m₂ + M.toEuclideanLin z.2)) =
      ‖m₁ - m₂‖ ^ 2 + ‖L‖ ^ 2 + ‖M‖ ^ 2 -
        2 * (Lᵀ * M * crossSecondMomentMatrix π Prod.snd Prod.fst).trace := by
  have _ := isProb_of_isCoupling hπ
  have h1 : MemLp (Prod.fst : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ → _) 2 π :=
    IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst
  have h2 : MemLp (Prod.snd : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ → _) 2 π :=
    IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd
  have hL : MemLp (fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ ↦ L.toEuclideanLin z.1) 2 π :=
    L.toEuclideanLin.toContinuousLinearMap.comp_memLp' h1
  have hM : MemLp (fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ ↦ M.toEuclideanLin z.2) 2 π :=
    M.toEuclideanLin.toContinuousLinearMap.comp_memLp' h2
  have hmean₁ : ∫ z, (m₁ + L.toEuclideanLin z.1) ∂π = m₁ := by
    have h0 : ∫ x, L.toEuclideanLin x ∂stdGaussian (EuclideanSpace ℝ κ) = 0 := by
      simpa only [id_eq, LinearMap.coe_toContinuousLinearMap', integral_id_stdGaussian, map_zero]
        using L.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
          (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ κ)))
    rw [integral_add (integrable_const m₁) (hL.integrable one_le_two), integral_const,
      probReal_univ, one_smul, hπ.integral_comp_fst (f := fun x ↦ L.toEuclideanLin x) (by fun_prop),
      h0, add_zero]
  have hmean₂ : ∫ z, (m₂ + M.toEuclideanLin z.2) ∂π = m₂ := by
    have h0 : ∫ y, M.toEuclideanLin y ∂stdGaussian (EuclideanSpace ℝ τ) = 0 := by
      simpa only [id_eq, LinearMap.coe_toContinuousLinearMap', integral_id_stdGaussian, map_zero]
        using M.toEuclideanLin.toContinuousLinearMap.integral_comp_comm
          (IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ τ)))
    rw [integral_add (integrable_const m₂) (hM.integrable one_le_two), integral_const,
      probReal_univ, one_smul, hπ.integral_comp_snd (f := fun y ↦ M.toEuclideanLin y) (by fun_prop),
      h0, add_zero]
  have hcent := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    (X := fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ ↦ m₁ + L.toEuclideanLin z.1)
    (Y := fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ τ ↦ m₂ + M.toEuclideanLin z.2)
    ((memLp_const m₁).add hL) ((memLp_const m₂).add hM)
  simp only [hmean₁, hmean₂, add_sub_cancel_left] at hcent
  have hquad := integral_norm_mulVec_sub_sq h1 h2 L M
  rw [secondMoment_stdGaussian_fst hπ, secondMoment_stdGaussian_snd hπ, Matrix.mul_one,
    Matrix.mul_one, ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self L,
    ← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self M] at hquad
  rw [integral_map (by fun_prop) (by fun_prop)]; dsimp only; rw [hcent, hquad]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Exact quadratic transport cost of `gaussianFactorCoupling m₁ m₂ L M P`** (note `Pᵀ`!). -/
theorem integral_norm_sub_sq_gaussianFactorCoupling (m₁ m₂ : EuclideanSpace ℝ ι)
    (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) {P : Matrix κ τ ℝ}
    (hP : @Norm.norm (Matrix κ τ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm P ≤ 1) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(gaussianFactorCoupling m₁ m₂ L M P) =
      ‖m₁ - m₂‖ ^ 2 + ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * (Lᵀ * M * Pᵀ).trace := by
  rw [gaussianFactorCoupling_def,
    integral_norm_sub_sq_map_factor (isCoupling_gaussianWhiteNoisePair hP) m₁ m₂ L M,
    crossSecondMomentMatrix_gaussianWhiteNoisePair_swap hP]

end FactorDefs

section OrthogonalDefs
variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Deterministic orthogonal coupling `(m₁ + L ε, m₂ + M (Q ε))` driven by `stdGaussian`. -/
def gaussianOrthogonalCoupling (m₁ m₂ : EuclideanSpace ℝ ι) (L M : Matrix ι κ ℝ)
    (Q : Matrix κ κ ℝ) : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ κ)).map fun ε ↦
    (m₁ + L.toEuclideanLin ε, m₂ + M.toEuclideanLin (Q.toEuclideanLin ε))

/-- Definitional expansion of `gaussianOrthogonalCoupling`. -/
theorem gaussianOrthogonalCoupling_def (m₁ m₂ : EuclideanSpace ℝ ι) (L M : Matrix ι κ ℝ)
    (Q : Matrix κ κ ℝ) :
    gaussianOrthogonalCoupling m₁ m₂ L M Q =
      (stdGaussian (EuclideanSpace ℝ κ)).map fun ε ↦
        (m₁ + L.toEuclideanLin ε, m₂ + M.toEuclideanLin (Q.toEuclideanLin ε)) := rfl

instance instIsProbabilityMeasureGaussianOrthogonalCoupling (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) (Q : Matrix κ κ ℝ) :
    IsProbabilityMeasure (gaussianOrthogonalCoupling m₁ m₂ L M Q) := by
  rw [gaussianOrthogonalCoupling_def]; infer_instance

/-- For orthogonal `Q` (`Qᵀ * Q = 1`), the white-noise pair `(ε, Q ε)` equals
`gaussianWhiteNoisePair Qᵀ`. -/
theorem map_pair_orthogonal_stdGaussian_eq_gaussianWhiteNoisePair {Q : Matrix κ κ ℝ}
    (hQ : Qᵀ * Q = 1) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun ε ↦ (ε, Q.toEuclideanLin ε)) =
      gaussianWhiteNoisePair Qᵀ := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  let A : Matrix (κ ⊕ κ) κ ℝ := Matrix.of fun i j ↦
    match i with | Sum.inl k => (1 : Matrix κ κ ℝ) k j | Sum.inr k => Q k j
  have hAAt : A * (1 : Matrix κ κ ℝ) * Aᵀ =
      Matrix.fromBlocks (1 : Matrix κ κ ℝ) Qᵀ Q (1 : Matrix κ κ ℝ) := by
    rw [Matrix.mul_one]
    ext (i | i) (j | j) <;> simp [A, Matrix.mul_apply, Matrix.one_apply]
    simpa [A, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQ' i) j
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ κ) Matrix.PosSemidef.one A 0
  simp only [multivariateGaussian_zero_one, map_zero, add_zero, hAAt] at hmap
  rw [gaussianWhiteNoisePair_def, Matrix.transpose_transpose, ← hmap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext ε; apply Prod.ext <;> ext k
  · simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- For orthogonal `Q`, `gaussianOrthogonalCoupling` agrees with
`gaussianFactorCoupling m₁ m₂ L M Qᵀ`. -/
theorem gaussianOrthogonalCoupling_eq_gaussianFactorCoupling [Finite ι] (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Qᵀ * Q = 1) :
    gaussianOrthogonalCoupling m₁ m₂ L M Q = gaussianFactorCoupling m₁ m₂ L M Qᵀ := by
  have := Fintype.ofFinite ι
  rw [gaussianFactorCoupling_def, ← map_pair_orthogonal_stdGaussian_eq_gaussianWhiteNoisePair hQ,
    Measure.map_map (by fun_prop) (by fun_prop), gaussianOrthogonalCoupling_def]; rfl

/-- For orthogonal `Q`, `gaussianOrthogonalCoupling` couples `N(m₁, L Lᵀ)` and `N(m₂, M Mᵀ)`. -/
theorem isCoupling_gaussianOrthogonalCoupling [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) (L M : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Qᵀ * Q = 1) :
    TauCeti.IsCoupling (gaussianOrthogonalCoupling m₁ m₂ L M Q)
      (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) := by
  rw [gaussianOrthogonalCoupling_eq_gaussianFactorCoupling m₁ m₂ L M hQ]
  exact isCoupling_gaussianFactorCoupling m₁ m₂ L M (l2_opNorm_transpose_le_one_of_orth hQ)

open scoped Matrix.Norms.Frobenius in
/-- Exact squared transport cost of `gaussianOrthogonalCoupling m₁ m₂ L M Q` for orthogonal `Q`:
`‖m₁ - m₂‖ ^ 2 + ‖L - M * Q‖_F ^ 2`. -/
theorem integral_norm_sub_sq_gaussianOrthogonalCoupling [Fintype ι] (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Qᵀ * Q = 1) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(gaussianOrthogonalCoupling m₁ m₂ L M Q) =
      ‖m₁ - m₂‖ ^ 2 + ‖L - M * Q‖ ^ 2 := by
  rw [gaussianOrthogonalCoupling_eq_gaussianFactorCoupling m₁ m₂ L M hQ,
    integral_norm_sub_sq_gaussianFactorCoupling m₁ m₂ L M (l2_opNorm_transpose_le_one_of_orth hQ),
    Matrix.transpose_transpose, Matrix.frobenius_sub_mul_sq_eq L M hQ]; ring

end OrthogonalDefs

end FactorAndOrthogonalCouplings

/-! ### 4. Degenerate Gaussian `W_2` Formula (`PosSemidef × PosSemidef`) and Optimality -/

section DegenerateGaussianW2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact squared quadratic Wasserstein distance between arbitrary (possibly singular)
multivariate Gaussians** (`PosSemidef × PosSemidef`). -/
theorem wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
        (2 : ℝ) = ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  refine le_antisymm ?_ ?_
  · let L := CFC.sqrt S₁; let M := CFC.sqrt S₂
    have hL : L * Lᵀ = S₁ := sqrt_mul_transpose_self hS₁
    have hM : M * Mᵀ = S₂ := sqrt_mul_transpose_self hS₂
    obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    let π := gaussianFactorCoupling m₁ m₂ L M Qᵀ
    have hπ : TauCeti.IsCoupling π (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) := by
      simpa only [hL, hM] using isCoupling_gaussianFactorCoupling m₁ m₂ L M
        (l2_opNorm_transpose_le_one_of_orth hQ)
    have hsub := (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst).sub
      (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd)
    have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) π :=
      (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
    have hcost : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
      open scoped Matrix.Norms.Frobenius in
      rw [integral_norm_sub_sq_gaussianFactorCoupling m₁ m₂ L M
          (l2_opNorm_transpose_le_one_of_orth hQ), Matrix.transpose_transpose,
        (Matrix.mem_traceMaximizerSet_iff.mp hQmax).2,
        ← Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm, hL, hM]
    calc _ ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂π := by
          simpa only [ENNReal.toReal_ofNat] using
            TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
              ENNReal.ofNat_ne_top hπ
      _ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
          simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
            TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
      _ = ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by rw [hcost]
  · simpa only [integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS₁,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS₂] using
      gelbrich_le_wassersteinEDist_sq (μ := multivariateGaussian m₁ S₁)
        (ν := multivariateGaussian m₂ S₂) IsGaussian.memLp_two_id IsGaussian.memLp_two_id

/-- **Exact quadratic Wasserstein distance between arbitrary multivariate Gaussians**. -/
theorem wassersteinEDist_two_multivariateGaussian_of_posSemidef {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (m₁ m₂ : EuclideanSpace ℝ ι) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)) := by
  have hnn := gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂
  calc _ = (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁)
          (multivariateGaussian m₂ S₂) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ = ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)) := by
        rw [wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₁ hS₂,
          Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]

/-- Real squared form of the degenerate Gaussian Bures–Wasserstein formula. -/
theorem wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (m₁ m₂ : EuclideanSpace ℝ ι) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁)
        (multivariateGaussian m₂ S₂)).toReal ^ 2 =
      TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  rw [wassersteinEDist_two_multivariateGaussian_of_posSemidef hS₁ hS₂,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂)]

open scoped Matrix.Norms.Frobenius in
/-- **Factorized Gaussian `W_2²` formula** (arbitrary rectangular factors, `ENNReal` form). -/
theorem wassersteinEDist_sq_multivariateGaussian_mul_transpose
    {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq τ]
    (m₁ m₂ : EuclideanSpace ℝ ι) (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ (L * Lᵀ))
        (multivariateGaussian m₂ (M * Mᵀ)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖m₁ - m₂‖ ^ 2 + ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M)) := by
  rw [wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
      (posSemidef_self_mul_transpose L) (posSemidef_self_mul_transpose M),
    Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm]

open scoped Matrix.Norms.Frobenius in
/-- **Factorized Gaussian `W_2²` formula** (real squared form). -/
theorem wassersteinEDist_toReal_sq_multivariateGaussian_mul_transpose
    {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq τ]
    (m₁ m₂ : EuclideanSpace ℝ ι) (L : Matrix ι κ ℝ) (M : Matrix ι τ ℝ) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ (L * Lᵀ))
        (multivariateGaussian m₂ (M * Mᵀ))).toReal ^ 2 =
      ‖m₁ - m₂‖ ^ 2 + ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
  rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
      (posSemidef_self_mul_transpose L) (posSemidef_self_mul_transpose M),
    Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm]

private lemma isOptimalCoupling_edist_sq_iff_integral_eq
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) {π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hπ : TauCeti.IsCoupling π (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)) :
    TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist z.1 z.2 ^ (2 : ℝ)) π (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ↔
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  have hsub := (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst).sub
    (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
    simpa only [ENNReal.rpow_two] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
  have htc : TauCeti.transportCost (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      edist z.1 z.2 ^ (2 : ℝ)) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
    have hbr := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)
    simpa only [ENNReal.toReal_ofNat] using hbr.symm.trans
      (wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₁ hS₂ m₁ m₂)
  refine ⟨fun hopt ↦ ?_, fun heq ↦ ⟨hπ, by rw [hlint, htc, heq]⟩⟩
  have heq := hopt.lintegral_eq; rw [hlint, htc] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂)).mp heq

section SquareOptimality
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Optimality characterization for general white-noise couplings** (possibly non-Gaussian):
the affine pushforward of `π ∈ Cpl(stdGaussian, stdGaussian)` is `W_2`-optimal iff
`crossSecondMomentMatrix π Prod.snd Prod.fst ∈ Matrix.traceMaximizerSet (Lᵀ * M)`. -/
theorem isOptimalCoupling_map_factor_iff {π : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ κ)}
    (hπ : TauCeti.IsCoupling π (stdGaussian (EuclideanSpace ℝ κ))
      (stdGaussian (EuclideanSpace ℝ κ)))
    (m₁ m₂ : EuclideanSpace ℝ ι) (L M : Matrix ι κ ℝ) :
    TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist z.1 z.2 ^ (2 : ℝ))
      (π.map fun z ↦ (m₁ + L.toEuclideanLin z.1, m₂ + M.toEuclideanLin z.2))
      (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) ↔
      crossSecondMomentMatrix π Prod.snd Prod.fst ∈ Matrix.traceMaximizerSet (Lᵀ * M) := by
  have hnorm : @Norm.norm (Matrix κ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (crossSecondMomentMatrix π Prod.snd Prod.fst) ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    exact l2_opNorm_crossSecondMoment_le_one
      (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd)
      (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst)
      (by rw [secondMoment_stdGaussian_snd hπ, sub_self]; exact Matrix.PosSemidef.zero)
      (by rw [secondMoment_stdGaussian_fst hπ, sub_self]; exact Matrix.PosSemidef.zero)
  rw [isOptimalCoupling_edist_sq_iff_integral_eq (posSemidef_self_mul_transpose L)
      (posSemidef_self_mul_transpose M) m₁ m₂ (isCoupling_map_factor hπ m₁ m₂ L M),
    integral_norm_sub_sq_map_factor hπ m₁ m₂ L M,
    Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm, Matrix.mem_traceMaximizerSet_iff]
  exact ⟨fun h ↦ ⟨hnorm, by linarith⟩, fun h ↦ by linarith [h.2]⟩

open scoped Matrix.Norms.L2Operator in
/-- **Exact optimality criterion for Gaussian factor couplings (transpose-corrected)**:
`gaussianFactorCoupling m₁ m₂ L M P` is `W_2`-optimal iff `Pᵀ ∈ traceMaximizerSet (Lᵀ * M)`
(equivalently `P ∈ traceMaximizerSet (Mᵀ * L)`). -/
theorem isOptimalCoupling_gaussianFactorCoupling_iff (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) {P : Matrix κ κ ℝ} (hP : ‖P‖ ≤ 1) :
    TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist z.1 z.2 ^ (2 : ℝ)) (gaussianFactorCoupling m₁ m₂ L M P)
      (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) ↔
      Pᵀ ∈ Matrix.traceMaximizerSet (Lᵀ * M) := by
  rw [gaussianFactorCoupling_def,
    isOptimalCoupling_map_factor_iff (isCoupling_gaussianWhiteNoisePair hP) m₁ m₂ L M,
    crossSecondMomentMatrix_gaussianWhiteNoisePair_swap hP]

/-- **Optimality characterization for deterministic orthogonal couplings**:
`gaussianOrthogonalCoupling m₁ m₂ L M Q` is `W_2`-optimal iff `Q ∈ traceMaximizerSet (Lᵀ * M)`. -/
theorem isOptimalCoupling_gaussianOrthogonalCoupling_iff (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) {Q : Matrix κ κ ℝ} (hQ : Qᵀ * Q = 1) :
    TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist z.1 z.2 ^ (2 : ℝ)) (gaussianOrthogonalCoupling m₁ m₂ L M Q)
      (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) ↔
      Q ∈ Matrix.traceMaximizerSet (Lᵀ * M) := by
  rw [gaussianOrthogonalCoupling_eq_gaussianFactorCoupling m₁ m₂ L M hQ,
    isOptimalCoupling_gaussianFactorCoupling_iff m₁ m₂ L M
      (l2_opNorm_transpose_le_one_of_orth hQ), Matrix.transpose_transpose]

/-- Every pair of factorized Gaussians admits an optimal deterministic orthogonal coupling. -/
theorem exists_isOptimalCoupling_gaussianFactorCoupling (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) :
    ∃ Q : Matrix κ κ ℝ, Qᵀ * Q = 1 ∧
      TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          edist z.1 z.2 ^ (2 : ℝ)) (gaussianFactorCoupling m₁ m₂ L M Qᵀ)
        (multivariateGaussian m₁ (L * Lᵀ)) (multivariateGaussian m₂ (M * Mᵀ)) := by
  obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  refine ⟨Q, hQ, ?_⟩
  rw [isOptimalCoupling_gaussianFactorCoupling_iff m₁ m₂ L M
      (l2_opNorm_transpose_le_one_of_orth hQ), Matrix.transpose_transpose]
  exact hQmax

open scoped Matrix.Norms.Frobenius in
/-- **Procrustes variational representation of `W_2²`**: least squared cost over orthogonal `Q`. -/
theorem isLeast_integral_norm_sub_sq_gaussianOrthogonalCoupling (m₁ m₂ : EuclideanSpace ℝ ι)
    (L M : Matrix ι κ ℝ) :
    IsLeast
      ((fun Q ↦ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂gaussianOrthogonalCoupling m₁ m₂ L M Q) ''
        {Q : Matrix κ κ ℝ | Qᵀ * Q = 1})
      ((TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ (L * Lᵀ))
        (multivariateGaussian m₂ (M * Mᵀ))).toReal ^ 2) := by
  rw [wassersteinEDist_toReal_sq_multivariateGaussian_mul_transpose]
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
    refine ⟨Q, hQ, ?_⟩; dsimp only
    rw [integral_norm_sub_sq_gaussianOrthogonalCoupling m₁ m₂ L M hQ,
      (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ).mpr hQmax]; ring
  · rintro _ ⟨Q, hQ, rfl⟩; dsimp only
    rw [integral_norm_sub_sq_gaussianOrthogonalCoupling m₁ m₂ L M hQ]
    linarith [Matrix.frobenius_sub_mul_sq_ge L M hQ]

end SquareOptimality

/-- **Minimal Cholesky specialization of the degenerate Gaussian `W_2²` formula**. -/
theorem wassersteinEDist_two_multivariateGaussian_minimalCholesky_rpow_two [LinearOrder ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    open scoped Matrix.Norms.Frobenius in
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
        (2 : ℝ) =
      ENNReal.ofReal (‖m₁ - m₂‖ ^ 2 + ‖hS₁.minimalCholesky‖ ^ 2 + ‖hS₂.minimalCholesky‖ ^ 2 -
        2 * Matrix.nuclearNorm (hS₁.minimalCholeskyᵀ * hS₂.minimalCholesky)) := by
  simpa only [hS₁.minimalCholesky_mul_transpose, hS₂.minimalCholesky_mul_transpose] using
    wassersteinEDist_sq_multivariateGaussian_mul_transpose m₁ m₂
      hS₁.minimalCholesky hS₂.minimalCholesky

/-- Existence of an optimal deterministic orthogonal coupling via minimal Cholesky factors. -/
theorem exists_orthogonal_minimalCholesky_isOptimalCoupling [LinearOrder ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    ∃ Q : Matrix ι ι ℝ, Qᵀ * Q = 1 ∧
      TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          edist z.1 z.2 ^ (2 : ℝ))
        (gaussianOrthogonalCoupling m₁ m₂ hS₁.minimalCholesky hS₂.minimalCholesky Q)
        (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) := by
  obtain ⟨Q, hQ, hopt⟩ := exists_isOptimalCoupling_gaussianFactorCoupling m₁ m₂
    hS₁.minimalCholesky hS₂.minimalCholesky
  refine ⟨Q, hQ, ?_⟩
  rwa [← gaussianOrthogonalCoupling_eq_gaussianFactorCoupling m₁ m₂
      hS₁.minimalCholesky hS₂.minimalCholesky hQ,
    hS₁.minimalCholesky_mul_transpose, hS₂.minimalCholesky_mul_transpose] at hopt

end DegenerateGaussianW2

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- **Degenerate rank-1 Gaussian `W_2²` witness on `Fin 2`**: neither `diag(1, 0)` nor
`diag(0, 1)` is positive definite, yet `W_2² = 2`. -/
theorem wassersteinEDist_two_rankOne_orthogonal_fin_two :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![0, 1] : Fin 2 → ℝ)
    ¬ S₁.PosDef ∧ ¬ S₂.PosDef ∧ TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ = 2 ∧
      TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂) ^
          (2 : ℝ) = ENNReal.ofReal 2 ∧
      (TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S₁)
          (multivariateGaussian 0 S₂)).toReal ^ 2 = 2 := by
  intro S₁ S₂
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₂ : S₂.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₁L : S₁ * S₁ᵀ = S₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, Matrix.mul_apply]
  have hS₂M : S₂ * S₂ᵀ = S₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₂, Matrix.mul_apply]
  have hcross : S₁ᵀ * S₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S₁, S₂, Matrix.mul_apply]
  have hbw : TauCeti.gaussianWassersteinSq 0 0 S₁ S₂ = 2 := by
    rw [← hS₁L, ← hS₂M, Matrix.gaussianWassersteinSq_zero_eq_frobenius_sub_nuclearNorm, hcross,
      Matrix.nuclearNorm_zero, mul_zero, sub_zero,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [S₁, S₂, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_two]; norm_num
  exact ⟨fun h ↦ by have := h.det_pos; simp [S₁, Matrix.det_diagonal, Fin.prod_univ_two] at this,
    fun h ↦ by have := h.det_pos; simp [S₂, Matrix.det_diagonal, Fin.prod_univ_two] at this,
    hbw, by rw [wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₁ hS₂, hbw],
    by rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₁ hS₂, hbw]⟩

/-- **Strict Gelbrich gap witness on `Fin 2`**: symmetric Rademacher on `±e₀` vs
`multivariateGaussian 0 (diagonal ![1, 0])` share mean `0` and covariance `diagonal ![1, 0]`
(`gaussianWassersteinSq = 0`), yet are distinct laws so `0 < W_2(μ, ν)²`. -/
theorem strict_gelbrich_gap_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀)
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 (Matrix.diagonal (![1, 0] : Fin 2 → ℝ))
    IsProbabilityMeasure μ ∧ MemLp id 2 μ ∧
      TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) = 0 ∧
      0 < (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  intro e₀ μ ν
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmem_μ : MemLp id 2 μ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr <|
    ((integrable_dirac (a := e₀) eNorm_lt_top).smul_measure hhalf_ne).add_measure
      ((integrable_dirac (a := -e₀) eNorm_lt_top).smul_measure hhalf_ne)
  have hS_psd : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmean_μ : ∫ x, x ∂μ = 0 := by
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) from rfl,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; module
  have hcov_μ : TauCeti.covMatrix μ = Matrix.diagonal (![1, 0] : Fin 2 → ℝ) := by
    ext i j; rw [TauCeti.covMatrix_apply, covariance]
    have hmi (k : Fin 2) : ∫ x, x k ∂μ = 0 := by rw [← integral_coord_eq hmem_μ, hmean_μ]; rfl
    simp_rw [hmi, sub_zero]
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₀) from rfl,
      integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne)
        ((integrable_dirac eNorm_lt_top).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [e₀]; norm_num
  have hbw0 : TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
      (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) = 0 := by
    rw [hmean_μ, hcov_μ, integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hS_psd,
      gaussianWassersteinSq_self hS_psd]
  have hne : μ ≠ ν := by
    intro heq
    have hs : MeasurableSet ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 1}) :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hμs : μ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} = 1 / 2 := by
      have he0 : e₀ ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} := by simp [e₀]
      have hne0 : -e₀ ∉ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} := by simp [e₀]; norm_num
      simp [μ, Measure.dirac_apply' _ hs, he0, hne0]
    have hνs : ν {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} = 0 := by
      have hproj : ν.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) = gaussianReal 0 1 := by
        have h := IsGaussian.map_eq_gaussianReal (μ := ν) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        have hmean0 : ∫ x, x 0 ∂ν = 0 :=
          TauCeti.Probability.integral_eval_multivariateGaussian
            (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)) (0 : Fin 2)
        have hvar0 : Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; ν] = 1 := by
          have hc := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
            hS_psd 0 0
          rw [covariance_self (by fun_prop), Matrix.diagonal_apply_eq] at hc; exact hc
        simpa [EuclideanSpace.coe_proj, hmean0, hvar0] using h
      rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1} = (fun x ↦ x 0) ⁻¹' {1} from rfl,
        ← Measure.map_apply (by fun_prop) (measurableSet_singleton 1), hproj]
      have _ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero; exact measure_singleton 1
    rw [heq, hνs] at hμs; exact absurd hμs.symm (by simp)
  exact ⟨hprob_μ, hmem_μ, hbw0, sq_pos_of_pos <| ENNReal.toReal_pos
    (fun h0 ↦ hne (TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero μ ν h0))
    (wassersteinEDist_two_ne_top_of_memLp hmem_μ IsGaussian.memLp_two_id)⟩

/-- **Transpose sharpness witness on `Fin 2`**: with `L = 1` and the `90°` rotation
`M = [[0, 1], [-1, 0]]`, `Q = Mᵀ ∈ traceMaximizerSet (Lᵀ * M)` yields optimal cost `0` for
`gaussianFactorCoupling 0 0 L M Qᵀ` versus strictly suboptimal cost `8` for `Q`. -/
theorem gaussianFactorCoupling_transpose_sharpness_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ
    L * Lᵀ = 1 ∧ M * Mᵀ = 1 ∧ Q ∈ Matrix.traceMaximizerSet (Lᵀ * M) ∧
      Qᵀ ∉ Matrix.traceMaximizerSet (Lᵀ * M) ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(gaussianFactorCoupling 0 0 L M Qᵀ) = 0 ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(gaussianFactorCoupling 0 0 L M Q) = 8 := by
  intro L M Q
  have hMM : M * Mᵀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
  have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMM
  have hQtQ : Qᵀ * Q = 1 := by simpa only [Q, Matrix.transpose_transpose] using hMM
  have hL_frob : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm L
      ^ 2 = 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]; simp [L, Matrix.trace_one]
  have hM_frob : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M
      ^ 2 = 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, hMtM]; simp [Matrix.trace_one]
  have hnuc : Matrix.nuclearNorm (Lᵀ * M) = 2 := by
    rw [Matrix.transpose_one, Matrix.one_mul, ← Matrix.mul_one M,
      Matrix.nuclearNorm_mul_left_of_transpose_mul_self hMtM 1, Matrix.nuclearNorm_one]; norm_num
  have htr_MQ : (Lᵀ * M * Q).trace = 2 := by
    rw [Matrix.transpose_one, Matrix.one_mul, show Q = Mᵀ from rfl, hMM]; simp [Matrix.trace_one]
  have htr_MQt : (Lᵀ * M * Qᵀ).trace = -2 := by
    have hMMsq : M * M = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
    rw [Matrix.transpose_one, Matrix.one_mul, show Qᵀ = M from Matrix.transpose_transpose M,
      hMMsq, Matrix.trace_neg]; simp [Matrix.trace_one]
  refine ⟨by simp [L], hMM,
    by rw [Matrix.mem_traceMaximizerSet_iff, htr_MQ, hnuc]
       exact ⟨l2_opNorm_le_one_of_orth hQtQ, rfl⟩,
    fun hm ↦ by have h := (Matrix.mem_traceMaximizerSet_iff.mp hm).2; rw [htr_MQt, hnuc] at h
                norm_num at h, ?_, ?_⟩
  · rw [integral_norm_sub_sq_gaussianFactorCoupling 0 0 L M
      (l2_opNorm_transpose_le_one_of_orth hQtQ), Matrix.transpose_transpose, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add, hL_frob, hM_frob, htr_MQ]; norm_num
  · rw [integral_norm_sub_sq_gaussianFactorCoupling 0 0 L M (l2_opNorm_le_one_of_orth hQtQ),
      sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hL_frob, hM_frob, htr_MQt]; norm_num

end FinTwoWitnesses

end MeasureTheory

end
