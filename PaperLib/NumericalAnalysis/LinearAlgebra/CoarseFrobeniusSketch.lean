module

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedExpBound
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Coarse Frobenius-Norm Sketching Bounds for Two-Column Gaussian Sketches

Under standard Lean axioms, this module proves the coarse Frobenius-norm sketching bounds for
scaled real Gaussian sketch matrices `TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹`,
building on `PaperLib.NumericalAnalysis.LinearAlgebra.WeightedExpBound` and
`PaperLib.Probability.RandomMatrix.GaussianComparison`:

1. **Second-moment unbiasedness and Markov upper tail (`MomentsAndUpperTail`)**: for every matrix
   `C : Matrix ι (Fin n) ℝ` and positive column count `0 < k`,
   `𝔼[‖C * Π‖_F ^ 2] = ‖C‖_F ^ 2` and `P(√(2 / δ) * ‖C‖_F < ‖C * Π‖_F) ≤ δ / 2` for `0 < δ`,
   both for the canonical measure and for any random matrix with that law (`HasLaw`).
2. **Coarse lower-tail small-ball and two-sided Frobenius bounds (`LowerTailAndTwoSided`)**: for
   `k = 2` (`Π ~ scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹`) and `0 < α ≤ 1 / 2`, orthogonal
   invariance along the right singular basis of `C.toEuclideanLin` reduces `‖C * Π‖_F ^ 2` to a
   convex combination of `n` independent `expMeasure 1` random variables weighted by normalized
   squared singular values `σ_i ^ 2 / ‖C‖_F ^ 2`, yielding
   `P(‖C * Π‖_F < √α * ‖C‖_F) ≤ 1 - Real.exp (-α) ≤ α` via
   `ProbabilityTheory.iIndepFun.measureReal_sum_weighted_exp_lt_le`. Combining the lower tail at
   `α = δ / 2` with the Markov upper tail gives the two-sided `(1 - δ)` coarse Frobenius-norm
   preservation guarantee for `0 < δ ≤ 1` in both canonical-measure and `HasLaw` forms.

## Main declarations

- `Matrix.integral_frobeniusNorm_sq_mul_scaledGaussianMatrix`,
  `Matrix.integral_frobeniusNorm_sq_mul_scaledGaussianMatrix_of_hasLaw`,
  `Matrix.measureReal_frobeniusNorm_mul_gaussian_gt_le`,
  `Matrix.measureReal_frobeniusNorm_mul_gaussian_gt_le_of_hasLaw`.
- `Matrix.measureReal_frobeniusNorm_mul_gaussian_lt_le`,
  `Matrix.measureReal_frobeniusNorm_mul_gaussian_lt_le_self`,
  `Matrix.measureReal_frobeniusNorm_mul_gaussian_lt_le_of_hasLaw`,
  `Matrix.measureReal_frobeniusNorm_mul_gaussian_two_sided_ge`,
  `Matrix.measureReal_frobeniusNorm_mul_gaussian_two_sided_ge_of_hasLaw`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace

namespace Matrix

open scoped Matrix.Norms.Frobenius

/-! ### 1. Second-moment unbiasedness and Markov upper tail -/

section MomentsAndUpperTail

private lemma one_sub_exp_neg_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma frobeniusNorm_sq_eq_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma frobeniusNorm_sq_eq_sum_dotProduct {ι : Type*} [Fintype ι] {n k : ℕ}
    (C : Matrix ι (Fin n) ℝ) (S : Matrix (Fin n) (Fin k) ℝ) :
    ‖C * S‖ ^ 2 = ∑ i : ι, C i ⬝ᵥ ((S * Sᵀ) *ᵥ C i) := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma frobeniusNorm_sq_eq_sum_dotProduct_self {ι : Type*} [Fintype ι] {n : ℕ}
    (C : Matrix ι (Fin n) ℝ) : ‖C‖ ^ 2 = ∑ i : ι, C i ⬝ᵥ C i := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [dotProduct, sq]

private lemma integrable_dotProduct_mul_transpose_mulVec_sketch {n k : ℕ} (σ : ℝ)
    (x : Fin n → ℝ) :
    Integrable (fun S : Matrix (Fin n) (Fin k) ℝ ↦ x ⬝ᵥ ((S * Sᵀ) *ᵥ x))
      (TauCeti.Probability.scaledGaussianMatrix n k σ) := by
  rw [TauCeti.Probability.scaledGaussianMatrix_eq_matrixNormalMeasure]
  have hdot : (fun S : Matrix (Fin n) (Fin k) ℝ ↦ x ⬝ᵥ ((S * Sᵀ) *ᵥ x)) =
      fun S ↦ ∑ r : Fin k, (∑ j : Fin n, x j * S j r) ^ 2 := by
    funext S
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdot]
  refine integrable_finsetSum Finset.univ fun r _ ↦ ?_
  have hlin : MemLp (fun S : Matrix (Fin n) (Fin k) ℝ ↦ ∑ j : Fin n, x j * S j r) 2
      (TauCeti.Probability.matrixNormalMeasure 0 ((σ ^ 2) • 1) 1) :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (TauCeti.Probability.memLp_apply_matrixNormalMeasure 0 ((σ ^ 2) • 1) 1 j r 2).const_mul
        (x j)
  exact hlin.integrable_sq

private lemma continuous_mul_frobeniusNorm {ι : Type*} [Fintype ι] {n k : ℕ}
    (C : Matrix ι (Fin n) ℝ) :
    Continuous (fun S : Matrix (Fin n) (Fin k) ℝ ↦ ‖C * S‖) :=
  (continuous_const.matrix_mul continuous_id).norm

private lemma integrable_frobeniusNorm_sq_mul_scaledGaussianMatrix {ι : Type*} [Fintype ι]
    {n k : ℕ} (σ : ℝ) (C : Matrix ι (Fin n) ℝ) :
    Integrable (fun S : Matrix (Fin n) (Fin k) ℝ ↦ ‖C * S‖ ^ 2)
      (TauCeti.Probability.scaledGaussianMatrix n k σ) := by
  simp_rw [frobeniusNorm_sq_eq_sum_dotProduct]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_dotProduct_mul_transpose_mulVec_sketch σ (C i)

/-- **Exact unbiasedness of the Frobenius sketch second moment.** For `0 < k` and
`Π ~ scaledGaussianMatrix n k (√(k : ℝ))⁻¹`, `𝔼[‖C * Π‖_F ^ 2] = ‖C‖_F ^ 2`. -/
theorem integral_frobeniusNorm_sq_mul_scaledGaussianMatrix {ι : Type*} [Fintype ι]
    {n k : ℕ} (hk : 0 < k) (C : Matrix ι (Fin n) ℝ) :
    ∫ S : Matrix (Fin n) (Fin k) ℝ, ‖C * S‖ ^ 2
        ∂(TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹) =
      ‖C‖ ^ 2 := by
  simp_rw [frobeniusNorm_sq_eq_sum_dotProduct]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_dotProduct_mul_transpose_mulVec_sketch (√(k : ℝ))⁻¹ (C i)]
  simp_rw [TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_sketch hk.ne' n]
  exact (frobeniusNorm_sq_eq_sum_dotProduct_self C).symm

/-- **Exact unbiasedness of the Frobenius sketch second moment (`HasLaw` form).** For any random
matrix `Π` with law `scaledGaussianMatrix n k (√(k : ℝ))⁻¹` (`0 < k`),
`𝔼[‖C * Π‖_F ^ 2] = ‖C‖_F ^ 2`. -/
theorem integral_frobeniusNorm_sq_mul_scaledGaussianMatrix_of_hasLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {n k : ℕ} (hk : 0 < k)
    {S : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hS : HasLaw S (TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹) P)
    (C : Matrix ι (Fin n) ℝ) :
    ∫ ω, ‖C * S ω‖ ^ 2 ∂P = ‖C‖ ^ 2 := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦ ‖C * X‖ ^ 2) :=
    (continuous_mul_frobeniusNorm C).pow 2
  have h1 : ∫ ω, ‖C * S ω‖ ^ 2 ∂P =
      ∫ X : Matrix (Fin n) (Fin k) ℝ, ‖C * X‖ ^ 2
        ∂(TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹) := by
    rw [← hS.map_eq, integral_map hS.aemeasurable hcont.aestronglyMeasurable]
  exact h1.trans (integral_frobeniusNorm_sq_mul_scaledGaussianMatrix hk C)

/-- **Markov upper-tail bound for Frobenius sketches.** For `0 < k` and `0 < δ`, a
`(√k)⁻¹`-scaled Gaussian sketch satisfies `P(√(2 / δ) * ‖C‖_F < ‖C * Π‖_F) ≤ δ / 2`. -/
theorem measureReal_frobeniusNorm_mul_gaussian_gt_le {ι : Type*} [Fintype ι]
    {n k : ℕ} (hk : 0 < k) (C : Matrix ι (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹).real
        {S : Matrix (Fin n) (Fin k) ℝ | √(2 / δ) * ‖C‖ < ‖C * S‖} ≤
      δ / 2 := by
  let μ := TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹
  by_cases hC : ‖C‖ = 0
  · have hC0 : C = 0 := norm_eq_zero.mp hC
    have hempty : {S : Matrix (Fin n) (Fin k) ℝ | √(2 / δ) * ‖C‖ < ‖C * S‖} = ∅ := by
      ext S; simp [hC0]
    change μ.real _ ≤ δ / 2
    rw [hempty, measureReal_empty]
    positivity
  · have hC_pos : 0 < ‖C‖ := lt_of_le_of_ne (norm_nonneg C) (Ne.symm hC)
    let c : ℝ := (2 / δ) * ‖C‖ ^ 2
    have hc_pos : 0 < c := by positivity
    have hsub : {S : Matrix (Fin n) (Fin k) ℝ | √(2 / δ) * ‖C‖ < ‖C * S‖} ⊆
        {S : Matrix (Fin n) (Fin k) ℝ | c ≤ ‖C * S‖ ^ 2} := by
      intro S hS
      simp only [mem_ofPred_eq] at hS ⊢
      have hsq : (√(2 / δ) * ‖C‖) ^ 2 < ‖C * S‖ ^ 2 :=
        sq_lt_sq' (by linarith [show 0 ≤ √(2 / δ) * ‖C‖ by positivity]) hS
      have hceq : (√(2 / δ) * ‖C‖) ^ 2 = c := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hint := integrable_frobeniusNorm_sq_mul_scaledGaussianMatrix (ι := ι) (n := n) (k := k)
      (√(k : ℝ))⁻¹ C
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun S ↦ sq_nonneg ‖C * S‖) hint c
    have heval : ∫ S, ‖C * S‖ ^ 2 ∂μ = ‖C‖ ^ 2 :=
      integral_frobeniusNorm_sq_mul_scaledGaussianMatrix hk C
    have hle_c : c * μ.real {S | √(2 / δ) * ‖C‖ < ‖C * S‖} ≤ ‖C‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans (hmarkov.trans_eq heval)
    have hdiv : μ.real {S | √(2 / δ) * ‖C‖ < ‖C * S‖} ≤ ‖C‖ ^ 2 / c :=
      (le_div_iff₀ hc_pos).mpr (by linarith)
    have hsimp : ‖C‖ ^ 2 / c = δ / 2 := by
      dsimp [c]
      field_simp [hδ.ne', hC_pos.ne']
    exact hdiv.trans_eq hsimp

/-- **Markov upper-tail bound for Frobenius sketches (`HasLaw` form).** -/
theorem measureReal_frobeniusNorm_mul_gaussian_gt_le_of_hasLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {n k : ℕ} (hk : 0 < k)
    {S : Ω → Matrix (Fin n) (Fin k) ℝ}
    (hS : HasLaw S (TauCeti.Probability.scaledGaussianMatrix n k (√(k : ℝ))⁻¹) P)
    (C : Matrix ι (Fin n) ℝ) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | √(2 / δ) * ‖C‖ < ‖C * S ω‖} ≤ δ / 2 := by
  have hms : MeasurableSet {X : Matrix (Fin n) (Fin k) ℝ | √(2 / δ) * ‖C‖ < ‖C * X‖} :=
    measurableSet_lt measurable_const (continuous_mul_frobeniusNorm C).measurable
  rw [hS.measureReal_eq hms]
  exact measureReal_frobeniusNorm_mul_gaussian_gt_le hk C hδ

end MomentsAndUpperTail

/-! ### 2. Coarse lower-tail small-ball and two-sided Frobenius bounds (`k = 2`) -/

section CoarseTwoSidedBounds

/-- **Coarse lower-tail small-ball bound for two-column Gaussian Frobenius sketches.** For any
`0 < α ≤ 1 / 2` and `Π ~ scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹`,
`P(‖C * Π‖_F < √α * ‖C‖_F) ≤ 1 - Real.exp (-α)`. -/
theorem measureReal_frobeniusNorm_mul_gaussian_lt_le {ι : Type*} [Fintype ι]
    (n : ℕ) (C : Matrix ι (Fin n) ℝ) {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹).real
        {S : Matrix (Fin n) (Fin 2) ℝ | ‖C * S‖ < √α * ‖C‖} ≤
      1 - Real.exp (-α) := by
  by_cases hC : C = 0
  · subst hC
    have hempty : {S : Matrix (Fin n) (Fin 2) ℝ | ‖(0 : Matrix ι (Fin n) ℝ) * S‖ <
        √α * ‖(0 : Matrix ι (Fin n) ℝ)‖} = ∅ := by
      ext S; simp
    rw [hempty, measureReal_empty]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα_pos.le)]
  · have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
    have hC_sq_pos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos hC_pos
    let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ ι := C.toEuclideanLin
    let e_equiv : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n :=
      finCongr finrank_euclideanSpace_fin
    let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      A.rightSingularBasis.reindex e_equiv
    let σ : Fin n → ℝ := fun i ↦ A.singularValues i
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i ↦ (e i) j
    have hQ : Qᵀ * Q = 1 := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q, Matrix.one_apply]
      have hinner : ⟪e i₁, e i₂⟫_ℝ = ∑ j : Fin n, e i₁ j * e i₂ j := by
        simp [PiLp.inner_apply, mul_comm]
      rw [← hinner, orthonormal_iff_ite.mp e.orthonormal i₁ i₂]
    have he_apply : ∀ i : Fin n, e i = A.rightSingularBasis (e_equiv.symm i) := fun i ↦
      A.rightSingularBasis.reindex_apply e_equiv i
    have he_idx : ∀ i : Fin n, (e_equiv.symm i : ℕ) = (i : ℕ) := fun i ↦ rfl
    have hA_norm : ∀ i : Fin n, ‖A (e i)‖ = σ i := fun i ↦ by
      rw [he_apply i, A.norm_apply_rightSingularBasis (e_equiv.symm i), he_idx i]
    have hA_inner : ∀ i l : Fin n,
        ⟪A (e i), A (e l)⟫_ℝ = σ i ^ 2 * ⟪e i, e l⟫_ℝ := fun i l ↦ by
      rw [he_apply i, he_apply l, A.inner_apply_rightSingularBasis (e_equiv.symm i)
        (A.rightSingularBasis (e_equiv.symm l)), he_idx i]
      rfl
    have h_norm_sq : ‖C‖ ^ 2 = ∑ i : Fin n, σ i ^ 2 := by
      let b₀ := EuclideanSpace.basisFun (Fin n) ℝ
      have hsum_eq := A.sum_norm_apply_sq_eq_sum_norm_apply_sq b₀ e
      have hb₀_sq : ∑ j : Fin n, ‖A (b₀ j)‖ ^ 2 = ‖C‖ ^ 2 := by
        rw [frobeniusNorm_sq_eq_sum_sq C, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcol : ∀ k : ι, (A (b₀ j)) k = C k j := fun k ↦ by
          change (C.toEuclideanLin (b₀ j)).ofLp k = C k j
          simp [Matrix.toLpLin_apply, b₀, EuclideanSpace.basisFun_apply]
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hcol k, Real.norm_eq_abs, sq_abs]
      rw [← hb₀_sq, hsum_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA_norm i]
    have h_mul_norm_sq : ∀ G : Matrix (Fin n) (Fin 2) ℝ,
        ‖C * G‖ ^ 2 = ∑ i : Fin n, σ i ^ 2 * ∑ r : Fin 2, ((Qᵀ * G) i r) ^ 2 := by
      intro G
      rw [frobeniusNorm_sq_eq_sum_sq, Finset.sum_comm]
      have hcol : ∀ r : Fin 2,
          ∑ k : ι, ((C * G) k r) ^ 2 = ∑ i : Fin n, σ i ^ 2 * ((Qᵀ * G) i r) ^ 2 := by
        intro r
        let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ G j r
        have hAx_sq : ‖A x‖ ^ 2 = ∑ k : ι, ((C * G) k r) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcoord : (A x) k = (C * G) k r := by
            change (C.toEuclideanLin x).ofLp k = (C * G) k r
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
          rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hx_exp : x = ∑ i : Fin n, ⟪e i, x⟫_ℝ • e i := (e.sum_repr' x).symm
        have hAx_exp : A x = ∑ i : Fin n, ⟪e i, x⟫_ℝ • A (e i) := by
          conv_lhs => rw [hx_exp, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ map_smul A _ _
        have hAx_norm : ‖A x‖ ^ 2 = ∑ i : Fin n, σ i ^ 2 * (⟪e i, x⟫_ℝ) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hAx_exp, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          simp_rw [real_inner_smul_left, real_inner_smul_right, hA_inner,
            orthonormal_iff_ite.mp e.orthonormal]
          simp [Finset.sum_ite_eq, Finset.mem_univ, sq]
          ring
        have hcoef : ∀ i : Fin n, ⟪e i, x⟫_ℝ = (Qᵀ * G) i r := fun i ↦ by
          simp [PiLp.inner_apply, mul_comm, Matrix.mul_apply, Q, x]
        rw [← hAx_sq, hAx_norm]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hcoef i]
      simp_rw [hcol]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    let w : Fin n → ℝ := fun i ↦ σ i ^ 2 / ‖C‖ ^ 2
    have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ by positivity
    have hw_sum : ∑ i : Fin n, w i = 1 := by
      dsimp [w]
      rw [← Finset.sum_div, ← h_norm_sq, div_self hC_sq_pos.ne']
    let μG := TauCeti.Probability.stdGaussianMatrix n 2
    let μPi : Measure (Fin n × Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let μ₂ : Measure (Fin n → Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    have hmp_scale :
        MeasurePreserving (fun G : Matrix (Fin n) (Fin 2) ℝ ↦ (√(2 : ℝ))⁻¹ • G) μG
          (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹) :=
      ⟨(continuous_const_smul _).measurable,
        (TauCeti.Probability.scaledGaussianMatrix_def n 2 (√(2 : ℝ))⁻¹).symm⟩
    have hmpQ : MeasurePreserving (fun G : Matrix (Fin n) (Fin 2) ℝ ↦ Qᵀ * G) μG μG :=
      TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := 2) hQ
    have hmpE : MeasurePreserving
        (fun H : Matrix (Fin n) (Fin 2) ℝ ↦ fun p : Fin n × Fin 2 ↦ H p.1 p.2) μG μPi :=
      TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n 2
    have hmpC : MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin 2) ↦ ℝ)
        (Measure.pi fun p : (i : Fin n) × Fin 2 ↦ gaussianReal (0 : ℝ) 1) μ₂ :=
      TauCeti.measurePreserving_piCurry fun (_ : Fin n) (_ : Fin 2) ↦ gaussianReal (0 : ℝ) 1
    let eSig : (Fin n × Fin 2) ≃ ((_ : Fin n) × Fin 2) :=
      Equiv.sigmaEquivProd (Fin n) (Fin 2) |>.symm
    have hmpS := measurePreserving_piCongrLeft
      (fun p : (_ : Fin n) × Fin 2 ↦ gaussianReal (0 : ℝ) 1) eSig
    have hmpSE : MeasurePreserving
        (fun z : Fin n × Fin 2 → ℝ ↦ fun p : (_ : Fin n) × Fin 2 ↦ z (eSig.symm p))
        μPi (Measure.pi fun p : (_ : Fin n) × Fin 2 ↦ gaussianReal (0 : ℝ) 1) := by
      refine ⟨measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _, ?_⟩
      have hfun : (fun z : Fin n × Fin 2 → ℝ ↦ fun p : (_ : Fin n) × Fin 2 ↦ z (eSig.symm p)) =
          ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eSig) := by
        funext z p
        rw [MeasurableEquiv.coe_piCongrLeft]
        conv_rhs => rw [← eSig.apply_symm_apply p]
        exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) eSig z (eSig.symm p)).symm
      rw [hfun, hmpS.map_eq]
    let F : Matrix (Fin n) (Fin 2) ℝ → Fin n → Fin 2 → ℝ :=
      fun G ↦ (MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin 2) ↦ ℝ)
        (fun p : (_ : Fin n) × Fin 2 ↦ (Qᵀ * G) p.1 p.2)
    have hF_mp : MeasurePreserving F μG μ₂ := by
      have hcomp : F = (MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin 2) ↦ ℝ) ∘
          (fun z : Fin n × Fin 2 → ℝ ↦ fun p : (_ : Fin n) × Fin 2 ↦ z (eSig.symm p)) ∘
          (fun H : Matrix (Fin n) (Fin 2) ℝ ↦ fun p : Fin n × Fin 2 ↦ H p.1 p.2) ∘
          (fun G : Matrix (Fin n) (Fin 2) ℝ ↦ Qᵀ * G) := by
        funext G i r
        simp [F, MeasurableEquiv.coe_piCurry, eSig]
      rw [hcomp]
      exact hmpC.comp (hmpSE.comp (hmpE.comp hmpQ))
    let E : Fin n → (Fin n → Fin 2 → ℝ) → ℝ :=
      fun i y ↦ (1 / 2 : ℝ) * ∑ r : Fin 2, (y i r) ^ 2
    have hE_indep : iIndepFun E μ₂ := by
      refine iIndepFun_pi (μ := fun _ : Fin n ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
        (X := fun _ u ↦ (1 / 2 : ℝ) * ∑ r : Fin 2, u r ^ 2) fun _ ↦ ?_
      exact (Finset.measurable_sum Finset.univ fun r _ ↦
        (measurable_pi_apply r).pow_const 2).const_mul _ |>.aemeasurable
    have hE_law : ∀ i : Fin n, HasLaw (E i) (expMeasure 1) μ₂ := fun i ↦ by
      have hmeas_E : Measurable (fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ r : Fin 2, u r ^ 2) :=
        (Finset.measurable_sum Finset.univ fun r _ ↦
          (measurable_pi_apply r).pow_const 2).const_mul _
      have hlaw_u : Measure.map (fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ r : Fin 2, u r ^ 2)
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) = expMeasure 1 := by
        have hcomp : (fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ r : Fin 2, u r ^ 2) =
            ((1 / 2 : ℝ) * ·) ∘ (fun u : Fin 2 → ℝ ↦ ∑ r : Fin 2, u r ^ 2) := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
          TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) 1]
        simp only [NNReal.coe_one, one_mul, Fintype.card_fin, Nat.cast_ofNat,
          TauCeti.Probability.chiSquaredMeasure_two]
        rw [show (fun x : ℝ ↦ x) = id from rfl, Measure.map_id]
        have hsc := TauCeti.Probability.expMeasure_map_const_mul (r := (1 / 2 : ℝ))
          (c := (1 / 2 : ℝ)) (by norm_num)
        rwa [div_self (by norm_num)] at hsc
      have hmp_eval := measurePreserving_eval
        (fun _ : Fin n ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) i
      refine ⟨(hmeas_E.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
      change Measure.map ((fun u : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ∑ r : Fin 2, u r ^ 2) ∘
          Function.eval i) μ₂ = expMeasure 1
      rw [← Measure.map_map hmeas_E (measurable_pi_apply i), hmp_eval.map_eq, hlaw_u]
    have hpre_scale :
        (fun G : Matrix (Fin n) (Fin 2) ℝ ↦ (√(2 : ℝ))⁻¹ • G) ⁻¹'
          {S : Matrix (Fin n) (Fin 2) ℝ | ‖C * S‖ < √α * ‖C‖} =
        F ⁻¹' {y : Fin n → Fin 2 → ℝ | ∑ i, w i * E i y < α} := by
      ext G
      simp only [mem_preimage, mem_ofPred_eq]
      have hnorm_smul : ‖C * ((√(2 : ℝ))⁻¹ • G)‖ ^ 2 = (1 / 2 : ℝ) * ‖C * G‖ ^ 2 := by
        rw [Matrix.mul_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, inv_pow,
          Real.sq_sqrt (by norm_num), one_div]
      have hlt_sq : ‖C * ((√(2 : ℝ))⁻¹ • G)‖ < √α * ‖C‖ ↔
          ‖C * ((√(2 : ℝ))⁻¹ • G)‖ ^ 2 < α * ‖C‖ ^ 2 := by
        have h1 : 0 ≤ ‖C * ((√(2 : ℝ))⁻¹ • G)‖ := norm_nonneg _
        have h2 : 0 ≤ √α * ‖C‖ := by positivity
        rw [← Real.sq_sqrt hα_pos.le, ← mul_pow, Real.sq_sqrt hα_pos.le]
        exact ⟨fun h ↦ sq_lt_sq' (by linarith) h,
          fun h ↦ lt_of_pow_lt_pow_left₀ 2 h2 h⟩
      have hsum_w : ∑ i : Fin n, w i * E i (F G) =
          ((1 / 2 : ℝ) * ‖C * G‖ ^ 2) / ‖C‖ ^ 2 := by
        have hF_apply : ∀ i r, F G i r = (Qᵀ * G) i r := fun i r ↦ rfl
        simp_rw [E, hF_apply, w]
        rw [h_mul_norm_sq G]
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlt_sq, hnorm_smul, hsum_w, div_lt_iff₀ hC_sq_pos]
    have hms_top : MeasurableSet {S : Matrix (Fin n) (Fin 2) ℝ | ‖C * S‖ < √α * ‖C‖} :=
      measurableSet_lt (continuous_mul_frobeniusNorm C).measurable measurable_const
    have hms_y : MeasurableSet {y : Fin n → Fin 2 → ℝ | ∑ i, w i * E i y < α} :=
      measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ ↦
        ((Finset.measurable_sum Finset.univ fun r _ ↦
          ((measurable_pi_apply r).comp (measurable_pi_apply i)).pow_const 2).const_mul _
          ).const_mul _) measurable_const
    rw [← hmp_scale.measureReal_preimage hms_top.nullMeasurableSet, hpre_scale,
      hF_mp.measureReal_preimage hms_y.nullMeasurableSet]
    exact hE_indep.measureReal_sum_weighted_exp_lt_le hE_law hw_nn hw_sum hα_pos hα_half

/-- **Coarse lower-tail small-ball bound (`α` upper bound) for two-column Gaussian sketches.** -/
theorem measureReal_frobeniusNorm_mul_gaussian_lt_le_self {ι : Type*} [Fintype ι]
    (n : ℕ) (C : Matrix ι (Fin n) ℝ) {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹).real
        {S : Matrix (Fin n) (Fin 2) ℝ | ‖C * S‖ < √α * ‖C‖} ≤
      α :=
  (measureReal_frobeniusNorm_mul_gaussian_lt_le n C hα_pos hα_half).trans
    (one_sub_exp_neg_le_self α)

/-- **Coarse lower-tail small-ball bound (`HasLaw` form).** -/
theorem measureReal_frobeniusNorm_mul_gaussian_lt_le_of_hasLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} (n : ℕ)
    {S : Ω → Matrix (Fin n) (Fin 2) ℝ}
    (hS : HasLaw S (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹) P)
    (C : Matrix ι (Fin n) ℝ) {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    P.real {ω | ‖C * S ω‖ < √α * ‖C‖} ≤ 1 - Real.exp (-α) := by
  have hms : MeasurableSet {X : Matrix (Fin n) (Fin 2) ℝ | ‖C * X‖ < √α * ‖C‖} :=
    measurableSet_lt (continuous_mul_frobeniusNorm C).measurable measurable_const
  rw [hS.measureReal_eq hms]
  exact measureReal_frobeniusNorm_mul_gaussian_lt_le n C hα_pos hα_half

/-- **Coarse two-sided Frobenius sketching guarantee.** For `0 < δ ≤ 1` and
`Π ~ scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹`,
`1 - δ ≤ P(√(δ / 2) * ‖C‖_F ≤ ‖C * Π‖_F ∧ ‖C * Π‖_F ≤ √(2 / δ) * ‖C‖_F)`. -/
theorem measureReal_frobeniusNorm_mul_gaussian_two_sided_ge {ι : Type*} [Fintype ι]
    (n : ℕ) (C : Matrix ι (Fin n) ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_one : δ ≤ 1) :
    1 - δ ≤
      (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹).real
        {S : Matrix (Fin n) (Fin 2) ℝ |
          √(δ / 2) * ‖C‖ ≤ ‖C * S‖ ∧ ‖C * S‖ ≤ √(2 / δ) * ‖C‖} := by
  let μ := TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹
  let E : Set (Matrix (Fin n) (Fin 2) ℝ) :=
    {S | √(δ / 2) * ‖C‖ ≤ ‖C * S‖ ∧ ‖C * S‖ ≤ √(2 / δ) * ‖C‖}
  let E₁ : Set (Matrix (Fin n) (Fin 2) ℝ) := {S | ‖C * S‖ < √(δ / 2) * ‖C‖}
  let E₂ : Set (Matrix (Fin n) (Fin 2) ℝ) := {S | √(2 / δ) * ‖C‖ < ‖C * S‖}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const (continuous_mul_frobeniusNorm C).measurable).inter
      (measurableSet_le (continuous_mul_frobeniusNorm C).measurable measurable_const)
  have hcompl : Eᶜ = E₁ ∪ E₂ := by
    ext S
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union, E, E₁, E₂, not_and_or, not_le]
  have h1 : μ.real E₁ ≤ δ / 2 :=
    measureReal_frobeniusNorm_mul_gaussian_lt_le_self n C (half_pos hδ_pos) (by linarith)
  have h2 : μ.real E₂ ≤ δ / 2 :=
    measureReal_frobeniusNorm_mul_gaussian_gt_le (k := 2) (by decide) C hδ_pos
  have hcompl_le : μ.real Eᶜ ≤ δ := by
    rw [hcompl]
    exact (measureReal_union_le E₁ E₂).trans (by linarith)
  rw [probReal_compl_eq_one_sub hE_meas] at hcompl_le
  linarith

/-- **Coarse two-sided Frobenius sketching guarantee (`HasLaw` form).** -/
theorem measureReal_frobeniusNorm_mul_gaussian_two_sided_ge_of_hasLaw {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} (n : ℕ)
    {S : Ω → Matrix (Fin n) (Fin 2) ℝ}
    (hS : HasLaw S (TauCeti.Probability.scaledGaussianMatrix n 2 (√(2 : ℝ))⁻¹) P)
    (C : Matrix ι (Fin n) ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_one : δ ≤ 1) :
    1 - δ ≤ P.real {ω | √(δ / 2) * ‖C‖ ≤ ‖C * S ω‖ ∧ ‖C * S ω‖ ≤ √(2 / δ) * ‖C‖} := by
  have hE_meas : MeasurableSet {X : Matrix (Fin n) (Fin 2) ℝ |
      √(δ / 2) * ‖C‖ ≤ ‖C * X‖ ∧ ‖C * X‖ ≤ √(2 / δ) * ‖C‖} :=
    (measurableSet_le measurable_const (continuous_mul_frobeniusNorm C).measurable).inter
      (measurableSet_le (continuous_mul_frobeniusNorm C).measurable measurable_const)
  rw [hS.measureReal_eq hE_meas]
  exact measureReal_frobeniusNorm_mul_gaussian_two_sided_ge n C hδ_pos hδ_one

end CoarseTwoSidedBounds

end Matrix
