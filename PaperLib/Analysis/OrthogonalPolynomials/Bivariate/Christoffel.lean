module

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Linear Christoffel Modifications and Quadratic Change of Variables for Bivariate OPS

Algebraic and measure-theoretic infrastructure for degree-`1` homogeneous Christoffel
modifications `W^*(x, y) = (a x + b y) W(x, y)` of bivariate orthogonal polynomial systems and
for planar reflection symmetries and the quadratic change of variables `(x, y) ↦ (x^2, y^2)`.

## Main declarations

* **Linear Christoffel modifications**: `BivariateOrthogonal.christoffelShortM`,
  `BivariateOrthogonal.christoffelShortM_def`, `BivariateOrthogonal.christoffelShortN`,
  `BivariateOrthogonal.christoffelShortN_def`, `BivariateOrthogonal.christoffel_linear_rel`,
  `BivariateOrthogonal.christoffel_linear_mul_rel`,
  `BivariateOrthogonal.christoffel_linear_rel_unique`,
  `BivariateOrthogonal.christoffel_linear_mul_rel_unique`,
  `BivariateOrthogonal.isUnit_christoffelShortN`,
  `BivariateOrthogonal.rank_christoffelShortM`.
* **Planar reflection symmetries**: `BivariateOrthogonal.IsXSymmetricDomain`,
  `BivariateOrthogonal.IsYSymmetricDomain`, `BivariateOrthogonal.IsXYSymmetricDomain`,
  `BivariateOrthogonal.IsCentrallySymmetricDomain`,
  `BivariateOrthogonal.isCentrallySymmetricDomain_of_isXYSymmetricDomain`,
  `BivariateOrthogonal.integral_eq_zero_of_neg_fst`,
  `BivariateOrthogonal.integral_eq_zero_of_neg_snd`,
  `BivariateOrthogonal.integral_eq_zero_of_neg_neg`,
  `BivariateOrthogonal.integrableOn_iff_openQuadrants_of_isXYSymmetricDomain`,
  `BivariateOrthogonal.integral_eq_sum_openQuadrants_of_isXYSymmetricDomain`,
  `BivariateOrthogonal.integral_eq_four_mul_openQuadrant_of_xySymmetric`.
* **Quadratic change of variables**: `BivariateOrthogonal.quadMap`,
  `BivariateOrthogonal.quadSqrtMap`, `BivariateOrthogonal.quadImageDomain`,
  `BivariateOrthogonal.measurableSet_quadImageDomain`, `BivariateOrthogonal.quadPreimageDomain`,
  `BivariateOrthogonal.measurableSet_quadPreimageDomain`,
  `BivariateOrthogonal.isXYSymmetricDomain_quadPreimageDomain`,
  `BivariateOrthogonal.quadMap_integrableOn_openQuadrant_iff`,
  `BivariateOrthogonal.integral_quadMap_openQuadrant_eq`,
  `BivariateOrthogonal.quadMap_integrableOn_iff_of_xySymmetric`,
  `BivariateOrthogonal.quadMap_integrableOn_iff_of_xySymmetric'`,
  `BivariateOrthogonal.integral_quadMap_eq_of_xySymmetric`,
  `BivariateOrthogonal.integral_quadMap_eq_of_xySymmetric'`,
  `BivariateOrthogonal.quadPreimage_integrableOn_iff`,
  `BivariateOrthogonal.integral_quadPreimage_eq`.
* **Non-vacuity witnesses**: `BivariateOrthogonal.isBivariateWeight_add_coord_Icc_unitSquare`,
  `BivariateOrthogonal.exists_christoffel_linear_Icc_unitSquare`,
  `BivariateOrthogonal.integral_quadMap_Icc_symmSquare`,
  `BivariateOrthogonal.integral_quadPreimage_Icc_unitSquare`.

## References

* Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, *Quadratic decomposition of
  bivariate orthogonal polynomials*, arXiv:2202.09575 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory MvPolynomial Set
open scoped Matrix Real

namespace BivariateOrthogonal
private lemma mem_restrictTotalDegree_chr {R : Type*} [CommSemiring R] {m : ℕ}
    {p : MvPolynomial (Fin 2) R} : p ∈ restrictTotalDegree (Fin 2) R m ↔ p.totalDegree ≤ m :=
  MvPolynomial.mem_restrictTotalDegree (Fin 2) m p

/-! ### 1. Linear Christoffel Modifications and Short Relations -/

section ChristoffelLinear
/-- The `(n + 2) × (n + 1)` linear Christoffel connection matrix
`M_{n+1} = G_{n+1} (a L_{n,1}ᵀ + b L_{n,2}ᵀ) (G^*_n)⁻¹` at shift index `n`. -/
def christoffelShortM (G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a b : ℝ) (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
  G (n + 1) * (a • (bivariateShiftMat₁ ℝ n)ᵀ + b • (bivariateShiftMat₂ ℝ n)ᵀ) * (GStar n)⁻¹

theorem christoffelShortM_def (G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (a b : ℝ) (n : ℕ) : christoffelShortM G GStar a b n =
      G (n + 1) * (a • (bivariateShiftMat₁ ℝ n)ᵀ + b • (bivariateShiftMat₂ ℝ n)ᵀ) *
        (GStar n)⁻¹ := rfl

/-- The `(n + 1) × (n + 1)` inverse Christoffel connection matrix `N_n = G^*_n G_n⁻¹`. -/
def christoffelShortN (G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := GStar n * (G n)⁻¹

theorem christoffelShortN_def (G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (n : ℕ) :
    christoffelShortN G GStar n = GStar n * (G n)⁻¹ := rfl

private lemma mul_linear_mem_restrictTotalDegree (a b : ℝ) {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ restrictTotalDegree (Fin 2) ℝ d) :
    (C a * X 0 + C b * X 1) * p ∈ restrictTotalDegree (Fin 2) ℝ (d + 1) := by
  have h1 : (C a * X 0 + C b * X (1 : Fin 2)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))
      ((totalDegree_mul _ _).trans (by simp [totalDegree_X])))
  have h2 := mem_restrictTotalDegree_chr.1 hp
  exact mem_restrictTotalDegree_chr.2 ((totalDegree_mul _ _).trans (by omega))

private lemma shiftComb_mulVec_bivariateXVec (a b : ℝ) (n : ℕ) :
    (((a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).map C) *ᵥ
        bivariateXVec ℝ (n + 1)) =
      fun i ↦ (C a * X 0 + C b * X 1) * bivariateXVec ℝ n i := by
  funext i
  have h1 := congrFun (bivariateShiftMat₁_mulVec_bivariateXVec ℝ n) i
  have h2 := congrFun (bivariateShiftMat₂_mulVec_bivariateXVec ℝ n) i
  have hsplit : (((a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).map C) *ᵥ
      bivariateXVec ℝ (n + 1)) i =
    C a * (((bivariateShiftMat₁ ℝ n).map C) *ᵥ bivariateXVec ℝ (n + 1)) i +
      C b * (((bivariateShiftMat₂ ℝ n).map C) *ᵥ bivariateXVec ℝ (n + 1)) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hsplit, h1, h2]; ring

private lemma linear_mul_sub_shiftComb_mem {P₁ P₂ : ∀ m : ℕ, Fin (m + 1) → MvPolynomial (Fin 2) ℝ}
    (hP₁ : IsBivariateMonicPS P₁) (hP₂ : IsBivariateMonicPS P₂) (a b : ℝ) (n : ℕ)
    (i : Fin (n + 1)) :
    (C a * X 0 + C b * X 1) * P₁ n i -
        (((a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).map C) *ᵥ P₂ (n + 1)) i ∈
      restrictTotalDegree (Fin 2) ℝ n := by
  let S := a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n
  have hX := congrFun (shiftComb_mulVec_bivariateXVec a b n) i
  have hmulVec : ((S.map C) *ᵥ P₂ (n + 1)) i - ((S.map C) *ᵥ bivariateXVec ℝ (n + 1)) i =
      ∑ j : Fin (n + 2), C (S i j) * (P₂ (n + 1) j - bivariateXVec ℝ (n + 1) j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [show (C a * X 0 + C b * X 1) * P₁ n i - ((S.map C) *ᵥ P₂ (n + 1)) i =
      (C a * X 0 + C b * X 1) * (P₁ n i - bivariateXVec ℝ n i) -
        ∑ j : Fin (n + 2), C (S i j) * (P₂ (n + 1) j - bivariateXVec ℝ (n + 1) j) by
      rw [← hmulVec, hX]; ring]
  refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j _ ↦ ?_)
  · cases n with
    | zero =>
      rw [Fin.eq_zero i, isBivariateMonicPS_zero hP₁, bivariateXVec_zero, sub_self, mul_zero]
      exact Submodule.zero_mem _
    | succ m => exact mul_linear_mem_restrictTotalDegree a b (hP₁.sub_mem_restrictTotalDegree m i)
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ (S i j) (hP₂.sub_mem_restrictTotalDegree n j)

private lemma bivariateInner_christoffel_eq (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (a b : ℝ)
    (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω (fun z ↦ (a * z.1 + b * z.2) * W z) p q =
      bivariateInner Ω W p ((C a * X 0 + C b * X 1) * q) := by
  rw [bivariateInner_def, bivariateInner_def]; congr 1; ext z
  simp only [eval2Prod_mul, eval2Prod_add, eval2Prod_C, eval2Prod_X_zero, eval2Prod_X_one]; ring

private lemma rank_shiftComb (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    (a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).rank = n + 1 := by
  set S := a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n
  refine le_antisymm S.rank_le_height ?_
  rcases hab with ha | hb
  · set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := S.submatrix id Fin.castSucc
    have hA_ut : A.IsUpperTriangular := fun i j hij ↦ by
      have hij' : j.val < i.val := hij
      simp only [A, S, Matrix.submatrix_apply, id_eq, Fin.val_castSucc, Matrix.add_apply,
        Matrix.smul_apply, bivariateShiftMat₁_apply, bivariateShiftMat₂_apply, smul_eq_mul]
      rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]; ring
    have hA_det : A.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hA_ut, Finset.prod_ne_zero_iff]
      intro i _; change A i i ≠ 0
      simp only [A, S, Matrix.submatrix_apply, id_eq, Fin.val_castSucc, Matrix.add_apply,
        Matrix.smul_apply, bivariateShiftMat₁_apply, bivariateShiftMat₂_apply, smul_eq_mul,
        ↓reduceIte]
      rw [ite_eq_right (fun h ↦ by omega)]; simpa using ha
    exact (show A.rank = n + 1 by simpa using Matrix.rank_of_det_ne_zero hA_det).symm.trans_le
      (S.rank_submatrix_le id Fin.castSucc)
  · set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := S.submatrix id Fin.succ
    have hB_lt : B.IsLowerTriangular := fun i j hij ↦ by
      have hij' : i.val < j.val := hij
      simp only [B, S, Matrix.submatrix_apply, id_eq, Fin.val_succ, Matrix.add_apply,
        Matrix.smul_apply, bivariateShiftMat₁_apply, bivariateShiftMat₂_apply, smul_eq_mul]
      rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]; ring
    have hB_det : B.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular B hB_lt, Finset.prod_ne_zero_iff]
      intro i _; change B i i ≠ 0
      simp only [B, S, Matrix.submatrix_apply, id_eq, Fin.val_succ, Matrix.add_apply,
        Matrix.smul_apply, bivariateShiftMat₁_apply, bivariateShiftMat₂_apply, smul_eq_mul,
        ↓reduceIte]
      rw [ite_eq_right (fun h ↦ by omega)]; simpa using hb
    exact (show B.rank = n + 1 by simpa using Matrix.rank_of_det_ne_zero hB_det).symm.trans_le
      (S.rank_submatrix_le id Fin.succ)
variable {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
  {P PStar : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
  {G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {a b : ℝ}
/-- Direct short Christoffel relation `P_{n+1} = P^*_{n+1} + M_{n+1} P^*_n` between the MOPS `P`
for `W` and the MOPS `PStar` for `(a x + b y) W`. -/
theorem christoffel_linear_rel (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar) (n : ℕ) :
    P (n + 1) = PStar (n + 1) + ((christoffelShortM G GStar a b n).map C) *ᵥ PStar n := by
  funext i
  let WStar : ℝ × ℝ → ℝ := fun z ↦ (a * z.1 + b * z.2) * W z
  let S := a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n
  have hdiff_mem : P (n + 1) i - PStar (n + 1) i ∈ restrictTotalDegree (Fin 2) ℝ n := by
    rw [show P (n + 1) i - PStar (n + 1) i = (P (n + 1) i - bivariateXVec ℝ (n + 1) i) -
        (PStar (n + 1) i - bivariateXVec ℝ (n + 1) i) by ring]
    exact Submodule.sub_mem _ (hP.monicPS.sub_mem_restrictTotalDegree n i)
      (hPStar.monicPS.sub_mem_restrictTotalDegree n i)
  have hproj := hPStar.eq_sum_proj hdiff_mem
  have hvanish : ∀ m < n, ∀ j : Fin (m + 1),
      bivariateInner Ω WStar (P (n + 1) i - PStar (n + 1) i) (PStar m j) = 0 := fun m hm j ↦ by
    rw [show P (n + 1) i - PStar (n + 1) i = P (n + 1) i + (-1 : ℝ) • PStar (n + 1) i by
        rw [neg_one_smul, sub_eq_add_neg],
      hPStar.bivariateInner_add_left, bivariateInner_smul_left,
      hPStar.bivariateInner_ne (by omega : n + 1 ≠ m) i j, mul_zero, add_zero,
      bivariateInner_christoffel_eq]
    exact hP.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt i ((mem_restrictTotalDegree_chr.1
      (mul_linear_mem_restrictTotalDegree a b
        (hPStar.monicPS.mem_restrictTotalDegree m j))).trans_lt (by omega))
  have htop_inner : (fun j : Fin (n + 1) ↦
      bivariateInner Ω WStar (P (n + 1) i - PStar (n + 1) i) (PStar n j)) =
        (G (n + 1) * Sᵀ) i := by
    funext j
    rw [show P (n + 1) i - PStar (n + 1) i = P (n + 1) i + (-1 : ℝ) • PStar (n + 1) i by
        rw [neg_one_smul, sub_eq_add_neg],
      hPStar.bivariateInner_add_left, bivariateInner_smul_left,
      hPStar.bivariateInner_ne (Nat.succ_ne_self n) i j, mul_zero, add_zero,
      bivariateInner_christoffel_eq]
    have hrem := linear_mul_sub_shiftComb_mem hPStar.monicPS hP.monicPS a b n j
    have horth := hP.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt i
      ((mem_restrictTotalDegree_chr.1 hrem).trans_lt (Nat.lt_succ_self n))
    rw [show (C a * X 0 + C b * X 1) * PStar n j =
        ((C a * X 0 + C b * X 1) * PStar n j - ((S.map C) *ᵥ P (n + 1)) j) +
          ((S.map C) *ᵥ P (n + 1)) j by ring,
      bivariateInner_comm, hP.bivariateInner_add_left,
      bivariateInner_comm _ _ _ (P (n + 1) i), horth, zero_add, bivariateInner_comm]
    simpa [bivariateGram_apply, hP.bivariateGram_eq (n + 1)] using
      congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ ↦ M i j)
        (hP.bivariateGram_linear_map_right S (P (n + 1)) (P (n + 1)))
  rw [Finset.sum_range_succ] at hproj
  have hlow_zero : ∑ m ∈ Finset.range n, ∑ k : Fin (m + 1),
      C (((GStar m)⁻¹ *ᵥ (fun j ↦
        bivariateInner Ω WStar (P (n + 1) i - PStar (n + 1) i) (PStar m j))) k) *
          PStar m k = 0 := Finset.sum_eq_zero fun m hm ↦ by
    simp [show (fun j : Fin (m + 1) ↦
      bivariateInner Ω WStar (P (n + 1) i - PStar (n + 1) i) (PStar m j)) = 0 from
      funext fun j ↦ hvanish m (Finset.mem_range.mp hm) j]
  rw [hlow_zero, zero_add, htop_inner] at hproj
  have hcoef (k : Fin (n + 1)) :
      ((GStar n)⁻¹ *ᵥ (G (n + 1) * Sᵀ) i) k = christoffelShortM G GStar a b n i k := by
    have hGStar_symm : ((GStar n)⁻¹)ᵀ = (GStar n)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hPStar.isSymm_gram n]
    calc ((GStar n)⁻¹ *ᵥ (G (n + 1) * Sᵀ) i) k
        = ((G (n + 1) * Sᵀ) * ((GStar n)⁻¹)ᵀ) i k := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      _ = christoffelShortM G GStar a b n i k := by
          rw [hGStar_symm, christoffelShortM_def]; simp [S, Matrix.transpose_add]
  have hsum_eq : ∑ k : Fin (n + 1), C (((GStar n)⁻¹ *ᵥ (G (n + 1) * Sᵀ) i) k) * PStar n k =
      (((christoffelShortM G GStar a b n).map C) *ᵥ PStar n) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoef k, Matrix.map_apply]
  rw [hsum_eq] at hproj; simpa [Pi.add_apply, sub_eq_iff_eq_add'] using hproj

/-- Inverse short Christoffel relation
`(a X₀ + b X₁) P^*_n = (a L_{n,1} + b L_{n,2}) P_{n+1} + N_n P_n` between the MOPS `P` for `W`
and the MOPS `PStar` for `(a x + b y) W`. -/
theorem christoffel_linear_mul_rel (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar) (n : ℕ) :
    (fun i ↦ (C a * X 0 + C b * X 1) * PStar n i) =
      ((a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).map C) *ᵥ P (n + 1) +
        ((christoffelShortN G GStar n).map C) *ᵥ P n := by
  funext i
  let WStar : ℝ × ℝ → ℝ := fun z ↦ (a * z.1 + b * z.2) * W z
  let S := a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n
  let R := (C a * X 0 + C b * X 1) * PStar n i - ((S.map C) *ᵥ P (n + 1)) i
  have hproj := hP.eq_sum_proj (linear_mul_sub_shiftComb_mem hPStar.monicPS hP.monicPS a b n i)
  have hR_inner : ∀ m ≤ n, ∀ j : Fin (m + 1),
      bivariateInner Ω W R (P m j) = bivariateInner Ω WStar (PStar n i) (P m j) := fun m hm j ↦ by
    have hshift_orth : bivariateInner Ω W (((S.map C) *ᵥ P (n + 1)) i) (P m j) = 0 := by
      simpa [bivariateGram_apply, hP.bivariateGram_ne (by omega : n + 1 ≠ m)] using
        congrArg (fun M : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ ↦ M i j)
          (hP.bivariateGram_linear_map_left S (P (n + 1)) (P m))
    rw [show R = (C a * X 0 + C b * X 1) * PStar n i + (-1 : ℝ) • (((S.map C) *ᵥ P (n + 1)) i) by
        simp [R, sub_eq_add_neg],
      hP.bivariateInner_add_left, bivariateInner_smul_left, hshift_orth, mul_zero, add_zero,
      bivariateInner_comm, ← bivariateInner_christoffel_eq, bivariateInner_comm]
  have hvanish : ∀ m < n, ∀ j : Fin (m + 1), bivariateInner Ω W R (P m j) = 0 := fun m hm j ↦ by
    rw [hR_inner m hm.le j]
    exact hPStar.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt i
      ((mem_restrictTotalDegree_chr.1 (hP.monicPS.mem_restrictTotalDegree m j)).trans_lt hm)
  have htop_inner : (fun j : Fin (n + 1) ↦ bivariateInner Ω W R (P n j)) = GStar n i := by
    funext j; rw [hR_inner n le_rfl j]
    cases n with
    | zero =>
      rw [Fin.eq_zero j, isBivariateMonicPS_zero hP.monicPS,
        ← isBivariateMonicPS_zero hPStar.monicPS]
      simpa [bivariateGram_apply] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M i 0) (hPStar.bivariateGram_eq 0)
    | succ m =>
      have hdiff_mem : P (m + 1) j - PStar (m + 1) j ∈ restrictTotalDegree (Fin 2) ℝ m := by
        rw [show P (m + 1) j - PStar (m + 1) j = (P (m + 1) j - bivariateXVec ℝ (m + 1) j) -
            (PStar (m + 1) j - bivariateXVec ℝ (m + 1) j) by ring]
        exact Submodule.sub_mem _ (hP.monicPS.sub_mem_restrictTotalDegree m j)
          (hPStar.monicPS.sub_mem_restrictTotalDegree m j)
      have horth := hPStar.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt i
        ((mem_restrictTotalDegree_chr.1 hdiff_mem).trans_lt (Nat.lt_succ_self m))
      rw [show P (m + 1) j = (P (m + 1) j - PStar (m + 1) j) + PStar (m + 1) j by ring,
        bivariateInner_comm, hPStar.bivariateInner_add_left,
        bivariateInner_comm _ _ _ (PStar (m + 1) i), horth, zero_add, bivariateInner_comm]
      simpa [bivariateGram_apply] using
        congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦ M i j)
          (hPStar.bivariateGram_eq (m + 1))
  rw [Finset.sum_range_succ] at hproj
  have hlow_zero : ∑ m ∈ Finset.range n, ∑ k : Fin (m + 1),
      C (((G m)⁻¹ *ᵥ (fun j ↦ bivariateInner Ω W R (P m j))) k) * P m k = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      simp [show (fun j : Fin (m + 1) ↦ bivariateInner Ω W R (P m j)) = 0 from
        funext fun j ↦ hvanish m (Finset.mem_range.mp hm) j]
  rw [hlow_zero, zero_add, htop_inner] at hproj
  have hcoef (k : Fin (n + 1)) :
      ((G n)⁻¹ *ᵥ GStar n i) k = christoffelShortN G GStar n i k := by
    have hG_symm : ((G n)⁻¹)ᵀ = (G n)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hP.isSymm_gram n]
    calc ((G n)⁻¹ *ᵥ GStar n i) k = (GStar n * ((G n)⁻¹)ᵀ) i k := by
          simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      _ = christoffelShortN G GStar n i k := by rw [hG_symm, christoffelShortN_def]
  have hsum_eq : ∑ k : Fin (n + 1), C (((G n)⁻¹ *ᵥ GStar n i) k) * P n k =
      (((christoffelShortN G GStar n).map C) *ᵥ P n) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoef k, Matrix.map_apply]
  rw [hsum_eq] at hproj; simpa [R, Pi.add_apply, sub_eq_iff_eq_add'] using hproj

private lemma mulVec_map_C_unique {r m : ℕ} {V : Fin (m + 1) → MvPolynomial (Fin 2) ℝ}
    (hV : LinearIndependent ℝ V) {A B : Matrix (Fin r) (Fin (m + 1)) ℝ}
    (hAB : ∀ i, ((A.map C) *ᵥ V) i = ((B.map C) *ᵥ V) i) : A = B := by
  ext i j; have hi := hAB i
  have hlin : ∑ k : Fin (m + 1), (A i k - B i k) • V k = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hi; simpa [smul_eq_C_mul, sub_mul] using hi
  exact sub_eq_zero.mp
    (linearIndependent_iff'.mp hV Finset.univ (fun k ↦ A i k - B i k) hlin j (Finset.mem_univ j))

/-- Uniqueness of the direct Christoffel connection matrix `christoffelShortM G GStar a b n`. -/
theorem christoffel_linear_rel_unique (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar) (n : ℕ)
    {M : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ}
    (hM : P (n + 1) = PStar (n + 1) + (M.map C) *ᵥ PStar n) :
    M = christoffelShortM G GStar a b n :=
  mulVec_map_C_unique (hPStar.monicPS.linearIndependent_level n) fun i ↦ add_left_cancel (by
    simpa only [Pi.add_apply] using congrFun (hM.symm.trans (christoffel_linear_rel hP hPStar n)) i)

/-- Uniqueness of the inverse Christoffel connection matrix `christoffelShortN G GStar n`. -/
theorem christoffel_linear_mul_rel_unique (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar) (n : ℕ)
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hN : (fun i ↦ (C a * X 0 + C b * X 1) * PStar n i) =
      ((a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n).map C) *ᵥ P (n + 1) +
        (N.map C) *ᵥ P n) :
    N = christoffelShortN G GStar n :=
  mulVec_map_C_unique (hP.monicPS.linearIndependent_level n) fun i ↦ add_left_cancel (by
    simpa only [Pi.add_apply] using
      congrFun (hN.symm.trans (christoffel_linear_mul_rel hP hPStar n)) i)

/-- The inverse Christoffel connection matrix `christoffelShortN G GStar n` is invertible. -/
theorem isUnit_christoffelShortN (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar) (n : ℕ) :
    IsUnit (christoffelShortN G GStar n) := by
  rw [christoffelShortN_def]
  exact (hPStar.isUnit_gram n).mul ((Matrix.isUnit_iff_isUnit_det _).mpr
    ((Matrix.isUnit_nonsing_inv_det_iff (A := G n)).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_gram n))))

/-- For any nontrivial linear factor (`a ≠ 0 ∨ b ≠ 0`), the `(n + 2) × (n + 1)` Christoffel
connection matrix `christoffelShortM G GStar a b n` has full column rank `n + 1`. -/
theorem rank_christoffelShortM (hP : IsBivariateMonicOPS Ω W P G)
    (hPStar : IsBivariateMonicOPS Ω (fun z ↦ (a * z.1 + b * z.2) * W z) PStar GStar)
    (hab : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    (christoffelShortM G GStar a b n).rank = n + 1 := by
  rw [christoffelShortM_def]
  have hG1 : IsUnit (G (n + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_gram (n + 1))
  have hGStar_inv : IsUnit ((GStar n)⁻¹).det :=
    (Matrix.isUnit_nonsing_inv_det_iff (A := GStar n)).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp (hPStar.isUnit_gram n))
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hGStar_inv,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hG1,
    show a • (bivariateShiftMat₁ ℝ n)ᵀ + b • (bivariateShiftMat₂ ℝ n)ᵀ =
      (a • bivariateShiftMat₁ ℝ n + b • bivariateShiftMat₂ ℝ n)ᵀ by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul],
    Matrix.rank_transpose]
  exact rank_shiftComb a b hab n
end ChristoffelLinear

/-! ### 2. Planar Reflection Symmetries -/

section PlanarSymmetry
/-- A subset `Ω ⊆ ℝ × ℝ` is `x`-symmetric if `(x, y) ∈ Ω` implies `(-x, y) ∈ Ω`. -/
def IsXSymmetricDomain (Ω : Set (ℝ × ℝ)) : Prop := ∀ x y : ℝ, (x, y) ∈ Ω → (-x, y) ∈ Ω

theorem isXSymmetricDomain_def (Ω : Set (ℝ × ℝ)) :
    IsXSymmetricDomain Ω = ∀ x y : ℝ, (x, y) ∈ Ω → (-x, y) ∈ Ω := rfl

@[simp, grind =] theorem isXSymmetricDomain_iff {Ω : Set (ℝ × ℝ)} :
    IsXSymmetricDomain Ω ↔ ∀ x y : ℝ, (x, y) ∈ Ω → (-x, y) ∈ Ω := Iff.rfl

/-- A subset `Ω ⊆ ℝ × ℝ` is `y`-symmetric if `(x, y) ∈ Ω` implies `(x, -y) ∈ Ω`. -/
def IsYSymmetricDomain (Ω : Set (ℝ × ℝ)) : Prop := ∀ x y : ℝ, (x, y) ∈ Ω → (x, -y) ∈ Ω

theorem isYSymmetricDomain_def (Ω : Set (ℝ × ℝ)) :
    IsYSymmetricDomain Ω = ∀ x y : ℝ, (x, y) ∈ Ω → (x, -y) ∈ Ω := rfl

@[simp, grind =] theorem isYSymmetricDomain_iff {Ω : Set (ℝ × ℝ)} :
    IsYSymmetricDomain Ω ↔ ∀ x y : ℝ, (x, y) ∈ Ω → (x, -y) ∈ Ω := Iff.rfl

/-- A subset `Ω ⊆ ℝ × ℝ` is `xy`-symmetric if it is both `x`-symmetric and `y`-symmetric. -/
def IsXYSymmetricDomain (Ω : Set (ℝ × ℝ)) : Prop := IsXSymmetricDomain Ω ∧ IsYSymmetricDomain Ω

theorem isXYSymmetricDomain_def (Ω : Set (ℝ × ℝ)) :
    IsXYSymmetricDomain Ω = (IsXSymmetricDomain Ω ∧ IsYSymmetricDomain Ω) := rfl

@[simp, grind =] theorem isXYSymmetricDomain_iff {Ω : Set (ℝ × ℝ)} :
    IsXYSymmetricDomain Ω ↔ IsXSymmetricDomain Ω ∧ IsYSymmetricDomain Ω := Iff.rfl

/-- A subset `Ω ⊆ ℝ × ℝ` is centrally symmetric if `(x, y) ∈ Ω` implies `(-x, -y) ∈ Ω`. -/
def IsCentrallySymmetricDomain (Ω : Set (ℝ × ℝ)) : Prop := ∀ x y : ℝ, (x, y) ∈ Ω → (-x, -y) ∈ Ω

theorem isCentrallySymmetricDomain_def (Ω : Set (ℝ × ℝ)) :
    IsCentrallySymmetricDomain Ω = ∀ x y : ℝ, (x, y) ∈ Ω → (-x, -y) ∈ Ω := rfl

@[simp, grind =] theorem isCentrallySymmetricDomain_iff {Ω : Set (ℝ × ℝ)} :
    IsCentrallySymmetricDomain Ω ↔ ∀ x y : ℝ, (x, y) ∈ Ω → (-x, -y) ∈ Ω := Iff.rfl

/-- Every `xy`-symmetric planar domain is centrally symmetric. -/
theorem isCentrallySymmetricDomain_of_isXYSymmetricDomain {Ω : Set (ℝ × ℝ)}
    (hΩ : IsXYSymmetricDomain Ω) : IsCentrallySymmetricDomain Ω :=
  fun x y hxy ↦ hΩ.2 (-x) y (hΩ.1 x y hxy)

private def signReflectEquiv (sx sy : Bool) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodCongr (if sx then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
    (if sy then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)

private lemma signReflectEquiv_apply (sx sy : Bool) (p : ℝ × ℝ) :
    signReflectEquiv sx sy p = (if sx then -p.1 else p.1, if sy then -p.2 else p.2) := by
  cases sx <;> cases sy <;> rfl

private lemma measurePreserving_signReflectEquiv (sx sy : Bool) :
    MeasurePreserving (signReflectEquiv sx sy) (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]; refine MeasurePreserving.prod ?_ ?_
  · cases sx <;> [exact MeasurePreserving.id volume; exact Measure.measurePreserving_neg volume]
  · cases sy <;> [exact MeasurePreserving.id volume; exact Measure.measurePreserving_neg volume]

private lemma preimage_signReflect_eq (sx sy : Bool) (s : Set (ℝ × ℝ)) :
    signReflectEquiv sx sy ⁻¹' s = signReflectEquiv sx sy '' s := by
  ext p; refine ⟨fun hp ↦ ⟨signReflectEquiv sx sy p, hp, ?_⟩, ?_⟩
  · cases sx <;> cases sy <;> simp [signReflectEquiv_apply]
  · rintro ⟨q, hq, rfl⟩
    have hinv : signReflectEquiv sx sy (signReflectEquiv sx sy q) = q := by
      cases sx <;> cases sy <;> simp [signReflectEquiv_apply]
    simpa [hinv] using hq

private lemma preimage_neg_fst_of_isXSymmetricDomain {Ω : Set (ℝ × ℝ)}
    (hΩ : IsXSymmetricDomain Ω) : signReflectEquiv true false ⁻¹' Ω = Ω := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, signReflectEquiv_apply, ↓reduceIte]
  exact ⟨fun h ↦ by simpa using hΩ (-x) y h, fun h ↦ hΩ x y h⟩

private lemma preimage_neg_snd_of_isYSymmetricDomain {Ω : Set (ℝ × ℝ)}
    (hΩ : IsYSymmetricDomain Ω) : signReflectEquiv false true ⁻¹' Ω = Ω := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, signReflectEquiv_apply, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h ↦ by simpa using hΩ x (-y) h, fun h ↦ hΩ x y h⟩

private lemma preimage_neg_neg_of_isCentrallySymmetricDomain {Ω : Set (ℝ × ℝ)}
    (hΩ : IsCentrallySymmetricDomain Ω) : signReflectEquiv true true ⁻¹' Ω = Ω := by
  ext ⟨x, y⟩; simp only [Set.mem_preimage, signReflectEquiv_apply, ↓reduceIte]
  exact ⟨fun h ↦ by simpa using hΩ (-x) (-y) h, fun h ↦ hΩ x y h⟩

private lemma integral_eq_zero_of_signReflect (sx sy : Bool) {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hpre : signReflectEquiv sx sy ⁻¹' Ω = Ω) {f : ℝ × ℝ → ℝ}
    (hodd : ∀ p ∈ Ω, f (signReflectEquiv sx sy p) = -f p) : ∫ p in Ω, f p = 0 := by
  let e := signReflectEquiv sx sy
  have hpres := (measurePreserving_signReflectEquiv sx sy).setIntegral_preimage_emb
    e.measurableEmbedding f Ω
  rw [hpre] at hpres
  have hneg : ∫ p in Ω, f (e p) = -∫ p in Ω, f p := by
    rw [← integral_neg]; exact setIntegral_congr_fun hΩ_meas hodd
  linarith

/-- On an `x`-symmetric measurable domain `Ω`, the integral of any `x`-odd function vanishes. -/
theorem integral_eq_zero_of_neg_fst {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsXSymmetricDomain Ω) {f : ℝ × ℝ → ℝ}
    (hodd : ∀ x y : ℝ, (x, y) ∈ Ω → f (-x, y) = -f (x, y)) : ∫ p in Ω, f p = 0 :=
  integral_eq_zero_of_signReflect true false hΩ_meas (preimage_neg_fst_of_isXSymmetricDomain hΩ)
    fun ⟨x, y⟩ hxy ↦ hodd x y hxy

/-- On a `y`-symmetric measurable domain `Ω`, the integral of any `y`-odd function vanishes. -/
theorem integral_eq_zero_of_neg_snd {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsYSymmetricDomain Ω) {f : ℝ × ℝ → ℝ}
    (hodd : ∀ x y : ℝ, (x, y) ∈ Ω → f (x, -y) = -f (x, y)) : ∫ p in Ω, f p = 0 :=
  integral_eq_zero_of_signReflect false true hΩ_meas (preimage_neg_snd_of_isYSymmetricDomain hΩ)
    fun ⟨x, y⟩ hxy ↦ hodd x y hxy

/-- On a centrally symmetric measurable domain `Ω`, the integral of any centrally odd function
vanishes. -/
theorem integral_eq_zero_of_neg_neg {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsCentrallySymmetricDomain Ω) {f : ℝ × ℝ → ℝ}
    (hodd : ∀ x y : ℝ, (x, y) ∈ Ω → f (-x, -y) = -f (x, y)) : ∫ p in Ω, f p = 0 :=
  integral_eq_zero_of_signReflect true true hΩ_meas
    (preimage_neg_neg_of_isCentrallySymmetricDomain hΩ) fun ⟨x, y⟩ hxy ↦ hodd x y hxy

private def openFirstQuadrant : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}

private lemma measurableSet_openFirstQuadrant : MeasurableSet openFirstQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

private lemma volume_coordAxes_eq_zero : volume {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} = 0 := by
  have hsub : {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} ⊆
      ({(0 : ℝ)} ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ {(0 : ℝ)}) := by
    rintro ⟨x, y⟩ (rfl | rfl) <;> [exact Or.inl ⟨rfl, trivial⟩; exact Or.inr ⟨trivial, rfl⟩]
  refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

private def openSignQuadrant (sx sy : Bool) : Set (ℝ × ℝ) :=
  signReflectEquiv sx sy '' openFirstQuadrant

private lemma measurableSet_openSignQuadrant (sx sy : Bool) :
    MeasurableSet (openSignQuadrant sx sy) := by
  rw [openSignQuadrant, ← preimage_signReflect_eq]
  exact (signReflectEquiv sx sy).measurable measurableSet_openFirstQuadrant

private lemma mem_openSignQuadrant (sx sy : Bool) (p : ℝ × ℝ) :
    p ∈ openSignQuadrant sx sy ↔
      0 < (if sx then -p.1 else p.1) ∧ 0 < (if sy then -p.2 else p.2) := by
  rw [openSignQuadrant, ← preimage_signReflect_eq]; simp [openFirstQuadrant, signReflectEquiv_apply]

private lemma disjoint_openSignQuadrant {s₁ s₂ : Bool × Bool} (hne : s₁ ≠ s₂) :
    Disjoint (openSignQuadrant s₁.1 s₁.2) (openSignQuadrant s₂.1 s₂.2) := by
  rw [Set.disjoint_left]; intro ⟨x, y⟩ h1 h2; rw [mem_openSignQuadrant] at h1 h2
  rcases s₁ with ⟨a₁, b₁⟩; rcases s₂ with ⟨a₂, b₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp_all only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] <;> linarith

private lemma compl_union_openSignQuadrants_subset_axes :
    (⋃ s : Bool × Bool, openSignQuadrant s.1 s.2)ᶜ ⊆ {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} := by
  intro ⟨x, y⟩ hnot
  simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_openSignQuadrant, not_exists] at hnot
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · exact absurd ⟨by simpa using hxneg, by simpa using hyneg⟩ (hnot (true, true))
    · exact Or.inr rfl
    · exact absurd ⟨by simpa using hxneg, by simpa using hypos⟩ (hnot (true, false))
  · exact Or.inl rfl
  · rcases lt_trichotomy y 0 with hyneg | rfl | hypos
    · exact absurd ⟨by simpa using hxpos, by simpa using hyneg⟩ (hnot (false, true))
    · exact Or.inr rfl
    · exact absurd ⟨by simpa using hxpos, by simpa using hypos⟩ (hnot (false, false))

private lemma ae_eq_biUnion_openSignQuadrants (Ω : Set (ℝ × ℝ)) :
    (⋃ s ∈ (Finset.univ : Finset (Bool × Bool)), Ω ∩ openSignQuadrant s.1 s.2 : Set (ℝ × ℝ))
      =ᵐ[volume] Ω := by
  rw [show (⋃ s ∈ (Finset.univ : Finset (Bool × Bool)), Ω ∩ openSignQuadrant s.1 s.2) =
      Ω ∩ ⋃ s : Bool × Bool, openSignQuadrant s.1 s.2 by ext p; simp]
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun p hp ↦ absurd hp.1.1 hp.2) measure_empty,
      measure_mono_null (fun p ⟨hpΩ, hpnot⟩ ↦
        compl_union_openSignQuadrants_subset_axes fun hmem ↦ hpnot ⟨hpΩ, hmem⟩)
        volume_coordAxes_eq_zero⟩

private lemma image_signReflect_inter_openFirstQuadrant {Ω : Set (ℝ × ℝ)}
    (hΩ : IsXYSymmetricDomain Ω) (sx sy : Bool) :
    signReflectEquiv sx sy '' (Ω ∩ openFirstQuadrant) = Ω ∩ openSignQuadrant sx sy := by
  have hpre : signReflectEquiv sx sy ⁻¹' Ω = Ω := by
    cases sx <;> cases sy
    · rfl
    · exact preimage_neg_snd_of_isYSymmetricDomain hΩ.2
    · exact preimage_neg_fst_of_isXSymmetricDomain hΩ.1
    · exact preimage_neg_neg_of_isCentrallySymmetricDomain
        (isCentrallySymmetricDomain_of_isXYSymmetricDomain hΩ)
  rw [← preimage_signReflect_eq, Set.preimage_inter, hpre, openSignQuadrant,
    ← preimage_signReflect_eq]

/-- Four-quadrant integrability folding on an `xy`-symmetric domain `Ω`: `f` is integrable on `Ω`
iff all four sign reflections `(x, y) ↦ f(±x, ±y)` are integrable on the open first quadrant
`Ω ∩ {p | 0 < p.1 ∧ 0 < p.2}`. -/
theorem integrableOn_iff_openQuadrants_of_isXYSymmetricDomain {Ω : Set (ℝ × ℝ)}
    (hΩ : IsXYSymmetricDomain Ω) {f : ℝ × ℝ → ℝ} :
    IntegrableOn f Ω ↔ ∀ s : Bool × Bool, IntegrableOn
      (fun p ↦ f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2))
      (Ω ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) := by
  change IntegrableOn f Ω ↔ ∀ s : Bool × Bool, IntegrableOn
    (fun p ↦ f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2)) (Ω ∩ openFirstQuadrant)
  have hcomp_eq (s : Bool × Bool) : (f ∘ signReflectEquiv s.1 s.2) =
      fun p ↦ f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2) := by
    funext p; simp [Function.comp_apply, signReflectEquiv_apply]
  rw [← integrableOn_congr_set_ae (ae_eq_biUnion_openSignQuadrants Ω), integrableOn_finset_iUnion]
  refine ⟨fun h s ↦ ?_, fun h s _ ↦ ?_⟩
  · have hs := h s (Finset.mem_univ s)
    rwa [← image_signReflect_inter_openFirstQuadrant hΩ s.1 s.2,
      (measurePreserving_signReflectEquiv s.1 s.2).integrableOn_image
        (signReflectEquiv s.1 s.2).measurableEmbedding, hcomp_eq s] at hs
  · rw [← image_signReflect_inter_openFirstQuadrant hΩ s.1 s.2,
      (measurePreserving_signReflectEquiv s.1 s.2).integrableOn_image
        (signReflectEquiv s.1 s.2).measurableEmbedding, hcomp_eq s]
    exact h s

/-- Four-quadrant Bochner integral folding on an `xy`-symmetric measurable domain `Ω`. -/
theorem integral_eq_sum_openQuadrants_of_isXYSymmetricDomain {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ : IsXYSymmetricDomain Ω) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f Ω) :
    ∫ p in Ω, f p = ∑ s : Bool × Bool, ∫ p in Ω ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
      f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2) := by
  change ∫ p in Ω, f p = ∑ s : Bool × Bool, ∫ p in Ω ∩ openFirstQuadrant,
    f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2)
  rw [← setIntegral_congr_set (ae_eq_biUnion_openSignQuadrants Ω),
    integral_biUnion_finset Finset.univ
      (fun s _ ↦ hΩ_meas.inter (measurableSet_openSignQuadrant s.1 s.2))
      (fun s₁ _ s₂ _ hne ↦ (disjoint_openSignQuadrant hne).inter_left' Ω |>.inter_right' Ω)
      (fun s _ ↦ hf.mono_set Set.inter_subset_left)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← image_signReflect_inter_openFirstQuadrant hΩ s.1 s.2,
    (measurePreserving_signReflectEquiv s.1 s.2).setIntegral_image_emb
      (signReflectEquiv s.1 s.2).measurableEmbedding]
  exact setIntegral_congr_fun (hΩ_meas.inter measurableSet_openFirstQuadrant) fun p _ ↦ by
    rw [signReflectEquiv_apply]

/-- Four-quadrant Bochner integral folding for an `xy`-even integrand on an `xy`-symmetric
measurable domain `Ω`. -/
theorem integral_eq_four_mul_openQuadrant_of_xySymmetric {Ω : Set (ℝ × ℝ)}
    (hΩ_meas : MeasurableSet Ω) (hΩ : IsXYSymmetricDomain Ω) {f : ℝ × ℝ → ℝ}
    (hf_symm : ∀ x y : ℝ, (x, y) ∈ Ω → f (-x, y) = f (x, y) ∧ f (x, -y) = f (x, y)) :
    ∫ p in Ω, f p = 4 * ∫ p in Ω ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, f p := by
  change ∫ p in Ω, f p = 4 * ∫ p in Ω ∩ openFirstQuadrant, f p
  have hrefl_eq : ∀ s : Bool × Bool, ∀ p ∈ Ω ∩ openFirstQuadrant,
      f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2) = f p := by
    rintro ⟨sx, sy⟩ ⟨x, y⟩ ⟨hxy, _⟩; cases sx <;> cases sy
    · rfl
    · exact (hf_symm x y hxy).2
    · exact (hf_symm x y hxy).1
    · exact ((hf_symm x (-y) (hΩ.2 x y hxy)).1).trans (hf_symm x y hxy).2
  by_cases hf : IntegrableOn f Ω
  · rw [integral_eq_sum_openQuadrants_of_isXYSymmetricDomain hΩ_meas hΩ hf]
    have hterm (s : Bool × Bool) : ∫ p in Ω ∩ openFirstQuadrant,
        f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2) =
      ∫ p in Ω ∩ openFirstQuadrant, f p :=
      setIntegral_congr_fun (hΩ_meas.inter measurableSet_openFirstQuadrant) (hrefl_eq s)
    change ∑ s : Bool × Bool, ∫ p in Ω ∩ openFirstQuadrant,
        f (if s.1 then -p.1 else p.1, if s.2 then -p.2 else p.2) =
      4 * ∫ p in Ω ∩ openFirstQuadrant, f p
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]; norm_num
  · have hf1 : ¬ IntegrableOn f (Ω ∩ openFirstQuadrant) := fun h1 ↦
      hf ((integrableOn_iff_openQuadrants_of_isXYSymmetricDomain hΩ).2 fun s ↦
        h1.congr_fun (fun p hp ↦ (hrefl_eq s p hp).symm)
          (hΩ_meas.inter measurableSet_openFirstQuadrant))
    rw [integral_undef hf, integral_undef hf1, mul_zero]
end PlanarSymmetry

/-! ### 3. Quadratic Change of Variables on Planar Domains -/

section QuadraticCoV
/-- Planar quadratic coordinate map `(x, y) ↦ (x^2, y^2)`. -/
def quadMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1 ^ 2, p.2 ^ 2)

theorem quadMap_def (p : ℝ × ℝ) : quadMap p = (p.1 ^ 2, p.2 ^ 2) := rfl

@[simp, grind =] theorem quadMap_apply (p : ℝ × ℝ) : quadMap p = (p.1 ^ 2, p.2 ^ 2) := rfl

/-- Planar square-root map `(u, v) ↦ (√u, √v)` on `ℝ × ℝ`. -/
def quadSqrtMap (q : ℝ × ℝ) : ℝ × ℝ := (√q.1, √q.2)

theorem quadSqrtMap_def (q : ℝ × ℝ) : quadSqrtMap q = (√q.1, √q.2) := rfl

@[simp, grind =] theorem quadSqrtMap_apply (q : ℝ × ℝ) : quadSqrtMap q = (√q.1, √q.2) := rfl

/-- Nonnegative-quadrant image domain `{q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (√q.1, √q.2) ∈ Ω}`. -/
def quadImageDomain (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (√q.1, √q.2) ∈ Ω}

theorem quadImageDomain_def (Ω : Set (ℝ × ℝ)) :
    quadImageDomain Ω = {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (√q.1, √q.2) ∈ Ω} := rfl

@[simp, grind =] theorem mem_quadImageDomain {Ω : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ quadImageDomain Ω ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (√q.1, √q.2) ∈ Ω := Iff.rfl

/-- If `Ω` is measurable, then `quadImageDomain Ω` is measurable. -/
theorem measurableSet_quadImageDomain {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) :
    MeasurableSet (quadImageDomain Ω) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (((Real.continuous_sqrt.comp continuous_fst).prodMk
        (Real.continuous_sqrt.comp continuous_snd)).measurable hΩ))

/-- Planar symmetric preimage domain `{p | (p.1 ^ 2, p.2 ^ 2) ∈ ΩStar}`. -/
def quadPreimageDomain (ΩStar : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p | (p.1 ^ 2, p.2 ^ 2) ∈ ΩStar}

theorem quadPreimageDomain_def (ΩStar : Set (ℝ × ℝ)) :
    quadPreimageDomain ΩStar = {p | (p.1 ^ 2, p.2 ^ 2) ∈ ΩStar} := rfl

@[simp, grind =] theorem mem_quadPreimageDomain {ΩStar : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ quadPreimageDomain ΩStar ↔ (p.1 ^ 2, p.2 ^ 2) ∈ ΩStar := Iff.rfl

/-- If `ΩStar` is measurable, then `quadPreimageDomain ΩStar` is measurable. -/
theorem measurableSet_quadPreimageDomain {ΩStar : Set (ℝ × ℝ)} (hΩStar : MeasurableSet ΩStar) :
    MeasurableSet (quadPreimageDomain ΩStar) :=
  (((continuous_pow 2).comp continuous_fst).prodMk
    ((continuous_pow 2).comp continuous_snd)).measurable hΩStar

/-- Every `quadPreimageDomain ΩStar` is `xy`-symmetric. -/
theorem isXYSymmetricDomain_quadPreimageDomain (ΩStar : Set (ℝ × ℝ)) :
    IsXYSymmetricDomain (quadPreimageDomain ΩStar) :=
  ⟨fun _ _ hxy ↦ by simpa using hxy, fun _ _ hxy ↦ by simpa using hxy⟩

private def fderivQuadMap (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (2 * p.1)).prodMap
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * p.2))

private lemma hasFDerivAt_quadMap (p : ℝ × ℝ) : HasFDerivAt quadMap (fderivQuadMap p) p := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.1) p.1 := by simpa using hasDerivAt_pow 2 p.1
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.2) p.2 := by simpa using hasDerivAt_pow 2 p.2
  change HasFDerivAt (Prod.map (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t ^ 2)) (fderivQuadMap p) p
  exact HasFDerivAt.prodMap (p := p) h1.hasFDerivAt h2.hasFDerivAt

private lemma det_fderivQuadMap (p : ℝ × ℝ) : (fderivQuadMap p).det = 4 * p.1 * p.2 := by
  change ((ContinuousLinearMap.toSpanSingleton ℝ (2 * p.1)).toLinearMap.prodMap
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * p.2)).toLinearMap).det = 4 * p.1 * p.2
  rw [LinearMap.det_prodMap, LinearMap.det_ring, LinearMap.det_ring]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  ring

private lemma injOn_quadMap_openFirstQuadrant : Set.InjOn quadMap openFirstQuadrant := by
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ h
  simp only [quadMap_apply, Prod.mk.injEq] at h
  exact Prod.ext (by simpa [Real.sqrt_sq hx₁.le, Real.sqrt_sq hx₂.le] using congrArg Real.sqrt h.1)
    (by simpa [Real.sqrt_sq hy₁.le, Real.sqrt_sq hy₂.le] using congrArg Real.sqrt h.2)

private def fderivQuadSqrtMap (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * √q.1))).prodMap
    (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * √q.2)))

private lemma hasFDerivAt_quadSqrtMap {q : ℝ × ℝ} (hq : q ∈ openFirstQuadrant) :
    HasFDerivAt quadSqrtMap (fderivQuadSqrtMap q) q := by
  change HasFDerivAt (Prod.map Real.sqrt Real.sqrt) (fderivQuadSqrtMap q) q
  exact HasFDerivAt.prodMap (p := q) (Real.hasDerivAt_sqrt hq.1.ne').hasFDerivAt
    (Real.hasDerivAt_sqrt hq.2.ne').hasFDerivAt

private lemma det_fderivQuadSqrtMap_of_openFirstQuadrant {q : ℝ × ℝ}
    (hq : q ∈ openFirstQuadrant) :
    (fderivQuadSqrtMap q).det = (1 / 4 : ℝ) * (1 / √(q.1 * q.2)) := by
  change ((ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * √q.1))).toLinearMap.prodMap
    (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * √q.2))).toLinearMap).det =
      (1 / 4 : ℝ) * (1 / √(q.1 * q.2))
  rw [LinearMap.det_prodMap, LinearMap.det_ring, LinearMap.det_ring]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [Real.sqrt_mul hq.1.le]; ring

private lemma injOn_quadSqrtMap_openFirstQuadrant : Set.InjOn quadSqrtMap openFirstQuadrant := by
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ h
  simp only [quadSqrtMap_apply, Prod.mk.injEq] at h
  have hu : √u₁ ^ 2 = √u₂ ^ 2 := congrArg (· ^ 2) h.1
  have hv : √v₁ ^ 2 = √v₂ ^ 2 := congrArg (· ^ 2) h.2
  rw [Real.sq_sqrt hu₁.le, Real.sq_sqrt hu₂.le] at hu
  rw [Real.sq_sqrt hv₁.le, Real.sq_sqrt hv₂.le] at hv
  exact Prod.ext hu hv

private lemma image_quadSqrtMap_inter_openFirstQuadrant (Ω : Set (ℝ × ℝ)) :
    quadSqrtMap '' (quadImageDomain Ω ∩ openFirstQuadrant) = Ω ∩ openFirstQuadrant := by
  ext ⟨x, y⟩; refine ⟨?_, fun ⟨hxyΩ, hx, hy⟩ ↦ ⟨(x ^ 2, y ^ 2),
    ⟨⟨sq_nonneg x, sq_nonneg y, by simpa [Real.sqrt_sq hx.le, Real.sqrt_sq hy.le] using hxyΩ⟩,
      sq_pos_of_pos hx, sq_pos_of_pos hy⟩,
    by simp [quadSqrtMap_apply, Real.sqrt_sq hx.le, Real.sqrt_sq hy.le]⟩⟩
  rintro ⟨⟨u, v⟩, ⟨⟨_, _, huvΩ⟩, hu, hv⟩, hxy⟩
  simp only [quadSqrtMap_apply, Prod.mk.injEq] at hxy; rcases hxy with ⟨rfl, rfl⟩
  exact ⟨huvΩ, Real.sqrt_pos.2 hu, Real.sqrt_pos.2 hv⟩

private lemma ae_eq_nonneg_inter_openFirstQuadrant {S : Set (ℝ × ℝ)}
    (hS : S ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) :
    (S ∩ openFirstQuadrant : Set (ℝ × ℝ)) =ᵐ[volume] S := by
  refine MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (fun q hq ↦ absurd hq.1.1 hq.2) measure_empty, ?_⟩
  refine measure_mono_null (fun ⟨u, v⟩ ⟨huv, hnot⟩ ↦ ?_) volume_coordAxes_eq_zero
  obtain ⟨hu0, hv0⟩ := hS huv
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hv0 with rfl | hv_pos
    · exact Or.inr rfl
    · exact absurd ⟨huv, hu_pos, hv_pos⟩ hnot

private lemma image_quadMap_preimage_inter_openFirstQuadrant (ΩStar : Set (ℝ × ℝ)) :
    quadMap '' (quadPreimageDomain ΩStar ∩ openFirstQuadrant) = ΩStar ∩ openFirstQuadrant := by
  ext ⟨u, v⟩; refine ⟨?_, fun ⟨huv, hu, hv⟩ ↦ ⟨(√u, √v),
    ⟨by simpa [mem_quadPreimageDomain, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] using huv,
      Real.sqrt_pos.2 hu, Real.sqrt_pos.2 hv⟩,
    by simp [quadMap_apply, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]⟩⟩
  rintro ⟨⟨x, y⟩, ⟨hxy, hx, hy⟩, huv⟩
  simp only [quadMap_apply, Prod.mk.injEq] at huv; rcases huv with ⟨rfl, rfl⟩
  exact ⟨hxy, sq_pos_of_pos hx, sq_pos_of_pos hy⟩

private instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

private lemma quadSqrtMap_jacobian_eqOn (Ω : Set (ℝ × ℝ)) (W f : ℝ × ℝ → ℝ) :
    Set.EqOn
      (fun q ↦ |(fderivQuadSqrtMap q).det| • (f (quadMap (quadSqrtMap q)) * W (quadSqrtMap q)))
      (fun q ↦ f q * ((1 / 4 : ℝ) * (1 / √(q.1 * q.2)) * W (quadSqrtMap q)))
      (quadImageDomain Ω ∩ openFirstQuadrant) := by
  rintro ⟨u, v⟩ ⟨_, hu, hv⟩
  have hdet_nonneg : 0 ≤ (1 / 4 : ℝ) * (1 / √(u * v)) := by positivity
  have hq_sq : quadMap (quadSqrtMap (u, v)) = (u, v) := by
    simp [quadMap_apply, quadSqrtMap_apply, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  dsimp only; rw [det_fderivQuadSqrtMap_of_openFirstQuadrant ⟨hu, hv⟩, abs_of_nonneg hdet_nonneg,
    smul_eq_mul, hq_sq]; ring

/-- First-quadrant quadratic change-of-variables integrability equivalence on a measurable domain
`Ω`. -/
theorem quadMap_integrableOn_openQuadrant_iff {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (W f : ℝ × ℝ → ℝ) :
    IntegrableOn (fun p ↦ f (quadMap p) * W p) (Ω ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) ↔
      IntegrableOn (fun q ↦ f q * ((1 / 4 : ℝ) * (1 / √(q.1 * q.2)) * W (quadSqrtMap q)))
        (quadImageDomain Ω) := by
  change IntegrableOn (fun p ↦ f (quadMap p) * W p) (Ω ∩ openFirstQuadrant) ↔ _
  have hSStar_meas := (measurableSet_quadImageDomain hΩ_meas).inter measurableSet_openFirstQuadrant
  rw [← image_quadSqrtMap_inter_openFirstQuadrant Ω,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSStar_meas
      (fun q hq ↦ (hasFDerivAt_quadSqrtMap hq.2).hasFDerivWithinAt)
      (injOn_quadSqrtMap_openFirstQuadrant.mono Set.inter_subset_right),
    ← integrableOn_congr_set_ae (ae_eq_nonneg_inter_openFirstQuadrant
      (S := quadImageDomain Ω) fun _ hq ↦ ⟨hq.1, hq.2.1⟩)]
  exact integrableOn_congr_fun (quadSqrtMap_jacobian_eqOn Ω W f) hSStar_meas

/-- First-quadrant quadratic change-of-variables Bochner integral identity on a measurable domain
`Ω`. -/
theorem integral_quadMap_openQuadrant_eq {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (W f : ℝ × ℝ → ℝ) :
    ∫ p in Ω ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, f (quadMap p) * W p =
      ∫ q in quadImageDomain Ω,
        f q * ((1 / 4 : ℝ) * (1 / √(q.1 * q.2)) * W (quadSqrtMap q)) := by
  change ∫ p in Ω ∩ openFirstQuadrant, f (quadMap p) * W p = _
  have hSStar_meas := (measurableSet_quadImageDomain hΩ_meas).inter measurableSet_openFirstQuadrant
  rw [← image_quadSqrtMap_inter_openFirstQuadrant Ω,
    integral_image_eq_integral_abs_det_fderiv_smul volume hSStar_meas
      (fun q hq ↦ (hasFDerivAt_quadSqrtMap hq.2).hasFDerivWithinAt)
      (injOn_quadSqrtMap_openFirstQuadrant.mono Set.inter_subset_right),
    ← setIntegral_congr_set (ae_eq_nonneg_inter_openFirstQuadrant
      (S := quadImageDomain Ω) fun _ hq ↦ ⟨hq.1, hq.2.1⟩)]
  exact setIntegral_congr_fun hSStar_meas (quadSqrtMap_jacobian_eqOn Ω W f)

private lemma integrableOn_fold_openFirstQuadrant {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsXYSymmetricDomain Ω) {g : ℝ × ℝ → ℝ}
    (hg_symm : ∀ x y : ℝ, (x, y) ∈ Ω → g (-x, y) = g (x, y) ∧ g (x, -y) = g (x, y)) :
    IntegrableOn g Ω ↔ IntegrableOn g (Ω ∩ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) := by
  rw [integrableOn_iff_openQuadrants_of_isXYSymmetricDomain hΩ]
  refine ⟨fun h ↦ h (false, false), fun h s ↦ h.congr_fun (fun ⟨x, y⟩ ⟨hxy, _⟩ ↦ ?_)
    (hΩ_meas.inter measurableSet_openFirstQuadrant)⟩
  rcases s with ⟨sx, sy⟩; cases sx <;> cases sy
  · rfl
  · exact (hg_symm x y hxy).2.symm
  · exact (hg_symm x y hxy).1.symm
  · exact ((hg_symm x y hxy).2.symm).trans (hg_symm x (-y) (hΩ.2 x y hxy)).1.symm

/-- Quadratic change-of-variables integrability equivalence on a measurable `xy`-symmetric domain
`Ω` for an `xy`-even weight `W`. -/
theorem quadMap_integrableOn_iff_of_xySymmetric {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsXYSymmetricDomain Ω) {W : ℝ × ℝ → ℝ}
    (hW_symm : ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y) ∧ W (x, -y) = W (x, y))
    (f : ℝ × ℝ → ℝ) :
    IntegrableOn (fun p ↦ f (quadMap p) * W p) Ω ↔
      IntegrableOn (fun q ↦ f q * ((1 / 4 : ℝ) * (1 / √(q.1 * q.2)) * W (quadSqrtMap q)))
        (quadImageDomain Ω) := by
  refine (integrableOn_fold_openFirstQuadrant hΩ_meas hΩ fun x y hxy ↦ ?_).trans
    (quadMap_integrableOn_openQuadrant_iff hΩ_meas W f)
  obtain ⟨hWx, hWy⟩ := hW_symm x y hxy; exact ⟨by simp [hWx], by simp [hWy]⟩

/-- Simplified quadratic change-of-variables integrability equivalence on a measurable
`xy`-symmetric domain `Ω` for an `xy`-even weight `W`. -/
theorem quadMap_integrableOn_iff_of_xySymmetric' {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsXYSymmetricDomain Ω) {W : ℝ × ℝ → ℝ}
    (hW_symm : ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y) ∧ W (x, -y) = W (x, y))
    (f : ℝ × ℝ → ℝ) :
    IntegrableOn (fun p ↦ f (quadMap p) * W p) Ω ↔
      IntegrableOn (fun q ↦ f q * ((1 / √(q.1 * q.2)) * W (quadSqrtMap q)))
        (quadImageDomain Ω) := by
  rw [quadMap_integrableOn_iff_of_xySymmetric hΩ_meas hΩ hW_symm f]
  exact ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul (4 : ℝ)) (fun _ _ ↦ by ring)
    (measurableSet_quadImageDomain hΩ_meas),
    fun h ↦ IntegrableOn.congr_fun (h.const_mul (1 / 4 : ℝ)) (fun _ _ ↦ by ring)
      (measurableSet_quadImageDomain hΩ_meas)⟩

/-- Quadratic change-of-variables Bochner integral identity on a measurable `xy`-symmetric domain
`Ω` for an `xy`-even weight `W`, relating `∫_Ω f(x^2, y^2) W(x, y)` to
`4 * ∫_{Ω^*} f(q) W^{(0,0)}(q)`. -/
theorem integral_quadMap_eq_of_xySymmetric {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsXYSymmetricDomain Ω) {W : ℝ × ℝ → ℝ}
    (hW_symm : ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y) ∧ W (x, -y) = W (x, y))
    (f : ℝ × ℝ → ℝ) :
    ∫ p in Ω, f (quadMap p) * W p =
      4 * ∫ q in quadImageDomain Ω,
        f q * ((1 / 4 : ℝ) * (1 / √(q.1 * q.2)) * W (quadSqrtMap q)) := by
  rw [integral_eq_four_mul_openQuadrant_of_xySymmetric hΩ_meas hΩ fun x y hxy ↦
    ⟨by simp [(hW_symm x y hxy).1], by simp [(hW_symm x y hxy).2]⟩,
    integral_quadMap_openQuadrant_eq hΩ_meas W f]

/-- Simplified quadratic change-of-variables Bochner integral identity on a measurable
`xy`-symmetric domain `Ω` for an `xy`-even weight `W`. -/
theorem integral_quadMap_eq_of_xySymmetric' {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ : IsXYSymmetricDomain Ω) {W : ℝ × ℝ → ℝ}
    (hW_symm : ∀ x y : ℝ, (x, y) ∈ Ω → W (-x, y) = W (x, y) ∧ W (x, -y) = W (x, y))
    (f : ℝ × ℝ → ℝ) :
    ∫ p in Ω, f (quadMap p) * W p =
      ∫ q in quadImageDomain Ω, f q * ((1 / √(q.1 * q.2)) * W (quadSqrtMap q)) := by
  rw [integral_quadMap_eq_of_xySymmetric hΩ_meas hΩ hW_symm f, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_quadImageDomain hΩ_meas) fun _ _ ↦ by ring

private lemma quadMap_jacobian_eqOn (ΩStar : Set (ℝ × ℝ)) (WStar f : ℝ × ℝ → ℝ) :
    Set.EqOn (fun p ↦ f (quadMap p) * (4 * |p.1| * |p.2| * WStar (quadMap p)))
      (fun p ↦ |(fderivQuadMap p).det| • (f (quadMap p) * WStar (quadMap p)))
      (quadPreimageDomain ΩStar ∩ openFirstQuadrant) := by
  rintro ⟨x, y⟩ ⟨_, hx, hy⟩
  have hdet_pos : 0 < 4 * x * y := by positivity
  simp only [det_fderivQuadMap, abs_of_pos hx, abs_of_pos hy, abs_of_pos hdet_pos, smul_eq_mul]
  ring

/-- Pullback quadratic change-of-variables integrability equivalence for a measurable domain
`ΩStar ⊆ {q | 0 ≤ q.1 ∧ 0 ≤ q.2}` under `p ↦ (p.1^2, p.2^2)`. -/
theorem quadPreimage_integrableOn_iff {ΩStar : Set (ℝ × ℝ)} (hΩStar_meas : MeasurableSet ΩStar)
    (hΩStar_sub : ΩStar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) (WStar f : ℝ × ℝ → ℝ) :
    IntegrableOn (fun p ↦ f (quadMap p) * (4 * |p.1| * |p.2| * WStar (quadMap p)))
        (quadPreimageDomain ΩStar) ↔
      IntegrableOn (fun q ↦ f q * WStar q) ΩStar := by
  have hΩ_meas := measurableSet_quadPreimageDomain hΩStar_meas
  have hfold_iff := integrableOn_fold_openFirstQuadrant hΩ_meas
    (isXYSymmetricDomain_quadPreimageDomain ΩStar)
    (g := fun p ↦ f (quadMap p) * (4 * |p.1| * |p.2| * WStar (quadMap p)))
    fun _ _ _ ↦ ⟨by simp, by simp⟩
  rw [← integrableOn_congr_set_ae (ae_eq_nonneg_inter_openFirstQuadrant hΩStar_sub),
    ← image_quadMap_preimage_inter_openFirstQuadrant ΩStar,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (hΩ_meas.inter measurableSet_openFirstQuadrant)
      (fun p _ ↦ (hasFDerivAt_quadMap p).hasFDerivWithinAt)
      (injOn_quadMap_openFirstQuadrant.mono Set.inter_subset_right)]
  exact hfold_iff.trans (integrableOn_congr_fun (quadMap_jacobian_eqOn ΩStar WStar f)
    (hΩ_meas.inter measurableSet_openFirstQuadrant))

/-- Pullback quadratic change-of-variables Bochner integral identity for a measurable domain
`ΩStar ⊆ {q | 0 ≤ q.1 ∧ 0 ≤ q.2}` under `p ↦ (p.1^2, p.2^2)`. -/
theorem integral_quadPreimage_eq {ΩStar : Set (ℝ × ℝ)} (hΩStar_meas : MeasurableSet ΩStar)
    (hΩStar_sub : ΩStar ⊆ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) (WStar f : ℝ × ℝ → ℝ) :
    ∫ p in quadPreimageDomain ΩStar,
        f (quadMap p) * (4 * |p.1| * |p.2| * WStar (quadMap p)) =
      4 * ∫ q in ΩStar, f q * WStar q := by
  have hΩ_meas := measurableSet_quadPreimageDomain hΩStar_meas
  rw [integral_eq_four_mul_openQuadrant_of_xySymmetric hΩ_meas
    (isXYSymmetricDomain_quadPreimageDomain ΩStar)
    (f := fun p ↦ f (quadMap p) * (4 * |p.1| * |p.2| * WStar (quadMap p)))
    fun _ _ _ ↦ ⟨by simp, by simp⟩]
  congr 1
  rw [← setIntegral_congr_set (ae_eq_nonneg_inter_openFirstQuadrant hΩStar_sub),
    ← image_quadMap_preimage_inter_openFirstQuadrant ΩStar,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (hΩ_meas.inter measurableSet_openFirstQuadrant)
      (fun p _ ↦ (hasFDerivAt_quadMap p).hasFDerivWithinAt)
      (injOn_quadMap_openFirstQuadrant.mono Set.inter_subset_right)]
  exact setIntegral_congr_fun (hΩ_meas.inter measurableSet_openFirstQuadrant)
    (quadMap_jacobian_eqOn ΩStar WStar f)
end QuadraticCoV

/-! ### 4. Non-Vacuity Witnesses on Concrete Planar Squares -/

section NonVacuityWitnesses
/-- The linear Christoffel weight `(x + y) * 1` on the unit square `[0, 1] × [0, 1]` is a genuine
bivariate weight. -/
theorem isBivariateWeight_add_coord_Icc_unitSquare :
    IsBivariateWeight (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun z ↦ (1 * z.1 + 1 * z.2) * (1 : ℝ)) := by
  let Ω := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hcomp : IsCompact Ω := isCompact_Icc.prod isCompact_Icc
  refine isBivariateWeight_of_nonneg_pos_integral (measurableSet_Icc.prod measurableSet_Icc)
    (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by linarith [hx.1, hy.1])
    (fun h k ↦ (show Continuous (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k *
      ((1 * z.1 + 1 * z.2) * (1 : ℝ))) by fun_prop).continuousOn.integrableOn_compact hcomp) ?_
  let B : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1
  have hB_sub : B ⊆ Ω := Set.prod_mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hW_int : IntegrableOn (fun z : ℝ × ℝ ↦ (1 * z.1 + 1 * z.2) * (1 : ℝ)) Ω :=
    (show Continuous (fun z : ℝ × ℝ ↦ (1 * z.1 + 1 * z.2) * (1 : ℝ)) by
      fun_prop).continuousOn.integrableOn_compact hcomp
  have hle_on_B : ∫ _ in B, (1 : ℝ) ≤ ∫ z in B, (1 * z.1 + 1 * z.2) * (1 : ℝ) :=
    setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)) (hW_int.mono_set hB_sub)
      (measurableSet_Icc.prod measurableSet_Icc) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by linarith [hx.1, hy.1]
  have hB_le_Ω : ∫ z in B, (1 * z.1 + 1 * z.2) * (1 : ℝ) ≤
      ∫ z in Ω, (1 * z.1 + 1 * z.2) * (1 : ℝ) :=
    setIntegral_mono_set hW_int (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod measurableSet_Icc)
      fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ show 0 ≤ (1 * x + 1 * y) * (1 : ℝ) by linarith [hx.1, hy.1])
      hB_sub.eventuallySubset
  have hB_pos : (0 : ℝ) < ∫ _ in B, (1 : ℝ) := by
    simp only [B, setIntegral_const, smul_eq_mul, mul_one]
    rw [Measure.volume_eq_prod, measureReal_def, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  exact hB_pos.trans_le (hle_on_B.trans hB_le_Ω)

/-- Joint Christoffel witness on `[0, 1] × [0, 1]` for `W = 1` and `W^*(x, y) = (x + y) * 1`:
both MOPS exist and satisfy the direct and inverse Christoffel short relations with full-rank
`M_{n+1}` and invertible `N_n`. -/
theorem exists_christoffel_linear_Icc_unitSquare :
    ∃ (P PStar : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
      (G GStar : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      IsBivariateMonicOPS (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) P G ∧
      IsBivariateMonicOPS (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (fun z ↦ (1 * z.1 + 1 * z.2) * (1 : ℝ)) PStar GStar ∧
      (∀ n : ℕ, P (n + 1) =
        PStar (n + 1) + ((christoffelShortM G GStar 1 1 n).map C) *ᵥ PStar n) ∧
      (∀ n : ℕ, (christoffelShortM G GStar 1 1 n).rank = n + 1) ∧
      (∀ n : ℕ, IsUnit (christoffelShortN G GStar n)) := by
  obtain ⟨P, G, hP⟩ := exists_isBivariateMonicOPS isBivariateWeight_Icc_unitSquare
  obtain ⟨PStar, GStar, hPStar⟩ :=
    exists_isBivariateMonicOPS isBivariateWeight_add_coord_Icc_unitSquare
  exact ⟨P, PStar, G, GStar, hP, hPStar, christoffel_linear_rel hP hPStar,
    rank_christoffelShortM hP hPStar (Or.inl one_ne_zero), isUnit_christoffelShortN hP hPStar⟩

/-- Concrete forward quadratic change-of-variables witness on the symmetric square
`[-1, 1] × [-1, 1]`, mapping onto `quadImageDomain ([-1, 1] × [-1, 1]) = [0, 1] × [0, 1]`. -/
theorem integral_quadMap_Icc_symmSquare (f : ℝ × ℝ → ℝ) :
    ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, f (quadMap p) * (1 : ℝ) =
      4 * ∫ q in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        f q * ((1 / 4 : ℝ) * (1 / √(q.1 * q.2)) * (1 : ℝ)) := by
  let Ω := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hΩ_symm : IsXYSymmetricDomain Ω :=
    ⟨fun x y ⟨hx, hy⟩ ↦ ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, hy⟩,
      fun x y ⟨hx, hy⟩ ↦ ⟨hx, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩⟩
  have himg : quadImageDomain Ω = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨u, v⟩; simp only [mem_quadImageDomain, Ω, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨hu0, hv0, ⟨_, hu1⟩, ⟨_, hv1⟩⟩ ↦
      ⟨⟨hu0, by nlinarith [Real.sq_sqrt hu0, Real.sqrt_nonneg u]⟩,
        ⟨hv0, by nlinarith [Real.sq_sqrt hv0, Real.sqrt_nonneg v]⟩⟩,
      fun ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ ↦
        ⟨hu0, hv0, ⟨⟨by linarith [Real.sqrt_nonneg u], Real.sqrt_le_one.mpr hu1⟩,
          ⟨by linarith [Real.sqrt_nonneg v], Real.sqrt_le_one.mpr hv1⟩⟩⟩⟩
  rw [integral_quadMap_eq_of_xySymmetric (measurableSet_Icc.prod measurableSet_Icc) hΩ_symm
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) f, himg]

/-- Concrete pullback quadratic change-of-variables witness between `[-1, 1] × [-1, 1]` and
`[0, 1] × [0, 1]`. -/
theorem integral_quadPreimage_Icc_unitSquare (WStar f : ℝ × ℝ → ℝ) :
    ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        f (quadMap p) * (4 * |p.1| * |p.2| * WStar (quadMap p)) =
      4 * ∫ q in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, f q * WStar q := by
  let ΩStar := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hpre : quadPreimageDomain ΩStar = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp only [mem_quadPreimageDomain, ΩStar, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨⟨_, hx1⟩, ⟨_, hy1⟩⟩ ↦
      ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
      fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨⟨sq_nonneg x, by nlinarith⟩, ⟨sq_nonneg y, by nlinarith⟩⟩⟩
  rw [← hpre]
  exact integral_quadPreimage_eq (measurableSet_Icc.prod measurableSet_Icc)
    (fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ⟨hu.1, hv.1⟩) WStar f
end NonVacuityWitnesses
end BivariateOrthogonal
