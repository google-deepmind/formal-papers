/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.Basic

/-!
# Bivariate Orthogonal Polynomial Systems: Uniqueness and Three-Term Recurrence

Uniqueness, canonical selection, and vector-matrix three-term recurrence theory for bivariate
monic orthogonal polynomial systems (MOPS) on measurable planar domains `Ω ⊆ ℝ × ℝ` with respect to
nonnegative weight functions `W`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `BivariateOrthogonal.bivariateMOPS`, `BivariateOrthogonal.bivariateMOPSGram`: canonical
  bivariate monic orthogonal polynomial system and its Gram matrix sequence for a bivariate weight.
* `BivariateOrthogonal.bivariateRecD`, `BivariateOrthogonal.bivariateRecC`: diagonal and
  sub-diagonal three-term recurrence coefficient matrices.

## Main results

* `BivariateOrthogonal.IsBivariateMonicOPS.eq_of_isBivariateMonicOPS`,
  `BivariateOrthogonal.bivariateMOPS_spec`,
  `BivariateOrthogonal.bivariateMOPS_eq_of_isBivariateMonicOPS`: uniqueness and canonical
  identification of bivariate MOPS.
* `BivariateOrthogonal.bivariateRecD_def`, `BivariateOrthogonal.bivariateRecC_def`,
  `BivariateOrthogonal.bivariateRecC_zero`, `BivariateOrthogonal.bivariateRecC_succ`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateRecD_mul_gram`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateRecC_mul_gram`,
  `BivariateOrthogonal.IsBivariateMonicOPS.isSymm_bivariateRecD_mul_gram`,
  `BivariateOrthogonal.IsBivariateMonicOPS.bivariateGram_X_mul_succ_eq`: algebraic and symmetry
  identities for recurrence coefficient matrices.
* `BivariateOrthogonal.bivariateShiftMat_linearComb_rank`,
  `BivariateOrthogonal.IsBivariateMonicOPS.three_term_recurrence_zero`,
  `BivariateOrthogonal.IsBivariateMonicOPS.three_term_recurrence_succ`,
  `BivariateOrthogonal.IsBivariateMonicOPS.rank_bivariateRecC`,
  `BivariateOrthogonal.IsBivariateMonicOPS.rank_linearComb_bivariateRecC`,
  `BivariateOrthogonal.IsBivariateMonicOPS.three_term_recurrence_unique_full_zero`,
  `BivariateOrthogonal.IsBivariateMonicOPS.three_term_recurrence_unique_full_succ`,
  `BivariateOrthogonal.IsBivariateMonicOPS.three_term_recurrence_unique_zero`,
  `BivariateOrthogonal.IsBivariateMonicOPS.three_term_recurrence_unique_succ`,
  `BivariateOrthogonal.bivariateMOPS_unitSquare_recurrence`: vector-matrix three-term recurrence,
  full column rank of `bivariateRecC` and nontrivial linear combinations, coefficient uniqueness,
  and unit-square realization.

## References

* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed., Cambridge
  University Press, 2014, Chapter 3 (`doi:10.1017/cbo9781107786134`).
* A. Branquinho, A. Foulquié Moreno, and T. E. Pérez, bivariate orthogonal polynomial three-term
  recurrence and rank theory (Section 2).
* Amílcar Branquinho, Ana Foulquié Moreno, Teresa E. Pérez, *Quadratic decomposition of
  bivariate orthogonal polynomials*, arXiv:2202.09575 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset MvPolynomial
open scoped Matrix

namespace BivariateOrthogonal

/-! ### 1. Uniqueness and Canonical Selection of Bivariate MOPS -/

section BivariateMOPSUniqueness

private lemma bivariateInner_neg_left (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (-p) q = -bivariateInner Ω W p q := by
  rw [← neg_one_smul ℝ p, bivariateInner_smul_left, neg_one_mul]

private lemma bivariateInner_X_mul_left (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (k : Fin 2)
    (p q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (X k * p) q = bivariateInner Ω W p (X k * q) := by
  simp only [bivariateInner_def]
  congr 1
  ext z
  simp only [eval2Prod_mul]
  ring

namespace IsBivariateMonicOPS

variable {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
  {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
  {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

private lemma bivariateInner_sub_left (hP : IsBivariateMonicOPS Ω W P G)
    (p₁ p₂ q : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W (p₁ - p₂) q = bivariateInner Ω W p₁ q - bivariateInner Ω W p₂ q := by
  rw [sub_eq_add_neg, hP.bivariateInner_add_left, bivariateInner_neg_left, sub_eq_add_neg]

private lemma bivariateInner_sub_right (hP : IsBivariateMonicOPS Ω W P G)
    (p q₁ q₂ : MvPolynomial (Fin 2) ℝ) :
    bivariateInner Ω W p (q₁ - q₂) = bivariateInner Ω W p q₁ - bivariateInner Ω W p q₂ := by
  rw [bivariateInner_comm, hP.bivariateInner_sub_left, bivariateInner_comm _ _ p q₁,
    bivariateInner_comm _ _ p q₂]

private lemma bivariateGram_add_left (hP : IsBivariateMonicOPS Ω W P G) {r s : ℕ}
    (v₁ v₂ : Fin r → MvPolynomial (Fin 2) ℝ) (w : Fin s → MvPolynomial (Fin 2) ℝ) :
    bivariateGram Ω W (v₁ + v₂) w = bivariateGram Ω W v₁ w + bivariateGram Ω W v₂ w := by
  ext i j
  simp only [bivariateGram_apply, Matrix.add_apply, Pi.add_apply, hP.bivariateInner_add_left]

/-- Uniqueness of bivariate MOPS: any two monic orthogonal polynomial systems on `(Ω, W)`
coincide, along with their Gram matrix sequences. -/
theorem eq_of_isBivariateMonicOPS
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : IsBivariateMonicOPS Ω W P G) (hQ : IsBivariateMonicOPS Ω W Q G') :
    P = Q ∧ G = G' := by
  have hPQ : P = Q := by
    funext n i
    cases n with
    | zero =>
      rw [Fin.eq_zero i, isBivariateMonicPS_zero hP.monicPS, isBivariateMonicPS_zero hQ.monicPS]
    | succ m =>
      have hmem : P (m + 1) i - Q (m + 1) i ∈ restrictTotalDegree (Fin 2) ℝ m := by
        rw [show P (m + 1) i - Q (m + 1) i =
            (P (m + 1) i - bivariateXVec ℝ (m + 1) i) -
              (Q (m + 1) i - bivariateXVec ℝ (m + 1) i) by ring]
        exact Submodule.sub_mem _ (hP.monicPS.sub_mem_restrictTotalDegree m i)
          (hQ.monicPS.sub_mem_restrictTotalDegree m i)
      have hproj := hP.eq_sum_proj hmem
      have hsub0 : P (m + 1) i - Q (m + 1) i = 0 := by
        rw [hproj]
        refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hd_lt : d < m + 1 := Finset.mem_range.mp hd
        have hvec0 : (fun l : Fin (d + 1) ↦
            bivariateInner Ω W (P (m + 1) i - Q (m + 1) i) (P d l)) = 0 := by
          funext l
          rw [hP.bivariateInner_sub_left, hP.bivariateInner_ne hd_lt.ne' i l,
            hQ.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt i
              (by rw [hP.monicPS.totalDegree_eq]; exact hd_lt),
            sub_zero, Pi.zero_apply]
        rw [hvec0, Matrix.mulVec_zero, Pi.zero_apply, map_zero, zero_mul]
      exact sub_eq_zero.mp hsub0
  refine ⟨hPQ, ?_⟩
  funext n
  rw [← hP.bivariateGram_eq n, ← hQ.bivariateGram_eq n, hPQ]

end IsBivariateMonicOPS

/-- Canonical bivariate monic orthogonal polynomial system associated to a bivariate weight `W`
on `Ω`. -/
@[expose] def bivariateMOPS {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} (hW : IsBivariateWeight Ω W) :
    ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  (exists_isBivariateMonicOPS hW).choose

/-- Canonical Gram matrix sequence associated to `bivariateMOPS hW`. -/
@[expose] def bivariateMOPSGram {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} (hW : IsBivariateWeight Ω W) :
    ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (exists_isBivariateMonicOPS hW).choose_spec.choose

/-- The canonical pair `(bivariateMOPS hW, bivariateMOPSGram hW)` satisfies
`IsBivariateMonicOPS Ω W`. -/
theorem bivariateMOPS_spec {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} (hW : IsBivariateWeight Ω W) :
    IsBivariateMonicOPS Ω W (bivariateMOPS hW) (bivariateMOPSGram hW) :=
  (exists_isBivariateMonicOPS hW).choose_spec.choose_spec

/-- Any bivariate MOPS `(P, G)` for a bivariate weight `W` on `Ω` coincides with the canonical
system `(bivariateMOPS hW, bivariateMOPSGram hW)`. -/
theorem bivariateMOPS_eq_of_isBivariateMonicOPS {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
    (hW : IsBivariateWeight Ω W)
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : IsBivariateMonicOPS Ω W P G) :
    bivariateMOPS hW = P ∧ bivariateMOPSGram hW = G :=
  (bivariateMOPS_spec hW).eq_of_isBivariateMonicOPS hP

end BivariateMOPSUniqueness

/-! ### 2. Recurrence Coefficient Matrices and Three-Term Recurrence -/

section BivariateRecurrenceDefs

/-- Diagonal recurrence coefficient matrix `D_{n,k} = (X_k * P_n, P_n)_W * G_n⁻¹`. -/
@[expose] def bivariateRecD (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin 2) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bivariateGram Ω W (fun i ↦ X k * P n i) (P n) * (G n)⁻¹

/-- Unfolding lemma for `bivariateRecD`. -/
theorem bivariateRecD_def (Ω : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ)
    (P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ)
    (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin 2) (n : ℕ) :
    bivariateRecD Ω W P G k n =
      bivariateGram Ω W (fun i ↦ X k * P n i) (P n) * (G n)⁻¹ := rfl

/-- Sub-diagonal recurrence coefficient matrix `C_{n,k}`, equal to `0` at `n = 0` and
`G_{m+1} * L_{m,k}ᵀ * G_m⁻¹` at `n = m + 1`. -/
@[expose] def bivariateRecC (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin 2) :
    ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ
  | 0 => 0
  | m + 1 => G (m + 1) * (bivariateShiftMat ℝ k m)ᵀ * (G m)⁻¹

/-- Unfolding lemma for `bivariateRecC`. -/
theorem bivariateRecC_def (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin 2)
    (n : ℕ) :
    bivariateRecC G k n = match n with
      | 0 => 0
      | m + 1 => G (m + 1) * (bivariateShiftMat ℝ k m)ᵀ * (G m)⁻¹ := by
  cases n <;> rfl

/-- At degree `0`, `bivariateRecC G k 0 = 0`. -/
@[simp, grind =] theorem bivariateRecC_zero
    (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin 2) :
    bivariateRecC G k 0 = 0 := rfl

/-- At degree `m + 1`, `bivariateRecC G k (m + 1)` equals
`G (m + 1) * (bivariateShiftMat ℝ k m)ᵀ * (G m)⁻¹`. -/
@[simp, grind =] theorem bivariateRecC_succ
    (G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (k : Fin 2) (m : ℕ) :
    bivariateRecC G k (m + 1) = G (m + 1) * (bivariateShiftMat ℝ k m)ᵀ * (G m)⁻¹ := rfl

end BivariateRecurrenceDefs

section BivariateThreeTermRecurrence

namespace IsBivariateMonicOPS

variable {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
  {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
  {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- Right-multiplying `bivariateRecD` by `G n` recovers the shifted Gram block
`(X_k * P_n, P_n)_W`. -/
theorem bivariateRecD_mul_gram (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ) :
    bivariateRecD Ω W P G k n * G n = bivariateGram Ω W (fun i ↦ X k * P n i) (P n) := by
  rw [bivariateRecD_def, Matrix.mul_assoc, hP.gram_inv_mul_gram n, Matrix.mul_one]

/-- Right-multiplying `bivariateRecC G k (n + 1)` by `G n` yields `G (n + 1) * L_{n,k}ᵀ`. -/
theorem bivariateRecC_mul_gram (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ) :
    bivariateRecC G k (n + 1) * G n = G (n + 1) * (bivariateShiftMat ℝ k n)ᵀ := by
  rw [bivariateRecC_succ, Matrix.mul_assoc, hP.gram_inv_mul_gram n, Matrix.mul_one]

/-- The matrix product `bivariateRecD Ω W P G k n * G n` is symmetric. -/
theorem isSymm_bivariateRecD_mul_gram (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ) :
    (bivariateRecD Ω W P G k n * G n)ᵀ = bivariateRecD Ω W P G k n * G n := by
  rw [hP.bivariateRecD_mul_gram k n]
  ext i j
  rw [Matrix.transpose_apply, bivariateGram_apply, bivariateGram_apply, bivariateInner_X_mul_left,
    bivariateInner_comm]

/-- Subdiagonal shifted Gram block identity:
`bivariateGram Ω W (fun i ↦ X k * P (n + 1) i) (P n) = G (n + 1) * (bivariateShiftMat ℝ k n)ᵀ`. -/
theorem bivariateGram_X_mul_succ_eq (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ) :
    bivariateGram Ω W (fun i ↦ X k * P (n + 1) i) (P n) =
      G (n + 1) * (bivariateShiftMat ℝ k n)ᵀ := by
  have hswap : bivariateGram Ω W (fun i ↦ X k * P (n + 1) i) (P n) =
      bivariateGram Ω W (P (n + 1)) (fun j ↦ X k * P n j) := by
    ext i j
    simp only [bivariateGram_apply, bivariateInner_X_mul_left]
  have hshift : bivariateGram Ω W (P (n + 1)) (fun j ↦ X k * P n j) =
      bivariateGram Ω W (P (n + 1)) (((bivariateShiftMat ℝ k n).map C) *ᵥ P (n + 1)) := by
    ext i j
    simp only [bivariateGram_apply]
    have hmem := hP.monicPS.X_mul_sub_bivariateShiftMat_mulVec_mem k n j
    have hlt : (X k * P n j - (((bivariateShiftMat ℝ k n).map C) *ᵥ P (n + 1)) j).totalDegree <
        n + 1 :=
      ((MvPolynomial.mem_restrictTotalDegree (Fin 2) n _).1 hmem).trans_lt (Nat.lt_succ_self n)
    have horth := hP.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt i hlt
    rw [hP.bivariateInner_sub_right] at horth
    exact sub_eq_zero.mp horth
  rw [hswap, hshift, hP.bivariateGram_linear_map_right, hP.bivariateGram_eq (n + 1)]

private lemma X_mul_sub_shift_mulVec_eq_sum (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2)
    (n : ℕ) (i : Fin (n + 1)) :
    X k * P n i - (((bivariateShiftMat ℝ k n).map C) *ᵥ P (n + 1)) i =
      ∑ m ∈ Finset.range (n + 1),
        (((bivariateGram Ω W (fun r ↦ X k * P n r) (P m) * (G m)⁻¹).map C) *ᵥ P m) i := by
  have hmem := hP.monicPS.X_mul_sub_bivariateShiftMat_mulVec_mem k n i
  rw [hP.eq_sum_proj hmem]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hinner : (fun l : Fin (m + 1) ↦
      bivariateInner Ω W (X k * P n i - (((bivariateShiftMat ℝ k n).map C) *ᵥ P (n + 1)) i)
        (P m l)) =
      fun l ↦ bivariateGram Ω W (fun r ↦ X k * P n r) (P m) i l := by
    ext l
    rw [hP.bivariateInner_sub_left, bivariateGram_apply]
    have hL0 : bivariateInner Ω W ((((bivariateShiftMat ℝ k n).map C) *ᵥ P (n + 1)) i)
        (P m l) = 0 := by
      have hg := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ ↦ M i l)
        (hP.bivariateGram_linear_map_left (bivariateShiftMat ℝ k n) (P (n + 1)) (P m))
      rw [hP.bivariateGram_ne (by omega : n + 1 ≠ m), Matrix.mul_zero, Matrix.zero_apply,
        bivariateGram_apply] at hg
      exact hg
    rw [hL0, sub_zero]
  have hinv_symm : ((G m)⁻¹)ᵀ = (G m)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hP.isSymm_gram m]
  rw [hinner, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.map_apply, Matrix.mulVec, dotProduct]
  have hcoeff : ∑ l : Fin (m + 1), (G m)⁻¹ j l *
      bivariateGram Ω W (fun r ↦ X k * P n r) (P m) i l =
      (bivariateGram Ω W (fun r ↦ X k * P n r) (P m) * (G m)⁻¹) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M l j) hinv_symm
    rw [Matrix.transpose_apply] at hsym
    rw [mul_comm, hsym]
  rw [hcoeff]

/-- Degree-`0` three-term recurrence relation for a bivariate MOPS. -/
theorem three_term_recurrence_zero (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) :
    (fun i ↦ X k * P 0 i) =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ P 1 + ((bivariateRecD Ω W P G k 0).map C) *ᵥ P 0 := by
  funext i
  have h := hP.X_mul_sub_shift_mulVec_eq_sum k 0 i
  rw [Finset.sum_range_one, ← bivariateRecD_def] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Degree-`(n + 1)` three-term recurrence relation for a bivariate MOPS. -/
theorem three_term_recurrence_succ (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ) :
    (fun i ↦ X k * P (n + 1) i) =
      ((bivariateShiftMat ℝ k (n + 1)).map C) *ᵥ P (n + 2) +
        ((bivariateRecD Ω W P G k (n + 1)).map C) *ᵥ P (n + 1) +
        ((bivariateRecC G k (n + 1)).map C) *ᵥ P n := by
  funext i
  have h := hP.X_mul_sub_shift_mulVec_eq_sum k (n + 1) i
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
  have hlow : ∑ m ∈ Finset.range n,
      (((bivariateGram Ω W (fun r ↦ X k * P (n + 1) r) (P m) * (G m)⁻¹).map C) *ᵥ P m) i =
      0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hg0 : bivariateGram Ω W (fun r ↦ X k * P (n + 1) r) (P m) = 0 := by
      ext r l
      rw [bivariateGram_apply, Matrix.zero_apply, bivariateInner_X_mul_left]
      refine hP.bivariateInner_eval_mul_eq_zero_of_totalDegree_lt r ?_
      have hdeg := (totalDegree_mul (X k) (P m l)).trans
        (by rw [totalDegree_X, hP.monicPS.totalDegree_eq m l])
      omega
    rw [hg0, Matrix.zero_mul, Matrix.map_zero C (map_zero C), Matrix.zero_mulVec, Pi.zero_apply]
  rw [hlow, zero_add, hP.bivariateGram_X_mul_succ_eq k n, ← bivariateRecC_succ,
    ← bivariateRecD_def] at h
  have h' := sub_eq_iff_eq_add.mp h
  rw [Pi.add_apply, Pi.add_apply, h']
  ring

end IsBivariateMonicOPS

end BivariateThreeTermRecurrence

/-! ### 3. Rank Properties and Recurrence Coefficient Uniqueness -/

section BivariateRecurrenceRankAndUnique

/-- Any nontrivial linear combination `a • L_{n,0} + b • L_{n,1}` of bivariate shift matrices
has full row rank `n + 1` over an integral domain. -/
theorem bivariateShiftMat_linearComb_rank (R : Type*) [CommRing R] [IsDomain R]
    {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    (a • bivariateShiftMat R 0 n + b • bivariateShiftMat R 1 n).rank = n + 1 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 2)) R :=
    a • bivariateShiftMat R 0 n + b • bivariateShiftMat R 1 n
  refine le_antisymm M.rank_le_height ?_
  rcases hab with ha | hb
  · let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M.submatrix id Fin.castSucc
    have hA_ut : A.IsUpperTriangular := by
      intro i j hij
      have hij' : j.val < i.val := hij
      simp only [A, M, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, bivariateShiftMat_zero, bivariateShiftMat_one, bivariateShiftMat₁_apply,
        bivariateShiftMat₂_apply, Fin.val_castSucc]
      have h1 : i.val ≠ j.val := by omega
      have h2 : i.val + 1 ≠ j.val := by omega
      simp [h1, h2]
    have hA_diag : ∀ i, A.diag i ≠ 0 := by
      intro i
      simp only [Matrix.diag_apply, A, M, Matrix.submatrix_apply, id_eq, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, bivariateShiftMat_zero, bivariateShiftMat_one,
        bivariateShiftMat₁_apply, bivariateShiftMat₂_apply, Fin.val_castSucc]
      have h2 : i.val + 1 ≠ i.val := by omega
      simpa [h2] using ha
    have hA_rank : A.rank = n + 1 := by
      simpa using Matrix.rank_of_det_ne_zero (hA_ut.det_ne_zero_iff.2 hA_diag)
    exact hA_rank.symm.trans_le (Matrix.rank_submatrix_le M id Fin.castSucc)
  · let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M.submatrix id Fin.succ
    have hB_lt : B.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      simp only [B, M, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, bivariateShiftMat_zero, bivariateShiftMat_one, bivariateShiftMat₁_apply,
        bivariateShiftMat₂_apply, Fin.val_succ]
      have h1 : i.val ≠ j.val + 1 := by omega
      have h2 : i.val ≠ j.val := by omega
      simp [h1, h2]
    have hB_diag : ∀ i, B.diag i ≠ 0 := by
      intro i
      simp only [Matrix.diag_apply, B, M, Matrix.submatrix_apply, id_eq, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, bivariateShiftMat_zero, bivariateShiftMat_one,
        bivariateShiftMat₁_apply, bivariateShiftMat₂_apply, Fin.val_succ]
      have h1 : i.val ≠ i.val + 1 := by omega
      simpa [h1] using hb
    have hB_rank : B.rank = n + 1 := by
      simpa using Matrix.rank_of_det_ne_zero (hB_lt.det_ne_zero_iff.2 hB_diag)
    exact hB_rank.symm.trans_le (Matrix.rank_submatrix_le M id Fin.succ)

namespace IsBivariateMonicOPS

variable {Ω : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ}
  {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
  {G : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- For every nonzero pair `(a, b)`, the linear combination
`a • bivariateRecC G 0 (n + 1) + b • bivariateRecC G 1 (n + 1)` has full column rank `n + 1`. -/
theorem rank_linearComb_bivariateRecC (hP : IsBivariateMonicOPS Ω W P G)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (n : ℕ) :
    (a • bivariateRecC G 0 (n + 1) + b • bivariateRecC G 1 (n + 1)).rank = n + 1 := by
  have hmat : a • bivariateRecC G 0 (n + 1) + b • bivariateRecC G 1 (n + 1) =
      G (n + 1) * (a • bivariateShiftMat ℝ 0 n + b • bivariateShiftMat ℝ 1 n)ᵀ * (G n)⁻¹ := by
    simp only [bivariateRecC_succ, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hGn1 : IsUnit (G (n + 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_gram (n + 1))
  have hGn_inv : IsUnit (G n)⁻¹.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr (hP.isUnit_gram n))
  rw [hmat, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hGn_inv,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hGn1, Matrix.rank_transpose]
  exact bivariateShiftMat_linearComb_rank ℝ hab n

/-- For every `k : Fin 2` and `n : ℕ`, the sub-diagonal recurrence matrix
`bivariateRecC G k (n + 1)` has full column rank `n + 1`. -/
theorem rank_bivariateRecC (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ) :
    (bivariateRecC G k (n + 1)).rank = n + 1 := by
  fin_cases k
  · simpa using hP.rank_linearComb_bivariateRecC (a := 1) (b := 0) (Or.inl one_ne_zero) n
  · simpa using hP.rank_linearComb_bivariateRecC (a := 0) (b := 1) (Or.inr one_ne_zero) n

private lemma eq_of_mul_gram_eq (hP : IsBivariateMonicOPS Ω W P G) {r n : ℕ}
    {A B : Matrix (Fin r) (Fin (n + 1)) ℝ} (h : A * G n = B * G n) : A = B := by
  have h' := congrArg (· * (G n)⁻¹) h
  simpa only [Matrix.mul_assoc, hP.gram_mul_gram_inv n, Matrix.mul_one] using h'

/-- Full coefficient uniqueness for the degree-`0` three-term recurrence relation. -/
theorem three_term_recurrence_unique_full_zero (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2)
    {L : Matrix (Fin 1) (Fin 2) ℝ} {D : Matrix (Fin 1) (Fin 1) ℝ}
    (hrec : (fun i ↦ X k * P 0 i) = (L.map C) *ᵥ P 1 + (D.map C) *ᵥ P 0) :
    L = bivariateShiftMat ℝ k 0 ∧ D = bivariateRecD Ω W P G k 0 := by
  have heq : (L.map C) *ᵥ P 1 + (D.map C) *ᵥ P 0 =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ P 1 +
        ((bivariateRecD Ω W P G k 0).map C) *ᵥ P 0 :=
    hrec.symm.trans (hP.three_term_recurrence_zero k)
  refine ⟨?_, ?_⟩
  · have hg := congrArg (fun v ↦ bivariateGram Ω W v (P 1)) heq
    simp only [hP.bivariateGram_add_left, hP.bivariateGram_linear_map_left,
      hP.bivariateGram_ne (by omega : 0 ≠ 1), hP.bivariateGram_eq 1, Matrix.mul_zero,
      add_zero] at hg
    exact hP.eq_of_mul_gram_eq hg
  · have hg := congrArg (fun v ↦ bivariateGram Ω W v (P 0)) heq
    simp only [hP.bivariateGram_add_left, hP.bivariateGram_linear_map_left,
      hP.bivariateGram_ne (by omega : 1 ≠ 0), hP.bivariateGram_eq 0, Matrix.mul_zero,
      zero_add] at hg
    exact hP.eq_of_mul_gram_eq hg

/-- Uniqueness of the diagonal coefficient matrix in the degree-`0` three-term recurrence. -/
theorem three_term_recurrence_unique_zero (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2)
    {D : Matrix (Fin 1) (Fin 1) ℝ}
    (hrec : (fun i ↦ X k * P 0 i) =
      ((bivariateShiftMat ℝ k 0).map C) *ᵥ P 1 + (D.map C) *ᵥ P 0) :
    D = bivariateRecD Ω W P G k 0 :=
  (hP.three_term_recurrence_unique_full_zero k hrec).2

/-- Full coefficient uniqueness for the degree-`(n + 1)` three-term recurrence relation. -/
theorem three_term_recurrence_unique_full_succ (hP : IsBivariateMonicOPS Ω W P G)
    (k : Fin 2) (n : ℕ)
    {L : Matrix (Fin (n + 2)) (Fin (n + 3)) ℝ}
    {D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {C' : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ}
    (hrec : (fun i ↦ X k * P (n + 1) i) =
      (L.map C) *ᵥ P (n + 2) + (D.map C) *ᵥ P (n + 1) + (C'.map C) *ᵥ P n) :
    L = bivariateShiftMat ℝ k (n + 1) ∧
      D = bivariateRecD Ω W P G k (n + 1) ∧ C' = bivariateRecC G k (n + 1) := by
  have heq : (L.map C) *ᵥ P (n + 2) + (D.map C) *ᵥ P (n + 1) + (C'.map C) *ᵥ P n =
      ((bivariateShiftMat ℝ k (n + 1)).map C) *ᵥ P (n + 2) +
        ((bivariateRecD Ω W P G k (n + 1)).map C) *ᵥ P (n + 1) +
        ((bivariateRecC G k (n + 1)).map C) *ᵥ P n :=
    hrec.symm.trans (hP.three_term_recurrence_succ k n)
  refine ⟨?_, ?_, ?_⟩
  · have hg := congrArg (fun v ↦ bivariateGram Ω W v (P (n + 2))) heq
    simp only [hP.bivariateGram_add_left, hP.bivariateGram_linear_map_left,
      hP.bivariateGram_ne (by omega : n + 1 ≠ n + 2),
      hP.bivariateGram_ne (by omega : n ≠ n + 2),
      hP.bivariateGram_eq (n + 2), Matrix.mul_zero, add_zero] at hg
    exact hP.eq_of_mul_gram_eq hg
  · have hg := congrArg (fun v ↦ bivariateGram Ω W v (P (n + 1))) heq
    simp only [hP.bivariateGram_add_left, hP.bivariateGram_linear_map_left,
      hP.bivariateGram_ne (by omega : n + 2 ≠ n + 1),
      hP.bivariateGram_ne (by omega : n ≠ n + 1),
      hP.bivariateGram_eq (n + 1), Matrix.mul_zero, zero_add, add_zero] at hg
    exact hP.eq_of_mul_gram_eq hg
  · have hg := congrArg (fun v ↦ bivariateGram Ω W v (P n)) heq
    simp only [hP.bivariateGram_add_left, hP.bivariateGram_linear_map_left,
      hP.bivariateGram_ne (by omega : n + 2 ≠ n),
      hP.bivariateGram_ne (by omega : n + 1 ≠ n),
      hP.bivariateGram_eq n, Matrix.mul_zero, zero_add] at hg
    exact hP.eq_of_mul_gram_eq hg

/-- Uniqueness of the diagonal and sub-diagonal coefficient matrices in the degree-`(n + 1)`
three-term recurrence. -/
theorem three_term_recurrence_unique_succ (hP : IsBivariateMonicOPS Ω W P G) (k : Fin 2) (n : ℕ)
    {D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {C' : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ}
    (hrec : (fun i ↦ X k * P (n + 1) i) =
      ((bivariateShiftMat ℝ k (n + 1)).map C) *ᵥ P (n + 2) +
        (D.map C) *ᵥ P (n + 1) + (C'.map C) *ᵥ P n) :
    D = bivariateRecD Ω W P G k (n + 1) ∧ C' = bivariateRecC G k (n + 1) :=
  (hP.three_term_recurrence_unique_full_succ k n hrec).2

end IsBivariateMonicOPS

end BivariateRecurrenceRankAndUnique

/-! ### 4. Concrete Unit-Square Witness -/

section UnitSquareWitness

/-- Concrete unit-square witness: on `[0, 1] × [0, 1]` with constant weight `1`, the canonical
bivariate MOPS satisfies the three-term recurrence at every degree `n + 1` with full-rank
sub-diagonal coefficient matrix `bivariateRecC`. -/
theorem bivariateMOPS_unitSquare_recurrence (k : Fin 2) (n : ℕ) :
    (fun i ↦ X k * bivariateMOPS isBivariateWeight_Icc_unitSquare (n + 1) i) =
      ((bivariateShiftMat ℝ k (n + 1)).map C) *ᵥ
          bivariateMOPS isBivariateWeight_Icc_unitSquare (n + 2) +
        ((bivariateRecD (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
          (bivariateMOPS isBivariateWeight_Icc_unitSquare)
          (bivariateMOPSGram isBivariateWeight_Icc_unitSquare) k (n + 1)).map C) *ᵥ
          bivariateMOPS isBivariateWeight_Icc_unitSquare (n + 1) +
        ((bivariateRecC (bivariateMOPSGram isBivariateWeight_Icc_unitSquare)
          k (n + 1)).map C) *ᵥ
          bivariateMOPS isBivariateWeight_Icc_unitSquare n ∧
      (bivariateRecC (bivariateMOPSGram isBivariateWeight_Icc_unitSquare) k (n + 1)).rank =
        n + 1 :=
  ⟨(bivariateMOPS_spec isBivariateWeight_Icc_unitSquare).three_term_recurrence_succ k n,
   (bivariateMOPS_spec isBivariateWeight_Icc_unitSquare).rank_bivariateRecC k n⟩

end UnitSquareWitness

end BivariateOrthogonal
