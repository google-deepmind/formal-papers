module

public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Basic
public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Dyson
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.FieldSimp

/-!
# Morris' Constant Term Identity via Aomoto's Method

This module defines the Morris multivariate Laurent polynomial
`PaperLib.MvLaurentPolynomial.morrisPoly n α β γ` and its shifted Vandermonde-type form
`PaperLib.MvLaurentPolynomial.morrisPolyShift n α β γ`, proves the algebraic identity
`PaperLib.MvLaurentPolynomial.morrisPoly_eq_morrisPolyShift`, and proves
**Morris' constant term identity** via Aomoto's logarithmic-derivative recurrence and reduction to
Dyson's theorem (`PaperLib.MvLaurentPolynomial.constantTerm_dysonPoly`).

Note on the integer constant-term formula: in
`PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_rat`, the constant term of
`PaperLib.MvLaurentPolynomial.morrisPoly n α β γ` equals
$$\prod_{j=0}^{n-1} \frac{((j+1)\gamma)!}{\gamma!}
  \cdot \frac{(\alpha + \beta + j\gamma)!}{(\alpha + j\gamma)! (\beta + j\gamma)!},$$
whose individual $j$-th factors need not be integers (for example, at $n = 2, \alpha = \beta = 2,
\gamma = 1$, the $j = 1$ factor is $20/3$), even though the global product is a positive integer
(`PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_pos`) and satisfies both the
cleared-denominator factorial identity
`PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_mul_factorial` and the exact integer quotient
`PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly`.

## Main definitions

- `PaperLib.MvLaurentPolynomial.morrisPoly`: the Morris multivariate Laurent polynomial in `n`
  variables with parameters `α β γ : ℕ`.
- `PaperLib.MvLaurentPolynomial.morrisPolyShift`: shifted Vandermonde form of `morrisPoly`.

## Main results

- `PaperLib.MvLaurentPolynomial.morrisPoly_eq`, `PaperLib.MvLaurentPolynomial.morrisPoly_def`,
  `PaperLib.MvLaurentPolynomial.morrisPolyShift_def`,
  `PaperLib.MvLaurentPolynomial.morrisPoly_eq_morrisPolyShift`.
- `PaperLib.MvLaurentPolynomial.renameEquiv_morrisPoly`,
  `PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_zero_right`.
- `PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_rat`,
  `PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_mul_factorial`,
  `PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly_pos`,
  `PaperLib.MvLaurentPolynomial.constantTerm_morrisPoly`.
- `PaperLib.MvLaurentPolynomial.constantTerm_morrisPolyShift_rat`,
  `PaperLib.MvLaurentPolynomial.constantTerm_morrisPolyShift`.

## References

- D. Zeilberger and D. M. Bressoud, *A proof of Andrews' q-Dyson conjecture*,
  Discrete Math. 54 (1985), no. 2, 201–224. DOI: 10.1016/0012-365x(85)90081-0.
- K. Aomoto, *Jacobi Polynomials Associated with Selberg Integrals*,
  SIAM J. Math. Anal. 18 (1987), no. 2, 545–549. DOI: 10.1137/0518042.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*,
  Oxford University Press, 1995. DOI: 10.1093/oso/9780198534891.001.0001.
- T. H. Baker and P. J. Forrester, *Generalizations of the q-Morris Constant Term Identity*,
  J. Combin. Theory Ser. A 81 (1998), no. 1, 69–87. DOI: 10.1006/jcta.1997.2819.
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*,
  Cambridge University Press, 2004. DOI: 10.1017/cbo9780511526251.
- P. J. Forrester and S. O. Warnaar, *The importance of the Selberg integral*,
  Bull. Amer. Math. Soc. 45 (2008), no. 4, 489–534. DOI: 10.1090/s0273-0979-08-01221-4.
* Alexander Varchenko, *Notes on $2D$ $\mathbb F_p$-Selberg integrals*, arXiv:2409.08442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open AddMonoidAlgebra
open Finsupp hiding single mapDomain
open scoped Nat

noncomputable section

namespace PaperLib.MvLaurentPolynomial

/-- The Morris multivariate Laurent polynomial in `n` variables:
`(∏ i, (1 - X i) ^ α * (1 - XInv i) ^ β) * dysonPoly n (fun _ ↦ γ)`. -/
def morrisPoly (n α β γ : ℕ) : MvLaurentPolynomial (Fin n) ℤ :=
  (∏ i : Fin n, (1 - X i) ^ α * (1 - XInv i) ^ β) * dysonPoly n (fun _ ↦ γ)

/-- Definitional expansion of `morrisPoly` in terms of `dysonPoly`. -/
theorem morrisPoly_eq (n α β γ : ℕ) :
    morrisPoly n α β γ =
      (∏ i : Fin n, (1 - X i) ^ α * (1 - XInv i) ^ β) * dysonPoly n (fun _ ↦ γ) :=
  by rfl

/-- Full expanded product definition of `morrisPoly`. -/
theorem morrisPoly_def (n α β γ : ℕ) :
    morrisPoly n α β γ =
      (∏ i : Fin n, (1 - X i) ^ α * (1 - XInv i) ^ β) *
        ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (· ≠ j), (1 - X j * XInv k) ^ γ := by
  rw [morrisPoly_eq, dysonPoly_def]

/-- Shifted polynomial form of `morrisPoly n α β γ` exposing the even-power Vandermonde factor
`∏ i < j, (X i - X j) ^ (2 * γ)` and negative monomial powers `XPow i (-(β + (n - 1) * γ))`. -/
def morrisPolyShift (n α β γ : ℕ) : MvLaurentPolynomial (Fin n) ℤ :=
  (-1 : ℤ) ^ (n.choose 2 * γ + n * β) •
    ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * γ)) *
      (∏ i : Fin n, XPow i (-((β + (n - 1) * γ : ℕ) : ℤ)) * (1 - X i) ^ (α + β)))

/-- Definitional unfolding of `morrisPolyShift`. -/
theorem morrisPolyShift_def (n α β γ : ℕ) :
    morrisPolyShift n α β γ =
      (-1 : ℤ) ^ (n.choose 2 * γ + n * β) •
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * γ)) *
          (∏ i : Fin n, XPow i (-((β + (n - 1) * γ : ℕ) : ℤ)) * (1 - X i) ^ (α + β))) :=
  by rfl

@[simp]
theorem morrisPoly_zero (α β γ : ℕ) : morrisPoly 0 α β γ = 1 := by
  rw [morrisPoly_def]
  simp

@[simp]
theorem morrisPolyShift_zero (α β γ : ℕ) : morrisPolyShift 0 α β γ = 1 := by
  rw [morrisPolyShift_def]
  simp

@[simp]
theorem morrisPoly_one (α β γ : ℕ) :
    morrisPoly 1 α β γ = (1 - X 0) ^ α * (1 - XInv 0) ^ β := by
  rw [morrisPoly_eq, dysonPoly_one, mul_one, Fin.prod_univ_one]

@[simp]
theorem morrisPolyShift_one (α β γ : ℕ) :
    morrisPolyShift 1 α β γ =
      (-1 : ℤ) ^ β • (XPow 0 (-(β : ℤ)) * (1 - X 0) ^ (α + β)) := by
  rw [morrisPolyShift_def]
  have hempty : Finset.univ.filter (fun j : Fin 1 ↦ (0 : Fin 1) < j) = ∅ := by
    ext j
    simp [Subsingleton.elim j 0]
  rw [Fin.prod_univ_one, Fin.prod_univ_one, hempty, Finset.prod_empty, one_mul]
  simp

/-- Specialization of `morrisPoly n 0 0 γ` recovering the equal-exponent Dyson polynomial. -/
theorem morrisPoly_zero_zero (n γ : ℕ) :
    morrisPoly n 0 0 γ = dysonPoly n (fun _ ↦ γ) := by
  rw [morrisPoly_eq]
  simp

/-- Symmetry of `morrisPoly n α β γ` under arbitrary variable permutations `e : Fin n ≃ Fin n`. -/
theorem renameEquiv_morrisPoly {n : ℕ} (e : Fin n ≃ Fin n) (α β γ : ℕ) :
    renameEquiv e (morrisPoly n α β γ) = morrisPoly n α β γ := by
  rw [morrisPoly_eq, map_mul, map_prod, renameEquiv_dysonPoly]
  congr 1
  refine Finset.prod_equiv e (by simp) fun i _ ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, renameEquiv_X, renameEquiv_XInv]

private theorem pair_dyson_eq {n : ℕ} (i j : Fin n) :
    ((1 - X i * XInv j : MvLaurentPolynomial (Fin n) ℤ) * (1 - X j * XInv i)) =
      (-1 : ℤ) • (XPow i (-1) * XPow j (-1) * (X i - X j) ^ 2) := by
  rw [XPow_neg_one, XPow_neg_one, neg_one_smul]
  have hexp : (XInv i * XInv j * (X i - X j) ^ 2 : MvLaurentPolynomial (Fin n) ℤ) =
      (XInv i * X i) * (X i * XInv j) - 2 * (XInv i * X i) * (XInv j * X j) +
        (XInv j * X j) * (X j * XInv i) := by ring
  rw [hexp, XInv_mul_X, XInv_mul_X]
  calc
    (1 - X i * XInv j : MvLaurentPolynomial (Fin n) ℤ) * (1 - X j * XInv i) =
      1 - X j * XInv i - X i * XInv j + (X i * XInv i) * (X j * XInv j) := by ring
    _ = 2 - X j * XInv i - X i * XInv j := by
        rw [X_mul_XInv, X_mul_XInv]
        ring
    _ = -(1 * (X i * XInv j) - 2 * 1 * 1 + 1 * (X j * XInv i)) := by ring

private theorem card_filter_lt_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, (Finset.univ.filter (i < ·)).card = n.choose 2 := by
  have hcard : ∀ i : Fin n, (Finset.univ.filter (i < ·)).card = n - 1 - i.val := by
    intro i
    have hsub : (Finset.univ.filter (i < ·)).card = (Finset.Ioo i.val n).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ioo.mpr ⟨hj.2, j.isLt⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [hsub, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ n - 1 - k), Finset.sum_range_reflect (fun k ↦ k) n,
    Finset.sum_range_id, Nat.choose_two_right]

private theorem dysonPoly_const_eq_shift (n γ : ℕ) :
    dysonPoly n (fun _ ↦ γ) =
      (-1 : ℤ) ^ (n.choose 2 * γ) •
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * γ)) *
          (∏ i : Fin n, XPow i (-(((n - 1) * γ : ℕ) : ℤ)))) := by
  rw [dysonPoly_def]
  let S : Finset ((_ : Fin n) × Fin n) := Finset.univ.sigma (fun j ↦ Finset.univ.filter (· ≠ j))
  let Slt : Finset ((_ : Fin n) × Fin n) := Finset.univ.sigma (fun i ↦ Finset.univ.filter (i < ·))
  let Sgt : Finset ((_ : Fin n) × Fin n) := Finset.univ.sigma (fun i ↦ Finset.univ.filter (· < i))
  have hsigma_ne :
      (∏ j : Fin n, ∏ k ∈ Finset.univ.filter (· ≠ j),
        (1 - X j * XInv k : MvLaurentPolynomial (Fin n) ℤ) ^ γ) =
      ∏ p ∈ S, (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ := by
    dsimp only [S]
    rw [Finset.prod_sigma']
  have hS_split :
      (∏ p ∈ S, (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ) =
      (∏ p ∈ Slt, (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ) *
      (∏ p ∈ Sgt, (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ p.1 < p.2)]
    congr 1
    · congr 1
      ext ⟨a, b⟩
      simp only [S, Slt, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne', h⟩⟩
    · congr 1
      ext ⟨a, b⟩
      simp only [S, Sgt, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.ne, hlt.le⟩⟩
  have hswap :
      (∏ p ∈ Sgt, (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ) =
      ∏ p ∈ Slt, (1 - X p.2 * XInv p.1 : MvLaurentPolynomial (Fin n) ℤ) ^ γ := by
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Sgt, Slt, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂
      injection h with h1 h2
      subst h1; subst h2; rfl
    · intro p hp
      simp only [Slt, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      exact ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩, rfl⟩
    · intro p _; rfl
  have hpair :
      (∏ p ∈ Slt, (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ) *
      (∏ p ∈ Slt, (1 - X p.2 * XInv p.1 : MvLaurentPolynomial (Fin n) ℤ) ^ γ) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((-1 : ℤ) ^ γ •
          (XPow i (-(γ : ℤ)) * XPow j (-(γ : ℤ)) * (X i - X j) ^ (2 * γ))) := by
    rw [← Finset.prod_mul_distrib]
    dsimp only [Slt]
    have hσ :
        (∏ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.univ.filter (i < ·)),
          (1 - X p.1 * XInv p.2 : MvLaurentPolynomial (Fin n) ℤ) ^ γ *
            (1 - X p.2 * XInv p.1) ^ γ) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          (1 - X i * XInv j : MvLaurentPolynomial (Fin n) ℤ) ^ γ *
            (1 - X j * XInv i) ^ γ :=
      (Finset.prod_sigma' Finset.univ (fun i ↦ Finset.univ.filter (i < ·))
        (fun i j ↦ (1 - X i * XInv j : MvLaurentPolynomial (Fin n) ℤ) ^ γ *
          (1 - X j * XInv i) ^ γ)).symm
    rw [hσ]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [← mul_pow, pair_dyson_eq i j, smul_pow, mul_pow, mul_pow, ← pow_mul,
      XPow_pow, XPow_pow, mul_neg_one, mul_comm 2 γ]
  rw [hsigma_ne, hS_split, hswap, hpair]
  simp only [smul_eq_C_mul]
  rw [Finset.prod_congr rfl (fun i _ ↦ Finset.prod_mul_distrib), Finset.prod_mul_distrib]
  have hsign :
      (∏ _i : Fin n, ∏ _j ∈ Finset.univ.filter (_i < ·),
        (C ((-1 : ℤ) ^ γ) : MvLaurentPolynomial (Fin n) ℤ)) =
      C ((-1 : ℤ) ^ (n.choose 2 * γ)) := by
    simp only [Finset.prod_const, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    rw [← Finset.mul_sum, card_filter_lt_eq_choose_two, mul_comm γ]
  rw [hsign]
  congr 1
  simp_rw [Finset.prod_congr rfl (fun _i _ ↦ Finset.prod_mul_distrib), Finset.prod_mul_distrib]
  have hxpow :
      (∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (i < ·),
        (XPow i (-(γ : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        (XPow j (-(γ : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) =
      ∏ i : Fin n, XPow i (-(((n - 1) * γ : ℕ) : ℤ)) := by
    have hleft_pow :
        (∏ i : Fin n, ∏ _j ∈ Finset.univ.filter (i < ·),
          (XPow i (-(γ : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) =
        ∏ i : Fin n, XPow i (-(γ : ℤ)) ^ (n - 1 - i.val) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_const]
      congr 1
      have hsub : (Finset.univ.filter (i < ·)).card = (Finset.Ioo i.val n).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_Ioo.mpr ⟨hj.2, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk; rw [Finset.mem_Ioo] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
      rw [hsub, Nat.card_Ioo]
      omega
    have hright_pow :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          (XPow j (-(γ : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) =
        ∏ j : Fin n, XPow j (-(γ : ℤ)) ^ j.val := by
      have hcomm :
          (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            (XPow j (-(γ : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) =
          ∏ j : Fin n, ∏ _i ∈ Finset.univ.filter (· < j),
            (XPow j (-(γ : ℤ)) : MvLaurentPolynomial (Fin n) ℤ) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂
          injection h with h1 h2
          subst h1; subst h2; rfl
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
          exact ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩, rfl⟩
        · intro p _; rfl
      rw [hcomm]
      apply Finset.prod_congr rfl
      intro j _
      rw [Finset.prod_const]
      congr 1
      have hsub : (Finset.univ.filter (· < j)).card = (Finset.range j.val).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k, lt_trans hk j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rw [hsub, Finset.card_range]
    rw [hleft_pow, hright_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add]
    have hsum_exp : n - 1 - i.val + i.val = n - 1 := by
      have _ := i.isLt
      omega
    rw [hsum_exp, XPow_pow, Nat.cast_mul, mul_neg]
  rw [hxpow, mul_comm]

/-- Algebraic equivalence between the standard Morris Laurent polynomial `morrisPoly` and its
shifted form `morrisPolyShift` containing the even-power Vandermonde factor. -/
theorem morrisPoly_eq_morrisPolyShift (n α β γ : ℕ) :
    morrisPoly n α β γ = morrisPolyShift n α β γ := by
  rw [morrisPoly_eq, morrisPolyShift_def]
  have hinv : ∀ i : Fin n,
      ((1 - X i : MvLaurentPolynomial (Fin n) ℤ) ^ α * (1 - XInv i) ^ β) =
      (-1 : ℤ) ^ β • (XPow i (-(β : ℤ)) * (1 - X i) ^ (α + β)) := by
    intro i
    have h1 : (1 - XInv i : MvLaurentPolynomial (Fin n) ℤ) =
        (-1 : ℤ) • (XPow i (-1) * (1 - X i)) := by
      rw [XPow_neg_one, neg_one_smul, mul_sub, mul_one, XInv_mul_X, neg_sub]
    rw [h1, smul_pow, mul_pow, XPow_pow, mul_neg_one, smul_eq_C_mul, smul_eq_C_mul, pow_add]
    ring
  have hleft :
      (∏ i : Fin n, (1 - X i : MvLaurentPolynomial (Fin n) ℤ) ^ α * (1 - XInv i) ^ β) =
      (-1 : ℤ) ^ (n * β) •
        (∏ i : Fin n, XPow i (-(β : ℤ)) * (1 - X i) ^ (α + β)) := by
    simp_rw [hinv, smul_eq_C_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← map_pow, ← pow_mul, mul_comm β n]
  rw [hleft, dysonPoly_const_eq_shift n γ]
  simp only [smul_eq_C_mul]
  have h1 : (C ((-1 : ℤ) ^ (n * β)) * ∏ i : Fin n, XPow i (-(β : ℤ)) * (1 - X i) ^ (α + β)) *
      (C ((-1 : ℤ) ^ (n.choose 2 * γ)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * γ)) *
          (∏ i : Fin n, XPow i (-(((n - 1) * γ : ℕ) : ℤ))))) =
      (C ((-1 : ℤ) ^ (n * β)) * C ((-1 : ℤ) ^ (n.choose 2 * γ))) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * γ)) *
          ((∏ i : Fin n, XPow i (-(((n - 1) * γ : ℕ) : ℤ))) *
            (∏ i : Fin n, XPow i (-(β : ℤ)) * (1 - X i) ^ (α + β)))) := by ring
  rw [h1, ← map_mul, ← pow_add, add_comm (n * β)]
  congr 2
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_assoc, ← XPow_add]
  congr 2
  push_cast
  ring

private theorem perm_of_card_eq {n : ℕ} (s₁ s₂ : Finset (Fin n)) (hcard : s₁.card = s₂.card) :
    ∃ e : Fin n ≃ Fin n, ∀ x, x ∈ s₁ ↔ e x ∈ s₂ := by
  classical
  have e₁ : s₁ ≃ s₂ := Fintype.equivOfCardEq (by simp [hcard])
  have hc : Fintype.card {x : Fin n // x ∉ s₁} = Fintype.card {x : Fin n // x ∉ s₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hcard]
  have e₂ : {x : Fin n // x ∉ s₁} ≃ {x : Fin n // x ∉ s₂} :=
    Fintype.equivOfCardEq hc
  refine ⟨
    { toFun := fun x ↦ if hx : x ∈ s₁ then (e₁ ⟨x, hx⟩).val else (e₂ ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y ∈ s₂ then (e₁.symm ⟨y, hy⟩).val else (e₂.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        by_cases hx : x ∈ s₁
        · simp [hx, (e₁ ⟨x, hx⟩).property]
        · simp [hx, (e₂ ⟨x, hx⟩).property]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ s₂
        · simp [hy, (e₁.symm ⟨y, hy⟩).property]
        · simp [hy, (e₂.symm ⟨y, hy⟩).property] },
    fun x ↦ by
      by_cases hx : x ∈ s₁
      · simp [hx, (e₁ ⟨x, hx⟩).property]
      · simp [hx, (e₂ ⟨x, hx⟩).property]⟩

private theorem constantTerm_prod_X_mul_morrisPoly_eq {n α β γ : ℕ}
    (s₁ s₂ : Finset (Fin n)) (hcard : s₁.card = s₂.card) :
    ((∏ i ∈ s₁, X i) * morrisPoly n α β γ).constantTerm =
      ((∏ i ∈ s₂, X i) * morrisPoly n α β γ).constantTerm := by
  obtain ⟨e, he⟩ := perm_of_card_eq s₁ s₂ hcard
  rw [← constantTerm_renameEquiv e ((∏ i ∈ s₁, X i) * morrisPoly n α β γ), map_mul,
    renameEquiv_morrisPoly, map_prod]
  congr 2
  refine Finset.prod_equiv e he fun i _ ↦ ?_
  rw [renameEquiv_X]

private noncomputable def morrisChainTerm (n α β γ k : ℕ) : ℤ :=
  ((∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), X i) *
    morrisPoly n α β γ).constantTerm

private theorem morrisChainTerm_eq {n α β γ : ℕ} (s : Finset (Fin n)) :
    ((∏ i ∈ s, X i) * morrisPoly n α β γ).constantTerm =
      morrisChainTerm n α β γ s.card := by
  have hle : s.card ≤ n := by
    simpa using Finset.card_le_univ s
  have hcard : s.card = (Finset.univ.filter (fun i : Fin n ↦ i.val < s.card)).card := by
    symm
    refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, lt_of_lt_of_le hk hle⟩) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact ⟨a.val, ha.2, rfl⟩
    · intro k hk
      simp [Finset.mem_filter, hk]
    · intro k₁ k₂ _ _ h
      exact congrArg Fin.val h
  exact constantTerm_prod_X_mul_morrisPoly_eq s _ hcard

private noncomputable def morrisWithout0j (m α β γ' : ℕ) (j : Fin (m + 1)) :
    MvLaurentPolynomial (Fin (m + 1)) ℤ :=
  (∏ i : Fin (m + 1), (1 - X i) ^ α * (1 - XInv i) ^ β) *
    ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) ^ γ' *
    (∏ k ∈ (Finset.univ.erase 0).erase j,
      ((1 - X 0 * XInv k) * (1 - X k * XInv 0)) ^ (γ' + 1)) *
    (∏ a ∈ Finset.univ.erase 0, ∏ b ∈ (Finset.univ.erase 0).erase a,
      (1 - X a * XInv b) ^ (γ' + 1))

private theorem morrisPoly_pair0j_eq {m α β γ' : ℕ} (j : Fin (m + 1)) (hj : j ≠ 0) :
    morrisPoly (m + 1) α β (γ' + 1) =
      ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) * morrisWithout0j m α β γ' j := by
  rw [morrisPoly_def, morrisWithout0j]
  have hdyson :
      (∏ a : Fin (m + 1), ∏ b ∈ Finset.univ.filter (· ≠ a),
        (1 - X a * XInv b : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ (γ' + 1)) =
      ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) *
        (((1 - X 0 * XInv j) * (1 - X j * XInv 0)) ^ γ' *
          (∏ k ∈ (Finset.univ.erase 0).erase j,
            ((1 - X 0 * XInv k) * (1 - X k * XInv 0)) ^ (γ' + 1)) *
          (∏ a ∈ Finset.univ.erase 0, ∏ b ∈ (Finset.univ.erase 0).erase a,
            (1 - X a * XInv b) ^ (γ' + 1))) := by
    have hsplit0 : ∀ a : Fin (m + 1),
        Finset.univ.filter (· ≠ a) = Finset.univ.erase a := fun a ↦ by
      ext b; simp [Finset.mem_erase, ne_comm]
    simp_rw [hsplit0]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
    have herase : ∀ a ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (∏ b ∈ Finset.univ.erase a,
          (1 - X a * XInv b : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ (γ' + 1)) =
        (1 - X a * XInv 0) ^ (γ' + 1) *
          ∏ b ∈ (Finset.univ.erase 0).erase a, (1 - X a * XInv b) ^ (γ' + 1) := by
      intro a ha
      have h0a : (0 : Fin (m + 1)) ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ 0⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ h0a]
      congr 2
      ext x
      simp only [Finset.mem_erase]
      tauto
    rw [Finset.prod_congr rfl herase, Finset.prod_mul_distrib, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    have hj_mem : j ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
      Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase 0) _ hj_mem]
    simp_rw [← mul_pow]
    rw [pow_succ' ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) γ']
    ring
  rw [hdyson]
  ring

private theorem morrisWithout0j_symm {m α β γ' : ℕ} (j : Fin (m + 1)) (hj : j ≠ 0) :
    renameEquiv (Equiv.swap 0 j) (morrisWithout0j m α β γ' j) =
      morrisWithout0j m α β γ' j := by
  let P : MvLaurentPolynomial (Fin (m + 1)) ℤ := (1 - X 0 * XInv j) * (1 - X j * XInv 0)
  have hP_symm : renameEquiv (Equiv.swap 0 j) P = P := by
    simp only [P, map_mul, map_sub, map_one, renameEquiv_X, renameEquiv_XInv,
      Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hct : P.constantTerm = 0 := by rw [h0, constantTerm_zero]
    have hPexp : P = 2 - X 0 * XInv j - X j * XInv 0 := by
      dsimp only [P]
      calc
        (1 - X 0 * XInv j : MvLaurentPolynomial (Fin (m + 1)) ℤ) * (1 - X j * XInv 0) =
          1 - X j * XInv 0 - X 0 * XInv j + (X 0 * XInv 0) * (X j * XInv j) := by ring
        _ = 2 - X 0 * XInv j - X j * XInv 0 := by
            rw [X_mul_XInv, X_mul_XInv]
            ring
    rw [hPexp, constantTerm_sub, constantTerm_sub] at hct
    have h2 : (2 : MvLaurentPolynomial (Fin (m + 1)) ℤ).constantTerm = 2 := by
      change ((2 : ℤ) : MvLaurentPolynomial (Fin (m + 1)) ℤ).constantTerm = 2
      rw [← C_eq_intCast, constantTerm_C]
      rfl
    have h0j : (X 0 * XInv j : MvLaurentPolynomial (Fin (m + 1)) ℤ).constantTerm = 0 := by
      rw [X_def, XInv_def, single_mul_single, one_mul]
      change constantTerm (single (Finsupp.single 0 1 + Finsupp.single j (-1)) (1 : ℤ) :
        MvLaurentPolynomial (Fin (m + 1)) ℤ) = 0
      rw [constantTerm_single]
      have hne : Finsupp.single (0 : Fin (m + 1)) (1 : ℤ) + Finsupp.single j (-1) ≠ 0 := by
        intro heq
        have hv := DFunLike.congr_fun heq 0
        rw [add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          ite_eq_right hj.symm, add_zero, zero_apply] at hv
        exact one_ne_zero hv
      rw [ite_eq_right hne]
    have hj0 : (X j * XInv 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ).constantTerm = 0 := by
      rw [X_def, XInv_def, single_mul_single, one_mul]
      change constantTerm (single (Finsupp.single j 1 + Finsupp.single (0 : Fin (m + 1)) (-1))
        (1 : ℤ) : MvLaurentPolynomial (Fin (m + 1)) ℤ) = 0
      rw [constantTerm_single]
      have hne : Finsupp.single j (1 : ℤ) + Finsupp.single (0 : Fin (m + 1)) (-1) ≠ 0 := by
        intro heq
        have hv := DFunLike.congr_fun heq j
        rw [add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          ite_eq_right hj, add_zero, zero_apply] at hv
        exact one_ne_zero hv
      rw [ite_eq_right hne]
    rw [h2, h0j, hj0] at hct
    omega
  apply mul_right_cancel₀ hP_ne
  calc
    renameEquiv (Equiv.swap 0 j) (morrisWithout0j m α β γ' j) * P =
      renameEquiv (Equiv.swap 0 j) (morrisWithout0j m α β γ' j * P) := by
        rw [map_mul, hP_symm]
    _ = renameEquiv (Equiv.swap 0 j) (morrisPoly (m + 1) α β (γ' + 1)) := by
        rw [mul_comm (morrisWithout0j m α β γ' j) P, ← morrisPoly_pair0j_eq j hj]
    _ = morrisPoly (m + 1) α β (γ' + 1) := renameEquiv_morrisPoly _ _ _ _
    _ = morrisWithout0j m α β γ' j * P := by
        rw [morrisPoly_pair0j_eq j hj, mul_comm P]

private theorem logPDeriv_zero_morrisPoly_zero (m α β : ℕ) :
    (1 - X 0) * logPDeriv 0 (morrisPoly (m + 1) α β 0) =
      -((α : ℤ) • (X 0 * morrisPoly (m + 1) α β 0)) -
      ((β : ℤ) • morrisPoly (m + 1) α β 0) := by
  let F₀ : MvLaurentPolynomial (Fin (m + 1)) ℤ := (1 - X 0) ^ α * (1 - XInv 0) ^ β
  let F_rest : MvLaurentPolynomial (Fin (m + 1)) ℤ :=
    ∏ i ∈ Finset.univ.erase 0, (1 - X i) ^ α * (1 - XInv i) ^ β
  have hF_split : (∏ i : Fin (m + 1),
      (1 - X i : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ α * (1 - XInv i) ^ β) = F₀ * F_rest :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
  have hDF_rest : logPDeriv 0 F_rest = 0 := by
    rw [logPDeriv_prod]
    apply Finset.sum_eq_zero
    intro i hi
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    rw [logPDeriv_mul, logPDeriv_pow, logPDeriv_pow, map_sub, map_sub, logPDeriv_one,
      logPDeriv_X_of_ne hi0, logPDeriv_XInv_of_ne hi0]
    simp
  have hDF₀ : (1 - X 0) * logPDeriv 0 F₀ =
      -((α : ℤ) • (X 0 * F₀)) - ((β : ℤ) • F₀) := by
    dsimp only [F₀]
    rw [logPDeriv_mul, mul_add]
    have hA : (1 - X 0) * logPDeriv 0 ((1 - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ α) =
        -((α : ℤ) • (X 0 * (1 - X 0) ^ α)) := by
      rw [logPDeriv_pow, map_sub, logPDeriv_one, logPDeriv_X_self, zero_sub]
      rcases α with _ | α'
      · simp
      · rw [Nat.add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul]
        calc
          (1 - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
              (C ((α' + 1 : ℕ) : ℤ) * ((1 - X 0) ^ α' * -X 0)) =
            -(C ((α' + 1 : ℕ) : ℤ) * (X 0 * ((1 - X 0) * (1 - X 0) ^ α'))) := by ring
          _ = -(C ((α' + 1 : ℕ) : ℤ) * (X 0 * (1 - X 0) ^ (α' + 1))) := by
              rw [← pow_succ']
    have hB : (1 - X 0) * logPDeriv 0 ((1 - XInv 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ β) =
        -((β : ℤ) • (1 - XInv 0) ^ β) := by
      rw [logPDeriv_pow, map_sub, logPDeriv_one, logPDeriv_XInv_self, zero_sub, neg_neg]
      rcases β with _ | β'
      · simp
      · rw [Nat.add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul]
        have h10 : XInv 0 * (1 - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) =
            -(1 - XInv 0) := by
          rw [mul_sub, mul_one, XInv_mul_X, neg_sub]
        calc
          (1 - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
              (C ((β' + 1 : ℕ) : ℤ) * ((1 - XInv 0) ^ β' * XInv 0)) =
            C ((β' + 1 : ℕ) : ℤ) * ((XInv 0 * (1 - X 0)) * (1 - XInv 0) ^ β') := by ring
          _ = C ((β' + 1 : ℕ) : ℤ) * (-(1 - XInv 0) * (1 - XInv 0) ^ β') := by rw [h10]
          _ = -(C ((β' + 1 : ℕ) : ℤ) * (1 - XInv 0) ^ (β' + 1)) := by
              rw [neg_mul, mul_neg, ← pow_succ']
    rw [← mul_assoc, hA, mul_left_comm (1 - X 0), hB]
    simp only [smul_eq_C_mul]
    ring
  have hz : (fun _ : Fin (m + 1) ↦ 0) = (0 : Fin (m + 1) → ℕ) := rfl
  rw [morrisPoly_eq, hz, dysonPoly_fun_zero, mul_one, hF_split, logPDeriv_mul, hDF_rest,
    mul_zero, add_zero, ← mul_assoc, hDF₀]
  simp only [smul_eq_C_mul]
  ring

private theorem logPDeriv_zero_morrisPoly_succ (m α β γ' : ℕ) :
    (1 - X 0) * logPDeriv 0 (morrisPoly (m + 1) α β (γ' + 1)) =
      -((α : ℤ) • (X 0 * morrisPoly (m + 1) α β (γ' + 1))) -
      ((β : ℤ) • morrisPoly (m + 1) α β (γ' + 1)) +
      ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
        ((γ' + 1 : ℕ) : ℤ) • ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
          morrisWithout0j m α β γ' j) := by
  let F₀ : MvLaurentPolynomial (Fin (m + 1)) ℤ := (1 - X 0) ^ α * (1 - XInv 0) ^ β
  let F_rest : MvLaurentPolynomial (Fin (m + 1)) ℤ :=
    ∏ i ∈ Finset.univ.erase 0, (1 - X i) ^ α * (1 - XInv i) ^ β
  let D₀ : MvLaurentPolynomial (Fin (m + 1)) ℤ :=
    ∏ j ∈ Finset.univ.erase 0, ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) ^ (γ' + 1)
  let D_rest : MvLaurentPolynomial (Fin (m + 1)) ℤ :=
    ∏ a ∈ Finset.univ.erase 0, ∏ b ∈ (Finset.univ.erase 0).erase a,
      (1 - X a * XInv b) ^ (γ' + 1)
  have hF_split : (∏ i : Fin (m + 1),
      (1 - X i : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ α * (1 - XInv i) ^ β) = F₀ * F_rest :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)).symm
  have hdyson : dysonPoly (m + 1) (fun _ ↦ γ' + 1) = D₀ * D_rest := by
    rw [dysonPoly_def]
    have hsplit0 : ∀ a : Fin (m + 1),
        Finset.univ.filter (· ≠ a) = Finset.univ.erase a := fun a ↦ by
      ext b; simp [Finset.mem_erase, ne_comm]
    simp_rw [hsplit0]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]
    have herase : ∀ a ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (∏ b ∈ Finset.univ.erase a,
          (1 - X a * XInv b : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ (γ' + 1)) =
        (1 - X a * XInv 0) ^ (γ' + 1) *
          ∏ b ∈ (Finset.univ.erase 0).erase a, (1 - X a * XInv b) ^ (γ' + 1) := by
      intro a ha
      have h0a : (0 : Fin (m + 1)) ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, Finset.mem_univ 0⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ h0a]
      congr 2
      ext x
      simp only [Finset.mem_erase]
      tauto
    rw [Finset.prod_congr rfl herase, Finset.prod_mul_distrib, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    dsimp only [D₀, D_rest]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_pow]
  have hDF₀_morris : (1 - X 0) * logPDeriv 0 (F₀ * F_rest) =
      -((α : ℤ) • (X 0 * (F₀ * F_rest))) - ((β : ℤ) • (F₀ * F_rest)) := by
    have h0 := logPDeriv_zero_morrisPoly_zero m α β
    have hz : (fun _ : Fin (m + 1) ↦ 0) = (0 : Fin (m + 1) → ℕ) := rfl
    rw [morrisPoly_eq, hz, dysonPoly_fun_zero, mul_one, hF_split] at h0
    exact h0
  have hDD_rest : logPDeriv 0 D_rest = 0 := by
    dsimp only [D_rest]
    rw [logPDeriv_prod]
    apply Finset.sum_eq_zero
    intro a ha
    rw [logPDeriv_prod]
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    have hzero : ∑ b ∈ (Finset.univ.erase 0).erase a,
        (∏ k ∈ ((Finset.univ.erase 0).erase a).erase b,
          (1 - X a * XInv k : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ (γ' + 1)) *
          logPDeriv 0 ((1 - X a * XInv b) ^ (γ' + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
      rw [logPDeriv_pow, map_sub, logPDeriv_one, logPDeriv_mul, logPDeriv_X_of_ne ha0,
        logPDeriv_XInv_of_ne hb0]
      simp
    rw [hzero, mul_zero]
  have hDD₀ : logPDeriv 0 D₀ =
      ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
        ((γ' + 1 : ℕ) : ℤ) • ((X j * XInv 0 - X 0 * XInv j) *
          ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) ^ γ' *
          (∏ k ∈ (Finset.univ.erase 0).erase j,
            ((1 - X 0 * XInv k) * (1 - X k * XInv 0)) ^ (γ' + 1))) := by
    dsimp only [D₀]
    rw [logPDeriv_prod]
    apply Finset.sum_congr rfl
    intro j hj
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    rw [logPDeriv_pow, Nat.add_sub_cancel]
    have hpair : logPDeriv 0 ((1 - X 0 * XInv j : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
        (1 - X j * XInv 0)) = X j * XInv 0 - X 0 * XInv j := by
      rw [logPDeriv_mul, map_sub, map_sub, logPDeriv_one, logPDeriv_mul, logPDeriv_mul,
        logPDeriv_X_self, logPDeriv_XInv_of_ne hj0, logPDeriv_X_of_ne hj0, logPDeriv_XInv_self]
      ring
    rw [hpair, smul_eq_C_mul, smul_eq_C_mul]
    ring
  rw [morrisPoly_eq, hF_split, hdyson, logPDeriv_mul 0 (F₀ * F_rest) (D₀ * D_rest),
    logPDeriv_mul 0 D₀ D_rest, hDD_rest, mul_zero, add_zero, mul_add, ← mul_assoc (1 - X 0),
    ← mul_assoc (1 - X 0), hDF₀_morris]
  have hterm1 : (-((α : ℤ) • (X 0 * (F₀ * F_rest))) - (β : ℤ) • (F₀ * F_rest)) * (D₀ * D_rest) =
      -((α : ℤ) • (X 0 * (F₀ * F_rest * (D₀ * D_rest)))) -
        (β : ℤ) • (F₀ * F_rest * (D₀ * D_rest)) := by
    simp only [smul_eq_C_mul]
    ring
  have hterm2 : (1 - X 0) * (F₀ * F_rest) * (logPDeriv 0 D₀ * D_rest) =
      ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
        ((γ' + 1 : ℕ) : ℤ) • ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
          morrisWithout0j m α β γ' j) := by
    rw [mul_assoc (1 - X 0) (F₀ * F_rest), hDD₀, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [morrisWithout0j, hF_split]
    simp only [smul_eq_C_mul]
    ring
  rw [hterm1, hterm2]

private theorem morrisAomotoStep {m α β γ k : ℕ} (hk : k < m + 1) :
    ((α + 1 + (m - k) * γ : ℕ) : ℤ) * morrisChainTerm (m + 1) α β γ (k + 1) =
      -((β + k * γ : ℕ) : ℤ) * morrisChainTerm (m + 1) α β γ k := by
  let s : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) ↦ 0 < i.val ∧ i.val ≤ k)
  have h0_notMem : (0 : Fin (m + 1)) ∉ s := by
    simp [s]
  have hs_card : s.card = k := by
    refine Finset.card_eq_of_bijective (fun t ht ↦ (⟨t + 1, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨a.val - 1, by omega, ?_⟩
      ext
      simp only
      have _ha1 : 0 < a.val := ha.2.1
      omega
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos t, ht⟩
    · intro t₁ t₂ _ _ h
      have := congrArg Fin.val h
      dsimp at this
      omega
  let P_s : MvLaurentPolynomial (Fin (m + 1)) ℤ := ∏ i ∈ s, X i
  have hDP_s : logPDeriv 0 P_s = 0 := by
    dsimp only [P_s]
    rw [logPDeriv_prod]
    apply Finset.sum_eq_zero
    intro i hi
    have hi0 : i ≠ 0 := fun heq ↦ h0_notMem (heq ▸ hi)
    rw [logPDeriv_X_of_ne hi0, mul_zero]
  have hct0 : (logPDeriv 0 ((1 - X 0) * P_s * morrisPoly (m + 1) α β γ)).constantTerm = 0 :=
    constantTerm_logPDeriv 0 _
  have hD_expand : logPDeriv 0 ((1 - X 0) * P_s * morrisPoly (m + 1) α β γ) =
      -(X 0 * P_s * morrisPoly (m + 1) α β γ) +
        P_s * ((1 - X 0) * logPDeriv 0 (morrisPoly (m + 1) α β γ)) := by
    rw [logPDeriv_mul, logPDeriv_mul, map_sub, logPDeriv_one, logPDeriv_X_self, hDP_s]
    ring
  rw [hD_expand] at hct0
  have hP0_ct : (X 0 * P_s * morrisPoly (m + 1) α β γ).constantTerm =
      morrisChainTerm (m + 1) α β γ (k + 1) := by
    have hprod : X 0 * P_s = ∏ i ∈ insert 0 s, X i := (Finset.prod_insert h0_notMem).symm
    rw [hprod, morrisChainTerm_eq, Finset.card_insert_of_notMem h0_notMem, hs_card]
  have hP_ct : (P_s * morrisPoly (m + 1) α β γ).constantTerm =
      morrisChainTerm (m + 1) α β γ k := by
    rw [← hs_card, ← morrisChainTerm_eq s]
  rcases γ with _ | γ'
  · rw [logPDeriv_zero_morrisPoly_zero] at hct0
    simp only [mul_zero, add_zero]
    rw [mul_sub, smul_eq_C_mul, smul_eq_C_mul, constantTerm_add, constantTerm_neg,
      constantTerm_sub] at hct0
    have hα : (P_s * -(C (α : ℤ) * (X 0 * morrisPoly (m + 1) α β 0))).constantTerm =
        -((α : ℤ) * morrisChainTerm (m + 1) α β 0 (k + 1)) := by
      rw [mul_neg, constantTerm_neg, mul_left_comm P_s (C (α : ℤ)), constantTerm_C_mul,
        ← mul_assoc, mul_comm P_s (X 0), hP0_ct]
    have hβ : (P_s * (C (β : ℤ) * morrisPoly (m + 1) α β 0)).constantTerm =
        (β : ℤ) * morrisChainTerm (m + 1) α β 0 k := by
      rw [mul_left_comm P_s (C (β : ℤ)), constantTerm_C_mul, hP_ct]
    rw [hP0_ct, hα, hβ] at hct0
    have hgoal : (α : ℤ) * morrisChainTerm (m + 1) α β 0 (k + 1) +
        morrisChainTerm (m + 1) α β 0 (k + 1) =
        -((β : ℤ) * morrisChainTerm (m + 1) α β 0 k) := by
      linarith
    calc
      ((α + 1 : ℕ) : ℤ) * morrisChainTerm (m + 1) α β 0 (k + 1) =
        (α : ℤ) * morrisChainTerm (m + 1) α β 0 (k + 1) +
          morrisChainTerm (m + 1) α β 0 (k + 1) := by push_cast; ring
      _ = -((β : ℤ) * morrisChainTerm (m + 1) α β 0 k) := hgoal
      _ = -((β : ℤ)) * morrisChainTerm (m + 1) α β 0 k := by ring
  · rw [logPDeriv_zero_morrisPoly_succ] at hct0
    have hpair_sum : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
            morrisWithout0j m α β γ' j)).constantTerm =
          if j ∈ s then -morrisChainTerm (m + 1) α β (γ' + 1) k
          else -morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) := by
      intro j hj
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hWsym : renameEquiv (Equiv.swap 0 j) (morrisWithout0j m α β γ' j) =
          morrisWithout0j m α β γ' j := morrisWithout0j_symm j hj0
      have hpoly_id : (X j - X 0) * (X j * XInv 0 - X 0 * XInv j) * morrisWithout0j m α β γ' j =
          -(X 0 + X j) * morrisPoly (m + 1) α β (γ' + 1) := by
        have hfac : (X j - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
            (X j * XInv 0 - X 0 * XInv j) =
            -(X 0 + X j) * ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) := by
          have hA : ((X j - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
              (X j * XInv 0 - X 0 * XInv j)) =
              X j ^ 2 * XInv 0 - X j - X 0 + X 0 ^ 2 * XInv j := by
            calc
              (X j - X 0 : MvLaurentPolynomial (Fin (m + 1)) ℤ) * (X j * XInv 0 - X 0 * XInv j) =
                X j ^ 2 * XInv 0 - X j * (X 0 * XInv 0) - X 0 * (X j * XInv j) +
                  X 0 ^ 2 * XInv j := by ring
              _ = X j ^ 2 * XInv 0 - X j - X 0 + X 0 ^ 2 * XInv j := by
                  rw [X_mul_XInv, X_mul_XInv]; ring
          have hB : -(X 0 + X j : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
              ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) =
              X j ^ 2 * XInv 0 - X j - X 0 + X 0 ^ 2 * XInv j := by
            calc
              -(X 0 + X j : MvLaurentPolynomial (Fin (m + 1)) ℤ) *
                  ((1 - X 0 * XInv j) * (1 - X j * XInv 0)) =
                -X 0 - X j + X 0 * (X j * XInv j) + X j * (X 0 * XInv 0) -
                  X j * (X 0 * XInv 0) * (X j * XInv j) -
                  X 0 * (X 0 * XInv 0) * (X j * XInv j) +
                  X j ^ 2 * XInv 0 + X 0 ^ 2 * XInv j := by ring
              _ = X j ^ 2 * XInv 0 - X j - X 0 + X 0 ^ 2 * XInv j := by
                  rw [X_mul_XInv, X_mul_XInv]; ring
          exact hA.trans hB.symm
        rw [hfac, mul_assoc (-(X 0 + X j)), ← morrisPoly_pair0j_eq j hj0]
      by_cases hjs : j ∈ s
      · rw [ite_eq_left hjs]
        let P_s' : MvLaurentPolynomial (Fin (m + 1)) ℤ := ∏ i ∈ s.erase j, X i
        have hPs : P_s = X j * P_s' := (Finset.mul_prod_erase s X hjs).symm
        have hPs'_sym : renameEquiv (Equiv.swap 0 j) P_s' = P_s' := by
          dsimp only [P_s']
          rw [map_prod]
          apply Finset.prod_congr rfl
          intro i hi
          have hi0 : i ≠ 0 := fun h ↦ h0_notMem (h ▸ Finset.mem_of_mem_erase hi)
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          rw [renameEquiv_X, Equiv.swap_apply_of_ne_of_ne hi0 hij]
        have hswap_eq :
            (P_s' * (X j * (1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)).constantTerm =
            -(P_s' * (X 0 * (1 - X j) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)).constantTerm := by
          rw [← constantTerm_renameEquiv (Equiv.swap 0 j)
            (P_s' * (X j * (1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
              morrisWithout0j m α β γ' j))]
          simp only [map_mul, map_sub, map_one, renameEquiv_X, renameEquiv_XInv, hPs'_sym, hWsym,
            Equiv.swap_apply_right, Equiv.swap_apply_left]
          have hneg : P_s' * (X 0 * (1 - X j) * (X 0 * XInv j - X j * XInv 0) *
              morrisWithout0j m α β γ' j) =
              -(P_s' * (X 0 * (1 - X j) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)) := by ring
          rw [hneg, constantTerm_neg]
        have h2 : 2 * (P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)).constantTerm =
            -2 * morrisChainTerm (m + 1) α β (γ' + 1) k := by
          have hrewrite : P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j) =
              P_s' * (X j * (1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j) := by
            rw [hPs]; ring
          rw [hrewrite, two_mul]
          conv_lhs => rhs; rw [hswap_eq]
          rw [← sub_eq_add_neg, ← constantTerm_sub]
          have hdiff :
              P_s' * (X j * (1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                  morrisWithout0j m α β γ' j) -
                P_s' * (X 0 * (1 - X j) * (X j * XInv 0 - X 0 * XInv j) *
                  morrisWithout0j m α β γ' j) =
              P_s' * ((X j - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j) := by ring
          rw [hdiff, hpoly_id]
          have hsum2 : P_s' * (-(X 0 + X j) * morrisPoly (m + 1) α β (γ' + 1)) =
              -(X 0 * P_s' * morrisPoly (m + 1) α β (γ' + 1)) -
                (X j * P_s' * morrisPoly (m + 1) α β (γ' + 1)) := by ring
          rw [hsum2, constantTerm_sub, constantTerm_neg]
          have h0_notMem' : (0 : Fin (m + 1)) ∉ s.erase j := fun h ↦
            h0_notMem (Finset.mem_of_mem_erase h)
          have hct_0 : (X 0 * P_s' * morrisPoly (m + 1) α β (γ' + 1)).constantTerm =
              morrisChainTerm (m + 1) α β (γ' + 1) k := by
            have hp : X 0 * P_s' = ∏ i ∈ insert 0 (s.erase j), X i :=
              (Finset.prod_insert h0_notMem').symm
            rw [hp, morrisChainTerm_eq, Finset.card_insert_of_notMem h0_notMem',
              Finset.card_erase_of_mem hjs, hs_card]
            have hk1 : 1 ≤ k := by
              rw [← hs_card]
              exact Finset.card_pos.mpr ⟨j, hjs⟩
            rw [Nat.sub_add_cancel hk1]
          have hct_j : (X j * P_s' * morrisPoly (m + 1) α β (γ' + 1)).constantTerm =
              morrisChainTerm (m + 1) α β (γ' + 1) k := by
            rw [← hPs, hP_ct]
          rw [hct_0, hct_j]
          ring
        linarith
      · rw [ite_eq_right hjs]
        have hPs_sym : renameEquiv (Equiv.swap 0 j) P_s = P_s := by
          dsimp only [P_s]
          rw [map_prod]
          apply Finset.prod_congr rfl
          intro i hi
          have hi0 : i ≠ 0 := fun h ↦ h0_notMem (h ▸ hi)
          have hij : i ≠ j := fun h ↦ hjs (h ▸ hi)
          rw [renameEquiv_X, Equiv.swap_apply_of_ne_of_ne hi0 hij]
        have hswap_eq :
            (P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)).constantTerm =
            -(P_s * ((1 - X j) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)).constantTerm := by
          rw [← constantTerm_renameEquiv (Equiv.swap 0 j)
            (P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
              morrisWithout0j m α β γ' j))]
          simp only [map_mul, map_sub, map_one, renameEquiv_X, renameEquiv_XInv, hPs_sym, hWsym,
            Equiv.swap_apply_right, Equiv.swap_apply_left]
          have hneg : P_s * ((1 - X j) * (X 0 * XInv j - X j * XInv 0) *
              morrisWithout0j m α β γ' j) =
              -(P_s * ((1 - X j) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)) := by ring
          rw [hneg, constantTerm_neg]
        have h2 : 2 * (P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j)).constantTerm =
            -2 * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) := by
          rw [two_mul]
          conv_lhs => rhs; rw [hswap_eq]
          rw [← sub_eq_add_neg, ← constantTerm_sub]
          have hdiff :
              P_s * ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                  morrisWithout0j m α β γ' j) -
                P_s * ((1 - X j) * (X j * XInv 0 - X 0 * XInv j) *
                  morrisWithout0j m α β γ' j) =
              P_s * ((X j - X 0) * (X j * XInv 0 - X 0 * XInv j) *
                morrisWithout0j m α β γ' j) := by ring
          rw [hdiff, hpoly_id]
          have hsum2 : P_s * (-(X 0 + X j) * morrisPoly (m + 1) α β (γ' + 1)) =
              -(X 0 * P_s * morrisPoly (m + 1) α β (γ' + 1)) -
                (X j * P_s * morrisPoly (m + 1) α β (γ' + 1)) := by ring
          rw [hsum2, constantTerm_sub, constantTerm_neg]
          have hct_j : (X j * P_s * morrisPoly (m + 1) α β (γ' + 1)).constantTerm =
              morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) := by
            have hp : X j * P_s = ∏ i ∈ insert j s, X i := (Finset.prod_insert hjs).symm
            rw [hp, morrisChainTerm_eq, Finset.card_insert_of_notMem hjs, hs_card]
          rw [hP0_ct, hct_j]
          ring
        linarith
    rw [mul_add, mul_sub, constantTerm_add, constantTerm_neg, constantTerm_add,
      constantTerm_sub, smul_eq_C_mul, smul_eq_C_mul, Finset.mul_sum, constantTerm_sum] at hct0
    have hα : (P_s * -(C (α : ℤ) * (X 0 * morrisPoly (m + 1) α β (γ' + 1)))).constantTerm =
        -((α : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1)) := by
      rw [mul_neg, constantTerm_neg, mul_left_comm P_s (C (α : ℤ)), constantTerm_C_mul,
        ← mul_assoc, mul_comm P_s (X 0), hP0_ct]
    have hβ : (P_s * (C (β : ℤ) * morrisPoly (m + 1) α β (γ' + 1))).constantTerm =
        (β : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k := by
      rw [mul_left_comm P_s (C (β : ℤ)), constantTerm_C_mul, hP_ct]
    have hsum_eval :
        (∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (P_s * (((γ' + 1 : ℕ) : ℤ) • ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
            morrisWithout0j m α β γ' j))).constantTerm) =
        -((k : ℤ) * ((γ' + 1 : ℕ) : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k) -
          (((m - k : ℕ) : ℤ) * ((γ' + 1 : ℕ) : ℤ) *
            morrisChainTerm (m + 1) α β (γ' + 1) (k + 1)) := by
      have hcongr : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (P_s * (((γ' + 1 : ℕ) : ℤ) • ((1 - X 0) * (X j * XInv 0 - X 0 * XInv j) *
            morrisWithout0j m α β γ' j))).constantTerm =
          ((γ' + 1 : ℕ) : ℤ) *
            (if j ∈ s then -morrisChainTerm (m + 1) α β (γ' + 1) k
            else -morrisChainTerm (m + 1) α β (γ' + 1) (k + 1)) := by
        intro j hj
        rw [mul_smul_comm, constantTerm_smul, zsmul_eq_mul, Int.cast_id, hpair_sum j hj]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_ite]
      have hs_inter : (Finset.univ.erase (0 : Fin (m + 1))).filter (· ∈ s) = s := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.2, fun hx ↦ ⟨fun h ↦ h0_notMem (h ▸ hx), hx⟩⟩
      have hs_sdiff : (Finset.univ.erase (0 : Fin (m + 1))).filter (· ∉ s) =
          Finset.univ.erase 0 \ s := by
        ext x; simp [Finset.mem_sdiff]
      have hs_sub : s ⊆ Finset.univ.erase (0 : Fin (m + 1)) := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h ↦ h0_notMem (h ▸ hx), Finset.mem_univ x⟩
      rw [hs_inter, hs_sdiff, Finset.sum_const, Finset.sum_const, hs_card,
        Finset.card_sdiff_of_subset hs_sub, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, hs_card,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hP0_ct, hα, hβ, hsum_eval] at hct0
    have hgoal :
        (α : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) +
          morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) +
          (m - k : ℕ) * (γ' + 1 : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) =
        -((β : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k +
          (k : ℤ) * (γ' + 1 : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k) := by
      push_cast at hct0
      linarith
    calc
      ((α + 1 + (m - k) * (γ' + 1) : ℕ) : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) =
        (α : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) +
          morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) +
          (m - k : ℕ) * (γ' + 1 : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) (k + 1) := by
          push_cast; ring
      _ = -((β : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k +
          (k : ℤ) * (γ' + 1 : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k) := hgoal
      _ = -((β + k * (γ' + 1) : ℕ) : ℤ) * morrisChainTerm (m + 1) α β (γ' + 1) k := by
          push_cast; ring

private theorem morrisAomotoTelescope (m α β γ : ℕ) :
    ∀ k ≤ m + 1,
      ((∏ j ∈ Finset.range k, (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
          morrisChainTerm (m + 1) α β γ k =
        (-1 : ℤ) ^ k * ((∏ j ∈ Finset.range k, (β + j * γ) : ℕ) : ℤ) *
          morrisChainTerm (m + 1) α β γ 0
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < m + 1 := Nat.lt_of_succ_le hk
    have ih := morrisAomotoTelescope m α β γ k hk'.le
    have hstep := morrisAomotoStep (m := m) (α := α) (β := β) (γ := γ) hk'
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.cast_mul, Nat.cast_mul]
    calc
      (((∏ j ∈ Finset.range k, (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
          ((α + 1 + (m - k) * γ : ℕ) : ℤ)) *
          morrisChainTerm (m + 1) α β γ (k + 1) =
        ((∏ j ∈ Finset.range k, (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
          (((α + 1 + (m - k) * γ : ℕ) : ℤ) *
            morrisChainTerm (m + 1) α β γ (k + 1)) := by ring
      _ = ((∏ j ∈ Finset.range k, (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
          (-((β + k * γ : ℕ) : ℤ) * morrisChainTerm (m + 1) α β γ k) := by rw [hstep]
      _ = -((β + k * γ : ℕ) : ℤ) *
          (((∏ j ∈ Finset.range k, (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
            morrisChainTerm (m + 1) α β γ k) := by ring
      _ = -((β + k * γ : ℕ) : ℤ) *
          ((-1 : ℤ) ^ k * ((∏ j ∈ Finset.range k, (β + j * γ) : ℕ) : ℤ) *
            morrisChainTerm (m + 1) α β γ 0) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1) *
          (((∏ j ∈ Finset.range k, (β + j * γ) : ℕ) : ℤ) * ((β + k * γ : ℕ) : ℤ)) *
          morrisChainTerm (m + 1) α β γ 0 := by rw [pow_succ']; ring

private theorem morris_shift_beta_succ (n α β γ : ℕ) :
    ((∏ j ∈ Finset.range n, (α + 1 + j * γ) : ℕ) : ℤ) *
        (morrisPoly n (α + 1) β γ).constantTerm =
      ((∏ j ∈ Finset.range n, (β + 1 + j * γ) : ℕ) : ℤ) *
        (morrisPoly n α (β + 1) γ).constantTerm := by
  rcases n with _ | m
  · simp
  · have htel := morrisAomotoTelescope m α (β + 1) γ (m + 1) le_rfl
    have h0 : morrisChainTerm (m + 1) α (β + 1) γ 0 =
        (morrisPoly (m + 1) α (β + 1) γ).constantTerm := by
      rw [morrisChainTerm, Finset.filter_false_of_mem (fun i _ ↦ Nat.not_lt_zero i.val),
        Finset.prod_empty, one_mul]
    have hn_poly : (∏ i : Fin (m + 1), X i) * morrisPoly (m + 1) α (β + 1) γ =
        (-1 : ℤ) ^ (m + 1) • morrisPoly (m + 1) (α + 1) β γ := by
      rw [morrisPoly_eq, morrisPoly_eq, ← mul_assoc, ← Finset.prod_mul_distrib]
      have hfactor : ∀ i : Fin (m + 1),
          X i * ((1 - X i : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ α * (1 - XInv i) ^ (β + 1)) =
          (-1 : ℤ) • ((1 - X i) ^ (α + 1) * (1 - XInv i) ^ β) := by
        intro i
        rw [pow_succ', neg_one_smul]
        have h1 : X i * (1 - XInv i : MvLaurentPolynomial (Fin (m + 1)) ℤ) = -(1 - X i) := by
          rw [mul_sub, mul_one, X_mul_XInv, neg_sub]
        have h2 : X i * ((1 - X i : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ α *
              ((1 - XInv i) * (1 - XInv i) ^ β)) =
            (1 - X i : MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ α *
              (X i * (1 - XInv i)) * (1 - XInv i) ^ β := by ring
        rw [h2, h1, pow_succ']
        ring
      simp_rw [hfactor, smul_eq_C_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← map_pow]
      ring
    have hn_ct : morrisChainTerm (m + 1) α (β + 1) γ (m + 1) =
        (-1 : ℤ) ^ (m + 1) * (morrisPoly (m + 1) (α + 1) β γ).constantTerm := by
      rw [morrisChainTerm]
      have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < m + 1) = Finset.univ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true i.isLt trivial
      rw [hfilt, hn_poly, constantTerm_smul, zsmul_eq_mul, Int.cast_id]
    rw [h0, hn_ct] at htel
    have hmul := congrArg ((-1 : ℤ) ^ (m + 1) * ·) htel
    have hsq : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hL : (-1 : ℤ) ^ (m + 1) *
        (((∏ j ∈ Finset.range (m + 1), (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
          ((-1 : ℤ) ^ (m + 1) * (morrisPoly (m + 1) (α + 1) β γ).constantTerm)) =
        ((∏ j ∈ Finset.range (m + 1), (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
          (morrisPoly (m + 1) (α + 1) β γ).constantTerm := by
      calc
        _ = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) *
            (((∏ j ∈ Finset.range (m + 1), (α + 1 + (m - j) * γ) : ℕ) : ℤ) *
              (morrisPoly (m + 1) (α + 1) β γ).constantTerm) := by ring
        _ = _ := by rw [hsq, one_mul]
    have hR : (-1 : ℤ) ^ (m + 1) *
        ((-1 : ℤ) ^ (m + 1) * ((∏ j ∈ Finset.range (m + 1), (β + 1 + j * γ) : ℕ) : ℤ) *
          (morrisPoly (m + 1) α (β + 1) γ).constantTerm) =
        ((∏ j ∈ Finset.range (m + 1), (β + 1 + j * γ) : ℕ) : ℤ) *
          (morrisPoly (m + 1) α (β + 1) γ).constantTerm := by
      calc
        _ = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) *
            (((∏ j ∈ Finset.range (m + 1), (β + 1 + j * γ) : ℕ) : ℤ) *
              (morrisPoly (m + 1) α (β + 1) γ).constantTerm) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [hL, hR] at hmul
    have href : ∏ j ∈ Finset.range (m + 1), (α + 1 + (m - j) * γ) =
        ∏ j ∈ Finset.range (m + 1), (α + 1 + j * γ) :=
      Finset.prod_range_reflect (fun j ↦ α + 1 + j * γ) (m + 1)
    rw [href] at hmul
    exact hmul

/-- When `β = 0`, the `α`-dependent factors `(1 - X i) ^ α` have positive total degree except at
the constant `1`, so `morrisPoly n α 0 γ` has the same constant term as
`dysonPoly n (fun _ ↦ γ)`. -/
theorem constantTerm_morrisPoly_zero_right (n α γ : ℕ) :
    (morrisPoly n α 0 γ).constantTerm = (Nat.multinomial Finset.univ (fun _ : Fin n ↦ γ) : ℤ) := by
  let p : MvPolynomial (Fin n) ℤ := ∏ i : Fin n, (1 - MvPolynomial.X i) ^ α
  have hp_laurent : toLaurentAlg p =
      ∏ i : Fin n, (1 - X i : MvLaurentPolynomial (Fin n) ℤ) ^ α * (1 - XInv i) ^ 0 := by
    simp only [p, map_prod, map_pow, map_sub, map_one, toLaurentAlg_X, pow_zero, mul_one]
  rw [morrisPoly_eq, ← hp_laurent]
  rw [constantTerm_mul_of_totalDeg_zero (fun m hm i ↦ nonneg_of_mem_support_toLaurentAlg p hm i)
    (fun k hk ↦ dysonPoly_totalDeg_zero n (fun _ ↦ γ) hk)]
  have hp_ct : (toLaurentAlg p).constantTerm = 1 := by
    rw [constantTerm_toLaurentAlg]
    simp [p, map_prod, MvPolynomial.constantCoeff_X]
  rw [hp_ct, one_mul, constantTerm_dysonPoly]

private theorem multinomial_const_rat (n γ : ℕ) :
    (Nat.multinomial Finset.univ (fun _ : Fin n ↦ γ) : ℚ) =
      ∏ j ∈ Finset.range n, (((((j + 1) * γ)! : ℚ) / (γ ! : ℚ)) *
        (((j * γ)! : ℚ) / (((j * γ)! : ℚ) * ((j * γ)! : ℚ)))) := by
  have hgam_ne : (γ ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero γ)
  have hmult : ∀ k : ℕ, (Nat.multinomial Finset.univ (fun _ : Fin k ↦ γ) : ℚ) =
      ((k * γ)! : ℚ) / (γ ! : ℚ) ^ k := by
    intro k
    have hnat : Nat.multinomial Finset.univ (fun _ : Fin k ↦ γ) * (γ !) ^ k = (k * γ)! := by
      have hs := Nat.multinomial_spec Finset.univ (fun _ : Fin k ↦ γ)
      simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hs
      rw [mul_comm] at hs
      exact hs
    have hq : ((Nat.multinomial Finset.univ (fun _ : Fin k ↦ γ) : ℚ) * (γ ! : ℚ) ^ k) =
        ((k * γ)! : ℚ) := by
      exact_mod_cast hnat
    have hpow_ne : (γ ! : ℚ) ^ k ≠ 0 := pow_ne_zero k hgam_ne
    field_simp [hpow_ne]
    exact hq
  rw [hmult n]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, pow_succ]
    have hfac_ne : ((m * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow_ne : (γ ! : ℚ) ^ m ≠ 0 := pow_ne_zero m hgam_ne
    field_simp

/-- **Morris' constant term identity** in `ℚ`: for all `n α β γ : ℕ`,
`((morrisPoly n α β γ).constantTerm : ℚ)` equals the product of factorial ratios
`∏ j < n, (((j + 1) * γ)! / γ !) * ((α + β + j * γ)! / ((α + j * γ)! * (β + j * γ)!))`. -/
theorem constantTerm_morrisPoly_rat (n α β γ : ℕ) :
    ((morrisPoly n α β γ).constantTerm : ℚ) =
      ∏ j ∈ Finset.range n,
        (((((j + 1) * γ)! : ℚ) / (γ ! : ℚ)) *
          (((α + β + j * γ)! : ℚ) / (((α + j * γ)! : ℚ) * ((β + j * γ)! : ℚ)))) := by
  induction β generalizing α with
  | zero =>
    have h0 : ((morrisPoly n α 0 γ).constantTerm : ℚ) =
        (Nat.multinomial Finset.univ (fun _ : Fin n ↦ γ) : ℚ) := by
      exact_mod_cast constantTerm_morrisPoly_zero_right n α γ
    rw [h0, multinomial_const_rat]
    apply Finset.prod_congr rfl
    intro j _
    simp only [add_zero, zero_add]
    have hfac_ne : ((α + j * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hgam_ne : ((j * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  | succ β ih =>
    have hshift :
        ((∏ j ∈ Finset.range n, (β + 1 + j * γ) : ℕ) : ℚ) *
            ((morrisPoly n α (β + 1) γ).constantTerm : ℚ) =
          ((∏ j ∈ Finset.range n, (α + 1 + j * γ) : ℕ) : ℚ) *
            ((morrisPoly n (α + 1) β γ).constantTerm : ℚ) := by
      exact_mod_cast (morris_shift_beta_succ n α β γ).symm
    have hden_ne : ((∏ j ∈ Finset.range n, (β + 1 + j * γ) : ℕ) : ℚ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by omega
    have hrhs := ih (α + 1)
    have hcalc :
        ((morrisPoly n α (β + 1) γ).constantTerm : ℚ) =
          (((∏ j ∈ Finset.range n, (α + 1 + j * γ) : ℕ) : ℚ) /
            ((∏ j ∈ Finset.range n, (β + 1 + j * γ) : ℕ) : ℚ)) *
            ((morrisPoly n (α + 1) β γ).constantTerm : ℚ) := by
      field_simp [hden_ne]
      exact (mul_comm _ _).trans hshift
    rw [hcalc, hrhs]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hgam_ne : (γ ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha_ne : ((α + j * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hb_ne : ((β + j * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfa : ((α + 1 + j * γ)! : ℚ) = ((α + 1 + j * γ : ℕ) : ℚ) * ((α + j * γ)! : ℚ) := by
      have hnat : (α + 1 + j * γ)! = (α + 1 + j * γ) * (α + j * γ)! := by
        rw [show α + 1 + j * γ = (α + j * γ) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast hnat
    have hfb : ((β + 1 + j * γ)! : ℚ) = ((β + 1 + j * γ : ℕ) : ℚ) * ((β + j * γ)! : ℚ) := by
      have hnat : (β + 1 + j * γ)! = (β + 1 + j * γ) * (β + j * γ)! := by
        rw [show β + 1 + j * γ = (β + j * γ) + 1 by omega, Nat.factorial_succ]
      exact_mod_cast hnat
    have hfab : α + 1 + β + j * γ = α + (β + 1) + j * γ := by omega
    rw [hfa, hfb, hfab]
    push_cast
    field_simp

/-- Cleared-denominator integer form of Morris' constant term identity. -/
theorem constantTerm_morrisPoly_mul_factorial (n α β γ : ℕ) :
    (morrisPoly n α β γ).constantTerm *
        (∏ j ∈ Finset.range n, ((γ ! * (α + j * γ)! * (β + j * γ)! : ℕ) : ℤ)) =
      ∏ j ∈ Finset.range n, ((((j + 1) * γ)! * (α + β + j * γ)! : ℕ) : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [constantTerm_morrisPoly_rat, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hgam_ne : (γ ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_ne : ((α + j * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_ne : ((β + j * γ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The constant term of `morrisPoly n α β γ` is strictly positive for all `n α β γ : ℕ`. -/
theorem constantTerm_morrisPoly_pos (n α β γ : ℕ) :
    0 < (morrisPoly n α β γ).constantTerm := by
  have hq : (0 : ℚ) < ((morrisPoly n α β γ).constantTerm : ℚ) := by
    rw [constantTerm_morrisPoly_rat]
    apply Finset.prod_pos
    intro j _
    have h1 : (0 : ℚ) < ((j + 1) * γ)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : (0 : ℚ) < γ ! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h3 : (0 : ℚ) < (α + β + j * γ)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h4 : (0 : ℚ) < (α + j * γ)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h5 : (0 : ℚ) < (β + j * γ)! := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact mul_pos (div_pos h1 h2) (div_pos h3 (mul_pos h4 h5))
  exact_mod_cast hq

/-- **Morris' constant term identity** in `ℤ` as an exact natural-number factorial quotient. -/
theorem constantTerm_morrisPoly (n α β γ : ℕ) :
    (morrisPoly n α β γ).constantTerm =
      (((∏ j ∈ Finset.range n, ((j + 1) * γ)! * (α + β + j * γ)!) /
        (∏ j ∈ Finset.range n, γ ! * (α + j * γ)! * (β + j * γ)!) : ℕ) : ℤ) := by
  have hpos := constantTerm_morrisPoly_pos n α β γ
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hmul := constantTerm_morrisPoly_mul_factorial n α β γ
  rw [hk] at hmul
  have hnat : k * (∏ j ∈ Finset.range n, γ ! * (α + j * γ)! * (β + j * γ)!) =
      ∏ j ∈ Finset.range n, ((j + 1) * γ)! * (α + β + j * γ)! := by
    have hmul' : (k : ℤ) * ((∏ j ∈ Finset.range n, γ ! * (α + j * γ)! * (β + j * γ)! : ℕ) : ℤ) =
        ((∏ j ∈ Finset.range n, ((j + 1) * γ)! * (α + β + j * γ)! : ℕ) : ℤ) := by
      simpa [Nat.cast_prod] using hmul
    exact_mod_cast hmul'
  have hd_pos : 0 < ∏ j ∈ Finset.range n, γ ! * (α + j * γ)! * (β + j * γ)! := by
    apply Finset.prod_pos
    intro j _
    exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  rw [hk, ← hnat, Nat.mul_div_cancel k hd_pos]

/-- **Morris' constant term identity** for `morrisPolyShift` in `ℚ`. -/
theorem constantTerm_morrisPolyShift_rat (n α β γ : ℕ) :
    ((morrisPolyShift n α β γ).constantTerm : ℚ) =
      ∏ j ∈ Finset.range n,
        (((((j + 1) * γ)! : ℚ) / (γ ! : ℚ)) *
          (((α + β + j * γ)! : ℚ) / (((α + j * γ)! : ℚ) * ((β + j * γ)! : ℚ)))) := by
  rw [← morrisPoly_eq_morrisPolyShift, constantTerm_morrisPoly_rat]

/-- **Morris' constant term identity** for `morrisPolyShift` in `ℤ`. -/
theorem constantTerm_morrisPolyShift (n α β γ : ℕ) :
    (morrisPolyShift n α β γ).constantTerm =
      (((∏ j ∈ Finset.range n, ((j + 1) * γ)! * (α + β + j * γ)!) /
        (∏ j ∈ Finset.range n, γ ! * (α + j * γ)! * (β + j * γ)!) : ℕ) : ℤ) := by
  rw [← morrisPoly_eq_morrisPolyShift, constantTerm_morrisPoly]

/-- Concrete sanity witness: at `n = 2, α = 1, β = 1, γ = 1`, the constant term is `6`. -/
theorem constantTerm_morrisPoly_two_one_one_one :
    (morrisPoly 2 1 1 1).constantTerm = 6 := by
  rw [constantTerm_morrisPoly]
  decide

/-- Concrete sanity witness: at `n = 2, α = 2, β = 2, γ = 1`, the constant term is `40`,
illustrating that the `j = 1` factor `20 / 3` is non-integral while the full product is `40`. -/
theorem constantTerm_morrisPoly_two_two_two_one :
    (morrisPoly 2 2 2 1).constantTerm = 40 := by
  rw [constantTerm_morrisPoly]
  decide

end PaperLib.MvLaurentPolynomial
