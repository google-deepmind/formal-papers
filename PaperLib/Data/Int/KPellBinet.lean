module

public import PaperLib.Data.Int.KPell
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Binet Formulas, Simple Roots, and Error Bounds for $k$-Generalized Pell Sequences

This module develops the exact Binet representation and uniform dominant-term approximation theory
for $k$-generalized Pell sequences $P : \mathbb{Z} \to \mathbb{Z}$, building on
`PaperLib.Data.Int.KPell`. Over any field $F$ we introduce the Binet rational function
$f_k(x) = \frac{x - 1}{(k + 1)x^2 - 3kx + k - 1}$ (`Int.kPellBinetCoeff`), prove the dominant-root
enclosure $0 < 0.276 < f_k(\alpha(k)) < 1/2$, and establish the uniform error bound
$|P_n - f_k(\alpha(k))\alpha(k)^n| < 1/2$ for all $n \in \mathbb{Z}$
(`Int.IsKPellSequence.abs_sub_kPellBinetCoeff_mul_zpow_lt_half`) via the convex-combination
residual (`Int.kPellBinetError`, `Int.kPellBinetResidual`). We then prove that all $k$ complex
roots of $\Psi_k(X)$ are simple (`Int.aeval_derivative_kPellCharPoly_ne_zero`,
`Int.separable_map_complex_kPellCharPoly`), identify `Matrix.charpoly` of `Int.kPellCompanionMatrix`
with `Int.kPellCharPoly` (`Int.charpoly_kPellCompanionMatrix`), derive the Euler–Lagrange
partial-fraction sum (`Int.sum_pow_div_aeval_derivative_kPellCharPoly`), and prove the
unconditional integer-indexed and natural-indexed Binet power-sum formulas
(`Int.IsKPellSequence.eq_sum_kPellBinetCoeff_mul_zpow`,
`Int.IsKPellSequence.eq_kPellBinetSum_kPellBinetCoeff`).

## Main declarations

- `Int.kPellBinetCoeff`, `Int.kPellBinetCoeff_eq_alt`, `Int.kPellBinetCoeff_kPellRoot_pos`,
  `Int.kPellBinetCoeff_kPellRoot_lt`, `Int.kPellBinetCoeff_kPellRoot_gt`: field-polymorphic Binet
  rational function $f_k(x)$ and its enclosure $(0.276, 1/2)$ at $\alpha(k)$.
- `Int.kPellBinetError`, `Int.kPellBinetResidual`,
  `Int.IsKPellSequence.abs_sub_kPellBinetCoeff_mul_zpow_lt_half`: dominant Binet approximation
  error, convex-combination residual, and uniform $< 1/2$ error bound across $\mathbb{Z}$.
- `Int.sub_one_mul_aeval_derivative_kPellCharPoly`, `Int.aeval_derivative_kPellCharPoly_ne_zero`,
  `Int.nodup_roots_map_complex_kPellCharPoly`, `Int.separable_map_complex_kPellCharPoly`,
  `Int.exists_kPellRootEnumeration`: derivative identity at roots of $\Psi_k(X)$, simplicity and
  separability of complex roots, and injective root enumeration with $\alpha_0 = \alpha(k)$.
- `Int.map_kPellCharPoly_eq_nodal`, `Int.kPellCompanionMatrix_map_mulVec_geom`,
  `Int.charpoly_kPellCompanionMatrix`, `Int.aeval_derivative_kPellCharPoly_eq_prod_sub`,
  `Int.sum_pow_div_aeval_derivative_kPellCharPoly`,
  `Int.kPellBinetCoeff_eq_pow_div_aeval_derivative`: nodal factorization, companion eigenvector and
  characteristic polynomial identity, Euler–Lagrange partial fractions, and derivative formula for
  $f_k(z)$.
- `Int.kPellBinetSum`, `Int.kPellBinetSum_recurrence`,
  `Int.IsKPellSequence.eq_kPellBinetSum_of_initial`,
  `Int.IsKPellSequence.eq_sum_kPellBinetCoeff_mul_zpow`,
  `Int.IsKPellSequence.eq_kPellBinetSum_kPellBinetCoeff`: Binet power sums and unconditional Binet
  formulas for $n \ge 2 - k$ and $n \in \mathbb{N}$.

## References

* Bibhu Prasad Tripathy, Bijan Kumar Patel, *Common terms of generalized Pell and Narayana's
  cows sequences*, arXiv:2307.03919 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Int

section BinetErrorBound

open Finset Real

/-- The $k$-Pell Binet rational function
$f_k(x) = \frac{x - 1}{(k + 1)x^2 - 3kx + k - 1}$ over any field $F$. -/
noncomputable def kPellBinetCoeff {F : Type*} [Field F] (k : ℕ) (x : F) : F :=
  (x - 1) / (((k : F) + 1) * x ^ 2 - 3 * (k : F) * x + ((k : F) - 1))

/-- Definitional formula for `Int.kPellBinetCoeff`. -/
theorem kPellBinetCoeff_def {F : Type*} [Field F] (k : ℕ) (x : F) :
    kPellBinetCoeff k x =
      (x - 1) / (((k : F) + 1) * x ^ 2 - 3 * (k : F) * x + ((k : F) - 1)) :=
  rfl

/-- Alternative denominator grouping $f_k(x) = \frac{x - 1}{k(x^2 - 3x + 1) + x^2 - 1}$ for
`Int.kPellBinetCoeff` over any field $F$. -/
theorem kPellBinetCoeff_eq_alt {F : Type*} [Field F] (k : ℕ) (x : F) :
    kPellBinetCoeff k x = (x - 1) / ((k : F) * (x ^ 2 - 3 * x + 1) + x ^ 2 - 1) := by
  rw [kPellBinetCoeff_def]
  congr 1
  ring

private lemma kPellBinetDenom_gt_mul_sub_one {k : ℕ} (hk : 2 ≤ k) :
    kPellRoot k * (kPellRoot k - 1) <
      ((k : ℝ) + 1) * kPellRoot k ^ 2 - 3 * (k : ℝ) * kPellRoot k + ((k : ℝ) - 1) := by
  set α := kPellRoot k
  have hid : ((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1) =
      α * (α - 1) + α * (α - 2) - ((k : ℝ) - 1) * α ^ (1 - (k : ℤ)) := by
    rw [kPellRoot_zpow_one_sub_eq_quad hk]
    ring
  nlinarith [mul_kPellRoot_zpow_one_sub_le_sub_two hk, two_lt_kPellRoot hk]

private lemma kPellBinetDenom_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < ((k : ℝ) + 1) * kPellRoot k ^ 2 - 3 * (k : ℝ) * kPellRoot k + ((k : ℝ) - 1) := by
  linarith [mul_pos (kPellRoot_pos hk) (sub_pos.mpr (one_lt_kPellRoot hk)),
    kPellBinetDenom_gt_mul_sub_one hk]

/-- For $k \ge 2$, the Binet coefficient at the dominant root is strictly positive:
$0 < f_k(\alpha(k))$. -/
theorem kPellBinetCoeff_kPellRoot_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < kPellBinetCoeff k (kPellRoot k) := by
  rw [kPellBinetCoeff_def]
  exact div_pos (sub_pos.mpr (one_lt_kPellRoot hk)) (kPellBinetDenom_pos hk)

private lemma kPellBinetCoeff_mul_kPellRoot_lt_one {k : ℕ} (hk : 2 ≤ k) :
    kPellBinetCoeff k (kPellRoot k) * kPellRoot k < 1 := by
  rw [kPellBinetCoeff_def, div_mul_eq_mul_div, div_lt_one (kPellBinetDenom_pos hk)]
  linarith [kPellBinetDenom_gt_mul_sub_one hk]

/-- For $k \ge 2$, the Binet coefficient at the dominant root satisfies
$f_k(\alpha(k)) < 1 / 2$. -/
theorem kPellBinetCoeff_kPellRoot_lt {k : ℕ} (hk : 2 ≤ k) :
    kPellBinetCoeff k (kPellRoot k) < 1 / 2 := by
  nlinarith [kPellBinetCoeff_mul_kPellRoot_lt_one hk, kPellBinetCoeff_kPellRoot_pos hk,
    two_lt_kPellRoot hk]

/-- For $k \ge 2$, the Binet coefficient at the dominant root satisfies
$0.276 < f_k(\alpha(k))$. -/
theorem kPellBinetCoeff_kPellRoot_gt {k : ℕ} (hk : 2 ≤ k) :
    (0.276 : ℝ) < kPellBinetCoeff k (kPellRoot k) := by
  set α := kPellRoot k
  have hα1 : 1 < α := one_lt_kPellRoot hk
  have hden_pos : 0 < (k : ℝ) * (α ^ 2 - 3 * α + 1) + α ^ 2 - 1 := by
    have := kPellBinetDenom_pos hk
    linarith
  have hquad_neg : (k : ℝ) * (α ^ 2 - 3 * α + 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (kPellRoot_quad_neg hk)
  have hden_lt : (k : ℝ) * (α ^ 2 - 3 * α + 1) + α ^ 2 - 1 < (α - 1) * (α + 1) := by nlinarith
  have hlt_φ : α + 1 < (5 + Real.sqrt 5) / 2 := by
    have h := kPellRoot_lt_goldenRatio_sq hk
    rw [goldenRatio_sq_eq] at h
    linarith
  have hsqrt5 : Real.sqrt 5 < 2.2361 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2.2361)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  rw [kPellBinetCoeff_eq_alt, lt_div_iff₀ hden_pos]
  nlinarith

/-- Dominant Binet approximation error $E_n^{(k)}(P) = P_n - f_k(\alpha(k)) \alpha(k)^n$ for
$P : \mathbb{Z} \to \mathbb{Z}$ and $n \in \mathbb{Z}$. -/
noncomputable def kPellBinetError (k : ℕ) (P : ℤ → ℤ) (n : ℤ) : ℝ :=
  (P n : ℝ) - kPellBinetCoeff k (kPellRoot k) * kPellRoot k ^ n

/-- Definitional function-level formula for `Int.kPellBinetError`. -/
theorem kPellBinetError_def (k : ℕ) (P : ℤ → ℤ) :
    kPellBinetError k P =
      fun n : ℤ ↦ (P n : ℝ) - kPellBinetCoeff k (kPellRoot k) * kPellRoot k ^ n :=
  rfl

/-- Evaluation formula for `Int.kPellBinetError` at $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem kPellBinetError_apply (k : ℕ) (P : ℤ → ℤ) (n : ℤ) :
    kPellBinetError k P n = (P n : ℝ) - kPellBinetCoeff k (kPellRoot k) * kPellRoot k ^ n :=
  rfl

/-- Convex-combination residual
$R_n^{(k)}(P) = E_n^{(k)}(P) - (3 - \alpha(k)) E_{n-1}^{(k)}(P) -
\sum_{j=2}^k \alpha(k)^{j - 1 - k} E_{n - j}^{(k)}(P)$ for $P : \mathbb{Z} \to \mathbb{Z}$ and
$n \in \mathbb{Z}$. -/
noncomputable def kPellBinetResidual (k : ℕ) (P : ℤ → ℤ) (n : ℤ) : ℝ :=
  kPellBinetError k P n - (3 - kPellRoot k) * kPellBinetError k P (n - 1) -
    ∑ j ∈ Icc 2 k, kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (n - (j : ℤ))

/-- Definitional function-level formula for `Int.kPellBinetResidual`. -/
theorem kPellBinetResidual_def (k : ℕ) (P : ℤ → ℤ) :
    kPellBinetResidual k P =
      fun n : ℤ ↦
        kPellBinetError k P n - (3 - kPellRoot k) * kPellBinetError k P (n - 1) -
          ∑ j ∈ Icc 2 k,
            kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (n - (j : ℤ)) :=
  rfl

/-- Evaluation formula for `Int.kPellBinetResidual` at $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem kPellBinetResidual_apply (k : ℕ) (P : ℤ → ℤ) (n : ℤ) :
    kPellBinetResidual k P n =
      kPellBinetError k P n - (3 - kPellRoot k) * kPellBinetError k P (n - 1) -
        ∑ j ∈ Icc 2 k,
          kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (n - (j : ℤ)) :=
  rfl

private lemma kPellRoot_zpow_add_one {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kPellRoot k ^ (n + 1) =
      3 * kPellRoot k ^ n - kPellRoot k ^ (n - 1) - kPellRoot k ^ (n - (k : ℤ)) := by
  set α := kPellRoot k
  have hαne : α ≠ 0 := (kPellRoot_pos hk).ne'
  have hquad := kPellRoot_zpow_one_sub_eq_quad hk
  have hn1 : α ^ (n + 1) = α ^ (n - 1) * α ^ 2 := by
    rw [← zpow_natCast α 2, ← zpow_add₀ hαne, show n - 1 + (2 : ℕ) = n + 1 by ring]
  have hn0 : α ^ n = α ^ (n - 1) * α := by
    rw [← zpow_add_one₀ hαne, sub_add_cancel]
  have hnk : α ^ (n - (k : ℤ)) = α ^ (n - 1) * α ^ (1 - (k : ℤ)) := by
    rw [← zpow_add₀ hαne, show n - 1 + (1 - (k : ℤ)) = n - (k : ℤ) by ring]
  rw [hn1, hn0, hnk, hquad]
  ring

private lemma IsKPellSequence.kPellBinetError_add_one {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    kPellBinetError k P (n + 1) =
      3 * kPellBinetError k P n - kPellBinetError k P (n - 1) -
        kPellBinetError k P (n - (k : ℤ)) := by
  simp only [kPellBinetError_apply, hP.apply_add_one hk hn, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, kPellRoot_zpow_add_one hk n]
  ring

private lemma IsKPellSequence.kPellBinetResidual_two {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) :
    kPellBinetResidual k P 2 = 0 := by
  set α := kPellRoot k
  have hαne : α ≠ 0 := (kPellRoot_pos hk).ne'
  have hsum : (∑ j ∈ Icc 2 k, α ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (2 - (j : ℤ))) =
      ((k : ℝ) - 1) * (kPellBinetCoeff k α * (α ^ 2 - 3 * α + 1)) := by
    have hconst : ∀ j ∈ Icc 2 k,
        α ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (2 - (j : ℤ)) =
          kPellBinetCoeff k α * (α ^ 2 - 3 * α + 1) := by
      intro j hj
      have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
      rw [kPellBinetError_apply, hP.eq_zero_of_nonpos (by omega), Int.cast_zero, zero_sub,
        mul_neg, mul_left_comm, ← zpow_add₀ hαne,
        show (j : ℤ) - 1 - (k : ℤ) + (2 - (j : ℤ)) = 1 - (k : ℤ) by ring,
        kPellRoot_zpow_one_sub_eq_quad hk, mul_neg, neg_neg]
    rw [sum_congr rfl hconst, sum_const, Nat.card_Icc, show k + 1 - 2 = k - 1 by omega,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hE2 : kPellBinetError k P 2 = 2 - kPellBinetCoeff k α * α ^ 2 := by
    simp [hP.apply_two, α]
  have hE1 : kPellBinetError k P 1 = 1 - kPellBinetCoeff k α * α := by
    simp [hP.apply_one, α]
  have hf : kPellBinetCoeff k α * (((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)) =
      α - 1 := by
    rw [kPellBinetCoeff_def]
    exact div_mul_cancel₀ (α - 1) (kPellBinetDenom_pos hk).ne'
  rw [kPellBinetResidual_apply, show (2 : ℤ) - 1 = 1 by ring, hE2, hE1, hsum]
  linear_combination -hf

private lemma IsKPellSequence.kPellBinetResidual_add_one {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    kPellBinetResidual k P (n + 1) = kPellRoot k * kPellBinetResidual k P n := by
  let α := kPellRoot k
  have hαne : α ≠ 0 := (kPellRoot_pos hk).ne'
  have hsum1 : (∑ j ∈ Icc 2 k,
      kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (n + 1 - (j : ℤ))) =
      α ^ (1 - (k : ℤ)) * kPellBinetError k P (n - 1) +
        ∑ m ∈ Icc 2 (k - 1), α ^ ((m : ℤ) - (k : ℤ)) * kPellBinetError k P (n - (m : ℤ)) := by
    rw [Finset.sum_Icc_two_eq_add_shift hk]
    congr 1
    · congr 2
      omega
    · refine sum_congr rfl fun m _ ↦ ?_
      congr 1 <;> (congr 1; omega)
  have hsum2 : α * (∑ j ∈ Icc 2 k,
      kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (n - (j : ℤ))) =
      (∑ m ∈ Icc 2 (k - 1), α ^ ((m : ℤ) - (k : ℤ)) * kPellBinetError k P (n - (m : ℤ))) +
        kPellBinetError k P (n - (k : ℤ)) := by
    have hk1 : k - 1 + 1 = k := by omega
    rw [mul_sum, show Icc 2 k = Icc 2 (k - 1 + 1) by rw [hk1],
      Finset.sum_Icc_succ_top (by omega), hk1]
    congr 1
    · refine sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← zpow_one_add₀ hαne]
      congr 2
      ring
    · rw [← mul_assoc, ← zpow_one_add₀ hαne, show 1 + ((k : ℤ) - 1 - (k : ℤ)) = 0 by ring,
        zpow_zero, one_mul]
  have hquad := kPellRoot_zpow_one_sub_eq_quad hk
  have hrec := hP.kPellBinetError_add_one hk hn
  simp only [kPellBinetResidual_apply, show n + 1 - 1 = n by ring, hsum1, hrec]
  dsimp only [α] at hsum1 hsum2
  linear_combination hsum2 - kPellBinetError k P (n - 1) * hquad

private lemma IsKPellSequence.kPellBinetResidual_eq_zero {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    kPellBinetResidual k P n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
  clear hn
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    exact hP.kPellBinetResidual_two hk
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, show (m : ℤ) + 1 + 2 = ((m : ℤ) + 2) + 1 by ring,
      hP.kPellBinetResidual_add_one hk (by omega), ih, mul_zero]

private lemma IsKPellSequence.kPellBinetError_eq_convex_comb {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    kPellBinetError k P n =
      (3 - kPellRoot k) * kPellBinetError k P (n - 1) +
        ∑ j ∈ Icc 2 k,
          kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P (n - (j : ℤ)) := by
  have h := hP.kPellBinetResidual_eq_zero hk hn
  rw [kPellBinetResidual_apply] at h
  linarith

private lemma sum_kPellRoot_zpow_sub_one_sub_eq {k : ℕ} (hk : 2 ≤ k) :
    (∑ j ∈ Icc 2 k, kPellRoot k ^ ((j : ℤ) - 1 - (k : ℤ))) = kPellRoot k - 2 := by
  rw [← sum_kPellRoot_zpow_neg_eq_sub_two hk]
  refine sum_bij (fun j _ ↦ k + 2 - j)
    (fun j hj ↦ by simp only [mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by simp only [mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ by
      simp only [mem_Icc] at hi
      exact ⟨k + 2 - i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by simp only [mem_Icc] at hj; congr 1; omega)

private lemma IsKPellSequence.abs_kPellBinetError_lt_half_of_nonpos {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {m : ℤ} (hm : m ≤ 0) :
    |kPellBinetError k P m| < 1 / 2 := by
  rw [kPellBinetError_apply, hP.eq_zero_of_nonpos hm, Int.cast_zero, zero_sub, abs_neg,
    abs_of_pos (mul_pos (kPellBinetCoeff_kPellRoot_pos hk) (zpow_pos (kPellRoot_pos hk) m))]
  nlinarith [kPellBinetCoeff_kPellRoot_pos hk, kPellBinetCoeff_kPellRoot_lt hk,
    zpow_le_one_of_nonpos₀ (one_lt_kPellRoot hk).le hm]

private lemma IsKPellSequence.abs_kPellBinetError_one_lt_half {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) :
    |kPellBinetError k P 1| < 1 / 2 := by
  set α := kPellRoot k
  rw [kPellBinetError_apply, hP.apply_one, Int.cast_one, zpow_one]
  have hlt1 : kPellBinetCoeff k α * α < 1 := kPellBinetCoeff_mul_kPellRoot_lt_one hk
  have hgt_half : 1 / 2 < kPellBinetCoeff k α * α := by
    nlinarith [kPellBinetCoeff_kPellRoot_gt hk, two_lt_kPellRoot hk]
  rw [abs_lt]
  constructor <;> linarith

/-- Uniform dominant Binet approximation bound: for $k \ge 2$, any $k$-generalized Pell sequence
$P : \mathbb{Z} \to \mathbb{Z}$, and any $n \in \mathbb{Z}$,
$|P_n - f_k(\alpha(k)) \alpha(k)^n| < 1 / 2$. -/
theorem IsKPellSequence.abs_sub_kPellBinetCoeff_mul_zpow_lt_half {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) (n : ℤ) :
    |(P n : ℝ) - kPellBinetCoeff k (kPellRoot k) * kPellRoot k ^ n| < 1 / 2 := by
  rw [← kPellBinetError_apply]
  set α := kPellRoot k
  have hαpos : 0 < α := kPellRoot_pos hk
  by_cases hn : n ≤ 0
  · exact hP.abs_kPellBinetError_lt_half_of_nonpos hk hn
  · push Not at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    clear hn
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact hP.abs_kPellBinetError_lt_half_of_nonpos hk le_rfl
      · by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.cast_one]
          exact hP.abs_kPellBinetError_one_lt_half hk
        · rw [hP.kPellBinetError_eq_convex_comb hk (by omega : 2 ≤ (m : ℤ))]
          have h3α : 0 < 3 - α := by linarith [kPellRoot_lt_three hk]
          have hprev : |kPellBinetError k P ((m : ℤ) - 1)| < 1 / 2 := by
            simpa only [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] using ih (m - 1) (by omega)
          have hsum_lt : (∑ j ∈ Icc 2 k,
              α ^ ((j : ℤ) - 1 - (k : ℤ)) * |kPellBinetError k P ((m : ℤ) - (j : ℤ))|) <
              (α - 2) * (1 / 2) := by
            rw [← sum_kPellRoot_zpow_sub_one_sub_eq hk, sum_mul]
            refine sum_lt_sum_of_nonempty (nonempty_Icc.mpr hk) fun j hj ↦ ?_
            have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
            refine mul_lt_mul_of_pos_left ?_ (zpow_pos hαpos _)
            by_cases hmj : (m : ℤ) - (j : ℤ) ≤ 0
            · exact hP.abs_kPellBinetError_lt_half_of_nonpos hk hmj
            · simpa only [show ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by omega] using
                ih (m - j) (by omega)
          have habs1 : |(3 - α) * kPellBinetError k P ((m : ℤ) - 1)| =
              (3 - α) * |kPellBinetError k P ((m : ℤ) - 1)| := by
            rw [abs_mul, abs_of_pos h3α]
          have habs2 : |∑ j ∈ Icc 2 k,
              α ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P ((m : ℤ) - (j : ℤ))| ≤
              ∑ j ∈ Icc 2 k,
                α ^ ((j : ℤ) - 1 - (k : ℤ)) * |kPellBinetError k P ((m : ℤ) - (j : ℤ))| :=
            (abs_sum_le_sum_abs _ _).trans_eq <| sum_congr rfl fun _ _ ↦ by
              rw [abs_mul, abs_of_pos (zpow_pos hαpos _)]
          have htri := abs_add_le ((3 - α) * kPellBinetError k P ((m : ℤ) - 1))
            (∑ j ∈ Icc 2 k,
              α ^ ((j : ℤ) - 1 - (k : ℤ)) * kPellBinetError k P ((m : ℤ) - (j : ℤ)))
          nlinarith

end BinetErrorBound

section ExactBinetAndCharpoly

open Polynomial Finset
open scoped Matrix

/-- For $k \ge 2$ and any root $z$ of $\Psi_k(X)$ in a commutative ring $R$,
$(z - 1)\Psi_k'(z) = z^{k-2}((k + 1)z^2 - 3kz + (k - 1))$. -/
theorem sub_one_mul_aeval_derivative_kPellCharPoly {k : ℕ} (hk : 2 ≤ k)
    {R : Type*} [CommRing R] {z : R} (hz : aeval z (kPellCharPoly k) = 0) :
    (z - 1) * aeval z (derivative (kPellCharPoly k)) =
      z ^ (k - 2) * (((k : R) + 1) * z ^ 2 - 3 * (k : R) * z + ((k : R) - 1)) := by
  have h1 := congr_arg (aeval z) (derivative_sub_one_mul_kPellCharPoly hk)
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul,
    map_add, hz, zero_add, map_mul] at h1
  simpa only [map_mul, map_sub, map_add, map_pow, aeval_X, map_natCast, map_one, map_ofNat] using h1

/-- Every complex root $z \in \mathbb{C}$ of $\Psi_k(X)$ ($k \ge 2$) is simple:
$\Psi_k'(z) \ne 0$. -/
theorem aeval_derivative_kPellCharPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kPellCharPoly k) = 0) :
    aeval z (derivative (kPellCharPoly k)) ≠ 0 := by
  intro hderiv
  have hzne : z ≠ 0 := ne_zero_of_aeval_kPellCharPoly_eq_zero hk hz
  have hrel := sub_one_mul_aeval_derivative_kPellCharPoly hk hz
  rw [hderiv, mul_zero] at hrel
  have hquad : ((k : ℂ) + 1) * z ^ 2 - 3 * (k : ℂ) * z + ((k : ℂ) - 1) = 0 :=
    (mul_eq_zero.mp hrel.symm).resolve_left (pow_ne_zero (k - 2) hzne)
  have hre := congr_arg Complex.re hquad
  have him := congr_arg Complex.im hquad
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, add_zero, sub_zero, Complex.zero_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.zero_im] at hre him
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have him_fac : z.im * (2 * ((k : ℝ) + 1) * z.re - 3 * (k : ℝ)) = 0 := by linarith
  have hzim0 : z.im = 0 := by
    rcases mul_eq_zero.mp him_fac with h0 | hlin
    · exact h0
    · exfalso
      have hdisc : 4 * ((k : ℝ) + 1) ^ 2 * z.im ^ 2 = -(5 * (k : ℝ) ^ 2 + 4) := by
        linear_combination
          -4 * ((k : ℝ) + 1) * hre + (2 * ((k : ℝ) + 1) * z.re - 3 * (k : ℝ)) * hlin
      have hnonneg : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * z.im ^ 2 := by positivity
      have hpos_disc : 0 < 5 * (k : ℝ) ^ 2 + 4 := by positivity
      linarith
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim0
  have hz_re_quad : ((k : ℝ) + 1) * z.re ^ 2 - 3 * (k : ℝ) * z.re + ((k : ℝ) - 1) = 0 := by
    rw [hzim0] at hre
    linarith
  have hz_re_pos : 0 < z.re := by
    by_contra! hle
    have h1 : 0 ≤ ((k : ℝ) + 1) * z.re ^ 2 := by positivity
    have h2 : 0 ≤ -3 * (k : ℝ) * z.re := by nlinarith
    linarith
  have hz_re_root : aeval z.re (kPellCharPoly k) = 0 := by
    have hcast : ((aeval z.re (kPellCharPoly k) : ℝ) : ℂ) = aeval z (kPellCharPoly k) := by
      rw [hz_eq, aeval_kPellCharPoly_eq (by omega), aeval_kPellCharPoly_eq (by omega)]
      push_cast
      rfl
    rw [hz] at hcast
    exact Complex.ofReal_eq_zero.mp hcast
  have hz_re_eq : z.re = kPellRoot k := kPellRoot_unique hk hz_re_pos hz_re_root
  rw [hz_re_eq] at hz_re_quad
  linarith [kPellBinetDenom_pos hk]

/-- For $k \ge 2$, the complex roots of $\Psi_k(X)$ have no repeated elements (`Multiset.Nodup`). -/
theorem nodup_roots_map_complex_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kPellCharPoly k).map (algebraMap ℤ ℂ)).roots.Nodup := by
  set pC := (kPellCharPoly k).map (algebraMap ℤ ℂ)
  have hpC_monic : pC.Monic := (monic_kPellCharPoly k).map (algebraMap ℤ ℂ)
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra! hgt
  rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hpC_monic.ne_zero] at hgt
  have hz_root : aeval z (kPellCharPoly k) = 0 := by
    have h := hgt.1
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at h
  have hz_deriv : aeval z (derivative (kPellCharPoly k)) = 0 := by
    have h := hgt.2
    rwa [Polynomial.IsRoot.def, Polynomial.derivative_map, Polynomial.eval_map_algebraMap] at h
  exact aeval_derivative_kPellCharPoly_ne_zero hk hz_root hz_deriv

/-- For $k \ge 2$, the mapped polynomial $\Psi_k(X) \in \mathbb{C}[X]$ is separable. -/
theorem separable_map_complex_kPellCharPoly {k : ℕ} (hk : 2 ≤ k) :
    Separable ((kPellCharPoly k).map (algebraMap ℤ ℂ)) := by
  set pC := (kPellCharPoly k).map (algebraMap ℤ ℂ)
  have hpC_monic : pC.Monic := (monic_kPellCharPoly k).map (algebraMap ℤ ℂ)
  exact (Polynomial.nodup_roots_iff_of_splits hpC_monic.ne_zero (IsAlgClosed.splits pC)).mp
    (nodup_roots_map_complex_kPellCharPoly hk)

/-- For every $k \ge 2$, there exists an injective enumeration $\alpha : \mathrm{Fin}\,k \to
\mathbb{C}$ of the $k$ complex roots of $\Psi_k(X)$ with $\alpha_0 = \alpha(k)$. -/
theorem exists_kPellRootEnumeration {k : ℕ} (hk : 2 ≤ k) :
    ∃ α : Fin k → ℂ, Function.Injective α ∧
      (∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) ∧
      α ⟨0, by omega⟩ = (kPellRoot k : ℂ) := by
  set pC := (kPellCharPoly k).map (algebraMap ℤ ℂ)
  have hpC_monic : pC.Monic := (monic_kPellCharPoly k).map (algebraMap ℤ ℂ)
  have hnodup : pC.roots.Nodup := nodup_roots_map_complex_kPellCharPoly hk
  have hcard : pC.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← (IsAlgClosed.splits pC).natDegree_eq_card_roots,
      (monic_kPellCharPoly k).natDegree_map, natDegree_kPellCharPoly k]
  let e₀ : pC.roots.toFinset ≃ Fin k := pC.roots.toFinset.equivFinOfCardEq hcard
  have hα_mem : (kPellRoot k : ℂ) ∈ pC.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpC_monic.ne_zero, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    have hcast : aeval (kPellRoot k : ℂ) (kPellCharPoly k) =
        ((aeval (kPellRoot k) (kPellCharPoly k) : ℝ) : ℂ) := by
      rw [aeval_kPellCharPoly_eq (by omega), aeval_kPellCharPoly_eq (by omega)]
      push_cast
      rfl
    rw [hcast, aeval_kPellRoot hk, Complex.ofReal_zero]
  let j₀ : Fin k := e₀ ⟨(kPellRoot k : ℂ), hα_mem⟩
  let e : Fin k ≃ pC.roots.toFinset := (Equiv.swap ⟨0, by omega⟩ j₀).trans e₀.symm
  refine ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective, fun i ↦ ?_, ?_⟩
  · have hmem := (e i).property
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots hpC_monic.ne_zero, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap] at hmem
  · dsimp [e, j₀]
    rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]

/-- For any injective enumeration $\alpha : \mathrm{Fin}\,k \to F$ of roots of $\Psi_k(X)$ in a
field $F$, the mapped polynomial $\Psi_k(X) \in F[X]$ equals the Lagrange nodal polynomial
$\prod_{i=0}^{k-1} (X - \alpha_i)$. -/
theorem map_kPellCharPoly_eq_nodal {k : ℕ} {F : Type*} [Field F]
    {α : Fin k → F} (hinj : Function.Injective α)
    (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) :
    (kPellCharPoly k).map (algebraMap ℤ F) = Lagrange.nodal Finset.univ α := by
  set pF := (kPellCharPoly k).map (algebraMap ℤ F)
  have hpF_monic : pF.Monic := (monic_kPellCharPoly k).map (algebraMap ℤ F)
  have hpF_deg : pF.natDegree = k := by
    rw [(monic_kPellCharPoly k).natDegree_map, natDegree_kPellCharPoly k]
  have hpF_degree : pF.degree = (k : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hpF_monic.ne_zero, hpF_deg]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hinj.injOn
    (by simp [hpF_degree]) (by simp [hpF_degree])
    (by rw [hpF_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]) fun i hi ↦ ?_
  rw [Lagrange.eval_nodal_at_node hi, Polynomial.eval_map_algebraMap, hroot i]

/-- For $k \ge 2$ and any root $z$ of $\Psi_k(X)$ in a commutative ring $R$, the geometric vector
$(z^{k-1}, z^{k-2}, \dots, 1)^\top$ is an eigenvector of $M_k$ over $R$ with eigenvalue $z$. -/
theorem kPellCompanionMatrix_map_mulVec_geom {k : ℕ} (hk : 2 ≤ k) {R : Type*} [CommRing R]
    {z : R} (hz : aeval z (kPellCharPoly k) = 0) :
    ((kPellCompanionMatrix k).map (algebraMap ℤ R)) *ᵥ (fun j : Fin k ↦ z ^ (k - 1 - j.val)) =
      z • (fun j : Fin k ↦ z ^ (k - 1 - j.val)) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · simp only [Matrix.map_apply, kPellCompanionMatrix_apply, hi, ↓reduceIte]
    let j0 : Fin k := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    have hj0 : (algebraMap ℤ R (if j0.val = 0 then (2 : ℤ) else 1)) * z ^ (k - 1 - j0.val) =
        2 * z ^ (k - 1) := by simp [j0]
    have hrest : (∑ j ∈ Finset.univ.erase j0,
        (algebraMap ℤ R (if j.val = 0 then (2 : ℤ) else 1)) * z ^ (k - 1 - j.val)) =
        ∑ m ∈ range (k - 1), z ^ m := by
      refine sum_bij (fun j _ ↦ k - 1 - j.val)
        (fun j hj ↦ by
          have : j.val ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
          exact mem_range.mpr (by omega))
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by
          have : j₁.val ≠ 0 := fun h ↦ (mem_erase.mp hj₁).1 (Fin.ext h)
          have : j₂.val ≠ 0 := fun h ↦ (mem_erase.mp hj₂).1 (Fin.ext h)
          exact Fin.ext (by omega))
        (fun m hm ↦ by
          have := mem_range.mp hm
          refine ⟨⟨k - 1 - m, by omega⟩, mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, by dsimp; omega⟩
          have hval := congr_arg Fin.val h
          dsimp [j0] at hval
          omega)
        (fun j hj ↦ by
          have hjne : j.val ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
          simp [hjne])
    have hz_eq : z ^ k = 2 * z ^ (k - 1) + ∑ m ∈ range (k - 1), z ^ m := by
      have h := hz
      rw [aeval_kPellCharPoly_eq (by omega)] at h
      linear_combination h
    rw [hj0, hrest, Nat.sub_zero, ← pow_succ', show k - 1 + 1 = k by omega, hz_eq]
  · simp only [Matrix.map_apply, kPellCompanionMatrix_apply, hi, ↓reduceIte]
    let j1 : Fin k := ⟨i.val - 1, by omega⟩
    rw [Fintype.sum_eq_single j1 (fun j hj ↦ by
      simp [show j.val + 1 ≠ i.val from fun h ↦ hj (Fin.ext (by dsimp [j1]; omega))])]
    simp only [show j1.val + 1 = i.val by dsimp [j1]; omega, ↓reduceIte, map_one, one_mul]
    dsimp [j1]
    rw [← pow_succ', show k - 1 - i.val + 1 = k - 1 - (i.val - 1) by omega]

/-- For $k \ge 2$, the characteristic polynomial (`Matrix.charpoly`) of the companion matrix $M_k$
(`Int.kPellCompanionMatrix`) equals $\Psi_k(X)$ (`Int.kPellCharPoly`). -/
theorem charpoly_kPellCompanionMatrix {k : ℕ} (hk : 2 ≤ k) :
    (kPellCompanionMatrix k).charpoly = kPellCharPoly k := by
  obtain ⟨α, hinj, hroot, -⟩ := exists_kPellRootEnumeration hk
  apply Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
  rw [← Matrix.charpoly_map, map_kPellCharPoly_eq_nodal hinj hroot]
  set qC := ((kPellCompanionMatrix k).map (algebraMap ℤ ℂ)).charpoly
  have hqC_monic : qC.Monic := Matrix.charpoly_monic _
  have hqC_deg : qC.degree = (k : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hqC_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hinj.injOn
    (by simp [hqC_deg]) (by simp [hqC_deg])
    (by rw [hqC_monic.leadingCoeff, Lagrange.nodal_monic.leadingCoeff]) fun idx hidx ↦ ?_
  rw [Lagrange.eval_nodal_at_node hidx, Matrix.eval_charpoly]
  let v : Fin k → ℂ := fun j ↦ (α idx) ^ (k - 1 - j.val)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hlast := congr_fun h0 ⟨k - 1, by omega⟩
    simp [v] at hlast
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, kPellCompanionMatrix_map_mulVec_geom hk (hroot idx)]
  simp [v]

/-- For any injective enumeration $\alpha : \mathrm{Fin}\,k \to F$ of roots of $\Psi_k(X)$ in a
field $F$, the derivative at $\alpha_i$ satisfies
$\Psi_k'(\alpha_i) = \prod_{j \ne i} (\alpha_i - \alpha_j)$. -/
theorem aeval_derivative_kPellCharPoly_eq_prod_sub {k : ℕ} {F : Type*} [Field F]
    {α : Fin k → F} (hinj : Function.Injective α)
    (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) (i : Fin k) :
    aeval (α i) (derivative (kPellCharPoly k)) =
      ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  have hnodal := map_kPellCharPoly_eq_nodal hinj hroot
  have h1 : aeval (α i) (derivative (kPellCharPoly k)) =
      Polynomial.eval (α i) (derivative ((kPellCharPoly k).map (algebraMap ℤ F))) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
  rw [h1, hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i),
    Lagrange.eval_nodal]

/-- Euler–Lagrange partial-fraction sum for the roots of $\Psi_k(X)$: for any injective enumeration
$\alpha : \mathrm{Fin}\,k \to F$ of roots of $\Psi_k(X)$ in a field $F$ and any $d < k$,
$\sum_{i=0}^{k-1} \frac{\alpha_i^d}{\Psi_k'(\alpha_i)} = \delta_{d, k-1}$. -/
theorem sum_pow_div_aeval_derivative_kPellCharPoly {k : ℕ} {F : Type*} [Field F]
    {α : Fin k → F} (hinj : Function.Injective α)
    (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) {d : ℕ} (hd : d < k) :
    (∑ i : Fin k, (α i) ^ d / aeval (α i) (derivative (kPellCharPoly k))) =
      if d = k - 1 then 1 else 0 := by
  have hdeg : ((X : F[X]) ^ d).degree < (#(Finset.univ : Finset (Fin k)) : WithBot ℕ) := by
    simp [hd]
  have hlag := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin k))) (v := α)
    hinj.injOn hdeg
  simp only [Finset.card_univ, Fintype.card_fin, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_X_pow] at hlag
  have hsum : (∑ i : Fin k, (α i) ^ d / aeval (α i) (derivative (kPellCharPoly k))) =
      ∑ i : Fin k, (α i) ^ d / ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_derivative_kPellCharPoly_eq_prod_sub hinj hroot i]
  rw [hsum, ← hlag]
  by_cases hdk : d = k - 1
  · subst hdk
    simp
  · have hkd : ¬(k - 1 = d) := Ne.symm hdk
    simp [hdk, hkd]

/-- For $k \ge 2$ and any complex root $z \in \mathbb{C}$ of $\Psi_k(X)$, the Binet coefficient
satisfies $f_k(z) = z^{k-2} / \Psi_k'(z)$. -/
theorem kPellBinetCoeff_eq_pow_div_aeval_derivative {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kPellCharPoly k) = 0) :
    kPellBinetCoeff k z = z ^ (k - 2) / aeval z (derivative (kPellCharPoly k)) := by
  have hrel := sub_one_mul_aeval_derivative_kPellCharPoly hk hz
  have hz1 : z - 1 ≠ 0 := by
    intro hsub
    have h1 : z = 1 := sub_eq_zero.mp hsub
    subst h1
    have heval1 := aeval_one_kPellCharPoly hk
    have hz_real : aeval (1 : ℝ) (kPellCharPoly k) = 0 := by
      have h := congr_arg Complex.re hz
      simpa [aeval_kPellCharPoly_eq (by omega : 1 ≤ k), map_sum] using h
    rw [heval1] at hz_real
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    linarith
  have hderiv_ne : aeval z (derivative (kPellCharPoly k)) ≠ 0 :=
    aeval_derivative_kPellCharPoly_ne_zero hk hz
  have hden_ne : ((k : ℂ) + 1) * z ^ 2 - 3 * (k : ℂ) * z + ((k : ℂ) - 1) ≠ 0 := by
    intro hden0
    rw [hden0, mul_zero] at hrel
    exact mul_ne_zero hz1 hderiv_ne hrel
  rw [kPellBinetCoeff_def, div_eq_div_iff hden_ne hderiv_ne, hrel, mul_comm]

/-- The Binet power sum $B_k(c, \alpha; n) = \sum_{i=0}^{k-1} c_i \alpha_i^n$ associated to
coefficients $c : \mathrm{Fin}\,k \to R$ and roots $\alpha : \mathrm{Fin}\,k \to R$ in a
commutative ring $R$ at $n \in \mathbb{N}$. -/
def kPellBinetSum (k : ℕ) {R : Type*} [CommRing R] (c α : Fin k → R) (n : ℕ) : R :=
  ∑ i : Fin k, c i * (α i) ^ n

/-- Definitional function-level formula for `Int.kPellBinetSum`. -/
theorem kPellBinetSum_def (k : ℕ) {R : Type*} [CommRing R] (c α : Fin k → R) :
    kPellBinetSum k c α = fun n : ℕ ↦ ∑ i : Fin k, c i * (α i) ^ n :=
  rfl

/-- Evaluation formula for `Int.kPellBinetSum` at $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem kPellBinetSum_apply (k : ℕ) {R : Type*} [CommRing R] (c α : Fin k → R) (n : ℕ) :
    kPellBinetSum k c α n = ∑ i : Fin k, c i * (α i) ^ n :=
  rfl

/-- For $k \ge 2$ and any tuple $\alpha : \mathrm{Fin}\,k \to R$ of roots of $\Psi_k(X)$ in a
commutative ring $R$, the Binet power sum $B_k(c, \alpha; n)$ (`Int.kPellBinetSum`) satisfies the
$k$-generalized Pell recurrence for all $n \in \mathbb{N}$. -/
theorem kPellBinetSum_recurrence {k : ℕ} (hk : 2 ≤ k) {R : Type*} [CommRing R]
    (c : Fin k → R) {α : Fin k → R}
    (hα : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) (n : ℕ) :
    kPellBinetSum k c α (n + k) =
      2 * kPellBinetSum k c α (n + k - 1) +
        ∑ j ∈ Icc 2 k, kPellBinetSum k c α (n + k - j) := by
  simp only [kPellBinetSum_apply]
  rw [mul_sum, sum_comm (s := Icc 2 k), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hpow : (α i) ^ k = 2 * (α i) ^ (k - 1) + ∑ j ∈ range (k - 1), (α i) ^ j := by
    have h := hα i
    rw [aeval_kPellCharPoly_eq (by omega)] at h
    linear_combination h
  rw [pow_add (α i) n k, ← mul_assoc, hpow, mul_add, mul_sum]
  congr 1
  · rw [show n + k - 1 = n + (k - 1) by omega, pow_add]
    ring
  · refine sum_bij (fun m _ ↦ k - m)
      (fun m hm ↦ by simp only [mem_range] at hm; simp only [mem_Icc]; omega)
      (fun m₁ hm₁ m₂ hm₂ _ ↦ by simp only [mem_range] at hm₁ hm₂; omega)
      (fun j hj ↦ ⟨k - j, mem_range.mpr (by simp only [mem_Icc] at hj; omega),
        by simp only [mem_Icc] at hj; omega⟩)
      (fun m hm ↦ by
        simp only [mem_range] at hm
        rw [show n + k - (k - m) = n + m by omega, pow_add, mul_assoc])

/-- If a $k$-generalized Pell sequence $P$ ($k \ge 2$) agrees with a Binet power sum
$B_k(c, \alpha; m)$ (`Int.kPellBinetSum`) on the initial indices $0 \le m < k$, then $(P_n : R)$
equals $B_k(c, \alpha; n)$ for all $n \in \mathbb{N}$. -/
theorem IsKPellSequence.eq_kPellBinetSum_of_initial {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {R : Type*} [CommRing R]
    (c : Fin k → R) {α : Fin k → R}
    (hα : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0)
    (hinit : ∀ m < k, (P m : R) = kPellBinetSum k c α m) (n : ℕ) :
    (P n : R) = kPellBinetSum k c α n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · exact hinit n hnk
    · push Not at hnk
      have hrec := kPellBinetSum_recurrence hk c hα (n - k)
      rw [Nat.sub_add_cancel hnk] at hrec
      rw [hP.apply_of_two_le (by omega : 2 ≤ (n : ℤ)), Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_sum, hrec]
      congr 1
      · congr 1
        simpa only [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] using ih (n - 1) (by omega)
      · refine sum_congr rfl fun j hj ↦ ?_
        have := mem_Icc.mp hj
        simpa only [show ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) by omega] using ih (n - j) (by omega)

private lemma sum_kPellBinetCoeff_mul_zpow_eq_sum_pow_div_derivative {k : ℕ} (hk : 2 ≤ k)
    {α : Fin k → ℂ} (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) (m : ℤ) :
    (∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ m) =
      ∑ i : Fin k, (α i) ^ (m + (k : ℤ) - 2) / aeval (α i) (derivative (kPellCharPoly k)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzne : α i ≠ 0 := ne_zero_of_aeval_kPellCharPoly_eq_zero hk (hroot i)
  rw [kPellBinetCoeff_eq_pow_div_aeval_derivative hk (hroot i), div_mul_eq_mul_div,
    ← zpow_natCast (α i) (k - 2), ← zpow_add₀ hzne]
  congr 2
  omega

private lemma sum_kPellBinetCoeff_mul_zpow_eq_zero_of_nonpos {k : ℕ} (hk : 2 ≤ k) {α : Fin k → ℂ}
    (hinj : Function.Injective α) (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0)
    {m : ℤ} (hm1 : 2 - (k : ℤ) ≤ m) (hm2 : m ≤ 0) :
    (∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ m) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m + (k : ℤ) - 2 = d := ⟨(m + (k : ℤ) - 2).toNat, by omega⟩
  rw [sum_kPellBinetCoeff_mul_zpow_eq_sum_pow_div_derivative hk hroot m]
  simp_rw [hd, zpow_natCast]
  rw [sum_pow_div_aeval_derivative_kPellCharPoly hinj hroot (by omega),
    ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma sum_kPellBinetCoeff_mul_zpow_one {k : ℕ} (hk : 2 ≤ k) {α : Fin k → ℂ}
    (hinj : Function.Injective α) (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0) :
    (∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ (1 : ℤ)) = 1 := by
  have hd : (1 : ℤ) + (k : ℤ) - 2 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [sum_kPellBinetCoeff_mul_zpow_eq_sum_pow_div_derivative hk hroot 1]
  simp_rw [hd, zpow_natCast]
  rw [sum_pow_div_aeval_derivative_kPellCharPoly hinj hroot (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- **Unconditional integer-indexed Binet formula for $k$-generalized Pell sequences**: for
$k \ge 2$, any $k$-generalized Pell sequence $P : \mathbb{Z} \to \mathbb{Z}$, any injective
enumeration $\alpha : \mathrm{Fin}\,k \to \mathbb{C}$ of the $k$ complex roots of $\Psi_k(X)$, and
any integer $n \ge 2 - k$,
$(P_n : \mathbb{C}) = \sum_{i=0}^{k-1} f_k(\alpha_i) \alpha_i^n$. -/
theorem IsKPellSequence.eq_sum_kPellBinetCoeff_mul_zpow {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {α : Fin k → ℂ}
    (hinj : Function.Injective α) (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0)
    {n : ℤ} (hn : 2 - (k : ℤ) ≤ n) :
    (P n : ℂ) = ∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ n := by
  by_cases hn_le : n ≤ 0
  · rw [hP.eq_zero_of_nonpos hn_le, Int.cast_zero,
      sum_kPellBinetCoeff_mul_zpow_eq_zero_of_nonpos hk hinj hroot hn hn_le]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    clear hn hn_le
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.cast_zero, hP.apply_zero, Int.cast_zero,
          sum_kPellBinetCoeff_mul_zpow_eq_zero_of_nonpos hk hinj hroot (by omega) le_rfl]
      · rcases eq_or_ne m 1 with rfl | hm1
        · rw [Nat.cast_one, hP.apply_one, Int.cast_one,
            sum_kPellBinetCoeff_mul_zpow_one hk hinj hroot]
        · have hstep : (∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ (m : ℤ)) =
              2 * (∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ ((m : ℤ) - 1)) +
                ∑ j ∈ Icc 2 k,
                  ∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ ((m : ℤ) - (j : ℤ)) := by
            rw [mul_sum, sum_comm (s := Icc 2 k), ← sum_add_distrib]
            refine sum_congr rfl fun i _ ↦ ?_
            rw [zpow_eq_two_mul_add_sum_of_aeval_kPellCharPoly_eq_zero hk (hroot i) (m : ℤ),
              mul_add, mul_sum, mul_left_comm]
          rw [hP.apply_of_two_le (by omega), Int.cast_add, Int.cast_mul, Int.cast_ofNat,
            Int.cast_sum, hstep, show (P ((m : ℤ) - 1) : ℂ) =
              ∑ i : Fin k, kPellBinetCoeff k (α i) * (α i) ^ ((m : ℤ) - 1) by
              simpa only [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] using
                ih (m - 1) (by omega)]
          congr 1
          refine sum_congr rfl fun j hj ↦ ?_
          have := mem_Icc.mp hj
          by_cases hmj : (m : ℤ) - (j : ℤ) ≤ 0
          · rw [hP.eq_zero_of_nonpos hmj, Int.cast_zero,
              sum_kPellBinetCoeff_mul_zpow_eq_zero_of_nonpos hk hinj hroot (by omega) hmj]
          · simpa only [show ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) by omega] using
              ih (m - j) (by omega)

/-- **Unconditional Binet power-sum representation for $k$-generalized Pell sequences**: for
$k \ge 2$, any $k$-generalized Pell sequence $P : \mathbb{Z} \to \mathbb{Z}$, any injective
enumeration $\alpha : \mathrm{Fin}\,k \to \mathbb{C}$ of the $k$ complex roots of $\Psi_k(X)$, and
any $n \in \mathbb{N}$,
$(P_n : \mathbb{C}) = B_k((f_k(\alpha_i))_i, \alpha; n)$. -/
theorem IsKPellSequence.eq_kPellBinetSum_kPellBinetCoeff {k : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) {α : Fin k → ℂ}
    (hinj : Function.Injective α) (hroot : ∀ i : Fin k, aeval (α i) (kPellCharPoly k) = 0)
    (n : ℕ) :
    (P n : ℂ) = kPellBinetSum k (fun i ↦ kPellBinetCoeff k (α i)) α n := by
  simpa only [kPellBinetSum_apply, zpow_natCast] using
    hP.eq_sum_kPellBinetCoeff_mul_zpow hk hinj hroot (n := (n : ℤ)) (by omega)

end ExactBinetAndCharpoly

end Int
