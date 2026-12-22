module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Karlsson–Minton Terminating Hypergeometric Summation

Algebraic summation theory for terminating generalized hypergeometric series at unit argument with
non-negative integer parameter shifts over characteristic-zero fields `K`, built on
`Hypergeometric.generalizedCoeff`, `Hypergeometric.terminatingGeneralized`,
`Hypergeometric.generalized`, and `(ascPochhammer K n).eval`:

1. **Alternating binomial vanishing and shifted Pochhammer quotients**:
   - vanishing of alternating binomial sums on polynomials of degree strictly less than `n` via
     iterated forward differences (`TauCeti.Algebra.Group.ForwardDiff`);
   - symmetric shifted Pochhammer quotient identity `(b + m)_k / (b)_k = (b + k)_m / (b)_m`.
2. **Karlsson–Minton's terminating `_{r+1}F_r(1)` summation**:
   - vanishing of `_{r+1}F_r(-n, b₁ + m₁, …, b_r + m_r; b₁, …, b_r; 1)` when `∑ i, m i < n` and
     `(b i)_n ≠ 0` for all `i`, in both `terminatingGeneralized` and topological-field
     `generalized` forms, together with the `₄F₃` specialization.
3. **Concrete `ℚ` witness**:
   - explicit rational parameter witness `terminatingGeneralized_karlssonMinton_witness_rat`.

## Main declarations

* `Hypergeometric.sum_neg_one_pow_choose_eval_eq_zero`,
  `Hypergeometric.ascPochhammer_eval_add_div`.
* `Hypergeometric.terminatingGeneralized_karlssonMinton`,
  `Hypergeometric.generalized_karlssonMinton`,
  `Hypergeometric.terminatingGeneralized_karlssonMinton_four_three`.
* `Hypergeometric.terminatingGeneralized_karlssonMinton_witness_rat`.

## References

* Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser, *An extension of a supercongruence of Long
  and Ramakrishna*, arXiv:2012.13672 (2020) (source licensed under CC0 1.0).
-/

public section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Alternating Binomial Vanishing and Shifted Pochhammer Quotients -/
section BinomialVanishing

/-- Alternating binomial sums vanish on polynomials of degree strictly less than `n`:
for any commutative ring `R`, `P : R[X]`, and `n : ℕ` with `P.degree < n`,
`∑ k ∈ range (n + 1), (-1)^k * n.choose k * P.eval k = 0`. -/
theorem sum_neg_one_pow_choose_eval_eq_zero {R : Type*} [CommRing R] (P : R[X]) (n : ℕ)
    (hP : P.degree < (n : WithBot ℕ)) :
    ∑ k ∈ range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (k : R) = 0 := by
  have hmono : ∀ m < n,
      ∑ k ∈ range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (k : R) ^ m = 0 := fun m hmn ↦ by
    have h1 := TauCeti.neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum n (fun t : R ↦ t ^ m) 1 0
    rw [TauCeti.fwdDiff_iter_pow_apply_zero, Nat.stirlingSecond_eq_zero_of_lt hmn,
      Nat.cast_zero, mul_zero, mul_zero] at h1
    simpa only [zero_add, nsmul_eq_mul, mul_one] using h1.symm
  calc ∑ k ∈ range (n + 1), (-1 : R) ^ k * (n.choose k : R) * P.eval (k : R)
      = ∑ k ∈ range (n + 1), ∑ m ∈ P.support,
          P.coeff m * ((-1 : R) ^ k * (n.choose k : R) * (k : R) ^ m) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, mul_sum]
        exact sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m ∈ P.support, P.coeff m *
          ∑ k ∈ range (n + 1), (-1 : R) ^ k * (n.choose k : R) * (k : R) ^ m := by
        rw [sum_comm]; exact sum_congr rfl fun m _ ↦ (mul_sum ..).symm
    _ = 0 := sum_eq_zero fun m hm ↦ by
        rw [hmono m (WithBot.coe_lt_coe.mp (lt_of_le_of_lt (Polynomial.le_degree_of_mem_supp m hm)
          hP)), mul_zero]

/-- Symmetric shifted Pochhammer quotient identity: over any field `K`, whenever `(b)_m ≠ 0` and
`(b)_k ≠ 0`, `(b + m)_k / (b)_k = (b + k)_m / (b)_m`. -/
theorem ascPochhammer_eval_add_div {K : Type*} [Field K] (b : K) (m k : ℕ)
    (hm : (ascPochhammer K m).eval b ≠ 0) (hk : (ascPochhammer K k).eval b ≠ 0) :
    (ascPochhammer K k).eval (b + m) / (ascPochhammer K k).eval b =
      (ascPochhammer K m).eval (b + k) / (ascPochhammer K m).eval b := by
  rw [div_eq_div_iff hk hm]
  calc (ascPochhammer K k).eval (b + m) * (ascPochhammer K m).eval b
      = (ascPochhammer K (m + k)).eval b := by rw [mul_comm, ← TauCeti.ascPochhammer_add_eval]
    _ = (ascPochhammer K (k + m)).eval b := by rw [Nat.add_comm]
    _ = (ascPochhammer K m).eval (b + k) * (ascPochhammer K k).eval b := by
        rw [TauCeti.ascPochhammer_add_eval, mul_comm]

end BinomialVanishing

/-! ### 2. Karlsson–Minton's Terminating `_{r+1}F_r(1)` Summation Formula -/
section KarlssonMinton

/-- **Karlsson–Minton's terminating `_{r+1}F_r(1)` summation formula** for
`Hypergeometric.terminatingGeneralized`: over any field `K` of characteristic zero, if
`∑ i, m i < n` and `(b i)_n ≠ 0` for all `i`, then
`_{r+1}F_r(-n, b₁ + m₁, …, b_r + m_r; b₁, …, b_r; 1) = 0`. -/
theorem terminatingGeneralized_karlssonMinton {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (n : ℕ) (b : Fin r → K) (m : Fin r → ℕ) (hmn : ∑ i, m i < n)
    (hb : ∀ i : Fin r, (ascPochhammer K n).eval (b i) ≠ 0) :
    terminatingGeneralized n (Fin.cons (-(n : K)) fun i ↦ b i + (m i : K)) b 1 = 0 := by
  let P : K[X] := ∏ i : Fin r, (ascPochhammer K (m i)).comp (X + C (b i))
  have hP_deg : P.degree < (n : WithBot ℕ) := by
    have hterm : ∀ i : Fin r,
        ((ascPochhammer K (m i)).comp (X + C (b i))).degree ≤ (m i : WithBot ℕ) := fun i ↦ by
      refine le_trans Polynomial.degree_le_natDegree ?_
      rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
    have hsum : ∑ i : Fin r, ((ascPochhammer K (m i)).comp (X + C (b i))).degree ≤
        ((∑ i : Fin r, m i : ℕ) : WithBot ℕ) := by
      simpa only [Nat.cast_sum] using sum_le_sum fun i _ ↦ hterm i
    exact lt_of_le_of_lt (le_trans (Polynomial.degree_prod_le _ _) hsum)
      (WithBot.coe_lt_coe.mpr hmn)
  have hbm : ∀ i : Fin r, (ascPochhammer K (m i)).eval (b i) ≠ 0 := fun i ↦
    TauCeti.ascPochhammer_eval_ne_zero_of_le
      (le_of_lt (lt_of_le_of_lt (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) hmn)) (hb i)
  have hterm_eq : ∀ k ∈ range (n + 1),
      generalizedCoeff (Fin.cons (-(n : K)) fun i ↦ b i + (m i : K)) b 1 k =
        (∏ i : Fin r, (ascPochhammer K (m i)).eval (b i))⁻¹ *
          ((-1 : K) ^ k * (n.choose k : K) * P.eval (k : K)) := fun k hk ↦ by
    have hbk : ∀ i : Fin r, (ascPochhammer K k).eval (b i) ≠ 0 := fun i ↦
      TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) (hb i)
    have hP_eval : P.eval (k : K) = ∏ i : Fin r, (ascPochhammer K (m i)).eval (b i + k) := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, add_comm]
    rw [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, one_pow, mul_one,
      mul_div_mul_comm, ascPochhammer_eval_neg_natCast_div_factorial, ← prod_div_distrib]
    simp only [Fin.cons_succ]
    rw [prod_congr rfl (fun i _ ↦ ascPochhammer_eval_add_div (b i) (m i) k (hbm i) (hbk i)),
      prod_div_distrib, ← hP_eval, div_eq_mul_inv]
    ring
  rw [terminatingGeneralized_def, sum_congr rfl hterm_eq, ← mul_sum,
    sum_neg_one_pow_choose_eval_eq_zero P n hP_deg, mul_zero]

/-- **Karlsson–Minton's terminating `_{r+1}F_r(1)` summation formula** for
`Hypergeometric.generalized` over a topological field of characteristic zero. -/
theorem generalized_karlssonMinton {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    {r : ℕ} (n : ℕ) (b : Fin r → K) (m : Fin r → ℕ) (hmn : ∑ i, m i < n)
    (hb : ∀ i : Fin r, (ascPochhammer K n).eval (b i) ≠ 0) :
    generalized (Fin.cons (-(n : K)) fun i ↦ b i + (m i : K)) b 1 = 0 := by
  rw [← terminatingGeneralized_eq_generalized b 1 (m := n) (i₀ := 0) rfl]
  exact terminatingGeneralized_karlssonMinton n b m hmn hb

/-- `₄F₃(1)` specialization of Karlsson–Minton's terminating summation formula:
if `m₁ + m₂ + m₃ < n` and `(b₁)_n, (b₂)_n, (b₃)_n` are nonzero, then
`₄F₃(b₁ + m₁, b₂ + m₂, b₃ + m₃, -n; b₁, b₂, b₃; 1) = 0`. -/
theorem terminatingGeneralized_karlssonMinton_four_three {K : Type*} [Field K] [CharZero K]
    (n m₁ m₂ m₃ : ℕ) (b₁ b₂ b₃ : K) (hm : m₁ + m₂ + m₃ < n)
    (hb₁ : (ascPochhammer K n).eval b₁ ≠ 0) (hb₂ : (ascPochhammer K n).eval b₂ ≠ 0)
    (hb₃ : (ascPochhammer K n).eval b₃ ≠ 0) :
    terminatingGeneralized n ![b₁ + m₁, b₂ + m₂, b₃ + m₃, -(n : K)] ![b₁, b₂, b₃] 1 = 0 := by
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hperm : (![b₁ + m₁, b₂ + m₂, b₃ + m₃, -(n : K)] : Fin 4 → K) =
      (Fin.cons (-(n : K)) fun i : Fin 3 ↦ ![b₁, b₂, b₃] i + (![m₁, m₂, m₃] i : K)) ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hperm, terminatingGeneralized_comp_perm_upper]
  exact terminatingGeneralized_karlssonMinton n ![b₁, b₂, b₃] ![m₁, m₂, m₃]
    (by simpa [Fin.sum_univ_three] using hm) (fun i ↦ by fin_cases i <;> assumption)

/-- Concrete `ℚ` witness for `Hypergeometric.terminatingGeneralized_karlssonMinton`:
`₃F₂(-3, 2, 3; 1, 2; 1) = 0`. -/
theorem terminatingGeneralized_karlssonMinton_witness_rat :
    terminatingGeneralized 3 ![-(3 : ℚ), 2, 3] ![(1 : ℚ), 2] 1 = 0 := by
  have heq : (![-(3 : ℚ), 2, 3] : Fin 3 → ℚ) =
      Fin.cons (-(3 : ℚ)) fun i : Fin 2 ↦ ![(1 : ℚ), 2] i + (![1, 1] i : ℚ) := by
    funext i; fin_cases i
    · rfl
    · change (2 : ℚ) = 1 + 1; norm_num
    · change (3 : ℚ) = 2 + 1; norm_num
  rw [heq]
  refine terminatingGeneralized_karlssonMinton 3 ![(1 : ℚ), 2] ![1, 1] (by decide) fun i ↦ ?_
  fin_cases i <;>
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one] <;> norm_num

end KarlssonMinton

end Hypergeometric
