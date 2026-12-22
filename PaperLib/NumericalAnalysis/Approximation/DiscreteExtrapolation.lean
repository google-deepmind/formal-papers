module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Sequence Richardson Transforms, Logarithmic Richardson, and the $E$-Algorithm

This module formalizes discrete sequence acceleration methods acting on indexed sequences
$s : \mathbb{N} \to E$ in a module $E$:

1. **Discrete Richardson transform** `NumericalAnalysis.discreteRichardson N s d`, eliminating error
   terms $d^{-1}, \dots, d^{-N}$ while preserving constants.
2. **Logarithmic Richardson transform** `NumericalAnalysis.logRichardson N s d`, eliminating
   logarithmic error terms $(\log d)^{-1}, \dots, (\log d)^{-N}$ via Lagrange interpolation at
   nodes $x_m = \log(d + m)$.
3. **Brezinski--Håvie $E$-algorithm** `NumericalAnalysis.eAlgorithm f s N d` and auxiliary basis
   recursion `NumericalAnalysis.eAlgAux f N k d`, annihilating general finite asymptotic bases
   $f_1, \dots, f_N$.

## Main declarations

- `NumericalAnalysis.discreteRichardson`, `NumericalAnalysis.discreteRichardson_def`,
  `NumericalAnalysis.discreteRichardson_zero`, `NumericalAnalysis.discreteRichardson_add`,
  `NumericalAnalysis.discreteRichardson_smul`, `NumericalAnalysis.discreteRichardson_sum`,
  `NumericalAnalysis.discreteRichardson_const`,
  `NumericalAnalysis.discreteRichardson_inv_pow_eq_zero`,
  `NumericalAnalysis.discreteRichardson_asymptotic_sum_elim`.
- `NumericalAnalysis.logRichardson`, `NumericalAnalysis.logRichardson_def`,
  `NumericalAnalysis.logRichardson_zero`, `NumericalAnalysis.logRichardson_add`,
  `NumericalAnalysis.logRichardson_smul`, `NumericalAnalysis.logRichardson_sum`,
  `NumericalAnalysis.logRichardson_const`,
  `NumericalAnalysis.logRichardson_inv_log_pow_eq_zero`,
  `NumericalAnalysis.logRichardson_asymptotic_sum_elim`.
- `NumericalAnalysis.eAlgAux`, `NumericalAnalysis.eAlgAux_zero`, `NumericalAnalysis.eAlgAux_succ`,
  `NumericalAnalysis.eAlgorithm`, `NumericalAnalysis.eAlgorithm_zero`,
  `NumericalAnalysis.eAlgorithm_rec`, `NumericalAnalysis.eAlgorithm_add`,
  `NumericalAnalysis.eAlgorithm_smul`, `NumericalAnalysis.eAlgorithm_sum`,
  `NumericalAnalysis.eAlgorithm_const`, `NumericalAnalysis.eAlgorithm_basis_smul`,
  `NumericalAnalysis.eAlgAux_eq_zero_of_le`, `NumericalAnalysis.eAlgorithm_elim`,
  `NumericalAnalysis.discreteRichardson_zero_not_elim_inv`,
  `NumericalAnalysis.eAlgorithm_elim_inv_add_one_witness`.

## References

* Sergei Alexandrov, Albrecht Klemm, Boris Pioline, *Large Order Enumerative Geometry, Black
  Holes and Black Rings*, arXiv:2605.19552 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open Finset Nat

section FieldModule

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Depth-`N` discrete Richardson transform `(R_N[s])_d` in a `𝕜`-module `E`:
`∑_{k=0}^N (-1)^{k + N} ((d + k)^N / (k! (N - k)!)) • s(d + k)`. -/
@[expose] def discreteRichardson (N : ℕ) (s : ℕ → E) (d : ℕ) : E :=
  ∑ k ∈ Finset.range (N + 1),
    ((-1 : 𝕜) ^ (k + N) * ((d + k : 𝕜) ^ N /
      ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)))) • s (d + k)

/-- Definitional unfolding of `discreteRichardson`. -/
theorem discreteRichardson_def (N : ℕ) (s : ℕ → E) (d : ℕ) :
    discreteRichardson (𝕜 := 𝕜) N s d =
      ∑ k ∈ Finset.range (N + 1),
        ((-1 : 𝕜) ^ (k + N) * ((d + k : 𝕜) ^ N /
          ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)))) • s (d + k) := rfl

/-- Base case `N = 0` for `discreteRichardson`: `(R_0[s])_d = s d`. -/
@[simp]
theorem discreteRichardson_zero (s : ℕ → E) (d : ℕ) :
    discreteRichardson (𝕜 := 𝕜) 0 s d = s d := by
  simp [discreteRichardson_def]

/-- Pointwise additivity of `discreteRichardson`. -/
theorem discreteRichardson_add (N : ℕ) (s t : ℕ → E) (d : ℕ) :
    discreteRichardson (𝕜 := 𝕜) N (fun j ↦ s j + t j) d =
      discreteRichardson (𝕜 := 𝕜) N s d + discreteRichardson (𝕜 := 𝕜) N t d := by
  simp only [discreteRichardson_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `discreteRichardson`. -/
theorem discreteRichardson_smul (N : ℕ) (c : 𝕜) (s : ℕ → E) (d : ℕ) :
    discreteRichardson (𝕜 := 𝕜) N (fun j ↦ c • s j) d =
      c • discreteRichardson (𝕜 := 𝕜) N s d := by
  simp only [discreteRichardson_def, smul_comm _ c, ← Finset.smul_sum]

/-- Finite-sum linearity of `discreteRichardson`. -/
theorem discreteRichardson_sum {ι : Type*} (I : Finset ι) (g : ι → ℕ → E) (N d : ℕ) :
    discreteRichardson (𝕜 := 𝕜) N (fun j ↦ ∑ i ∈ I, g i j) d =
      ∑ i ∈ I, discreteRichardson (𝕜 := 𝕜) N (g i) d := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [discreteRichardson_def]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [discreteRichardson_add, ih]

private lemma prod_range_add_one_cast (n : ℕ) :
    ∏ l ∈ Finset.range n, ((l + 1 : ℕ) : 𝕜) = (Nat.factorial n : 𝕜) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_erase_range_nat_sub (N k : ℕ) (hk : k ≤ N) :
    ∏ l ∈ (Finset.range (N + 1)).erase k, ((k : 𝕜) - (l : 𝕜)) =
      (-1 : 𝕜) ^ (k + N) * ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)) := by
  induction N generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Finset.range_add_one, Finset.erase_insert (Finset.notMem_range_self)]
      have hrefl := Finset.prod_range_reflect (fun l ↦ (((N + 1 : ℕ) : 𝕜) - (l : 𝕜))) (N + 1)
      have hprod : ∏ l ∈ Finset.range (N + 1), (((N + 1 : ℕ) : 𝕜) - (l : 𝕜)) =
          ((Nat.factorial (N + 1) : ℕ) : 𝕜) := by
        rw [← hrefl, ← prod_range_add_one_cast (𝕜 := 𝕜) (N + 1)]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hlN : l ≤ N := by
          have := Finset.mem_range.mp hl
          omega
        simp only [Nat.add_one_sub_one]
        have : (N - l : ℕ) + (l + 1) = N + 1 := by omega
        have h : ((N - l : ℕ) : 𝕜) + ((l + 1 : ℕ) : 𝕜) = ((N + 1 : ℕ) : 𝕜) := by
          rw [← Nat.cast_add, this]
        rw [← h]
        ring
      rw [hprod, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
        show (N + 1) + (N + 1) = 2 * (N + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    · have hkN : k ≤ N := by omega
      have hne : N + 1 ≠ k := by omega
      have herase : (Finset.range (N + 2)).erase k =
          insert (N + 1) ((Finset.range (N + 1)).erase k) := by
        rw [Finset.range_add_one, Finset.erase_insert_of_ne hne]
      have hnotmem : N + 1 ∉ (Finset.range (N + 1)).erase k := fun h ↦
        Finset.notMem_range_self (Finset.mem_of_mem_erase h)
      rw [herase, Finset.prod_insert hnotmem, ih k hkN]
      have hdiff : (k : 𝕜) - ((N + 1 : ℕ) : 𝕜) = -((N - k + 1 : ℕ) : 𝕜) := by
        have : k + (N - k + 1) = N + 1 := by omega
        have h : (k : 𝕜) + ((N - k + 1 : ℕ) : 𝕜) = ((N + 1 : ℕ) : 𝕜) := by
          rw [← Nat.cast_add, this]
        rw [← h]
        ring
      have hfac : ((N - k + 1 : ℕ) : 𝕜) * (Nat.factorial (N - k) : 𝕜) =
          (Nat.factorial (N + 1 - k) : 𝕜) := by
        rw [show N + 1 - k = (N - k) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      rw [hdiff, show k + (N + 1) = (k + N) + 1 by omega, pow_succ]
      linear_combination (-((-1 : 𝕜) ^ (k + N) * (Nat.factorial k : 𝕜))) * hfac

private lemma discreteRichardson_weight_poly [CharZero 𝕜] (N p d : ℕ) (hp : p ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
      ((-1 : 𝕜) ^ (k + N) * ((d + k : 𝕜) ^ (N - p) /
        ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)))) =
      if p = 0 then 1 else 0 := by
  let v : ℕ → 𝕜 := fun k ↦ (d + k : 𝕜)
  have hvs : Set.InjOn v (Finset.range (N + 1)) := by
    intro a _ b _ hab
    dsimp only [v] at hab
    rw [← Nat.cast_add, ← Nat.cast_add] at hab
    have hab' : d + a = d + b := Nat.cast_injective hab
    omega
  let P : Polynomial 𝕜 := Polynomial.X ^ (N - p)
  have hdeg : P.degree < #(Finset.range (N + 1)) := by
    rw [Finset.card_range, Polynomial.degree_X_pow]
    exact_mod_cast (by omega : N - p < N + 1)
  have hcoeff := Lagrange.coeff_eq_sum hvs hdeg
  rw [Finset.card_range, Nat.add_sub_cancel] at hcoeff
  have hP_coeff : P.coeff N = if p = 0 then (1 : 𝕜) else 0 := by
    simp only [P, Polynomial.coeff_X_pow]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · rw [ite_eq_right hp0, ite_eq_right (by omega)]
  rw [hP_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Finset.mem_range_succ_iff.mp hk
  have hprod : ∏ l ∈ (Finset.range (N + 1)).erase k, (v k - v l) =
      (-1 : 𝕜) ^ (k + N) * ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)) := by
    calc
      ∏ l ∈ (Finset.range (N + 1)).erase k, (v k - v l)
          = ∏ l ∈ (Finset.range (N + 1)).erase k, ((k : 𝕜) - (l : 𝕜)) :=
            Finset.prod_congr rfl fun l _ ↦ by dsimp only [v]; ring
      _ = (-1 : 𝕜) ^ (k + N) * ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)) :=
            prod_erase_range_nat_sub N k hkN
  have hsign_sq : ((-1 : 𝕜) ^ (k + N)) ^ 2 = 1 := by
    rw [sq, ← mul_pow]; norm_num
  have heval : P.eval (v k) = (d + k : 𝕜) ^ (N - p) := by
    simp only [P, v, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heval, hprod]
  have hfac_ne : (Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜) ≠ 0 := by
    have hk0 : (Nat.factorial k : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : (Nat.factorial (N - k) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
    exact mul_ne_zero hk0 hnk0
  have hsign_ne : (-1 : 𝕜) ^ (k + N) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hfac_ne, hsign_ne]
  rw [hsign_sq, one_mul]

/-- Constant preservation for `discreteRichardson` over characteristic zero:
`(R_N[j ↦ u])_d = u`. -/
theorem discreteRichardson_const [CharZero 𝕜] (N : ℕ) (u : E) (d : ℕ) :
    discreteRichardson (𝕜 := 𝕜) N (fun _ ↦ u) d = u := by
  have hw := discreteRichardson_weight_poly (𝕜 := 𝕜) N 0 d (Nat.zero_le N)
  simp only [Nat.sub_zero, ↓reduceIte] at hw
  rw [discreteRichardson_def, ← Finset.sum_smul, hw, one_smul]

/-- Exact annihilation of inverse power modes `j ↦ (j^p)⁻¹ • c` for `1 ≤ p ≤ N` and `1 ≤ d`. -/
theorem discreteRichardson_inv_pow_eq_zero [CharZero 𝕜] {N p d : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N)
    (hd : 1 ≤ d) (c : E) :
    discreteRichardson (𝕜 := 𝕜) N (fun j ↦ ((j : 𝕜) ^ p)⁻¹ • c) d = 0 := by
  have hw := discreteRichardson_weight_poly (𝕜 := 𝕜) N p d hpN
  rw [ite_eq_right (by omega : p ≠ 0)] at hw
  rw [discreteRichardson_def]
  have hcongr : (∑ k ∈ Finset.range (N + 1),
      ((-1 : 𝕜) ^ (k + N) * ((d + k : 𝕜) ^ N /
        ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜)))) •
        (((d + k : ℕ) : 𝕜) ^ p)⁻¹ • c) =
      (∑ k ∈ Finset.range (N + 1),
        ((-1 : 𝕜) ^ (k + N) * ((d + k : 𝕜) ^ (N - p) /
          ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜))))) • c := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hdk : (d + k : 𝕜) ≠ 0 := by
      have : d + k ≠ 0 := by omega
      exact_mod_cast this
    have hpow : (d + k : 𝕜) ^ N * (((d + k : ℕ) : 𝕜) ^ p)⁻¹ = (d + k : 𝕜) ^ (N - p) := by
      rw [Nat.cast_add]
      conv_lhs => rw [show N = (N - p) + p by omega]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hdk), mul_one]
    linear_combination
      ((-1 : 𝕜) ^ (k + N) / ((Nat.factorial k : 𝕜) * (Nat.factorial (N - k) : 𝕜))) * hpow
  rw [hcongr, hw, zero_smul]

/-- Exact elimination of `N`-term inverse-power asymptotic expansions by `discreteRichardson`:
`(R_N[j ↦ u_* + ∑_{p=1}^N (j^p)⁻¹ • c_p])_d = u_*` for `d ≥ 1`. -/
theorem discreteRichardson_asymptotic_sum_elim [CharZero 𝕜] (N : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (uStar : E) (c : ℕ → E) :
    discreteRichardson (𝕜 := 𝕜) N
        (fun j ↦ uStar + ∑ p ∈ Finset.Icc 1 N, ((j : 𝕜) ^ p)⁻¹ • c p) d =
      uStar := by
  rw [discreteRichardson_add, discreteRichardson_const, discreteRichardson_sum]
  have hzero : ∑ p ∈ Finset.Icc 1 N,
      discreteRichardson (𝕜 := 𝕜) N (fun j ↦ ((j : 𝕜) ^ p)⁻¹ • c p) d = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := Finset.mem_Icc.mp hp
    exact discreteRichardson_inv_pow_eq_zero hp'.1 hp'.2 hd (c p)
  rw [hzero, add_zero]

/-- `E`-algorithm auxiliary basis recursion `f_{N, k}(d)` (`1`-indexed in `k` / `0`-indexed via
`f : ℕ → ℕ → 𝕜`). For `N = 0`, `eAlgAux f 0 k d = f k d`. For `N ≥ 1`,
`eAlgAux f N k d = eAlgAux f (N-1) k d - ((eAlgAux f (N-1) k (d+1) - eAlgAux f (N-1) k d) /
  (eAlgAux f (N-1) N (d+1) - eAlgAux f (N-1) N d)) * eAlgAux f (N-1) N d`. -/
@[expose] def eAlgAux (f : ℕ → ℕ → 𝕜) : ℕ → ℕ → ℕ → 𝕜
  | 0, k, d => f k d
  | N + 1, k, d =>
    let prev := eAlgAux f N
    prev k d -
      ((prev k (d + 1) - prev k d) / (prev (N + 1) (d + 1) - prev (N + 1) d)) * prev (N + 1) d

/-- Base case `N = 0` for `eAlgAux`: `eAlgAux f 0 k d = f k d`. -/
@[simp]
theorem eAlgAux_zero (f : ℕ → ℕ → 𝕜) (k d : ℕ) : eAlgAux f 0 k d = f k d := rfl

/-- One-step recursion identity for `eAlgAux`. -/
theorem eAlgAux_succ (f : ℕ → ℕ → 𝕜) (N k d : ℕ) :
    eAlgAux f (N + 1) k d =
      eAlgAux f N k d -
        ((eAlgAux f N k (d + 1) - eAlgAux f N k d) /
          (eAlgAux f N (N + 1) (d + 1) - eAlgAux f N (N + 1) d)) *
          eAlgAux f N (N + 1) d := rfl

/-- Brezinski–Håvie `E`-algorithm `(E_N[s])_d` eliminating basis functions `f 1, ..., f N`. -/
@[expose] def eAlgorithm (f : ℕ → ℕ → 𝕜) (s : ℕ → E) : ℕ → ℕ → E
  | 0, d => s d
  | N + 1, d =>
    let prevS := eAlgorithm f s N
    let prevF := eAlgAux f N
    prevS d -
      ((prevF (N + 1) d) / (prevF (N + 1) (d + 1) - prevF (N + 1) d)) •
        (prevS (d + 1) - prevS d)

/-- Base case `N = 0` for `eAlgorithm`: `(E_0[s])_d = s d`. -/
@[simp]
theorem eAlgorithm_zero (f : ℕ → ℕ → 𝕜) (s : ℕ → E) (d : ℕ) :
    eAlgorithm f s 0 d = s d := rfl

/-- One-step recursion identity for `eAlgorithm`. -/
theorem eAlgorithm_rec (f : ℕ → ℕ → 𝕜) (s : ℕ → E) (N d : ℕ) :
    eAlgorithm f s (N + 1) d =
      eAlgorithm f s N d -
        (eAlgAux f N (N + 1) d /
          (eAlgAux f N (N + 1) (d + 1) - eAlgAux f N (N + 1) d)) •
          (eAlgorithm f s N (d + 1) - eAlgorithm f s N d) := rfl

/-- Pointwise additivity of `eAlgorithm` in the input sequence `s`. -/
theorem eAlgorithm_add (f : ℕ → ℕ → 𝕜) (s t : ℕ → E) (N d : ℕ) :
    eAlgorithm f (fun j ↦ s j + t j) N d = eAlgorithm f s N d + eAlgorithm f t N d := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    rw [eAlgorithm_rec, eAlgorithm_rec, eAlgorithm_rec, ih d, ih (d + 1)]
    rw [show (eAlgorithm f s N (d + 1) + eAlgorithm f t N (d + 1)) -
        (eAlgorithm f s N d + eAlgorithm f t N d) =
        (eAlgorithm f s N (d + 1) - eAlgorithm f s N d) +
          (eAlgorithm f t N (d + 1) - eAlgorithm f t N d) by abel,
      smul_add]
    abel

/-- Scalar homogeneity of `eAlgorithm` in the input sequence `s`. -/
theorem eAlgorithm_smul (f : ℕ → ℕ → 𝕜) (c : 𝕜) (s : ℕ → E) (N d : ℕ) :
    eAlgorithm f (fun j ↦ c • s j) N d = c • eAlgorithm f s N d := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    rw [eAlgorithm_rec, eAlgorithm_rec, ih d, ih (d + 1), ← smul_sub, smul_comm _ c, ← smul_sub]

/-- Finite-sum linearity of `eAlgorithm` in the input sequence. -/
theorem eAlgorithm_sum {ι : Type*} (I : Finset ι) (f : ℕ → ℕ → 𝕜) (g : ι → ℕ → E) (N d : ℕ) :
    eAlgorithm f (fun j ↦ ∑ i ∈ I, g i j) N d = ∑ i ∈ I, eAlgorithm f (g i) N d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction N generalizing d with
    | zero => simp
    | succ N ih =>
      rw [eAlgorithm_rec, ih d, ih (d + 1), sub_self, smul_zero, sub_self]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [eAlgorithm_add, ih]

/-- Constant preservation for `eAlgorithm`: `(E_N[j ↦ u])_d = u`. -/
theorem eAlgorithm_const (f : ℕ → ℕ → 𝕜) (u : E) (N d : ℕ) :
    eAlgorithm f (fun _ ↦ u) N d = u := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    rw [eAlgorithm_rec, ih d, ih (d + 1), sub_self, smul_zero, sub_zero]

/-- Action of `eAlgorithm` on a scaled auxiliary basis sequence `j ↦ f k j • c`:
`(E_N[j ↦ f k j • c])_d = eAlgAux f N k d • c`. -/
theorem eAlgorithm_basis_smul (f : ℕ → ℕ → 𝕜) (k : ℕ) (c : E) (N d : ℕ) :
    eAlgorithm f (fun j ↦ f k j • c) N d = eAlgAux f N k d • c := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    rw [eAlgorithm_rec, eAlgAux_succ, ih d, ih (d + 1), ← sub_smul, ← smul_assoc, ← sub_smul]
    congr 1
    ring

/-- Under nonvanishing of all pivot denominators `f_{n-1,n}(j+1) - f_{n-1,n}(j)` encountered on the
stencil (`1 ≤ n ≤ N`, `d ≤ j`, `j + n ≤ d + N`), the auxiliary basis `eAlgAux f N k d` vanishes for
every `1 ≤ k ≤ N`. -/
theorem eAlgAux_eq_zero_of_le (f : ℕ → ℕ → 𝕜) {N k d : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hden : ∀ n, 1 ≤ n → n ≤ N → ∀ j, d ≤ j → j + n ≤ d + N →
      eAlgAux f (n - 1) n (j + 1) - eAlgAux f (n - 1) n j ≠ 0) :
    eAlgAux f N k d = 0 := by
  induction N generalizing k d with
  | zero => omega
  | succ N ih =>
    rw [eAlgAux_succ]
    rcases eq_or_lt_of_le hkN with rfl | hlt
    · have hpiv := hden (N + 1) (Nat.succ_pos N) le_rfl d le_rfl (by omega)
      rw [Nat.add_sub_cancel] at hpiv
      rw [div_self hpiv, one_mul, sub_self]
    · have hkN' : k ≤ N := by omega
      have hden0 : ∀ n, 1 ≤ n → n ≤ N → ∀ j, d ≤ j → j + n ≤ d + N →
          eAlgAux f (n - 1) n (j + 1) - eAlgAux f (n - 1) n j ≠ 0 :=
        fun n hn1 hnN j hdj hjn ↦ hden n hn1 (by omega) j hdj (by omega)
      have hden1 : ∀ n, 1 ≤ n → n ≤ N → ∀ j, d + 1 ≤ j → j + n ≤ (d + 1) + N →
          eAlgAux f (n - 1) n (j + 1) - eAlgAux f (n - 1) n j ≠ 0 :=
        fun n hn1 hnN j hdj hjn ↦ hden n hn1 (by omega) j (by omega) (by omega)
      rw [ih hk1 hkN' hden0, ih hk1 hkN' hden1, sub_zero, zero_div, zero_mul, sub_zero]

/-- Projection annihilation for the Brezinski–Håvie `E`-algorithm: under nonvanishing of all
encountered pivot denominators, `(E_N[j ↦ u_* + ∑_{k=1}^N f k j • c_k])_d = u_*`. -/
theorem eAlgorithm_elim (f : ℕ → ℕ → 𝕜) {N d : ℕ} (uStar : E) (c : ℕ → E)
    (hden : ∀ n, 1 ≤ n → n ≤ N → ∀ j, d ≤ j → j + n ≤ d + N →
      eAlgAux f (n - 1) n (j + 1) - eAlgAux f (n - 1) n j ≠ 0) :
    eAlgorithm f (fun j ↦ uStar + ∑ k ∈ Finset.Icc 1 N, f k j • c k) N d = uStar := by
  rw [eAlgorithm_add, eAlgorithm_const, eAlgorithm_sum]
  have hzero : ∑ k ∈ Finset.Icc 1 N, eAlgorithm f (fun j ↦ f k j • c k) N d = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [eAlgorithm_basis_smul, eAlgAux_eq_zero_of_le f hk'.1 hk'.2 hden, zero_smul]
  rw [hzero, add_zero]

/-- Sharpness witness: at depth `N = 0`, `discreteRichardson` does not eliminate `j ↦ j⁻¹` for any
`d ≥ 1`. -/
theorem discreteRichardson_zero_not_elim_inv [CharZero 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    discreteRichardson (𝕜 := 𝕜) 0 (fun j ↦ (j : 𝕜)⁻¹) d ≠ 0 := by
  rw [discreteRichardson_zero]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- Intended-domain witness for `eAlgorithm_elim`: for `f k j = ((j : ℚ) + 1)⁻¹ ^ k` at `N = 1`,
the pivot denominator is nonzero and `eAlgorithm` recovers `uStar` for every `d : ℕ`. -/
theorem eAlgorithm_elim_inv_add_one_witness (d : ℕ) (uStar c : ℚ) :
    eAlgorithm (fun k j : ℕ ↦ (((j : ℚ) + 1) ^ k)⁻¹)
        (fun j ↦ uStar + (((j : ℚ) + 1) ^ 1)⁻¹ • c) 1 d =
      uStar := by
  have h := eAlgorithm_elim (E := ℚ) (fun k j : ℕ ↦ (((j : ℚ) + 1) ^ k)⁻¹) uStar
    (fun _ ↦ c) (N := 1) (d := d) fun n hn1 hnN j _ _ ↦ by
      have hn : n = 1 := by omega
      subst hn
      simp only [Nat.sub_self, eAlgAux_zero, pow_one, Nat.cast_add, Nat.cast_one]
      intro heq
      have hinv : ((j : ℚ) + 1 + 1)⁻¹ = ((j : ℚ) + 1)⁻¹ := sub_eq_zero.mp heq
      have hlin : (j : ℚ) + 1 + 1 = (j : ℚ) + 1 := inv_injective hinv
      linarith
  simpa only [Finset.Icc_self, Finset.sum_singleton] using h

end FieldModule

section LogRichardson

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Depth-`N` logarithmic Richardson transform `(L_N[s])_d` in a real vector space `E`. -/
@[expose] noncomputable def logRichardson (N : ℕ) (s : ℕ → E) (d : ℕ) : E :=
  ∑ m ∈ Finset.range (N + 1),
    ((Real.log (d + m : ℝ)) ^ N /
      ∏ l ∈ (Finset.range (N + 1)).erase m,
        Real.log (((d + m : ℝ) / (d + l : ℝ)))) • s (d + m)

/-- Definitional unfolding of `logRichardson`. -/
theorem logRichardson_def (N : ℕ) (s : ℕ → E) (d : ℕ) :
    logRichardson N s d =
      ∑ m ∈ Finset.range (N + 1),
        ((Real.log (d + m : ℝ)) ^ N /
          ∏ l ∈ (Finset.range (N + 1)).erase m,
            Real.log (((d + m : ℝ) / (d + l : ℝ)))) • s (d + m) := rfl

/-- Base case `N = 0` for `logRichardson`: `(L_0[s])_d = s d`. -/
@[simp]
theorem logRichardson_zero (s : ℕ → E) (d : ℕ) :
    logRichardson 0 s d = s d := by
  simp [logRichardson_def]

/-- Pointwise additivity of `logRichardson`. -/
theorem logRichardson_add (N : ℕ) (s t : ℕ → E) (d : ℕ) :
    logRichardson N (fun j ↦ s j + t j) d =
      logRichardson N s d + logRichardson N t d := by
  simp only [logRichardson_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `logRichardson`. -/
theorem logRichardson_smul (N : ℕ) (r : ℝ) (s : ℕ → E) (d : ℕ) :
    logRichardson N (fun j ↦ r • s j) d = r • logRichardson N s d := by
  simp only [logRichardson_def, smul_comm _ r, ← Finset.smul_sum]

/-- Finite-sum linearity of `logRichardson`. -/
theorem logRichardson_sum {ι : Type*} (I : Finset ι) (g : ι → ℕ → E) (N d : ℕ) :
    logRichardson N (fun j ↦ ∑ i ∈ I, g i j) d =
      ∑ i ∈ I, logRichardson N (g i) d := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [logRichardson_def]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    rw [logRichardson_add, ih]

private lemma logRichardson_weight_poly {N p d : ℕ} (hp : p ≤ N) (hd : 1 ≤ d) :
    ∑ m ∈ Finset.range (N + 1),
      ((Real.log (d + m : ℝ)) ^ (N - p) /
        ∏ l ∈ (Finset.range (N + 1)).erase m,
          Real.log (((d + m : ℝ) / (d + l : ℝ)))) =
      if p = 0 then 1 else 0 := by
  let v : ℕ → ℝ := fun m ↦ Real.log (d + m : ℝ)
  have hpos : ∀ m : ℕ, 0 < (d + m : ℝ) := fun m ↦
    by positivity [show (1 : ℝ) ≤ d by exact_mod_cast hd]
  have hvs : Set.InjOn v (Finset.range (N + 1)) := by
    intro a _ b _ hab
    dsimp only [v] at hab
    have hlog := Real.log_injOn_pos (hpos a) (hpos b) hab
    have : d + a = d + b := by exact_mod_cast hlog
    omega
  let P : Polynomial ℝ := Polynomial.X ^ (N - p)
  have hdeg : P.degree < #(Finset.range (N + 1)) := by
    rw [Finset.card_range, Polynomial.degree_X_pow]
    exact_mod_cast (by omega : N - p < N + 1)
  have hcoeff := Lagrange.coeff_eq_sum hvs hdeg
  rw [Finset.card_range, Nat.add_sub_cancel] at hcoeff
  have hP_coeff : P.coeff N = if p = 0 then (1 : ℝ) else 0 := by
    simp only [P, Polynomial.coeff_X_pow]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · rw [ite_eq_right hp0, ite_eq_right (by omega)]
  rw [hP_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heval : P.eval (v m) = (Real.log (d + m : ℝ)) ^ (N - p) := by
    simp only [P, v, Polynomial.eval_pow, Polynomial.eval_X]
  have hprod : ∏ l ∈ (Finset.range (N + 1)).erase m, (v m - v l) =
      ∏ l ∈ (Finset.range (N + 1)).erase m, Real.log (((d + m : ℝ) / (d + l : ℝ))) := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    dsimp only [v]
    rw [Real.log_div (hpos m).ne' (hpos l).ne']
  rw [heval, hprod]

/-- Constant preservation for `logRichardson` (`d ≥ 1`): `(L_N[j ↦ u])_d = u`. -/
theorem logRichardson_const (N : ℕ) (u : E) {d : ℕ} (hd : 1 ≤ d) :
    logRichardson N (fun _ ↦ u) d = u := by
  have hw := logRichardson_weight_poly (N := N) (p := 0) (d := d) (Nat.zero_le N) hd
  simp only [Nat.sub_zero, ↓reduceIte] at hw
  rw [logRichardson_def, ← Finset.sum_smul, hw, one_smul]

/-- Exact annihilation of inverse-logarithmic modes `j ↦ ((Real.log j)^p)⁻¹ • c` for
`1 ≤ p ≤ N` and `2 ≤ d`. -/
theorem logRichardson_inv_log_pow_eq_zero {N p d : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N) (hd : 2 ≤ d)
    (c : E) :
    logRichardson N (fun j ↦ ((Real.log (j : ℝ)) ^ p)⁻¹ • c) d = 0 := by
  have hw := logRichardson_weight_poly (N := N) (p := p) (d := d) hpN (by omega)
  rw [ite_eq_right (by omega : p ≠ 0)] at hw
  rw [logRichardson_def]
  have hcongr : (∑ m ∈ Finset.range (N + 1),
      ((Real.log (d + m : ℝ)) ^ N /
        ∏ l ∈ (Finset.range (N + 1)).erase m, Real.log (((d + m : ℝ) / (d + l : ℝ)))) •
        ((Real.log ((d + m : ℕ) : ℝ) ^ p)⁻¹ • c)) =
      (∑ m ∈ Finset.range (N + 1),
        ((Real.log (d + m : ℝ)) ^ (N - p) /
          ∏ l ∈ (Finset.range (N + 1)).erase m,
            Real.log (((d + m : ℝ) / (d + l : ℝ))))) • c := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hlog_pos : 0 < Real.log (d + m : ℝ) := by
      refine Real.log_pos ?_
      have : (2 : ℝ) ≤ d + m := by exact_mod_cast (by omega : 2 ≤ d + m)
      linarith
    have hpow : (Real.log (d + m : ℝ)) ^ N * ((Real.log ((d + m : ℕ) : ℝ)) ^ p)⁻¹ =
        (Real.log (d + m : ℝ)) ^ (N - p) := by
      rw [Nat.cast_add]
      conv_lhs => rw [show N = (N - p) + p by omega]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hlog_pos.ne'), mul_one]
    rw [div_mul_eq_mul_div, hpow]
  rw [hcongr, hw, zero_smul]

/-- Exact elimination of `N`-term inverse-logarithmic asymptotic expansions by `logRichardson`:
`(L_N[j ↦ u_* + ∑_{p=1}^N ((log j)^p)⁻¹ • c_p])_d = u_*` for `2 ≤ d`. -/
theorem logRichardson_asymptotic_sum_elim (N : ℕ) {d : ℕ} (hd : 2 ≤ d) (uStar : E)
    (c : ℕ → E) :
    logRichardson N
        (fun j ↦ uStar + ∑ p ∈ Finset.Icc 1 N, ((Real.log (j : ℝ)) ^ p)⁻¹ • c p) d =
      uStar := by
  rw [logRichardson_add, logRichardson_const N uStar (by omega), logRichardson_sum]
  have hzero : ∑ p ∈ Finset.Icc 1 N,
      logRichardson N (fun j ↦ ((Real.log (j : ℝ)) ^ p)⁻¹ • c p) d = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := Finset.mem_Icc.mp hp
    exact logRichardson_inv_log_pow_eq_zero hp'.1 hp'.2 hd (c p)
  rw [hzero, add_zero]

end LogRichardson

end NumericalAnalysis
