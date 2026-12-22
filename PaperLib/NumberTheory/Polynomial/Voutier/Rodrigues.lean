module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# Discrete Rodrigues Legendre Polynomials for Voutier's Bound

This module defines the discrete Rodrigues Legendre polynomials
`Q_{N, u}(X) = (1 / C(2u, u)) * Δ^u (C(X, u) * C(X - N, u))` in `ℚ[X]` and establishes their
four key properties used in the Laurent / Voutier confluent Vandermonde interpolation determinant:

1. **Degree and leading coefficient**: `deg Q_{N, u} = u` and leading coefficient `1 / u!`,
   so `Q_{N, u} = C(X, u) + ∑_{r < u} c_r C(X, r)` (unit lower-triangular change of basis).
2. **Parity symmetry**: `Q_{N, u}(N - 1 - x) = (-1)^u Q_{N, u}(x)`.
3. **Exact `ℓ²`-norm**: `∑_{j=0}^{N-1} Q_{N, u}(j)^2 = C(N + u, 2u + 1) / C(2u, u)` via `u`-fold
   summation by parts and the Chu–Vandermonde identity.
4. **Uniform `ℓ²`-bound**: `∑_{j=0}^{N-1} Q_{N, u}(j)^2 ≤ (u!)^2 / ((2u)! (2u + 1)!) * N^(2u+1)`.

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* M. Laurent, *Sur quelques résultats récents de transcendance*, *Astérisque* **198–200** (1991),
  209–230.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace PaperLib.NumberField.Voutier

/-! ### Part 1: Discrete Rodrigues Legendre Polynomials -/

/-- Forward difference operator `(Δ p)(X) = p(X + 1) - p(X)` on `ℚ[X]`. -/
private noncomputable def fwdDiff (p : ℚ[X]) : ℚ[X] :=
  p.comp (X + 1) - p

/-- Backward difference operator `(∇ p)(X) = p(X) - p(X - 1)` on `ℚ[X]`. -/
private noncomputable def bwdDiff (p : ℚ[X]) : ℚ[X] :=
  p - p.comp (X - 1)

private lemma eval_fwdDiff (p : ℚ[X]) (x : ℚ) :
    (fwdDiff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [fwdDiff, Polynomial.eval_comp]

private lemma eval_bwdDiff (p : ℚ[X]) (x : ℚ) :
    (bwdDiff p).eval x = p.eval x - p.eval (x - 1) := by
  simp [bwdDiff, Polynomial.eval_comp]

private lemma fwdDiff_add (p q : ℚ[X]) : fwdDiff (p + q) = fwdDiff p + fwdDiff q := by
  simp only [fwdDiff, Polynomial.add_comp]; ring

private lemma fwdDiff_C_mul (c : ℚ) (p : ℚ[X]) : fwdDiff (C c * p) = C c * fwdDiff p := by
  simp only [fwdDiff, Polynomial.mul_comp, Polynomial.C_comp]; ring

private lemma bwdDiff_add (p q : ℚ[X]) : bwdDiff (p + q) = bwdDiff p + bwdDiff q := by
  simp only [bwdDiff, Polynomial.add_comp]; ring

private lemma bwdDiff_C_mul (c : ℚ) (p : ℚ[X]) : bwdDiff (C c * p) = C c * bwdDiff p := by
  simp only [bwdDiff, Polynomial.mul_comp, Polynomial.C_comp]; ring

/-- Explicit binomial expansion of `fwdDiff^[k] p` evaluated at `x`. -/
private lemma eval_fwdDiff_iter (p : ℚ[X]) (k : ℕ) (x : ℚ) :
    (fwdDiff^[k] p).eval x =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - r) * (Nat.choose k r : ℚ) * p.eval (x + (r : ℚ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', eval_fwdDiff, ih (x + 1), ih x]
    have hshift :
        ∑ r ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k - r) * (Nat.choose k r : ℚ) * p.eval (x + 1 + (r : ℚ)) =
          ∑ r ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k + 1 - (r + 1)) * (Nat.choose k r : ℚ) *
              p.eval (x + ((r + 1 : ℕ) : ℚ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring_nf
    rw [hshift]
    have hrhs :
        ∑ r ∈ Finset.range (k + 2),
            (-1 : ℚ) ^ (k + 1 - r) * (Nat.choose (k + 1) r : ℚ) * p.eval (x + (r : ℚ)) =
          (-1 : ℚ) ^ (k + 1) * p.eval x +
            (∑ r ∈ Finset.range k,
              (-1 : ℚ) ^ (k - r) * ((Nat.choose k r : ℚ) + (Nat.choose k (r + 1) : ℚ)) *
                p.eval (x + ((r + 1 : ℕ) : ℚ))) +
            p.eval (x + ((k + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero, Nat.sub_self, pow_zero, Nat.choose_self, one_mul, Nat.choose_succ_succ,
        Nat.cast_add, Nat.succ_sub_succ]
      ring
    have hlhs1 :
        ∑ r ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k + 1 - (r + 1)) * (Nat.choose k r : ℚ) *
              p.eval (x + ((r + 1 : ℕ) : ℚ)) =
          (∑ r ∈ Finset.range k,
            (-1 : ℚ) ^ (k - r) * (Nat.choose k r : ℚ) *
              p.eval (x + ((r + 1 : ℕ) : ℚ))) +
            p.eval (x + ((k + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_sub_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        one_mul]
    have hlhs2 :
        ∑ r ∈ Finset.range (k + 1),
            (-1 : ℚ) ^ (k - r) * (Nat.choose k r : ℚ) * p.eval (x + (r : ℚ)) =
          (-1 : ℚ) ^ k * p.eval x +
            ∑ r ∈ Finset.range k,
              (-1 : ℚ) ^ (k - (r + 1)) * (Nat.choose k (r + 1) : ℚ) *
                p.eval (x + ((r + 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        add_zero]
      ring
    rw [hrhs, hlhs1, hlhs2]
    have hsign :
        ∑ r ∈ Finset.range k,
            (-1 : ℚ) ^ (k - r) * ((Nat.choose k r : ℚ) + (Nat.choose k (r + 1) : ℚ)) *
              p.eval (x + ((r + 1 : ℕ) : ℚ)) =
          (∑ r ∈ Finset.range k,
            (-1 : ℚ) ^ (k - r) * (Nat.choose k r : ℚ) * p.eval (x + ((r + 1 : ℕ) : ℚ))) -
            ∑ r ∈ Finset.range k,
              (-1 : ℚ) ^ (k - (r + 1)) * (Nat.choose k (r + 1) : ℚ) *
                p.eval (x + ((r + 1 : ℕ) : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hexp : (-1 : ℚ) ^ (k - r) = -((-1 : ℚ) ^ (k - (r + 1))) := by
        have h1 : k - r = (k - (r + 1)) + 1 := by omega
        rw [h1, pow_succ]; ring
      rw [hexp]; ring
    rw [hsign, pow_succ]
    ring

/-- Degree and leading coefficient behavior of `fwdDiff` and `bwdDiff`. -/
private lemma fwdDiff_X_pow_sub (n : ℕ) :
    (fwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n).natDegree < n ∨
      fwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n = 0 := by
  by_cases hn : n = 0
  · subst hn; right; simp [fwdDiff]
  · left
    have hcomp : (X + 1 : ℚ[X]) ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 2), C (Nat.choose (n + 1) k : ℚ) * X ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    have hdiff : fwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n =
        ∑ k ∈ Finset.range n, C (Nat.choose (n + 1) k : ℚ) * X ^ k := by
      simp only [fwdDiff, Polynomial.pow_comp, Polynomial.X_comp, hcomp]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.choose_succ_self_right]
      ring
    rw [hdiff]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.pos_of_ne_zero hn, fun k hk => ?_⟩
    have hkn : k < n := Finset.mem_range.mp hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
      (by simpa [Polynomial.natDegree_X_pow] using hkn)

private lemma bwdDiff_X_pow_sub (n : ℕ) :
    (bwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n).natDegree < n ∨
      bwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n = 0 := by
  by_cases hn : n = 0
  · subst hn; right; simp [bwdDiff]
  · left
    have hcomp : (X - 1 : ℚ[X]) ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 2),
          C ((-1 : ℚ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℚ)) * X ^ k := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun k _ => by
        rw [show (-1 : ℚ[X]) = C (-1) by simp, ← map_pow, ← Polynomial.C_eq_natCast,
          map_mul]
        ring
    have hdiff : bwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n =
        ∑ k ∈ Finset.range n,
          C (-((-1 : ℚ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℚ))) * X ^ k := by
      simp only [bwdDiff, Polynomial.pow_comp, Polynomial.X_comp, hcomp]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, map_one,
        Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, neg_mul, map_neg,
        Finset.sum_neg_distrib]
      ring
    rw [hdiff]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.pos_of_ne_zero hn, fun k hk => ?_⟩
    have hkn : k < n := Finset.mem_range.mp hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt
      (by simpa [Polynomial.natDegree_X_pow] using hkn)

private lemma fwdDiff_natDegree_le (p : ℚ[X]) : (fwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p = 0
  · subst hp; simp [fwdDiff]
  · have hsum : p = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * X ^ k :=
      p.as_sum_range_C_mul_X_pow
    have hfd : fwdDiff p =
        ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * fwdDiff (X ^ k) := by
      conv_lhs => rw [hsum]
      clear hsum hp
      induction (p.natDegree + 1) with
      | zero => simp [fwdDiff]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, fwdDiff_add, fwdDiff_C_mul, ih]
    rw [hfd]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    cases k with
    | zero => simp [fwdDiff]
    | succ k =>
      rcases fwdDiff_X_pow_sub k with hlt | h0
      · have heq : fwdDiff (X ^ (k + 1)) =
            (fwdDiff (X ^ (k + 1)) - C ((k + 1 : ℕ) : ℚ) * X ^ k) +
              C ((k + 1 : ℕ) : ℚ) * X ^ k := by ring
        rw [heq]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
      · have heq : fwdDiff (X ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * X ^ k := sub_eq_zero.mp h0
        rw [heq]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega

private lemma bwdDiff_natDegree_le (p : ℚ[X]) : (bwdDiff p).natDegree ≤ p.natDegree - 1 := by
  by_cases hp : p = 0
  · subst hp; simp [bwdDiff]
  · have hsum : p = ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * X ^ k :=
      p.as_sum_range_C_mul_X_pow
    have hbd : bwdDiff p =
        ∑ k ∈ Finset.range (p.natDegree + 1), C (p.coeff k) * bwdDiff (X ^ k) := by
      conv_lhs => rw [hsum]
      clear hsum hp
      induction (p.natDegree + 1) with
      | zero => simp [bwdDiff]
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, bwdDiff_add, bwdDiff_C_mul, ih]
    rw [hbd]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    have hkle : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    cases k with
    | zero => simp [bwdDiff]
    | succ k =>
      rcases bwdDiff_X_pow_sub k with hlt | h0
      · have heq : bwdDiff (X ^ (k + 1)) =
            (bwdDiff (X ^ (k + 1)) - C ((k + 1 : ℕ) : ℚ) * X ^ k) +
              C ((k + 1 : ℕ) : ℚ) * X ^ k := by ring
        rw [heq]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
      · have heq : bwdDiff (X ^ (k + 1)) = C ((k + 1 : ℕ) : ℚ) * X ^ k := sub_eq_zero.mp h0
        rw [heq]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega

private lemma fwdDiff_deg_and_lc {p : ℚ[X]} {n : ℕ} (hdeg : p.natDegree = n + 1) :
    (fwdDiff p).natDegree = n ∧ (fwdDiff p).leadingCoeff = ((n + 1 : ℕ) : ℚ) * p.leadingCoeff := by
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0; simp at hdeg
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  set q := p - C p.leadingCoeff * X ^ (n + 1)
  have hq_deg : q.natDegree ≤ n := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hle : q.natDegree ≤ n + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg.le ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow _).le
      have hne : q.natDegree ≠ n + 1 := by
        intro heq
        have hc : q.coeff (n + 1) = 0 := by
          rw [show q = p - C p.leadingCoeff * X ^ (n + 1) from rfl, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, ← hdeg,
            Polynomial.leadingCoeff, sub_self]
        have hlcq := Polynomial.leadingCoeff_ne_zero.mpr hq0
        rw [Polynomial.leadingCoeff, heq] at hlcq
        exact hlcq hc
      omega
  have hp_eq : p = C p.leadingCoeff * X ^ (n + 1) + q := by simp [q]
  have hfd : fwdDiff p = C (((n + 1 : ℕ) : ℚ) * p.leadingCoeff) * X ^ n +
      (C p.leadingCoeff * (fwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n) +
        fwdDiff q) := by
    conv_lhs => rw [hp_eq]
    rw [fwdDiff_add, fwdDiff_C_mul, map_mul]
    ring
  set r := C p.leadingCoeff * (fwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n) + fwdDiff q
  have hr_coeff : r.coeff n = 0 := by
    rw [Polynomial.coeff_add]
    have h1 : (C p.leadingCoeff * (fwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n)).coeff n =
        0 := by
      rcases fwdDiff_X_pow_sub n with hlt | h0
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · rw [h0, mul_zero, Polynomial.coeff_zero]
    have h2 : (fwdDiff q).coeff n = 0 := by
      cases n with
      | zero =>
        have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        rw [hqC]; simp [fwdDiff]
      | succ n' =>
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((fwdDiff_natDegree_le q).trans_lt (by omega))
    rw [h1, h2, add_zero]
  have hle_n : (fwdDiff p).natDegree ≤ n := by
    have := fwdDiff_natDegree_le p
    omega
  have hcoeff_n : (fwdDiff p).coeff n = ((n + 1 : ℕ) : ℚ) * p.leadingCoeff := by
    rw [hfd, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
      hr_coeff, add_zero]
  have hne_n : (fwdDiff p).coeff n ≠ 0 := by
    rw [hcoeff_n]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hlc_ne
  have hdeg_eq : (fwdDiff p).natDegree = n :=
    le_antisymm hle_n (Polynomial.le_natDegree_of_ne_zero hne_n)
  exact ⟨hdeg_eq, by rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_n]⟩

private lemma bwdDiff_deg_and_lc {p : ℚ[X]} {n : ℕ} (hdeg : p.natDegree = n + 1) :
    (bwdDiff p).natDegree = n ∧ (bwdDiff p).leadingCoeff = ((n + 1 : ℕ) : ℚ) * p.leadingCoeff := by
  have hp_ne : p ≠ 0 := by intro h0; subst h0; simp at hdeg
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  set q := p - C p.leadingCoeff * X ^ (n + 1)
  have hq_deg : q.natDegree ≤ n := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hle : q.natDegree ≤ n + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg.le ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow _).le
      have hne : q.natDegree ≠ n + 1 := by
        intro heq
        have hc : q.coeff (n + 1) = 0 := by
          rw [show q = p - C p.leadingCoeff * X ^ (n + 1) from rfl, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, ← hdeg,
            Polynomial.leadingCoeff, sub_self]
        have hlcq := Polynomial.leadingCoeff_ne_zero.mpr hq0
        rw [Polynomial.leadingCoeff, heq] at hlcq
        exact hlcq hc
      omega
  have hp_eq : p = C p.leadingCoeff * X ^ (n + 1) + q := by simp [q]
  have hbd : bwdDiff p = C (((n + 1 : ℕ) : ℚ) * p.leadingCoeff) * X ^ n +
      (C p.leadingCoeff * (bwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n) +
        bwdDiff q) := by
    conv_lhs => rw [hp_eq]
    rw [bwdDiff_add, bwdDiff_C_mul, map_mul]
    ring
  set r := C p.leadingCoeff * (bwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n) + bwdDiff q
  have hr_coeff : r.coeff n = 0 := by
    rw [Polynomial.coeff_add]
    have h1 : (C p.leadingCoeff * (bwdDiff (X ^ (n + 1)) - C ((n + 1 : ℕ) : ℚ) * X ^ n)).coeff n =
        0 := by
      rcases bwdDiff_X_pow_sub n with hlt | h0
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · rw [h0, mul_zero, Polynomial.coeff_zero]
    have h2 : (bwdDiff q).coeff n = 0 := by
      cases n with
      | zero =>
        have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        rw [hqC]; simp [bwdDiff]
      | succ n' =>
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((bwdDiff_natDegree_le q).trans_lt (by omega))
    rw [h1, h2, add_zero]
  have hle_n : (bwdDiff p).natDegree ≤ n := by
    have := bwdDiff_natDegree_le p
    omega
  have hcoeff_n : (bwdDiff p).coeff n = ((n + 1 : ℕ) : ℚ) * p.leadingCoeff := by
    rw [hbd, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
      hr_coeff, add_zero]
  have hne_n : (bwdDiff p).coeff n ≠ 0 := by
    rw [hcoeff_n]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hlc_ne
  have hdeg_eq : (bwdDiff p).natDegree = n :=
    le_antisymm hle_n (Polynomial.le_natDegree_of_ne_zero hne_n)
  exact ⟨hdeg_eq, by rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_n]⟩

private lemma bwdDiff_iter_const {p : ℚ[X]} {u : ℕ} (hdeg : p.natDegree = u) :
    bwdDiff^[u] p = C ((u.factorial : ℚ) * p.leadingCoeff) := by
  induction u generalizing p with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Polynomial.leadingCoeff, hdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  | succ u ih =>
    obtain ⟨hdeg', hlc'⟩ := bwdDiff_deg_and_lc hdeg
    rw [Function.iterate_succ_apply, ih hdeg', hlc', Nat.factorial_succ, Nat.cast_mul]
    congr 1; ring

/-- The binomial polynomial `C(X, u) = (1 / u!) * ∏_{a < u} (X - a)` in `ℚ[X]`. -/
noncomputable def binomPoly (u : ℕ) : ℚ[X] :=
  C ((u.factorial : ℚ)⁻¹) * ∏ a ∈ Finset.range u, (X - C (a : ℚ))

/-- The binomial polynomial `binomPoly u` has degree `u`. -/
theorem binomPoly_natDegree (u : ℕ) : (binomPoly u).natDegree = u := by
  have hdeg : (∏ a ∈ Finset.range u, (X - C (a : ℚ))).natDegree = u := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _]
    have hsum : ∑ a ∈ Finset.range u, (X - C (a : ℚ)).natDegree = ∑ _a ∈ Finset.range u, 1 :=
      Finset.sum_congr rfl fun a _ => Polynomial.natDegree_X_sub_C _
    rw [hsum]; simp
  have hinv_ne : ((u.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u))
  rw [binomPoly, Polynomial.natDegree_C_mul hinv_ne, hdeg]

/-- The binomial polynomial `binomPoly u` has leading coefficient `1 / u!`. -/
theorem binomPoly_leadingCoeff (u : ℕ) :
    (binomPoly u).leadingCoeff = (u.factorial : ℚ)⁻¹ := by
  have hmon : (∏ a ∈ Finset.range u, (X - C (a : ℚ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C _
  rw [binomPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]

/-- Evaluation of `binomPoly u` at a natural number `j` equals `Nat.choose j u`. -/
theorem eval_binomPoly_nat (u j : ℕ) :
    (binomPoly u).eval (j : ℚ) = (Nat.choose j u : ℚ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : ∏ a ∈ Finset.range u, ((j : ℚ) - (a : ℚ)) = (j.descFactorial u : ℚ) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      by_cases hj : u ≤ j
      · rw [Nat.cast_mul, Nat.cast_sub hj]; ring
      · have h0 : j.descFactorial u = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  have hev : (∏ a ∈ Finset.range u, (X - C (a : ℚ)).eval (j : ℚ)) =
      ∏ a ∈ Finset.range u, ((j : ℚ) - (a : ℚ)) := by
    refine Finset.prod_congr rfl fun a _ => by simp
  rw [hev, hprod, Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : u.factorial ∣ j.descFactorial u := Nat.factorial_dvd_descFactorial j u
  have hfac_ne : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  rw [Nat.cast_div hdvd hfac_ne, inv_mul_eq_div]

/-- The Rodrigues kernel polynomial `f_{N, u}(X) = C(X, u) * C(X - N, u)` in `ℚ[X]`. -/
private noncomputable def rodriguesKernel (N u : ℕ) : ℚ[X] :=
  binomPoly u * (binomPoly u).comp (X - C (N : ℚ))

/-- The discrete Rodrigues Legendre polynomial
`Q_{N, u}(X) = (1 / C(2u, u)) * Δ^u (C(X, u) * C(X - N, u))` in `ℚ[X]`. -/
noncomputable def rodriguesPoly (N u : ℕ) : ℚ[X] :=
  C ((Nat.choose (2 * u) u : ℚ)⁻¹) * fwdDiff^[u] (rodriguesKernel N u)

/-- For `u = 0`, the discrete Rodrigues Legendre polynomial is identically `1`. -/
theorem rodriguesPoly_zero (N : ℕ) : rodriguesPoly N 0 = 1 := by
  simp [rodriguesPoly, rodriguesKernel, binomPoly]

private lemma rodriguesKernel_eval_zero_left {N u j : ℕ} (hj : j < u) :
    (rodriguesKernel N u).eval (j : ℚ) = 0 := by
  rw [rodriguesKernel, Polynomial.eval_mul, eval_binomPoly_nat,
    Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]

private lemma rodriguesKernel_eval_zero_right {N u j : ℕ} (hj1 : N ≤ j) (hj2 : j < N + u) :
    (rodriguesKernel N u).eval (j : ℚ) = 0 := by
  rw [rodriguesKernel, Polynomial.eval_mul, Polynomial.eval_comp]
  have hsub : (X - C (N : ℚ)).eval (j : ℚ) = ((j - N : ℕ) : ℚ) := by
    simp [Nat.cast_sub hj1]
  rw [hsub, eval_binomPoly_nat u (j - N), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
    mul_zero]

private lemma rodriguesKernel_symm (N u : ℕ) (x : ℚ) :
    (rodriguesKernel N u).eval ((N : ℚ) - 1 - x + (u : ℚ)) = (rodriguesKernel N u).eval x := by
  simp only [rodriguesKernel, binomPoly, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_prod]
  have h1 :
      ∏ a ∈ Finset.range u, ((N : ℚ) - 1 - x + (u : ℚ) - (a : ℚ)) =
        (-1 : ℚ) ^ u * ∏ b ∈ Finset.range u, (x - (N : ℚ) - (b : ℚ)) := by
    rw [← Finset.prod_range_reflect (fun b => (N : ℚ) - 1 - x + (u : ℚ) - (b : ℚ)) u]
    have hneg : (-1 : ℚ) ^ u = ∏ _b ∈ Finset.range u, (-1 : ℚ) := by simp
    rw [hneg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hbu : b < u := Finset.mem_range.mp hb
    rw [Nat.cast_sub (by omega : b ≤ u - 1), Nat.cast_sub (by omega : 1 ≤ u)]
    push_cast; ring
  have h2 :
      ∏ b ∈ Finset.range u, ((N : ℚ) - 1 - x + (u : ℚ) - (N : ℚ) - (b : ℚ)) =
        (-1 : ℚ) ^ u * ∏ a ∈ Finset.range u, (x - (a : ℚ)) := by
    rw [← Finset.prod_range_reflect (fun a => (N : ℚ) - 1 - x + (u : ℚ) - (N : ℚ) - (a : ℚ)) u]
    have hneg : (-1 : ℚ) ^ u = ∏ _a ∈ Finset.range u, (-1 : ℚ) := by simp
    rw [hneg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    have hau : a < u := Finset.mem_range.mp ha
    rw [Nat.cast_sub (by omega : a ≤ u - 1), Nat.cast_sub (by omega : 1 ≤ u)]
    push_cast; ring
  rw [h1, h2]
  have hsq : (-1 : ℚ) ^ u * (-1 : ℚ) ^ u = 1 := by rw [← mul_pow]; simp
  linear_combination
    ((u.factorial : ℚ)⁻¹ * (u.factorial : ℚ)⁻¹ *
      (∏ b ∈ Finset.range u, (x - (N : ℚ) - (b : ℚ))) *
      (∏ a ∈ Finset.range u, (x - (a : ℚ)))) * hsq

/-- Parity symmetry of the discrete Rodrigues Legendre polynomial:
`Q_{N, u}(N - 1 - x) = (-1)^u * Q_{N, u}(x)`. -/
theorem rodriguesPoly_symm (N u : ℕ) (x : ℚ) :
    (rodriguesPoly N u).eval ((N : ℚ) - 1 - x) =
      (-1 : ℚ) ^ u * (rodriguesPoly N u).eval x := by
  simp only [rodriguesPoly, Polynomial.eval_mul, Polynomial.eval_C, eval_fwdDiff_iter]
  have hsum :
      ∑ r ∈ Finset.range (u + 1),
          (-1 : ℚ) ^ (u - r) * (Nat.choose u r : ℚ) *
            (rodriguesKernel N u).eval ((N : ℚ) - 1 - x + (r : ℚ)) =
        (-1 : ℚ) ^ u * ∑ s ∈ Finset.range (u + 1),
          (-1 : ℚ) ^ (u - s) * (Nat.choose u s : ℚ) *
            (rodriguesKernel N u).eval (x + (s : ℚ)) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsu : s ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : u + 1 - 1 - s = u - s := by omega
    rw [hsub, Nat.choose_symm hsu, Nat.sub_sub_self hsu]
    have hev : (rodriguesKernel N u).eval ((N : ℚ) - 1 - x + ((u - s : ℕ) : ℚ)) =
        (rodriguesKernel N u).eval (x + (s : ℚ)) := by
      have harg : (N : ℚ) - 1 - x + ((u - s : ℕ) : ℚ) =
          (N : ℚ) - 1 - (x + (s : ℚ)) + (u : ℚ) := by
        rw [Nat.cast_sub hsu]; ring
      rw [harg, rodriguesKernel_symm]
    rw [hev]
    have hpow : (-1 : ℚ) ^ u * (-1 : ℚ) ^ (u - s) = (-1 : ℚ) ^ s := by
      rw [← pow_add]
      have h1 : u + (u - s) = s + 2 * (u - s) := by omega
      rw [h1, pow_add, pow_mul]; norm_num
    linear_combination
      (Nat.choose u s : ℚ) * (rodriguesKernel N u).eval (x + (s : ℚ)) * (-hpow)
  rw [hsum]; ring

/-- The discrete Rodrigues Legendre polynomial `rodriguesPoly N u` has degree `u` and leading
coefficient `1 / u!`. -/
theorem rodriguesPoly_deg_and_lc (N u : ℕ) :
    (rodriguesPoly N u).natDegree = u ∧
      (rodriguesPoly N u).leadingCoeff = (u.factorial : ℚ)⁻¹ := by
  have hcomp_deg : ((binomPoly u).comp (X - C (N : ℚ))).natDegree = u := by
    rw [Polynomial.natDegree_comp, binomPoly_natDegree, Polynomial.natDegree_X_sub_C, mul_one]
  have hcomp_lc : ((binomPoly u).comp (X - C (N : ℚ))).leadingCoeff = (u.factorial : ℚ)⁻¹ := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; norm_num),
      binomPoly_leadingCoeff, (Polynomial.monic_X_sub_C _).leadingCoeff, one_pow, mul_one]
  have hk_deg : (rodriguesKernel N u).natDegree = 2 * u := by
    rw [rodriguesKernel, Polynomial.natDegree_mul, binomPoly_natDegree, hcomp_deg]
    · omega
    · intro h0; have := binomPoly_leadingCoeff u; rw [h0, Polynomial.leadingCoeff_zero] at this
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)) this.symm
    · intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hcomp_lc
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)) hcomp_lc.symm
  have hk_lc : (rodriguesKernel N u).leadingCoeff = ((u.factorial : ℚ)⁻¹) ^ 2 := by
    rw [rodriguesKernel, Polynomial.leadingCoeff_mul, binomPoly_leadingCoeff, hcomp_lc, sq]
  have hiter : ∀ k ≤ u,
      (fwdDiff^[k] (rodriguesKernel N u)).natDegree = 2 * u - k ∧
        (fwdDiff^[k] (rodriguesKernel N u)).leadingCoeff =
          (((2 * u).descFactorial k : ℚ)) * ((u.factorial : ℚ)⁻¹) ^ 2 := by
    intro k
    induction k with
    | zero => intro _; simp [hk_deg, hk_lc]
    | succ k ih =>
      intro hk
      obtain ⟨hd, hl⟩ := ih (by omega)
      have hd' : (fwdDiff^[k] (rodriguesKernel N u)).natDegree = (2 * u - (k + 1)) + 1 := by omega
      obtain ⟨hd1, hl1⟩ := fwdDiff_deg_and_lc hd'
      refine ⟨by rw [Function.iterate_succ_apply']; exact hd1, ?_⟩
      rw [Function.iterate_succ_apply', hl1, hl, Nat.descFactorial_succ]
      have hcast : ((2 * u - (k + 1) + 1 : ℕ) : ℚ) = ((2 * u - k : ℕ) : ℚ) := by
        congr 1; omega
      rw [hcast, Nat.cast_mul]; ring
  obtain ⟨hd_u, hl_u⟩ := hiter u le_rfl
  have hch_pos : (0 : ℚ) < (Nat.choose (2 * u) u : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hinv_ne : ((Nat.choose (2 * u) u : ℚ)⁻¹) ≠ 0 := inv_ne_zero hch_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [rodriguesPoly, Polynomial.natDegree_C_mul hinv_ne, hd_u]; omega
  · rw [rodriguesPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hl_u,
      Nat.choose_eq_descFactorial_div_factorial]
    have hdvd : u.factorial ∣ (2 * u).descFactorial u := Nat.factorial_dvd_descFactorial _ _
    have hfac_ne : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    have hdesc_ne : ((2 * u).descFactorial u : ℚ) ≠ 0 := by
      have : 0 < (2 * u).descFactorial u := Nat.descFactorial_pos.mpr (by omega)
      exact (Nat.cast_pos.mpr this).ne'
    rw [Nat.cast_div hdvd hfac_ne]
    field_simp [hfac_ne, hdesc_ne]

/-- Hockey-stick / Chu-Vandermonde identity:
`∑_{j=0}^M C(j, a) * C(M - j, b) = C(M + 1, a + b + 1)`. -/
private lemma sum_choose_mul_choose (M a b : ℕ) :
    ∑ j ∈ Finset.range (M + 1), Nat.choose j a * Nat.choose (M - j) b =
      Nat.choose (M + 1) (a + b + 1) := by
  induction M generalizing b with
  | zero =>
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b =>
        simp [Nat.choose_eq_zero_of_lt (show 1 < b + 1 + 1 by omega)]
    | succ a =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < a + 1 + b + 1 by omega)]
  | succ M ih =>
    cases b with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      rw [Finset.sum_range_succ]
      have hih := ih 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at hih
      rw [hih, add_comm, ← Nat.choose_succ_succ]
    | succ b =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hsplit :
          ∑ j ∈ Finset.range (M + 1), Nat.choose j a * Nat.choose (M + 1 - j) (b + 1) =
            (∑ j ∈ Finset.range (M + 1), Nat.choose j a * Nat.choose (M - j) b) +
              ∑ j ∈ Finset.range (M + 1), Nat.choose j a * Nat.choose (M - j) (b + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : M + 1 - j = (M - j) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add]
      rw [hsplit, ih b, ih (b + 1)]
      have hidx : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [hidx, ← Nat.choose_succ_succ]

/-- One-step summation by parts for `fwdDiff` / `bwdDiff`. -/
private lemma sum_mul_fwdDiff {N : ℕ} (g h : ℚ[X])
    (h0 : h.eval (0 : ℚ) = 0) (hN : h.eval (N : ℚ) = 0) :
    ∑ j ∈ Finset.range N, g.eval (j : ℚ) * (fwdDiff h).eval (j : ℚ) =
      -∑ j ∈ Finset.range N, (bwdDiff g).eval (j : ℚ) * h.eval (j : ℚ) := by
  have h1 :
      ∑ j ∈ Finset.range N, g.eval (j : ℚ) * (fwdDiff h).eval (j : ℚ) =
        (∑ j ∈ Finset.range N, g.eval (j : ℚ) * h.eval ((j + 1 : ℕ) : ℚ)) -
          ∑ j ∈ Finset.range N, g.eval (j : ℚ) * h.eval (j : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      rw [eval_fwdDiff]; push_cast; ring
  have h2 :
      ∑ j ∈ Finset.range N, (bwdDiff g).eval (j : ℚ) * h.eval (j : ℚ) =
        (∑ j ∈ Finset.range N, g.eval (j : ℚ) * h.eval (j : ℚ)) -
          ∑ j ∈ Finset.range N, g.eval ((j : ℚ) - 1) * h.eval (j : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [eval_bwdDiff]; ring
  have h3 :
      ∑ j ∈ Finset.range N, g.eval (j : ℚ) * h.eval ((j + 1 : ℕ) : ℚ) =
        ∑ j ∈ Finset.range N, g.eval ((j : ℚ) - 1) * h.eval (j : ℚ) := by
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.cast_zero, h0, mul_zero, add_zero, hN]
      refine Finset.sum_congr rfl fun j _ => by
        push_cast; ring_nf
  rw [h1, h2, h3]; ring

/-- Exact `ℓ²`-norm of the discrete Rodrigues Legendre polynomial `rodriguesPoly N u`. -/
theorem rodriguesPoly_sum_sq_eq (N u : ℕ) :
    ∑ j ∈ Finset.range N, ((rodriguesPoly N u).eval (j : ℚ)) ^ 2 =
      (Nat.choose (N + u) (2 * u + 1) : ℚ) / (Nat.choose (2 * u) u : ℚ) := by
  have hiter_parts : ∀ k ≤ u, ∀ g : ℚ[X],
      ∑ j ∈ Finset.range N,
          g.eval (j : ℚ) * (fwdDiff^[u] (rodriguesKernel N u)).eval (j : ℚ) =
        (-1 : ℚ) ^ k * ∑ j ∈ Finset.range N,
          (bwdDiff^[k] g).eval (j : ℚ) *
            (fwdDiff^[u - k] (rodriguesKernel N u)).eval (j : ℚ) := by
    intro k hk
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [ih (by omega) g]
      have hsub : u - k = (u - (k + 1)) + 1 := by omega
      have hstep :
          ∑ j ∈ Finset.range N,
              (bwdDiff^[k] g).eval (j : ℚ) *
                (fwdDiff^[u - k] (rodriguesKernel N u)).eval (j : ℚ) =
            -∑ j ∈ Finset.range N,
              (bwdDiff^[k + 1] g).eval (j : ℚ) *
                (fwdDiff^[u - (k + 1)] (rodriguesKernel N u)).eval (j : ℚ) := by
        rw [hsub, Function.iterate_succ_apply', Function.iterate_succ_apply']
        refine sum_mul_fwdDiff _ _ ?_ ?_
        · rw [eval_fwdDiff_iter]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hru : r < u := by
            have := Finset.mem_range.mp hr; omega
          simp only [zero_add]
          rw [rodriguesKernel_eval_zero_left hru, mul_zero]
        · rw [eval_fwdDiff_iter]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hru : r < u := by
            have := Finset.mem_range.mp hr; omega
          have heq : (N : ℚ) + (r : ℚ) = ((N + r : ℕ) : ℚ) := by push_cast; ring
          rw [heq, rodriguesKernel_eval_zero_right (by omega) (by omega), mul_zero]
      rw [hstep, pow_succ]; ring
  have hsq :
      ∑ j ∈ Finset.range N, ((rodriguesPoly N u).eval (j : ℚ)) ^ 2 =
        (Nat.choose (2 * u) u : ℚ)⁻¹ *
          ∑ j ∈ Finset.range N,
            (rodriguesPoly N u).eval (j : ℚ) *
              (fwdDiff^[u] (rodriguesKernel N u)).eval (j : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rodriguesPoly, Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [hsq, hiter_parts u le_rfl (rodriguesPoly N u)]
  obtain ⟨hdeg, hlc⟩ := rodriguesPoly_deg_and_lc N u
  rw [bwdDiff_iter_const hdeg, hlc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)),
    Nat.sub_self, Function.iterate_zero_apply]
  simp only [Polynomial.eval_C, one_mul]
  have hker :
      (-1 : ℚ) ^ u * ∑ j ∈ Finset.range N, (rodriguesKernel N u).eval (j : ℚ) =
        (Nat.choose (N + u) (2 * u + 1) : ℚ) := by
    have hterm : ∀ j ∈ Finset.range N,
        (-1 : ℚ) ^ u * (rodriguesKernel N u).eval (j : ℚ) =
          (Nat.choose j u : ℚ) * (Nat.choose (N - 1 + u - j) u : ℚ) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      rw [rodriguesKernel, Polynomial.eval_mul, eval_binomPoly_nat, Polynomial.eval_comp,
        binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod :
          (-1 : ℚ) ^ u * ∏ a ∈ Finset.range u, ((j : ℚ) - (N : ℚ) - (a : ℚ)) =
            ∏ a ∈ Finset.range u, (((N - 1 + u - j : ℕ) : ℚ) - (a : ℚ)) := by
        rw [← Finset.prod_range_reflect (fun a => (((N - 1 + u - j : ℕ) : ℚ) - (a : ℚ))) u]
        have hneg : (-1 : ℚ) ^ u = ∏ _a ∈ Finset.range u, (-1 : ℚ) := by simp
        rw [hneg, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a ha => ?_
        have hau : a < u := Finset.mem_range.mp ha
        rw [Nat.cast_sub (by omega : a ≤ u - 1), Nat.cast_sub (by omega : 1 ≤ u),
          Nat.cast_sub (by omega : j ≤ N - 1 + u), Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N)]
        push_cast; ring
      have hev2 :
          (∏ a ∈ Finset.range u, (X - C (a : ℚ)).eval ((X - C (N : ℚ)).eval (j : ℚ))) =
            ∏ a ∈ Finset.range u, ((j : ℚ) - (N : ℚ) - (a : ℚ)) := by
        refine Finset.prod_congr rfl fun a _ => by simp
      rw [hev2]
      have hstep :
          (-1 : ℚ) ^ u * ((Nat.choose j u : ℚ) * ((u.factorial : ℚ)⁻¹ *
              ∏ a ∈ Finset.range u, ((j : ℚ) - (N : ℚ) - (a : ℚ)))) =
            (Nat.choose j u : ℚ) * ((u.factorial : ℚ)⁻¹ *
              ((-1 : ℚ) ^ u * ∏ a ∈ Finset.range u, ((j : ℚ) - (N : ℚ) - (a : ℚ)))) := by ring
      rw [hstep, hprod]
      have hbi : (u.factorial : ℚ)⁻¹ *
            ∏ a ∈ Finset.range u, (((N - 1 + u - j : ℕ) : ℚ) - (a : ℚ)) =
          (Nat.choose (N - 1 + u - j) u : ℚ) := by
        rw [← eval_binomPoly_nat u (N - 1 + u - j), binomPoly, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun a _ => by simp
      rw [hbi]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    | succ N' =>
      have hpad :
          ∑ j ∈ Finset.range (N' + 1),
              Nat.choose j u * Nat.choose (N' + u - j) u =
            ∑ j ∈ Finset.range (N' + u + 1),
              Nat.choose j u * Nat.choose (N' + u - j) u := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_)
        have hjlt : N' + u - j < u := by
          have := Finset.mem_range.mp hj1
          have : ¬(j < N' + 1) := fun h => hj2 (Finset.mem_range.mpr h)
          omega
        rw [Nat.choose_eq_zero_of_lt hjlt, mul_zero]
      have hnat :
          ∑ j ∈ Finset.range (N' + 1),
              (Nat.choose j u : ℚ) * (Nat.choose (N' + 1 - 1 + u - j) u : ℚ) =
            ((∑ j ∈ Finset.range (N' + 1),
              Nat.choose j u * Nat.choose (N' + u - j) u : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hnat, hpad, sum_choose_mul_choose]
      have heq1 : N' + u + 1 = N' + 1 + u := by omega
      have heq2 : u + u + 1 = 2 * u + 1 := by omega
      rw [heq1, heq2]
  rw [hker, inv_mul_eq_div]

private lemma descFactorial_succ_succ (n m : ℕ) :
    (n + 1).descFactorial (m + 1) = (n + 1) * n.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have hsub : n + 1 - (m + 1) = n - m := by omega
    rw [hsub]; ring

/-- Upper bound `∑_{j=0}^{N-1} Q_u(j)^2 ≤ (u!)^2 / ((2u)! (2u+1)!) * N^(2u+1)`. -/
theorem rodriguesPoly_sum_sq_le (N u : ℕ) :
    ∑ j ∈ Finset.range N, (Rat.cast ((rodriguesPoly N u).eval (j : ℚ)) : ℝ) ^ 2 ≤
      ((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
        (N : ℝ) ^ (2 * u + 1) := by
  have hq := rodriguesPoly_sum_sq_eq N u
  have hr : ∑ j ∈ Finset.range N, (Rat.cast ((rodriguesPoly N u).eval (j : ℚ)) : ℝ) ^ 2 =
      (Nat.choose (N + u) (2 * u + 1) : ℝ) / (Nat.choose (2 * u) u : ℝ) := by
    have h1 := congrArg (Rat.cast (K := ℝ)) hq
    simpa using h1
  rw [hr]
  have hch2u : (Nat.choose (2 * u) u : ℝ) =
      ((2 * u).factorial : ℝ) / ((u.factorial : ℝ) ^ 2) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show u ≤ 2 * u by omega)
    have h2 : 2 * u - u = u := by omega
    rw [h2] at h1
    have h1r : (Nat.choose (2 * u) u : ℝ) * (u.factorial : ℝ) * (u.factorial : ℝ) =
        ((2 * u).factorial : ℝ) := by exact_mod_cast h1
    have hpos : (0 : ℝ) < (u.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos u)
    field_simp [hpos.ne']
    linarith
  have hdesc_le : ((N + u).descFactorial (2 * u + 1) : ℝ) ≤ (N : ℝ) ^ (2 * u + 1) := by
    by_cases hNu : N < u + 1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      positivity
    · push Not at hNu
      have hprod : ∀ k ≤ u,
          ((N + k).descFactorial (2 * k + 1) : ℝ) ≤ (N : ℝ) ^ (2 * k + 1) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 : (N + (k + 1)).descFactorial (2 * (k + 1) + 1) =
              (N + k + 1) * ((N + k).descFactorial (2 * k + 1)) * (N - (k + 1)) := by
            have ha : (N + (k + 1)).descFactorial (2 * k + 2) =
                (N + k + 1) * (N + k).descFactorial (2 * k + 1) := by
              rw [show N + (k + 1) = (N + k) + 1 by omega,
                show 2 * k + 2 = (2 * k + 1) + 1 by omega, descFactorial_succ_succ]
            have hb : (N + (k + 1)).descFactorial (2 * (k + 1) + 1) =
                (N + (k + 1) - (2 * k + 2)) * (N + (k + 1)).descFactorial (2 * k + 2) := by
              rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.descFactorial_succ]
            rw [hb, ha]
            have hc : N + (k + 1) - (2 * k + 2) = N - (k + 1) := by omega
            rw [hc]; ring
          rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k + 1 ≤ N)]
          have hpair : ((N + k + 1 : ℕ) : ℝ) * ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ 2 := by
            push_cast; nlinarith
          have hih := ih (by omega)
          have hnn : 0 ≤ ((N + k).descFactorial (2 * k + 1) : ℝ) := Nat.cast_nonneg _
          calc ((N + k + 1 : ℕ) : ℝ) * ((N + k).descFactorial (2 * k + 1) : ℝ) *
                  ((N : ℝ) - ((k + 1 : ℕ) : ℝ))
              = (((N + k + 1 : ℕ) : ℝ) * ((N : ℝ) - ((k + 1 : ℕ) : ℝ))) *
                  ((N + k).descFactorial (2 * k + 1) : ℝ) := by ring
            _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * k + 1) :=
                mul_le_mul hpair hih hnn (by positivity)
            _ = (N : ℝ) ^ (2 * (k + 1) + 1) := by rw [← pow_add]; congr 1; omega
      exact hprod u le_rfl
  have hch_le : (Nat.choose (N + u) (2 * u + 1) : ℝ) ≤
      (N : ℝ) ^ (2 * u + 1) / ((2 * u + 1).factorial : ℝ) := by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact div_le_div_of_nonneg_right hdesc_le (Nat.cast_nonneg _)
  rw [hch2u]
  have hfac1 : (0 : ℝ) < (u.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos u)
  have hfac2 : (0 : ℝ) < ((2 * u).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac3 : (0 : ℝ) < ((2 * u + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv : (Nat.choose (N + u) (2 * u + 1) : ℝ) /
      (((2 * u).factorial : ℝ) / (u.factorial : ℝ) ^ 2) =
      (Nat.choose (N + u) (2 * u + 1) : ℝ) * ((u.factorial : ℝ) ^ 2 / ((2 * u).factorial : ℝ)) := by
    field_simp [hfac1.ne', hfac2.ne']
  rw [hdiv]
  calc (Nat.choose (N + u) (2 * u + 1) : ℝ) * ((u.factorial : ℝ) ^ 2 / ((2 * u).factorial : ℝ))
      ≤ ((N : ℝ) ^ (2 * u + 1) / ((2 * u + 1).factorial : ℝ)) *
          ((u.factorial : ℝ) ^ 2 / ((2 * u).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hch_le (by positivity)
    _ = ((u.factorial : ℝ) ^ 2 / (((2 * u).factorial : ℝ) * ((2 * u + 1).factorial : ℝ))) *
          (N : ℝ) ^ (2 * u + 1) := by ring

/-- Express `rodriguesPoly N u` as `binomPoly u + ∑_{r < u} c_r * binomPoly r`. -/
theorem exists_rodriguesPoly_eq_binomPoly_add (N u : ℕ) :
    ∃ c : ℕ → ℚ,
      rodriguesPoly N u = binomPoly u + ∑ r ∈ Finset.range u, C (c r) * binomPoly r := by
  have haux : ∀ k : ℕ, ∀ p : ℚ[X], p.natDegree < k →
      ∃ c : ℕ → ℚ, p = ∑ r ∈ Finset.range k, C (c r) * binomPoly r := by
    intro k
    induction k with
    | zero => intro p hp; omega
    | succ k ih =>
      intro p hp
      by_cases hdeg : p.natDegree < k
      · obtain ⟨c, hc⟩ := ih p hdeg
        refine ⟨fun r => if r = k then 0 else c r, ?_⟩
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte, map_zero, zero_mul, add_zero]
        rw [hc]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≠ k := (Finset.mem_range.mp hr).ne
        simp [hrk]
      · have hkeq : p.natDegree = k := by omega
        set α := p.leadingCoeff * (k.factorial : ℚ)
        set q := p - C α * binomPoly k
        have hq_deg : q.natDegree < k ∨ q = 0 := by
          by_cases hq0 : q = 0
          · exact Or.inr hq0
          · left
            have hle : q.natDegree ≤ k :=
              (Polynomial.natDegree_sub_le _ _).trans (max_le hkeq.le
                ((Polynomial.natDegree_C_mul_le _ _).trans (binomPoly_natDegree k).le))
            refine hle.lt_of_ne fun hqk => ?_
            have hck : q.coeff k = 0 := by
              rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
                show (binomPoly k).coeff k = (binomPoly k).leadingCoeff by
                  rw [Polynomial.leadingCoeff, binomPoly_natDegree],
                binomPoly_leadingCoeff,
                show p.coeff k = p.leadingCoeff by rw [Polynomial.leadingCoeff, hkeq]]
              simp only [α]
              have hfac_ne : (k.factorial : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp [hfac_ne]; ring
            have hne := Polynomial.leadingCoeff_ne_zero.mpr hq0
            rw [Polynomial.leadingCoeff, hqk] at hne
            exact hne hck
        rcases hq_deg with hqlt | hq0
        · obtain ⟨c, hc⟩ := ih q hqlt
          refine ⟨fun r => if r = k then α else c r, ?_⟩
          rw [Finset.sum_range_succ]
          simp only [↓reduceIte]
          have hsum : ∑ r ∈ Finset.range k, C (if r = k then α else c r) * binomPoly r = q := by
            rw [hc]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_range.mp hr).ne
            simp [hrk]
          rw [hsum]; simp [q]
        · refine ⟨fun r => if r = k then α else 0, ?_⟩
          rw [Finset.sum_range_succ]
          simp only [↓reduceIte]
          have hsum :
              ∑ r ∈ Finset.range k, C (if r = k then α else (0 : ℚ)) * binomPoly r = 0 := by
            refine Finset.sum_eq_zero fun r hr => ?_
            have hrk : r ≠ k := (Finset.mem_range.mp hr).ne
            simp [hrk]
          rw [hsum, zero_add]
          exact sub_eq_zero.mp hq0
  set diff := rodriguesPoly N u - binomPoly u
  by_cases hd0 : diff = 0
  · refine ⟨fun _ => 0, ?_⟩
    simp [sub_eq_zero.mp hd0]
  · obtain ⟨hdegQ, hlcQ⟩ := rodriguesPoly_deg_and_lc N u
    have hlt : diff.natDegree < u := by
      have hle : diff.natDegree ≤ u :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hdegQ.le (binomPoly_natDegree u).le)
      refine hle.lt_of_ne fun heq => ?_
      have hcu : diff.coeff u = 0 := by
        rw [Polynomial.coeff_sub,
          show (rodriguesPoly N u).coeff u = (rodriguesPoly N u).leadingCoeff by
            rw [Polynomial.leadingCoeff, hdegQ],
          show (binomPoly u).coeff u = (binomPoly u).leadingCoeff by
            rw [Polynomial.leadingCoeff, binomPoly_natDegree],
          hlcQ, binomPoly_leadingCoeff, sub_self]
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hd0
      rw [Polynomial.leadingCoeff, heq] at hne
      exact hne hcu
    obtain ⟨c, hc⟩ := haux u diff hlt
    exact ⟨c, by rw [← hc]; simp [diff]⟩

end PaperLib.NumberField.Voutier
