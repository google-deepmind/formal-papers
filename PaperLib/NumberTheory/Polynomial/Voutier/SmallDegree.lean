/-
Copyright (c) 2026 PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib Contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Voutier's Corollary 2 for Small Reciprocal Degrees `d ∈ {4, 6, 8}`

This module proves Voutier's Corollary 2 lower bound `2 / (log (3 * d)) ^ 3 < log M(α)` under
standard Lean axioms for every nontorsion reciprocal unit `α` of degree `d ∈ {4, 6, 8}`:

1. **Newton's power-sum identities** proved directly by induction on the multiset of complex roots.
2. **Reciprocal power-sum bound**: via superadditivity of `x ↦ exp (k * x) + exp (-(k * x)) - 2`
   on `[0, ∞)`, every monic reciprocal polynomial `f` of degree `d` satisfies
   `|s_k| ≤ d - 2 + M(α) ^ k + M(α) ^ (-k)` for all `k ≥ 1`.
3. **Finite kernel-verified elimination**: for `d ∈ {4, 6, 8}` (`M_4 = 57/50`, `M_6 = 109/100`,
   `M_8 = 213/200`), the Newton recurrence with `|s_k| ≤ B_{d,k}` (`1 ≤ k ≤ 24`) leaves only
   12 / 35 / 97 explicit products of cyclotomic polynomials `Φ_n` (`deg Φ_n ≤ 8`),
   forcing `IsOfFinOrder α`, contradiction.

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, `doi:10.4064/aa-74-1-81-95`.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace PaperLib.NumberField.Voutier

/-! ### Part 1: Newton's Power-Sum Identities -/

/-- Top-indexed coefficient `a_j = f.coeff (f.natDegree - j)` for `j ≤ f.natDegree`, else `0`. -/
private def topCoeff (f : ℤ[X]) (j : ℕ) : ℤ :=
  if j ≤ f.natDegree then f.coeff (f.natDegree - j) else 0

/-- Integer power sums `s_k` defined recursively from `topCoeff f` via Newton's identities. -/
private def intPowerSum (f : ℤ[X]) : ℕ → ℤ
  | 0 => f.natDegree
  | k + 1 =>
      -((k + 1 : ℤ) * topCoeff f (k + 1) +
        ∑ j ∈ Finset.range k, topCoeff f (j + 1) * intPowerSum f (k - j))

/-- Top-indexed coefficient of a complex polynomial `g` relative to degree `n`. -/
private def cTopCoeff (g : ℂ[X]) (n j : ℕ) : ℂ :=
  if j ≤ n then g.coeff (n - j) else 0

/-- Newton's power-sum identity for the polynomial `∏_{r ∈ R} (X - r)` over `ℂ`, proved by
induction on the multiset `R`. -/
private lemma newton_powerSum_multiset (R : Multiset ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Finset.range k,
          cTopCoeff (R.map fun r => X - C r).prod R.card j *
            (R.map fun r => r ^ (k - j)).sum +
        (k : ℂ) * cTopCoeff (R.map fun r => X - C r).prod R.card k = 0 := by
  induction R using Multiset.induction with
  | empty =>
    intro k hk
    have h0 : ∀ j : ℕ, 1 ≤ j → cTopCoeff (1 : ℂ[X]) 0 j = 0 := by
      intro j hj; simp [cTopCoeff, show ¬j ≤ 0 by omega]
    simp [h0 k hk]
  | cons z R ih =>
    set g := (R.map fun r => X - C r).prod
    set n := R.card
    have hg' : ((z ::ₘ R).map fun r => X - C r).prod = (X - C z) * g := by simp [g]
    have hn' : (z ::ₘ R).card = n + 1 := Multiset.card_cons z R
    have hcoeff : ∀ j : ℕ,
        cTopCoeff ((X - C z) * g) (n + 1) j =
          cTopCoeff g n j - z * (if j = 0 then 0 else cTopCoeff g n (j - 1)) := by
      intro j
      rcases j with _ | j
      · have hmon : g.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun r _ =>
          Polynomial.monic_X_sub_C r
        have hdeg_eq : g.natDegree = n := by
          have h1 := Polynomial.natDegree_multiset_prod_of_monic (R.map fun r => X - C r)
            (fun p hp => by
              rcases Multiset.mem_map.mp hp with ⟨r, _, rfl⟩; exact Polynomial.monic_X_sub_C r)
          simp [g, n]
        have hmon' : ((X - C z) * g).Monic := (Polynomial.monic_X_sub_C z).mul hmon
        have hdeg' : ((X - C z) * g).natDegree = n + 1 := by
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hmon.ne_zero,
            Polynomial.natDegree_X_sub_C, hdeg_eq]; omega
        simp only [cTopCoeff, Nat.zero_le, ↓reduceIte, Nat.sub_zero, sub_zero, mul_zero]
        rw [← hdeg', hmon'.coeff_natDegree, ← hdeg_eq, hmon.coeff_natDegree]
      · simp only [cTopCoeff, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hj : j + 1 ≤ n
        · have hsub : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
          have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
          simp only [show j + 1 ≤ n + 1 by omega, hj, show j ≤ n by omega, ↓reduceIte]
          rw [hsub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
            ← hsub2]
        · by_cases hjeq : j = n
          · subst hjeq
            simp only [le_refl, show ¬(n + 1 ≤ n) by omega, ↓reduceIte, Nat.sub_self, sub_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]
          · simp only [show ¬(j + 1 ≤ n + 1) by omega, hj, show ¬(j ≤ n) by omega,
              ↓reduceIte]
            ring
    intro k hk
    rw [hg', hn']
    set a := fun j => cTopCoeff g n j
    set p := fun m => (R.map fun r => r ^ m).sum
    have hsum_split :
        ∑ j ∈ Finset.range k,
            cTopCoeff ((X - C z) * g) (n + 1) j * ((z ::ₘ R).map fun r => r ^ (k - j)).sum =
          (∑ j ∈ Finset.range k, a j * p (k - j)) -
            z * (∑ j ∈ Finset.range (k - 1), a j * p (k - 1 - j)) +
            (∑ j ∈ Finset.range k, a j * z ^ (k - j)) -
            z * (∑ j ∈ Finset.range (k - 1), a j * z ^ (k - 1 - j)) := by
      have hterm : ∀ j ∈ Finset.range k,
          cTopCoeff ((X - C z) * g) (n + 1) j * ((z ::ₘ R).map fun r => r ^ (k - j)).sum =
            a j * p (k - j) + a j * z ^ (k - j) -
              z * (if j = 0 then 0 else a (j - 1) * p (k - j)) -
              z * (if j = 0 then 0 else a (j - 1) * z ^ (k - j)) := by
        intro j _
        rw [hcoeff j]
        have hp' : ((z ::ₘ R).map fun r => r ^ (k - j)).sum = z ^ (k - j) + p (k - j) := by
          simp [p]
        rw [hp']
        by_cases hj0 : j = 0 <;> simp [hj0] <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hshift1 :
          (∑ j ∈ Finset.range k, if j = 0 then (0 : ℂ) else a (j - 1) * p (k - j)) =
            ∑ j ∈ Finset.range (k - 1), a j * p (k - 1 - j) := by
        cases k with
        | zero => omega
        | succ m =>
          rw [Finset.sum_range_succ']
          simp [Nat.succ_sub_succ]
      have hshift2 :
          (∑ j ∈ Finset.range k, if j = 0 then (0 : ℂ) else a (j - 1) * z ^ (k - j)) =
            ∑ j ∈ Finset.range (k - 1), a j * z ^ (k - 1 - j) := by
        cases k with
        | zero => omega
        | succ m =>
          rw [Finset.sum_range_succ']
          simp [Nat.succ_sub_succ]
      rw [hshift1, hshift2]
      ring
    have htele :
        (∑ j ∈ Finset.range k, a j * z ^ (k - j)) -
          z * (∑ j ∈ Finset.range (k - 1), a j * z ^ (k - 1 - j)) =
          z * a (k - 1) := by
      cases k with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ, show m + 1 - m = 1 by omega, pow_one, Finset.mul_sum]
        have hcongr :
            ∑ j ∈ Finset.range m, a j * z ^ (m + 1 - j) =
              ∑ j ∈ Finset.range m, z * (a j * z ^ (m - j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hcongr]
        simp only [Nat.add_sub_cancel]
        ring
    rw [hsum_split, hcoeff k]
    simp only [show k ≠ 0 by omega, ↓reduceIte]
    have hih_k := ih k hk
    change (∑ j ∈ Finset.range k, a j * p (k - j)) + (k : ℂ) * a k = 0 at hih_k
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero,
        Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul] at hih_k ⊢
      linear_combination hih_k
    · have hih_km1 := ih (k - 1) (by omega)
      change (∑ j ∈ Finset.range (k - 1), a j * p (k - 1 - j)) +
        ((k - 1 : ℕ) : ℂ) * a (k - 1) = 0 at hih_km1
      have hk1_cast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hk1_cast] at hih_km1
      linear_combination hih_k - z * hih_km1 + htele

private lemma card_roots_map_complex (f : ℤ[X]) :
    (f.map (Int.castRingHom ℂ)).roots.card = f.natDegree := by
  rw [← (IsAlgClosed.splits (f.map (Int.castRingHom ℂ))).natDegree_eq_card_roots]
  exact Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int f

/-- For a monic integer polynomial `f`, `intPowerSum f k` equals the sum of the `k`-th powers
of its complex roots for every `k ≥ 1`. -/
private lemma intPowerSum_eq_sum_roots_pow {f : ℤ[X]} (hf : f.Monic) {k : ℕ} (hk : 1 ≤ k) :
    ((intPowerSum f k : ℤ) : ℂ) =
      ((f.map (Int.castRingHom ℂ)).roots.map fun r => r ^ k).sum := by
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  set R : Multiset ℂ := fC.roots
  have hcard : R.card = f.natDegree := card_roots_map_complex f
  have hfC_prod : (R.map fun r => X - C r).prod = fC :=
    ((IsAlgClosed.splits fC).eq_prod_roots_of_monic (hf.map _)).symm
  have htop : ∀ j : ℕ, cTopCoeff fC R.card j = (topCoeff f j : ℂ) := by
    intro j
    simp only [cTopCoeff, topCoeff, hcard]
    split_ifs <;> simp [fC]
  have htop0 : (topCoeff f 0 : ℂ) = 1 := by
    simp [topCoeff, hf.coeff_natDegree]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      have hnewt := newton_powerSum_multiset R (m + 1) (by omega)
      rw [hfC_prod] at hnewt
      have hsplit :
          ∑ j ∈ Finset.range (m + 1),
              cTopCoeff fC R.card j * (R.map fun r => r ^ (m + 1 - j)).sum =
            cTopCoeff fC R.card 0 * (R.map fun r => r ^ (m + 1)).sum +
              ∑ j ∈ Finset.range m,
                cTopCoeff fC R.card (j + 1) * (R.map fun r => r ^ (m - j)).sum := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ, add_comm]
      rw [hsplit, htop 0, htop0, one_mul, htop (m + 1)] at hnewt
      have hrange :
          ∑ j ∈ Finset.range m, cTopCoeff fC R.card (j + 1) * (R.map fun r => r ^ (m - j)).sum =
            ∑ j ∈ Finset.range m,
              (topCoeff f (j + 1) : ℂ) * ((intPowerSum f (m - j) : ℤ) : ℂ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        rw [htop (j + 1), ih (m - j) (by omega) (by omega)]
      rw [hrange] at hnewt
      rw [intPowerSum]
      push_cast at hnewt ⊢
      linear_combination -hnewt

/-! ### Part 2: Superadditivity and Reciprocal Power-Sum Bound -/

/-- Superadditivity of `h(x) = exp (k * x) + exp (-(k * x)) - 2` on `[0, ∞)`. -/
private lemma cosh_sub_two_superadd {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.exp ((k : ℝ) * x) + Real.exp (-((k : ℝ) * x)) - 2) +
        (Real.exp ((k : ℝ) * y) + Real.exp (-((k : ℝ) * y)) - 2) ≤
      Real.exp ((k : ℝ) * (x + y)) + Real.exp (-((k : ℝ) * (x + y))) - 2 := by
  have h1 : 0 ≤ Real.exp ((k : ℝ) * x) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hx)]
  have h2 : 0 ≤ Real.exp ((k : ℝ) * y) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hy)]
  have h3 : 0 ≤ 1 + Real.exp (-((k : ℝ) * (x + y))) := by positivity
  have hprod : 0 ≤ (Real.exp ((k : ℝ) * x) - 1) * (Real.exp ((k : ℝ) * y) - 1) *
      (1 + Real.exp (-((k : ℝ) * (x + y)))) := mul_nonneg (mul_nonneg h1 h2) h3
  have hexp_add :
      Real.exp ((k : ℝ) * (x + y)) = Real.exp ((k : ℝ) * x) * Real.exp ((k : ℝ) * y) := by
    rw [mul_add, Real.exp_add]
  have hexp_neg : Real.exp (-((k : ℝ) * (x + y))) =
      Real.exp (-((k : ℝ) * x)) * Real.exp (-((k : ℝ) * y)) := by
    rw [mul_add, neg_add, Real.exp_add]
  have hinv_x : Real.exp ((k : ℝ) * x) * Real.exp (-((k : ℝ) * x)) = 1 := by
    rw [← Real.exp_add]; simp
  have hinv_y : Real.exp ((k : ℝ) * y) * Real.exp (-((k : ℝ) * y)) = 1 := by
    rw [← Real.exp_add]; simp
  have hxy : Real.exp ((k : ℝ) * x) * Real.exp ((k : ℝ) * y) *
      (Real.exp (-((k : ℝ) * x)) * Real.exp (-((k : ℝ) * y))) = 1 := by
    calc Real.exp ((k : ℝ) * x) * Real.exp ((k : ℝ) * y) *
            (Real.exp (-((k : ℝ) * x)) * Real.exp (-((k : ℝ) * y)))
        = (Real.exp ((k : ℝ) * x) * Real.exp (-((k : ℝ) * x))) *
            (Real.exp ((k : ℝ) * y) * Real.exp (-((k : ℝ) * y))) := by ring
      _ = 1 := by rw [hinv_x, hinv_y, mul_one]
  have hid :
      (Real.exp ((k : ℝ) * (x + y)) + Real.exp (-((k : ℝ) * (x + y))) - 2) -
        ((Real.exp ((k : ℝ) * x) + Real.exp (-((k : ℝ) * x)) - 2) +
          (Real.exp ((k : ℝ) * y) + Real.exp (-((k : ℝ) * y)) - 2)) =
        (Real.exp ((k : ℝ) * x) - 1) * (Real.exp ((k : ℝ) * y) - 1) *
          (1 + Real.exp (-((k : ℝ) * (x + y)))) := by
    rw [hexp_add, hexp_neg]
    linear_combination
      Real.exp (-((k : ℝ) * y)) * hinv_x + Real.exp (-((k : ℝ) * x)) * hinv_y - hxy
  linarith

private lemma multiset_sum_cosh_sub_two_le {k : ℕ} (S : Multiset ℝ)
    (hS : ∀ x ∈ S, 0 ≤ x) :
    (S.map fun x => Real.exp ((k : ℝ) * x) + Real.exp (-((k : ℝ) * x)) - 2).sum ≤
      Real.exp ((k : ℝ) * S.sum) + Real.exp (-((k : ℝ) * S.sum)) - 2 := by
  induction S using Multiset.induction with
  | empty => simp; norm_num
  | cons a S ih =>
    have ha : 0 ≤ a := hS a (Multiset.mem_cons_self a S)
    have hS' : ∀ x ∈ S, 0 ≤ x := fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have hsum_nn : 0 ≤ S.sum := Multiset.sum_nonneg hS'
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (add_le_add_right (ih hS') _).trans (cosh_sub_two_superadd ha hsum_nn)

/-- Monotonicity of `x ↦ x ^ k + x⁻¹ ^ k` on `[1, ∞)`. -/
private lemma pow_add_inv_pow_mono {k : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ k + a⁻¹ ^ k ≤ b ^ k + b⁻¹ ^ k := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1 : 0 ≤ b ^ k - a ^ k := sub_nonneg.mpr (pow_le_pow_left₀ ha_pos.le hab k)
  have h2 : 0 ≤ 1 - (a * b)⁻¹ ^ k := by
    have hab1 : 1 ≤ a * b := by nlinarith
    have hinv : (a * b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hab1
    have hpow : (a * b)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) hinv
    linarith
  have hba : b ^ k * b⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb_pos.ne', one_pow]
  have haa : a ^ k * a⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha_pos.ne', one_pow]
  have hab_inv : (a * b)⁻¹ ^ k = a⁻¹ ^ k * b⁻¹ ^ k := by rw [mul_inv, mul_pow]
  have hid :
      (b ^ k + b⁻¹ ^ k) - (a ^ k + a⁻¹ ^ k) = (b ^ k - a ^ k) * (1 - (a * b)⁻¹ ^ k) := by
    rw [hab_inv]
    linear_combination a⁻¹ ^ k * hba - b⁻¹ ^ k * haa
  nlinarith

/-- For a monic reciprocal polynomial `f` with `f.coeff 0 = 1` and `f = f.reverse`, the complex
roots multiset is invariant under inversion `r ↦ r⁻¹`. -/
private lemma roots_map_inv_eq_self_of_reciprocal {f : ℤ[X]} (hf : f.Monic) (hc0 : f.coeff 0 = 1)
    (hrec : f = f.reverse) :
    (f.map (Int.castRingHom ℂ)).roots.map (·⁻¹) = (f.map (Int.castRingHom ℂ)).roots := by
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hfC_monic : fC.Monic := hf.map _
  set R : Multiset ℂ := fC.roots
  have hcard : R.card = f.natDegree := card_roots_map_complex f
  have hfC_prod : fC = (R.map fun r => X - C r).prod :=
    (IsAlgClosed.splits fC).eq_prod_roots_of_monic hfC_monic
  have hno0 : ∀ r ∈ R, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hev : fC.eval 0 = 0 := (Polynomial.mem_roots hfC_monic.ne_zero).mp hr
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
    simp [fC, hc0] at hev
  have hprod_neg : (R.map fun r => -r).prod = 1 := by
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) hfC_prod
    have hf0 : fC.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; simp [fC, hc0]
    rw [hf0] at h0
    simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using h0.symm
  set g : ℂ[X] := (R.map fun r => X - C r⁻¹).prod
  have hg_eq : g = fC := by
    have heval : ∀ z : ℂ, z ≠ 0 → g.eval z = fC.eval z := by
      intro z hz
      have hfactor : (R.map fun r => -r).prod * g.eval z =
          (R.map fun r => 1 - r * z).prod := by
        simp only [g, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hmul : ∀ S : Multiset ℂ, (∀ r ∈ S, r ≠ 0) →
            (S.map fun r => -r).prod * (S.map fun r => z - r⁻¹).prod =
              (S.map fun r => 1 - r * z).prod := by
          intro S hS
          induction S using Multiset.induction with
          | empty => simp
          | cons a S ih =>
            have ha := hS a (Multiset.mem_cons_self a S)
            have hS' : ∀ r ∈ S, r ≠ 0 := fun r hr => hS r (Multiset.mem_cons_of_mem hr)
            simp only [Multiset.map_cons, Multiset.prod_cons]
            have hpair : (-a) * (z - a⁻¹) = 1 - a * z := by field_simp [ha]; ring
            calc (-a * (S.map fun r => -r).prod) * ((z - a⁻¹) * (S.map fun r => z - r⁻¹).prod)
                = ((-a) * (z - a⁻¹)) *
                    ((S.map fun r => -r).prod * (S.map fun r => z - r⁻¹).prod) := by ring
              _ = (1 - a * z) * (S.map fun r => 1 - r * z).prod := by rw [hpair, ih hS']
        exact hmul R hno0
      rw [hprod_neg, one_mul] at hfactor
      have hrev_eval : (R.map fun r => 1 - r * z).prod = z ^ f.natDegree * fC.eval z⁻¹ := by
        rw [hfC_prod, ← hcard]
        simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hpow : ∀ S : Multiset ℂ,
            (S.map fun r => 1 - r * z).prod = z ^ S.card * (S.map fun r => z⁻¹ - r).prod := by
          intro S
          induction S using Multiset.induction with
          | empty => simp
          | cons a S ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
            have h1 : 1 - a * z = z * (z⁻¹ - a) := by field_simp [hz]
            rw [ih, h1]; ring
        exact hpow R
      have hrec_eval : z ^ f.natDegree * fC.eval z⁻¹ = fC.eval z := by
        have h2 := @Polynomial.eval₂_reverse_mul_pow _ _ _ _ (Int.castRingHom ℂ) z⁻¹
          (invertibleOfNonzero (inv_ne_zero hz)) f
        rw [invOf_eq_inv, inv_inv, ← hrec] at h2
        have h3 : fC.eval z = eval₂ (Int.castRingHom ℂ) z f := by
          simp [fC, Polynomial.eval_map]
        have h4 : fC.eval z⁻¹ = eval₂ (Int.castRingHom ℂ) z⁻¹ f := by
          simp [fC, Polynomial.eval_map]
        rw [h3, h4, ← h2]
        calc z ^ f.natDegree * (eval₂ (Int.castRingHom ℂ) z f * z⁻¹ ^ f.natDegree)
            = eval₂ (Int.castRingHom ℂ) z f * (z * z⁻¹) ^ f.natDegree := by
              rw [mul_pow]; ring
          _ = eval₂ (Int.castRingHom ℂ) z f := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
      rw [hfactor, hrev_eval, hrec_eval]
    by_contra hne
    have hdiff_ne : g - fC ≠ 0 := sub_ne_zero.mpr hne
    have hinf : ({z : ℂ | z ≠ 0}).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ))
        (fun a b h => Nat.succ.inj (Nat.cast_injective h))
        (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hroots : ∀ z ∈ ({z : ℂ | z ≠ 0}), (g - fC).IsRoot z := fun z hz => by
      simp [Polynomial.IsRoot, heval z hz]
    exact hdiff_ne (Polynomial.eq_zero_of_infinite_isRoot (g - fC) (hinf.mono hroots))
  have hg_roots : g.roots = R.map (·⁻¹) := by
    have hmap : R.map (fun r => X - C r⁻¹) = (R.map (·⁻¹)).map (fun r => X - C r) := by
      simp [Multiset.map_map]
    rw [show g = ((R.map (·⁻¹)).map fun r => X - C r).prod by rw [← hmap],
      Polynomial.roots_multiset_prod_X_sub_C]
  rw [← hg_roots, hg_eq]

/-- **Reciprocal power-sum bound**: for a monic reciprocal `f = primitiveMinpoly α` of degree
`d ≥ 2` with `f.coeff 0 = 1` and `M(α) ≤ B`, every integer power sum `s_k = intPowerSum f k`
(`k ≥ 1`) satisfies `|s_k| ≤ d - 2 + B ^ k + B⁻¹ ^ k`. -/
private theorem abs_intPowerSum_le_of_reciprocal {F : Type*} [Field F] [CharZero F] {α : F}
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : (TauCeti.primitiveMinpoly α).coeff 0 = 1)
    (hrec : TauCeti.primitiveMinpoly α = (TauCeti.primitiveMinpoly α).reverse)
    {B : ℝ} (hB : TauCeti.mahlerMeasure α ≤ B) {k : ℕ} (hk : 1 ≤ k) :
    (|(intPowerSum (TauCeti.primitiveMinpoly α) k : ℝ)|) ≤
      ((TauCeti.primitiveMinpoly α).natDegree : ℝ) - 2 + B ^ k + B⁻¹ ^ k := by
  set f := TauCeti.primitiveMinpoly α
  set fC : ℂ[X] := f.map (Int.castRingHom ℂ)
  have hf_monic : f.Monic := hlc
  have hfC_monic : fC.Monic := hf_monic.map _
  set R : Multiset ℂ := fC.roots
  have hcard : R.card = f.natDegree := card_roots_map_complex f
  have hRinv : R.map (·⁻¹) = R := roots_map_inv_eq_self_of_reciprocal hf_monic hc0 hrec
  have hno0 : ∀ r ∈ R, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hev : fC.eval 0 = 0 := (Polynomial.mem_roots hfC_monic.ne_zero).mp hr
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hev
    simp [fC, hc0] at hev
  -- Step 1: `2 * |s_k| ≤ ∑_{r ∈ R} (‖r‖^k + ‖r‖⁻¹^k)`.
  have hsk_eq : ((intPowerSum f k : ℤ) : ℂ) = (R.map fun r => r ^ k).sum :=
    intPowerSum_eq_sum_roots_pow hf_monic hk
  have hsk_inv : ((intPowerSum f k : ℤ) : ℂ) = (R.map fun r => (r⁻¹) ^ k).sum := by
    rw [hsk_eq]
    conv_lhs => rw [← hRinv]
    rw [Multiset.map_map]; rfl
  have h2sk :
      2 * |(intPowerSum f k : ℝ)| ≤ (R.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k).sum := by
    have hsum_norm : ∀ S : Multiset ℂ, ‖S.sum‖ ≤ (S.map norm).sum := by
      intro S
      induction S using Multiset.induction with
      | empty => simp
      | cons a S ih =>
        simp only [Multiset.sum_cons, Multiset.map_cons]
        exact (norm_add_le _ _).trans (add_le_add_right ih _)
    have hnorm_s : |(intPowerSum f k : ℝ)| = ‖((intPowerSum f k : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
    have h1 : |(intPowerSum f k : ℝ)| ≤ (R.map fun r => ‖r‖ ^ k).sum := by
      rw [hnorm_s, hsk_eq]
      refine (hsum_norm _).trans ?_
      simp [Multiset.map_map]
    have h2 : |(intPowerSum f k : ℝ)| ≤ (R.map fun r => ‖r‖⁻¹ ^ k).sum := by
      rw [hnorm_s, hsk_inv]
      refine (hsum_norm _).trans ?_
      simp [Multiset.map_map]
    have hadd : (R.map fun r => ‖r‖ ^ k).sum + (R.map fun r => ‖r‖⁻¹ ^ k).sum =
        (R.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k).sum := by
      induction R using Multiset.induction with
      | empty => simp
      | cons a S ih => simp only [Multiset.map_cons, Multiset.sum_cons]; linarith
    linarith
  -- Step 2: Split `R = Rgt + Req + Rlt` with `Rlt = Rgt.map (·⁻¹)`.
  set Rgt := R.filter fun r => 1 < ‖r‖
  set Rle := R.filter fun r => ¬1 < ‖r‖
  set Req := Rle.filter fun r => ‖r‖ = 1
  set Rlt := Rle.filter fun r => ‖r‖ ≠ 1
  have hR_split : R = Rgt + Req + Rlt := by
    have h1 : R = Rgt + Rle := (Multiset.filter_add_not (fun r : ℂ => 1 < ‖r‖) R).symm
    have h2 : Rle = Req + Rlt := (Multiset.filter_add_not (fun r : ℂ => ‖r‖ = 1) Rle).symm
    rw [h2, ← add_assoc] at h1
    exact h1
  have hRlt_eq : Rlt = Rgt.map (·⁻¹) := by
    have hlt_filt : Rlt = R.filter fun r => ‖r‖ < 1 := by
      simp only [Rlt, Rle, Multiset.filter_filter]
      refine Multiset.filter_congr fun r _ => ?_
      constructor
      · intro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h2) h1
      · intro h; exact ⟨h.ne, not_lt.mpr h.le⟩
    rw [hlt_filt]
    conv_lhs => rw [← hRinv]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun r hr => ?_
    have hr0 : 0 < ‖r‖ := norm_pos_iff.mpr (hno0 r hr)
    simp only [Function.comp_def, norm_inv]
    exact inv_lt_one_iff₀.trans ⟨fun h => h.resolve_left hr0.not_ge, Or.inr⟩
  -- Step 3: Evaluate `∑_{r ∈ R} (‖r‖^k + ‖r‖⁻¹^k - 2)` in terms of `Rgt`.
  let h : ℝ → ℝ := fun x => Real.exp ((k : ℝ) * x) + Real.exp (-((k : ℝ) * x)) - 2
  have hpow_eq_h :
      ∀ r : ℂ, r ≠ 0 → ‖r‖ ^ k + ‖r‖⁻¹ ^ k - 2 = h (Real.log ‖r‖) := by
    intro r hr
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have h1 : Real.exp ((k : ℝ) * Real.log ‖r‖) = ‖r‖ ^ k := by
      rw [Real.exp_natCast_mul, Real.exp_log hr_pos]
    have h2 : Real.exp (-((k : ℝ) * Real.log ‖r‖)) = ‖r‖⁻¹ ^ k := by
      rw [Real.exp_neg, h1, inv_pow]
    simp only [h, h1, h2]
  have hsum_R : (R.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k).sum =
      2 * (f.natDegree : ℝ) + 2 * ((Rgt.map fun r => Real.log ‖r‖).map h).sum := by
    have hsub2 : ∀ S : Multiset ℂ,
        (S.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k).sum =
          2 * (S.card : ℝ) + (S.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k - 2).sum := by
      intro S
      induction S using Multiset.induction with
      | empty => simp
      | cons a S ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        linarith
    rw [hsub2 R, hcard, hR_split, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
      Multiset.sum_add]
    have hReq0 : (Req.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k - 2).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx => ?_
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      have hr1 : ‖r‖ = 1 := (Multiset.mem_filter.mp hr).2
      rw [hr1]; norm_num
    have hRgt_h : (Rgt.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k - 2).sum =
        ((Rgt.map fun r => Real.log ‖r‖).map h).sum := by
      rw [Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r hr => ?_
      exact hpow_eq_h r (hno0 r (Multiset.mem_filter.mp hr).1)
    have hRlt_h : (Rlt.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k - 2).sum =
        (Rgt.map fun r => ‖r‖ ^ k + ‖r‖⁻¹ ^ k - 2).sum := by
      rw [hRlt_eq, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp [add_comm]
    rw [hReq0, add_zero, hRlt_h, hRgt_h]
    ring
  -- Step 4: `(Rgt.map (Real.log ∘ norm)).sum = Real.log (mahlerMeasure α)`.
  have hlogM : (Rgt.map fun r => Real.log ‖r‖).sum = Real.log (TauCeti.mahlerMeasure α) := by
    have hM_eq : TauCeti.mahlerMeasure α = (Rgt.map norm).prod := by
      rw [TauCeti.mahlerMeasure_def, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
        hfC_monic.leadingCoeff, norm_one, one_mul]
      change (R.map fun r => max 1 ‖r‖).prod = (Rgt.map norm).prod
      have h1 : R = Rgt + Rle := (Multiset.filter_add_not (fun r : ℂ => 1 < ‖r‖) R).symm
      conv_lhs => rw [h1]
      rw [Multiset.map_add, Multiset.prod_add]
      have hle_one : (Rle.map fun r => max 1 ‖r‖).prod = 1 := by
        refine Multiset.prod_eq_one fun x hx => ?_
        rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
        exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hr).2)
      have hgt_eq : Rgt.map (fun r => max 1 ‖r‖) = Rgt.map norm := by
        refine Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
      rw [hle_one, mul_one, hgt_eq]
    rw [hM_eq]
    have hlog_prod : ∀ S : Multiset ℂ, (∀ r ∈ S, 0 < ‖r‖) →
        Real.log (S.map norm).prod = (S.map fun r => Real.log ‖r‖).sum := by
      intro S hS
      induction S using Multiset.induction with
      | empty => simp
      | cons a S ih =>
        have ha : 0 < ‖a‖ := hS a (Multiset.mem_cons_self a S)
        have hS' : ∀ r ∈ S, 0 < ‖r‖ := fun r hr => hS r (Multiset.mem_cons_of_mem hr)
        have hprod_pos : 0 < (S.map norm).prod :=
          Multiset.prod_pos fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩; exact hS' r hr
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        rw [Real.log_mul ha.ne' hprod_pos.ne', ih hS']
    exact (hlog_prod Rgt fun r hr => by linarith [(Multiset.mem_filter.mp hr).2]).symm
  -- Step 5: Apply superadditivity and monotonicity.
  have hsuper := multiset_sum_cosh_sub_two_le (k := k) (Rgt.map fun r => Real.log ‖r‖)
    fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      exact Real.log_nonneg (Multiset.mem_filter.mp hr).2.le
  rw [hlogM] at hsuper
  have hM1 : 1 ≤ TauCeti.mahlerMeasure α := TauCeti.one_le_mahlerMeasure α
  have hM_pos : 0 < TauCeti.mahlerMeasure α := by linarith
  have hhM : h (Real.log (TauCeti.mahlerMeasure α)) =
      (TauCeti.mahlerMeasure α) ^ k + (TauCeti.mahlerMeasure α)⁻¹ ^ k - 2 := by
    have h1 : Real.exp ((k : ℝ) * Real.log (TauCeti.mahlerMeasure α)) =
        (TauCeti.mahlerMeasure α) ^ k := by
      rw [Real.exp_natCast_mul, Real.exp_log hM_pos]
    have h2 : Real.exp (-((k : ℝ) * Real.log (TauCeti.mahlerMeasure α))) =
        (TauCeti.mahlerMeasure α)⁻¹ ^ k := by
      rw [Real.exp_neg, h1, inv_pow]
    simp only [h, h1, h2]
  have hmono := pow_add_inv_pow_mono (k := k) hM1 hB
  change ((Rgt.map fun r => Real.log ‖r‖).map h).sum ≤ h (Real.log (TauCeti.mahlerMeasure α))
    at hsuper
  rw [hhM] at hsuper
  linarith

/-! ### Part 3: Executable Polynomial Arithmetic and Cyclotomic Product Verification -/

/-- Interpret a little-endian integer coefficient list as a polynomial in `ℤ[X]`. -/
private noncomputable def ofList : List ℤ → ℤ[X]
  | [] => 0
  | c :: cs => C c + X * ofList cs

private lemma ofList_append_zero (l : List ℤ) : ofList (l ++ [0]) = ofList l := by
  induction l with
  | nil => simp [ofList]
  | cons c cs ih => simp [ofList, ih]

private def trim (l : List ℤ) : List ℤ :=
  (l.reverse.dropWhile (· == 0)).reverse

private lemma ofList_trim (l : List ℤ) : ofList (trim l) = ofList l := by
  have haux : ∀ m : List ℤ, ofList (m.dropWhile (· == 0)).reverse = ofList m.reverse := by
    intro m
    induction m with
    | nil => rfl
    | cons a m ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.reverse_cons]
        rw [ih, ofList_append_zero]
      · simp [ha]
  simpa [trim] using haux l.reverse

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private lemma ofList_polyAdd (p q : List ℤ) : ofList (polyAdd p q) = ofList p + ofList q := by
  induction p generalizing q with
  | nil => simp [polyAdd, ofList]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, ofList]
    | cons b q => simp [polyAdd, ofList, ih]; ring

private def polyScale (c : ℤ) : List ℤ → List ℤ := List.map (c * ·)

private lemma ofList_polyScale (c : ℤ) (q : List ℤ) :
    ofList (polyScale c q) = C c * ofList q := by
  induction q with
  | nil => simp [polyScale, ofList]
  | cons b q ih =>
    simp only [polyScale, List.map_cons, ofList, map_mul] at ih ⊢
    rw [ih]
    ring

private def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private lemma ofList_polyMul (p q : List ℤ) : ofList (polyMul p q) = ofList p * ofList q := by
  induction p with
  | nil => simp [polyMul, ofList]
  | cons a p ih =>
    simp [polyMul, ofList_polyAdd, ofList_polyScale, ofList, ih]
    ring

private def xPowSubOne (n : ℕ) : List ℤ :=
  (-1 : ℤ) :: List.replicate (n - 1) 0 ++ [1]

private lemma ofList_xPowSubOne {n : ℕ} (hn : 1 ≤ n) :
    ofList (xPowSubOne n) = X ^ n - 1 := by
  have hrep : ∀ m : ℕ, ofList (List.replicate m (0 : ℤ) ++ [1]) = X ^ m := by
    intro m
    induction m with
    | zero => simp [ofList]
    | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, ofList, ih, map_zero, zero_add]
      ring
  have h1 : xPowSubOne n = (-1 : ℤ) :: (List.replicate (n - 1) 0 ++ [1]) := rfl
  rw [h1, ofList, hrep (n - 1)]
  have hpow : X * X ^ (n - 1) = (X : ℤ[X]) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]
  simp [sub_eq_add_neg, add_comm]

/-- Explicit cyclotomic polynomials `Φ_n` (`deg Φ_n ≤ 8`) paired with `(X ^ n - 1) / Φ_n`. -/
private def phiPairOf : ℕ → List ℤ × List ℤ
  | 1 => ([-1, 1], [1])
  | 2 => ([1, 1], [-1, 1])
  | 3 => ([1, 1, 1], [-1, 1])
  | 4 => ([1, 0, 1], [-1, 0, 1])
  | 5 => ([1, 1, 1, 1, 1], [-1, 1])
  | 6 => ([1, -1, 1], [-1, -1, 0, 1, 1])
  | 7 => ([1, 1, 1, 1, 1, 1, 1], [-1, 1])
  | 8 => ([1, 0, 0, 0, 1], [-1, 0, 0, 0, 1])
  | 9 => ([1, 0, 0, 1, 0, 0, 1], [-1, 0, 0, 1])
  | 10 => ([1, -1, 1, -1, 1], [-1, -1, 0, 0, 0, 1, 1])
  | 12 => ([1, 0, -1, 0, 1], [-1, 0, -1, 0, 0, 0, 1, 0, 1])
  | 14 => ([1, -1, 1, -1, 1, -1, 1], [-1, -1, 0, 0, 0, 0, 0, 1, 1])
  | 15 => ([1, -1, 0, 1, -1, 1, 0, -1, 1], [-1, -1, -1, 0, 0, 1, 1, 1])
  | 16 => ([1, 0, 0, 0, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0, 0, 0, 1])
  | 18 => ([1, 0, 0, -1, 0, 0, 1], [-1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 1])
  | 20 => ([1, 0, -1, 0, 1, 0, -1, 0, 1], [-1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1])
  | 24 => ([1, 0, 0, 0, -1, 0, 0, 0, 1], [-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1])
  | _ => ([1], [1])

private def validPhiNs : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24]

private theorem validPhiNs_check :
    validPhiNs.all (fun n => decide (1 ≤ n) &&
      (trim (polyMul (phiPairOf n).1 (phiPairOf n).2) == xPowSubOne n)) = true := by
  decide

private lemma phiOf_dvd_X_pow_sub_one {n : ℕ} (hn : n ∈ validPhiNs) :
    1 ≤ n ∧ ofList (phiPairOf n).1 ∣ X ^ n - 1 := by
  have hall := List.all_eq_true.mp validPhiNs_check n hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  refine ⟨hall.1, ⟨ofList (phiPairOf n).2, ?_⟩⟩
  have hpoly := congrArg ofList hall.2
  rw [ofList_trim, ofList_polyMul, ofList_xPowSubOne hall.1] at hpoly
  exact hpoly.symm

private def prodPhi : List ℕ → List ℤ
  | [] => [1]
  | n :: ns => polyMul (phiPairOf n).1 (prodPhi ns)

private lemma prodPhi_aeval_ne_zero {F : Type*} [Field F] {α : F} (hord : ¬IsOfFinOrder α)
    {ns : List ℕ} (hns : ∀ n ∈ ns, n ∈ validPhiNs) :
    aeval α (ofList (prodPhi ns)) ≠ 0 := by
  induction ns with
  | nil => simp [prodPhi, ofList]
  | cons n ns ih =>
    simp only [prodPhi, ofList_polyMul, map_mul]
    refine mul_ne_zero ?_ (ih fun m hm => hns m (List.mem_cons_of_mem n hm))
    intro h0
    obtain ⟨hn1, r, hr⟩ := phiOf_dvd_X_pow_sub_one (hns n (List.mem_cons_self ..))
    have hpow : α ^ n - 1 = 0 := by
      have hev := congrArg (aeval α) hr
      simp only [map_sub, map_pow, aeval_X, map_one, map_mul, h0, zero_mul] at hev
      exact hev
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, sub_eq_zero.mp hpow⟩)

/-! ### Part 4: Newton-Identity Reciprocal Enumeration & Fast Table-Lookup Certificates -/

/-- Dot product of two integer lists (truncating at the shorter length). -/
private def dot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Build the full reciprocal coefficient list `[1, a_1, ..., a_r, a_{r-1}, ..., a_1, 1]` from
`aRev = [a_r, ..., a_1]` (length `r ≥ 1`). -/
private def buildRecip (aRev : List ℤ) : List ℤ :=
  1 :: aRev.reverse ++ aRev.tail ++ [1]

/-- Check power-sum bounds `|s_m| ≤ B[m]` for `m = m0, ..., 24`, then check `aRev ∈ allowed`. -/
private def checkPowerSums (allowed : List (List ℤ)) :
    ℕ → List ℤ → List ℤ → List ℤ → List ℤ → ℕ → List ℤ → Bool
  | 0, _, _, aRev, _, _, _ => allowed.contains aRev
  | steps + 1, B, aFull, aRev, aTail, m, sRev =>
    let sm := -((m : ℤ) * aFull.getD m 0 + dot aTail sRev)
    if B.getD m 0 < sm.natAbs then true
    else checkPowerSums allowed steps B aFull aRev aTail (m + 1) (sm :: sRev)

private def intRange (lo : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => lo :: intRange (lo + 1) n

private lemma mem_intRange {lo x : ℤ} {n : ℕ} (h1 : lo ≤ x) (h2 : x < lo + (n : ℤ)) :
    x ∈ intRange lo n := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (by omega) (by omega))

/-- Recursive DFS over `s_k` (`k = k0, ..., r`), deriving `a_k` via Newton's identity. -/
private def dfsRecip (allowed : List (List ℤ)) :
    ℕ → ℕ → List ℤ → ℕ → List ℤ → List ℤ → Bool
  | 0, d, B, _, aRev, sRev =>
    let aFull := buildRecip aRev
    checkPowerSums allowed (24 - d / 2) B aFull aRev aFull.tail (d / 2 + 1) sRev
  | rem + 1, d, B, k, aRev, sRev =>
    let bk := (B.getD k 0).toNat
    let lo : ℤ := if k == 1 then 0 else -(bk : ℤ)
    let count : ℕ := if k == 1 then bk + 1 else 2 * bk + 1
    let partialSum := dot aRev.reverse sRev
    (intRange lo count).all fun sk =>
      let rhs := -(sk + partialSum)
      if rhs % (k : ℤ) != 0 then true
      else dfsRecip allowed rem d B (k + 1) ((rhs / (k : ℤ)) :: aRev) (sk :: sRev)

private def B4 : List ℤ :=
  [4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 22, 25]

private def B6 : List ℤ :=
  [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 10, 10, 11, 12]

private def B8 : List ℤ :=
  [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10]

private def table4 : List (List ℤ × List ℕ) :=
  [ ([2, 0], [4, 4]), ([1, 0], [3, 6]), ([0, 0], [8]), ([-1, 0], [12]),
    ([-2, 0], [1, 1, 2, 2]), ([2, -1], [4, 6]), ([1, -1], [10]), ([0, -1], [1, 1, 3]),
    ([3, -2], [6, 6]), ([2, -2], [1, 1, 4]), ([4, -3], [1, 1, 6]), ([6, -4], [1, 1, 1, 1]) ]

private def table6 : List (List ℤ × List ℕ) :=
  [ ([0, 3, 0], [4, 4, 4]), ([0, 2, 0], [3, 4, 6]), ([1, 1, 0], [5, 6]),
    ([0, 1, 0], [4, 8]), ([-1, 1, 0], [3, 10]), ([2, 0, 0], [2, 2, 6, 6]),
    ([1, 0, 0], [9]), ([0, 0, 0], [4, 12]), ([-1, 0, 0], [18]),
    ([-2, 0, 0], [1, 1, 3, 3]), ([0, -1, 0], [1, 1, 2, 2, 4]), ([-2, 3, -1], [4, 4, 6]),
    ([-1, 2, -1], [3, 6, 6]), ([-2, 2, -1], [4, 10]), ([0, 1, -1], [6, 8]),
    ([-1, 1, -1], [14]), ([-2, 1, -1], [1, 1, 3, 4]), ([1, 0, -1], [6, 12]),
    ([0, 0, -1], [1, 1, 5]), ([2, -1, -1], [1, 1, 2, 2, 6]), ([-4, 4, -2], [4, 6, 6]),
    ([-3, 3, -2], [6, 10]), ([-4, 3, -2], [1, 1, 4, 4]), ([-2, 2, -2], [1, 1, 3, 6]),
    ([0, 1, -2], [1, 1, 8]), ([2, 0, -2], [1, 1, 12]), ([4, -1, -2], [1, 1, 1, 1, 2, 2]),
    ([-7, 6, -3], [6, 6, 6]), ([-6, 5, -3], [1, 1, 4, 6]), ([-4, 4, -3], [1, 1, 10]),
    ([-2, 3, -3], [1, 1, 1, 1, 3]), ([-10, 8, -4], [1, 1, 6, 6]),
    ([-8, 7, -4], [1, 1, 1, 1, 4]), ([-14, 11, -5], [1, 1, 1, 1, 6]),
    ([-20, 15, -6], [1, 1, 1, 1, 1, 1]) ]

private def table8_0 : List (List ℤ × List ℕ) :=
  [ ([6, 0, 4, 0], [4, 4, 4, 4]), ([4, 0, 3, 0], [3, 4, 4, 6]),
    ([2, 1, 2, 0], [4, 5, 6]), ([3, 0, 2, 0], [3, 3, 6, 6]),
    ([2, 0, 2, 0], [4, 4, 8]), ([2, -1, 2, 0], [3, 4, 10]),
    ([0, 2, 1, 0], [2, 2, 4, 6, 6]), ([1, 1, 1, 0], [6, 7]),
    ([0, 1, 1, 0], [4, 9]), ([2, 0, 1, 0], [3, 6, 8]),
    ([1, 0, 1, 0], [5, 10]), ([0, 0, 1, 0], [4, 4, 12]),
    ([1, -1, 1, 0], [3, 14]), ([0, -1, 1, 0], [4, 18]),
    ([0, -2, 1, 0], [1, 1, 3, 3, 4]), ([0, 1, 0, 0], [2, 2, 6, 10]),
    ([2, 0, 0, 0], [8, 8]), ([1, 0, 0, 0], [3, 6, 12]),
    ([0, 0, 0, 0], [16]), ([-1, 0, 0, 0], [24]),
    ([-2, 0, 0, 0], [1, 1, 2, 2, 4, 4]), ([0, -1, 0, 0], [1, 1, 3, 5]),
    ([2, 0, -1, 0], [8, 12]), ([1, 0, -1, 0], [20]),
    ([0, 0, -1, 0], [1, 1, 2, 2, 3, 6]), ([3, 0, -2, 0], [12, 12]),
    ([2, 0, -2, 0], [1, 1, 2, 2, 8]), ([4, 0, -3, 0], [1, 1, 2, 2, 12]),
    ([6, 0, -4, 0], [1, 1, 1, 1, 2, 2, 2, 2]) ]

private def table8_1 : List (List ℤ × List ℕ) :=
  [ ([6, -3, 4, -1], [4, 4, 4, 6]), ([4, -2, 3, -1], [3, 4, 6, 6]),
    ([4, -3, 3, -1], [4, 4, 10]), ([1, 0, 2, -1], [5, 6, 6]),
    ([2, -1, 2, -1], [4, 6, 8]), ([3, -2, 2, -1], [3, 6, 10]),
    ([2, -2, 2, -1], [4, 14]), ([2, -3, 2, -1], [1, 1, 3, 4, 4]),
    ([-2, 2, 1, -1], [2, 2, 6, 6, 6]), ([-1, 1, 1, -1], [6, 9]),
    ([0, 0, 1, -1], [4, 6, 12]), ([2, -1, 1, -1], [8, 10]),
    ([1, -1, 1, -1], [6, 18]), ([0, -1, 1, -1], [1, 1, 4, 5]),
    ([2, -2, 1, -1], [1, 1, 3, 3, 6]), ([-1, 1, 0, -1], [15]),
    ([-2, 1, 0, -1], [1, 1, 2, 2, 4, 6]), ([1, 0, 0, -1], [10, 12]),
    ([0, 0, 0, -1], [1, 1, 7]), ([2, -1, 0, -1], [1, 1, 3, 8]),
    ([0, 1, -1, -1], [1, 1, 2, 2, 10]), ([2, 0, -1, -1], [1, 1, 3, 12]),
    ([2, 1, -2, -1], [1, 1, 1, 1, 2, 2, 3]) ]

private def table8_2 : List (List ℤ × List ℕ) :=
  [ ([8, -6, 5, -2], [4, 4, 6, 6]), ([5, -4, 4, -2], [3, 6, 6, 6]),
    ([6, -5, 4, -2], [4, 6, 10]), ([6, -6, 4, -2], [1, 1, 4, 4, 4]),
    ([2, -2, 3, -2], [6, 6, 8]), ([3, -3, 3, -2], [6, 14]),
    ([5, -4, 3, -2], [10, 10]), ([4, -4, 3, -2], [1, 1, 3, 4, 6]),
    ([-1, 0, 2, -2], [6, 6, 12]), ([0, -1, 2, -2], [1, 1, 5, 6]),
    ([2, -2, 2, -2], [1, 1, 4, 8]), ([4, -3, 2, -2], [1, 1, 3, 10]),
    ([-4, 2, 1, -2], [1, 1, 2, 2, 6, 6]), ([-2, 1, 1, -2], [1, 1, 9]),
    ([0, 0, 1, -2], [1, 1, 4, 12]), ([2, -1, 1, -2], [1, 1, 18]),
    ([4, -2, 1, -2], [1, 1, 1, 1, 3, 3]), ([-2, 2, 0, -2], [1, 1, 1, 1, 2, 2, 4]) ]

private def table8_3 : List (List ℤ × List ℕ) :=
  [ ([12, -10, 7, -3], [4, 6, 6, 6]), ([9, -8, 6, -3], [6, 6, 10]),
    ([10, -9, 6, -3], [1, 1, 4, 4, 6]), ([6, -6, 5, -3], [1, 1, 3, 6, 6]),
    ([8, -7, 5, -3], [1, 1, 4, 10]), ([2, -3, 4, -3], [1, 1, 6, 8]),
    ([4, -4, 4, -3], [1, 1, 14]), ([6, -5, 4, -3], [1, 1, 1, 1, 3, 4]),
    ([-2, 0, 3, -3], [1, 1, 6, 12]), ([0, -1, 3, -3], [1, 1, 1, 1, 5]),
    ([-6, 3, 2, -3], [1, 1, 1, 1, 2, 2, 6]) ]

private def table8_4 : List (List ℤ × List ℕ) :=
  [ ([19, -16, 10, -4], [6, 6, 6, 6]), ([16, -14, 9, -4], [1, 1, 4, 6, 6]),
    ([12, -11, 8, -4], [1, 1, 6, 10]), ([14, -12, 8, -4], [1, 1, 1, 1, 4, 4]),
    ([8, -8, 7, -4], [1, 1, 1, 1, 3, 6]), ([2, -4, 6, -4], [1, 1, 1, 1, 8]),
    ([-4, 0, 5, -4], [1, 1, 1, 1, 12]), ([-10, 4, 4, -4], [1, 1, 1, 1, 1, 1, 2, 2]) ]

private def table8_5 : List (List ℤ × List ℕ) :=
  [ ([26, -22, 13, -5], [1, 1, 6, 6, 6]), ([22, -19, 12, -5], [1, 1, 1, 1, 4, 6]),
    ([16, -15, 11, -5], [1, 1, 1, 1, 10]), ([10, -11, 10, -5], [1, 1, 1, 1, 1, 1, 3]) ]

private def table8_6 : List (List ℤ × List ℕ) :=
  [ ([36, -30, 17, -6], [1, 1, 1, 1, 6, 6]), ([30, -26, 16, -6], [1, 1, 1, 1, 1, 1, 4]) ]

private def table8_7 : List (List ℤ × List ℕ) :=
  [ ([50, -41, 22, -7], [1, 1, 1, 1, 1, 1, 6]) ]

private def table8_8 : List (List ℤ × List ℕ) :=
  [ ([70, -56, 28, -8], [1, 1, 1, 1, 1, 1, 1, 1]) ]

private def checkTable (tbl : List (List ℤ × List ℕ)) : Bool :=
  tbl.all fun e =>
    e.2.all (fun n => validPhiNs.contains n) && (trim (prodPhi e.2) == trim (buildRecip e.1))

private theorem checkTable_all :
    ([table4, table6, table8_0, table8_1, table8_2, table8_3, table8_4, table8_5, table8_6,
      table8_7, table8_8].all checkTable) = true := by decide

private theorem cert_d4 : dfsRecip (table4.map Prod.fst) 2 4 B4 1 [] [] = true := by decide
private theorem cert_d6 : dfsRecip (table6.map Prod.fst) 3 6 B6 1 [] [] = true := by decide
private theorem cert_d8_0 : dfsRecip (table8_0.map Prod.fst) 3 8 B8 2 [0] [0] = true := by decide
private theorem cert_d8_1 : dfsRecip (table8_1.map Prod.fst) 3 8 B8 2 [-1] [1] = true := by decide
private theorem cert_d8_2 : dfsRecip (table8_2.map Prod.fst) 3 8 B8 2 [-2] [2] = true := by decide
private theorem cert_d8_3 : dfsRecip (table8_3.map Prod.fst) 3 8 B8 2 [-3] [3] = true := by decide
private theorem cert_d8_4 : dfsRecip (table8_4.map Prod.fst) 3 8 B8 2 [-4] [4] = true := by decide
private theorem cert_d8_5 : dfsRecip (table8_5.map Prod.fst) 3 8 B8 2 [-5] [5] = true := by decide
private theorem cert_d8_6 : dfsRecip (table8_6.map Prod.fst) 3 8 B8 2 [-6] [6] = true := by decide
private theorem cert_d8_7 : dfsRecip (table8_7.map Prod.fst) 3 8 B8 2 [-7] [7] = true := by decide
private theorem cert_d8_8 : dfsRecip (table8_8.map Prod.fst) 3 8 B8 2 [-8] [8] = true := by decide

private lemma table_contra {F : Type*} [Field F] {α : F} (hord : ¬IsOfFinOrder α)
    {tbl : List (List ℤ × List ℕ)} (htbl : checkTable tbl = true)
    {aRev : List ℤ} (hmem : (tbl.map Prod.fst).contains aRev = true)
    (hroot : aeval α (ofList (buildRecip aRev)) = 0) : False := by
  have h1 : aRev ∈ tbl.map Prod.fst := List.mem_of_elem_eq_true hmem
  rcases List.mem_map.mp h1 with ⟨⟨a', ns⟩, hpair, rfl⟩
  have hall := List.all_eq_true.mp htbl (a', ns) hpair
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have hns : ∀ n ∈ ns, n ∈ validPhiNs := fun n hn =>
    List.mem_of_elem_eq_true (List.all_eq_true.mp hall.1 n hn)
  have hpoly : ofList (prodPhi ns) = ofList (buildRecip a') := by
    have := congrArg ofList hall.2
    rwa [ofList_trim, ofList_trim] at this
  exact prodPhi_aeval_ne_zero hord hns (by rw [hpoly]; exact hroot)

/-! ### Part 5: Soundness of `dfsRecip` -/

private lemma dot_eq_sum_range {f : ℤ[X]} {m : ℕ} {aList sRev : List ℤ}
    (hlen_s : sRev.length = m - 1)
    (ha : ∀ i, i < sRev.length → aList.getD i 0 = topCoeff f (i + 1))
    (hs : ∀ i, i < sRev.length → sRev.getD i 0 = intPowerSum f (m - 1 - i)) :
    dot aList sRev =
      ∑ j ∈ Finset.range (m - 1), topCoeff f (j + 1) * intPowerSum f (m - 1 - j) := by
  have haux : ∀ (l1 l2 : List ℤ) (off : ℕ),
      (∀ i, i < l2.length → l1.getD i 0 = topCoeff f (off + i + 1)) →
      (∀ i, i < l2.length → l2.getD i 0 = intPowerSum f (m - 1 - (off + i))) →
      dot l1 l2 = ∑ i ∈ Finset.range l2.length,
        topCoeff f (off + i + 1) * intPowerSum f (m - 1 - (off + i)) := by
    intro l1 l2
    induction l2 generalizing l1 with
    | nil =>
      intro off _ _
      cases l1 <;> simp [dot]
    | cons b l2 ih =>
      intro off h1 h2
      have h0_1 := h1 0 (by simp)
      have h0_2 := h2 0 (by simp)
      cases l1 with
      | nil =>
        simp only [List.getD, List.getElem?_nil, Option.getD_none] at h0_1
        simp only [dot, List.length_cons, Finset.sum_range_succ']
        have hih := ih [] (off + 1)
          (fun i hi => by
            have := h1 (i + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (fun i hi => by
            have := h2 (i + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        simp only [dot] at hih
        have hzero : topCoeff f (off + 0 + 1) = 0 := h0_1.symm
        rw [hzero, zero_mul, add_zero]
        have hcongr :
            ∑ i ∈ Finset.range l2.length,
                topCoeff f (off + (i + 1) + 1) * intPowerSum f (m - 1 - (off + (i + 1))) =
              ∑ i ∈ Finset.range l2.length,
                topCoeff f (off + 1 + i + 1) * intPowerSum f (m - 1 - (off + 1 + i)) := by
          refine Finset.sum_congr rfl fun i _ => by congr 2 <;> omega
        rw [hcongr, ← hih]
      | cons a l1 =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0_1 h0_2
        simp only [dot, List.length_cons, Finset.sum_range_succ']
        have hih := ih l1 (off + 1)
          (fun i hi => by
            have := h1 (i + 1) (by simp; omega)
            simpa [List.getD, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (fun i hi => by
            have := h2 (i + 1) (by simp; omega)
            simpa [List.getD, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        rw [hih, h0_1, h0_2]
        have hcongr :
            ∑ i ∈ Finset.range l2.length,
                topCoeff f (off + (i + 1) + 1) * intPowerSum f (m - 1 - (off + (i + 1))) =
              ∑ i ∈ Finset.range l2.length,
                topCoeff f (off + 1 + i + 1) * intPowerSum f (m - 1 - (off + 1 + i)) := by
          refine Finset.sum_congr rfl fun i _ => by congr 2 <;> omega
        rw [hcongr]; ring
  rw [haux aList sRev 0 (by simpa using ha) (by simpa using hs), hlen_s]
  refine Finset.sum_congr rfl fun i _ => by simp

private lemma checkPowerSums_sound {f : ℤ[X]} {allowed : List (List ℤ)}
    {B aFull aRev : List ℤ}
    (haFull : ∀ j, aFull.getD j 0 = topCoeff f j)
    (hB : ∀ m, 1 ≤ m → m ≤ 24 → |(intPowerSum f m)| ≤ B.getD m 0) :
    ∀ (steps m : ℕ) (sRev : List ℤ),
      m + steps = 25 → 1 ≤ m → sRev.length = m - 1 →
      (∀ i, i < sRev.length → sRev.getD i 0 = intPowerSum f (m - 1 - i)) →
      checkPowerSums allowed steps B aFull aRev aFull.tail m sRev = true →
      allowed.contains aRev = true := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ h; exact h
  | succ steps ih =>
    intro m sRev hsum hm hlen hs hchk
    simp only [checkPowerSums] at hchk
    have haTail : ∀ i, i < sRev.length → aFull.tail.getD i 0 = topCoeff f (i + 1) := by
      intro i _
      cases aFull with
      | nil => simpa [List.getD] using haFull (i + 1)
      | cons x xs => simpa [List.getD] using haFull (i + 1)
    have hdot := dot_eq_sum_range hlen haTail hs
    have hsm : -((m : ℤ) * aFull.getD m 0 + dot aFull.tail sRev) = intPowerSum f m := by
      cases m with
      | zero => omega
      | succ m' =>
        rw [haFull (m' + 1), hdot, intPowerSum]
        simp only [Nat.add_sub_cancel]
        push_cast; ring
    rw [hsm] at hchk
    have habs_le : ((intPowerSum f m).natAbs : ℤ) ≤ B.getD m 0 := by
      rw [Int.natCast_natAbs]
      exact hB m hm (by omega)
    have hnot : ¬(B.getD m 0 < ((intPowerSum f m).natAbs : ℤ)) := by omega
    simp only [hnot, ↓reduceIte] at hchk
    refine ih (m + 1) (intPowerSum f m :: sRev) (by omega) (by omega) (by simp; omega) ?_ hchk
    intro i hi
    rcases i with _ | i
    · simp [List.getD]
    · simp only [List.length_cons] at hi
      have h1 := hs i (by omega)
      have hidx : m - (i + 1) = m - 1 - i := by omega
      simpa [List.getD, hidx] using h1

private lemma buildRecip_getD {f : ℤ[X]} {r : ℕ} (hr : 1 ≤ r)
    (hf_deg : f.natDegree = 2 * r) (hf_mon : f.Monic) (hrec : f = f.reverse)
    {aRev : List ℤ} (hlen : aRev.length = r)
    (ha : ∀ i, i < r → aRev.getD i 0 = topCoeff f (r - i)) :
    ∀ j, (buildRecip aRev).getD j 0 = topCoeff f j := by
  have hsymm : ∀ j ≤ 2 * r, topCoeff f (2 * r - j) = topCoeff f j := by
    intro j hj
    simp only [topCoeff, hf_deg, hj, Nat.sub_le, ↓reduceIte]
    have h1 : f.coeff (2 * r - (2 * r - j)) = f.coeff j := by congr 1; omega
    rw [h1]
    conv_lhs => rw [hrec]
    rw [Polynomial.coeff_reverse, hf_deg, Polynomial.revAt_le hj]
  have hlen_full : (buildRecip aRev).length = 2 * r + 1 := by
    simp [buildRecip, hlen]; omega
  intro j
  by_cases hj : j ≤ 2 * r
  · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · simp [buildRecip, List.getD, topCoeff, hf_mon.coeff_natDegree]
    · by_cases hjr : j ≤ r
      · have hidx : (buildRecip aRev).getD j 0 = aRev.reverse.getD (j - 1) 0 := by
          simp only [buildRecip, List.cons_append, List.getD]
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
            rw [List.getElem?_append_left (by simp [hlen]; omega),
              List.getElem?_append_left (by simp [hlen]; omega)]
        rw [hidx]
        have hrev_get : aRev.reverse.getD (j - 1) 0 = aRev.getD (r - j) 0 := by
          simp only [List.getD]
          rw [List.getElem?_reverse (by rw [hlen]; omega), hlen]
          congr 2; omega
        rw [hrev_get, ha (r - j) (by omega)]
        congr 1; omega
      · by_cases hj2r : j < 2 * r
        · have hidx : (buildRecip aRev).getD j 0 = aRev.tail.getD (j - r - 1) 0 := by
            simp only [buildRecip, List.cons_append, List.getD]
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem?_cons_succ]
              rw [List.getElem?_append_left (by simp [hlen]; omega),
                List.getElem?_append_right (by simp [hlen]; omega)]
              simp only [List.length_reverse, hlen]
              congr 2; omega
          rw [hidx]
          have htail_get : aRev.tail.getD (j - r - 1) 0 = aRev.getD (j - r) 0 := by
            cases aRev with
            | nil => simp at hlen; omega
            | cons x xs =>
              simp only [List.tail_cons, List.getD]
              have hsub : j - r = (j - r - 1) + 1 := by omega
              conv_rhs => rw [hsub]
              simp
          rw [htail_get, ha (j - r) (by omega), ← hsymm j hj]
          congr 1; omega
        · have hjeq : j = 2 * r := by omega
          subst hjeq
          have hidx : (buildRecip aRev).getD (2 * r) 0 = 1 := by
            simp only [buildRecip, List.cons_append, List.getD]
            have : 2 * r = (2 * r - 1) + 1 := by omega
            rw [this, List.getElem?_cons_succ,
              List.getElem?_append_right (by simp [hlen]; omega)]
            have hlen2 : (aRev.reverse ++ aRev.tail).length = 2 * r - 1 := by
              simp [hlen]; omega
            rw [hlen2, Nat.sub_self]; simp
          rw [hidx, ← hsymm (2 * r) (le_refl _), Nat.sub_self]
          simp [topCoeff, hf_mon.coeff_natDegree]
  · have hgt : (buildRecip aRev).length ≤ j := by omega
    simp only [List.getD, List.getElem?_eq_none hgt, Option.getD_none, topCoeff, hf_deg, hj,
      ↓reduceIte]

private lemma ofList_eq_of_getD_topCoeff {f : ℤ[X]} (hrec : f = f.reverse)
    {aFull : List ℤ} (ha : ∀ j, aFull.getD j 0 = topCoeff f j) :
    ofList aFull = f := by
  have hcoeff_ofList : ∀ (l : List ℤ) (j : ℕ), (ofList l).coeff j = l.getD j 0 := by
    intro l
    induction l with
    | nil => intro j; simp [ofList, List.getD]
    | cons c cs ih =>
      intro j
      cases j with
      | zero => simp [ofList, List.getD]
      | succ j =>
        rw [ofList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul, ih j]
        rfl
  ext j
  rw [hcoeff_ofList, ha j]
  by_cases hj : j ≤ f.natDegree
  · simp only [topCoeff, hj, ↓reduceIte]
    conv_rhs => rw [hrec]
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hj]
  · simp only [topCoeff, hj, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma dfsRecip_sound {f : ℤ[X]} {r : ℕ} (hr : 1 ≤ r) (hr24 : r ≤ 24)
    (hf_deg : f.natDegree = 2 * r) (hf_mon : f.Monic) (hrec : f = f.reverse)
    {allowed : List (List ℤ)} {B : List ℤ}
    (hB_nn : ∀ k, 1 ≤ k → k ≤ r → 0 ≤ B.getD k 0)
    (hs1_nn : 0 ≤ intPowerSum f 1)
    (hB : ∀ m, 1 ≤ m → m ≤ 24 → |(intPowerSum f m)| ≤ B.getD m 0) :
    ∀ (rem k : ℕ) (aRev sRev : List ℤ),
      k + rem = r + 1 → 1 ≤ k →
      aRev.length = k - 1 → sRev.length = k - 1 →
      (∀ i, i < k - 1 → aRev.getD i 0 = topCoeff f (k - 1 - i)) →
      (∀ i, i < k - 1 → sRev.getD i 0 = intPowerSum f (k - 1 - i)) →
      dfsRecip allowed rem (2 * r) B k aRev sRev = true →
      ∃ aRev' : List ℤ, ofList (buildRecip aRev') = f ∧ allowed.contains aRev' = true := by
  intro rem
  induction rem with
  | zero =>
    intro k aRev sRev hsum hk hlen_a hlen_s ha hs hdfs
    have hkeq : k = r + 1 := by omega
    subst hkeq
    simp only [dfsRecip, Nat.mul_div_right r two_pos] at hdfs
    have haFull := buildRecip_getD (aRev := aRev) hr hf_deg hf_mon hrec (by omega)
      (fun i hi => by simpa using ha i hi)
    refine ⟨aRev, ofList_eq_of_getD_topCoeff hrec haFull, ?_⟩
    exact checkPowerSums_sound haFull hB (24 - r) (r + 1) sRev (by omega) (by omega)
      (by omega) (fun i hi => by simpa using hs i (by omega)) hdfs
  | succ rem ih =>
    intro k aRev sRev hsum hk hlen_a hlen_s ha hs hdfs
    simp only [dfsRecip] at hdfs
    have hall := List.all_eq_true.mp hdfs
    set sk := intPowerSum f k
    have hkr : k ≤ r := by omega
    have hbk_nn : 0 ≤ B.getD k 0 := hB_nn k hk hkr
    have hbk_eq : ((B.getD k 0).toNat : ℤ) = B.getD k 0 := Int.toNat_of_nonneg hbk_nn
    have hsk_bd : |sk| ≤ B.getD k 0 := hB k hk (by omega)
    have hsk_lo : -B.getD k 0 ≤ sk := neg_le_of_abs_le hsk_bd
    have hsk_hi : sk ≤ B.getD k 0 := le_of_abs_le hsk_bd
    have hmem : sk ∈ intRange (if (k == 1) = true then 0 else -((B.getD k 0).toNat : ℤ))
        (if (k == 1) = true then (B.getD k 0).toNat + 1 else 2 * (B.getD k 0).toNat + 1) := by
      by_cases hk1 : k = 1
      · subst hk1
        simp only [beq_self_eq_true, ↓reduceIte]
        exact mem_intRange hs1_nn (by omega)
      · have hne : (k == 1) = false := beq_false_of_ne hk1
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact mem_intRange (by omega) (by omega)
    have hstep := hall sk hmem
    have haRev_rev : ∀ i, i < sRev.length → aRev.reverse.getD i 0 = topCoeff f (i + 1) := by
      intro i hi
      simp only [List.getD]
      rw [List.getElem?_reverse (by omega), hlen_a]
      have h1 := ha (k - 1 - 1 - i) (by omega)
      simpa [List.getD, show k - 1 - (k - 1 - 1 - i) = i + 1 by omega] using h1
    have hdot := dot_eq_sum_range hlen_s haRev_rev (fun i hi => hs i (by omega))
    have hrhs_eq : -(sk + dot aRev.reverse sRev) = (k : ℤ) * topCoeff f k := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [hdot]
        simp only [sk, intPowerSum, Nat.add_sub_cancel]
        push_cast; ring
    have hmod : (-(sk + dot aRev.reverse sRev)) % (k : ℤ) = 0 := by
      rw [hrhs_eq, Int.mul_emod_right]
    have hdiv : (-(sk + dot aRev.reverse sRev)) / (k : ℤ) = topCoeff f k := by
      rw [hrhs_eq, Int.mul_ediv_cancel_left _ (by omega)]
    have hne_false : ((-(sk + dot aRev.reverse sRev)) % (k : ℤ) != 0) = false := by
      rw [hmod]; rfl
    simp only [hne_false, Bool.false_eq_true, ↓reduceIte, hdiv] at hstep
    refine ih (k + 1) (topCoeff f k :: aRev) (sk :: sRev) (by omega) (by omega)
      (by simp; omega) (by simp; omega) ?_ ?_ hstep
    · intro i hi
      rcases i with _ | i
      · simp [List.getD]
      · have h1 := ha i (by omega)
        have hidx : k - (i + 1) = k - 1 - i := by omega
        simpa [List.getD, hidx] using h1
    · intro i hi
      rcases i with _ | i
      · simp [List.getD, sk]
      · have h1 := hs i (by omega)
        have hidx : k - (i + 1) = k - 1 - i := by omega
        simpa [List.getD, hidx] using h1

/-! ### Part 6: Numerical Thresholds and Final Theorem for `d ∈ {4, 6, 8}` -/

/-- Upper bound `exp x ≤ 1 + x + x^2 / 2 + x^3 / 6 + x^4 * (5 / 96)` for `0 ≤ x ≤ 1`. -/
private lemma exp_le_poly4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
  have h := Real.exp_bound' hx0 hx1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
  linarith

private lemma voutier_thresh_of {d : ℕ} {q L0 t0 : ℝ} (hq : 0 < q) (hL0_pos : 0 < L0)
    (hL : L0 < Real.log (3 * (d : ℝ))) (ht0_pos : 0 ≤ t0) (ht0_le : t0 ≤ 1)
    (hexp : 1 + t0 + t0 ^ 2 / 2 + t0 ^ 3 / 6 + t0 ^ 4 * (5 / 96) < q)
    (hdiv : 2 / L0 ^ 3 < t0) : 2 / (Real.log (3 * (d : ℝ))) ^ 3 < Real.log q := by
  have hlogM : t0 < Real.log q :=
    (Real.lt_log_iff_exp_lt hq).mpr ((exp_le_poly4 ht0_pos ht0_le).trans_lt hexp)
  have h1 : 2 / (Real.log (3 * (d : ℝ))) ^ 3 < 2 / L0 ^ 3 :=
    div_lt_div_of_pos_left two_pos (by positivity) (by gcongr)
  linarith

private lemma voutier_thresh_4 :
    2 / (Real.log (3 * ((4 : ℕ) : ℝ))) ^ 3 < Real.log (57 / 50 : ℝ) := by
  refine voutier_thresh_of (L0 := 2.4849) (t0 := 0.131) (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 * ((4 : ℕ) : ℝ)) = 3 * 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private lemma voutier_thresh_6 :
    2 / (Real.log (3 * ((6 : ℕ) : ℝ))) ^ 3 < Real.log (109 / 100 : ℝ) := by
  refine voutier_thresh_of (L0 := 2.8903) (t0 := 0.086) (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 * ((6 : ℕ) : ℝ)) = 3 * 3 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private lemma voutier_thresh_8 :
    2 / (Real.log (3 * ((8 : ℕ) : ℝ))) ^ 3 < Real.log (213 / 200 : ℝ) := by
  refine voutier_thresh_of (L0 := 3.178) (t0 := 0.0629) (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 * ((8 : ℕ) : ℝ)) = 3 * 2 * 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private def checkBoundsTable (d num den : ℕ) (B : List ℤ) : Bool :=
  (List.range 24).all fun i =>
    let k := i + 1; let nk := (num : ℤ) ^ k; let dk := (den : ℤ) ^ k; let prod := nk * dk
    ((d : ℤ) - 2) * prod + nk * nk + dk * dk < (B.getD k 0 + 1) * prod

private theorem checkBoundsTable_4 : checkBoundsTable 4 57 50 B4 = true := by decide
private theorem checkBoundsTable_6 : checkBoundsTable 6 109 100 B6 = true := by decide
private theorem checkBoundsTable_8 : checkBoundsTable 8 213 200 B8 = true := by decide

private lemma int_abs_le_B_of_checkBoundsTable {d num den : ℕ} {B : List ℤ}
    (hnum : 0 < num) (hden : 0 < den) (htab : checkBoundsTable d num den B = true)
    {s : ℤ} {k : ℕ} (hk1 : 1 ≤ k) (hk24 : k ≤ 24)
    (hs : (|s| : ℝ) ≤ (d : ℝ) - 2 + ((num : ℝ) / (den : ℝ)) ^ k +
      ((num : ℝ) / (den : ℝ))⁻¹ ^ k) :
    |s| ≤ B.getD k 0 := by
  have hall := List.all_eq_true.mp htab (k - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hk1, decide_eq_true_eq] at hall
  have hnum_pos : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hprod_pos : (0 : ℝ) < (num : ℝ) ^ k * (den : ℝ) ^ k := by positivity
  have hreal : ((d : ℝ) - 2) * ((num : ℝ) ^ k * (den : ℝ) ^ k) +
      (num : ℝ) ^ k * (num : ℝ) ^ k + (den : ℝ) ^ k * (den : ℝ) ^ k <
      ((B.getD k 0 : ℝ) + 1) * ((num : ℝ) ^ k * (den : ℝ) ^ k) := by exact_mod_cast hall
  have hlt :
      (d : ℝ) - 2 + ((num : ℝ) / (den : ℝ)) ^ k + ((num : ℝ) / (den : ℝ))⁻¹ ^ k <
      (B.getD k 0 : ℝ) + 1 := by
    have hmul : ((d : ℝ) - 2 + ((num : ℝ) / (den : ℝ)) ^ k +
        ((num : ℝ) / (den : ℝ))⁻¹ ^ k) * ((num : ℝ) ^ k * (den : ℝ) ^ k) =
        ((d : ℝ) - 2) * ((num : ℝ) ^ k * (den : ℝ) ^ k) +
          (num : ℝ) ^ k * (num : ℝ) ^ k + (den : ℝ) ^ k * (den : ℝ) ^ k := by
      rw [inv_div, div_pow, div_pow]; field_simp [hnum_pos.ne', hden_pos.ne']
    nlinarith
  have hlt_z : |s| < B.getD k 0 + 1 := by exact_mod_cast hs.trans_lt hlt
  omega

/-- Coefficient formula for `p.comp (-X)`. -/
private lemma coeff_comp_neg_X (p : ℤ[X]) (j : ℕ) :
    (p.comp (-X)).coeff j = (-1) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' generalizing j with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, show (-1 : ℤ[X]) = C (-1) by simp, ← map_pow, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

/-- Negating the indeterminate `f ↦ f.comp (-X)` preserves monic even-degree reciprocity and
multiplies `intPowerSum f k` by `(-1)^k`. -/
private lemma comp_neg_X_properties {f : ℤ[X]} {r : ℕ} (hf_deg : f.natDegree = 2 * r)
    (hf_mon : f.Monic) (hrec : f = f.reverse) :
    let g := f.comp (-X)
    g.natDegree = 2 * r ∧ g.Monic ∧ g = g.reverse ∧
      ∀ k, 1 ≤ k → intPowerSum g k = (-1) ^ k * intPowerSum f k := by
  set g := f.comp (-X)
  have hg_coeff : ∀ j, g.coeff j = (-1) ^ j * f.coeff j := coeff_comp_neg_X f
  have hg_deg : g.natDegree = 2 * r := by
    have hle : g.natDegree ≤ 2 * r := by
      rw [← hf_deg]
      exact (Polynomial.natDegree_comp_le).trans (by simp)
    have hne : g.coeff (2 * r) ≠ 0 := by
      rw [hg_coeff, ← hf_deg, hf_mon.coeff_natDegree, mul_one, hf_deg,
        Even.neg_one_pow (even_two_mul r)]
      exact one_ne_zero
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  have hg_mon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_coeff, ← hf_deg,
      hf_mon.coeff_natDegree, hf_deg, Even.neg_one_pow (even_two_mul r), one_mul]
  have hg_rec : g = g.reverse := by
    ext j
    by_cases hj : j ≤ 2 * r
    · rw [Polynomial.coeff_reverse, hg_deg, Polynomial.revAt_le hj, hg_coeff, hg_coeff]
      have hpar : (-1 : ℤ) ^ (2 * r - j) = (-1 : ℤ) ^ j := by
        have h1 : (-1 : ℤ) ^ (2 * r - j) * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hj, Even.neg_one_pow (even_two_mul r)]
        rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] at h1 ⊢ <;> omega
      rw [hpar]
      conv_lhs => rw [hrec]
      rw [Polynomial.coeff_reverse, hf_deg, Polynomial.revAt_le hj]
    · have hrev_le : g.reverse.natDegree ≤ 2 * r :=
        (Polynomial.reverse_natDegree_le g).trans hg_deg.le
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.reverse.natDegree < j)]
  have hg_top : ∀ j, topCoeff g j = (-1) ^ j * topCoeff f j := by
    intro j
    simp only [topCoeff, hg_deg, hf_deg]
    split_ifs with hj
    · rw [hg_coeff]
      have hpar : (-1 : ℤ) ^ (2 * r - j) = (-1 : ℤ) ^ j := by
        have h1 : (-1 : ℤ) ^ (2 * r - j) * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hj, Even.neg_one_pow (even_two_mul r)]
        rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] at h1 ⊢ <;> omega
      rw [hpar]
    · ring
  refine ⟨hg_deg, hg_mon, hg_rec, ?_⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      rw [intPowerSum, intPowerSum, hg_top (m + 1)]
      have hsum : ∑ j ∈ Finset.range m,
            topCoeff g (j + 1) * intPowerSum g (m - j) =
          (-1 : ℤ) ^ (m + 1) * ∑ j ∈ Finset.range m,
            topCoeff f (j + 1) * intPowerSum f (m - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m := Finset.mem_range.mp hj
        rw [hg_top (j + 1), ih (m - j) (by omega) (by omega)]
        have hpow : (-1 : ℤ) ^ (j + 1) * (-1 : ℤ) ^ (m - j) = (-1 : ℤ) ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        calc (-1) ^ (j + 1) * topCoeff f (j + 1) * ((-1) ^ (m - j) * intPowerSum f (m - j))
            = ((-1) ^ (j + 1) * (-1) ^ (m - j)) *
                (topCoeff f (j + 1) * intPowerSum f (m - j)) := by ring
          _ = (-1) ^ (m + 1) * (topCoeff f (j + 1) * intPowerSum f (m - j)) := by rw [hpow]
      rw [hsum]
      ring

/-- Combine the 9 sliced certificates for `d = 8` (indexed by `s1 = intPowerSum g 1 ∈ {0..8}`). -/
private lemma elim_d8_of_bounds {F : Type*} [Field F] {α : F} (hord : ¬IsOfFinOrder α)
    {g : ℤ[X]} (hg_deg : g.natDegree = 8) (hg_mon : g.Monic) (hg_rec : g = g.reverse)
    (hg_root : aeval α g = 0) (hs1_nn : 0 ≤ intPowerSum g 1)
    (hB : ∀ m, 1 ≤ m → m ≤ 24 → |intPowerSum g m| ≤ B8.getD m 0) : False := by
  have hs1_le : intPowerSum g 1 ≤ 8 :=
    (le_of_abs_le (hB 1 le_rfl (by norm_num))).trans (by decide)
  have htop1 : topCoeff g 1 = -intPowerSum g 1 := by simp [intPowerSum]
  have hB8_nn : ∀ k, 1 ≤ k → k ≤ 4 → 0 ≤ B8.getD k 0 := by
    intro k hk1 hk4; interval_cases k <;> decide
  have run_slice : ∀ (s1 : ℕ) (tbl : List (List ℤ × List ℕ)),
      intPowerSum g 1 = (s1 : ℤ) →
      tbl ∈ [table4, table6, table8_0, table8_1, table8_2, table8_3, table8_4, table8_5,
        table8_6, table8_7, table8_8] →
      dfsRecip (tbl.map Prod.fst) 3 8 B8 2 [-(s1 : ℤ)] [(s1 : ℤ)] = true → False := by
    intro s1 tbl hs1 hmem_tbl hcert
    obtain ⟨aRev', haEq, hmem⟩ := dfsRecip_sound (r := 4) (by norm_num) (by norm_num)
      hg_deg hg_mon hg_rec hB8_nn hs1_nn hB 3 2 [-(s1 : ℤ)] [(s1 : ℤ)]
      (by norm_num) (by norm_num) rfl rfl
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; simp [List.getD, htop1, hs1])
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; simp [List.getD, hs1]) hcert
    exact table_contra hord (List.all_eq_true.mp checkTable_all tbl hmem_tbl) hmem
      (by rw [haEq]; exact hg_root)
  have hnat : intPowerSum g 1 = ((intPowerSum g 1).toNat : ℤ) :=
    (Int.toNat_of_nonneg hs1_nn).symm
  have hle8 : (intPowerSum g 1).toNat ≤ 8 := by omega
  interval_cases hn : (intPowerSum g 1).toNat
  · exact run_slice 0 table8_0 (by omega) (by simp) cert_d8_0
  · exact run_slice 1 table8_1 (by omega) (by simp) cert_d8_1
  · exact run_slice 2 table8_2 (by omega) (by simp) cert_d8_2
  · exact run_slice 3 table8_3 (by omega) (by simp) cert_d8_3
  · exact run_slice 4 table8_4 (by omega) (by simp) cert_d8_4
  · exact run_slice 5 table8_5 (by omega) (by simp) cert_d8_5
  · exact run_slice 6 table8_6 (by omega) (by simp) cert_d8_6
  · exact run_slice 7 table8_7 (by omega) (by simp) cert_d8_7
  · exact run_slice 8 table8_8 (by omega) (by simp) cert_d8_8

/-- **Voutier's Corollary 2 for small even reciprocal degrees `d ∈ {4, 6, 8}`** under standard
Lean axioms. -/
theorem two_div_log_three_mul_cube_lt_log_of_natDegree_mem_four_six_eight
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hord : ¬IsOfFinOrder α)
    (hlc : (TauCeti.primitiveMinpoly α).leadingCoeff = 1)
    (hc0 : (TauCeti.primitiveMinpoly α).coeff 0 = 1)
    (hrec : TauCeti.primitiveMinpoly α = (TauCeti.primitiveMinpoly α).reverse)
    (hd : (minpoly ℚ α).natDegree = 4 ∨ (minpoly ℚ α).natDegree = 6 ∨
      (minpoly ℚ α).natDegree = 8) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  set f := TauCeti.primitiveMinpoly α
  have hf_deg_eq : f.natDegree = (minpoly ℚ α).natDegree := TauCeti.natDegree_primitiveMinpoly α
  have hf_mon : f.Monic := hlc
  have hf_root : aeval α f = 0 := TauCeti.aeval_primitiveMinpoly hα
  have with_nonneg_s1 : ∀ (r num den : ℕ) (B : List ℤ),
      (minpoly ℚ α).natDegree = 2 * r → 0 < num → 0 < den →
      2 / (Real.log (3 * ((2 * r : ℕ) : ℝ))) ^ 3 < Real.log ((num : ℝ) / (den : ℝ)) →
      checkBoundsTable (2 * r) num den B = true →
      (∀ (γ : F) (g : ℤ[X]), ¬IsOfFinOrder γ → g.natDegree = 2 * r → g.Monic →
        g = g.reverse → aeval γ g = 0 → 0 ≤ intPowerSum g 1 →
        (∀ m, 1 ≤ m → m ≤ 24 → |intPowerSum g m| ≤ B.getD m 0) → False) →
      2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
        Real.log (TauCeti.mahlerMeasure α) := by
    intro r num den B hdeg hnum hden hthresh htab helim
    by_contra hnot
    push Not at hnot
    have hM_le : TauCeti.mahlerMeasure α ≤ (num : ℝ) / (den : ℝ) := by
      have hM_pos : 0 < TauCeti.mahlerMeasure α :=
        lt_of_lt_of_le zero_lt_one (TauCeti.one_le_mahlerMeasure α)
      have hq_pos : 0 < (num : ℝ) / (den : ℝ) := by positivity
      have hlog_le :
          Real.log (TauCeti.mahlerMeasure α) ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
        rw [hdeg] at hnot
        exact hnot.trans hthresh.le
      exact (Real.log_le_log_iff hM_pos hq_pos).mp hlog_le
    have hps_bd : ∀ m, 1 ≤ m → m ≤ 24 → |intPowerSum f m| ≤ B.getD m 0 := by
      intro m hm1 hm24
      have h1 := abs_intPowerSum_le_of_reciprocal hlc hc0 hrec hM_le hm1
      rw [hf_deg_eq, hdeg] at h1
      exact int_abs_le_B_of_checkBoundsTable hnum hden htab hm1 hm24 (by exact_mod_cast h1)
    by_cases hs1 : 0 ≤ intPowerSum f 1
    · exact helim α f hord (by rw [hf_deg_eq, hdeg]) hf_mon hrec hf_root hs1 hps_bd
    · obtain ⟨hg_deg, hg_mon, hg_rec, hg_ps⟩ :=
        comp_neg_X_properties (by rw [hf_deg_eq, hdeg]) hf_mon hrec
      have hgs1 : 0 ≤ intPowerSum (f.comp (-X)) 1 := by rw [hg_ps 1 le_rfl]; omega
      have hgps_bd :
          ∀ m, 1 ≤ m → m ≤ 24 → |intPowerSum (f.comp (-X)) m| ≤ B.getD m 0 := by
        intro m hm1 hm24
        rw [hg_ps m hm1, abs_mul]
        have h1 : |(-1 : ℤ) ^ m| = 1 := by
          rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]
        rw [h1, one_mul]
        exact hps_bd m hm1 hm24
      have hord_neg : ¬IsOfFinOrder (-α) := by
        intro h
        rw [isOfFinOrder_iff_pow_eq_one] at h
        rcases h with ⟨n, hn, hpow⟩
        have h2 : α ^ (2 * n) = 1 := by
          calc α ^ (2 * n) = (α ^ 2) ^ n := by rw [pow_mul]
            _ = ((-α) ^ 2) ^ n := by simp
            _ = ((-α) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
            _ = 1 := by rw [hpow, one_pow]
        exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, h2⟩)
      have hg_root : aeval (-α) (f.comp (-X)) = 0 := by
        rw [Polynomial.aeval_comp]
        simpa using hf_root
      exact helim (-α) (f.comp (-X)) hord_neg hg_deg hg_mon hg_rec hg_root hgs1 hgps_bd
  rcases hd with h4 | h6 | h8
  · exact with_nonneg_s1 2 57 50 B4 h4 (by norm_num) (by norm_num)
      (by simpa using voutier_thresh_4) checkBoundsTable_4 fun γ g hγord hg_deg hg_mon hg_rec
        hg_root hs1 hps => by
      obtain ⟨aRev', haEq, hmem⟩ := dfsRecip_sound (r := 2) (by norm_num) (by norm_num)
        hg_deg hg_mon hg_rec (by intro k hk1 hk2; interval_cases k <;> decide)
        hs1 hps 2 1 [] [] (by norm_num) le_rfl rfl rfl (by simp) (by simp) cert_d4
      exact table_contra hγord (List.all_eq_true.mp checkTable_all table4 (by simp)) hmem
        (by rw [haEq]; exact hg_root)
  · exact with_nonneg_s1 3 109 100 B6 h6 (by norm_num) (by norm_num)
      (by simpa using voutier_thresh_6) checkBoundsTable_6 fun γ g hγord hg_deg hg_mon hg_rec
        hg_root hs1 hps => by
      obtain ⟨aRev', haEq, hmem⟩ := dfsRecip_sound (r := 3) (by norm_num) (by norm_num)
        hg_deg hg_mon hg_rec (by intro k hk1 hk2; interval_cases k <;> decide)
        hs1 hps 3 1 [] [] (by norm_num) le_rfl rfl rfl (by simp) (by simp) cert_d6
      exact table_contra hγord (List.all_eq_true.mp checkTable_all table6 (by simp)) hmem
        (by rw [haEq]; exact hg_root)
  · exact with_nonneg_s1 4 213 200 B8 h8 (by norm_num) (by norm_num)
      (by simpa using voutier_thresh_8) checkBoundsTable_8 fun γ g hγord hg_deg hg_mon hg_rec
        hg_root hs1 hps =>
      elim_d8_of_bounds hγord hg_deg hg_mon hg_rec hg_root hs1 hps

end PaperLib.NumberField.Voutier
