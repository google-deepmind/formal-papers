module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.ProgressionFree
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Rankin's Progression-Free Construction and Polynomial Progression Avoidance

This module develops polynomial progression avoidance (`Finset.AvoidsPolyProg`) and proves Rankin's
density lower bound for `k`-term arithmetic-progression-free subsets of `Finset.Icc 1 N` for all
`k ≥ 3`:

1. **Polynomial progression avoidance** (`Finset.AvoidsPolyProg`): a subset `A : Finset ℕ` avoids
   `k`-term polynomial progressions of degree at most `D` if no nonconstant polynomial `P : ℝ[X]`
   with `1 ≤ P.degree ≤ D` maps `0, 1, ..., k - 1` into `A`. Includes `avoidsPolyProg_def`,
   `avoidsPolyProg_iff`, monotonicity in subset/degree/length, empty and sharp singleton bounds,
   equivalence with `k`-term arithmetic-progression avoidance at `D = 1`, and concrete interval
   witnesses.
2. **Base-case polynomial progression avoidance** (`Finset.exists_avoidsPolyProg_base`): for
   `1 ≤ D` and `2 * D + 1 ≤ k`, carry-free base-`(2 ^ (D + 1) * d)` Behrend sphere slices yield
   `A ⊆ Finset.Icc 1 N` of size at least `N * exp (-C * (log N) ^ (1 / 2))` avoiding
   `AvoidsPolyProg D k`. Vanishing `(D + 1)`-st forward differences pass carry-free to coordinate
   digits, Lagrange interpolation reconstructs degree-`≤ D` coordinate polynomials `Q_i`, and
   descending induction on `2 * m` forces each `Q_i` constant.
3. **Rankin's degree-doubling lift** (`Finset.exists_avoidsPolyProg_by_step`): induction on `j`
   constructs for `1 ≤ D` and `2 ^ (j + 1) * D + 1 ≤ k` dense subsets `A ⊆ Finset.Icc 1 N` of
   size at least `N * exp (-C * (log N) ^ (1 / (j + 2)))` satisfying `AvoidsPolyProg D k A`,
   pigeonholing a shifted sphere shell against an inductive set avoiding `AvoidsPolyProg (2 * D) k`.
4. **Rankin's `k`-AP-free bound** (`Finset.exists_rankin_arithProg_free`): specializing `j` to
   `Nat.clog 2 k - 2` and `D = 1` yields for every `k ≥ 3` a dense `k`-AP-free subset
   `A ⊆ Finset.Icc 1 N` of size at least `N * exp (-C * (log N) ^ (1 / Nat.clog 2 k))`.

## Main declarations

* `Finset.AvoidsPolyProg`, `Finset.avoidsPolyProg_def`, `Finset.avoidsPolyProg_iff`
* `Finset.AvoidsPolyProg.mono_subset`, `Finset.AvoidsPolyProg.mono_degree`,
  `Finset.AvoidsPolyProg.mono_length`
* `Finset.avoidsPolyProg_empty`, `Finset.avoidsPolyProg_singleton`,
  `Finset.avoidsPolyProg_one_iff_arithProg_free`
* `Finset.not_avoidsPolyProg_Icc`, `Finset.not_avoidsPolyProg_quad_Icc_seventeen`,
  `Finset.not_avoidsPolyProg_singleton_of_le`
* `Finset.exists_avoidsPolyProg_base`
* `Finset.exists_avoidsPolyProg_by_step`
* `Finset.exists_rankin_arithProg_free`

## References

* Vojtech Rödl, Marcelo Sales, *A blurred view of Van der Waerden type theorems*,
  arXiv:2102.04651 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators fwdDiff

namespace Finset

section AvoidsPolyProg

/-- A finite set `A : Finset ℕ` avoids `k`-term polynomial progressions of degree at most `D`
(`Finset.AvoidsPolyProg D k A`) if no real polynomial `P : Polynomial ℝ` with `1 ≤ P.degree ≤ D`
maps every `t : Fin k` into `(A : Set ℝ)`. -/
def AvoidsPolyProg (D k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ P : Polynomial ℝ, 1 ≤ P.degree → P.degree ≤ (D : WithBot ℕ) →
    ¬ ∀ t : Fin k, ∃ a ∈ A, P.eval (t.val : ℝ) = (a : ℝ)

/-- Definitional equality for `Finset.AvoidsPolyProg`. -/
theorem avoidsPolyProg_def (D k : ℕ) (A : Finset ℕ) :
    AvoidsPolyProg D k A =
      ∀ P : Polynomial ℝ, 1 ≤ P.degree → P.degree ≤ (D : WithBot ℕ) →
        ¬ ∀ t : Fin k, ∃ a ∈ A, P.eval (t.val : ℝ) = (a : ℝ) :=
  rfl

/-- Characterization of `Finset.AvoidsPolyProg`. -/
@[simp, grind =]
theorem avoidsPolyProg_iff {D k : ℕ} {A : Finset ℕ} :
    AvoidsPolyProg D k A ↔
      ∀ P : Polynomial ℝ, 1 ≤ P.degree → P.degree ≤ (D : WithBot ℕ) →
        ¬ ∀ t : Fin k, ∃ a ∈ A, P.eval (t.val : ℝ) = (a : ℝ) :=
  Iff.rfl

/-- Polynomial progression avoidance is downward closed under subset inclusion. -/
theorem AvoidsPolyProg.mono_subset {D k : ℕ} {A B : Finset ℕ}
    (hB : AvoidsPolyProg D k B) (hAB : A ⊆ B) : AvoidsPolyProg D k A :=
  fun P hlo hhi hvals ↦ hB P hlo hhi fun t ↦
    let ⟨a, ha, hPa⟩ := hvals t
    ⟨a, hAB ha, hPa⟩

/-- Polynomial progression avoidance is downward closed in the degree bound `D`. -/
theorem AvoidsPolyProg.mono_degree {D₁ D₂ k : ℕ} {A : Finset ℕ}
    (h : AvoidsPolyProg D₂ k A) (hD : D₁ ≤ D₂) : AvoidsPolyProg D₁ k A :=
  fun P hlo hhi ↦ h P hlo (le_trans hhi (WithBot.coe_le_coe.mpr hD))

/-- Polynomial progression avoidance is upward closed in the progression length `k`. -/
theorem AvoidsPolyProg.mono_length {D k₁ k₂ : ℕ} {A : Finset ℕ}
    (h : AvoidsPolyProg D k₁ A) (hk : k₁ ≤ k₂) : AvoidsPolyProg D k₂ A :=
  fun P hlo hhi hvals ↦ h P hlo hhi fun t ↦ hvals ⟨t.val, lt_of_lt_of_le t.isLt hk⟩

/-- For any positive length `1 ≤ k`, the empty set avoids all polynomial progressions. -/
theorem avoidsPolyProg_empty {D k : ℕ} (hk : 1 ≤ k) : AvoidsPolyProg D k ∅ := by
  intro P _ _ hvals
  obtain ⟨a, ha, _⟩ := hvals ⟨0, hk⟩
  exact notMem_empty a ha

/-- A singleton `{a}` avoids `k`-term polynomial progressions of degree at most `D` whenever
`D < k`. -/
theorem avoidsPolyProg_singleton {D k a : ℕ} (hDk : D < k) : AvoidsPolyProg D k {a} := by
  intro P hlo hhi hvals
  have hsub_deg : (P - Polynomial.C (a : ℝ)).degree < (#(Finset.range k) : WithBot ℕ) := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
    refine max_lt ?_ ?_
    · exact lt_of_le_of_lt hhi (WithBot.coe_lt_coe.mpr hDk)
    · exact lt_of_le_of_lt Polynomial.degree_C_le
        (WithBot.coe_lt_coe.mpr (Nat.zero_lt_of_lt hDk))
  have hroots : ∀ x ∈ (Finset.range k).image (Nat.cast : ℕ → ℝ),
      (P - Polynomial.C (a : ℝ)).eval x = 0 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, hPb⟩ := hvals ⟨t, mem_range.mp ht⟩
    rw [mem_singleton.mp hb] at hPb
    simp [hPb]
  have hcard : #((Finset.range k).image (Nat.cast : ℕ → ℝ)) = k := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hzero : P - Polynomial.C (a : ℝ) = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ ?_ hroots
    rwa [hcard, ← card_range k]
  have hP : P = Polynomial.C (a : ℝ) := sub_eq_zero.mp hzero
  have hdeg0 : P.degree ≤ 0 := by rw [hP]; exact Polynomial.degree_C_le
  exact not_lt_of_ge (le_trans hlo hdeg0) (by decide : (0 : WithBot ℕ) < 1)

/-- For `k ≥ 2`, avoiding `k`-term polynomial progressions of degree at most `1` is equivalent to
avoiding nontrivial `k`-term arithmetic progressions `a, a + Δ, ..., a + (k - 1) * Δ` (`1 ≤ Δ`).
-/
theorem avoidsPolyProg_one_iff_arithProg_free {k : ℕ} (hk : 2 ≤ k) {A : Finset ℕ} :
    AvoidsPolyProg 1 k A ↔ ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈ A := by
  constructor
  · intro hA a Δ hΔ hprog
    let P : Polynomial ℝ := Polynomial.C (a : ℝ) + Polynomial.C (Δ : ℝ) * Polynomial.X
    have hΔR : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCX : (Polynomial.C (Δ : ℝ) * Polynomial.X).degree = 1 :=
      Polynomial.degree_C_mul_X hΔR
    have hCa : (Polynomial.C (a : ℝ)).degree < (Polynomial.C (Δ : ℝ) * Polynomial.X).degree := by
      rw [hCX]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide : (0 : WithBot ℕ) < 1)
    have hPdeg : P.degree = 1 := by
      dsimp only [P]
      rw [Polynomial.degree_add_eq_right_of_degree_lt hCa, hCX]
    refine hA P (by rw [hPdeg]) (by rw [hPdeg]; rfl) fun t ↦ ?_
    refine ⟨a + t.val * Δ, hprog t.val t.isLt, ?_⟩
    dsimp only [P]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    push_cast
    ring
  · intro hAP P hlo hhi hvals
    have hnatdeg : P.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le hhi
    have heval : ∀ r : ℝ, P.eval r = P.coeff 0 + P.coeff 1 * r := fun r ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hnatdeg)]
      simp [Finset.sum_range_succ]
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hlo
      exact not_lt_of_ge hlo (WithBot.bot_lt_coe 1)
    have hdeg_eq : P.degree = 1 := le_antisymm hhi hlo
    have hnat_eq : P.natDegree = 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some (by simpa using hdeg_eq)
    have hc1_ne : P.coeff 1 ≠ 0 := by
      rw [← hnat_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hPne
    choose x hx_mem hx_eval using hvals
    let t₀ : Fin k := ⟨0, by omega⟩
    let t₁ : Fin k := ⟨1, by omega⟩
    have hc0 : P.coeff 0 = (x t₀ : ℝ) := by
      have h0 := hx_eval t₀
      rw [heval] at h0
      simpa [t₀] using h0
    have hc1 : P.coeff 1 = (x t₁ : ℝ) - (x t₀ : ℝ) := by
      have h1 := hx_eval t₁
      rw [heval] at h1
      simp only [t₁, Nat.cast_one, mul_one] at h1
      linarith
    have hx_ne : x t₀ ≠ x t₁ := by
      intro heq
      apply hc1_ne
      rw [hc1, heq, sub_self]
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · refine hAP (x t₀) (x t₁ - x t₀) (by omega) fun t ht ↦ ?_
      have hEqR : ((x t₀ + t * (x t₁ - x t₀) : ℕ) : ℝ) = ((x ⟨t, ht⟩ : ℕ) : ℝ) := by
        have hdiff : ((x t₁ - x t₀ : ℕ) : ℝ) = (x t₁ : ℝ) - (x t₀ : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
        rw [← hx_eval ⟨t, ht⟩, heval, hc0, hc1]
        push_cast
        rw [hdiff]
        ring
      have hEq : x t₀ + t * (x t₁ - x t₀) = x ⟨t, ht⟩ := Nat.cast_injective hEqR
      rw [hEq]
      exact hx_mem ⟨t, ht⟩
    · let Δ : ℕ := x t₀ - x t₁
      let tlast : Fin k := ⟨k - 1, by omega⟩
      refine hAP (x tlast) Δ (by dsimp only [Δ]; omega) fun t ht ↦ ?_
      have hdiff : (Δ : ℝ) = (x t₀ : ℝ) - (x t₁ : ℝ) := by
        dsimp only [Δ]
        rw [Nat.cast_sub (le_of_lt hgt)]
      have hlast_eval : (x tlast : ℝ) = (x t₀ : ℝ) - (Δ : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        rw [← hx_eval tlast, heval, hc0, hc1, hdiff]
        dsimp only [tlast]
        ring
      have hEqR : ((x tlast + t * Δ : ℕ) : ℝ) = ((x ⟨k - 1 - t, by omega⟩ : ℕ) : ℝ) := by
        have hsub : ((k - 1 - t : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) - (t : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [← hx_eval ⟨k - 1 - t, by omega⟩, heval, hc0, hc1]
        push_cast
        rw [hlast_eval, hdiff, hsub]
        ring
      have hEq : x tlast + t * Δ = x ⟨k - 1 - t, by omega⟩ := Nat.cast_injective hEqR
      rw [hEq]
      exact hx_mem ⟨k - 1 - t, by omega⟩

/-- The interval `Finset.Icc 1 k` fails `AvoidsPolyProg D k` for every `1 ≤ D`,
witnessed by `X + 1`. -/
theorem not_avoidsPolyProg_Icc {D k : ℕ} (hD : 1 ≤ D) :
    ¬ AvoidsPolyProg D k (Finset.Icc 1 k) := by
  intro hA
  let P : Polynomial ℝ := Polynomial.X + 1
  have hPdeg : P.degree = 1 := by
    dsimp only [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X
    · rw [Polynomial.degree_X, Polynomial.degree_one]
      decide
  refine hA P (by rw [hPdeg]) (by rw [hPdeg]; exact WithBot.coe_le_coe.mpr hD) fun t ↦ ?_
  refine ⟨t.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  dsimp only [P]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  rfl

/-- The interval `Finset.Icc 1 17` fails `AvoidsPolyProg 2 5`, witnessed by the genuine quadratic
polynomial `X ^ 2 + 1`. -/
theorem not_avoidsPolyProg_quad_Icc_seventeen :
    ¬ AvoidsPolyProg 2 5 (Finset.Icc 1 17) := by
  intro hA
  let P : Polynomial ℝ := Polynomial.X ^ 2 + 1
  have hX2 : (Polynomial.X ^ 2 : Polynomial ℝ).degree = 2 := Polynomial.degree_X_pow 2
  have hPdeg : P.degree = 2 := by
    dsimp only [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · exact hX2
    · rw [hX2, Polynomial.degree_one]
      decide
  refine hA P (by rw [hPdeg]; decide) (by rw [hPdeg]; exact le_rfl) fun t ↦ ?_
  have hmem : t.val ^ 2 + 1 ∈ Finset.Icc 1 17 := by
    rw [mem_Icc]
    have ht : t.val ≤ 4 := by omega
    refine ⟨by omega, ?_⟩
    nlinarith
  refine ⟨t.val ^ 2 + 1, hmem, ?_⟩
  dsimp only [P]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  push_cast
  rfl

/-- Sharpness of `avoidsPolyProg_singleton`: when `1 ≤ k ≤ D`, every singleton `{a}` fails
`AvoidsPolyProg D k`. -/
theorem not_avoidsPolyProg_singleton_of_le {D k a : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D) :
    ¬ AvoidsPolyProg D k {a} := by
  intro hA
  let Q : Polynomial ℝ := ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))
  let P : Polynomial ℝ := Polynomial.C (a : ℝ) + Q
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic (Finset.range k) _ fun j _ ↦ Polynomial.monic_X_sub_C (j : ℝ)
  have hQ_natDeg : Q.natDegree = k := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic (Finset.range k)
      (fun j : ℕ ↦ Polynomial.X - Polynomial.C (j : ℝ))
      fun j _ ↦ Polynomial.monic_X_sub_C (j : ℝ)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hQ_deg : Q.degree = (k : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
  have hCa_lt : (Polynomial.C (a : ℝ)).degree < Q.degree := by
    rw [hQ_deg]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hk)
  have hP_deg : P.degree = (k : WithBot ℕ) := by
    dsimp only [P]
    rw [Polynomial.degree_add_eq_right_of_degree_lt hCa_lt, hQ_deg]
  refine hA P (by rw [hP_deg]; exact WithBot.coe_le_coe.mpr hk)
    (by rw [hP_deg]; exact WithBot.coe_le_coe.mpr hkD) fun t ↦ ?_
  refine ⟨a, mem_singleton_self a, ?_⟩
  have hQ_zero : Q.eval (t.val : ℝ) = 0 := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (mem_range.mpr t.isLt) (by simp)
  dsimp only [P]
  simp [hQ_zero]

end AvoidsPolyProg

section ForwardDifferenceAndSphere

/-- Alternating binomial identity: `∑ r ∈ range (D + 2), (-1) ^ (D + 1 - r) * (D + 1).choose r = 0`
in `ℤ`. -/
private theorem sum_range_neg_one_pow_choose (D : ℕ) :
    ∑ r ∈ Finset.range (D + 2),
      (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) = 0 := by
  have hdiff : Δ_[1]^[D + 1] (Polynomial.C (1 : ℤ)).eval = 0 :=
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (R := ℤ) (P := Polynomial.C 1)
      (n := D + 1) (by simp)
  have h0 := congrFun hdiff (0 : ℤ)
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simpa [smul_eq_mul, add_assoc] using h0

/-- Carry-free base-`(m * d)` decoding of vanishing `(D + 1)`-st forward differences: if `P` has
degree at most `D`, `2 ^ (D + 1) ≤ m`, `1 ≤ d`, and `P(t) = 1 + ∑ i, v t i * (m * d) ^ i` for
`t < k` with `v t i < d`, then each coordinate sequence `t ↦ v t i` has vanishing `(D + 1)`-st
forward differences. -/
private theorem fwdDiff_seq_zero_of_poly_encode {D k n d m : ℕ} (hd : 1 ≤ d)
    (hm : 2 ^ (D + 1) ≤ m) {P : Polynomial ℝ} (hP : P.natDegree ≤ D)
    {v : Fin k → Fin n → ℕ} (hv : ∀ t i, v t i < d)
    (hvals : ∀ t : Fin k,
      P.eval (t.val : ℝ) = ((1 + ∑ i : Fin n, v t i * (m * d) ^ i.val : ℕ) : ℝ)) :
    ∀ (i : Fin n) (t : ℕ), t + (D + 1) < k →
      ∑ r ∈ Finset.range (D + 2),
        (-1 : ℝ) ^ (D + 1 - r) * ((D + 1).choose r : ℝ) *
          (if htr : t + r < k then (v ⟨t + r, htr⟩ i : ℝ) else 0) = 0 := by
  intro i t ht
  let B : ℕ := m * d
  let w : ℕ → Fin n → ℤ := fun s j ↦ if hs : s < k then (v ⟨s, hs⟩ j : ℤ) else 0
  have hPdiff : Δ_[1]^[D + 1] P.eval (t : ℝ) = 0 := by
    have h0 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) (n := D + 1)
      (Nat.lt_succ_of_le hP)
    exact congrFun h0 (t : ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at hPdiff
  have hsumR :
      ∑ r ∈ Finset.range (D + 2),
        ((-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ)) *
          ((1 + ∑ j : Fin n, (w (t + r) j : ℝ) * (B : ℝ) ^ j.val)) = 0 := by
    rw [← hPdiff]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < D + 2 := mem_range.mp hr
    have htr : t + r < k := by omega
    have harg : (t : ℝ) + r • (1 : ℝ) = ((⟨t + r, htr⟩ : Fin k).val : ℝ) := by
      simp [nsmul_eq_mul]
    rw [zsmul_eq_mul, harg, hvals ⟨t + r, htr⟩]
    dsimp only [w, B]
    simp only [htr, ↓reduceDIte]
    push_cast
    rfl
  have hsumZ_raw :
      ∑ r ∈ Finset.range (D + 2),
        ((-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ)) *
          (1 + ∑ j : Fin n, w (t + r) j * (B : ℤ) ^ j.val) = 0 := by
    exact_mod_cast hsumR
  have hsumZ :
      ∑ j : Fin n,
        (∑ r ∈ Finset.range (D + 2),
          (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * w (t + r) j) *
          (B : ℤ) ^ j.val = 0 := by
    have hconst :
        ∑ r ∈ Finset.range (D + 2),
          (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * 1 = 0 := by
      simpa [mul_one] using sum_range_neg_one_pow_choose D
    have hsplit :
        ∑ r ∈ Finset.range (D + 2),
          ((-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ)) *
            (1 + ∑ j : Fin n, w (t + r) j * (B : ℤ) ^ j.val) =
          (∑ r ∈ Finset.range (D + 2),
            (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * 1) +
          ∑ j : Fin n,
            (∑ r ∈ Finset.range (D + 2),
              (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * w (t + r) j) *
              (B : ℤ) ^ j.val := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      ring
    rw [hsplit, hconst, zero_add] at hsumZ_raw
    exact hsumZ_raw
  have hbound :
      ∀ j : Fin n,
        |∑ r ∈ Finset.range (D + 2),
          (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * w (t + r) j| < (B : ℤ) := by
    intro j
    have hw_nonneg : ∀ r : ℕ, 0 ≤ w (t + r) j := fun r ↦ by
      dsimp only [w]
      split_ifs <;> omega
    have hw_le : ∀ r : ℕ, w (t + r) j ≤ (d : ℤ) - 1 := fun r ↦ by
      dsimp only [w]
      split_ifs with hs
      · have hlt := hv ⟨t + r, hs⟩ j
        omega
      · omega
    calc
      |∑ r ∈ Finset.range (D + 2),
          (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * w (t + r) j|
        ≤ ∑ r ∈ Finset.range (D + 2),
            |(-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * w (t + r) j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.range (D + 2), ((D + 1).choose r : ℤ) * w (t + r) j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (hw_nonneg r)]
      _ ≤ ∑ r ∈ Finset.range (D + 2), ((D + 1).choose r : ℤ) * ((d : ℤ) - 1) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hw_le r) (Nat.cast_nonneg _)
      _ = (∑ r ∈ Finset.range (D + 2), ((D + 1).choose r : ℤ)) * ((d : ℤ) - 1) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 : ℤ) ^ (D + 1) * ((d : ℤ) - 1) := by
          have hchoose : ∑ r ∈ Finset.range (D + 2), (D + 1).choose r = 2 ^ (D + 1) :=
            Nat.sum_range_choose (D + 1)
          have hchooseZ :
              ∑ r ∈ Finset.range (D + 2), ((D + 1).choose r : ℤ) = (2 : ℤ) ^ (D + 1) := by
            exact_mod_cast hchoose
          rw [hchooseZ]
      _ < (2 : ℤ) ^ (D + 1) * (d : ℤ) := by
          have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (D + 1) := by positivity
          nlinarith
      _ ≤ (B : ℤ) := by
          have hmZ : (2 : ℤ) ^ (D + 1) ≤ (m : ℤ) := by exact_mod_cast hm
          have hdZ : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
          dsimp only [B]
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right hmZ hdZ
  have hzero := eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ i
  have hzeroR :
      ((∑ r ∈ Finset.range (D + 2),
          (-1 : ℤ) ^ (D + 1 - r) * ((D + 1).choose r : ℤ) * w (t + r) i : ℤ) : ℝ) = 0 := by
    rw [hzero, Int.cast_zero]
  push_cast at hzeroR
  rw [← hzeroR]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < D + 2 := mem_range.mp hr
  have htr : t + r < k := by omega
  simp [w, htr]

/-- Reconstruction by Lagrange interpolation: a sequence `y : ℕ → ℝ` whose `(D + 1)`-st forward
differences vanish on `t + (D + 1) < k` agrees on `{0, ..., k - 1}` with a polynomial `Q : ℝ[X]`
of `natDegree ≤ D`. -/
private theorem exists_poly_of_fwdDiff_seq_zero {D k : ℕ} (y : ℕ → ℝ)
    (hy : ∀ t : ℕ, t + (D + 1) < k →
      ∑ r ∈ Finset.range (D + 2),
        (-1 : ℝ) ^ (D + 1 - r) * ((D + 1).choose r : ℝ) * y (t + r) = 0) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ D ∧ ∀ t : ℕ, t < k → Q.eval (t : ℝ) = y t := by
  let s : Finset ℕ := Finset.range (D + 1)
  let Q : Polynomial ℝ := Lagrange.interpolate s (Nat.cast : ℕ → ℝ) y
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) s := Nat.cast_injective.injOn
  have hQ_deg : Q.degree ≤ (D : WithBot ℕ) := by
    dsimp only [Q]
    simpa [s] using Lagrange.degree_interpolate_le y hinj
  have hQ_natDeg : Q.natDegree ≤ D := Polynomial.natDegree_le_of_degree_le hQ_deg
  refine ⟨Q, hQ_natDeg, fun t ht ↦ ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht_small : t < D + 1
    · exact Lagrange.eval_interpolate_at_node y hinj (mem_range.mpr ht_small)
    · push Not at ht_small
      let m : ℕ := t - (D + 1)
      have hm_eq : m + (D + 1) = t := Nat.sub_add_cancel ht_small
      have hQ_diff : Δ_[1]^[D + 1] Q.eval (m : ℝ) = 0 := by
        have h0 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := Q) (n := D + 1)
          (Nat.lt_succ_of_le hQ_natDeg)
        exact congrFun h0 (m : ℝ)
      rw [fwdDiff_iter_eq_sum_shift] at hQ_diff
      have hy_diff := hy m (by omega)
      have hQ_diff' :
          ∑ r ∈ Finset.range (D + 2),
            (-1 : ℝ) ^ (D + 1 - r) * ((D + 1).choose r : ℝ) * Q.eval ((m + r : ℕ) : ℝ) = 0 := by
        rw [← hQ_diff]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have harg : (m : ℝ) + r • (1 : ℝ) = ((m + r : ℕ) : ℝ) := by
          simp [nsmul_eq_mul]
        rw [harg, zsmul_eq_mul]
        push_cast
        rfl
      rw [Finset.sum_range_succ] at hQ_diff' hy_diff
      have hprefix :
          ∑ r ∈ Finset.range (D + 1),
            (-1 : ℝ) ^ (D + 1 - r) * ((D + 1).choose r : ℝ) * Q.eval ((m + r : ℕ) : ℝ) =
          ∑ r ∈ Finset.range (D + 1),
            (-1 : ℝ) ^ (D + 1 - r) * ((D + 1).choose r : ℝ) * y (m + r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_lt : r < D + 1 := mem_range.mp hr
        have hmr_lt : m + r < t := by omega
        rw [ih (m + r) hmr_lt (by omega)]
      rw [hprefix] at hQ_diff'
      have hlast :
          (-1 : ℝ) ^ (D + 1 - (D + 1)) * ((D + 1).choose (D + 1) : ℝ) *
              Q.eval ((m + (D + 1) : ℕ) : ℝ) =
            (-1 : ℝ) ^ (D + 1 - (D + 1)) * ((D + 1).choose (D + 1) : ℝ) * y (m + (D + 1)) := by
        linarith
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, hm_eq] at hlast
      exact hlast

/-- Combined coordinate polynomial reconstruction from a degree-`≤ D` polynomial taking values
in a carry-free base-`(m * d)` image. -/
private theorem exists_coord_polys_of_poly_eval_eq_encode {D k n d m : ℕ}
    (hd : 1 ≤ d) (hm : 2 ^ (D + 1) ≤ m) {P : Polynomial ℝ} (hP : P.natDegree ≤ D)
    {v : Fin k → Fin n → ℕ} (hv : ∀ t i, v t i < d)
    (hvals : ∀ t : Fin k,
      P.eval (t.val : ℝ) = ((1 + ∑ i : Fin n, v t i * (m * d) ^ i.val : ℕ) : ℝ)) :
    ∃ Q : Fin n → Polynomial ℝ,
      (∀ i, (Q i).natDegree ≤ D) ∧ ∀ i (t : Fin k), (Q i).eval (t.val : ℝ) = (v t i : ℝ) := by
  have hdiff := fwdDiff_seq_zero_of_poly_encode hd hm hP hv hvals
  have hcoord : ∀ i : Fin n, ∃ Q : Polynomial ℝ,
      Q.natDegree ≤ D ∧ ∀ t : Fin k, Q.eval (t.val : ℝ) = (v t i : ℝ) := by
    intro i
    let y : ℕ → ℝ := fun s ↦ if hs : s < k then (v ⟨s, hs⟩ i : ℝ) else 0
    have hy : ∀ t : ℕ, t + (D + 1) < k →
        ∑ r ∈ Finset.range (D + 2),
          (-1 : ℝ) ^ (D + 1 - r) * ((D + 1).choose r : ℝ) * y (t + r) = 0 :=
      hdiff i
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_poly_of_fwdDiff_seq_zero y hy
    refine ⟨Q, hQ_deg, fun t ↦ ?_⟩
    simpa [y, t.isLt] using hQ_eval t.val t.isLt
  choose Q hQ_deg hQ_eval using hcoord
  exact ⟨Q, hQ_deg, hQ_eval⟩

/-- Descending-degree rigidity: if `Q : Fin n → ℝ[X]` have `natDegree ≤ D` and
`C c₀ + ∑ i, Q i ^ 2` has degree at most `0`, then every `Q i` is constant (`natDegree = 0`). -/
private theorem poly_const_of_const_add_sum_sq_degree_le_zero {D n : ℕ} {c₀ : ℝ}
    {Q : Fin n → Polynomial ℝ} (hdeg : ∀ i, (Q i).natDegree ≤ D)
    (hQsum : (Polynomial.C c₀ + ∑ i : Fin n, Q i ^ 2).degree ≤ 0) :
    ∀ i : Fin n, (Q i).natDegree = 0 := by
  have hsum_natDeg : (Polynomial.C c₀ + ∑ i : Fin n, Q i ^ 2).natDegree = 0 :=
    Nat.le_zero.mp (Polynomial.natDegree_le_of_degree_le hQsum)
  have hcoeff_zero : ∀ s : ℕ, 1 ≤ s → ∑ i : Fin n, (Q i ^ 2).coeff s = 0 := by
    intro s hs
    have hzero : (Polynomial.C c₀ + ∑ i : Fin n, Q i ^ 2).coeff s = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega), zero_add,
      Polynomial.finsetSum_coeff] at hzero
    exact hzero
  have hvanish : ∀ r : ℕ, r ≤ D → ∀ (i : Fin n) (s : ℕ), D + 1 - r ≤ s → (Q i).coeff s = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ i s hs
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i) (by omega))
    | succ r ih =>
      intro hr i s hs
      let m : ℕ := D - r
      have hm_pos : 1 ≤ m := by omega
      have hih : ∀ (j : Fin n) (k : ℕ), m < k → (Q j).coeff k = 0 := fun j k hk ↦
        ih (by omega) j k (by omega)
      have hsq_coeff : ∀ j : Fin n, (Q j ^ 2).coeff (2 * m) = ((Q j).coeff m) ^ 2 := by
        intro j
        rw [sq, Polynomial.coeff_mul]
        have hsing :
            ∑ p ∈ Finset.antidiagonal (2 * m), (Q j).coeff p.1 * (Q j).coeff p.2 =
              (Q j).coeff m * (Q j).coeff m := by
          refine Finset.sum_eq_single (m, m) ?_ ?_
          · intro p hp hne
            have hp_sum : p.1 + p.2 = 2 * m := mem_antidiagonal.mp hp
            by_cases h1 : m < p.1
            · rw [hih j p.1 h1, zero_mul]
            · have h2 : m < p.2 := by
                by_contra h2le
                apply hne
                ext <;> omega
              rw [hih j p.2 h2, mul_zero]
          · intro hmem
            exfalso
            exact hmem (mem_antidiagonal.mpr (by omega))
        rw [hsing, ← sq]
      have hsum_sq : ∑ j : Fin n, ((Q j).coeff m) ^ 2 = 0 := by
        have h0 := hcoeff_zero (2 * m) (by omega)
        simp_rw [hsq_coeff] at h0
        exact h0
      have hm_coeff : ∀ j : Fin n, (Q j).coeff m = 0 := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((Q j).coeff m))).mp
          hsum_sq
        intro j
        exact sq_eq_zero_iff.mp (h0 j (mem_univ j))
      by_cases hsm : s = m
      · subst hsm; exact hm_coeff i
      · exact hih i s (by omega)
  intro i
  exact Nat.le_zero.mp
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun s hs ↦ hvanish D le_rfl i s (by omega))

/-- Core avoidance criterion for shifted sphere slices in carry-free base `m * d`: if `B` avoids
degree-`(2 * D)` progressions of length `k ≥ D + 1`, and every `v ∈ S` lies in `[0, d)^n` with
`∑ i, v i ^ 2 + s₀ ∈ B`, then the base-`(m * d)` image `S.image Φ` avoids degree-`D` progressions
of length `k` whenever `2 ^ (D + 1) ≤ m`. -/
private theorem avoidsPolyProg_image_encode_of_sphere_shift {D k n d m : ℕ} (hDk : D + 1 ≤ k)
    (hd : 1 ≤ d) (hm : 2 ^ (D + 1) ≤ m) {B : Finset ℕ} (hB : AvoidsPolyProg (2 * D) k B)
    {s₀ : ℤ} {S : Finset (Fin n → ℕ)}
    (hS : ∀ v ∈ S, (∀ i : Fin n, v i < d) ∧ ∃ b ∈ B, (∑ i : Fin n, (v i : ℤ) ^ 2) + s₀ = b) :
    AvoidsPolyProg D k (S.image fun v ↦ 1 + ∑ i : Fin n, v i * (m * d) ^ i.val) := by
  let Φ : (Fin n → ℕ) → ℕ := fun v ↦ 1 + ∑ i : Fin n, v i * (m * d) ^ i.val
  intro P hlo hhi hvals
  have hP_natDeg : P.natDegree ≤ D := Polynomial.natDegree_le_of_degree_le hhi
  choose a ha hPa using hvals
  have hex_v : ∀ t : Fin k, ∃ v ∈ S, Φ v = a t := fun t ↦ mem_image.mp (ha t)
  choose v hv hΦv using hex_v
  have hv_lt : ∀ t i, v t i < d := fun t i ↦ (hS (v t) (hv t)).1 i
  have hP_enc : ∀ t : Fin k,
      P.eval (t.val : ℝ) = ((1 + ∑ i : Fin n, v t i * (m * d) ^ i.val : ℕ) : ℝ) := fun t ↦ by
    rw [hPa t, ← hΦv t]
  obtain ⟨Q, hQ_deg, hQ_eval⟩ :=
    exists_coord_polys_of_poly_eval_eq_encode hd hm hP_natDeg hv_lt hP_enc
  have hex_b : ∀ t : Fin k, ∃ b ∈ B, (∑ i : Fin n, (v t i : ℤ) ^ 2) + s₀ = (b : ℤ) := fun t ↦
    (hS (v t) (hv t)).2
  choose b hb hbv using hex_b
  let Rpoly : Polynomial ℝ := Polynomial.C (s₀ : ℝ) + ∑ i : Fin n, Q i ^ 2
  have hR_natDeg : Rpoly.natDegree ≤ 2 * D := by
    dsimp only [Rpoly]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    calc
      (Q i ^ 2).natDegree = (Q i * Q i).natDegree := by rw [sq]
      _ ≤ (Q i).natDegree + (Q i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ D + D := add_le_add (hQ_deg i) (hQ_deg i)
      _ = 2 * D := by omega
  have hR_deg_hi : Rpoly.degree ≤ ((2 * D : ℕ) : WithBot ℕ) :=
    le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hR_natDeg)
  have hR_vals : ∀ t : Fin k, ∃ x ∈ B, Rpoly.eval (t.val : ℝ) = (x : ℝ) := by
    intro t
    refine ⟨b t, hb t, ?_⟩
    dsimp only [Rpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, hQ_eval]
    have hbvR : (∑ i : Fin n, (v t i : ℝ) ^ 2) + (s₀ : ℝ) = (b t : ℝ) := by
      exact_mod_cast hbv t
    linarith
  have hR_not_one : ¬ (1 : WithBot ℕ) ≤ Rpoly.degree := fun h1 ↦ hB Rpoly h1 hR_deg_hi hR_vals
  have hR_deg_le0 : Rpoly.degree ≤ 0 := by
    have hlt : Rpoly.degree < (1 : WithBot ℕ) := lt_of_not_ge hR_not_one
    cases h : Rpoly.degree with
    | bot => simp
    | coe d_r =>
      rw [h] at hlt
      have hd0 : d_r = 0 := by
        have : d_r < 1 := WithBot.coe_lt_coe.mp hlt
        omega
      simp [hd0]
  have hQ_const := poly_const_of_const_add_sum_sq_degree_le_zero hQ_deg hR_deg_le0
  let t₀ : Fin k := ⟨0, by omega⟩
  have hv_const : ∀ t : Fin k, v t = v t₀ := by
    intro t
    funext i
    have hQi_eq : Q i = Polynomial.C ((Q i).coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (Nat.le_zero.mpr (hQ_const i))
    have hEqR : (v t i : ℝ) = (v t₀ i : ℝ) := by
      rw [← hQ_eval i t, ← hQ_eval i t₀, hQi_eq]
      simp
    exact Nat.cast_injective hEqR
  have hP_const_vals : ∀ t ∈ (Finset.range (D + 1)).image (Nat.cast : ℕ → ℝ),
      (P - Polynomial.C (a t₀ : ℝ)).eval t = 0 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have ht_lt : t < k := lt_of_lt_of_le (mem_range.mp ht) hDk
    have hΦ_eq : Φ (v ⟨t, ht_lt⟩) = Φ (v t₀) := congrArg Φ (hv_const ⟨t, ht_lt⟩)
    rw [hΦv ⟨t, ht_lt⟩, hΦv t₀] at hΦ_eq
    have hPt : P.eval (t : ℝ) = (a t₀ : ℝ) := by
      simpa [hΦ_eq] using hPa ⟨t, ht_lt⟩
    simp [hPt]
  have hP_sub_zero : P - Polynomial.C (a t₀ : ℝ) = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ ?_ hP_const_vals
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hhi (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self D))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ D))
  have hP_eq : P = Polynomial.C (a t₀ : ℝ) := sub_eq_zero.mp hP_sub_zero
  have hdeg0 : P.degree ≤ 0 := by rw [hP_eq]; exact Polynomial.degree_C_le
  exact not_lt_of_ge (le_trans hlo hdeg0) (by decide : (0 : WithBot ℕ) < 1)

/-- Geometric-sum identity in `ℕ`: for `1 ≤ B`, `1 + ∑ j ∈ range n, (B - 1) * B ^ j = B ^ n`. -/
private theorem one_add_sum_sub_one_mul_pow_nat {B : ℕ} (hB : 1 ≤ B) :
    ∀ n : ℕ, 1 + ∑ j ∈ Finset.range n, (B - 1) * B ^ j = B ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, one_add_sum_sub_one_mul_pow_nat hB n]
    have hB_eq : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
    calc
      B ^ n + (B - 1) * B ^ n = ((B - 1) + 1) * B ^ n := by ring
      _ = B * B ^ n := by rw [← hB_eq]
      _ = B ^ (n + 1) := (pow_succ' B n).symm

/-- Base-`(m * d)` encoding maps digits in `[0, d)^n` injectively into `Finset.Icc 1 N` whenever
`(m * d) ^ n ≤ N`. -/
private theorem encode_mem_Icc_and_injOn {m d n N : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hpow : (m * d) ^ n ≤ N) {S : Finset (Fin n → ℕ)} (hS : ∀ v ∈ S, ∀ j, v j < d) :
    (∀ v ∈ S, 1 + ∑ j : Fin n, v j * (m * d) ^ j.val ∈ Finset.Icc 1 N) ∧
    Set.InjOn (fun v : Fin n → ℕ ↦ 1 + ∑ j : Fin n, v j * (m * d) ^ j.val) S := by
  refine ⟨fun v hv ↦ ?_, fun u hu v hv heq ↦ ?_⟩
  · rw [Finset.mem_Icc]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have hB_ge : 1 ≤ m * d := Nat.mul_pos (by omega) (by omega)
    have hle_pow : 1 + ∑ j : Fin n, v j * (m * d) ^ j.val ≤ (m * d) ^ n := by
      have hstep :
          ∑ j : Fin n, v j * (m * d) ^ j.val ≤
            ∑ j ∈ Finset.range n, (m * d - 1) * (m * d) ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (m * d - 1) * (m * d) ^ j)]
        refine sum_le_sum fun j _ ↦ ?_
        have hvj : v j < d := hS v hv j
        have hcoef : v j ≤ m * d - 1 := by
          have : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
          omega
        exact Nat.mul_le_mul_right _ hcoef
      have hgeom := one_add_sum_sub_one_mul_pow_nat hB_ge n
      omega
    exact le_trans hle_pow hpow
  · have hsum_eq :
        ∑ j : Fin n, u j * (m * d) ^ j.val = ∑ j : Fin n, v j * (m * d) ^ j.val :=
      Nat.add_left_cancel heq
    have hsumZ :
        ∑ j : Fin n, ((u j : ℤ) - (v j : ℤ)) * ((m * d : ℕ) : ℤ) ^ j.val = 0 := by
      have h1 :
          ∑ j : Fin n, (u j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val =
            ∑ j : Fin n, (v j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val := by
        exact_mod_cast hsum_eq
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, h1, sub_self]
    have hbound : ∀ j : Fin n, |(u j : ℤ) - (v j : ℤ)| < ((m * d : ℕ) : ℤ) := fun j ↦ by
      have huj : u j < d := hS u hu j
      have hvj : v j < d := hS v hv j
      have hdm : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
      rw [abs_lt]
      omega
    funext j
    have h0 := eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ j
    omega

end ForwardDifferenceAndSphere

/-- Pigeonhole selection of a shifted Euclidean sphere slice inside `[0, d)^n` relative to
`B ⊆ Finset.Icc 1 (2 * H)`, where `H = n * d ^ 2`. -/
private theorem pigeonhole_sphere_shift {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {B : Finset ℕ} (hB_Icc : B ⊆ Finset.Icc 1 (2 * (n * d ^ 2))) :
    ∃ (s₀ : ℤ) (S : Finset (Fin n → ℕ)),
      (∀ v ∈ S, (∀ i : Fin n, v i < d) ∧
        ∃ b ∈ B, (∑ i : Fin n, (v i : ℤ) ^ 2) + s₀ = (b : ℤ)) ∧
      d ^ n * #B ≤ (3 * (n * d ^ 2)) * #S := by
  let H : ℕ := n * d ^ 2
  let Q : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range d
  have hQ_card : #Q = d ^ n := by simp [Q]
  let I : Finset ℤ := Finset.Icc (1 - (H : ℤ)) (2 * (H : ℤ))
  have hH_pos : 1 ≤ H := Nat.mul_pos hn (Nat.pow_pos hd)
  have hI_card : #I = 3 * H := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  let f : (Fin n → ℕ) × ℕ → ℤ := fun p ↦ (p.2 : ℤ) - ∑ i : Fin n, (p.1 i : ℤ) ^ 2
  have hmaps : ∀ p ∈ Q ×ˢ B, f p ∈ I := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hb_mem := mem_Icc.mp (hB_Icc hp2)
    have hsq_lt : ∑ i : Fin n, (p.1 i : ℤ) ^ 2 < (H : ℤ) := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
      have hlt_each : ∀ i : Fin n, (p.1 i : ℤ) ^ 2 < (d : ℤ) ^ 2 := fun i ↦ by
        have hvi : (p.1 i : ℤ) < (d : ℤ) := by
          exact_mod_cast mem_range.mp (Fintype.mem_piFinset.mp hp1 i)
        have hnonneg : (0 : ℤ) ≤ (p.1 i : ℤ) := Nat.cast_nonneg _
        nlinarith
      calc
        ∑ i : Fin n, (p.1 i : ℤ) ^ 2 < ∑ _i : Fin n, (d : ℤ) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hlt_each i
        _ = (H : ℤ) := by
          dsimp only [H]
          push_cast
          simp
    have hsq_nonneg : 0 ≤ ∑ i : Fin n, (p.1 i : ℤ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    dsimp only [I, f]
    rw [mem_Icc]
    omega
  have hpigeon :
      ∃ s₀ ∈ I, d ^ n * #B ≤ (3 * H) * #((Q ×ˢ B).filter fun p ↦ f p = s₀) := by
    by_contra hno
    push Not at hno
    have hI_ne : I.Nonempty := ⟨0, by dsimp only [I]; rw [mem_Icc]; omega⟩
    have hsum_eq : #(Q ×ˢ B) = ∑ s ∈ I, #((Q ×ˢ B).filter fun p ↦ f p = s) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hmul_lt : (3 * H) * #(Q ×ˢ B) < (3 * H) * (d ^ n * #B) := by
      calc
        (3 * H) * #(Q ×ˢ B)
          = ∑ s ∈ I, (3 * H) * #((Q ×ˢ B).filter fun p ↦ f p = s) := by
              rw [hsum_eq, Finset.mul_sum]
        _ < ∑ _s ∈ I, d ^ n * #B := Finset.sum_lt_sum_of_nonempty hI_ne hno
        _ = (3 * H) * (d ^ n * #B) := by rw [sum_const, smul_eq_mul, hI_card]
    rw [card_product, hQ_card] at hmul_lt
    exact lt_irrefl _ hmul_lt
  obtain ⟨s₀, _, hs₀_card⟩ := hpigeon
  let S : Finset (Fin n → ℕ) :=
    Q.filter fun v ↦ ∃ b ∈ B, (∑ i : Fin n, (v i : ℤ) ^ 2) + s₀ = (b : ℤ)
  have hcard_S : #((Q ×ˢ B).filter fun p ↦ f p = s₀) ≤ #S := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      obtain ⟨hp_prod, hp_eq⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp_prod
      refine mem_filter.mpr ⟨hp1, p.2, hp2, ?_⟩
      dsimp only [f] at hp_eq
      linarith
    · intro p₁ hp₁ p₂ hp₂ hfst
      obtain ⟨_, hp₁_eq⟩ := mem_filter.mp hp₁
      obtain ⟨_, hp₂_eq⟩ := mem_filter.mp hp₂
      dsimp only [f] at hp₁_eq hp₂_eq
      have h1 : p₁.1 = p₂.1 := hfst
      have h2Z : (p₁.2 : ℤ) = (p₂.2 : ℤ) := by rw [← h1] at hp₂_eq; linarith
      ext1
      · exact h1
      · exact Nat.cast_injective h2Z
  refine ⟨s₀, S, fun v hv ↦ ?_, le_trans hs₀_card (Nat.mul_le_mul_left (3 * H) hcard_S)⟩
  obtain ⟨hvQ, hvb⟩ := mem_filter.mp hv
  exact ⟨fun i ↦ mem_range.mp (Fintype.mem_piFinset.mp hvQ i), hvb⟩

/-- Logarithmic bound for the Euclidean shell `2 * n * d ^ 2` in Rankin's inductive step. -/
private theorem log_two_mul_shell_rpow_le {m d n r : ℕ} {L : ℝ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hn_posN : 1 ≤ n) (hd_pos : 1 ≤ d) (hL_ge_one : 1 ≤ L) (hn_pos : (0 : ℝ) < n)
    (hn_le : (n : ℝ) ≤ L ^ (1 / ((r + 1 : ℕ) : ℝ)))
    (hLα_le_2n : L ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ))
    (hd_le : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) / (m : ℝ)) :
    (Real.log ((2 * (n * d ^ 2) : ℕ) : ℝ)) ^ (1 / (r : ℝ)) ≤
      (6 : ℝ) ^ (1 / (r : ℝ)) * L ^ (1 / ((r + 1 : ℕ) : ℝ)) := by
  let H : ℕ := n * d ^ 2
  have hm_ge_oneR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hH_pos : 1 ≤ H := Nat.mul_pos hn_posN (Nat.pow_pos hd_pos)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 1 / ((r + 1 : ℕ) : ℝ)
  have h2n_exp : 2 * (n : ℝ) ≤ Real.exp (n : ℝ) := by
    have hsum3 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum3
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hd_le_exp : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) := by
    calc
      (d : ℝ) ≤ Real.exp (L / (n : ℝ)) / (m : ℝ) := hd_le
      _ ≤ Real.exp (L / (n : ℝ)) / 1 := by gcongr
      _ = Real.exp (L / (n : ℝ)) := div_one _
  have hsq_le_exp : (d : ℝ) ^ 2 ≤ Real.exp (2 * (L / (n : ℝ))) := by
    calc
      (d : ℝ) ^ 2 ≤ (Real.exp (L / (n : ℝ))) ^ 2 := by gcongr
      _ = Real.exp (2 * (L / (n : ℝ))) := by rw [← Real.exp_natCast_mul]; norm_num
  have h2H_posR : (0 : ℝ) < ((2 * H : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2H_ge_oneR : (1 : ℝ) ≤ ((2 * H : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * H)
  have h2H_le_exp : ((2 * H : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) + 2 * (L / (n : ℝ))) := by
    calc
      ((2 * H : ℕ) : ℝ) = (2 * (n : ℝ)) * (d : ℝ) ^ 2 := by dsimp only [H]; push_cast; ring
      _ ≤ Real.exp (n : ℝ) * Real.exp (2 * (L / (n : ℝ))) :=
        mul_le_mul h2n_exp hsq_le_exp (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) + 2 * (L / (n : ℝ))) := (Real.exp_add _ _).symm
  have hlog2H_nonneg : 0 ≤ Real.log ((2 * H : ℕ) : ℝ) := Real.log_nonneg h2H_ge_oneR
  have hlog2H_le :
      Real.log ((2 * H : ℕ) : ℝ) ≤ 6 * L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
    have hlog_bound : Real.log ((2 * H : ℕ) : ℝ) ≤ (n : ℝ) + 2 * (L / (n : ℝ)) := by
      calc
        Real.log ((2 * H : ℕ) : ℝ) ≤ Real.log (Real.exp ((n : ℝ) + 2 * (L / (n : ℝ)))) :=
          Real.log_le_log h2H_posR h2H_le_exp
        _ = (n : ℝ) + 2 * (L / (n : ℝ)) := Real.log_exp _
    have hn_le_rpow : (n : ℝ) ≤ L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
      have hexp_le : α ≤ (r : ℝ) / ((r + 1 : ℕ) : ℝ) := by
        dsimp only [α]
        gcongr
        exact_mod_cast hr
      exact le_trans hn_le (Real.rpow_le_rpow_of_exponent_le hL_ge_one hexp_le)
    have hLn_le : L / (n : ℝ) ≤ 2 * L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ hn_pos]
      have hexp_sum : α + (r : ℝ) / ((r + 1 : ℕ) : ℝ) = 1 := by
        dsimp only [α]
        have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        push_cast
        ring
      calc
        L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ = L ^ (α + (r : ℝ) / ((r + 1 : ℕ) : ℝ)) := by rw [hexp_sum]
        _ = L ^ α * L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) := Real.rpow_add hL_pos _ _
        _ ≤ (2 * (n : ℝ)) * L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hLα_le_2n (Real.rpow_nonneg hL_pos.le _)
        _ = 2 * L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ)) * (n : ℝ) := by ring
    linarith
  calc
    (Real.log ((2 * H : ℕ) : ℝ)) ^ (1 / (r : ℝ))
      ≤ (6 * L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ (1 / (r : ℝ)) :=
        Real.rpow_le_rpow hlog2H_nonneg hlog2H_le (by positivity)
    _ = (6 : ℝ) ^ (1 / (r : ℝ)) * (L ^ ((r : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ (1 / (r : ℝ)) :=
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL_pos.le _)
    _ = (6 : ℝ) ^ (1 / (r : ℝ)) * L ^ α := by
        rw [← Real.rpow_mul hL_pos.le]
        congr 2
        dsimp only [α]
        field_simp [hr_posR.ne']

/-- Analytic density estimate for Rankin's inductive step `r → r + 1`. -/
private theorem rankin_step_density_bound {m d n N cardB cardS r : ℕ} {C_prev C L : ℝ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hC_prev : 0 ≤ C_prev)
    (hC_ge : Real.log (2 * (m : ℝ)) + C_prev * (6 : ℝ) ^ (1 / (r : ℝ)) + 1 ≤ C)
    (hL_ge_one : 1 ≤ L) (hexpL : Real.exp L = (N : ℝ))
    (hn_posN : 1 ≤ n) (hn_pos : (0 : ℝ) < n) (hn_le : (n : ℝ) ≤ L ^ (1 / ((r + 1 : ℕ) : ℝ)))
    (hLα_le_2n : L ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ))
    (hd_le : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) / (m : ℝ))
    (hd_ge : Real.exp (L / (n : ℝ)) / (m : ℝ) / 2 ≤ (d : ℝ))
    (hB_card :
      ((2 * (n * d ^ 2) : ℕ) : ℝ) *
          Real.exp (-C_prev * (Real.log ((2 * (n * d ^ 2) : ℕ) : ℝ)) ^ (1 / (r : ℝ))) ≤
        (cardB : ℝ))
    (hd_pos : 1 ≤ d)
    (hS_pigeon : d ^ n * cardB ≤ (3 * (n * d ^ 2)) * cardS) :
    (N : ℝ) * Real.exp (-C * L ^ (1 / ((r + 1 : ℕ) : ℝ))) ≤ (cardS : ℝ) := by
  let H : ℕ := n * d ^ 2
  have hm_ge_oneR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
  have hH_pos : 1 ≤ H := Nat.mul_pos hn_posN (Nat.pow_pos hd_pos)
  have hH_posR : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  let α : ℝ := 1 / ((r + 1 : ℕ) : ℝ)
  have hLα_ge_one : 1 ≤ L ^ α := Real.one_le_rpow hL_ge_one (by dsimp only [α]; positivity)
  have hdn_ge : (N : ℝ) * Real.exp (-(n : ℝ) * Real.log (2 * (m : ℝ))) ≤ (d : ℝ) ^ n := by
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have h2m_pow : (2 * (m : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (2 * (m : ℝ))) := by
      rw [Real.exp_natCast_mul, Real.exp_log h2m_pos]
    calc
      (N : ℝ) * Real.exp (-(n : ℝ) * Real.log (2 * (m : ℝ)))
        = Real.exp L / Real.exp ((n : ℝ) * Real.log (2 * (m : ℝ))) := by
          rw [hexpL, neg_mul, Real.exp_neg, div_eq_mul_inv]
      _ = Real.exp ((n : ℝ) * (L / (n : ℝ))) / (2 * (m : ℝ)) ^ n := by
          rw [mul_div_cancel₀ _ hn_pos.ne', h2m_pow]
      _ = (Real.exp (L / (n : ℝ))) ^ n / ((m : ℝ) * 2) ^ n := by
          rw [Real.exp_natCast_mul, mul_comm 2 (m : ℝ)]
      _ = (Real.exp (L / (n : ℝ)) / (m : ℝ) / 2) ^ n := by
          rw [← div_pow, div_div]
      _ ≤ (d : ℝ) ^ n := by gcongr
  have hlog2H_rpow :
      (Real.log ((2 * H : ℕ) : ℝ)) ^ (1 / (r : ℝ)) ≤ (6 : ℝ) ^ (1 / (r : ℝ)) * L ^ α :=
    log_two_mul_shell_rpow_le hm hr hn_posN hd_pos hL_ge_one hn_pos hn_le hLα_le_2n hd_le
  have hlog32_le : Real.log (3 / 2 : ℝ) ≤ 1 := by
    have h32_le_exp : (3 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      Real.log (3 / 2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h32_le_exp
      _ = 1 := Real.log_exp 1
  have hlog2m_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := by
    refine Real.log_nonneg ?_
    linarith
  have hexp_comb :
      Real.log (3 / 2 : ℝ) - C * L ^ α ≤
        -(n : ℝ) * Real.log (2 * (m : ℝ)) -
          C_prev * (Real.log ((2 * H : ℕ) : ℝ)) ^ (1 / (r : ℝ)) := by
    have h1 : (n : ℝ) * Real.log (2 * (m : ℝ)) ≤ Real.log (2 * (m : ℝ)) * L ^ α :=
      (mul_le_mul_of_nonneg_right hn_le hlog2m_nonneg).trans (mul_comm _ _).le
    have h2 :
        C_prev * (Real.log ((2 * H : ℕ) : ℝ)) ^ (1 / (r : ℝ)) ≤
          C_prev * (6 : ℝ) ^ (1 / (r : ℝ)) * L ^ α := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog2H_rpow hC_prev
    have h3 : Real.log (3 / 2 : ℝ) ≤ 1 * L ^ α := by linarith
    have h4 :
        (Real.log (2 * (m : ℝ)) + C_prev * (6 : ℝ) ^ (1 / (r : ℝ)) + 1) * L ^ α ≤ C * L ^ α :=
      mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hL_pos.le _)
    linarith
  have hS_pigeonR : (d : ℝ) ^ n * (cardB : ℝ) ≤ (3 * (H : ℝ)) * (cardS : ℝ) := by
    exact_mod_cast hS_pigeon
  have hmul_bound :
      (3 * (H : ℝ)) * ((N : ℝ) * Real.exp (-C * L ^ α)) ≤ (3 * (H : ℝ)) * (cardS : ℝ) := by
    calc
      (3 * (H : ℝ)) * ((N : ℝ) * Real.exp (-C * L ^ α))
        = (2 * (H : ℝ)) * (N : ℝ) *
            (Real.exp (Real.log (3 / 2 : ℝ)) * Real.exp (-C * L ^ α)) := by
          rw [Real.exp_log (by norm_num)]; ring
      _ = (2 * (H : ℝ)) * (N : ℝ) * Real.exp (Real.log (3 / 2 : ℝ) - C * L ^ α) := by
          rw [← Real.exp_add, sub_eq_add_neg, neg_mul]
      _ ≤ (2 * (H : ℝ)) * (N : ℝ) *
            Real.exp (-(n : ℝ) * Real.log (2 * (m : ℝ)) -
              C_prev * (Real.log ((2 * H : ℕ) : ℝ)) ^ (1 / (r : ℝ))) := by gcongr
      _ = ((N : ℝ) * Real.exp (-(n : ℝ) * Real.log (2 * (m : ℝ)))) *
            (((2 * H : ℕ) : ℝ) *
              Real.exp (-C_prev * (Real.log ((2 * H : ℕ) : ℝ)) ^ (1 / (r : ℝ)))) := by
          rw [sub_eq_add_neg, Real.exp_add]; simp only [neg_mul]; push_cast; ring
      _ ≤ (d : ℝ) ^ n * (cardB : ℝ) :=
          mul_le_mul hdn_ge hB_card (by positivity) (by positivity)
      _ ≤ (3 * (H : ℝ)) * (cardS : ℝ) := hS_pigeonR
  exact le_of_mul_le_mul_left hmul_bound (by positivity)

/-- Small-`N` singleton witness for Rankin's inductive step. -/
private theorem exists_avoidsPolyProg_step_small {D k N r : ℕ} {L₀ C : ℝ}
    (hDk : D < k) (hN : 1 ≤ N) (hL₀_ge_one : 1 ≤ L₀) (hL₀_le_C : L₀ ≤ C)
    (hsmall : Real.log (N : ℝ) < L₀) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / ((r + 1 : ℕ) : ℝ))) ≤ (#A : ℝ) ∧
      AvoidsPolyProg D k A := by
  let α : ℝ := 1 / ((r + 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le_one : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ r + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans hL₀_ge_one hL₀_le_C)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge_oneR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set L : ℝ := Real.log (N : ℝ)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg hN_ge_oneR
  have hexpL : Real.exp L = (N : ℝ) := Real.exp_log hN_posR
  refine ⟨{1}, singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl, hN⟩), ?_,
    avoidsPolyProg_singleton hDk⟩
  rw [card_singleton, Nat.cast_one]
  have hL_le_CLα : L ≤ C * L ^ α := by
    by_cases hL1 : L ≤ 1
    · by_cases hL0 : L = 0
      · simp only [hL0]; positivity
      · have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
        have h1 : L ≤ L ^ α := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hL_pos hL1 hα_le_one
        have h1C : 1 ≤ C := le_trans hL₀_ge_one hL₀_le_C
        calc
          L ≤ 1 * L ^ α := by linarith
          _ ≤ C * L ^ α := mul_le_mul_of_nonneg_right h1C (Real.rpow_nonneg hL_nonneg _)
    · push Not at hL1
      have h1 : 1 ≤ L ^ α := Real.one_le_rpow hL1.le hα_pos.le
      calc
        L ≤ L₀ := hsmall.le
        _ ≤ C := hL₀_le_C
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * L ^ α := mul_le_mul_of_nonneg_left h1 hC_pos.le
  calc
    (N : ℝ) * Real.exp (-C * L ^ (1 / ((r + 1 : ℕ) : ℝ)))
      = Real.exp L * Real.exp (-C * L ^ α) := by rw [hexpL]
    _ = Real.exp (L + (-C * L ^ α)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- Large-`N` inductive construction for Rankin's step `r → r + 1`. -/
private theorem exists_avoidsPolyProg_step_large {D k N r : ℕ} {C_prev C : ℝ}
    (hD : 1 ≤ D) (hr : 2 ≤ r) (hk : 2 ^ r * D + 1 ≤ k) (hC_prev : 0 < C_prev)
    (hC_ge : Real.log (2 * ((2 ^ (D + 1) : ℕ) : ℝ)) + C_prev * (6 : ℝ) ^ (1 / (r : ℝ)) + 1 ≤ C)
    (hN : 1 ≤ N)
    (hlarge : (max 1 (Real.log (2 * ((2 ^ (D + 1) : ℕ) : ℝ)))) ^ (r + 1) ≤ Real.log (N : ℝ))
    (hprev : ∀ M : ℕ, 1 ≤ M → ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧
      (M : ℝ) * Real.exp (-C_prev * (Real.log M) ^ (1 / (r : ℝ))) ≤ (#B : ℝ) ∧
      AvoidsPolyProg (2 * D) k B) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / ((r + 1 : ℕ) : ℝ))) ≤ (#A : ℝ) ∧
      AvoidsPolyProg D k A := by
  let m : ℕ := 2 ^ (D + 1)
  have hm_ge_two : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := by positivity
  let α : ℝ := 1 / ((r + 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let M₀ : ℝ := max 1 (Real.log (2 * (m : ℝ)))
  have hM₀_ge_one : 1 ≤ M₀ := le_max_left _ _
  have hM₀_ge_log : Real.log (2 * (m : ℝ)) ≤ M₀ := le_max_right _ _
  let L₀ : ℝ := M₀ ^ (r + 1)
  have hL₀_ge_one : 1 ≤ L₀ := one_le_pow₀ hM₀_ge_one
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (N : ℝ)
  have hexpL : Real.exp L = (N : ℝ) := Real.exp_log hN_posR
  have hL_ge_one : 1 ≤ L := le_trans hL₀_ge_one hlarge
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hM₀_le_Lα : M₀ ≤ L ^ α := by
    have hpow_eq : (L₀ : ℝ) ^ α = M₀ := by
      dsimp only [L₀, α]
      rw [← Real.rpow_natCast M₀ (r + 1), ← Real.rpow_mul (by linarith)]
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [mul_one_div_cancel hne, Real.rpow_one]
    calc
      M₀ = L₀ ^ α := hpow_eq.symm
      _ ≤ L ^ α := Real.rpow_le_rpow (by positivity) hlarge hα_pos.le
  have hLα_ge_one : 1 ≤ L ^ α := le_trans hM₀_ge_one hM₀_le_Lα
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ L ^ α := le_trans hM₀_ge_log hM₀_le_Lα
  set n : ℕ := ⌊L ^ α⌋₊
  have hn_ge_one : 1 ≤ n := Nat.le_floor (by exact_mod_cast hLα_ge_one)
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_Lα : (n : ℝ) ≤ L ^ α := Nat.floor_le (by linarith)
  have hLα_le_2n : L ^ α ≤ 2 * (n : ℝ) := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one
    linarith [Nat.lt_floor_add_one (L ^ α)]
  have hLα_le_Ln : L ^ α ≤ L / (n : ℝ) := by
    rw [le_div_iff₀ hn_posR]
    have h2α : 2 * α ≤ 1 := by
      dsimp only [α]
      rw [mul_one_div, div_le_one (by positivity)]
      exact_mod_cast (by omega : 2 ≤ r + 1)
    calc
      L ^ α * (n : ℝ) ≤ L ^ α * L ^ α := mul_le_mul_of_nonneg_left hn_le_Lα (by linarith)
      _ = L ^ (α + α) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ (2 * α) := by ring_nf
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge_one h2α
      _ = L := Real.rpow_one L
  set x : ℝ := Real.exp (L / (n : ℝ)) / (m : ℝ)
  have hx_ge_two : 2 ≤ x := by
    dsimp only [x]
    rw [le_div_iff₀ hm_posR]
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    calc
      2 * (m : ℝ) = Real.exp (Real.log (2 * (m : ℝ))) := (Real.exp_log h2m_pos).symm
      _ ≤ Real.exp (L ^ α) := Real.exp_le_exp.mpr hlog2m_le
      _ ≤ Real.exp (L / (n : ℝ)) := Real.exp_le_exp.mpr hLα_le_Ln
  set d : ℕ := ⌊x⌋₊
  have hd_ge_two : 2 ≤ d := Nat.le_floor hx_ge_two
  have hd_ge_one : 1 ≤ d := by omega
  have hd_le_x : (d : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_half_le_d : x / 2 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hpow_le_N : (m * d) ^ n ≤ N := by
    have hpowR : (((m * d) ^ n : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc
        ((m : ℝ) * (d : ℝ)) ^ n ≤ ((m : ℝ) * x) ^ n := by gcongr
        _ = (Real.exp (L / (n : ℝ))) ^ n := by
          dsimp only [x]; rw [mul_div_cancel₀ _ hm_posR.ne']
        _ = Real.exp ((n : ℝ) * (L / (n : ℝ))) := (Real.exp_natCast_mul n _).symm
        _ = Real.exp L := by rw [mul_div_cancel₀ _ hn_posR.ne']
        _ = (N : ℝ) := hexpL
    exact_mod_cast hpowR
  have h2H_pos : 1 ≤ 2 * (n * d ^ 2) := Nat.mul_pos (by decide)
    (Nat.mul_pos hn_ge_one (Nat.pow_pos hd_ge_one))
  obtain ⟨B, hB_Icc, hB_card, hB_avoids⟩ := hprev (2 * (n * d ^ 2)) h2H_pos
  obtain ⟨s₀, S, hS_prop, hS_pigeon⟩ := pigeonhole_sphere_shift hn_ge_one hd_ge_one hB_Icc
  obtain ⟨hIcc, hinj⟩ := encode_mem_Icc_and_injOn hm_ge_two hd_ge_one hpow_le_N
    (fun v hv ↦ (hS_prop v hv).1)
  let Φ : (Fin n → ℕ) → ℕ := fun v ↦ 1 + ∑ i : Fin n, v i * (m * d) ^ i.val
  refine ⟨S.image Φ, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact hIcc v hv
  · rw [Finset.card_image_of_injOn hinj]
    exact rankin_step_density_bound (by omega) (by omega) hC_prev.le hC_ge hL_ge_one hexpL
      hn_ge_one hn_posR hn_le_Lα hLα_le_2n hd_le_x hx_half_le_d hB_card hd_ge_one hS_pigeon
  · have hDk : D + 1 ≤ k := by
      have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      nlinarith
    exact avoidsPolyProg_image_encode_of_sphere_shift hDk hd_ge_one le_rfl (s₀ := s₀)
      hB_avoids hS_prop

section RankinConstruction

/-- **Base case for polynomial progression avoidance**: for every `D ≥ 1` and `k ≥ 2 * D + 1`,
there exists `C > 0` such that for every `N ≥ 1`, some subset `A ⊆ Finset.Icc 1 N` of cardinality
at least `N * exp (-C * (log N) ^ (1 / 2))` avoids `k`-term polynomial progressions of degree at
most `D`. -/
theorem exists_avoidsPolyProg_base {D k : ℕ} (hD : 1 ≤ D) (hk : 2 * D + 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
        (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / (2 : ℝ))) ≤ (#A : ℝ) ∧
        AvoidsPolyProg D k A := by
  have hm_ge : 2 ≤ 2 ^ (D + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨C, hC_pos, hbeh⟩ := exists_behrend_sphere_subset (2 ^ (D + 1)) hm_ge
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨d, n, R, S, hd, _, hS, hIcc, hinj, hcard⟩ := hbeh N hN
  let Φ : (Fin n → ℕ) → ℕ := fun v ↦ 1 + ∑ i : Fin n, v i * (2 ^ (D + 1) * d) ^ i.val
  refine ⟨S.image Φ, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact hIcc v hv
  · rw [Finset.card_image_of_injOn hinj, ← Real.sqrt_eq_rpow]
    exact hcard
  · have hB1 : AvoidsPolyProg (2 * D) k {1} := avoidsPolyProg_singleton (by omega)
    have hDk : D + 1 ≤ k := by omega
    refine avoidsPolyProg_image_encode_of_sphere_shift hDk hd le_rfl (s₀ := 1 - (R : ℤ))
      hB1 fun v hv ↦ ?_
    refine ⟨(hS v hv).1, 1, mem_singleton_self 1, ?_⟩
    have hR : ∑ i : Fin n, (v i : ℤ) ^ 2 = (R : ℤ) := by
      exact_mod_cast (hS v hv).2
    rw [hR]
    ring

/-- **Rankin's degree-doubling inductive lifting construction**: for every `j ≥ 0`, `D ≥ 1`, and
`k ≥ 2 ^ (j + 1) * D + 1`, there exists `C > 0` such that for every `N ≥ 1`, some subset
`A ⊆ Finset.Icc 1 N` of cardinality at least `N * exp (-C * (log N) ^ (1 / (j + 2)))` satisfies
`AvoidsPolyProg D k A`. -/
theorem exists_avoidsPolyProg_by_step (j : ℕ) :
    ∀ {D k : ℕ}, 1 ≤ D → 2 ^ (j + 1) * D + 1 ≤ k →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
          (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / ((j + 2 : ℕ) : ℝ))) ≤ (#A : ℝ) ∧
          AvoidsPolyProg D k A := by
  induction j with
  | zero =>
    intro D k hD hk
    have hk' : 2 * D + 1 ≤ k := by simpa [pow_one] using hk
    exact exists_avoidsPolyProg_base hD hk'
  | succ j ih =>
    intro D k hD hk
    have hD2 : 1 ≤ 2 * D := by omega
    have hk2 : 2 ^ (j + 1) * (2 * D) + 1 ≤ k := by
      calc
        2 ^ (j + 1) * (2 * D) + 1 = 2 ^ (j + 2) * D + 1 := by rw [pow_succ]; ring
        _ ≤ k := hk
    obtain ⟨C_prev, hC_prev_pos, hprev⟩ := ih hD2 hk2
    let m : ℕ := 2 ^ (D + 1)
    let r : ℕ := j + 2
    let M₀ : ℝ := max 1 (Real.log (2 * (m : ℝ)))
    have hM₀_ge_one : 1 ≤ M₀ := le_max_left _ _
    let L₀ : ℝ := M₀ ^ (r + 1)
    have hL₀_ge_one : 1 ≤ L₀ := one_le_pow₀ hM₀_ge_one
    let C : ℝ := max L₀ (Real.log (2 * (m : ℝ)) + C_prev * (6 : ℝ) ^ (1 / (r : ℝ)) + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans hL₀_ge_one (le_max_left _ _))
    refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
    by_cases hsmall : Real.log (N : ℝ) < L₀
    · have hDk : D < k := by
        have hpow_ge : 4 ≤ 2 ^ (j + 2) := by
          have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        nlinarith
      exact exists_avoidsPolyProg_step_small hDk hN hL₀_ge_one (le_max_left _ _) hsmall
    · push Not at hsmall
      exact exists_avoidsPolyProg_step_large hD (by omega) hk hC_prev_pos (le_max_right _ _) hN
        hsmall hprev

/-- **Rankin's `k`-term arithmetic-progression-free lower bound**: for every `k ≥ 3`, there exists
`C > 0` such that for every `N ≥ 1`, there exists `A ⊆ Finset.Icc 1 N` with
`#A ≥ N * exp (-C * (log N) ^ (1 / Nat.clog 2 k))` containing no nontrivial `k`-term arithmetic
progression `a, a + Δ, ..., a + (k - 1) * Δ` (`1 ≤ Δ`). -/
theorem exists_rankin_arithProg_free (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
        (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1 / (Nat.clog 2 k : ℝ))) ≤ (#A : ℝ) ∧
        ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈ A := by
  have hclog_gt1 : 1 < Nat.clog 2 k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  let j : ℕ := Nat.clog 2 k - 2
  have hj_eq : j + 2 = Nat.clog 2 k := by omega
  have hj_succ_lt : j + 1 < Nat.clog 2 k := by omega
  have hpow_lt : 2 ^ (j + 1) < k := Nat.pow_lt_of_lt_clog hj_succ_lt
  obtain ⟨C, hC_pos, hstep⟩ := exists_avoidsPolyProg_by_step j (D := 1) (k := k) le_rfl (by omega)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_card, hA_avoids⟩ := hstep N hN
  rw [hj_eq] at hA_card
  exact ⟨A, hA_sub, hA_card, (avoidsPolyProg_one_iff_arithProg_free (by omega)).mp hA_avoids⟩

end RankinConstruction

end Finset

