/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.OrderedWienerSum
public import PaperLib.Combinatorics.Young.BoxLatticePath
public import PaperLib.RingTheory.MvPowerSeries.Derivation

import Mathlib.Tactic.LinearCombination

/-!
# Closed Wiener Index Formula for Rectangular Young Diagrams

This module bridges the Hasse-diagram Wiener invariants (`SimpleGraph.orderedWienerSum`,
`SimpleGraph.posetWienerSum`, `SimpleGraph.posetWienerIndex`) of `YoungDiagram.BoxDiagram a b`
with `YoungDiagram.symmDiffSumDiag a b` and proves the Defant–Kravitz–Williams closed binomial
formula via bivariate lattice-path generating series in `MvPowerSeries (Fin 2) ℚ`.

## Main declarations

- `YoungDiagram.orderedWienerSum_hasse_boxDiagram`, `YoungDiagram.posetWienerSum_boxDiagram`,
  `YoungDiagram.two_mul_posetWienerIndex_boxDiagram`: bridge between Hasse-diagram Wiener
  invariants on `BoxDiagram a b` and `symmDiffSumDiag a b`.
- `YoungDiagram.BoxDiagram.nonnegPathPairs`, `YoungDiagram.BoxDiagram.allPathPairs`,
  `YoungDiagram.BoxDiagram.nonnegAreaSum`, `YoungDiagram.BoxDiagram.allAreaSum`,
  `YoungDiagram.BoxDiagram.motzkinKernel`: bivariate generating series in `MvPowerSeries (Fin 2) ℚ`
  and their Motzkin/Euler differential identities via `MvPowerSeries.eulerDerivation`.
- `YoungDiagram.BoxDiagram.coeff_allAreaSum_even`, `YoungDiagram.BoxDiagram.coeff_allAreaSum_eq`,
  `YoungDiagram.mul_symmDiffSumDiag_eq`, `YoungDiagram.cast_symmDiffSumDiag_eq`,
  `YoungDiagram.mul_posetWienerSum_boxDiagram`, `YoungDiagram.cast_posetWienerSum_boxDiagram`,
  `YoungDiagram.cast_orderedWienerSum_hasse_boxDiagram`: exact binomial Wiener index formulas and
  concrete small-rectangle witnesses.

## References

* Rebecca Bourn, William Q. Erickson, *Palindromicity of the numerator of a statistical
  generating function*, arXiv:2307.02652 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace YoungDiagram

/-! ### Wiener index bridge on `BoxDiagram` -/

/-- The ordered Wiener sum of the Hasse diagram of `BoxDiagram a b` equals
`symmDiffSumDiag a b`. -/
theorem orderedWienerSum_hasse_boxDiagram (a b : ℕ) :
    (SimpleGraph.hasse (BoxDiagram a b)).orderedWienerSum = symmDiffSumDiag a b := by
  rw [SimpleGraph.orderedWienerSum_eq_sum, symmDiffSumDiag_def, symmDiffSum_def]
  exact Finset.sum_congr rfl fun lam _ ↦
    Finset.sum_congr rfl fun mu _ ↦ dist_hasse_boxDiagram a b lam mu

/-- The ordered poset Wiener sum of `BoxDiagram a b` equals `symmDiffSumDiag a b`. -/
theorem posetWienerSum_boxDiagram (a b : ℕ) :
    SimpleGraph.posetWienerSum (BoxDiagram a b) = symmDiffSumDiag a b := by
  rw [SimpleGraph.posetWienerSum_def, orderedWienerSum_hasse_boxDiagram]

/-- Twice the classical poset Wiener index of `BoxDiagram a b` equals `symmDiffSumDiag a b`. -/
theorem two_mul_posetWienerIndex_boxDiagram (a b : ℕ) :
    2 * SimpleGraph.posetWienerIndex (BoxDiagram a b) = symmDiffSumDiag a b := by
  rw [SimpleGraph.posetWienerIndex_def,
    SimpleGraph.two_mul_unorderedWienerIndex_eq_orderedWienerSum,
    orderedWienerSum_hasse_boxDiagram]

namespace BoxDiagram

/-! ### Even bivariate power series helpers -/

private noncomputable def biExp (u v : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 u + Finsupp.single 1 v

@[simp] private lemma biExp_apply_zero (u v : ℕ) : biExp u v 0 = u := by simp [biExp]

@[simp] private lemma biExp_apply_one (u v : ℕ) : biExp u v 1 = v := by simp [biExp]

private lemma eq_biExp (d : Fin 2 →₀ ℕ) : d = biExp (d 0) (d 1) := by
  ext i; fin_cases i <;> simp [biExp]

private lemma single_zero_le_iff (n : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) n ≤ d ↔ n ≤ d 0 := by
  rw [Finsupp.single_le_iff]

private lemma single_one_le_iff (n : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single (1 : Fin 2) n ≤ d ↔ n ≤ d 1 := by
  rw [Finsupp.single_le_iff]

private def evenSeries (f : ℕ → ℕ → ℚ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then f (d 1 / 2) (d 0 / 2) else 0

private lemma coeff_evenSeries_even (f : ℕ → ℕ → ℚ) (a b : ℕ) :
    MvPowerSeries.coeff (biExp (2 * b) (2 * a)) (evenSeries f) = f a b := by
  change (if _ then _ else _) = _; simp

private lemma coeff_evenSeries_odd (f : ℕ → ℕ → ℚ) {d : Fin 2 →₀ ℕ}
    (h : ¬ (d 0 % 2 = 0 ∧ d 1 % 2 = 0)) :
    MvPowerSeries.coeff d (evenSeries f) = 0 := by
  change (if _ then _ else _) = _; simp [h]

private lemma evenSeries_ext {f g : ℕ → ℕ → ℚ} (h : ∀ a b, f a b = g a b) :
    evenSeries f = evenSeries g := by
  ext d; by_cases hd : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · rw [show d = biExp (2 * (d 0 / 2)) (2 * (d 1 / 2)) by ext i; fin_cases i <;> simp <;> omega,
      coeff_evenSeries_even, coeff_evenSeries_even, h]
  · rw [coeff_evenSeries_odd f hd, coeff_evenSeries_odd g hd]

private lemma evenSeries_one :
    (1 : MvPowerSeries (Fin 2) ℚ) = evenSeries (fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0) := by
  ext d; rw [MvPowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    simp only [evenSeries, MvPowerSeries.coeff_apply, FunLike.coe_zero, Pi.zero_apply,
      Nat.zero_mod, ↓reduceIte, Nat.zero_div, and_self]
  · have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra! h0; exact hd (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rw [ite_eq_right hd]
    by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
    · change 0 = (if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then
        (if d 1 / 2 = 0 ∧ d 0 / 2 = 0 then 1 else 0) else 0)
      rw [ite_eq_left he]; split_ifs with h00 <;> [omega; rfl]
    · rw [coeff_evenSeries_odd _ he]

private lemma evenSeries_add (f g : ℕ → ℕ → ℚ) :
    evenSeries f + evenSeries g = evenSeries (fun a b ↦ f a b + g a b) := by
  ext d; rw [map_add]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · rw [show d = biExp (2 * (d 0 / 2)) (2 * (d 1 / 2)) by ext i; fin_cases i <;> simp <;> omega]
    simp only [coeff_evenSeries_even]
  · simp [coeff_evenSeries_odd _ he]

private lemma evenSeries_sub (f g : ℕ → ℕ → ℚ) :
    evenSeries f - evenSeries g = evenSeries (fun a b ↦ f a b - g a b) := by
  ext d; rw [map_sub]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · rw [show d = biExp (2 * (d 0 / 2)) (2 * (d 1 / 2)) by ext i; fin_cases i <;> simp <;> omega]
    simp only [coeff_evenSeries_even]
  · simp [coeff_evenSeries_odd _ he]

private lemma evenSeries_smul (c : ℚ) (f : ℕ → ℕ → ℚ) :
    c • evenSeries f = evenSeries (fun a b ↦ c * f a b) := by
  ext d; rw [map_smul, smul_eq_mul]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · rw [show d = biExp (2 * (d 0 / 2)) (2 * (d 1 / 2)) by ext i; fin_cases i <;> simp <;> omega]
    simp only [coeff_evenSeries_even]
  · simp [coeff_evenSeries_odd _ he]

private lemma X_sq_zero_mul_evenSeries (f : ℕ → ℕ → ℚ) :
    MvPowerSeries.X 0 ^ 2 * evenSeries f =
      evenSeries (fun a b ↦ if b = 0 then 0 else f a (b - 1)) := by
  ext d
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [single_zero_le_iff]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · by_cases h2 : 2 ≤ d 0
    · obtain ⟨b, hb⟩ : ∃ b, d 0 = 2 * b + 2 := ⟨d 0 / 2 - 1, by omega⟩
      have h0 : ((d - Finsupp.single (0 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 0 = 2 * b := by
        simp [hb]
      have h1 : ((d - Finsupp.single (0 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 1 = d 1 := by simp
      have hge : 2 ≤ 2 * b + 2 := by omega
      have hmod : (2 * b + 2) % 2 = 0 := by omega
      have he' : (2 * b) % 2 = 0 ∧ d 1 % 2 = 0 := by omega
      have hne : ¬ ((2 * b + 2) / 2 = 0) := by omega
      have hd1 : 2 * b / 2 = b := by omega
      have hd2 : (2 * b + 2) / 2 - 1 = b := by omega
      simp only [evenSeries, MvPowerSeries.coeff_apply, h0, h1, hb, he, hge, hmod, he', hne,
        hd1, hd2, ↓reduceIte, true_and]
    · have hz : d 0 / 2 = 0 := by omega
      simp only [evenSeries, MvPowerSeries.coeff_apply, h2, ↓reduceIte, he, true_and, hz]
  · split_ifs with h2
    · have h0 : ((d - Finsupp.single (0 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 0 = d 0 - 2 := by simp
      have h1 : ((d - Finsupp.single (0 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 1 = d 1 := by simp
      have he' : ¬ ((d - Finsupp.single (0 : Fin 2) (2 : ℕ)) 0 % 2 = 0 ∧
          (d - Finsupp.single (0 : Fin 2) (2 : ℕ)) 1 % 2 = 0) := by rw [h0, h1]; omega
      rw [coeff_evenSeries_odd _ he', coeff_evenSeries_odd _ he]
    · rw [coeff_evenSeries_odd _ he]

private lemma X_sq_one_mul_evenSeries (f : ℕ → ℕ → ℚ) :
    MvPowerSeries.X 1 ^ 2 * evenSeries f =
      evenSeries (fun a b ↦ if a = 0 then 0 else f (a - 1) b) := by
  ext d
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp only [single_one_le_iff]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · by_cases h2 : 2 ≤ d 1
    · obtain ⟨a, ha⟩ : ∃ a, d 1 = 2 * a + 2 := ⟨d 1 / 2 - 1, by omega⟩
      have h0 : ((d - Finsupp.single (1 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 0 = d 0 := by simp
      have h1 : ((d - Finsupp.single (1 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 1 = 2 * a := by
        simp [ha]
      have hge : 2 ≤ 2 * a + 2 := by omega
      have hmod : (2 * a + 2) % 2 = 0 := by omega
      have he' : d 0 % 2 = 0 ∧ (2 * a) % 2 = 0 := by omega
      have hne : ¬ ((2 * a + 2) / 2 = 0) := by omega
      have hd1 : 2 * a / 2 = a := by omega
      have hd2 : (2 * a + 2) / 2 - 1 = a := by omega
      simp only [evenSeries, MvPowerSeries.coeff_apply, h0, h1, ha, he, hge, hmod, he', hne,
        hd1, hd2, ↓reduceIte, true_and]
    · have hz : d 1 / 2 = 0 := by omega
      simp only [evenSeries, MvPowerSeries.coeff_apply, h2, ↓reduceIte, he, true_and, hz]
  · split_ifs with h2
    · have h0 : ((d - Finsupp.single (1 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 0 = d 0 := by simp
      have h1 : ((d - Finsupp.single (1 : Fin 2) (2 : ℕ)) : Fin 2 →₀ ℕ) 1 = d 1 - 2 := by simp
      have he' : ¬ ((d - Finsupp.single (1 : Fin 2) (2 : ℕ)) 0 % 2 = 0 ∧
          (d - Finsupp.single (1 : Fin 2) (2 : ℕ)) 1 % 2 = 0) := by rw [h0, h1]; omega
      rw [coeff_evenSeries_odd _ he', coeff_evenSeries_odd _ he]
    · rw [coeff_evenSeries_odd _ he]

private lemma X_sq_zero_mul_X_sq_one_mul_evenSeries (f : ℕ → ℕ → ℚ) :
    MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * evenSeries f =
      evenSeries (fun a b ↦ if a = 0 ∨ b = 0 then 0 else f (a - 1) (b - 1)) := by
  rw [mul_assoc, X_sq_one_mul_evenSeries, X_sq_zero_mul_evenSeries]
  refine evenSeries_ext fun a b ↦ ?_
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

private lemma evenSeries_mul (f g : ℕ → ℕ → ℚ) :
    evenSeries f * evenSeries g =
      evenSeries (fun a b ↦
        ∑ a₁ ∈ Finset.range (a + 1),
          ∑ b₁ ∈ Finset.range (b + 1), f a₁ b₁ * g (a - a₁) (b - b₁)) := by
  ext d; rw [MvPowerSeries.coeff_mul]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · have hsub : ∑ p ∈ Finset.antidiagonal d,
        MvPowerSeries.coeff p.1 (evenSeries f) * MvPowerSeries.coeff p.2 (evenSeries g) =
        ∑ p ∈ (Finset.antidiagonal d).filter (fun p ↦ p.1 0 % 2 = 0 ∧ p.1 1 % 2 = 0),
          MvPowerSeries.coeff p.1 (evenSeries f) * MvPowerSeries.coeff p.2 (evenSeries g) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf ↦ ?_
      simp only [Finset.mem_filter, not_and] at hnf
      have hne : ¬ (p.1 0 % 2 = 0 ∧ p.1 1 % 2 = 0) := fun h ↦ hnf hp h.1 h.2
      rw [coeff_evenSeries_odd _ hne, zero_mul]
    rw [hsub]
    rw [show d = biExp (2 * (d 0 / 2)) (2 * (d 1 / 2)) by ext i; fin_cases i <;> simp <;> omega,
      coeff_evenSeries_even]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p ↦ (p.1 1 / 2, p.1 0 / 2))
      (fun ab ↦ (biExp (2 * ab.2) (2 * ab.1),
        biExp (2 * (d 0 / 2 - ab.2)) (2 * (d 1 / 2 - ab.1))))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have h0 : p.1 0 + p.2 0 = d 0 := by have := congrArg (· 0) hp.1; simp [biExp] at this; omega
      have h1 : p.1 1 + p.2 1 = d 1 := by have := congrArg (· 1) hp.1; simp [biExp] at this; omega
      simp only [Finset.mem_product, Finset.mem_range]; omega
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      simp only [Finset.mem_filter, Finset.mem_antidiagonal]
      refine ⟨?_, by simp⟩
      ext i; fin_cases i <;> simp [biExp] <;> omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have h0 : p.1 0 + p.2 0 = d 0 := by have := congrArg (· 0) hp.1; simp [biExp] at this; omega
      have h1 : p.1 1 + p.2 1 = d 1 := by have := congrArg (· 1) hp.1; simp [biExp] at this; omega
      ext i <;> fin_cases i <;> simp [biExp] <;> omega
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      ext <;> simp [biExp]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have h0 : p.1 0 + p.2 0 = d 0 := by have := congrArg (· 0) hp.1; simp [biExp] at this; omega
      have h1 : p.1 1 + p.2 1 = d 1 := by have := congrArg (· 1) hp.1; simp [biExp] at this; omega
      have hp1 : p.1 = biExp (2 * (p.1 0 / 2)) (2 * (p.1 1 / 2)) := by
        ext i; fin_cases i <;> simp [biExp] <;> omega
      have hp2 : p.2 = biExp (2 * (p.2 0 / 2)) (2 * (p.2 1 / 2)) := by
        ext i; fin_cases i <;> simp [biExp] <;> omega
      conv_lhs => rw [hp1, hp2]
      rw [coeff_evenSeries_even, coeff_evenSeries_even]
      congr 2 <;> omega
  · rw [coeff_evenSeries_odd _ he]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    have h0 : p.1 0 + p.2 0 = d 0 := by rw [← hsum]; simp
    have h1 : p.1 1 + p.2 1 = d 1 := by rw [← hsum]; simp
    by_cases hp1 : p.1 0 % 2 = 0 ∧ p.1 1 % 2 = 0
    · have hp2 : ¬ (p.2 0 % 2 = 0 ∧ p.2 1 % 2 = 0) := fun h2 ↦ he (by omega)
      rw [coeff_evenSeries_odd _ hp2, mul_zero]
    · rw [coeff_evenSeries_odd _ hp1, zero_mul]

/-! ### Generating series, Euler derivation, and Motzkin/Euler identities -/

/-- Bivariate generating series of nonnegative balanced lattice-path pairs (`X 0` tracks `E_p + E_q`
and `X 1` tracks `N_p + N_q`). -/
noncomputable def nonnegPathPairs : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then ((nonnegPathPairSet (d 1 / 2) (d 0 / 2)).card : ℚ)
    else 0

/-- Definitional unfolding of `BoxDiagram.nonnegPathPairs`. -/
theorem nonnegPathPairs_def :
    nonnegPathPairs =
      fun d : Fin 2 →₀ ℕ ↦
        if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then ((nonnegPathPairSet (d 1 / 2) (d 0 / 2)).card : ℚ)
        else 0 :=
  (rfl)

/-- Bivariate generating series of all balanced lattice-path pairs (`X 0` tracks `E_p + E_q` and
`X 1` tracks `N_p + N_q`). -/
noncomputable def allPathPairs : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then ((balancedPathPairs (d 1 / 2) (d 0 / 2)).card : ℚ)
    else 0

/-- Definitional unfolding of `BoxDiagram.allPathPairs`. -/
theorem allPathPairs_def :
    allPathPairs =
      fun d : Fin 2 →₀ ℕ ↦
        if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then ((balancedPathPairs (d 1 / 2) (d 0 / 2)).card : ℚ)
        else 0 :=
  (rfl)

/-- Bivariate generating series of enclosed area over nonnegative balanced lattice-path pairs. -/
noncomputable def nonnegAreaSum : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then
    ((∑ pq ∈ nonnegPathPairSet (d 1 / 2) (d 0 / 2), pairArea (d 1 / 2 + d 0 / 2) pq : ℕ) : ℚ)
    else 0

/-- Definitional unfolding of `BoxDiagram.nonnegAreaSum`. -/
theorem nonnegAreaSum_def :
    nonnegAreaSum =
      fun d : Fin 2 →₀ ℕ ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then
        ((∑ pq ∈ nonnegPathPairSet (d 1 / 2) (d 0 / 2), pairArea (d 1 / 2 + d 0 / 2) pq : ℕ) : ℚ)
        else 0 :=
  (rfl)

/-- Bivariate generating series of enclosed area over all balanced lattice-path pairs. -/
noncomputable def allAreaSum : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then
    ((∑ pq ∈ balancedPathPairs (d 1 / 2) (d 0 / 2), pairArea (d 1 / 2 + d 0 / 2) pq : ℕ) : ℚ)
    else 0

/-- Definitional unfolding of `BoxDiagram.allAreaSum`. -/
theorem allAreaSum_def :
    allAreaSum =
      fun d : Fin 2 →₀ ℕ ↦ if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then
        ((∑ pq ∈ balancedPathPairs (d 1 / 2) (d 0 / 2), pairArea (d 1 / 2 + d 0 / 2) pq : ℕ) : ℚ)
        else 0 :=
  (rfl)

private lemma nonnegPathPairs_eq_evenSeries :
    nonnegPathPairs = evenSeries fun a b ↦ ((nonnegPathPairSet a b).card : ℚ) := rfl

private lemma allPathPairs_eq_evenSeries :
    allPathPairs = evenSeries fun a b ↦ ((balancedPathPairs a b).card : ℚ) := rfl

private lemma nonnegAreaSum_eq_evenSeries :
    nonnegAreaSum =
      evenSeries fun a b ↦ ((∑ pq ∈ nonnegPathPairSet a b, pairArea (a + b) pq : ℕ) : ℚ) := rfl

private lemma allAreaSum_eq_evenSeries :
    allAreaSum =
      evenSeries fun a b ↦ ((∑ pq ∈ balancedPathPairs a b, pairArea (a + b) pq : ℕ) : ℚ) := rfl

/-- Coefficient of `nonnegPathPairs` at `X 0 ^ (2 * b) * X 1 ^ (2 * a)`. -/
@[simp]
theorem coeff_nonnegPathPairs_even (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (2 * b) + Finsupp.single 1 (2 * a)) nonnegPathPairs =
      ((nonnegPathPairSet a b).card : ℚ) := by
  rw [nonnegPathPairs_eq_evenSeries]
  change MvPowerSeries.coeff (biExp (2 * b) (2 * a)) _ = _; exact coeff_evenSeries_even _ a b

/-- Coefficient of `allPathPairs` at `X 0 ^ (2 * b) * X 1 ^ (2 * a)`. -/
@[simp]
theorem coeff_allPathPairs_even (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (2 * b) + Finsupp.single 1 (2 * a)) allPathPairs =
      ((balancedPathPairs a b).card : ℚ) := by
  rw [allPathPairs_eq_evenSeries]
  change MvPowerSeries.coeff (biExp (2 * b) (2 * a)) _ = _; exact coeff_evenSeries_even _ a b

/-- Coefficient of `nonnegAreaSum` at `X 0 ^ (2 * b) * X 1 ^ (2 * a)`. -/
@[simp]
theorem coeff_nonnegAreaSum_even (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (2 * b) + Finsupp.single 1 (2 * a)) nonnegAreaSum =
      ((∑ pq ∈ nonnegPathPairSet a b, pairArea (a + b) pq : ℕ) : ℚ) := by
  rw [nonnegAreaSum_eq_evenSeries]
  change MvPowerSeries.coeff (biExp (2 * b) (2 * a)) _ = _; exact coeff_evenSeries_even _ a b

/-- Coefficient of `allAreaSum` at `X 0 ^ (2 * b) * X 1 ^ (2 * a)` (even specialization). -/
@[simp]
theorem coeff_allAreaSum_single_even (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (2 * b) + Finsupp.single 1 (2 * a)) allAreaSum =
      ((∑ pq ∈ balancedPathPairs a b, pairArea (a + b) pq : ℕ) : ℚ) := by
  rw [allAreaSum_eq_evenSeries]
  change MvPowerSeries.coeff (biExp (2 * b) (2 * a)) _ = _; exact coeff_evenSeries_even _ a b

private lemma evenSeries_add_half_eulerDerivation (f : ℕ → ℕ → ℚ) :
    evenSeries f + (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ (evenSeries f) =
      evenSeries (fun a b ↦ ((a + b + 1 : ℕ) : ℚ) * f a b) := by
  ext d
  rw [map_add, map_smul, smul_eq_mul, MvPowerSeries.coeff_eulerDerivation, nsmul_eq_mul]
  have hdeg : d.degree = d 0 + d 1 := by
    change (Finsupp.sum d fun _ x ↦ x) = d 0 + d 1
    rw [Finsupp.sum_fintype d _ (fun _ ↦ rfl), Fin.sum_univ_two]
  rw [hdeg]
  by_cases he : d 0 % 2 = 0 ∧ d 1 % 2 = 0
  · have hd : d = biExp (2 * (d 0 / 2)) (2 * (d 1 / 2)) := by
      ext i; fin_cases i <;> simp [biExp] <;> omega
    conv_rhs => rw [hd]
    rw [coeff_evenSeries_even]
    change (if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then f (d 1 / 2) (d 0 / 2) else 0) +
        (1 / 2 : ℚ) * (((d 0 + d 1 : ℕ) : ℚ) *
          (if d 0 % 2 = 0 ∧ d 1 % 2 = 0 then f (d 1 / 2) (d 0 / 2) else 0)) = _
    simp only [he, true_and, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have h0 : (d 0 : ℚ) = 2 * (d 0 / 2 : ℕ) := by
      exact_mod_cast (by omega : d 0 = 2 * (d 0 / 2))
    have h1 : (d 1 : ℚ) = 2 * (d 1 / 2 : ℕ) := by
      exact_mod_cast (by omega : d 1 = 2 * (d 1 / 2))
    rw [h0, h1]; ring
  · simp [coeff_evenSeries_odd _ he]

/-- The Motzkin kernel `D = 1 - X 0 ^ 2 - X 1 ^ 2 - 2 * X 0 ^ 2 * X 1 ^ 2 * nonnegPathPairs`. -/
noncomputable def motzkinKernel : MvPowerSeries (Fin 2) ℚ :=
  1 - MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 2 -
    2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs

/-- Definitional unfolding of `BoxDiagram.motzkinKernel`. -/
theorem motzkinKernel_def :
    motzkinKernel =
      1 - MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 2 -
        2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs :=
  (rfl)

/-- Constant coefficient of `motzkinKernel` is `1`. -/
@[simp]
theorem constantCoeff_motzkinKernel : MvPowerSeries.constantCoeff motzkinKernel = 1 := by
  simp [motzkinKernel_def]

/-- Quadratic equation satisfied by `nonnegPathPairs`:
`M = 1 + (X 0 ^ 2 + X 1 ^ 2) * M + X 0 ^ 2 * X 1 ^ 2 * M ^ 2`. -/
theorem nonnegPathPairs_eq :
    nonnegPathPairs =
      1 + (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2) * nonnegPathPairs +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs ^ 2 := by
  rw [nonnegPathPairs_eq_evenSeries, add_mul,
    pow_two (evenSeries fun a b ↦ ((nonnegPathPairSet a b).card : ℚ)), evenSeries_mul,
    X_sq_zero_mul_evenSeries, X_sq_one_mul_evenSeries, X_sq_zero_mul_X_sq_one_mul_evenSeries,
    evenSeries_one, evenSeries_add, evenSeries_add, evenSeries_add]
  refine evenSeries_ext fun a b ↦ ?_
  have hrec := congrArg (Nat.cast (R := ℚ)) (card_nonnegPathPairSet_rec a b)
  by_cases h00 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h00
    simp only [Nat.add_zero, and_self, ↓reduceIte, add_zero, or_self, Nat.cast_one] at hrec ⊢
    exact hrec
  · by_cases hz : a = 0 ∨ b = 0
    · simp only [h00, hz, ↓reduceIte] at hrec ⊢
      rcases hz with rfl | rfl
      · simp only [↓reduceIte, add_zero, zero_add] at hrec ⊢; push_cast at hrec; exact hrec
      · simp only [Nat.add_zero, ↓reduceIte, zero_add, add_zero] at hrec ⊢
        push_cast at hrec; exact hrec
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).1
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).2
      have ha' : a' + 1 ≠ 0 := by omega
      have hb' : b' + 1 ≠ 0 := by omega
      simp only [Nat.succ_eq_add_one, ha', hb', and_false, or_false, ↓reduceIte,
        Nat.add_sub_cancel] at hrec ⊢
      push_cast at hrec ⊢
      rw [hrec]; ring

/-- Kernel identity `motzkinKernel * allPathPairs = 1`. -/
theorem motzkinKernel_mul_allPathPairs : motzkinKernel * allPathPairs = 1 := by
  have hall : allPathPairs =
      1 + (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2) * allPathPairs +
        2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs * allPathPairs := by
    rw [allPathPairs_eq_evenSeries, nonnegPathPairs_eq_evenSeries, add_mul,
      mul_assoc (2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2) (evenSeries _),
      evenSeries_mul,
      show 2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * evenSeries _ =
        (2 : ℚ) • (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * evenSeries _) by
        rw [MvPowerSeries.smul_eq_C_mul]; simp only [map_ofNat]; ring,
      X_sq_zero_mul_evenSeries, X_sq_one_mul_evenSeries, X_sq_zero_mul_X_sq_one_mul_evenSeries,
      evenSeries_smul, evenSeries_one, evenSeries_add, evenSeries_add, evenSeries_add]
    refine evenSeries_ext fun a b ↦ ?_
    have hrec := congrArg (Nat.cast (R := ℚ)) (card_balancedPathPairs_rec a b)
    by_cases h00 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simp only [Nat.add_zero, and_self, ↓reduceIte, add_zero, or_self, mul_zero,
        Nat.cast_one] at hrec ⊢
      exact hrec
    · by_cases hz : a = 0 ∨ b = 0
      · simp only [h00, hz, ↓reduceIte] at hrec ⊢
        rcases hz with rfl | rfl
        · simp only [↓reduceIte, add_zero, zero_add, mul_zero] at hrec ⊢
          push_cast at hrec; exact hrec
        · simp only [Nat.add_zero, ↓reduceIte, zero_add, mul_zero, add_zero] at hrec ⊢
          push_cast at hrec; exact hrec
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).1
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).2
        have ha' : a' + 1 ≠ 0 := by omega
        have hb' : b' + 1 ≠ 0 := by omega
        simp only [Nat.succ_eq_add_one, ha', hb', and_false, or_false, ↓reduceIte,
          Nat.add_sub_cancel] at hrec ⊢
        push_cast at hrec ⊢
        rw [hrec]; ring
  rw [motzkinKernel_def]; linear_combination hall

/-- Squared kernel identity
`motzkinKernel ^ 2 = (1 - X 0 ^ 2 - X 1 ^ 2) ^ 2 - 4 * X 0 ^ 2 * X 1 ^ 2`. -/
theorem motzkinKernel_sq :
    motzkinKernel ^ 2 =
      (1 - MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 2) ^ 2 -
        4 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
  rw [motzkinKernel_def]
  linear_combination -4 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs_eq

/-- Differential identity
`motzkinKernel * (M + (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ M) = M`. -/
theorem motzkinKernel_mul_add_half_eulerDerivation :
    motzkinKernel *
        (nonnegPathPairs +
          (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs) =
      nonnegPathPairs := by
  have he := congrArg (MvPowerSeries.eulerDerivation (Fin 2) ℚ) nonnegPathPairs_eq
  simp only [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz,
    Derivation.leibniz_pow, MvPowerSeries.eulerDerivation_X, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at he
  have h12 : (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs =
      MvPowerSeries.C (1 / 2 : ℚ) * MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs :=
    MvPowerSeries.smul_eq_C_mul _ _
  have he' := congrArg (MvPowerSeries.C (1 / 2 : ℚ) * ·) he
  have h2 : MvPowerSeries.C (1 / 2 : ℚ) * 2 = (1 : MvPowerSeries (Fin 2) ℚ) := by
    rw [← map_ofNat MvPowerSeries.C 2, ← map_mul]; norm_num
  rw [motzkinKernel_def, mul_add, h12]
  linear_combination he' +
    ((MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2) * nonnegPathPairs +
      2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs ^ 2) * h2

/-- Differential identity for `nonnegAreaSum`:
`motzkinKernel * nonnegAreaSum = X 0 ^ 2 * X 1 ^ 2 * M * (M + (1 / 2 : ℚ) • E M)`. -/
theorem motzkinKernel_mul_nonnegAreaSum :
    motzkinKernel * nonnegAreaSum =
      MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs *
        (nonnegPathPairs +
          (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs) := by
  have harea : nonnegAreaSum =
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2) * nonnegAreaSum +
        MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 *
          ((nonnegPathPairs +
              (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs) *
              nonnegPathPairs +
            nonnegAreaSum * nonnegPathPairs + nonnegPathPairs * nonnegAreaSum) := by
    rw [nonnegAreaSum_eq_evenSeries, nonnegPathPairs_eq_evenSeries,
      evenSeries_add_half_eulerDerivation, evenSeries_mul, evenSeries_mul, evenSeries_mul,
      evenSeries_add, evenSeries_add, add_mul, X_sq_zero_mul_evenSeries,
      X_sq_one_mul_evenSeries, X_sq_zero_mul_X_sq_one_mul_evenSeries, evenSeries_add,
      evenSeries_add]
    refine evenSeries_ext fun a b ↦ ?_
    have hrec := congrArg (Nat.cast (R := ℚ)) (sum_pairArea_nonneg_rec a b)
    by_cases hz : a = 0 ∨ b = 0
    · rcases hz with rfl | rfl
      · simp only [Nat.cast_sum, ↓reduceIte, add_zero, true_or] at hrec ⊢
        push_cast at hrec; exact hrec
      · simp only [Nat.add_zero, Nat.cast_sum, ↓reduceIte, zero_add, or_true, add_zero] at hrec ⊢
        push_cast at hrec; exact hrec
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).1
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).2
      have ha' : a' + 1 ≠ 0 := by omega
      have hb' : b' + 1 ≠ 0 := by omega
      simp only [Nat.succ_eq_add_one, ha', hb', or_false, ↓reduceIte,
        Nat.add_sub_cancel] at hrec ⊢
      push_cast at hrec ⊢
      rw [hrec]; simp only [Finset.sum_add_distrib]
  rw [motzkinKernel_def]; linear_combination harea

/-- Key fourth-power kernel identity `motzkinKernel ^ 4 * allAreaSum = 2 * X 0 ^ 2 * X 1 ^ 2`. -/
theorem motzkinKernel_pow_four_mul_allAreaSum :
    motzkinKernel ^ 4 * allAreaSum = 2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
  have harea : allAreaSum =
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2) * allAreaSum +
        2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 *
          ((nonnegPathPairs +
              (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs) *
              allPathPairs +
            nonnegAreaSum * allPathPairs + nonnegPathPairs * allAreaSum) := by
    rw [allAreaSum_eq_evenSeries, allPathPairs_eq_evenSeries, nonnegAreaSum_eq_evenSeries,
      nonnegPathPairs_eq_evenSeries,
      evenSeries_add_half_eulerDerivation, evenSeries_mul, evenSeries_mul, evenSeries_mul,
      evenSeries_add, evenSeries_add,
      show 2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * evenSeries _ =
        (2 : ℚ) • (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * evenSeries _) by
        rw [MvPowerSeries.smul_eq_C_mul]; simp only [map_ofNat]; ring,
      add_mul, X_sq_zero_mul_evenSeries, X_sq_one_mul_evenSeries,
      X_sq_zero_mul_X_sq_one_mul_evenSeries, evenSeries_smul, evenSeries_add, evenSeries_add]
    refine evenSeries_ext fun a b ↦ ?_
    have hrec := congrArg (Nat.cast (R := ℚ)) (sum_pairArea_balanced_rec a b)
    by_cases hz : a = 0 ∨ b = 0
    · rcases hz with rfl | rfl
      · simp only [Nat.cast_sum, ↓reduceIte, add_zero, true_or, mul_zero] at hrec ⊢
        push_cast at hrec; exact hrec
      · simp only [Nat.add_zero, Nat.cast_sum, ↓reduceIte, zero_add, or_true, mul_zero,
          add_zero] at hrec ⊢
        push_cast at hrec; exact hrec
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).1
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).2
      have ha' : a' + 1 ≠ 0 := by omega
      have hb' : b' + 1 ≠ 0 := by omega
      simp only [Nat.succ_eq_add_one, ha', hb', or_false, ↓reduceIte,
        Nat.add_sub_cancel] at hrec ⊢
      push_cast at hrec ⊢
      rw [hrec]; simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hDA : motzkinKernel * allAreaSum =
      2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * allPathPairs *
        (nonnegPathPairs +
          (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs +
          nonnegAreaSum) := by
    rw [motzkinKernel_def]; linear_combination harea
  have h1 := congrArg (motzkinKernel ^ 3 * ·) hDA
  have h2 := motzkinKernel_mul_allPathPairs
  have h3 := motzkinKernel_mul_add_half_eulerDerivation
  have h4 := motzkinKernel_mul_nonnegAreaSum
  have h5 := nonnegPathPairs_eq
  have hM : motzkinKernel * nonnegPathPairs +
      MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs ^ 2 = 1 := by
    rw [motzkinKernel_def]; linear_combination h5
  linear_combination h1 +
    2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * motzkinKernel *
      (motzkinKernel *
          (nonnegPathPairs +
            (1 / 2 : ℚ) • MvPowerSeries.eulerDerivation (Fin 2) ℚ nonnegPathPairs) +
        motzkinKernel * nonnegAreaSum) * h2 +
    2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 *
      (motzkinKernel + MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * nonnegPathPairs) * h3 +
    2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * motzkinKernel * h4 +
    2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * hM

/-! ### Binomial extraction -/

private noncomputable def seriesP2 : MvPowerSeries (Fin 2) ℚ :=
  (1 - MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 2) ^ 2 -
    4 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2

private lemma seriesP2_eq : seriesP2 = motzkinKernel ^ 2 := motzkinKernel_sq.symm

private def hCoeff (a b : ℕ) : ℚ := ((2 * a + 2 * b + 2).choose (2 * a + 1) : ℚ)

private def gCoeff (a b : ℕ) : ℚ :=
  ((a + 1 : ℚ) * (b + 1 : ℚ) / (2 * (2 * a + 2 * b + 5 : ℚ))) *
    ((2 * a + 2 * b + 6).choose (2 * a + 3) : ℚ)

private noncomputable def seriesH : MvPowerSeries (Fin 2) ℚ := evenSeries hCoeff

private noncomputable def seriesG : MvPowerSeries (Fin 2) ℚ := evenSeries gCoeff

private lemma binom_sub_two {u v : ℕ} (huv : 2 ≤ u + v) :
    ((u + v).choose u : ℚ) =
      (if 2 ≤ u then ((u + v - 2).choose (u - 2) : ℚ) else 0) +
      2 * (if 1 ≤ u ∧ 1 ≤ v then ((u + v - 2).choose (u - 1) : ℚ) else 0) +
      (if 2 ≤ v then ((u + v - 2).choose u : ℚ) else 0) := by
  rcases u with _ | _ | u <;> rcases v with _ | _ | v
  · omega
  · omega
  · simp
  · omega
  · norm_num
  · simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.le_add_left, and_self, Nat.add_sub_cancel_right]
    rw [show 1 + (v + 1 + 1) = v + 3 by omega, show v + 3 - 2 = v + 1 by omega,
      Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right]
    push_cast; ring
  · simp
  · simp only [Nat.le_add_left, ↓reduceIte, Nat.reduceLeDiff, true_and,
      show u + 1 + 1 + 1 - 2 = u + 1 by omega, show u + 1 + 1 + 1 = u + 3 by omega,
      show u + 1 + 1 - 2 = u by omega, show u + 1 + 1 - 1 = u + 1 by omega]
    rw [show u + 1 + 0 = u + 1 by omega, show u + 3 = (u + 2) + 1 by omega,
      show u + 1 + 1 = u + 2 by omega, Nat.choose_succ_self_right,
      Nat.choose_succ_self_right, Nat.choose_self]
    push_cast; ring
  · have h1 : u + 1 + 1 + (v + 1 + 1) = u + v + 4 := by omega
    have h2 : u + 1 + 1 = u + 2 := by omega
    have h3 : v + 1 + 1 = v + 2 := by omega
    rw [h1, h2, h3]
    simp only [show 2 ≤ u + 2 by omega, show 1 ≤ u + 2 ∧ 1 ≤ v + 2 by omega,
      show 2 ≤ v + 2 by omega, ↓reduceIte, true_and, show u + 2 - 2 = u by omega,
      show u + 2 - 1 = u + 1 by omega, show u + v + 4 - 2 = u + v + 2 by omega]
    rw [show u + v + 4 = (u + v + 3) + 1 by omega,
      Nat.choose_succ_succ (u + v + 3) (u + 1), Nat.choose_succ_succ (u + v + 2) u,
      Nat.choose_succ_succ (u + v + 2) (u + 1)]
    simp only [Nat.succ_eq_add_one]; push_cast; ring

private lemma two_X0_X1_eq_monomial (c : ℚ) :
    MvPowerSeries.C c * MvPowerSeries.X 0 * MvPowerSeries.X 1 =
      MvPowerSeries.monomial (biExp 1 1) c := by
  rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.X_def, MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
    zero_add, mul_one, mul_one]; rfl

private noncomputable def seriesQs (s : ℚ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ if (d 0 + d 1) % 2 = 0 then s ^ d 1 * ((d 0 + d 1).choose (d 0) : ℚ) else 0

private lemma one_sub_add_sq_mul_seriesQs (s : ℚ) :
    (1 - (MvPowerSeries.X 0 + s • MvPowerSeries.X 1) ^ 2) * seriesQs s = 1 := by
  have hpoly : 1 - (MvPowerSeries.X 0 + s • MvPowerSeries.X 1) ^ 2 =
      1 - MvPowerSeries.monomial (Finsupp.single 0 2) 1 -
        MvPowerSeries.monomial (biExp 1 1) (2 * s) -
        MvPowerSeries.monomial (Finsupp.single 1 2) (s ^ 2) := by
    have hm1 : MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 2) (s ^ 2) =
        MvPowerSeries.C (s ^ 2) * MvPowerSeries.X 1 ^ 2 := by
      rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
    rw [← MvPowerSeries.X_pow_eq 0 2, ← two_X0_X1_eq_monomial (2 * s), hm1,
      MvPowerSeries.smul_eq_C_mul, map_mul, map_ofNat, map_pow]
    ring
  ext d; rw [hpoly, sub_mul, sub_mul, sub_mul, one_mul, map_sub, map_sub, map_sub,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_one]
  have hbi : biExp 1 1 ≤ d ↔ 1 ≤ d 0 ∧ 1 ≤ d 1 := by
    simp [Finsupp.le_iff, biExp]
  have h02_iff : Finsupp.single (0 : Fin 2) 2 ≤ d ↔ 2 ≤ d 0 := single_zero_le_iff 2 d
  have h12_iff : Finsupp.single (1 : Fin 2) 2 ≤ d ↔ 2 ≤ d 1 := single_one_le_iff 2 d
  simp only [h02_iff, h12_iff, hbi]
  by_cases hodd : (d 0 + d 1) % 2 = 0
  · by_cases hz : d 0 + d 1 = 0
    · have hd0 : d = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst hd0
      simp only [seriesQs, MvPowerSeries.coeff_apply, FunLike.coe_zero, Pi.zero_apply,
        Nat.zero_add, Nat.zero_mod, ↓reduceIte, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one, Nat.reduceLeDiff, and_self, sub_zero]
    · have hne0 : d ≠ 0 := fun h0 ↦ hz (by subst h0; simp)
      have h2 : 2 ≤ d 0 + d 1 := by omega
      have h0d : MvPowerSeries.coeff d (seriesQs s) =
          s ^ d 1 * ((d 0 + d 1).choose (d 0) : ℚ) := by
        change (if _ then _ else _) = _; rw [ite_eq_left hodd]
      have hc02 : (if 2 ≤ d 0 then 1 * MvPowerSeries.coeff (d - Finsupp.single 0 2) (seriesQs s)
            else 0) =
          s ^ d 1 * (if 2 ≤ d 0 then ((d 0 + d 1 - 2).choose (d 0 - 2) : ℚ) else 0) := by
        split_ifs with h02
        · simp only [seriesQs, MvPowerSeries.coeff_apply, Finsupp.coe_tsub, Pi.sub_apply,
            Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.sub_zero, one_mul]
          rw [ite_eq_left (by omega), show d 0 - 2 + d 1 = d 0 + d 1 - 2 by omega]
        · simp
      have hc11 : (if 1 ≤ d 0 ∧ 1 ≤ d 1 then
            2 * s * MvPowerSeries.coeff (d - biExp 1 1) (seriesQs s) else 0) =
          s ^ d 1 * (2 * (if 1 ≤ d 0 ∧ 1 ≤ d 1 then
            ((d 0 + d 1 - 2).choose (d 0 - 1) : ℚ) else 0)) := by
        split_ifs with h11
        · have hpow : s * s ^ (d 1 - 1) = s ^ d 1 := by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h11.2]
          simp only [seriesQs, MvPowerSeries.coeff_apply, Finsupp.coe_tsub, Pi.sub_apply,
            biExp_apply_zero, biExp_apply_one]
          rw [ite_eq_left (by omega), show d 0 - 1 + (d 1 - 1) = d 0 + d 1 - 2 by omega,
            ← mul_assoc (2 * s), mul_assoc 2 s, hpow]; ring
        · simp
      have hc12 : (if 2 ≤ d 1 then
            s ^ 2 * MvPowerSeries.coeff (d - Finsupp.single 1 2) (seriesQs s) else 0) =
          s ^ d 1 * (if 2 ≤ d 1 then ((d 0 + d 1 - 2).choose (d 0) : ℚ) else 0) := by
        split_ifs with h12
        · have hpow : s ^ 2 * s ^ (d 1 - 2) = s ^ d 1 := by
            rw [← pow_add, show 2 + (d 1 - 2) = d 1 by omega]
          simp only [seriesQs, MvPowerSeries.coeff_apply, Finsupp.coe_tsub, Pi.sub_apply,
            Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
          rw [ite_eq_left (by omega), show d 0 + (d 1 - 2) = d 0 + d 1 - 2 by omega,
            ← mul_assoc (s ^ 2), hpow]
        · simp
      rw [ite_eq_right hne0, h0d, hc02, hc11, hc12, binom_sub_two h2]; ring
  · have hne0 : d ≠ 0 := fun h0 ↦ by subst h0; simp at hodd
    rw [ite_eq_right hne0]
    simp only [seriesQs, MvPowerSeries.coeff_apply, Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero,
      biExp_apply_zero, biExp_apply_one]
    rw [ite_eq_right hodd]
    split_ifs <;> first | (exfalso; omega) | ring

private lemma seriesP2_mul_seriesH : seriesP2 * seriesH = 2 := by
  have hQ_plus : (1 - (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ 2) * seriesQs 1 = 1 := by
    simpa using one_sub_add_sq_mul_seriesQs 1
  have hQ_minus : (1 - (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2) * seriesQs (-1) = 1 := by
    have hs : MvPowerSeries.X 0 + (-1 : ℚ) • MvPowerSeries.X 1 =
        (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 1 := by
      simp [sub_eq_add_neg]
    rw [← hs]; exact one_sub_add_sq_mul_seriesQs (-1)
  have hdiff : seriesQs 1 - seriesQs (-1) =
      2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * seriesH := by
    ext d; rw [map_sub, show 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * seriesH =
        MvPowerSeries.monomial (biExp 1 1) 2 * seriesH by
      rw [← two_X0_X1_eq_monomial 2, map_ofNat], MvPowerSeries.coeff_monomial_mul]
    have hbi : biExp 1 1 ≤ d ↔ 1 ≤ d 0 ∧ 1 ≤ d 1 := by
      simp [Finsupp.le_iff, biExp]
    by_cases hsum : (d 0 + d 1) % 2 = 0
    · by_cases h1 : d 1 % 2 = 0
      · have h0 : d 0 % 2 = 0 := by omega
        simp only [seriesQs, MvPowerSeries.coeff_apply, hsum, ↓reduceIte, one_pow, one_mul,
          Even.neg_one_pow (Nat.even_iff.mpr h1), sub_self]
        split_ifs with h11
        · have h11' := hbi.mp h11
          have hodd' : ¬ ((d - biExp 1 1) 0 % 2 = 0 ∧ (d - biExp 1 1) 1 % 2 = 0) := by
            simp [biExp]; omega
          change 0 = 2 * MvPowerSeries.coeff (d - biExp 1 1) seriesH
          rw [seriesH, coeff_evenSeries_odd _ hodd', mul_zero]
        · rfl
      · have h0 : d 0 % 2 = 1 := by omega
        have h11 : biExp 1 1 ≤ d := hbi.mpr (by omega)
        simp only [h11, ↓reduceIte, seriesQs, MvPowerSeries.coeff_apply, hsum, one_pow, one_mul,
          Odd.neg_one_pow (Nat.odd_iff.mpr (by omega : d 1 % 2 = 1))]
        obtain ⟨b, hb⟩ : ∃ b, d 0 = 2 * b + 1 := ⟨d 0 / 2, by omega⟩
        obtain ⟨a, ha⟩ : ∃ a, d 1 = 2 * a + 1 := ⟨d 1 / 2, by omega⟩
        have hsub : d - biExp 1 1 = biExp (2 * b) (2 * a) := by
          ext i; fin_cases i <;> simp [biExp, hb, ha]
        change _ = 2 * MvPowerSeries.coeff (d - biExp 1 1) seriesH
        rw [hsub, seriesH, coeff_evenSeries_even, hCoeff, hb, ha,
          show 2 * b + 1 + (2 * a + 1) = 2 * a + 2 * b + 2 by omega,
          Nat.choose_symm_of_eq_add (show 2 * a + 2 * b + 2 = (2 * b + 1) + (2 * a + 1) by omega)]
        ring
    · simp only [seriesQs, MvPowerSeries.coeff_apply, hsum, ↓reduceIte, sub_zero]
      split_ifs with h11
      · have h11' := hbi.mp h11
        have hodd' : ¬ ((d - biExp 1 1) 0 % 2 = 0 ∧ (d - biExp 1 1) 1 % 2 = 0) := by
          simp [biExp]; omega
        change 0 = 2 * MvPowerSeries.coeff (d - biExp 1 1) seriesH
        rw [seriesH, coeff_evenSeries_odd _ hodd', mul_zero]
      · rfl
  have hP2_fact : seriesP2 =
      (1 - (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ 2) *
        (1 - (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2) := by
    rw [seriesP2]; ring
  have hmul : 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * (seriesP2 * seriesH) =
      2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * 2 := by
    calc 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * (seriesP2 * seriesH)
        = seriesP2 * (2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * seriesH) := by ring
      _ = seriesP2 * (seriesQs 1 - seriesQs (-1)) := by rw [hdiff]
      _ = (1 - (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2) *
            ((1 - (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ 2) * seriesQs 1) -
          (1 - (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ 2) *
            ((1 - (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2) * seriesQs (-1)) := by
            rw [hP2_fact]; ring
      _ = (1 - (MvPowerSeries.X 0 - MvPowerSeries.X 1) ^ 2) -
          (1 - (MvPowerSeries.X 0 + MvPowerSeries.X 1) ^ 2) := by
            rw [hQ_plus, hQ_minus, mul_one, mul_one]
      _ = 2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 * 2 := by ring
  have hne : (2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg (MvPowerSeries.coeff (biExp 1 1)) h0
    have h2 : MvPowerSeries.coeff (biExp 1 1)
        (2 * MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) = 2 := by
      rw [show (2 : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.X 0 * MvPowerSeries.X 1 =
        MvPowerSeries.monomial (biExp 1 1) 2 * 1 by
          rw [mul_one, ← two_X0_X1_eq_monomial 2, map_ofNat],
        MvPowerSeries.coeff_monomial_mul]
      simp only [le_rfl, ↓reduceIte, tsub_self, MvPowerSeries.coeff_one, mul_one]
    rw [h2, map_zero] at hc; norm_num at hc
  exact mul_left_cancel₀ hne hmul

private lemma add_choose_succ_left (p q : ℕ) :
    ((p + 1 + q).choose (p + 1) : ℚ) =
      ((p + q + 1 : ℚ) / (p + 1 : ℚ)) * ((p + q).choose p : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (p + q) p)
  rw [show p + q + 1 = p + 1 + q by omega] at h
  push_cast at h
  have hp1 : (p + 1 : ℚ) ≠ 0 := by positivity
  field_simp; linear_combination -h

private lemma add_choose_succ_right (p q : ℕ) :
    ((p + (q + 1)).choose p : ℚ) =
      ((p + q + 1 : ℚ) / (q + 1 : ℚ)) * ((p + q).choose p : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq (p + q) p)
  rw [show p + q + 1 - p = q + 1 by omega] at h
  rw [show p + (q + 1) = p + q + 1 by omega]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  have hq1 : (q + 1 : ℚ) ≠ 0 := by positivity
  field_simp; linear_combination -h

private lemma gCoeff_symm (a b : ℕ) : gCoeff a b = gCoeff b a := by
  simp only [gCoeff]
  rw [Nat.choose_symm_of_eq_add (show 2 * a + 2 * b + 6 = (2 * a + 3) + (2 * b + 3) by omega),
    show 2 * b + 2 * a + 6 = 2 * a + 2 * b + 6 by omega]
  ring

private lemma hCoeff_symm (a b : ℕ) : hCoeff a b = hCoeff b a := by
  simp only [hCoeff]
  rw [Nat.choose_symm_of_eq_add (show 2 * a + 2 * b + 2 = (2 * a + 1) + (2 * b + 1) by omega),
    show 2 * b + 2 * a + 2 = 2 * a + 2 * b + 2 by omega]

private lemma gCoeff_eq_mul_hCoeff (a b : ℕ) :
    gCoeff a b =
      ((a + b + 3 : ℚ) * (a + b + 2 : ℚ) * (2 * a + 2 * b + 3 : ℚ) /
        (2 * (2 * a + 3 : ℚ) * (2 * b + 3 : ℚ))) * hCoeff a b := by
  simp only [gCoeff, hCoeff]
  have h1 := add_choose_succ_left (2 * a + 2) (2 * b + 3)
  have h2 := add_choose_succ_left (2 * a + 1) (2 * b + 3)
  have h3 := add_choose_succ_right (2 * a + 1) (2 * b + 2)
  have h4 := add_choose_succ_right (2 * a + 1) (2 * b + 1)
  rw [show 2 * a + 2 + 1 + (2 * b + 3) = 2 * a + 2 * b + 6 by omega,
    show 2 * a + 2 + (2 * b + 3) = 2 * a + 2 * b + 5 by omega] at h1
  rw [show 2 * a + 1 + 1 + (2 * b + 3) = 2 * a + 2 * b + 5 by omega,
    show 2 * a + 1 + (2 * b + 3) = 2 * a + 2 * b + 4 by omega] at h2
  rw [show 2 * a + 1 + (2 * b + 2 + 1) = 2 * a + 2 * b + 4 by omega,
    show 2 * a + 1 + (2 * b + 2) = 2 * a + 2 * b + 3 by omega] at h3
  rw [show 2 * a + 1 + (2 * b + 1 + 1) = 2 * a + 2 * b + 3 by omega,
    show 2 * a + 1 + (2 * b + 1) = 2 * a + 2 * b + 2 by omega] at h4
  rw [h1, h2, h3, h4]
  push_cast
  have d1 : (2 * (a : ℚ) + 3) ≠ 0 := by positivity
  have d2 : (2 * (b : ℚ) + 3) ≠ 0 := by positivity
  have d3 : (2 * (a : ℚ) + 2 * (b : ℚ) + 5) ≠ 0 := by positivity
  have d4 : (2 * (a : ℚ) + 2) ≠ 0 := by positivity
  have d5 : (2 * (b : ℚ) + 2) ≠ 0 := by positivity
  field_simp; ring

private lemma X_pow_four_zero_mul_evenSeries (f : ℕ → ℕ → ℚ) :
    MvPowerSeries.X 0 ^ 4 * evenSeries f =
      evenSeries (fun a b ↦ if b ≤ 1 then 0 else f a (b - 2)) := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_assoc, X_sq_zero_mul_evenSeries,
    X_sq_zero_mul_evenSeries]
  refine evenSeries_ext fun a b ↦ ?_; rcases b with _ | _ | b <;> simp

private lemma X_pow_four_one_mul_evenSeries (f : ℕ → ℕ → ℚ) :
    MvPowerSeries.X 1 ^ 4 * evenSeries f =
      evenSeries (fun a b ↦ if a ≤ 1 then 0 else f (a - 2) b) := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_assoc, X_sq_one_mul_evenSeries,
    X_sq_one_mul_evenSeries]
  refine evenSeries_ext fun a b ↦ ?_; rcases a with _ | _ | a <;> simp

private lemma seriesP2_mul_seriesG_core (x y : ℕ) :
    gCoeff (x + 2) (y + 2) - 2 * gCoeff (x + 2) (y + 1) - 2 * gCoeff (x + 1) (y + 2) +
      gCoeff (x + 2) y - 2 * gCoeff (x + 1) (y + 1) + gCoeff x (y + 2) =
    hCoeff (x + 2) (y + 2) := by
  have hs : ∀ p q : ℕ, hCoeff (p + 1) q =
      (((2 * p + 2 * q + 4 : ℚ) * (2 * p + 2 * q + 3 : ℚ)) /
        ((2 * p + 3 : ℚ) * (2 * p + 2 : ℚ))) * hCoeff p q := fun p q ↦ by
    simp only [hCoeff]
    have ha := add_choose_succ_left (2 * p + 2) (2 * q + 1)
    have hb := add_choose_succ_left (2 * p + 1) (2 * q + 1)
    rw [show 2 * p + 2 + 1 + (2 * q + 1) = 2 * (p + 1) + 2 * q + 2 by omega,
      show 2 * p + 2 + (2 * q + 1) = 2 * p + 2 * q + 3 by omega] at ha
    rw [show 2 * p + 1 + 1 + (2 * q + 1) = 2 * p + 2 * q + 3 by omega,
      show 2 * p + 1 + (2 * q + 1) = 2 * p + 2 * q + 2 by omega] at hb
    rw [show 2 * (p + 1) + 1 = 2 * p + 3 by omega, ha, hb]
    push_cast; field_simp; ring
  have ht : ∀ p q : ℕ, hCoeff p (q + 1) =
      (((2 * p + 2 * q + 4 : ℚ) * (2 * p + 2 * q + 3 : ℚ)) /
        ((2 * q + 3 : ℚ) * (2 * q + 2 : ℚ))) * hCoeff p q := fun p q ↦ by
    rw [hCoeff_symm p (q + 1), hCoeff_symm p q, hs q p]; ring_nf
  rw [gCoeff_eq_mul_hCoeff (x + 2) (y + 2), gCoeff_eq_mul_hCoeff (x + 2) (y + 1),
    gCoeff_eq_mul_hCoeff (x + 1) (y + 2), gCoeff_eq_mul_hCoeff (x + 2) y,
    gCoeff_eq_mul_hCoeff (x + 1) (y + 1), gCoeff_eq_mul_hCoeff x (y + 2),
    hs (x + 1) (y + 2), hs (x + 1) (y + 1), hs (x + 1) y, hs x (y + 2), hs x (y + 1), hs x y,
    ht x (y + 1), ht x y]
  push_cast
  have : (2 * (x : ℚ) + 3) ≠ 0 := by positivity
  have : (2 * (x : ℚ) + 5) ≠ 0 := by positivity
  have : (2 * (x : ℚ) + 7) ≠ 0 := by positivity
  have : (2 * (y : ℚ) + 3) ≠ 0 := by positivity
  have : (2 * (y : ℚ) + 5) ≠ 0 := by positivity
  have : (2 * (y : ℚ) + 7) ≠ 0 := by positivity
  have : (2 * (x : ℚ) + 2) ≠ 0 := by positivity
  have : (2 * (x : ℚ) + 4) ≠ 0 := by positivity
  have : (2 * (y : ℚ) + 2) ≠ 0 := by positivity
  have : (2 * (y : ℚ) + 4) ≠ 0 := by positivity
  field_simp; ring

private lemma seriesP2_mul_seriesG : seriesP2 * seriesG = seriesH := by
  have hpoly : seriesP2 =
      1 - 2 • MvPowerSeries.X 0 ^ 2 - 2 • MvPowerSeries.X 1 ^ 2 + MvPowerSeries.X 0 ^ 4 -
        2 • (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2) + MvPowerSeries.X 1 ^ 4 := by
    rw [seriesP2]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hpoly, seriesG, seriesH, add_mul, sub_mul, add_mul, sub_mul, sub_mul, one_mul,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    X_sq_zero_mul_evenSeries, X_sq_one_mul_evenSeries, X_pow_four_zero_mul_evenSeries,
    X_sq_zero_mul_X_sq_one_mul_evenSeries, X_pow_four_one_mul_evenSeries,
    show (2 : ℕ) • evenSeries _ = (2 : ℚ) • evenSeries _ from rfl,
    show (2 : ℕ) • evenSeries _ = (2 : ℚ) • evenSeries _ from rfl,
    show (2 : ℕ) • evenSeries _ = (2 : ℚ) • evenSeries _ from rfl,
    evenSeries_smul, evenSeries_smul, evenSeries_smul,
    evenSeries_sub, evenSeries_sub, evenSeries_add, evenSeries_sub, evenSeries_add]
  refine evenSeries_ext fun a b ↦ ?_
  have hrow0 : ∀ y : ℕ,
      gCoeff 0 (y + 2) - 2 * gCoeff 0 (y + 1) + gCoeff 0 y = hCoeff 0 (y + 2) := fun y ↦ by
    have h0 : ∀ q : ℕ, hCoeff 0 q = 2 * q + 2 := fun q ↦ by
      simp [hCoeff, Nat.choose_one_right]
    simp only [gCoeff_eq_mul_hCoeff, h0]
    push_cast
    have : (2 * (y : ℚ) + 3) ≠ 0 := by positivity
    have : (2 * (y : ℚ) + 5) ≠ 0 := by positivity
    have : (2 * (y : ℚ) + 7) ≠ 0 := by positivity
    field_simp; ring
  have hrow1 : ∀ y : ℕ,
      gCoeff 1 (y + 2) - 2 * gCoeff 1 (y + 1) - 2 * gCoeff 0 (y + 2) + gCoeff 1 y -
        2 * gCoeff 0 (y + 1) = hCoeff 1 (y + 2) := fun y ↦ by
    have h0 : ∀ q : ℕ, hCoeff 0 q = 2 * q + 2 := fun q ↦ by
      simp [hCoeff, Nat.choose_one_right]
    have h1 : ∀ q : ℕ,
        hCoeff 1 q = ((2 * q + 4 : ℚ) * (2 * q + 3 : ℚ) * (2 * q + 2 : ℚ)) / 6 := fun q ↦ by
        simp only [hCoeff]
        rw [show 2 * 1 + 2 * q + 2 = (2 * q + 3) + 1 by omega, show 2 * 1 + 1 = 3 by rfl]
        have := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (2 * q + 3) 2)
        have hb := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (2 * q + 2) 1)
        have hc : ((2 * q + 2).choose 1 : ℚ) = 2 * q + 2 := by simp
        rw [show (2 * q + 2) + 1 = 2 * q + 3 by omega] at hb
        push_cast at this hb; rw [hc] at hb
        linear_combination -(1 / 3 : ℚ) * this - ((2 * (q : ℚ) + 4) / 6 : ℚ) * hb
    simp only [gCoeff_eq_mul_hCoeff, h0, h1]
    push_cast
    have : (2 * (y : ℚ) + 3) ≠ 0 := by positivity
    have : (2 * (y : ℚ) + 5) ≠ 0 := by positivity
    have : (2 * (y : ℚ) + 7) ≠ 0 := by positivity
    field_simp; ring
  have hc6 : Nat.choose 6 3 = 20 := by decide
  have hc83 : Nat.choose 8 3 = 56 := by decide
  have hc85 : Nat.choose 8 5 = 56 := by decide
  have hc105 : Nat.choose 10 5 = 252 := by decide
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · simp [gCoeff, hCoeff, hc6]; norm_num
  · simp [gCoeff, hCoeff, hc6, hc83]; norm_num
  · simpa using hrow0 b
  · simp [gCoeff, hCoeff, hc6, hc85]; norm_num
  · simp [gCoeff, hCoeff, hc6, hc83, hc85, hc105]; norm_num
  · simpa using hrow1 b
  · rw [gCoeff_symm, gCoeff_symm _ 0, gCoeff_symm _ 0, hCoeff_symm]
    simpa using hrow0 a
  · rw [show (0 : ℕ) + 1 = 1 by rfl, show a + 1 + 1 = a + 2 by omega]
    have ha2 : a + 2 ≠ 0 := by omega
    have h10 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
    simp only [ha2, h10, ↓reduceIte, or_self, show (1 : ℕ) - 1 = 0 by rfl,
      show a + 2 - 1 = a + 1 by omega, show (1 : ℕ) ≤ 1 by omega,
      show ¬ (a + 2 ≤ 1) by omega, show a + 2 - 2 = a by omega, add_zero]
    rw [gCoeff_symm (a + 2) 1, gCoeff_symm (a + 1) 1, gCoeff_symm (a + 2) 0,
      gCoeff_symm a 1, gCoeff_symm (a + 1) 0, hCoeff_symm]
    rw [← hrow1 a]; ring
  · simpa using seriesP2_mul_seriesG_core a b

/-- Generating series identity `allAreaSum = X 0 ^ 2 * X 1 ^ 2 * seriesG`. -/
private lemma allAreaSum_eq :
    allAreaSum = MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * seriesG := by
  have hp4 : motzkinKernel ^ 4 = seriesP2 ^ 2 := by rw [seriesP2_eq]; ring
  have h1 : seriesP2 ^ 2 * allAreaSum = 2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
    rw [← hp4]; exact motzkinKernel_pow_four_mul_allAreaSum
  have h2 : seriesP2 ^ 2 * (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * seriesG) =
      2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
    calc seriesP2 ^ 2 * (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * seriesG)
        = MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * (seriesP2 * (seriesP2 * seriesG)) := by
            ring
      _ = MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 * (seriesP2 * seriesH) := by
            rw [seriesP2_mul_seriesG]
      _ = 2 * MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 := by
            rw [seriesP2_mul_seriesH]; ring
  have hne : seriesP2 ^ 2 ≠ 0 := by
    intro h0
    have hc := congrArg MvPowerSeries.constantCoeff h0
    have hP2c : MvPowerSeries.constantCoeff seriesP2 = 1 := by simp [seriesP2]
    rw [map_pow, hP2c, one_pow, map_zero] at hc
    norm_num at hc
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Coefficient of `allAreaSum` at `X 0 ^ (2 * b) * X 1 ^ (2 * a)` equals
`(symmDiffSumDiag a b : ℚ)`. -/
theorem coeff_allAreaSum_even (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (2 * b) + Finsupp.single 1 (2 * a)) allAreaSum =
      (symmDiffSumDiag a b : ℚ) := by
  rw [coeff_allAreaSum_single_even, sum_pairArea_balancedPathPairs_eq_symmDiffSumDiag]

/-- Closed-form coefficient extraction from `allAreaSum`:
`[X 0 ^ (2 * b) * X 1 ^ (2 * a)] allAreaSum =
(a * b) / (4 * a + 4 * b + 2) * binom(2a + 2b + 2, 2a + 1)`. -/
theorem coeff_allAreaSum_eq (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 (2 * b) + Finsupp.single 1 (2 * a)) allAreaSum =
      ((a * b : ℚ) / (4 * a + 4 * b + 2 : ℚ)) * ((2 * a + 2 * b + 2).choose (2 * a + 1) : ℚ) := by
  have heq : allAreaSum =
      evenSeries (fun a b ↦ if a = 0 ∨ b = 0 then 0 else gCoeff (a - 1) (b - 1)) := by
    rw [allAreaSum_eq, seriesG, X_sq_zero_mul_X_sq_one_mul_evenSeries]
  rw [heq, show Finsupp.single (0 : Fin 2) (2 * b) + Finsupp.single (1 : Fin 2) (2 * a) =
      biExp (2 * b) (2 * a) from rfl, coeff_evenSeries_even]
  by_cases hz : a = 0 ∨ b = 0
  · rcases hz with rfl | rfl <;> simp
  · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (not_or.mp hz).2
    simp only [hz, ↓reduceIte, Nat.add_one_sub_one, gCoeff]
    push_cast
    rw [show 2 * (a' + 1) + 2 * (b' + 1) + 2 = 2 * a' + 2 * b' + 6 by omega,
      show 2 * (a' + 1) + 1 = 2 * a' + 3 by omega,
      show (4 * (a' + 1 : ℚ) + 4 * (b' + 1 : ℚ) + 2) = 2 * (2 * (a' : ℚ) + 2 * (b' : ℚ) + 5) by
        ring]

end BoxDiagram

/-! ### Exact closed-form Wiener index formulas and concrete witnesses -/

/-- Exact natural-number product identity
`(4a + 4b + 2) * S_⊖(a, b) = a * b * binom(2a + 2b + 2, 2a + 1)`. -/
theorem mul_symmDiffSumDiag_eq (a b : ℕ) :
    (4 * a + 4 * b + 2) * symmDiffSumDiag a b =
      a * b * (2 * a + 2 * b + 2).choose (2 * a + 1) := by
  have hq : ((4 * a + 4 * b + 2 : ℕ) : ℚ) * (symmDiffSumDiag a b : ℚ) =
      ((a * b * (2 * a + 2 * b + 2).choose (2 * a + 1) : ℕ) : ℚ) := by
    have heq : (symmDiffSumDiag a b : ℚ) =
        ((a * b : ℚ) / (4 * a + 4 * b + 2 : ℚ)) * ((2 * a + 2 * b + 2).choose (2 * a + 1) : ℚ) :=
      (BoxDiagram.coeff_allAreaSum_even a b).symm.trans (BoxDiagram.coeff_allAreaSum_eq a b)
    have hden : (4 * (a : ℚ) + 4 * (b : ℚ) + 2) ≠ 0 := by positivity
    rw [heq]; push_cast; field_simp
  exact_mod_cast hq

/-- Closed rational formula for `symmDiffSumDiag a b`:
`(symmDiffSumDiag a b : ℚ) = (a * b) / (4 * a + 4 * b + 2) * binom(2a + 2b + 2, 2a + 1)`. -/
theorem cast_symmDiffSumDiag_eq (a b : ℕ) :
    (symmDiffSumDiag a b : ℚ) =
      ((a * b : ℚ) / (4 * a + 4 * b + 2 : ℚ)) * ((2 * a + 2 * b + 2).choose (2 * a + 1) : ℚ) :=
  (BoxDiagram.coeff_allAreaSum_even a b).symm.trans (BoxDiagram.coeff_allAreaSum_eq a b)

/-- Exact natural-number Wiener index formula for `BoxDiagram a b`:
`(4a + 4b + 2) * posetWienerSum (BoxDiagram a b) = a * b * binom(2a + 2b + 2, 2a + 1)`. -/
theorem mul_posetWienerSum_boxDiagram (a b : ℕ) :
    (4 * a + 4 * b + 2) * SimpleGraph.posetWienerSum (BoxDiagram a b) =
      a * b * (2 * a + 2 * b + 2).choose (2 * a + 1) := by
  rw [posetWienerSum_boxDiagram, mul_symmDiffSumDiag_eq]

/-- Closed rational formula for `SimpleGraph.posetWienerSum (BoxDiagram a b)`. -/
theorem cast_posetWienerSum_boxDiagram (a b : ℕ) :
    (SimpleGraph.posetWienerSum (BoxDiagram a b) : ℚ) =
      ((a * b : ℚ) / (4 * a + 4 * b + 2 : ℚ)) * ((2 * a + 2 * b + 2).choose (2 * a + 1) : ℚ) := by
  rw [posetWienerSum_boxDiagram, cast_symmDiffSumDiag_eq]

/-- Closed rational formula for `(SimpleGraph.hasse (BoxDiagram a b)).orderedWienerSum`. -/
theorem cast_orderedWienerSum_hasse_boxDiagram (a b : ℕ) :
    ((SimpleGraph.hasse (BoxDiagram a b)).orderedWienerSum : ℚ) =
      ((a * b : ℚ) / (4 * a + 4 * b + 2 : ℚ)) * ((2 * a + 2 * b + 2).choose (2 * a + 1) : ℚ) := by
  rw [orderedWienerSum_hasse_boxDiagram, cast_symmDiffSumDiag_eq]

/-- Concrete Wiener sum witness on `BoxDiagram 1 3`: `posetWienerSum (BoxDiagram 1 3) = 20`. -/
theorem posetWienerSum_boxDiagram_one_three :
    SimpleGraph.posetWienerSum (BoxDiagram 1 3) = 20 := by
  rw [posetWienerSum_boxDiagram, symmDiffSumDiag_one_three]

/-- Concrete Wiener sum witness on `BoxDiagram 2 2`: `posetWienerSum (BoxDiagram 2 2) = 56`. -/
theorem posetWienerSum_boxDiagram_two_two :
    SimpleGraph.posetWienerSum (BoxDiagram 2 2) = 56 := by
  rw [posetWienerSum_boxDiagram, symmDiffSumDiag_two_two]

/-- Concrete Wiener sum witness on `BoxDiagram 0 3`: `posetWienerSum (BoxDiagram 0 3) = 0`. -/
theorem posetWienerSum_boxDiagram_zero_three :
    SimpleGraph.posetWienerSum (BoxDiagram 0 3) = 0 := by
  rw [posetWienerSum_boxDiagram, symmDiffSumDiag_zero_left]

/-- Concrete Wiener sum witness on `BoxDiagram 2 3`: `posetWienerSum (BoxDiagram 2 3) = 216`. -/
theorem posetWienerSum_boxDiagram_two_three :
    SimpleGraph.posetWienerSum (BoxDiagram 2 3) = 216 := by
  have h := mul_posetWienerSum_boxDiagram 2 3
  norm_num [show Nat.choose 12 5 = 792 by decide] at h
  omega

end YoungDiagram
