module

public import PaperLib.Computability.QuantumQuery.DiscreteAdversary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Høyer–Neerbek–Shi Quantum Comparison-Sorting Lower Bound

This module defines the pairwise comparison oracle `permCompOracle` and promise set `permCompSet`
on permutations of `Fin n`, proves injectivity, and establishes the Høyer–Neerbek–Shi
$\Omega(n \log n)$ bounded-error quantum query lower bound for comparison sorting together with
$n = 1$ sharpness witnesses under standard Lean axioms.

## Main declarations

- `QuantumQuery.permCompOracle`, `QuantumQuery.permCompSet`,
  `QuantumQuery.permCompOracle_injective`: pairwise comparison oracle and $n!$-element promise set.
- `QuantumQuery.quantum_sorting_lower_bound`, `QuantumQuery.quantum_sorting_log_lower_bound`,
  `QuantumQuery.quantum_sorting_bitQuery_log_lower_bound`: harmonic and $\Omega(n \log n)$ quantum
  query lower bounds for comparison sorting.
- `QuantumQuery.partialQueryComplexity_permCompSet_one`,
  `QuantumQuery.bitQueryComplexity_permCompSet_one`: $n = 1$ zero-query sharpness witnesses.

## References

* Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev, *Complexity of learning matchings and half
  graphs via edge queries*, arXiv:2507.03151 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumQuery

/-! ### Høyer–Neerbek–Shi $\Omega(n \log n)$ quantum comparison-sorting lower bound -/

/-- Pairwise comparison oracle associated with a permutation `π : Equiv.Perm (Fin n)`:
queries `(i, j)` return `decide (π j ≤ π i)`. -/
def permCompOracle (n : ℕ) (π : Equiv.Perm (Fin n)) : Fin n × Fin n → Bool :=
  fun p ↦ decide (π p.2 ≤ π p.1)

theorem permCompOracle_def (n : ℕ) (π : Equiv.Perm (Fin n)) :
    permCompOracle n π = fun p ↦ decide (π p.2 ≤ π p.1) := by rfl

@[simp, grind =]
theorem permCompOracle_apply (n : ℕ) (π : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    permCompOracle n π p = decide (π p.2 ≤ π p.1) := by rfl

/-- The promise set of all $n!$ pairwise comparison matrices on `Fin n`. -/
def permCompSet (n : ℕ) : Set (Fin n × Fin n → Bool) :=
  Set.range (permCompOracle n)

theorem permCompSet_def (n : ℕ) : permCompSet n = Set.range (permCompOracle n) := by rfl

@[simp, grind =]
theorem mem_permCompSet (n : ℕ) (x : Fin n × Fin n → Bool) :
    x ∈ permCompSet n ↔ ∃ π : Equiv.Perm (Fin n), permCompOracle n π = x := by rfl

/-- Distinct permutations induce distinct comparison matrices. -/
theorem permCompOracle_injective (n : ℕ) : Function.Injective (permCompOracle n) := by
  intro π σ h
  ext i
  have hcard : ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun j : Fin n ↦ permCompOracle n τ (i, j) = true).card =
        (τ i).val + 1 := fun τ ↦ by
    have heq : (Finset.univ.filter fun j : Fin n ↦ permCompOracle n τ (i, j) = true) =
        (Finset.univ.filter fun r : Fin n ↦ r ≤ τ i).map τ.symm.toEmbedding := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, permCompOracle_apply,
        decide_eq_true_eq, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun hj ↦ ⟨τ j, hj, by simp⟩, by rintro ⟨r, hr, rfl⟩; simpa using hr⟩
    rw [heq, Finset.card_map]
    have hval : (Finset.univ.filter fun r : Fin n ↦ r ≤ τ i) =
        (Finset.range ((τ i).val + 1)).attach.map
          ⟨fun m ↦ ⟨m.val, Nat.lt_of_lt_of_le (Finset.mem_range.mp m.property) (τ i).isLt⟩,
            fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      exact ⟨fun hr ↦ ⟨r.val, Nat.lt_succ_of_le hr, rfl⟩,
        by rintro ⟨m, hm, rfl⟩; exact Nat.le_of_lt_succ hm⟩
    rw [hval, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hc := hcard π; rw [h, hcard σ] at hc; omega

private def cycleRank {n : ℕ} (k d : ℕ) (hkd : k + d < n) : Equiv.Perm (Fin n) where
  toFun r :=
    if r.val = k + d then ⟨k, by omega⟩
    else if h : k ≤ r.val ∧ r.val < k + d then ⟨r.val + 1, by omega⟩
    else r
  invFun r :=
    if r.val = k then ⟨k + d, hkd⟩
    else if h : k < r.val ∧ r.val ≤ k + d then ⟨r.val - 1, by omega⟩
    else r
  left_inv r := by
    ext; dsimp only
    by_cases h1 : r.val = k + d
    · simp [h1]
    · by_cases h2 : k ≤ r.val ∧ r.val < k + d
      · have hne : r.val + 1 ≠ k := by omega
        have hbd : k < r.val + 1 ∧ r.val + 1 ≤ k + d := by omega
        simp only [eq_false h1, eq_true h2, ↓reduceIte, ↓reduceDIte,
          eq_false hne, eq_true hbd]
        omega
      · have hne : r.val ≠ k := by omega
        have hbd : ¬ (k < r.val ∧ r.val ≤ k + d) := by omega
        simp only [eq_false h1, eq_false h2, ↓reduceIte, ↓reduceDIte,
          eq_false hne, eq_false hbd]
  right_inv r := by
    ext; dsimp only
    by_cases h1 : r.val = k
    · simp [h1]
    · by_cases h2 : k < r.val ∧ r.val ≤ k + d
      · have hne : r.val - 1 ≠ k + d := by omega
        have hbd : k ≤ r.val - 1 ∧ r.val - 1 < k + d := by omega
        simp only [eq_false h1, eq_true h2, ↓reduceIte, ↓reduceDIte,
          eq_false hne, eq_true hbd]
        omega
      · have hne : r.val ≠ k + d := by omega
        have hbd : ¬ (k ≤ r.val ∧ r.val < k + d) := by omega
        simp only [eq_false h1, eq_false h2, ↓reduceIte, ↓reduceDIte,
          eq_false hne, eq_false hbd]

private lemma cycleRank_val {n : ℕ} {k d : ℕ} (hkd : k + d < n) (r : Fin n) :
    (cycleRank k d hkd r).val =
      if r.val = k + d then k else if k ≤ r.val ∧ r.val < k + d then r.val + 1 else r.val := by
  dsimp [cycleRank]; split_ifs <;> rfl

private lemma cycleRank_comp_ne_iff {n : ℕ} {k d : ℕ} (hkd : k + d < n) (hd : 1 ≤ d)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permCompOracle n π (i, j) ≠ permCompOracle n (π.trans (cycleRank k d hkd)) (i, j) ↔
      ((π i).val = k + d ∧ k ≤ (π j).val ∧ (π j).val < k + d) ∨
        ((π j).val = k + d ∧ k ≤ (π i).val ∧ (π i).val < k + d) := by
  simp only [permCompOracle_apply, Equiv.trans_apply, ne_eq, decide_eq_decide, Fin.le_def,
    cycleRank_val hkd]
  split_ifs <;> omega

private lemma rankDist_pos {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (hne : i ≠ j) :
    0 < ((π i).val - (π j).val : ℤ).natAbs := by
  have hpi : (π i).val ≠ (π j).val := fun h ↦ hne (π.injective (Fin.ext h))
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hpi))

private lemma sum_weighted_inv_sqrt_le_four (r N : ℕ) (hr : 1 ≤ r) :
    ∑ s ∈ Finset.Icc 1 N,
        (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤ 4 := by
  have hsplit : ∑ s ∈ Finset.Icc 1 N,
        (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) =
      (∑ s ∈ (Finset.Icc 1 N).filter (· ≤ r),
        (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ))) +
      (∑ s ∈ (Finset.Icc 1 N).filter (fun s ↦ ¬ s ≤ r),
        (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hlow_term : ∀ s : ℕ, 1 ≤ s →
      (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤
        (2 / Real.sqrt (r : ℝ)) *
          (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) := fun s hs ↦ by
    have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge : (r : ℝ) ≤ ((r + s - 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ r + s - 1 by omega)
    have h1 : (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤
        (1 / Real.sqrt (r : ℝ)) * (1 / Real.sqrt (s : ℝ)) := by
      rw [Real.sqrt_div hr0.le, one_div, one_div, one_div]
      have hle : ((r + s - 1 : ℕ) : ℝ)⁻¹ ≤ (r : ℝ)⁻¹ := inv_anti₀ hr0 hge
      calc ((r + s - 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ))
          ≤ (r : ℝ)⁻¹ * (Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (Real.sqrt (r : ℝ))⁻¹ * (Real.sqrt (s : ℝ))⁻¹ := by
            have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
            have hsq : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hr0.le
            field_simp [hr0.ne', hsr]; nlinarith [hsq]
    have h2 : 1 / Real.sqrt (s : ℝ) ≤ 2 * (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) := by
      have hdiff : Real.sqrt (s : ℝ) ^ 2 - Real.sqrt ((s - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hs0.le, Real.sq_sqrt (Nat.cast_nonneg _)]
        have : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast Nat.sub_add_cancel hs
        linarith
      have hle_s : Real.sqrt ((s - 1 : ℕ) : ℝ) ≤ Real.sqrt (s : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le s 1)
      have hpos_sum : 0 < Real.sqrt (s : ℝ) + Real.sqrt ((s - 1 : ℕ) : ℝ) := by positivity
      have hfactor : (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) *
          (Real.sqrt (s : ℝ) + Real.sqrt ((s - 1 : ℕ) : ℝ)) = 1 := by nlinarith [hdiff]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hs0)]
      nlinarith [hfactor, hle_s, Real.sqrt_nonneg (s : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / Real.sqrt (r : ℝ) by positivity)
    exact h1.trans (hmul.trans_eq (by ring))
  have hlow : ∑ s ∈ (Finset.Icc 1 N).filter (· ≤ r),
      (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤ 2 := by
    let m := min N r
    have hsub : (Finset.Icc 1 N).filter (· ≤ r) = Finset.Icc 1 m := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc, m, le_min_iff]; omega
    rw [hsub]
    have htel : ∀ k : ℕ, ∑ s ∈ Finset.Icc 1 k,
        (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) = Real.sqrt (k : ℝ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]; simp
    calc _ ≤ ∑ s ∈ Finset.Icc 1 m,
              (2 / Real.sqrt (r : ℝ)) * (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun s hs ↦ hlow_term s (Finset.mem_Icc.mp hs).1
      _ = (2 / Real.sqrt (r : ℝ)) * Real.sqrt (m : ℝ) := by rw [← Finset.mul_sum, htel m]
      _ ≤ (2 / Real.sqrt (r : ℝ)) * Real.sqrt (r : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast min_le_right N r))
              (by positivity)
      _ = 2 := by
            have hsr : Real.sqrt (r : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
            field_simp [hsr]
  have hhigh_term : ∀ s : ℕ, 2 ≤ s →
      (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤
        (2 * Real.sqrt (r : ℝ)) *
          (1 / Real.sqrt ((s - 1 : ℕ) : ℝ) - 1 / Real.sqrt (s : ℝ)) := fun s hs ↦ by
    have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1 : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge : (s : ℝ) ≤ ((r + s - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ r + s - 1 by omega)
    have h1 : (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤
        Real.sqrt (r : ℝ) * (1 / ((s : ℝ) * Real.sqrt (s : ℝ))) := by
      rw [Real.sqrt_div hr0.le]
      have hle : (1 : ℝ) / ((r + s - 1 : ℕ) : ℝ) ≤ 1 / (s : ℝ) := one_div_le_one_div_of_le hs0 hge
      calc (1 / ((r + s - 1 : ℕ) : ℝ)) * (Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ))
          ≤ (1 / (s : ℝ)) * (Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = Real.sqrt (r : ℝ) * (1 / ((s : ℝ) * Real.sqrt (s : ℝ))) := by ring
    have h2 : 1 / ((s : ℝ) * Real.sqrt (s : ℝ)) ≤
        2 * (1 / Real.sqrt ((s - 1 : ℕ) : ℝ) - 1 / Real.sqrt (s : ℝ)) := by
      have hsq_s : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt hs0.le
      have hsq_s1 : Real.sqrt ((s - 1 : ℕ) : ℝ) ^ 2 = ((s - 1 : ℕ) : ℝ) := Real.sq_sqrt hs1.le
      have hsub1 : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega)
      have hle_s : Real.sqrt ((s - 1 : ℕ) : ℝ) ≤ Real.sqrt (s : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le s 1)
      have hss : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
      have hss1 : 0 < Real.sqrt ((s - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hs1
      have hprod_le : Real.sqrt ((s - 1 : ℕ) : ℝ) *
          (Real.sqrt (s : ℝ) + Real.sqrt ((s - 1 : ℕ) : ℝ)) ≤ 2 * (s : ℝ) := by
        nlinarith [hle_s, hsq_s, hsq_s1, hsub1]
      have hnum : (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) *
          (Real.sqrt (s : ℝ) + Real.sqrt ((s - 1 : ℕ) : ℝ)) = 1 := by
        nlinarith [hsq_s, hsq_s1, hsub1]
      have hdiv : 1 / Real.sqrt ((s - 1 : ℕ) : ℝ) - 1 / Real.sqrt (s : ℝ) =
          (Real.sqrt (s : ℝ) - Real.sqrt ((s - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((s - 1 : ℕ) : ℝ) * Real.sqrt (s : ℝ)) := by
        field_simp [hss1.ne', hss.ne']
      rw [hdiv, mul_div_assoc', div_le_div_iff₀ (mul_pos hs0 hss) (mul_pos hss1 hss)]
      have hcross : Real.sqrt ((s - 1 : ℕ) : ℝ) * Real.sqrt (s : ℝ) *
          (Real.sqrt (s : ℝ) + Real.sqrt ((s - 1 : ℕ) : ℝ)) ≤
          2 * (s : ℝ) * Real.sqrt (s : ℝ) := by nlinarith [hprod_le, hss]
      nlinarith [hnum, hcross, mul_pos hss hss1,
        mul_pos (show 0 < Real.sqrt (s : ℝ) + Real.sqrt ((s - 1 : ℕ) : ℝ) by positivity) hss]
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (r : ℝ))
    exact h1.trans (hmul.trans_eq (by ring))
  have hhigh : ∑ s ∈ (Finset.Icc 1 N).filter (fun s ↦ ¬ s ≤ r),
      (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ)) ≤ 2 := by
    have hsub : (Finset.Icc 1 N).filter (fun s ↦ ¬ s ≤ r) = Finset.Icc (r + 1) N := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsub]
    by_cases hNr : N < r + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
    push Not at hNr
    have htel : ∀ k : ℕ, r ≤ k → ∑ s ∈ Finset.Icc (r + 1) k,
        (1 / Real.sqrt ((s - 1 : ℕ) : ℝ) - 1 / Real.sqrt (s : ℝ)) =
        1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt (k : ℝ) := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkr : k < r
        · have : k + 1 = r := by omega
          rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        · rw [show Finset.Icc (r + 1) (k + 1) = insert (k + 1) (Finset.Icc (r + 1) k) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih (by omega)]; simp
    calc _ ≤ ∑ s ∈ Finset.Icc (r + 1) N, (2 * Real.sqrt (r : ℝ)) *
              (1 / Real.sqrt ((s - 1 : ℕ) : ℝ) - 1 / Real.sqrt (s : ℝ)) :=
            Finset.sum_le_sum fun s hs ↦ hhigh_term s (by have := (Finset.mem_Icc.mp hs).1; omega)
      _ = (2 * Real.sqrt (r : ℝ)) * (1 / Real.sqrt (r : ℝ) - 1 / Real.sqrt (N : ℝ)) := by
            rw [← Finset.mul_sum, htel N (by omega)]
      _ ≤ (2 * Real.sqrt (r : ℝ)) * (1 / Real.sqrt (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = 2 := by
            have hsr : Real.sqrt (r : ℝ) ≠ 0 :=
              (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
            field_simp [hsr]
  linarith

/-- **Høyer–Neerbek–Shi Quantum Comparison-Sorting Lower Bound**: for every $n \ge 2$,
identifying an unknown permutation of `Fin n` from its pairwise comparison oracle with error
at most $1/3$ requires at least
$\frac{1 - 2\sqrt{2/9}}{16} \sum_{d=1}^{n-1} \frac{n - d}{d}$ quantum queries. -/
theorem quantum_sorting_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 16) *
        (∑ d ∈ Finset.Icc 1 (n - 1), ((n - d : ℕ) : ℝ) / (d : ℝ)) ≤
      (partialQueryComplexity (1 / 3) (permCompSet n) id : ℝ) := by
  classical
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ePerm : Equiv.Perm (Fin n) ≃ permCompSet n :=
    Equiv.ofBijective (fun π ↦ ⟨permCompOracle n π, ⟨π, rfl⟩⟩)
      ⟨fun π σ h ↦ permCompOracle_injective n (congrArg Subtype.val h),
        fun ⟨_, π, hπ⟩ ↦ ⟨π, Subtype.ext hπ⟩⟩
  have _ : Nonempty (permCompSet n) := ⟨ePerm 1⟩
  let _ : Fintype (permCompSet n) := Fintype.ofEquiv (Equiv.Perm (Fin n)) ePerm
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range n ×ˢ Finset.Icc 1 (n - 1)).filter fun p ↦ p.1 + p.2 < n
  have hmem_pairs : ∀ p : ℕ × ℕ, p ∈ pairs ↔ 1 ≤ p.2 ∧ p.1 + p.2 < n := fun p ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  let shift (π : Equiv.Perm (Fin n)) (p : ℕ × ℕ) (hp : p ∈ pairs) : Equiv.Perm (Fin n) :=
    π.trans (cycleRank p.1 p.2 ((hmem_pairs p).mp hp).2)
  let Γdir (π σ : Equiv.Perm (Fin n)) : ℝ :=
    ∑ p ∈ pairs.attach, if σ = shift π p.val p.property then (1 : ℝ) / (p.val.2 : ℝ) else 0
  let Γperm (π σ : Equiv.Perm (Fin n)) : ℝ := Γdir π σ + Γdir σ π
  let Hn : ℝ := ∑ d ∈ Finset.Icc 1 (n - 1), ((n - d : ℕ) : ℝ) / (d : ℝ)
  have hHn_pos : 0 < Hn := by
    have hmem1 : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1 : ((n - 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ Hn :=
      Finset.single_le_sum (f := fun d : ℕ ↦ ((n - d : ℕ) : ℝ) / (d : ℝ))
        (fun d _ ↦ by positivity) hmem1
    have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      positivity
    linarith
  have hΓdir_nonneg : ∀ π σ, 0 ≤ Γdir π σ := fun π σ ↦
    Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
  have hdir_sum_row : ∀ π : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n), Γdir π σ = Hn := fun π ↦ by
    have h1 : ∑ σ : Equiv.Perm (Fin n), Γdir π σ =
        ∑ p ∈ pairs.attach, (1 : ℝ) / (p.val.2 : ℝ) := by
      simp only [Γdir]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ by simp
    rw [h1, Finset.sum_attach (s := pairs) (f := fun p ↦ (1 : ℝ) / (p.2 : ℝ))]
    have hpart : ∑ p ∈ pairs, (1 : ℝ) / (p.2 : ℝ) =
        ∑ d ∈ Finset.Icc 1 (n - 1), ∑ _k ∈ Finset.range (n - d), (1 : ℝ) / (d : ℝ) := by
      refine (Finset.sum_nbij (s := pairs)
        (t := (Finset.Icc 1 (n - 1)).sigma fun d ↦ Finset.range (n - d))
        (f := fun p ↦ (1 : ℝ) / (p.2 : ℝ)) (g := fun x ↦ (1 : ℝ) / (x.1 : ℝ))
        (fun p : ℕ × ℕ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
        (fun _ _ ↦ rfl)).trans
          (Finset.sum_sigma' (Finset.Icc 1 (n - 1)) (fun d ↦ Finset.range (n - d))
            (fun d _ ↦ (1 : ℝ) / (d : ℝ))).symm
      · intro p hp
        have h := (hmem_pairs p).mp hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega
      · intro ⟨k₁, d₁⟩ _ ⟨k₂, d₂⟩ _ h
        cases h; rfl
      · intro ⟨d, k⟩ hdk
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hdk
        exact ⟨(k, d), by simp only [Finset.mem_coe, hmem_pairs]; omega, rfl⟩
    rw [hpart]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hdir_sum_col : ∀ π : Equiv.Perm (Fin n),
      ∑ σ : Equiv.Perm (Fin n), Γdir σ π = Hn := fun π ↦ by
    have h1 : ∑ σ : Equiv.Perm (Fin n), Γdir σ π =
        ∑ p ∈ pairs.attach, (1 : ℝ) / (p.val.2 : ℝ) := by
      simp only [Γdir]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have huniq : ∀ σ : Equiv.Perm (Fin n),
          π = shift σ p.val p.property ↔
            σ = π.trans (cycleRank p.val.1 p.val.2 ((hmem_pairs p.val).mp p.property).2).symm :=
        fun σ ↦ ⟨fun h ↦ by rw [h]; ext x; simp [shift],
          fun h ↦ by rw [h]; ext x; simp [shift]⟩
      simp_rw [huniq]; simp
    have hrow := hdir_sum_row π
    have hrow' : ∑ σ : Equiv.Perm (Fin n), Γdir π σ =
        ∑ p ∈ pairs.attach, (1 : ℝ) / (p.val.2 : ℝ) := by
      simp only [Γdir]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ by simp
    linarith
  have hrow_sum : ∀ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), Γperm π σ = 2 * Hn :=
    fun π ↦ by simp only [Γperm, Finset.sum_add_distrib, hdir_sum_row π, hdir_sum_col π]; ring
  have hshift_ne : ∀ (π : Equiv.Perm (Fin n)) (p : ℕ × ℕ) (hp : p ∈ pairs),
      shift π p hp ≠ π := fun π p hp heq ↦ by
    have h := (hmem_pairs p).mp hp
    have h0 := congrArg (fun τ : Equiv.Perm (Fin n) ↦ (τ (π.symm ⟨p.1 + p.2, h.2⟩)).val) heq
    simp only [shift, Equiv.trans_apply, Equiv.apply_symm_apply,
      cycleRank_val h.2, ↓reduceIte] at h0
    omega
  let wPerm (π σ : Equiv.Perm (Fin n)) (q : Fin n × Fin n) : ℝ :=
    if q.1 = q.2 then 1
    else Real.sqrt ((((π q.1).val - (π q.2).val : ℤ).natAbs : ℝ) /
      (((σ q.1).val - (σ q.2).val : ℤ).natAbs : ℝ))
  have hwPerm_pos : ∀ π σ q, 0 < wPerm π σ q := fun π σ ⟨i, j⟩ ↦ by
    dsimp only [wPerm]; split_ifs with hij
    · norm_num
    · have h1 := rankDist_pos π hij; have h2 := rankDist_pos σ hij
      exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2))
  have hwPerm_symm : ∀ π σ q, wPerm σ π q = (wPerm π σ q)⁻¹ := fun π σ ⟨i, j⟩ ↦ by
    dsimp only [wPerm]; split_ifs with hij
    · simp
    · rw [← Real.sqrt_inv, inv_div]
  have hdir_load_fwd : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), i ≠ j →
      (∑ σ : Equiv.Perm (Fin n),
        if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j)
        then Γdir π σ * wPerm π σ (i, j) else 0) ≤ 4 := fun π i j hij ↦ by
    let r : ℕ := ((π i).val - (π j).val : ℤ).natAbs
    have hr : 1 ≤ r := rankDist_pos π hij
    have hrew : (∑ σ : Equiv.Perm (Fin n),
          if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j)
          then Γdir π σ * wPerm π σ (i, j) else 0) =
        ∑ p ∈ pairs.attach,
          if permCompOracle n π (i, j) ≠ permCompOracle n (shift π p.val p.property) (i, j)
          then (1 / (p.val.2 : ℝ)) * wPerm π (shift π p.val p.property) (i, j) else 0 := by
      have hpull : ∀ σ : Equiv.Perm (Fin n),
          (if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j)
            then Γdir π σ * wPerm π σ (i, j) else 0) =
          ∑ p ∈ pairs.attach,
            if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j) ∧ σ = shift π p.val p.property
            then (1 / (p.val.2 : ℝ)) * wPerm π σ (i, j) else 0 := fun σ ↦ by
        split_ifs with hc
        · dsimp only [Γdir]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [and_iff_right hc]
          by_cases hs : σ = shift π p.val p.property
          · simp only [eq_true hs, ↓reduceIte, one_div]
          · simp only [hs, ↓reduceIte, zero_mul]
        · symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [hc, false_and, ↓reduceIte]
      simp_rw [hpull]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (shift π p.val p.property)]
      · simp only [and_true]
      · intro σ _ hne
        simp only [hne, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew, ← Finset.sum_filter]
    let big : ℕ := max (π i).val (π j).val
    let small : ℕ := min (π i).val (π j).val
    have hbig_gt : small < big := by
      have hne : (π i).val ≠ (π j).val := fun h ↦ hij (π.injective (Fin.ext h))
      omega
    have hr_eq : r = big - small := by dsimp [r, big, small]; omega
    let active := pairs.attach.filter fun p ↦
      permCompOracle n π (i, j) ≠ permCompOracle n (shift π p.val p.property) (i, j)
    have hact_char : ∀ p ∈ active, p.val.1 + p.val.2 = big ∧ p.val.1 ≤ small := fun p hp ↦ by
      have hne := (Finset.mem_filter.mp hp).2
      have h := (hmem_pairs p.val).mp p.property
      rw [cycleRank_comp_ne_iff h.2 h.1 π i j] at hne
      dsimp only [big, small]; omega
    let sMap (p : {x // x ∈ pairs}) : ℕ := small + 1 - p.val.1
    let F (s : ℕ) : ℝ := (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ))
    have hinj : Set.InjOn sMap active := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hc₁ := hact_char p₁ hp₁; have hc₂ := hact_char p₂ hp₂
      simp only [sMap] at heq
      apply Subtype.ext; apply Prod.ext <;> omega
    have hsub : active.image sMap ⊆ Finset.Icc 1 n := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
      have hc := hact_char p hp
      simp only [Finset.mem_Icc, sMap]
      have hsmall_lt : small < n := by
        have := (π i).isLt; have := (π j).isLt; dsimp [small]; omega
      omega
    have hterm : ∀ p ∈ active,
        (1 / (p.val.2 : ℝ)) * wPerm π (shift π p.val p.property) (i, j) ≤ F (sMap p) :=
            fun p hp ↦ by
      have hc := hact_char p hp
      have h := (hmem_pairs p.val).mp p.property
      have hd_eq : p.val.2 = r + sMap p - 1 := by simp only [sMap]; omega
      have hdist : (((shift π p.val p.property i).val -
          (shift π p.val p.property j).val : ℤ).natAbs) =
          sMap p := by
        simp only [shift, Equiv.trans_apply, cycleRank_val h.2, sMap]
        dsimp only [big, small] at hc ⊢
        split_ifs <;> omega
      simp only [wPerm, hij, ↓reduceIte, hdist, hd_eq, F]; exact le_rfl
    calc ∑ p ∈ active, (1 / (p.val.2 : ℝ)) * wPerm π (shift π p.val p.property) (i, j)
        ≤ ∑ p ∈ active, F (sMap p) := Finset.sum_le_sum hterm
      _ = ∑ s ∈ active.image sMap, F s := (Finset.sum_image hinj).symm
      _ ≤ ∑ s ∈ Finset.Icc 1 n, F s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by dsimp [F]; positivity
      _ ≤ 4 := sum_weighted_inv_sqrt_le_four r n hr
  have hdir_load_bwd : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n), i ≠ j →
      (∑ σ : Equiv.Perm (Fin n),
        if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j)
        then Γdir σ π * wPerm π σ (i, j) else 0) ≤ 4 := fun π i j hij ↦ by
    let r : ℕ := ((π i).val - (π j).val : ℤ).natAbs
    have hr : 1 ≤ r := rankDist_pos π hij
    let invShift (p : {x // x ∈ pairs}) : Equiv.Perm (Fin n) :=
      π.trans (cycleRank p.val.1 p.val.2 ((hmem_pairs p.val).mp p.property).2).symm
    have hrew : (∑ σ : Equiv.Perm (Fin n),
          if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j)
          then Γdir σ π * wPerm π σ (i, j) else 0) =
        ∑ p ∈ pairs.attach,
          if permCompOracle n π (i, j) ≠ permCompOracle n (invShift p) (i, j)
          then (1 / (p.val.2 : ℝ)) * wPerm π (invShift p) (i, j) else 0 := by
      have hpull : ∀ σ : Equiv.Perm (Fin n),
          (if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j)
            then Γdir σ π * wPerm π σ (i, j) else 0) =
          ∑ p ∈ pairs.attach,
            if permCompOracle n π (i, j) ≠ permCompOracle n σ (i, j) ∧ π = shift σ p.val p.property
            then (1 / (p.val.2 : ℝ)) * wPerm π σ (i, j) else 0 := fun σ ↦ by
        split_ifs with hc
        · dsimp only [Γdir]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [and_iff_right hc]
          by_cases hs : π = shift σ p.val p.property
          · simp only [eq_true hs, ↓reduceIte, one_div]
          · simp only [hs, ↓reduceIte, zero_mul]
        · symm; refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp only [hc, false_and, ↓reduceIte]
      simp_rw [hpull]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have huniq : ∀ σ : Equiv.Perm (Fin n), π = shift σ p.val p.property ↔ σ = invShift p :=
          fun σ ↦
        ⟨fun h ↦ by dsimp only [invShift]; rw [h]; ext x; simp [shift],
          fun h ↦ by rw [h]; ext x; simp [shift, invShift]⟩
      simp_rw [huniq]
      rw [Finset.sum_eq_single (invShift p)]
      · simp only [and_true]
      · intro σ _ hne
        simp only [hne, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrew, ← Finset.sum_filter]
    let big : ℕ := max (π i).val (π j).val
    let small : ℕ := min (π i).val (π j).val
    have hbig_gt : small < big := by
      have hne : (π i).val ≠ (π j).val := fun h ↦ hij (π.injective (Fin.ext h))
      omega
    have hr_eq : r = big - small := by dsimp [r, big, small]; omega
    let active := pairs.attach.filter fun p ↦
      permCompOracle n π (i, j) ≠ permCompOracle n (invShift p) (i, j)
    have hact_char : ∀ p ∈ active, p.val.1 = small ∧ big ≤ p.val.1 + p.val.2 := fun p hp ↦ by
      have hne : permCompOracle n (invShift p) (i, j) ≠ permCompOracle n π (i, j) :=
        (Finset.mem_filter.mp hp).2.symm
      have h := (hmem_pairs p.val).mp p.property
      have hπeq : π = (invShift p).trans (cycleRank p.val.1 p.val.2 h.2) := by
        ext x; simp [invShift]
      rw [hπeq, cycleRank_comp_ne_iff h.2 h.1] at hne
      have hval_inv : ∀ x : Fin n,
          (invShift p x).val =
            if (π x).val = p.val.1 then p.val.1 + p.val.2
            else if p.val.1 < (π x).val ∧ (π x).val ≤ p.val.1 + p.val.2 then (π x).val - 1
            else (π x).val := fun x ↦ by
        dsimp [invShift, cycleRank]; split_ifs <;> rfl
      rw [hval_inv i, hval_inv j] at hne
      dsimp only [big, small]; split_ifs at hne <;> omega
    let sMap (p : {x // x ∈ pairs}) : ℕ := p.val.1 + p.val.2 + 1 - big
    let F (s : ℕ) : ℝ := (1 / ((r + s - 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) / (s : ℝ))
    have hinj : Set.InjOn sMap active := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hc₁ := hact_char p₁ hp₁; have hc₂ := hact_char p₂ hp₂
      simp only [sMap] at heq
      apply Subtype.ext; apply Prod.ext <;> omega
    have hsub : active.image sMap ⊆ Finset.Icc 1 n := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
      have hc := hact_char p hp; have h := (hmem_pairs p.val).mp p.property
      simp only [Finset.mem_Icc, sMap]; omega
    have hterm : ∀ p ∈ active,
        (1 / (p.val.2 : ℝ)) * wPerm π (invShift p) (i, j) ≤ F (sMap p) := fun p hp ↦ by
      have hc := hact_char p hp; have h := (hmem_pairs p.val).mp p.property
      have hd_eq : p.val.2 = r + sMap p - 1 := by simp only [sMap]; omega
      have hval_inv : ∀ x : Fin n,
          (invShift p x).val =
            if (π x).val = p.val.1 then p.val.1 + p.val.2
            else if p.val.1 < (π x).val ∧ (π x).val ≤ p.val.1 + p.val.2 then (π x).val - 1
            else (π x).val := fun x ↦ by
        dsimp [invShift, cycleRank]; split_ifs <;> rfl
      have hdist : (((invShift p i).val - (invShift p j).val : ℤ).natAbs) = sMap p := by
        rw [hval_inv i, hval_inv j]; simp only [sMap]
        dsimp only [big, small] at hc ⊢
        split_ifs <;> omega
      simp only [wPerm, hij, ↓reduceIte, hdist, hd_eq, F]; exact le_rfl
    calc ∑ p ∈ active, (1 / (p.val.2 : ℝ)) * wPerm π (invShift p) (i, j)
        ≤ ∑ p ∈ active, F (sMap p) := Finset.sum_le_sum hterm
      _ = ∑ s ∈ active.image sMap, F s := (Finset.sum_image hinj).symm
      _ ≤ ∑ s ∈ Finset.Icc 1 n, F s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by dsimp [F]; positivity
      _ ≤ 4 := sum_weighted_inv_sqrt_le_four r n hr
  let Γ : permCompSet n → permCompSet n → ℝ := fun x y ↦ Γperm (ePerm.symm x) (ePerm.symm y)
  let w : permCompSet n → permCompSet n → Fin n × Fin n → ℝ :=
    fun x y q ↦ wPerm (ePerm.symm x) (ePerm.symm y) q
  let Λ : ℝ := 4 / Hn
  have hΛ_pos : 0 < Λ := by positivity
  have hePerm_val : ∀ σ : Equiv.Perm (Fin n), (ePerm σ).val = permCompOracle n σ := fun _ ↦ rfl
  have hadv := le_partialQueryComplexity_of_symmWeightedAdversary
    (D := Fin n × Fin n) (R := Bool) (O := permCompSet n)
    (S := permCompSet n) (f := id) (θ := 1 / 3) (Λ := Λ)
    (by norm_num) (by norm_num) hΛ_pos Γ w
    (fun x y ↦ add_nonneg (hΓdir_nonneg _ _) (hΓdir_nonneg _ _))
    (fun x y ↦ add_comm _ _)
    (fun x y hxy ↦ by
      subst hxy
      have h0 : Γdir (ePerm.symm x) (ePerm.symm x) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [Ne.symm (hshift_ne (ePerm.symm x) p.val p.property)]
      simp [Γ, Γperm, h0])
    (by
      have hp0 : (0, 1) ∈ pairs := (hmem_pairs (0, 1)).mpr ⟨le_rfl, by omega⟩
      refine ⟨ePerm 1, ePerm (shift 1 (0, 1) hp0), ?_⟩
      have hge : 1 ≤ Γdir 1 (shift 1 (0, 1) hp0) := by
        have h := Finset.single_le_sum (s := pairs.attach)
          (f := fun p ↦ if shift 1 (0, 1) hp0 =
              shift 1 p.val p.property then (1 : ℝ) / (p.val.2 : ℝ) else 0)
          (fun p _ ↦ by split_ifs <;> positivity) (Finset.mem_attach _ ⟨(0, 1), hp0⟩)
        have hterm0 :
            (if shift 1 (0, 1) hp0 = shift 1 (0, 1) hp0 then (1 : ℝ) / ((1 : ℕ) : ℝ) else 0) = 1 :=
          by simp
        exact hterm0 ▸ h
      have hnn := hΓdir_nonneg (shift 1 (0, 1) hp0) 1
      dsimp only [Γ, Γperm]; simp only [Equiv.symm_apply_apply]; linarith)
    (fun x y q _ _ ↦ hwPerm_pos _ _ q)
    (fun x y q _ _ ↦ hwPerm_symm _ _ q)
    (fun x ⟨i, j⟩ ↦ by
      have hsum_row : ∑ y : permCompSet n, Γ x y = 2 * Hn := by
        rw [← Equiv.sum_comp ePerm]; simpa [Γ] using hrow_sum (ePerm.symm x)
      rw [hsum_row]
      have hΛmul : Λ * (2 * Hn) = 8 := by dsimp [Λ]; field_simp [hHn_pos.ne']; ring
      rw [hΛmul]
      by_cases hij : i = j
      · subst hij
        have hzero : ∀ y : permCompSet n,
            (if x.val (i, i) ≠ y.val (i, i) then Γ x y * w x y (i, i) else 0) = 0 := fun y ↦ by
          have heq : x.val (i, i) = y.val (i, i) := by
            rcases (mem_permCompSet n x.val).mp x.property with ⟨π, hπ⟩
            rcases (mem_permCompSet n y.val).mp y.property with ⟨σ, hσ⟩
            rw [← hπ, ← hσ]; simp
          simp [heq]
        simp_rw [hzero]; norm_num
      · rw [← Equiv.sum_comp ePerm]
        have hπx : x.val = permCompOracle n (ePerm.symm x) := by
          have := ePerm.apply_symm_apply x; exact (congrArg Subtype.val this).symm
        have heq : (∑ σ : Equiv.Perm (Fin n),
              if x.val (i, j) ≠ (ePerm σ).val (i, j)
              then Γ x (ePerm σ) * w x (ePerm σ) (i, j) else 0) =
            (∑ σ : Equiv.Perm (Fin n),
              if permCompOracle n (ePerm.symm x) (i, j) ≠ permCompOracle n σ (i, j)
              then Γdir (ePerm.symm x) σ * wPerm (ePerm.symm x) σ (i, j) else 0) +
            (∑ σ : Equiv.Perm (Fin n),
              if permCompOracle n (ePerm.symm x) (i, j) ≠ permCompOracle n σ (i, j)
              then Γdir σ (ePerm.symm x) * wPerm (ePerm.symm x) σ (i, j) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Γ, Γperm, w, Equiv.symm_apply_apply, hePerm_val, hπx]
          split_ifs <;> ring
        rw [heq]
        linarith [hdir_load_fwd (ePerm.symm x) i j hij, hdir_load_bwd (ePerm.symm x) i j hij])
  have hconst : ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 16) * Hn ≤
      (1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / (2 * Λ) := by
    have hc : 0 ≤ 1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3)) := by
      have hsq : (2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 / 3 * (1 - 1 / 3))]
    have hrew : (1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / (2 * Λ) =
        ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 8) * Hn := by
      dsimp [Λ]; field_simp [hHn_pos.ne']; ring
    rw [hrew]; nlinarith [hHn_pos.le]
  exact hconst.trans hadv

private lemma harmonic_sorting_sum_ge_log {n : ℕ} (hn : 4 ≤ n) :
    (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 (n - 1), ((n - d : ℕ) : ℝ) / (d : ℝ) := by
  have hlog_step : ∀ d : ℕ, 1 ≤ d →
      Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ) ≤ 1 / (d : ℝ) := fun d hd ↦ by
    have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_div (by positivity) hd0.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
      (by push_cast; field_simp [hd0.ne']; ring)
  have hharm : Real.log (n : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (d : ℝ) := by
    have htel : ∀ k : ℕ, 1 ≤ k →
        ∑ d ∈ Finset.Icc 1 (k - 1), (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) =
          Real.log (k : ℝ) := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [show k + 1 - 1 = k by omega,
            show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp; omega), ih (by omega)]; ring
    rw [← htel n (by omega)]
    exact Finset.sum_le_sum fun d hd ↦ hlog_step d (Finset.mem_Icc.mp hd).1
  have hsplit : ∑ d ∈ Finset.Icc 1 (n - 1), ((n - d : ℕ) : ℝ) / (d : ℝ) =
      (n : ℝ) * (∑ d ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (d : ℝ)) - ((n - 1 : ℕ) : ℝ) := by
    have hrew : ∀ d ∈ Finset.Icc 1 (n - 1),
        ((n - d : ℕ) : ℝ) / (d : ℝ) = (n : ℝ) * ((1 : ℝ) / (d : ℝ)) - 1 := fun d hd ↦ by
      have h := Finset.mem_Icc.mp hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega)]; field_simp [hd0]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, mul_one]
  rw [hsplit]
  have hn_log : (3 / 4 : ℝ) * Real.log (n : ℝ) ≥ 1 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog4 : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
      have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [← this]; exact Real.log_le_log (by norm_num) h4
    linarith [Real.log_two_gt_d9]
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  nlinarith [mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg n), hn_log, hnm1]

/-- Explicit $\Omega(n \log n)$ quantum comparison-sorting lower bound for `partialQueryComplexity`
for all $n \ge 4$. -/
theorem quantum_sorting_log_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 64) * ((n : ℝ) * Real.log (n : ℝ)) ≤
      (partialQueryComplexity (1 / 3) (permCompSet n) id : ℝ) := by
  have hc : 0 ≤ 1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3)) := by
    have hsq : (2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 3 * (1 - 1 / 3))]
  have h1 := mul_le_mul_of_nonneg_left (harmonic_sorting_sum_ge_log hn)
    (show 0 ≤ (1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 16 by positivity)
  exact (le_of_eq (by ring)).trans (h1.trans (quantum_sorting_lower_bound (by omega)))

/-- Explicit $\Omega(n \log n)$ quantum comparison-sorting lower bound for standard $1$-bit
quantum queries (`bitQueryComplexity`) for all $n \ge 4$. -/
theorem quantum_sorting_bitQuery_log_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 64) * ((n : ℝ) * Real.log (n : ℝ)) ≤
      (bitQueryComplexity (1 / 3) (permCompSet n) id : ℝ) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (permCompSet n) := ⟨⟨permCompOracle n 1, (mem_permCompSet n _).mpr ⟨1, rfl⟩⟩⟩
  have hle : partialQueryComplexity (1 / 3) (permCompSet n) id ≤
      bitQueryComplexity (1 / 3) (permCompSet n) id :=
    partialQueryComplexity_le_bitQueryComplexity (by norm_num) (permCompSet n) id
  exact (quantum_sorting_log_lower_bound hn).trans (Nat.cast_le.mpr hle)

/-! ### Sharpness witnesses at $n = 1$ -/

/-- Sharpness witness at $n = 1$: sorting a $1$-element list requires $0$ quantum queries even
with error threshold $\theta = 0$. -/
theorem partialQueryComplexity_permCompSet_one :
    partialQueryComplexity 0 (permCompSet 1) id = 0 := by
  let x₀ : permCompSet 1 := ⟨permCompOracle 1 1, (mem_permCompSet 1 _).mpr ⟨1, rfl⟩⟩
  have huniq : ∀ x : permCompSet 1, x = x₀ := fun x ↦ by
    rcases (mem_permCompSet 1 x.val).mp x.property with ⟨π, hπ⟩
    apply Subtype.ext; change x.val = permCompOracle 1 1
    rw [← hπ, Subsingleton.elim π 1]
  have hle := partialQueryComplexity_le_of_alg (θ := 0) (S := permCompSet 1) (f := id)
    (constBitQuantumAlgorithm ((0 : Fin 1), (0 : Fin 1)) x₀) fun x ↦ by
      rw [huniq x, prob_constBitQuantumAlgorithm_of_mem _ _ rfl]; norm_num
  rw [numQueries_constBitQuantumAlgorithm] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Sharpness witness at $n = 1$ for bit-query complexity:
`bitQueryComplexity 0 (permCompSet 1) id = 0`. -/
theorem bitQueryComplexity_permCompSet_one :
    bitQueryComplexity 0 (permCompSet 1) id = 0 := by
  let x₀ : permCompSet 1 := ⟨permCompOracle 1 1, (mem_permCompSet 1 _).mpr ⟨1, rfl⟩⟩
  have huniq : ∀ x : permCompSet 1, x = x₀ := fun x ↦ by
    rcases (mem_permCompSet 1 x.val).mp x.property with ⟨π, hπ⟩
    apply Subtype.ext; change x.val = permCompOracle 1 1
    rw [← hπ, Subsingleton.elim π 1]
  have hle := bitQueryComplexity_le_of_alg (θ := 0) (S := permCompSet 1) (f := id)
    (constBitQuantumAlgorithm ((0 : Fin 1), (0 : Fin 1)) x₀)
    (isBitQuery_constBitQuantumAlgorithm _ _) fun x ↦ by
      rw [huniq x, prob_constBitQuantumAlgorithm_of_mem _ _ rfl]; norm_num
  rw [numQueries_constBitQuantumAlgorithm] at hle
  exact Nat.eq_zero_of_le_zero hle

end QuantumQuery

end
