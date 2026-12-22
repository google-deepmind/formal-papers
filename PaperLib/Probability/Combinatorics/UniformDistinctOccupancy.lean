module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform Distinct Occupancy and the Coupon Collector Problem

This module formalizes exact Stirling-number distinct-occupancy probabilities for `i` independent
uniform draws from a finite alphabet of size `M`, connects them to `PMF.uniformOfFintype`, proves
the exact first-moment formula `E(i) = M * (1 - (1 - 1 / M) ^ i)`, an empty-bin variance upper
bound, the exact shifted-reciprocal empty-bin moment, and the exact partial and full coupon
collector expected stopping-time theorems `M * (H_M - H_{M - r})` and `M * H_M`, together with
their harmonic and Euler–Mascheroni asymptotic limits, all under standard Lean axioms.

## Main definitions

* `PaperLib.UniformOccupancy.uniformDistinctProb`: probability `(M.descFactorial k * S(i, k)) /
  M^i`
  that `i` uniform independent draws from an `M`-element set contain exactly `k` distinct elements.
* `PaperLib.UniformOccupancy.expectedDistinctCount`: `M * (1 - (1 - 1 / M) ^ t)`, extending the
  expected distinct count after `i` draws to real `t`.
* `PaperLib.UniformOccupancy.partialCouponCollectorTime`: `M * (H_M - H_{M - r})`, the expected
  number of uniform draws needed to observe `r` distinct elements out of `M`.
* `PaperLib.UniformOccupancy.couponCollectorTime`: `M * H_M`, the expected number of uniform draws
  needed to observe all `M` elements.

## Main results

* `PaperLib.UniformOccupancy.card_fun_card_image_eq`: the number of functions `Fin i → α` with
  image size `k` equals `(Fintype.card α).descFactorial k * Nat.stirlingSecond i k`.
* `PaperLib.UniformOccupancy.uniformOfFintype_card_image_eq`: exact `PMF.uniformOfFintype` law of
  the distinct element count.
* `PaperLib.UniformOccupancy.sum_uniformDistinctProb_mul_eq_expectedDistinctCount`: exact Stirling
  first-moment identity `∑_{k=0}^i H_M(i, k) * k = M * (1 - (1 - 1 / M) ^ i)`.
* `PaperLib.UniformOccupancy.sum_uniformDistinctProb_empty_div_succ`: exact closed form for
  `∑_{j=0}^i ((M - j) / (M - j + 1)) * H_M(i, j)`.
* `PaperLib.UniformOccupancy.hasSum_partialCouponCollector_tail` and
  `PaperLib.UniformOccupancy.hasSum_couponCollector_tail`: exact partial and full coupon collector
  tail-sum expectations `M * (H_M - H_{M - r})` and `M * H_M`.
* `PaperLib.UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime`: Euler–Mascheroni
  limit `M * (1 - 1 / M) ^ (M * H_M) → exp (-γ)` as `M → ∞`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley,
  1968, ISBN 978-0-471-25708-0, Chapter II and Chapter IX.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  ISBN 978-0-521-89806-5, Section II.3.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press,
  2017, ISBN 978-1-107-15488-9, Section 2.4.
-/

public section

namespace PaperLib.UniformOccupancy

open Finset Filter Topology
open scoped ENNReal

/-- Probability that `i` independent uniform draws from an `M`-element set contain exactly `k`
distinct elements: `(M.descFactorial k * Nat.stirlingSecond i k) / M ^ i`. -/
@[expose] noncomputable def uniformDistinctProb (M i k : ℕ) : ℝ :=
  ((M.descFactorial k * _root_.Nat.stirlingSecond i k : ℕ) : ℝ) / (M : ℝ) ^ i

/-- Expected number of distinct elements observed after `t` uniform draws from an `M`-element set
(extended continuously to `t : ℝ`): `M * (1 - (1 - 1 / M) ^ t)`. -/
@[expose] noncomputable def expectedDistinctCount (M : ℕ) (t : ℝ) : ℝ :=
  (M : ℝ) * (1 - (1 - 1 / (M : ℝ)) ^ t)

/-- Expected number of uniform draws from an `M`-element set required to collect `r` distinct
elements: `M * (harmonic M - harmonic (M - r))`. -/
@[expose] noncomputable def partialCouponCollectorTime (M r : ℕ) : ℝ :=
  (M : ℝ) * ((harmonic M : ℝ) - (harmonic (M - r) : ℝ))

/-- Expected number of uniform draws from an `M`-element set required to collect all `M` elements:
`M * harmonic M`. -/
@[expose] noncomputable def couponCollectorTime (M : ℕ) : ℝ :=
  (M : ℝ) * (harmonic M : ℝ)

/-- Closed-form expression for `uniformDistinctProb M i k` in terms of falling factorials and
Stirling numbers of the second kind. -/
theorem uniformDistinctProb_eq_div (M i k : ℕ) :
    uniformDistinctProb M i k =
      ((M.descFactorial k * _root_.Nat.stirlingSecond i k : ℕ) : ℝ) / (M : ℝ) ^ i :=
  rfl

/-- Closed-form expression `E_M(t) = M * (1 - (1 - 1 / M) ^ t)` for `expectedDistinctCount`. -/
theorem expectedDistinctCount_eq_mul_one_sub (M : ℕ) (t : ℝ) :
    expectedDistinctCount M t = (M : ℝ) * (1 - (1 - 1 / (M : ℝ)) ^ t) :=
  rfl

/-- Closed-form harmonic expression `I(M) = M * harmonic M` for `couponCollectorTime`. -/
theorem couponCollectorTime_eq_mul_harmonic (M : ℕ) :
    couponCollectorTime M = (M : ℝ) * (harmonic M : ℝ) :=
  rfl

/-! ### Combinatorial enumeration and PMF connection -/

/-- The number of functions `s : Fin i → α` whose image has cardinality `k` equals
`(Fintype.card α).descFactorial k * Nat.stirlingSecond i k`. -/
theorem card_fun_card_image_eq {α : Type*} [Fintype α] [DecidableEq α] (i k : ℕ) :
    (univ.filter fun s : Fin i → α ↦ (univ.image s).card = k).card =
      (Fintype.card α).descFactorial k * _root_.Nat.stirlingSecond i k := by
  induction i generalizing k with
  | zero =>
    rcases k with _ | k'
    · simp
    · simp [_root_.Nat.stirlingSecond_zero_succ]
  | succ m ih =>
    have hbij : (univ.filter fun s : Fin (m + 1) → α ↦ (univ.image s).card = k).card =
        ((univ : Finset (α × (Fin m → α))).filter
          fun p ↦ (insert p.1 (univ.image p.2)).card = k).card := by
      refine card_bij (fun s _ ↦ (s 0, Fin.tail s)) ?_ ?_ ?_
      · intro s hs
        have himg : univ.image s = insert (s 0) (univ.image (Fin.tail s)) := by
          ext x
          simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ, Fin.tail,
            eq_comm]
        simpa [himg] using (mem_filter.mp hs).2
      · intro s₁ _ s₂ _ heq
        rcases Prod.mk.inj heq with ⟨h0, htail⟩
        ext j
        exact Fin.cases h0 (fun r ↦ congrFun htail r) j
      · intro ⟨a, t⟩ hp
        have himg : univ.image (Fin.cons a t) = insert a (univ.image t) := by
          ext x
          simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ,
            Fin.cons_zero, Fin.cons_succ, eq_comm]
        exact ⟨Fin.cons a t, mem_filter.mpr ⟨mem_univ _, himg.symm ▸ (mem_filter.mp hp).2⟩, by simp⟩
    rw [hbij]
    rcases k with _ | k'
    · simp [_root_.Nat.stirlingSecond_succ_zero]
    · have hfiber : ((univ : Finset (α × (Fin m → α))).filter
          fun p ↦ (insert p.1 (univ.image p.2)).card = k' + 1).card =
          ∑ t : Fin m → α,
            (univ.filter fun a : α ↦ (insert a (univ.image t)).card = k' + 1).card := by
        rw [← univ_product_univ, card_filter, sum_product_right]
        simp_rw [card_filter]
      rw [hfiber]
      have hterm : ∀ t : Fin m → α,
          (univ.filter fun a : α ↦ (insert a (univ.image t)).card = k' + 1).card =
            (if (univ.image t).card = k' + 1 then k' + 1 else 0) +
              (if (univ.image t).card = k' then Fintype.card α - k' else 0) := by
        intro t
        set A := univ.image t
        by_cases h1 : A.card = k' + 1
        · have heq : univ.filter (fun a : α ↦ (insert a A).card = k' + 1) = A := by
            ext a
            simp only [mem_filter, mem_univ, true_and]
            by_cases ha : a ∈ A
            · simp [insert_eq_of_mem ha, ha, h1]
            · simp [card_insert_of_notMem ha, ha, h1]
          simp [heq, h1]
        · by_cases h2 : A.card = k'
          · have heq : univ.filter (fun a : α ↦ (insert a A).card = k' + 1) = univ \ A := by
              ext a
              simp only [mem_filter, mem_univ, true_and, Finset.mem_sdiff]
              by_cases ha : a ∈ A
              · simp [insert_eq_of_mem ha, ha, h2]
              · simp [card_insert_of_notMem ha, ha, h2]
            rw [heq, card_sdiff, inter_univ, card_univ, ite_eq_right h1, ite_eq_left h2, h2,
              zero_add]
          · have heq : univ.filter (fun a : α ↦ (insert a A).card = k' + 1) = ∅ := by
              ext a
              simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              by_cases ha : a ∈ A
              · rw [insert_eq_of_mem ha]; exact h1
              · rw [card_insert_of_notMem ha]; omega
            simp [heq, h1, h2]
      simp_rw [hterm]
      rw [sum_add_distrib]
      have hs1 : (∑ t : Fin m → α, if (univ.image t).card = k' + 1 then k' + 1 else 0) =
          (univ.filter fun t : Fin m → α ↦ (univ.image t).card = k' + 1).card * (k' + 1) := by
        simp [sum_ite]
      have hs2 : (∑ t : Fin m → α, if (univ.image t).card = k' then Fintype.card α - k' else 0) =
          (univ.filter fun t : Fin m → α ↦ (univ.image t).card = k').card *
            (Fintype.card α - k') := by
        simp [sum_ite]
      rw [hs1, hs2, ih (k' + 1), ih k', _root_.Nat.stirlingSecond_succ_succ,
        _root_.Nat.descFactorial_succ (Fintype.card α) k']
      ring

/-- Under the uniform `PMF` on `Fin i → α`, the pushforward probability that
`i` independent uniform draws contain exactly `k` distinct elements equals
`uniformDistinctProb (Fintype.card α) i k`. -/
theorem uniformOfFintype_card_image_eq {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (i k : ℕ) :
    (((PMF.ofFintype (fun _ : Fin i → α ↦ (Fintype.card (Fin i → α) : ℝ≥0∞)⁻¹) (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _))).map
      (fun s : Fin i → α ↦ (univ.image s).card)) k).toReal =
      uniformDistinctProb (Fintype.card α) i k := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.ofFintype_apply]
  have hsum :
      (∑ s : Fin i → α,
        if k = (univ.image s).card then (Fintype.card (Fin i → α) : ℝ≥0∞)⁻¹ else 0) =
      ((univ.filter fun s : Fin i → α ↦ (univ.image s).card = k).card : ℝ≥0∞) /
        (Fintype.card (Fin i → α) : ℝ≥0∞) := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (univ.image s).card = k
    · simp [h]
    · have h' : k ≠ (univ.image s).card := fun heq ↦ h heq.symm
      simp [h, h']
  have hdec :
      (∑ s : Fin i → α,
        @ite ℝ≥0∞ (k = (univ.image s).card) (Classical.propDecidable _)
          (Fintype.card (Fin i → α) : ℝ≥0∞)⁻¹ 0) =
      ∑ s : Fin i → α,
        if k = (univ.image s).card then (Fintype.card (Fin i → α) : ℝ≥0∞)⁻¹ else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by
      by_cases h : k = (univ.image s).card <;> simp [h]
  rw [hdec.trans hsum, ENNReal.toReal_div, card_fun_card_image_eq, Fintype.card_fun,
    Fintype.card_fin, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
    uniformDistinctProb, Nat.cast_mul]

/-! ### Basic properties of `uniformDistinctProb` -/

theorem uniformDistinctProb_nonneg (M i k : ℕ) : 0 ≤ uniformDistinctProb M i k := by
  unfold uniformDistinctProb
  positivity

theorem uniformDistinctProb_eq_zero_of_iter_lt {M i k : ℕ} (h : i < k) :
    uniformDistinctProb M i k = 0 := by
  simp [uniformDistinctProb, _root_.Nat.stirlingSecond_eq_zero_of_lt h]

theorem uniformDistinctProb_eq_zero_of_card_lt {M i k : ℕ} (h : M < k) :
    uniformDistinctProb M i k = 0 := by
  simp [uniformDistinctProb, _root_.Nat.descFactorial_eq_zero_iff_lt.mpr h]

/-- Factorial formula `H_M(i, k) = M! / (M^i * (M - k)!) * S(i, k)` for `k ≤ M`. -/
theorem uniformDistinctProb_eq_factorial_div {M i k : ℕ} (hk : k ≤ M) :
    uniformDistinctProb M i k =
      (M.factorial : ℝ) / ((M : ℝ) ^ i * ((M - k).factorial : ℝ)) *
        (_root_.Nat.stirlingSecond i k : ℝ) := by
  have hdesc : (M.descFactorial k : ℝ) * ((M - k).factorial : ℝ) = (M.factorial : ℝ) := by
    rw [mul_comm]
    exact_mod_cast _root_.Nat.factorial_mul_descFactorial hk
  have hfne : ((M - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (_root_.Nat.factorial_pos (M - k)).ne'
  rw [uniformDistinctProb, Nat.cast_mul, ← hdesc]
  by_cases hM : (M : ℝ) ^ i = 0
  · simp [hM]
  · field_simp

/-- Full-coverage probability: `H_M(i, M) = (M! / M^i) * S(i, M)`. -/
theorem uniformDistinctProb_self (M i : ℕ) :
    uniformDistinctProb M i M =
      (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i M : ℝ) := by
  simp [uniformDistinctProb, _root_.Nat.descFactorial_self, mul_div_right_comm]

/-- Stopping-time point mass identity: for `1 ≤ M` and `1 ≤ i`,
`H_M(i, M) - H_M(i - 1, M) = (M! / M^i) * S(i - 1, M - 1)`. -/
theorem uniformDistinctProb_self_sub_pred {M i : ℕ} (hM : 1 ≤ M) (hi : 1 ≤ i) :
    uniformDistinctProb M i M - uniformDistinctProb M (i - 1) M =
      (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond (i - 1) (M - 1) : ℝ) := by
  rcases _root_.Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0) with ⟨m, rfl⟩
  rcases _root_.Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
  simp only [_root_.Nat.succ_sub_one, uniformDistinctProb_self,
    _root_.Nat.stirlingSecond_succ_succ]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast _root_.Nat.factorial_succ m
  rw [hfac, pow_succ]
  push_cast
  field_simp
  ring

/-- Normalization: `∑ k ∈ Finset.range (i + 1), uniformDistinctProb M i k = 1` for `0 < M`. -/
theorem sum_uniformDistinctProb {M : ℕ} (hM : 0 < M) (i : ℕ) :
    ∑ k ∈ range (i + 1), uniformDistinctProb M i k = 1 := by
  simp only [uniformDistinctProb, ← sum_div]
  have hpow : (∑ k ∈ range (i + 1),
      ((M.descFactorial k * _root_.Nat.stirlingSecond i k : ℕ) : ℝ)) = (M : ℝ) ^ i := by
    have h := _root_.Nat.pow_eq_sum_stirlingSecond_mul_descFactorial M i
    have h' : M ^ i = ∑ k ∈ range (i + 1), M.descFactorial k * _root_.Nat.stirlingSecond i k :=
      h.trans (sum_congr rfl fun k _ ↦ mul_comm _ _)
    exact_mod_cast h'.symm
  rw [hpow, div_self (pow_ne_zero i (by exact_mod_cast hM.ne'))]

/-! ### Expected distinct occupancy, recurrences, and Stirling moments -/

@[simp]
theorem expectedDistinctCount_zero (M : ℕ) : expectedDistinctCount M 0 = 0 := by
  simp [expectedDistinctCount]

theorem expectedDistinctCount_one {M : ℕ} (hM : 0 < M) : expectedDistinctCount M 1 = 1 := by
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [expectedDistinctCount, Real.rpow_one]
  field_simp
  ring

theorem expectedDistinctCount_nat (M i : ℕ) :
    expectedDistinctCount M (i : ℝ) = (M : ℝ) * (1 - (1 - 1 / (M : ℝ)) ^ i) := by
  simp [expectedDistinctCount]

/-- One-step recurrence `E(i + 1) = E(i) + (1 - E(i) / M)` for `0 < M`. -/
theorem expectedDistinctCount_nat_succ {M : ℕ} (hM : 0 < M) (i : ℕ) :
    expectedDistinctCount M ((i + 1 : ℕ) : ℝ) =
      expectedDistinctCount M (i : ℝ) + (1 - expectedDistinctCount M (i : ℝ) / (M : ℝ)) := by
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [expectedDistinctCount_nat, pow_succ]
  field_simp
  ring

/-- Two-branch probabilistic recurrence `(1 - P) * (E + 1) + P * E = E + (1 - E / M)` where
`P = E / M`. -/
theorem expectedDistinctCount_two_branch {M : ℕ} (hM : 0 < M) (i : ℕ) :
    (1 - expectedDistinctCount M (i : ℝ) / (M : ℝ)) * (expectedDistinctCount M (i : ℝ) + 1) +
        (expectedDistinctCount M (i : ℝ) / (M : ℝ)) * expectedDistinctCount M (i : ℝ) =
      expectedDistinctCount M ((i + 1 : ℕ) : ℝ) := by
  rw [expectedDistinctCount_nat_succ hM]
  ring

/-- Insertion probability simplification `1 - E(t) / M = (1 - 1 / M) ^ t` for `0 < M`. -/
theorem one_sub_expectedDistinctCount_div {M : ℕ} (hM : 0 < M) (t : ℝ) :
    1 - expectedDistinctCount M t / (M : ℝ) = (1 - 1 / (M : ℝ)) ^ t := by
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [expectedDistinctCount, mul_div_cancel_left₀ _ hne]
  ring

/-- Geometric series form of `expectedDistinctCount`:
`∑ j ∈ range i, ((M - 1 : ℝ) / M) ^ j = expectedDistinctCount M i` for `0 < M`. -/
theorem sum_geom_eq_expectedDistinctCount {M : ℕ} (hM : 0 < M) (i : ℕ) :
    ∑ j ∈ range i, (((M : ℝ) - 1) / (M : ℝ)) ^ j = expectedDistinctCount M (i : ℝ) := by
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hr : ((M : ℝ) - 1) / (M : ℝ) = 1 - 1 / (M : ℝ) := by field_simp
  have hr_ne : 1 - 1 / (M : ℝ) ≠ 1 := by
    intro h; have : (1 : ℝ) / (M : ℝ) = 0 := by linarith
    exact one_div_ne_zero hne this
  rw [expectedDistinctCount_nat]
  simp_rw [hr]
  rw [geom_sum_eq hr_ne]
  field_simp
  ring

private lemma sum_card_image_fin (M i : ℕ) :
    (∑ s : Fin i → Fin M, ((univ.image s).card : ℝ)) =
      (M : ℝ) * ((M : ℝ) ^ i - ((M : ℝ) - 1) ^ i) := by
  have hcard : ∀ s : Fin i → Fin M,
      ((univ.image s).card : ℝ) = ∑ x : Fin M, if x ∈ univ.image s then (1 : ℝ) else 0 := by
    intro s; simp
  simp_rw [hcard]
  rw [sum_comm]
  have hper : ∀ x : Fin M,
      (∑ s : Fin i → Fin M, if x ∈ univ.image s then (1 : ℝ) else 0) =
        (M : ℝ) ^ i - ((M : ℝ) - 1) ^ i := by
    intro x
    have hpart : (∑ s : Fin i → Fin M, if x ∈ univ.image s then (1 : ℝ) else 0) +
        (∑ s : Fin i → Fin M, if x ∉ univ.image s then (1 : ℝ) else 0) = (M : ℝ) ^ i := by
      rw [← sum_add_distrib]
      have h1 : ∀ s : Fin i → Fin M,
          (if x ∈ univ.image s then (1 : ℝ) else 0) +
            (if x ∉ univ.image s then (1 : ℝ) else 0) = 1 := fun s ↦ by
        by_cases h : x ∈ univ.image s <;> simp [h]
      simp_rw [h1]
      simp
    have hmiss : (∑ s : Fin i → Fin M, if x ∉ univ.image s then (1 : ℝ) else 0) =
        ((M : ℝ) - 1) ^ i := by
      rcases M with _ | m
      · exact Fin.elim0 x
      · rw [sum_boole]
        have hcnt :
            (univ.filter fun s : Fin i → Fin (m + 1) ↦ x ∉ univ.image s).card = m ^ i := by
          let S : Finset (Fin (m + 1)) := univ.erase x
          have hScard : S.card = m := by simp [S]
          have hbij : (univ.filter fun s : Fin i → Fin (m + 1) ↦ x ∉ univ.image s).card =
              Fintype.card (Fin i → {y : Fin (m + 1) // y ∈ S}) := by
            rw [← card_univ]
            refine card_bij (fun s hs j ↦ ⟨s j, mem_erase.mpr ⟨fun h ↦
                (mem_filter.mp hs).2 (mem_image.mpr ⟨j, mem_univ _, h⟩), mem_univ _⟩⟩)
              (fun _ _ ↦ mem_univ _)
              (fun s₁ _ s₂ _ h ↦ funext fun j ↦ congrArg Subtype.val (congrFun h j))
              fun f _ ↦ ⟨fun j ↦ (f j).val, mem_filter.mpr ⟨mem_univ _, fun hx ↦ by
                rcases mem_image.mp hx with ⟨j, _, hj⟩
                exact (mem_erase.mp (f j).property).1 hj⟩, rfl⟩
          rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard]
        rw [hcnt]
        push_cast
        ring
    linarith
  simp_rw [hper]
  rw [sum_const, card_fin, nsmul_eq_mul]

/-- Exact Stirling first-moment identity: for `0 < M` and all `i : ℕ`,
`∑ k ∈ Finset.range (i + 1), uniformDistinctProb M i k * k = M * (1 - (1 - 1 / M) ^ i)`. -/
theorem sum_uniformDistinctProb_mul_eq_expectedDistinctCount {M : ℕ} (hM : 0 < M) (i : ℕ) :
    ∑ k ∈ range (i + 1), uniformDistinctProb M i k * (k : ℝ) =
      expectedDistinctCount M (i : ℝ) := by
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hfiber : (∑ s : Fin i → Fin M, ((univ.image s).card : ℝ)) =
      ∑ k ∈ range (i + 1),
        ((univ.filter fun s : Fin i → Fin M ↦ (univ.image s).card = k).card : ℝ) * (k : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun s : Fin i → Fin M ↦ (univ.image s).card)
      (fun s _ ↦ mem_range.mpr (_root_.Nat.lt_succ_of_le
        (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))))]
    refine sum_congr rfl fun k _ ↦ ?_
    calc ∑ x ∈ univ with (univ.image x).card = k, ((univ.image x).card : ℝ)
        = ∑ _x ∈ univ with (univ.image _x).card = k, (k : ℝ) :=
          sum_congr rfl fun s hs ↦ by rw [(mem_filter.mp hs).2]
      _ = ((univ.filter fun s : Fin i → Fin M ↦ (univ.image s).card = k).card : ℝ) * (k : ℝ) := by
          simp
  simp_rw [card_fun_card_image_eq, Fintype.card_fin] at hfiber
  have hsum := sum_card_image_fin M i
  rw [hfiber] at hsum
  simp only [uniformDistinctProb, div_mul_eq_mul_div, ← sum_div, hsum, expectedDistinctCount_nat]
  have hsub : ((M : ℝ) - 1) ^ i = (M : ℝ) ^ i * (1 - 1 / (M : ℝ)) ^ i := by
    rw [← mul_pow]; congr 1; field_simp
  rw [hsub]
  field_simp

/-- Variance upper bound on the number of unvisited elements `M - K_i`: since empty-bin indicators
are negatively correlated, `Var(M - K_i) ≤ E[M - K_i] = M * (1 - 1 / M) ^ i`. -/
theorem sum_uniformDistinctProb_empty_variance_le {M : ℕ} (hM : 0 < M) (i : ℕ) :
    ∑ k ∈ range (i + 1),
        uniformDistinctProb M i k *
          (((M : ℝ) - (k : ℝ)) - (M : ℝ) * (1 - 1 / (M : ℝ)) ^ i) ^ 2 ≤
      (M : ℝ) * (1 - 1 / (M : ℝ)) ^ i := by
  have hne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMi_pos : (0 : ℝ) < (M : ℝ) ^ i := by positivity
  set q : ℝ := 1 - 1 / (M : ℝ)
  let Z (x : Fin M) (s : Fin i → Fin M) : ℝ := if x ∉ univ.image s then 1 else 0
  have hempty : ∀ s : Fin i → Fin M,
      ((M : ℝ) - ((univ.image s).card : ℝ)) = ∑ x : Fin M, Z x s := by
    intro s
    have h1 : (∑ x : Fin M, Z x s) + ((univ.image s).card : ℝ) = (M : ℝ) := by
      have hc : ((univ.image s).card : ℝ) =
          ∑ x : Fin M, if x ∈ univ.image s then (1 : ℝ) else 0 := by simp
      rw [hc, ← sum_add_distrib]
      have h1x : ∀ x : Fin M, Z x s + (if x ∈ univ.image s then (1 : ℝ) else 0) = 1 := fun x ↦ by
        dsimp only [Z]; split_ifs <;> norm_num
      simp_rw [h1x]
      simp
    linarith
  have hEZ : ∀ x : Fin M, (∑ s : Fin i → Fin M, Z x s) / (M : ℝ) ^ i = q ^ i := by
    intro x
    rcases M with _ | m
    · omega
    · have hcnt : (univ.filter fun s : Fin i → Fin (m + 1) ↦ x ∉ univ.image s).card = m ^ i := by
        let S : Finset (Fin (m + 1)) := univ.erase x
        have hbij : (univ.filter fun s : Fin i → Fin (m + 1) ↦ x ∉ univ.image s).card =
            Fintype.card (Fin i → {y : Fin (m + 1) // y ∈ S}) := by
          rw [← card_univ]
          refine card_bij (fun s hs j ↦ ⟨s j, mem_erase.mpr ⟨fun h ↦
              (mem_filter.mp hs).2 (mem_image.mpr ⟨j, mem_univ _, h⟩), mem_univ _⟩⟩)
            (fun _ _ ↦ mem_univ _)
            (fun s₁ _ s₂ _ h ↦ funext fun j ↦ congrArg Subtype.val (congrFun h j))
            fun f _ ↦ ⟨fun j ↦ (f j).val, mem_filter.mpr ⟨mem_univ _, fun hx ↦ by
              rcases mem_image.mp hx with ⟨j, _, hj⟩
              exact (mem_erase.mp (f j).property).1 hj⟩, rfl⟩
        rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        simp [S]
      have hsumZ : (∑ s : Fin i → Fin (m + 1), Z x s) = (m : ℝ) ^ i := by
        simp only [Z]
        rw [sum_boole, hcnt, Nat.cast_pow]
      rw [hsumZ, ← div_pow]
      congr 1
      simp only [q]
      field_simp
      push_cast
      ring
  have hEZZ : ∀ x y : Fin M, x ≠ y →
      (∑ s : Fin i → Fin M, Z x s * Z y s) / (M : ℝ) ^ i ≤ q ^ (2 * i) := by
    intro x y hxy
    have hM2 : 2 ≤ M := by
      have : Fintype.card (Fin M) ≥ 2 :=
        Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
      simpa using this
    let S : Finset (Fin M) := (univ.erase x).erase y
    have hScard : S.card = M - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_fin]
      omega
    have hcnt : (univ.filter fun s : Fin i → Fin M ↦
        x ∉ univ.image s ∧ y ∉ univ.image s).card = (M - 2) ^ i := by
      have hbij : (univ.filter fun s : Fin i → Fin M ↦
          x ∉ univ.image s ∧ y ∉ univ.image s).card =
          Fintype.card (Fin i → {z : Fin M // z ∈ S}) := by
        rw [← card_univ]
        refine card_bij (fun s hs j ↦ ⟨s j, mem_erase.mpr
            ⟨fun hy ↦ (mem_filter.mp hs).2.2 (mem_image.mpr ⟨j, mem_univ _, hy⟩),
             mem_erase.mpr ⟨fun hx ↦ (mem_filter.mp hs).2.1 (mem_image.mpr ⟨j, mem_univ _, hx⟩),
               mem_univ _⟩⟩⟩)
          (fun _ _ ↦ mem_univ _)
          (fun s₁ _ s₂ _ h ↦ funext fun j ↦ congrArg Subtype.val (congrFun h j))
          fun f _ ↦ ⟨fun j ↦ (f j).val, mem_filter.mpr ⟨mem_univ _, ⟨fun hx ↦ by
            rcases mem_image.mp hx with ⟨j, _, hj⟩
            exact (mem_erase.mp (mem_of_mem_erase (f j).property)).1 hj, fun hy ↦ by
            rcases mem_image.mp hy with ⟨j, _, hj⟩
            exact (mem_erase.mp (f j).property).1 hj⟩⟩, rfl⟩
      rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hScard]
    have hprod : ∀ s : Fin i → Fin M,
        Z x s * Z y s = if x ∉ univ.image s ∧ y ∉ univ.image s then (1 : ℝ) else 0 := fun s ↦ by
      dsimp only [Z]
      by_cases hx : x ∈ univ.image s <;> by_cases hy : y ∈ univ.image s <;>
        simp only [hx, hy, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
          ↓reduceIte, mul_one, mul_zero]
    simp_rw [hprod]
    rw [sum_boole, hcnt, Nat.cast_pow, ← div_pow, pow_mul]
    refine pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((M - 2 : ℕ) : ℝ) / (M : ℝ)) ?_ i
    have hq_sq : q ^ 2 = ((M : ℝ) - 1) ^ 2 / (M : ℝ) ^ 2 := by
      simp only [q]; field_simp
    rw [hq_sq, Nat.cast_sub hM2, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Rewrite LHS as uniform average over `Fin i → Fin M`
  have hlhs : ∑ k ∈ range (i + 1),
        uniformDistinctProb M i k * (((M : ℝ) - (k : ℝ)) - (M : ℝ) * q ^ i) ^ 2 =
      (∑ s : Fin i → Fin M, (((M : ℝ) - ((univ.image s).card : ℝ)) - (M : ℝ) * q ^ i) ^ 2) /
        (M : ℝ) ^ i := by
    rw [← sum_fiberwise_of_maps_to (g := fun s : Fin i → Fin M ↦ (univ.image s).card)
      (fun s _ ↦ mem_range.mpr (_root_.Nat.lt_succ_of_le
        (card_image_le.trans (by rw [card_univ, Fintype.card_fin])))),
      sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    have hcongr :
        (∑ s ∈ (univ : Finset (Fin i → Fin M)).filter (fun s ↦ (univ.image s).card = k),
            (((M : ℝ) - ((univ.image s).card : ℝ)) - (M : ℝ) * q ^ i) ^ 2) =
          ((univ.filter fun s : Fin i → Fin M ↦ (univ.image s).card = k).card : ℝ) *
            (((M : ℝ) - (k : ℝ)) - (M : ℝ) * q ^ i) ^ 2 := by
      calc (∑ s ∈ (univ : Finset (Fin i → Fin M)).filter (fun s ↦ (univ.image s).card = k),
              (((M : ℝ) - ((univ.image s).card : ℝ)) - (M : ℝ) * q ^ i) ^ 2)
          = ∑ _s ∈ (univ : Finset (Fin i → Fin M)).filter (fun s ↦ (univ.image s).card = k),
              (((M : ℝ) - (k : ℝ)) - (M : ℝ) * q ^ i) ^ 2 :=
            sum_congr rfl fun s hs ↦ by rw [(mem_filter.mp hs).2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    rw [hcongr, card_fun_card_image_eq (α := Fin M) i k, Fintype.card_fin, uniformDistinctProb,
      mul_div_right_comm]
  rw [hlhs]
  have hcent : ∀ s : Fin i → Fin M,
      (((M : ℝ) - ((univ.image s).card : ℝ)) - (M : ℝ) * q ^ i) ^ 2 =
        (∑ x : Fin M, (Z x s - q ^ i)) ^ 2 := by
    intro s; rw [hempty s, sum_sub_distrib]; simp
  simp_rw [hcent, sq, sum_mul_sum]
  have hswap : (∑ s : Fin i → Fin M, ∑ x : Fin M, ∑ y : Fin M,
        (Z x s - q ^ i) * (Z y s - q ^ i)) =
      ∑ x : Fin M, ∑ y : Fin M, ∑ s : Fin i → Fin M, (Z x s - q ^ i) * (Z y s - q ^ i) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_comm
  rw [hswap, sum_div]
  calc ∑ x : Fin M, (∑ y : Fin M, ∑ s : Fin i → Fin M, (Z x s - q ^ i) * (Z y s - q ^ i)) /
          (M : ℝ) ^ i
      = ∑ x : Fin M, ∑ y : Fin M,
          (∑ s : Fin i → Fin M, (Z x s - q ^ i) * (Z y s - q ^ i)) / (M : ℝ) ^ i :=
        sum_congr rfl fun x _ ↦ by rw [sum_div]
    _ ≤ ∑ _x : Fin M, q ^ i := by
        refine sum_le_sum fun x _ ↦ ?_
        have hcov : ∀ y : Fin M,
            (∑ s : Fin i → Fin M, (Z x s - q ^ i) * (Z y s - q ^ i)) / (M : ℝ) ^ i =
              (∑ s : Fin i → Fin M, Z x s * Z y s) / (M : ℝ) ^ i - q ^ (2 * i) := by
          intro y
          have hexp : (∑ s : Fin i → Fin M, (Z x s - q ^ i) * (Z y s - q ^ i)) =
              (∑ s : Fin i → Fin M, Z x s * Z y s) - q ^ i * (∑ s : Fin i → Fin M, Z x s) -
                q ^ i * (∑ s : Fin i → Fin M, Z y s) + (M : ℝ) ^ i * (q ^ i * q ^ i) := by
            have : ∀ s, (Z x s - q ^ i) * (Z y s - q ^ i) =
                Z x s * Z y s - q ^ i * Z x s - q ^ i * Z y s + q ^ i * q ^ i := fun _ ↦ by ring
            simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
            ring
          have hx := hEZ x; have hy := hEZ y
          rw [hexp, sub_add, sub_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc, hx, hy,
            mul_div_cancel_left₀ _ hMi_pos.ne', two_mul, pow_add]
          ring
        simp_rw [hcov]
        calc ∑ y : Fin M, ((∑ s : Fin i → Fin M, Z x s * Z y s) / (M : ℝ) ^ i - q ^ (2 * i))
            ≤ ∑ y : Fin M, if y = x then q ^ i else 0 := by
              refine sum_le_sum fun y _ ↦ ?_
              by_cases hyx : y = x
              · subst hyx
                have hzz : ∀ s, Z y s * Z y s = Z y s := fun s ↦ by
                  dsimp only [Z]; by_cases h : y ∉ univ.image s
                  · rw [ite_eq_left h, mul_one]
                  · rw [ite_eq_right h, mul_zero]
                rw [ite_eq_left rfl, sum_congr rfl fun s _ ↦ hzz s, hEZ y]
                have hq2 : 0 ≤ q ^ (2 * i) := by
                  rw [two_mul, pow_add]; nlinarith [sq_nonneg (q ^ i)]
                linarith
              · rw [ite_eq_right hyx]
                linarith [hEZZ x y (Ne.symm hyx)]
          _ = q ^ i := Fintype.sum_ite_eq' x fun _ ↦ q ^ i
    _ = (M : ℝ) * q ^ i := by rw [sum_const, card_fin, nsmul_eq_mul]

/-- Exact closed form of the shifted-reciprocal empty-cell expectation: for `0 < M` and all `i : ℕ`,
`∑_{j=0}^i (1 - j / M) * (M / (M - j + 1)) * H_M(i, j) =
  1 - (1 + 1 / M) ^ i / (M + 1) + (M! / M^i) * S(i, M + 1)`. -/
theorem sum_uniformDistinctProb_empty_div_succ {M : ℕ} (hM : 0 < M) (i : ℕ) :
    ∑ j ∈ range (i + 1),
        (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
          uniformDistinctProb M i j =
      1 - (1 + 1 / (M : ℝ)) ^ i / ((M : ℝ) + 1) +
        (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i (M + 1) : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM1_ne : (M : ℝ) + 1 ≠ 0 := by positivity
  have hMi_ne : (M : ℝ) ^ i ≠ 0 := pow_ne_zero i hM_ne
  have hdesc_id : ∀ j ≤ M,
      ((M : ℝ) - (j : ℝ)) / ((M : ℝ) - (j : ℝ) + 1) * (M.descFactorial j : ℝ) =
        (M.descFactorial j : ℝ) - ((M + 1).descFactorial j : ℝ) / ((M : ℝ) + 1) := by
    intro j hj
    have hnat : (M + 1) * M.descFactorial j = (M + 1 - j) * (M + 1).descFactorial j := by
      rw [← _root_.Nat.descFactorial_succ (M + 1) j, _root_.Nat.succ_descFactorial_succ]
    have hreal : ((M : ℝ) + 1) * (M.descFactorial j : ℝ) =
        ((M : ℝ) - (j : ℝ) + 1) * ((M + 1).descFactorial j : ℝ) := by
      have hcast : (((M + 1 - j : ℕ) : ℝ)) = (M : ℝ) - (j : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hr := congrArg (fun x : ℕ ↦ (x : ℝ)) hnat
      simpa [hcast, add_comm] using hr
    have hden_ne : (M : ℝ) - (j : ℝ) + 1 ≠ 0 := by
      have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
      linarith
    field_simp
    linarith
  have hterm : ∀ j ∈ range (i + 1),
      (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
          uniformDistinctProb M i j =
        uniformDistinctProb M i j -
          uniformDistinctProb (M + 1) i j * (((M : ℝ) + 1) / (M : ℝ)) ^ i / ((M : ℝ) + 1) +
          if j = M + 1 then
            (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i (M + 1) : ℝ)
          else 0 := by
    intro j _
    by_cases hj : j ≤ M
    · have hj_ne : j ≠ M + 1 := by omega
      have hcoef : (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) =
          ((M : ℝ) - (j : ℝ)) / ((M : ℝ) - (j : ℝ) + 1) := by
        have hden : (M : ℝ) - (j : ℝ) + 1 ≠ 0 := by
          have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
          linarith
        field_simp
      rw [ite_eq_right hj_ne, add_zero, hcoef]
      simp only [uniformDistinctProb, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hid := hdesc_id j hj
      have hpow : (((M : ℝ) + 1) / (M : ℝ)) ^ i = ((M : ℝ) + 1) ^ i / (M : ℝ) ^ i :=
        div_pow _ _ _
      rw [hpow, ← mul_div_assoc, ← mul_assoc, hid]
      field_simp
    · by_cases hjeq : j = M + 1
      · subst hjeq
        rw [uniformDistinctProb_eq_zero_of_card_lt (_root_.Nat.lt_succ_self M), mul_zero, zero_sub,
          ite_eq_left rfl, uniformDistinctProb_self (M + 1) i, _root_.Nat.factorial_succ]
        have hpow : (((M : ℝ) + 1) / (M : ℝ)) ^ i = ((M : ℝ) + 1) ^ i / (M : ℝ) ^ i :=
          div_pow _ _ _
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hpow]
        field_simp
        ring
      · rw [ite_eq_right hjeq, add_zero,
          uniformDistinctProb_eq_zero_of_card_lt (by omega : M < j),
          uniformDistinctProb_eq_zero_of_card_lt (by omega : M + 1 < j)]
        ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_uniformDistinctProb hM i]
  have hmid : ∑ j ∈ range (i + 1),
        uniformDistinctProb (M + 1) i j * (((M : ℝ) + 1) / (M : ℝ)) ^ i / ((M : ℝ) + 1) =
      (1 + 1 / (M : ℝ)) ^ i / ((M : ℝ) + 1) := by
    simp only [← sum_div, ← sum_mul, sum_uniformDistinctProb (_root_.Nat.succ_pos M) i, one_mul]
    congr 2; field_simp
  have hlast : (∑ j ∈ range (i + 1),
        if j = M + 1 then
          (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i (M + 1) : ℝ)
        else 0) =
      (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i (M + 1) : ℝ) := by
    by_cases hi : M + 1 ≤ i
    · rw [sum_ite_eq' _ _ (fun _ ↦ _), ite_eq_left (mem_range.mpr (by omega))]
    · rw [sum_ite_eq' _ _ (fun _ ↦ _), ite_eq_right (by rw [mem_range]; omega),
        _root_.Nat.stirlingSecond_eq_zero_of_lt (by omega : i < M + 1)]
      simp
  rw [hmid, hlast]

/-- For `i ≤ M`, the Stirling boundary term vanishes and the shifted-reciprocal moment equals
`1 - (1 + 1 / M) ^ i / (M + 1)`. -/
theorem sum_uniformDistinctProb_empty_div_succ_of_le {M i : ℕ} (hM : 0 < M) (hi : i ≤ M) :
    ∑ j ∈ range (i + 1),
        (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
          uniformDistinctProb M i j =
      1 - (1 + 1 / (M : ℝ)) ^ i / ((M : ℝ) + 1) := by
  rw [sum_uniformDistinctProb_empty_div_succ hM,
    _root_.Nat.stirlingSecond_eq_zero_of_lt (_root_.Nat.lt_succ_of_le hi)]
  simp

/-- Chebyshev lower bound on the shifted-reciprocal empty-cell expectation: for `0 < M`,
`∑_{j=0}^i (1 - j/M) * (M/(M - j + 1)) * H_M(i, j) ≥ 1 - 6 / (M * (1 - 1 / M) ^ i)`. -/
theorem one_sub_six_div_le_sum_uniformDistinctProb_empty_div_succ {M : ℕ} (hM : 1 < M) (i : ℕ) :
    1 - 6 / ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ i) ≤
      ∑ j ∈ range (i + 1),
        (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
          uniformDistinctProb M i j := by
  have hM0 : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  set μ : ℝ := (M : ℝ) * (1 - 1 / (M : ℝ)) ^ i
  have hq_pos : 0 < 1 - 1 / (M : ℝ) := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [sub_pos, div_lt_one (by positivity)]; exact this
  have hμ_pos : 0 < μ := mul_pos (by positivity) (pow_pos hq_pos i)
  have hdiff : 1 - (∑ j ∈ range (i + 1),
        (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
          uniformDistinctProb M i j) =
      ∑ j ∈ range (i + 1),
        uniformDistinctProb M i j * (1 / ((M : ℝ) - (j : ℝ) + 1)) := by
    have hsum1 := (sum_uniformDistinctProb hM0 i).symm
    calc 1 - (∑ j ∈ range (i + 1),
          (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
            uniformDistinctProb M i j)
        = (∑ j ∈ range (i + 1), uniformDistinctProb M i j) -
            ∑ j ∈ range (i + 1),
              (1 - (j : ℝ) / (M : ℝ)) * ((M : ℝ) / ((M : ℝ) - (j : ℝ) + 1)) *
                uniformDistinctProb M i j := by rw [← hsum1]
      _ = ∑ j ∈ range (i + 1),
            uniformDistinctProb M i j * (1 / ((M : ℝ) - (j : ℝ) + 1)) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ≤ M
          · have hden : (M : ℝ) - (j : ℝ) + 1 ≠ 0 := by
              have hjm : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
              linarith
            field_simp
            ring
          · rw [uniformDistinctProb_eq_zero_of_card_lt (by omega : M < j)]; ring
  suffices h : ∑ j ∈ range (i + 1),
      uniformDistinctProb M i j * (1 / ((M : ℝ) - (j : ℝ) + 1)) ≤ 6 / μ by linarith
  have hpt : ∀ j ∈ range (i + 1),
      uniformDistinctProb M i j * (1 / ((M : ℝ) - (j : ℝ) + 1)) ≤
        uniformDistinctProb M i j *
          ((((M : ℝ) - (j : ℝ) - μ) ^ 2) / (μ / 2) ^ 2 + 2 / μ) := by
    intro j _
    by_cases hj : j ≤ M
    · refine mul_le_mul_of_nonneg_left ?_ (uniformDistinctProb_nonneg M i j)
      set x : ℝ := (M : ℝ) - (j : ℝ)
      have hx0 : 0 ≤ x := by
        have hjm : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
        linarith
      by_cases hx : x ≤ μ / 2
      · have h1 : 1 / (x + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        have h2 : (1 : ℝ) ≤ (x - μ) ^ 2 / (μ / 2) ^ 2 := by
          rw [one_le_div (by positivity)]
          nlinarith
        have h3 : 0 ≤ 2 / μ := by positivity
        linarith
      · push Not at hx
        have h1 : 1 / (x + 1) ≤ 2 / μ := by
          rw [div_le_div_iff₀ (by linarith) hμ_pos]; linarith
        have h2 : 0 ≤ (x - μ) ^ 2 / (μ / 2) ^ 2 := by positivity
        linarith
    · rw [uniformDistinctProb_eq_zero_of_card_lt (by omega : M < j)]; simp
  calc ∑ j ∈ range (i + 1), uniformDistinctProb M i j * (1 / ((M : ℝ) - (j : ℝ) + 1))
      ≤ ∑ j ∈ range (i + 1), uniformDistinctProb M i j *
          ((((M : ℝ) - (j : ℝ) - μ) ^ 2) / (μ / 2) ^ 2 + 2 / μ) := sum_le_sum hpt
    _ = (∑ j ∈ range (i + 1), uniformDistinctProb M i j * ((M : ℝ) - (j : ℝ) - μ) ^ 2) /
          (μ / 2) ^ 2 +
        (∑ j ∈ range (i + 1), uniformDistinctProb M i j) * (2 / μ) := by
        simp_rw [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul]
    _ ≤ μ / (μ / 2) ^ 2 + 1 * (2 / μ) := by
        rw [sum_uniformDistinctProb hM0 i]
        exact add_le_add_left (div_le_div_of_nonneg_right
          (sum_uniformDistinctProb_empty_variance_le hM0 i) (by positivity)) _
    _ = 6 / μ := by field_simp; ring

/-! ### Exact Partial and Full Coupon Collector Theorems -/

/-- Exact occupation-time identity: for `r < M`, the expected total number of steps spent with
exactly `r` distinct elements observed is `∑' i : ℕ, uniformDistinctProb M i r = M / (M - r)`. -/
theorem hasSum_uniformDistinctProb_iter {M r : ℕ} (hr : r < M) :
    HasSum (fun i : ℕ ↦ uniformDistinctProb M i r) ((M : ℝ) / ((M : ℝ) - (r : ℝ))) := by
  have hM0 : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  -- First prove `HasSum (fun i ↦ S(i, r) / M^i) (M / (M.descFactorial r * (M - r)))`
  suffices hS : HasSum (fun i : ℕ ↦ (_root_.Nat.stirlingSecond i r : ℝ) / (M : ℝ) ^ i)
      ((M : ℝ) / ((M.descFactorial r : ℝ) * ((M : ℝ) - (r : ℝ)))) by
    have hdesc_ne : (M.descFactorial r : ℝ) ≠ 0 := by
      exact_mod_cast (_root_.Nat.descFactorial_pos.mpr hr.le).ne'
    have hmul := hS.mul_left (M.descFactorial r : ℝ)
    have hfn : (fun i : ℕ ↦ (M.descFactorial r : ℝ) *
        ((_root_.Nat.stirlingSecond i r : ℝ) / (M : ℝ) ^ i)) =
        fun i : ℕ ↦ uniformDistinctProb M i r := by
      ext i; simp [uniformDistinctProb, mul_div_assoc]
    have hval : (M.descFactorial r : ℝ) *
        ((M : ℝ) / ((M.descFactorial r : ℝ) * ((M : ℝ) - (r : ℝ)))) =
        (M : ℝ) / ((M : ℝ) - (r : ℝ)) := by
      have hsub : (M : ℝ) - (r : ℝ) ≠ 0 := by
        have hrm : (r : ℝ) < (M : ℝ) := by exact_mod_cast hr
        linarith
      field_simp
    rwa [hfn, hval] at hmul
  induction r with
  | zero =>
    simp only [_root_.Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, sub_zero,
      div_self hM_pos.ne']
    have h0 : ((_root_.Nat.stirlingSecond 0 0 : ℝ) / (M : ℝ) ^ (0 : ℕ)) = 1 := by simp
    rw [← h0]
    refine hasSum_single (0 : ℕ) fun i hi ↦ ?_
    rcases _root_.Nat.exists_eq_succ_of_ne_zero hi with ⟨j, rfl⟩
    simp [_root_.Nat.stirlingSecond_succ_zero]
  | succ s ih =>
    have hs : s < M := by omega
    have hprev := ih hs
    let a : ℕ → ℝ := fun i ↦ (_root_.Nat.stirlingSecond i (s + 1) : ℝ) / (M : ℝ) ^ i
    let b : ℕ → ℝ := fun i ↦ (_root_.Nat.stirlingSecond i s : ℝ) / (M : ℝ) ^ i
    let A : ℕ → ℝ := fun T ↦ ∑ i ∈ range T, a i
    let B : ℕ → ℝ := fun T ↦ ∑ i ∈ range T, b i
    have hrec : ∀ T : ℕ,
        A (T + 1) = (((s + 1 : ℕ) : ℝ) / (M : ℝ)) * A T + (1 / (M : ℝ)) * B T := by
      intro T
      rw [show A (T + 1) = a 0 + ∑ i ∈ range T, a (i + 1) from
        (sum_range_succ' a T).trans (add_comm _ _)]
      have ha0 : a 0 = 0 := by simp [a, _root_.Nat.stirlingSecond_zero_succ]
      rw [ha0, zero_add]
      have hstep : ∀ i : ℕ,
          a (i + 1) = (((s + 1 : ℕ) : ℝ) / (M : ℝ)) * a i + (1 / (M : ℝ)) * b i := by
        intro i
        simp only [a, b, _root_.Nat.stirlingSecond_succ_succ, pow_succ, Nat.cast_add,
          Nat.cast_mul]
        field_simp
      simp_rw [hstep, sum_add_distrib, ← mul_sum]
      rfl
    have hmono : Monotone A := fun T₁ T₂ hle ↦
      sum_le_sum_of_subset_of_nonneg (range_mono hle) fun i _ _ ↦
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_pos.le i)
    set Lprev : ℝ := (M : ℝ) / ((M.descFactorial s : ℝ) * ((M : ℝ) - (s : ℝ)))
    have hB_le : ∀ T : ℕ, B T ≤ Lprev := fun T ↦
      (hprev.summable.sum_le_tsum (range T) fun i _ ↦
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_pos.le i)).trans_eq hprev.tsum_eq
    have hgap_pos : (0 : ℝ) < (M : ℝ) - ((s + 1 : ℕ) : ℝ) := by
      have hsm : ((s + 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hr
      linarith
    have hbdd : BddAbove (Set.range A) := by
      refine ⟨Lprev / ((M : ℝ) - ((s + 1 : ℕ) : ℝ)), ?_⟩
      rintro _ ⟨T, rfl⟩
      have hle : A T ≤ A (T + 1) := hmono (_root_.Nat.le_succ T)
      have hr' := hrec T
      have hbt := hB_le T
      have h1 : (1 - ((s + 1 : ℕ) : ℝ) / (M : ℝ)) * A T ≤ (1 / (M : ℝ)) * Lprev := by
        have : (1 / (M : ℝ)) * B T ≤ (1 / (M : ℝ)) * Lprev :=
          mul_le_mul_of_nonneg_left hbt (by positivity)
        linarith
      have h2 : (((M : ℝ) - ((s + 1 : ℕ) : ℝ)) / (M : ℝ)) * A T ≤ Lprev / (M : ℝ) := by
        have : 1 - ((s + 1 : ℕ) : ℝ) / (M : ℝ) =
            ((M : ℝ) - ((s + 1 : ℕ) : ℝ)) / (M : ℝ) := by field_simp
        rwa [this, one_div_mul_eq_div] at h1
      rw [le_div_iff₀ hgap_pos]
      have h3 := mul_le_mul_of_nonneg_left h2 hM_pos.le
      have hcancel1 : (M : ℝ) * ((((M : ℝ) - ((s + 1 : ℕ) : ℝ)) / (M : ℝ)) * A T) =
          A T * ((M : ℝ) - ((s + 1 : ℕ) : ℝ)) := by field_simp
      have hcancel2 : (M : ℝ) * (Lprev / (M : ℝ)) = Lprev := mul_div_cancel₀ _ hM_pos.ne'
      linarith
    have hA_lim : Tendsto A atTop (𝓝 (⨆ T, A T)) := tendsto_atTop_ciSup hmono hbdd
    have hA_succ : Tendsto (fun T ↦ A (T + 1)) atTop (𝓝 (⨆ T, A T)) :=
      hA_lim.comp (tendsto_add_atTop_nat 1)
    have hB_lim : Tendsto B atTop (𝓝 Lprev) := hprev.tendsto_sum_nat
    have hrhs_lim : Tendsto (fun T ↦ (((s + 1 : ℕ) : ℝ) / (M : ℝ)) * A T + (1 / (M : ℝ)) * B T)
        atTop (𝓝 ((((s + 1 : ℕ) : ℝ) / (M : ℝ)) * (⨆ T, A T) + (1 / (M : ℝ)) * Lprev)) :=
      (hA_lim.const_mul _).add (hB_lim.const_mul _)
    have heq_lim : (⨆ T, A T) =
        (((s + 1 : ℕ) : ℝ) / (M : ℝ)) * (⨆ T, A T) + (1 / (M : ℝ)) * Lprev :=
      tendsto_nhds_unique hA_succ ((funext hrec) ▸ hrhs_lim)
    have hval : (⨆ T, A T) =
        (M : ℝ) / ((M.descFactorial (s + 1) : ℝ) * ((M : ℝ) - ((s + 1 : ℕ) : ℝ))) := by
      have hsolve : ((M : ℝ) - ((s + 1 : ℕ) : ℝ)) * (⨆ T, A T) = Lprev := by
        have := congrArg ((M : ℝ) * ·) heq_lim
        have h1 : (M : ℝ) * ((((s + 1 : ℕ) : ℝ) / (M : ℝ)) * (⨆ T, A T) + (1 / (M : ℝ)) * Lprev) =
            ((s + 1 : ℕ) : ℝ) * (⨆ T, A T) + Lprev := by field_simp
        linarith
      have hdesc_succ : (M.descFactorial (s + 1) : ℝ) =
          ((M : ℝ) - (s : ℝ)) * (M.descFactorial s : ℝ) := by
        rw [_root_.Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hs.le]
      have hds_ne : (M.descFactorial s : ℝ) ≠ 0 := by
        exact_mod_cast (_root_.Nat.descFactorial_pos.mpr hs.le).ne'
      have hms_ne : (M : ℝ) - (s : ℝ) ≠ 0 := by
        have hsm : (s : ℝ) < (M : ℝ) := by exact_mod_cast hs
        linarith
      rw [eq_div_iff (mul_ne_zero (by rw [hdesc_succ]; exact mul_ne_zero hms_ne hds_ne)
        hgap_pos.ne')]
      have : (⨆ T, A T) * ((M.descFactorial (s + 1) : ℝ) * ((M : ℝ) - ((s + 1 : ℕ) : ℝ))) =
          (((M : ℝ) - ((s + 1 : ℕ) : ℝ)) * (⨆ T, A T)) *
            ((M.descFactorial s : ℝ) * ((M : ℝ) - (s : ℝ))) := by
        rw [hdesc_succ]; ring
      rw [this, hsolve]
      simp only [Lprev]
      field_simp
    rw [← hval]
    exact (hasSum_iff_tendsto_nat_of_nonneg
      (fun i ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_pos.le i)) _).mpr hA_lim

/-- **Partial Coupon Collector Theorem**: for `0 < M` and `r ≤ M`, the expected number of uniform
draws needed to observe at least `r` distinct elements is
`∑' i : ℕ, (1 - ∑ j ∈ Finset.Icc r i, H_M(i, j)) = M * (H_M - H_{M - r})`. -/
theorem hasSum_partialCouponCollector_tail {M r : ℕ} (hM : 0 < M) (hr : r ≤ M) :
    HasSum (fun i : ℕ ↦ 1 - ∑ j ∈ Icc r i, uniformDistinctProb M i j)
      (partialCouponCollectorTime M r) := by
  have htail : ∀ i : ℕ,
      1 - ∑ j ∈ Icc r i, uniformDistinctProb M i j =
        ∑ j ∈ range r, uniformDistinctProb M i j := by
    intro i
    rw [← sum_uniformDistinctProb hM i]
    by_cases hri : r ≤ i
    · have hsplit : range (i + 1) = range r ∪ Icc r i := by
        ext j; simp only [mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (range r) (Icc r i) := by
        rw [disjoint_left]; intro j h1 h2
        simp only [mem_range, mem_Icc] at h1 h2; omega
      rw [hsplit, sum_union hdisj, add_sub_cancel_right]
    · have hempty : Icc r i = ∅ := Icc_eq_empty (by omega)
      rw [hempty, sum_empty, sub_zero]
      refine sum_subset (range_mono (by omega)) fun j _ hj ↦ ?_
      have hlt : i < j := by rw [mem_range] at hj; omega
      exact uniformDistinctProb_eq_zero_of_iter_lt hlt
  simp_rw [htail]
  have hsum : HasSum (fun i : ℕ ↦ ∑ j ∈ range r, uniformDistinctProb M i j)
      (∑ j ∈ range r, (M : ℝ) / ((M : ℝ) - (j : ℝ))) :=
    hasSum_sum fun j hj ↦ hasSum_uniformDistinctProb_iter (lt_of_lt_of_le (mem_range.mp hj) hr)
  convert hsum using 1
  rw [partialCouponCollectorTime]
  have hharm : ∀ q ≤ M, ((harmonic M : ℝ) - (harmonic (M - q) : ℝ)) =
      ∑ j ∈ range q, 1 / ((M : ℝ) - (j : ℝ)) := by
    intro q hq
    induction q with
    | zero => simp
    | succ s ih =>
      have hs : s < M := by omega
      have hsub : M - s = (M - (s + 1)) + 1 := by omega
      have hh : (harmonic (M - s) : ℝ) =
          (harmonic (M - (s + 1)) : ℝ) + (((M - s : ℕ) : ℝ))⁻¹ := by
        rw [hsub, harmonic_succ]; push_cast [← hsub]; rfl
      have hcast : ((M - s : ℕ) : ℝ) = (M : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
      rw [sum_range_succ, ← ih hs.le, hh, hcast, one_div]
      ring
  rw [hharm r hr, mul_sum]
  refine sum_congr rfl fun j _ ↦ by ring

/-- **Full Coupon Collector Theorem**: for `0 < M`, the expected number of uniform draws required
to collect all `M` elements equals `M * harmonic M`:
`∑' i : ℕ, (1 - (M! / M^i) * Nat.stirlingSecond i M) = M * harmonic M`. -/
theorem hasSum_couponCollector_tail {M : ℕ} (hM : 0 < M) :
    HasSum (fun i : ℕ ↦ 1 - (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i M : ℝ))
      (couponCollectorTime M) := by
  have h := hasSum_partialCouponCollector_tail hM le_rfl
  have hval : partialCouponCollectorTime M M = couponCollectorTime M := by
    simp [partialCouponCollectorTime, couponCollectorTime]
  rw [hval] at h
  refine h.congr_fun fun i ↦ ?_
  congr 1
  by_cases hMi : M ≤ i
  · rw [← uniformDistinctProb_self M i]
    refine (sum_eq_single M (fun j _ hjne ↦ ?_) fun hnot ↦
      absurd (mem_Icc.mpr ⟨le_rfl, hMi⟩) hnot).symm
    have hgt : M < j := by
      have := (mem_Icc.mp ‹j ∈ Icc M i›).1; omega
    exact uniformDistinctProb_eq_zero_of_card_lt hgt
  · rw [Icc_eq_empty hMi, sum_empty,
      _root_.Nat.stirlingSecond_eq_zero_of_lt (by omega : i < M)]
    simp

/-- `tsum` form of the full coupon collector theorem. -/
theorem tsum_couponCollector_tail {M : ℕ} (hM : 0 < M) :
    (∑' i : ℕ, (1 - (M.factorial : ℝ) / (M : ℝ) ^ i * (_root_.Nat.stirlingSecond i M : ℝ))) =
      couponCollectorTime M :=
  (hasSum_couponCollector_tail hM).tsum_eq

/-- `tsum` form of the partial coupon collector theorem. -/
theorem tsum_partialCouponCollector_tail {M r : ℕ} (hM : 0 < M) (hr : r ≤ M) :
    (∑' i : ℕ, (1 - ∑ j ∈ Icc r i, uniformDistinctProb M i j)) =
      partialCouponCollectorTime M r :=
  (hasSum_partialCouponCollector_tail hM hr).tsum_eq

@[simp]
theorem partialCouponCollectorTime_self (M : ℕ) :
    partialCouponCollectorTime M M = couponCollectorTime M := by
  simp [partialCouponCollectorTime, couponCollectorTime]

/-! ### Harmonic and Coupon-Collector Asymptotics -/

/-- Sandwich inequality for partial coupon collection: for `r < M`,
`r ≤ partialCouponCollectorTime M r ≤ r * M / (M - r)`. -/
theorem partialCouponCollectorTime_bounds {M r : ℕ} (hr : r < M) :
    (r : ℝ) ≤ partialCouponCollectorTime M r ∧
      partialCouponCollectorTime M r ≤ (r : ℝ) * (M : ℝ) / ((M : ℝ) - (r : ℝ)) := by
  have hM0 : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hsub_pos : (0 : ℝ) < (M : ℝ) - (r : ℝ) := by
    have hrm : (r : ℝ) < (M : ℝ) := by exact_mod_cast hr
    linarith
  have hsum : ∀ q ≤ M, partialCouponCollectorTime M q =
      ∑ j ∈ range q, (M : ℝ) / ((M : ℝ) - (j : ℝ)) := by
    intro q hq
    rw [partialCouponCollectorTime]
    induction q with
    | zero => simp
    | succ s ih =>
      have hs : s < M := by omega
      have hsub : M - s = (M - (s + 1)) + 1 := by omega
      have hh : (harmonic (M - s) : ℝ) =
          (harmonic (M - (s + 1)) : ℝ) + ((M : ℝ) - (s : ℝ))⁻¹ := by
        rw [hsub, harmonic_succ]; push_cast [← hsub]
        rw [Nat.cast_sub hs.le]
      have hprev := ih hs.le
      rw [sum_range_succ, ← hprev, hh]
      ring
  rw [hsum r hr.le]
  constructor
  · calc (r : ℝ) = ∑ _j ∈ range r, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ range r, (M : ℝ) / ((M : ℝ) - (j : ℝ)) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hjl : (j : ℝ) < (r : ℝ) := by exact_mod_cast mem_range.mp hj
          rw [one_le_div (by linarith)]
          linarith
  · calc ∑ j ∈ range r, (M : ℝ) / ((M : ℝ) - (j : ℝ))
        ≤ ∑ _j ∈ range r, (M : ℝ) / ((M : ℝ) - (r : ℝ)) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hjl : (j : ℝ) < (r : ℝ) := by exact_mod_cast mem_range.mp hj
          exact div_le_div_of_nonneg_left hM_pos.le hsub_pos (by linarith)
      _ = (r : ℝ) * (M : ℝ) / ((M : ℝ) - (r : ℝ)) := by simp [mul_div_assoc]

/-- For fixed `k : ℕ`, `lim_{M → ∞} M * (H_M - H_{M - k}) = k`. -/
theorem tendsto_partialCouponCollectorTime_const (k : ℕ) :
    Tendsto (fun M : ℕ ↦ partialCouponCollectorTime M k) atTop (𝓝 (k : ℝ)) := by
  have hup : Tendsto (fun M : ℕ ↦ (k : ℝ) * (M : ℝ) / ((M : ℝ) - (k : ℝ))) atTop (𝓝 (k : ℝ)) := by
    have hratio : Tendsto (fun M : ℕ ↦ 1 / (1 - (k : ℝ) / (M : ℝ))) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
    simp only [sub_zero, div_one] at hratio
    have hmul := (tendsto_const_nhds (x := (k : ℝ))).mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop k] with M hM
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hsub : (M : ℝ) - (k : ℝ) ≠ 0 := by
      have hkm : (k : ℝ) < (M : ℝ) := by exact_mod_cast hM
      linarith
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop k] with M hM
    exact (partialCouponCollectorTime_bounds hM).1
  · filter_upwards [eventually_gt_atTop k] with M hM
    exact (partialCouponCollectorTime_bounds hM).2

/-- When `k(n) = o(M(n))` with `k(n) > 0` eventually and `M(n) → ∞`,
`partialCouponCollectorTime (M n) (k n) / k n → 1`. -/
theorem tendsto_partialCouponCollectorTime_div_of_isLittleO {M k : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hko : (fun n ↦ (k n : ℝ)) =o[atTop] (fun n ↦ (M n : ℝ)))
    (hk_pos : ∀ᶠ n in atTop, 0 < k n) :
    Tendsto (fun n ↦ partialCouponCollectorTime (M n) (k n) / (k n : ℝ)) atTop (𝓝 1) := by
  have hrat : Tendsto (fun n ↦ (k n : ℝ) / (M n : ℝ)) atTop (𝓝 0) := hko.tendsto_div_nhds_zero
  have hlt : ∀ᶠ n in atTop, k n < M n := by
    filter_upwards [hM.eventually_gt_atTop 0,
      hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hMn hdiv
    have hMp : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast hMn
    rw [div_lt_iff₀ hMp] at hdiv
    have : (k n : ℝ) < (M n : ℝ) := by linarith
    exact_mod_cast this
  have hup : Tendsto (fun n ↦ 1 / (1 - (k n : ℝ) / (M n : ℝ))) atTop (𝓝 1) := by
    have h : Tendsto (fun n ↦ (1 : ℝ) / (1 - (k n : ℝ) / (M n : ℝ))) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hrat) (by norm_num)
    rwa [sub_zero, div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hlt, hk_pos] with n h1 h2
    have hkp : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast h2
    exact (one_le_div hkp).mpr (partialCouponCollectorTime_bounds h1).1
  · filter_upwards [hlt, hk_pos] with n h1 h2
    have hkp : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast h2
    have hMp : (0 : ℝ) < (M n : ℝ) := by exact_mod_cast (lt_trans h2 h1)
    have hsub : (0 : ℝ) < (M n : ℝ) - (k n : ℝ) := by
      have hkm : (k n : ℝ) < (M n : ℝ) := by exact_mod_cast h1
      linarith
    calc partialCouponCollectorTime (M n) (k n) / (k n : ℝ)
        ≤ ((k n : ℝ) * (M n : ℝ) / ((M n : ℝ) - (k n : ℝ))) / (k n : ℝ) :=
          div_le_div_of_nonneg_right (partialCouponCollectorTime_bounds h1).2 hkp.le
      _ = 1 / (1 - (k n : ℝ) / (M n : ℝ)) := by field_simp

/-- Harmonic numbers are asymptotically equivalent to the natural logarithm:
`lim_{M → ∞} harmonic M / Real.log M = 1`. -/
theorem tendsto_harmonic_div_log :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub := Real.tendsto_harmonic_sub_log.div_atTop hlog
  have hadd := hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with M hM
  have hlog_ne : Real.log (M : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hM)).ne'
  field_simp
  ring

/-- Harmonic numbers diverge to `+∞`. -/
theorem tendsto_harmonic_atTop :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun M ↦ log_add_one_le_harmonic M) ?_
  exact Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Asymptotic limit `M * log (1 - 1 / M) → -1` as `M → ∞`. -/
theorem tendsto_mul_log_one_sub_inv :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.log (1 - 1 / (M : ℝ))) atTop (𝓝 (-1)) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
    exact (h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)).congr_deriv (by norm_num)
  have hslope := hd.tendsto_slope_zero_right
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun M hM ↦ ?_⟩
    exact Set.mem_Ioi.mpr (one_div_pos.mpr (by exact_mod_cast hM))
  refine (hslope.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M _
  simp only [Function.comp_apply, zero_add, sub_zero, Real.log_one, smul_eq_mul, one_div, inv_inv]

/-- Logarithmic correction bound: `M * log (1 - 1 / M) + 1 = O(1 / M)`, hence
`a(M) * (M * log (1 - 1 / M) + 1) → 0` whenever `a(M) / M → 0`. -/
theorem tendsto_mul_log_one_sub_inv_add_one {a : ℕ → ℝ}
    (ha : Tendsto (fun M : ℕ ↦ a M / (M : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ a M * ((M : ℝ) * Real.log (1 - 1 / (M : ℝ)) + 1)) atTop (𝓝 0) := by
  -- For `0 < x ≤ 1/2`, `-x - 2 x^2 ≤ log(1 - x) ≤ -x`, so `|M * log(1 - 1/M) + 1| ≤ 2/M`.
  have hlog_bd : ∀ M : ℕ, 2 ≤ M →
      |(M : ℝ) * Real.log (1 - 1 / (M : ℝ)) + 1| ≤ 2 / (M : ℝ) := by
    intro M hM
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    set x : ℝ := 1 / (M : ℝ)
    have hx_pos : 0 < x := one_div_pos.mpr hMp
    have hx_half : x ≤ 1 / 2 := by
      simp only [x]; rw [div_le_div_iff₀ hMp (by norm_num)]
      have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hup : Real.log (1 - x) ≤ -x := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
      linarith
    have hlo : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
      have h1mx : 0 < 1 - x := by linarith
      have h1 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
        rw [← one_div, div_le_iff₀ h1mx]
        nlinarith [sq_nonneg x]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
      rw [Real.log_inv] at h2
      linarith
    have hMx : (M : ℝ) * x = 1 := mul_one_div_cancel hMp.ne'
    have hMx2 : (M : ℝ) * x ^ 2 = x := by rw [sq, ← mul_assoc, hMx, one_mul]
    rw [abs_le]
    constructor
    · have hml := mul_le_mul_of_nonneg_left hlo hMp.le
      have : (M : ℝ) * (-x - 2 * x ^ 2) = -1 - 2 * x := by
        calc (M : ℝ) * (-x - 2 * x ^ 2)
            = -((M : ℝ) * x) - 2 * ((M : ℝ) * x ^ 2) := by ring
          _ = -1 - 2 * x := by rw [hMx, hMx2]
      have h2x : 2 * x = 2 / (M : ℝ) := by simp only [x]; ring
      linarith
    · have hmu := mul_le_mul_of_nonneg_left hup hMp.le
      rw [mul_neg, hMx] at hmu
      have h2pos : 0 ≤ 2 / (M : ℝ) := by positivity
      linarith
  have hmaj : Tendsto (fun M : ℕ ↦ 2 * ‖a M / (M : ℝ)‖) atTop (𝓝 0) := by
    simpa using ha.norm.const_mul (2 : ℝ)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hMp]
  calc |a M| * |(M : ℝ) * Real.log (1 - 1 / (M : ℝ)) + 1|
      ≤ |a M| * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left (hlog_bd M hM) (abs_nonneg _)
    _ = 2 * (|a M| / (M : ℝ)) := by ring

/-- **Euler–Mascheroni coupon-collector limit**:
`lim_{M → ∞} M * (1 - 1 / M) ^ (M * H_M) = exp (-eulerMascheroniConstant)`. -/
theorem tendsto_mul_one_sub_inv_pow_couponCollectorTime :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * (1 - 1 / (M : ℝ)) ^ couponCollectorTime M)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have hlog_div : Tendsto (fun M : ℕ ↦ (1 + Real.log (M : ℝ)) / (M : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      refine h.congr fun M ↦ ?_
      simp [Function.comp_apply]
    simpa [add_div] using h1.add h2
  have hrem : Tendsto
      (fun M : ℕ ↦ (harmonic M : ℝ) * ((M : ℝ) * Real.log (1 - 1 / (M : ℝ)) + 1))
      atTop (𝓝 0) := by
    refine tendsto_mul_log_one_sub_inv_add_one ?_
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards with M
      have hh : 0 ≤ (harmonic M : ℝ) := by
        rw [harmonic]; exact_mod_cast sum_nonneg fun i _ ↦ (by positivity : (0 : ℚ) ≤ _)
      exact div_nonneg hh (Nat.cast_nonneg M)
    · filter_upwards [eventually_gt_atTop 0] with M _
      exact div_le_div_of_nonneg_right (harmonic_le_one_add_log M) (Nat.cast_nonneg M)
  have hexp_arg : Tendsto
      (fun M : ℕ ↦ Real.log (M : ℝ) + couponCollectorTime M * Real.log (1 - 1 / (M : ℝ)))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h := hrem.sub Real.tendsto_harmonic_sub_log
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards with M
    simp only [couponCollectorTime]
    ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hMp : (0 : ℝ) < (M : ℝ) := by positivity
  have hq : 0 < 1 - 1 / (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [sub_pos, div_lt_one hMp]; linarith
  simp only [Function.comp_apply, Real.exp_add, Real.exp_log hMp, Real.rpow_def_of_pos hq,
    mul_comm (Real.log _)]

/-- Residual empty-fraction limit at full coupon collection:
`lim_{M → ∞} (1 - 1 / M) ^ (M * H_M) = 0`. -/
theorem tendsto_one_sub_inv_pow_couponCollectorTime :
    Tendsto (fun M : ℕ ↦ (1 - 1 / (M : ℝ)) ^ couponCollectorTime M) atTop (𝓝 0) := by
  have h := tendsto_mul_one_sub_inv_pow_couponCollectorTime.div_atTop tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Companion `(1 + 1 / M)` Euler–Mascheroni limit:
`lim_{M → ∞} (1 + 1 / M) ^ (M * H_M) / M = exp eulerMascheroniConstant`. -/
theorem tendsto_one_add_inv_pow_couponCollectorTime_div :
    Tendsto (fun M : ℕ ↦ (1 + 1 / (M : ℝ)) ^ couponCollectorTime M / (M : ℝ))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have hrem : Tendsto
      (fun M : ℕ ↦ (harmonic M : ℝ) * ((M : ℝ) * Real.log (1 + 1 / (M : ℝ)) - 1))
      atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun M : ℕ ↦ (1 + Real.log (M : ℝ)) / (M : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
        exact h.congr fun M ↦ by simp [Function.comp_apply]
      simpa [add_div] using h1.add h2
    refine squeeze_zero_norm' ?_ hlog_div
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    set x : ℝ := 1 / (M : ℝ)
    have hx_pos : 0 < x := one_div_pos.mpr hMp
    have hup : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    have hlo : x - x ^ 2 ≤ Real.log (1 + x) := by
      have h1px : 0 < 1 + x := by linarith
      have h1 : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
        rw [← one_div, div_le_iff₀ h1px]; nlinarith [pow_pos hx_pos 3]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1px)
      rw [Real.log_inv] at h2; linarith
    have hMx : (M : ℝ) * x = 1 := mul_one_div_cancel hMp.ne'
    have hMx2 : (M : ℝ) * x ^ 2 = x := by rw [sq, ← mul_assoc, hMx, one_mul]
    have habs : |(M : ℝ) * Real.log (1 + x) - 1| ≤ x := by
      rw [abs_le]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hlo hMp.le],
        by linarith [mul_le_mul_of_nonneg_left hup hMp.le]⟩
    have hh_nn : 0 ≤ (harmonic M : ℝ) := by
      rw [harmonic]; exact_mod_cast sum_nonneg fun i _ ↦ (by positivity : (0 : ℚ) ≤ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hh_nn]
    calc (harmonic M : ℝ) * |(M : ℝ) * Real.log (1 + x) - 1|
        ≤ (1 + Real.log (M : ℝ)) * x :=
          mul_le_mul (harmonic_le_one_add_log M) habs (abs_nonneg _)
            (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hM)))
      _ = (1 + Real.log (M : ℝ)) / (M : ℝ) := mul_one_div _ _
  have hexp_arg : Tendsto
      (fun M : ℕ ↦ couponCollectorTime M * Real.log (1 + 1 / (M : ℝ)) - Real.log (M : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h := hrem.add Real.tendsto_harmonic_sub_log
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards with M
    simp only [couponCollectorTime]; ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMp : (0 : ℝ) < (M : ℝ) := by positivity
  have hp : 0 < 1 + 1 / (M : ℝ) := by positivity
  simp only [Function.comp_apply, Real.exp_sub, Real.exp_log hMp, Real.rpow_def_of_pos hp,
    mul_comm (Real.log _)]

/-- Linear-fraction coupon-collector harmonic difference limit: for `ξ ∈ [0, 1)`,
`lim_{M → ∞} (H_M - H_{M - ⌊ξ M⌋}) = -Real.log (1 - ξ)`. -/
theorem tendsto_harmonic_sub_linear {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Tendsto (fun M : ℕ ↦ (harmonic M : ℝ) - (harmonic (M - ⌊ξ * (M : ℝ)⌋₊) : ℝ))
      atTop (𝓝 (-Real.log (1 - ξ))) := by
  let g : ℕ → ℕ := fun M ↦ M - ⌊ξ * (M : ℝ)⌋₊
  have hg_ratio : Tendsto (fun M : ℕ ↦ (g M : ℝ) / (M : ℝ)) atTop (𝓝 (1 - ξ)) := by
    have hlo : ∀ M : ℕ, 1 ≤ M → 1 - ξ ≤ (g M : ℝ) / (M : ℝ) := by
      intro M hM
      have hMp : (0 : ℝ) < (M : ℝ) := by positivity
      have hfl : (⌊ξ * (M : ℝ)⌋₊ : ℝ) ≤ ξ * (M : ℝ) := Nat.floor_le (by positivity)
      have hfl_r : (⌊ξ * (M : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) := hfl.trans (by nlinarith)
      have hfl_nat : ⌊ξ * (M : ℝ)⌋₊ ≤ M := by exact_mod_cast hfl_r
      rw [le_div_iff₀ hMp]
      simp only [g, Nat.cast_sub hfl_nat]
      linarith
    have hhi : ∀ M : ℕ, 1 ≤ M → (g M : ℝ) / (M : ℝ) ≤ 1 - ξ + 1 / (M : ℝ) := by
      intro M hM
      have hMp : (0 : ℝ) < (M : ℝ) := by positivity
      have hfl : ξ * (M : ℝ) < (⌊ξ * (M : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hfl_nat : ⌊ξ * (M : ℝ)⌋₊ ≤ M := by
        have hfl0 : (⌊ξ * (M : ℝ)⌋₊ : ℝ) ≤ ξ * (M : ℝ) := Nat.floor_le (by positivity)
        have hfl_r : (⌊ξ * (M : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) := hfl0.trans (by nlinarith)
        exact_mod_cast hfl_r
      rw [div_le_iff₀ hMp]
      simp only [g, Nat.cast_sub hfl_nat]
      have : (1 - ξ + 1 / (M : ℝ)) * (M : ℝ) = (M : ℝ) - ξ * (M : ℝ) + 1 := by
        field_simp
      linarith
    have hup : Tendsto (fun M : ℕ ↦ 1 - ξ + 1 / (M : ℝ)) atTop (𝓝 (1 - ξ)) := by
      have h0 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := 1 - ξ)).add h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      ((eventually_ge_atTop 1).mono hlo) ((eventually_ge_atTop 1).mono hhi)
  have hg_atTop : Tendsto g atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [hg_ratio.eventually (Ioi_mem_nhds (by linarith : (1 - ξ) / 2 < 1 - ξ)),
      eventually_gt_atTop ⌊(2 * (B : ℝ)) / (1 - ξ)⌋₊] with M hrat hM
    have hM_gt : (2 * (B : ℝ)) / (1 - ξ) < (M : ℝ) := Nat.lt_of_floor_lt hM
    have hMp : (0 : ℝ) < (M : ℝ) := by
      have : (0 : ℝ) ≤ (2 * (B : ℝ)) / (1 - ξ) := div_nonneg (by positivity) (by linarith)
      linarith
    rw [lt_div_iff₀ hMp] at hrat
    rw [div_lt_iff₀ (by linarith : 0 < 1 - ξ)] at hM_gt
    have : (B : ℝ) ≤ (g M : ℝ) := by linarith
    exact_mod_cast this
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 := Real.tendsto_harmonic_sub_log.comp hg_atTop
  have hlog : Tendsto (fun M : ℕ ↦ Real.log ((g M : ℝ) / (M : ℝ)))
      atTop (𝓝 (Real.log (1 - ξ))) :=
    (Real.continuousAt_log (by linarith)).tendsto.comp hg_ratio
  have hcomb := (h1.sub h2).sub hlog
  simp only [sub_self, zero_sub] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hg_atTop.eventually_gt_atTop 0] with M hM hgM
  simp only [Function.comp_apply]
  rw [Real.log_div (by exact_mod_cast hgM.ne') (by exact_mod_cast hM.ne')]
  ring

/-- Insertion-probability limit along partial coupon collection `I(M, ⌊ξ M⌋)`: for `ξ ∈ [0, 1)`,
`lim_{M → ∞} (1 - 1 / M) ^ (M * (H_M - H_{M - ⌊ξ M⌋})) = 1 - ξ`. -/
theorem tendsto_one_sub_inv_pow_partialCouponCollector_linear {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Tendsto
      (fun M : ℕ ↦ (1 - 1 / (M : ℝ)) ^ partialCouponCollectorTime M ⌊ξ * (M : ℝ)⌋₊)
      atTop (𝓝 (1 - ξ)) := by
  set d : ℕ → ℝ := fun M ↦ (harmonic M : ℝ) - (harmonic (M - ⌊ξ * (M : ℝ)⌋₊) : ℝ)
  have hd : Tendsto d atTop (𝓝 (-Real.log (1 - ξ))) := tendsto_harmonic_sub_linear hξ0 hξ1
  have harg : Tendsto
      (fun M : ℕ ↦ d M * ((M : ℝ) * Real.log (1 - 1 / (M : ℝ))))
      atTop (𝓝 (Real.log (1 - ξ))) := by
    have := hd.mul tendsto_mul_log_one_sub_inv
    convert this using 2; ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
  rw [Real.exp_log (by linarith)] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hq : 0 < 1 - 1 / (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  simp only [Function.comp_apply, partialCouponCollectorTime, d, Real.rpow_def_of_pos hq]
  congr 1; ring

example : uniformDistinctProb 2 2 2 = 1 / 2 ∧ couponCollectorTime 2 = 3 := by
  constructor
  · simp [uniformDistinctProb, _root_.Nat.descFactorial, _root_.Nat.stirlingSecond_self]
    norm_num
  · simp [couponCollectorTime, harmonic_succ]
    norm_num

end PaperLib.UniformOccupancy
