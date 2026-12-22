module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.PartitionCrank.Basic
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Garvan's Analytic Generating Function for Dyson's Crank

This module proves Garvan's generating function identity for Dyson's crank of integer partitions
over $\mathbb{C}$ inside the region $\{q, x \in \mathbb{C} \mid \lVert q \rVert < 1,\ x \ne 0,\
\lVert q x \rVert < 1,\ \lVert q x^{-1} \rVert < 1\}$:
$$(x - 1) q + \sum_{n = 0}^{\infty} \left(\sum_{p \vdash n} x^{\mathrm{crank}(p)}\right) q^n
  = \sum_{n = 0}^{\infty} \left(\sum_{m = -n}^{n} C(m, n)\, x^m\right) q^n
  = \frac{(q; q)_\infty}{(q x; q)_\infty (q x^{-1}; q)_\infty}.$$

Following Garvan's partition-splitting argument, partitions of $n$ are decomposed by
`p.onesCount = k`:
- For `k = 0`, partitions without ones and largest part `m ≥ 2` decompose into one part `m` plus a
  partition with parts in `{2, ..., m}`, yielding generating series
  `(1 - q) / (q * x; q)_∞ - (x - 1) * q`.
- For `k ≥ 1`, partitions with `k` ones decompose uniquely into `k` ones, a partition into parts in
  `{2, ..., k}` (generating series `(1 - q) / (q; q)_k`), and a partition into parts `> k` (each
  contributing a factor `x` to `p.gtOnesCount`, generating series `(q * x; q)_k / (q * x; q)_∞`),
  whose sum over `k ≥ 1` combines with `k = 0` via Cauchy's $q$-binomial theorem
  `QCalculus.tsum_qBinomial`.

## Main declarations

- `Nat.Partition.summable_norm_crankGenTerm`, `Nat.Partition.summable_crankGenTerm`,
  `Nat.Partition.summable_norm_crankCountGenTerm`, `Nat.Partition.summable_crankCountGenTerm`:
  absolute summability and summability of
  `n ↦ (∑ p : n.Partition, x ^ p.crank) * q ^ n` and
  `n ↦ (∑ m ∈ Icc (-n) n, C(m, n) * x ^ m) * q ^ n` for `‖q‖ < 1`, `‖q * x‖ < 1`, and
  `‖q * x⁻¹‖ < 1`.
- `Nat.Partition.garvan_crank_genFun`, `Nat.Partition.crankCount_genFun`:
  Garvan's analytic crank generating function identity in both raw-crank and signed-count
  `C(m, n)` forms, together with `Nat.Partition.garvan_crank_genFun_prod` expressing the right-hand
  side as an explicit ratio of infinite products.
- `Nat.Partition.garvan_crank_gf_witnesses`:
  concrete evaluation at `x = 1` recovering Euler's partition generating function and nontrivial
  specialization at `(q, x) = (1/4, 2)`.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped BigOperators Finset Topology PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

private lemma norm_mul_pow_lt_one {q x : ℂ} (hq : ‖q‖ < 1) (hqx : ‖q * x‖ < 1) {m : ℕ}
    (hm : 1 ≤ m) : ‖x * q ^ m‖ < 1 := by
  have hm_eq : x * q ^ m = (q * x) * q ^ (m - 1) := by
    calc x * q ^ m = x * q ^ (1 + (m - 1)) := by rw [Nat.add_sub_cancel' hm]
      _ = (q * x) * q ^ (m - 1) := by rw [pow_add, pow_one]; ring
  rw [hm_eq, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hqx

private lemma one_sub_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) : 1 - q ≠ 0 := by
  intro h
  have := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one] at this
  linarith

private lemma card_parts_le_sum {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have hgen : ∀ m : Multiset ℕ, (∀ a ∈ m, 0 < a) → m.card ≤ m.sum := fun m hm ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.card_cons, Multiset.sum_cons]
      have ha := hm a (Multiset.mem_cons_self a m)
      have ihm := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
      omega
  exact (hgen p.parts fun _ ha ↦ p.parts_pos ha).trans_eq p.parts_sum

private lemma mem_restricted {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {p : n.Partition} :
    p ∈ restricted n P ↔ ∀ a ∈ p.parts, P a := by
  simp [restricted]

private lemma card_restricted_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #(restricted n P) ≤ Fintype.card n.Partition :=
  (Finset.card_le_univ _).trans_eq Finset.card_univ

private lemma onesCount_le_weight {n : ℕ} (p : n.Partition) : p.onesCount ≤ n := by
  rw [onesCount_def]
  calc p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
    _ ≤ n := card_parts_le_sum p

private lemma crank_norm_mul_pow_le {q x : ℂ} {n : ℕ} (p : n.Partition) :
    ‖x ^ p.crank * q ^ n‖ ≤ (max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)) ^ n := by
  set R : ℝ := max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)
  have hqR : ‖q‖ ≤ R := le_max_left _ _
  have hqxR : ‖q * x‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hqxinvR : ‖q * x⁻¹‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg _
  rw [norm_mul, norm_zpow, norm_pow]
  by_cases hcr : 0 ≤ p.crank
  · set m := p.crank.toNat
    have hm : (m : ℤ) = p.crank := Int.toNat_of_nonneg hcr
    have hmn : m ≤ n := by have := p.crank_le; omega
    rw [← hm, zpow_natCast]
    calc ‖x‖ ^ m * ‖q‖ ^ n
        = ‖x‖ ^ m * (‖q‖ ^ m * ‖q‖ ^ (n - m)) := by
          rw [← pow_add, Nat.add_sub_cancel' hmn]
      _ = ‖q * x‖ ^ m * ‖q‖ ^ (n - m) := by rw [norm_mul, mul_pow]; ring
      _ ≤ R ^ m * R ^ (n - m) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hqxR m)
          (pow_le_pow_left₀ hqnn hqR (n - m)) (by positivity) (by positivity)
      _ = R ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  · set m := (-p.crank).toNat
    have hm : -(m : ℤ) = p.crank := by omega
    have hmn : m ≤ n := by have := p.neg_le_crank; omega
    rw [← hm, zpow_neg, zpow_natCast, ← inv_pow, ← norm_inv]
    calc ‖x⁻¹‖ ^ m * ‖q‖ ^ n
        = ‖x⁻¹‖ ^ m * (‖q‖ ^ m * ‖q‖ ^ (n - m)) := by
          rw [← pow_add, Nat.add_sub_cancel' hmn]
      _ = ‖q * x⁻¹‖ ^ m * ‖q‖ ^ (n - m) := by rw [norm_mul, mul_pow]; ring
      _ ≤ R ^ m * R ^ (n - m) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hqxinvR m)
          (pow_le_pow_left₀ hqnn hqR (n - m)) (by positivity) (by positivity)
      _ = R ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]

private lemma card_mul_max_norm_lt_one_summable {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * R ^ n := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one (by rwa [abs_of_nonneg hR0])

/-! ### Absolute Summability of Crank Generating Series -/

/-- Absolute summability of
$\sum_{n = 0}^\infty \left(\sum_{p \vdash n} x^{\mathrm{crank}(p)}\right) q^n$
whenever `‖q‖ < 1`, `‖q * x‖ < 1`, and `‖q * x⁻¹‖ < 1`. -/
theorem summable_norm_crankGenTerm {q x : ℂ} (hq : ‖q‖ < 1)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    Summable fun n : ℕ ↦ ‖(∑ p : n.Partition, x ^ p.crank) * q ^ n‖ := by
  set R : ℝ := max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)
  have hR0 : 0 ≤ R := (norm_nonneg q).trans (le_max_left _ _)
  have hR1 : R < 1 := max_lt hq (max_lt hqx hqxinv)
  refine (card_mul_max_norm_lt_one_summable hR0 hR1).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  rw [Finset.sum_mul]
  calc ‖∑ p : n.Partition, x ^ p.crank * q ^ n‖
      ≤ ∑ p : n.Partition, ‖x ^ p.crank * q ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _p : n.Partition, R ^ n := Finset.sum_le_sum fun p _ ↦ crank_norm_mul_pow_le p
    _ = (Fintype.card n.Partition : ℝ) * R ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Summability of $\sum_{n = 0}^\infty \left(\sum_{p \vdash n} x^{\mathrm{crank}(p)}\right) q^n$
whenever `‖q‖ < 1`, `‖q * x‖ < 1`, and `‖q * x⁻¹‖ < 1`. -/
theorem summable_crankGenTerm {q x : ℂ} (hq : ‖q‖ < 1)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    Summable fun n : ℕ ↦ (∑ p : n.Partition, x ^ p.crank) * q ^ n :=
  (summable_norm_crankGenTerm hq hqx hqxinv).of_norm

private lemma sum_Icc_crankCount_eq {n : ℕ} (hn : n ≠ 1) (x : ℂ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m =
      ∑ p : n.Partition, x ^ p.crank := by
  simp only [crankCount_def, ite_eq_right hn, Finset.card_filter]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmem : p.crank ∈ Finset.Icc (-(n : ℤ)) n :=
    Finset.mem_Icc.mpr ⟨p.neg_le_crank, p.crank_le⟩
  rw [Finset.sum_eq_single p.crank]
  · simp
  · intro m _ hm
    simp [hm.symm]
  · intro hnot
    exact absurd hmem hnot

/-- Absolute summability of $\sum_{n = 0}^\infty \left(\sum_{m = -n}^n C(m, n)\, x^m\right) q^n$
whenever `‖q‖ < 1`, `‖q * x‖ < 1`, and `‖q * x⁻¹‖ < 1`. -/
theorem summable_norm_crankCountGenTerm {q x : ℂ} (hq : ‖q‖ < 1)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n‖ := by
  refine (summable_norm_crankGenTerm hq hqx hqxinv).congr_atTop ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [sum_Icc_crankCount_eq (by omega) x]

/-- Summability of $\sum_{n = 0}^\infty \left(\sum_{m = -n}^n C(m, n)\, x^m\right) q^n$
whenever `‖q‖ < 1`, `‖q * x‖ < 1`, and `‖q * x⁻¹‖ < 1`. -/
theorem summable_crankCountGenTerm {q x : ℂ} (hq : ‖q‖ < 1)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    Summable fun n : ℕ ↦
      (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n :=
  (summable_norm_crankCountGenTerm hq hqx hqxinv).of_norm

/-! ### Restricted Partitions, $q$-Pochhammer Products, and Garvan Splitting -/

private lemma restricted_eq_weightedPartitionCountOn (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    #(restricted n P) = Combinatorics.weightedPartitionCountOn {m | P m} (fun _ ↦ 1) n := by
  refine Nat.cast_injective (R := ℤ) ?_
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ)
    (Set.indicator {m | P m} (fun _ ↦ 1))
  have h2 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ P
  have hterm :
      (fun m : ℕ ↦
        if P (m + 1) then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j) else 1) =
        fun m : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            (Set.indicator {a | P a} (fun _ ↦ 1) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    ext1 m
    by_cases hm : P (m + 1)
    · rw [ite_eq_left hm, Set.indicator_of_mem hm, pow_one]
      have hmul : (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
          ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]; simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      calc (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j))
          = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
              (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
                (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · rw [ite_eq_right hm, Set.indicator_of_notMem hm, pow_zero, Units.val_one]
  rw [hterm] at h2
  have hcoeff := congrArg (PowerSeries.coeff n) (h1.unique h2)
  simpa [Combinatorics.weightedPartitionCountOn_def] using hcoeff.symm

private lemma qPochhammer_self_eq_prod_Icc {𝕜 : Type*} [CommRing 𝕜] (q : 𝕜) (k : ℕ) :
    TauCeti.qPochhammer q q k = ∏ a ∈ Finset.Icc 1 k, (1 - q ^ a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, ih, show q * q ^ k = q ^ (k + 1) by ring]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), mul_comm]

private lemma qPochhammer_mul_eq_prod_Icc {𝕜 : Type*} [CommRing 𝕜] (x q : 𝕜) (k : ℕ) :
    TauCeti.qPochhammer (q * x) q k = ∏ a ∈ Finset.Icc 1 k, (1 - x * q ^ a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, ih,
      show (q * x) * q ^ k = x * q ^ (k + 1) by ring,
      show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp), mul_comm]

private lemma summable_norm_restricted {q : ℂ} (hq : ‖q‖ < 1)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable fun r : ℕ ↦ ‖(#(restricted r P) : ℂ) * q ^ r‖ := by
  have hR0 : (0 : ℝ) ≤ ‖q‖ := norm_nonneg q
  refine (card_mul_max_norm_lt_one_summable hR0 hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun r ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_restricted_le r P))
    (pow_nonneg (norm_nonneg _) _)

private lemma tsum_restricted_Icc_two {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑' r : ℕ, (#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ k)) : ℂ) * q ^ r) =
      (1 - q) / TauCeti.qPochhammer q q k := by
  have hcongr : ∀ r : ℕ,
      (#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ k)) : ℂ) * q ^ r =
        (Combinatorics.weightedPartitionCountOn (Set.Icc 2 k) (fun _ ↦ 1) r : ℂ) * q ^ r := by
    intro r
    rw [restricted_eq_weightedPartitionCountOn]
    rfl
  simp_rw [hcongr]
  rw [Combinatorics.tsum_complex_weightedPartitionCountOn_eq_tprod
    (S := Set.Icc 2 k) (fun m hm ↦ by exact le_trans (by decide) hm.1)
    Combinatorics.hasPolyWeightGrowth_const_one hq]
  have hcoe : (∏' a : Set.Icc 2 k, ((1 - q ^ (a : ℕ)) ^ 1)⁻¹) =
      ∏ a ∈ Finset.Icc 2 k, (1 - q ^ a)⁻¹ := by
    let e : Set.Icc 2 k ≃ Finset.Icc 2 k :=
      { toFun := fun a ↦ ⟨a.val, Finset.mem_Icc.mpr a.property⟩
        invFun := fun a ↦ ⟨a.val, Finset.mem_Icc.mp a.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simp_rw [pow_one]
    have htr : (∏' a : Set.Icc 2 k, (1 - q ^ (a : ℕ))⁻¹) =
        ∏' b : Finset.Icc 2 k, (1 - q ^ (b : ℕ))⁻¹ :=
      e.tprod_eq (fun b : Finset.Icc 2 k ↦ (1 - q ^ (b : ℕ))⁻¹)
    rw [htr, tprod_fintype]
    exact Finset.prod_coe_sort (Finset.Icc 2 k) fun a : ℕ ↦ (1 - q ^ a)⁻¹
  rw [hcoe, Finset.prod_inv_distrib]
  have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hq_prod : TauCeti.qPochhammer q q k = (1 - q) * ∏ a ∈ Finset.Icc 2 k, (1 - q ^ a) := by
    rw [qPochhammer_self_eq_prod_Icc, hsplit, Finset.prod_insert (by simp), pow_one]
  have hprod_ne : (∏ a ∈ Finset.Icc 2 k, (1 - q ^ a)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_
    have ha1 : 1 ≤ a := by rw [Finset.mem_Icc] at ha; omega
    have hlt : ‖q ^ a‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    intro heq
    have := congrArg norm (sub_eq_zero.mp heq)
    rw [norm_one] at this
    linarith
  rw [hq_prod]
  field_simp [one_sub_ne_zero_of_norm_lt_one hq, hprod_ne]

private lemma norm_sum_restricted_partCard_le {q x : ℂ} (s : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ‖(∑ p ∈ restricted s P, x ^ p.parts.card) * q ^ s‖ ≤
      (Fintype.card s.Partition : ℝ) * (max ‖q‖ ‖q * x‖) ^ s := by
  set R : ℝ := max ‖q‖ ‖q * x‖
  have hR0 : 0 ≤ R := (norm_nonneg q).trans (le_max_left _ _)
  have hqR : ‖q‖ ≤ R := le_max_left _ _
  have hqxR : ‖q * x‖ ≤ R := le_max_right _ _
  rw [Finset.sum_mul]
  calc ‖∑ p ∈ restricted s P, x ^ p.parts.card * q ^ s‖
      ≤ ∑ p ∈ restricted s P, ‖x ^ p.parts.card * q ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ restricted s P, R ^ s := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hlen : p.parts.card ≤ s := card_parts_le_sum p
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖x‖ ^ p.parts.card * ‖q‖ ^ s
            = ‖x‖ ^ p.parts.card * (‖q‖ ^ p.parts.card * ‖q‖ ^ (s - p.parts.card)) := by
              rw [← pow_add, Nat.add_sub_cancel' hlen]
          _ = ‖q * x‖ ^ p.parts.card * ‖q‖ ^ (s - p.parts.card) := by
              rw [norm_mul]; ring
          _ ≤ R ^ p.parts.card * R ^ (s - p.parts.card) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hqxR _)
                (pow_le_pow_left₀ (norm_nonneg _) hqR _) (by positivity) (by positivity)
          _ = R ^ s := by rw [← pow_add, Nat.add_sub_cancel' hlen]
    _ = (#(restricted s P) : ℝ) * R ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card s.Partition : ℝ) * R ^ s :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_restricted_le s P)) (pow_nonneg hR0 _)

private lemma summable_norm_partCard {q x : ℂ} (hq : ‖q‖ < 1) (hqx : ‖q * x‖ < 1)
    (P : ℕ → Prop) [DecidablePred P] :
    Summable fun s : ℕ ↦ ‖(∑ p ∈ restricted s P, x ^ p.parts.card) * q ^ s‖ := by
  set R : ℝ := max ‖q‖ ‖q * x‖
  have hR0 : 0 ≤ R := (norm_nonneg q).trans (le_max_left _ _)
  have hR1 : R < 1 := max_lt hq hqx
  exact (card_mul_max_norm_lt_one_summable hR0 hR1).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun s ↦ norm_sum_restricted_partCard_le s P

private lemma hasSum_cauchy_antidiagonal' {f g : ℕ → ℂ} {A B : ℂ} (hf : HasSum f A)
    (hg : HasSum g B) (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hfn hgn)
  have heq : A * B = ∑' n, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [heq]; exact hsum.hasSum

private lemma partition_sigma_heq {a b : ℕ} (h : a = b)
    {p₁ : a.Partition} {p₂ : b.Partition} (hp : p₁.parts = p₂.parts) :
    p₁ ≍ p₂ := by
  subst h
  exact heq_of_eq (Nat.Partition.ext hp)

private lemma eq_parts_of_sigma_heq {a b : ℕ} {p₁ : a.Partition} {p₂ : b.Partition}
    (hab : a = b) (h : p₁ ≍ p₂) : p₁.parts = p₂.parts := by
  subst hab
  exact congrArg Nat.Partition.parts (eq_of_heq h)

private lemma multiset_filter_eq_replicate {α : Type*} [DecidableEq α] (s : Multiset α) (m : α) :
    s.filter (· = m) = Multiset.replicate (s.count m) m := by
  ext a
  rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases h : a = m
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma hasSum_partCard_finset {q x : ℂ} (hq : ‖q‖ < 1) (hqx : ‖q * x‖ < 1)
    {S : Finset ℕ} (hS : ∀ m ∈ S, 1 ≤ m) :
    HasSum (fun s : ℕ ↦ (∑ p ∈ restricted s (· ∈ S), x ^ p.parts.card) * q ^ s)
      (∏ m ∈ S, (1 - x * q ^ m)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun s ↦ ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [↓reduceIte, pow_zero, mul_one]
      have hset : restricted 0 (· ∈ (∅ : Finset ℕ)) = {indiscrete 0} := by
        ext p; simp [mem_restricted, Subsingleton.elim p (indiscrete 0)]
      rw [hset, Finset.sum_singleton, partition_zero_parts, Multiset.card_zero, pow_zero]
    · simp only [hs.ne', ↓reduceIte]
      have hset : restricted s (· ∈ (∅ : Finset ℕ)) = ∅ := by
        ext p
        simp only [mem_restricted, Finset.notMem_empty, iff_false, not_forall, not_false_eq_true,
          exists_prop, and_true, Finset.notMem_empty]
        have hne : p.parts ≠ 0 := fun h0 ↦ by
          have hps := p.parts_sum; rw [h0, Multiset.sum_zero] at hps; omega
        exact Multiset.exists_mem_of_ne_zero hne
      rw [hset, Finset.sum_empty, zero_mul]
  | @insert m S hm ih =>
    have hm1 : 1 ≤ m := hS m (Finset.mem_insert_self m S)
    have hS' : ∀ a ∈ S, 1 ≤ a := fun a ha ↦ hS a (Finset.mem_insert_of_mem ha)
    have hlt : ‖x * q ^ m‖ < 1 := norm_mul_pow_lt_one hq hqx hm1
    have hgeom : HasSum (fun j : ℕ ↦ (x * q ^ m) ^ j) (1 - x * q ^ m)⁻¹ := by
      simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hlt
    have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ (by omega)
    let f : ℕ → ℂ := fun i ↦ if m ∣ i then x ^ (i / m) * q ^ i else 0
    have hsupp : ∀ i : ℕ, i ∉ Set.range (fun j : ℕ ↦ m * j) → f i = 0 := fun i hi ↦ by
      have hndvd : ¬ m ∣ i := fun ⟨j, hj⟩ ↦ hi ⟨j, hj.symm⟩
      simp [f, hndvd]
    have hf : HasSum f (1 - x * q ^ m)⁻¹ := by
      rw [← hinj.hasSum_iff hsupp]
      refine hgeom.congr_fun fun j ↦ ?_
      simp only [Function.comp_apply, f, ite_eq_left (dvd_mul_right m j),
        Nat.mul_div_cancel_left j hm1, mul_pow, ← pow_mul]
    have hfn : Summable fun i ↦ ‖f i‖ := by
      rw [← hinj.summable_iff fun i hi ↦ by simp [hsupp i hi]]
      refine (summable_geometric_of_lt_one (norm_nonneg _) hlt).congr fun j ↦ ?_
      simp only [Function.comp_apply, f, ite_eq_left (dvd_mul_right m j),
        Nat.mul_div_cancel_left j hm1, norm_mul, norm_pow, mul_pow, ← pow_mul]
    have hgn : Summable fun s : ℕ ↦ ‖(∑ p ∈ restricted s (· ∈ S), x ^ p.parts.card) * q ^ s‖ :=
      summable_norm_partCard hq hqx (· ∈ S)
    have hprod := hasSum_cauchy_antidiagonal' hf (ih hS') hfn hgn
    rw [← Finset.prod_insert (f := fun y ↦ (1 - x * q ^ y)⁻¹) hm] at hprod
    refine hprod.congr_fun fun s ↦ ?_
    have hbij_anti :
        ∑ kl ∈ Finset.antidiagonal s,
            f kl.1 * ((∑ p ∈ restricted kl.2 (· ∈ S), x ^ p.parts.card) * q ^ kl.2) =
          ∑ j ∈ Finset.range (s / m + 1),
            ∑ p' ∈ restricted (s - m * j) (· ∈ S), x ^ (j + p'.parts.card) * q ^ s := by
      have hfilt :
          ∑ kl ∈ Finset.antidiagonal s,
              f kl.1 * ((∑ p ∈ restricted kl.2 (· ∈ S), x ^ p.parts.card) * q ^ kl.2) =
            ∑ kl ∈ (Finset.antidiagonal s).filter (fun kl ↦ m ∣ kl.1),
              f kl.1 * ((∑ p ∈ restricted kl.2 (· ∈ S), x ^ p.parts.card) * q ^ kl.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        by_cases hd : m ∣ kl.1
        · simp [hd]
        · simp [f, hd]
      rw [hfilt]
      refine Finset.sum_bij (fun kl _ ↦ kl.1 / m) (fun kl hkl ↦ ?_) (fun kl₁ hkl₁ kl₂ hkl₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun kl hkl ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hkl
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right (by omega)
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hkl₁ hkl₂
        have heq1 : kl₁.1 = kl₂.1 := by
          rw [← Nat.mul_div_cancel' hkl₁.2, ← Nat.mul_div_cancel' hkl₂.2, h]
        exact Prod.ext heq1 (by omega)
      · rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        have hmj : m * j ≤ s := (Nat.mul_le_mul_left m hj).trans (Nat.mul_div_le s m)
        refine ⟨(m * j, s - m * j), ?_, Nat.mul_div_cancel_left j hm1⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        exact ⟨by omega, dvd_mul_right m j⟩
      · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hkl
        dsimp only [f]
        have hkl2 : kl.2 = s - m * (kl.1 / m) := by
          have := Nat.mul_div_cancel' hkl.2; omega
        have hpow : q ^ kl.1 * q ^ (s - m * (kl.1 / m)) = q ^ s := by
          rw [← hkl2, ← pow_add, hkl.1]
        rw [ite_eq_left hkl.2, Finset.sum_mul, Finset.mul_sum, hkl2]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [pow_add]
        linear_combination x ^ (kl.1 / m) * x ^ p'.parts.card * hpow
    rw [hbij_anti, Finset.sum_mul, Finset.sum_sigma']
    let fwd : s.Partition → Σ j : ℕ, (s - m * j).Partition := fun p ↦
      ⟨p.parts.count m, ⟨p.parts.filter (· ≠ m),
        fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), by
        have hsum_m : (p.parts.filter (· = m)).sum = m * p.parts.count m := by
          rw [multiset_filter_eq_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm]
        have hsum_eq := congrArg Multiset.sum (Multiset.filter_add_not (· = m) p.parts)
        rw [Multiset.sum_add] at hsum_eq
        change (p.parts.filter (· = m)).sum + (p.parts.filter (· ≠ m)).sum = p.parts.sum at hsum_eq
        rw [hsum_m, p.parts_sum] at hsum_eq
        omega⟩⟩
    refine Finset.sum_bij (fun p _ ↦ fwd p)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun jp hjp ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_sigma, Finset.mem_range, mem_restricted]
      have hm_le : m * p.parts.count m ≤ s := by
        have hsum_m : (p.parts.filter (· = m)).sum = m * p.parts.count m := by
          rw [multiset_filter_eq_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm]
        have hsum_eq := congrArg Multiset.sum (Multiset.filter_add_not (· = m) p.parts)
        rw [Multiset.sum_add] at hsum_eq
        change (p.parts.filter (· = m)).sum + (p.parts.filter (· ≠ m)).sum = p.parts.sum at hsum_eq
        rw [hsum_m, p.parts_sum] at hsum_eq
        omega
      refine ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact hm_le)),
        fun a ha ↦ ?_⟩
      rw [Multiset.mem_filter] at ha
      exact (Finset.mem_insert.mp (mem_restricted.mp hp a ha.1)).resolve_left ha.2
    · obtain ⟨hcnt, hrest⟩ := Sigma.ext_iff.mp h
      dsimp only [fwd] at hcnt hrest
      have hfilt : p₁.parts.filter (· ≠ m) = p₂.parts.filter (· ≠ m) :=
        eq_parts_of_sigma_heq (by rw [hcnt]) hrest
      ext1
      rw [← Multiset.filter_add_not (· = m) p₁.parts, ← Multiset.filter_add_not (· = m) p₂.parts]
      change p₁.parts.filter (· = m) + p₁.parts.filter (· ≠ m) =
        p₂.parts.filter (· = m) + p₂.parts.filter (· ≠ m)
      rw [multiset_filter_eq_replicate, multiset_filter_eq_replicate, hcnt, hfilt]
    · obtain ⟨j, p'⟩ := jp
      rw [Finset.mem_sigma, Finset.mem_range, mem_restricted] at hjp
      have hj_le : m * j ≤ s := (Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp hjp.1)).trans
        (Nat.mul_div_le s m)
      let parts := Multiset.replicate j m + p'.parts
      have hpos : ∀ {a}, a ∈ parts → 0 < a := fun {a} ha ↦ by
        rw [Multiset.mem_add] at ha
        rcases ha with ha | ha
        · rw [(Multiset.mem_replicate.mp ha).2]; exact hm1
        · exact p'.parts_pos ha
      have hsum : parts.sum = s := by
        simp [parts, p'.parts_sum, mul_comm, hj_le]
      let p : s.Partition := ⟨parts, hpos, hsum⟩
      have hm_not : m ∉ p'.parts := fun hmem ↦ hm (hjp.2 m hmem)
      have hcnt : p.parts.count m = j := by
        simp [p, parts, Multiset.count_eq_zero.mpr hm_not]
      have hfilt : p.parts.filter (· ≠ m) = p'.parts := by
        rw [show p.parts = Multiset.replicate j m + p'.parts from rfl, Multiset.filter_add]
        have hf1 : (Multiset.replicate j m).filter (· ≠ m) = 0 :=
          Multiset.filter_eq_nil.mpr fun _ hx ↦ by simp [(Multiset.mem_replicate.mp hx).2]
        have hf2 : p'.parts.filter (· ≠ m) = p'.parts :=
          Multiset.filter_eq_self.mpr fun _ hx hne ↦ by subst hne; exact hm_not hx
        rw [hf1, hf2, zero_add]
      have hp_mem : p ∈ restricted s (· ∈ insert m S) := mem_restricted.mpr fun a ha ↦ by
        simp only [p, parts, Multiset.mem_add, Multiset.mem_replicate] at ha
        rcases ha with ⟨_, ham⟩ | ha
        · rw [ham]; exact Finset.mem_insert_self m S
        · exact Finset.mem_insert_of_mem (hjp.2 a ha)
      refine ⟨p, hp_mem, Sigma.ext hcnt
        (partition_sigma_heq (by change s - m * p.parts.count m = s - m * j; rw [hcnt]) hfilt)⟩
    · have hcard : p.parts.card = p.parts.count m + (p.parts.filter (· ≠ m)).card := by
        conv_lhs => rw [← Multiset.filter_add_not (· = m) p.parts]
        change (p.parts.filter (· = m) + p.parts.filter (· ≠ m)).card = _
        rw [Multiset.card_add, multiset_filter_eq_replicate, Multiset.card_replicate]
      dsimp only [fwd]
      rw [hcard]

private lemma tsum_restricted_gt {q x : ℂ} (hq : ‖q‖ < 1) (hqx : ‖q * x‖ < 1) (k : ℕ) :
    (∑' s : ℕ, (∑ p ∈ restricted s (k < ·), x ^ p.parts.card) * q ^ s) =
      TauCeti.qPochhammer (q * x) q k / TauCeti.qPochhammerInf (q * x) q := by
  set R : ℝ := max ‖q‖ ‖q * x‖
  have hR0 : 0 ≤ R := (norm_nonneg q).trans (le_max_left _ _)
  have hR1 : R < 1 := max_lt hq hqx
  let bound : ℕ → ℝ := fun s ↦ (Fintype.card s.Partition : ℝ) * R ^ s
  have h_sum : Summable bound := card_mul_max_norm_lt_one_summable hR0 hR1
  let f : ℕ → ℕ → ℂ := fun M s ↦
    (∑ p ∈ restricted s (· ∈ Finset.Ioc k (k + M)), x ^ p.parts.card) * q ^ s
  let g : ℕ → ℂ := fun s ↦ (∑ p ∈ restricted s (k < ·), x ^ p.parts.card) * q ^ s
  have hf_val : ∀ M : ℕ, ∑' s : ℕ, f M s =
      TauCeti.qPochhammer (q * x) q k / TauCeti.qPochhammer (q * x) q (k + M) := by
    intro M
    have hs := hasSum_partCard_finset hq hqx (S := Finset.Ioc k (k + M)) fun m hm ↦ by
      rw [Finset.mem_Ioc] at hm; omega
    rw [hs.tsum_eq, Finset.prod_inv_distrib]
    have hunion : Finset.Icc 1 (k + M) = Finset.Icc 1 k ∪ Finset.Ioc k (k + M) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Ioc k (k + M)) := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at ha1 ha2; omega
    have hmul : TauCeti.qPochhammer (q * x) q k *
        ∏ m ∈ Finset.Ioc k (k + M), (1 - x * q ^ m) =
        TauCeti.qPochhammer (q * x) q (k + M) := by
      rw [qPochhammer_mul_eq_prod_Icc, qPochhammer_mul_eq_prod_Icc, hunion,
        Finset.prod_union hdisj]
    have hne : (∏ m ∈ Finset.Ioc k (k + M), (1 - x * q ^ m)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
      have hm1 : 1 ≤ m := by rw [Finset.mem_Ioc] at hm; omega
      have hlt : ‖x * q ^ m‖ < 1 := norm_mul_pow_lt_one hq hqx hm1
      intro heq
      have := congrArg norm (sub_eq_zero.mp heq)
      rw [norm_one] at this
      linarith
    have hne_pre : TauCeti.qPochhammer (q * x) q k ≠ 0 := by
      rw [qPochhammer_mul_eq_prod_Icc]
      refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hlt : ‖x * q ^ m‖ < 1 := norm_mul_pow_lt_one hq hqx hm1
      intro heq
      have := congrArg norm (sub_eq_zero.mp heq)
      rw [norm_one] at this
      linarith
    have hmul' : ∏ m ∈ Finset.Ioc k (k + M), (1 - x * q ^ m) =
        TauCeti.qPochhammer (q * x) q (k + M) / TauCeti.qPochhammer (q * x) q k :=
      eq_div_of_mul_eq hne_pre (by rw [mul_comm, hmul])
    rw [hmul', inv_div]
  have hlim_rhs : Tendsto (fun M : ℕ ↦ ∑' s : ℕ, f M s) atTop
      (𝓝 (TauCeti.qPochhammer (q * x) q k / TauCeti.qPochhammerInf (q * x) q)) := by
    simp_rw [hf_val]
    have hqinf : TauCeti.qPochhammerInf (q * x) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqx
    have htend : Tendsto (fun M : ℕ ↦ TauCeti.qPochhammer (q * x) q (k + M)) atTop
        (𝓝 (TauCeti.qPochhammerInf (q * x) q)) :=
      (TauCeti.tendsto_qPochhammer hq (q * x)).comp
        ((tendsto_add_atTop_nat k).congr fun M ↦ add_comm M k)
    exact tendsto_const_nhds.div htend hqinf
  have hlim_lhs : Tendsto (fun M : ℕ ↦ ∑' s : ℕ, f M s) atTop (𝓝 (∑' s : ℕ, g s)) := by
    refine tendsto_tsum_of_dominated_convergence h_sum (fun s ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop s] with M hM
      have hset : restricted s (· ∈ Finset.Ioc k (k + M)) = restricted s (k < ·) := by
        ext p
        simp only [mem_restricted, Finset.mem_Ioc]
        refine ⟨fun h a ha ↦ (h a ha).1, fun h a ha ↦ ⟨h a ha, (p.le_of_mem_parts ha).trans
          (by omega)⟩⟩
      simp only [f, g, hset]
    · exact Eventually.of_forall fun M s ↦ norm_sum_restricted_partCard_le s _
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private def onesCountFilter (n k : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ p.onesCount = k

private lemma mem_onesCountFilter {n k : ℕ} {p : n.Partition} :
    p ∈ onesCountFilter n k ↔ p.onesCount = k := by
  simp [onesCountFilter]

private lemma onesCountFilter_eq_empty_of_lt {n k : ℕ} (hk : n < k) :
    onesCountFilter n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have := onesCount_le_weight p
  rw [mem_onesCountFilter] at hp
  omega

private lemma summable_card_mul_max_norm_crank {q x : ℂ} (hq : ‖q‖ < 1)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    Summable fun n : ℕ ↦
      (Fintype.card n.Partition : ℝ) * (max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)) ^ n :=
  card_mul_max_norm_lt_one_summable ((norm_nonneg q).trans (le_max_left _ _))
    (max_lt hq (max_lt hqx hqxinv))

private lemma sum_onesCountFilter_norm_le {q x : ℂ} (n k : ℕ) :
    ∑ p ∈ onesCountFilter n k, ‖x ^ p.crank * q ^ n‖ ≤
      (Fintype.card n.Partition : ℝ) * (max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)) ^ n :=
  calc ∑ p ∈ onesCountFilter n k, ‖x ^ p.crank * q ^ n‖
      ≤ ∑ p ∈ (Finset.univ : Finset n.Partition), ‖x ^ p.crank * q ^ n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset n.Partition), (max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)) ^ n :=
        Finset.sum_le_sum fun p _ ↦ crank_norm_mul_pow_le p
    _ = (Fintype.card n.Partition : ℝ) * (max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma onesCountFilter_subtype_heq {a b k : ℕ} (h : a = b)
    {p₁ : ↥(onesCountFilter a k)} {p₂ : ↥(onesCountFilter b k)}
    (hp : p₁.val.parts = p₂.val.parts) : p₁ ≍ p₂ := by
  subst h
  exact heq_of_eq (Subtype.ext (Nat.Partition.ext hp))

private lemma zerosSplit_subtype_heq {m₁ m₂ r₁ r₂ : ℕ} (hm : m₁ = m₂) (hr : r₁ = r₂)
    {p₁ : ↥(restricted r₁ (fun a ↦ 2 ≤ a ∧ a ≤ m₁ + 2))}
    {p₂ : ↥(restricted r₂ (fun a ↦ 2 ≤ a ∧ a ≤ m₂ + 2))}
    (hp : p₁.val.parts = p₂.val.parts) : p₁ ≍ p₂ := by
  subst hm hr
  exact heq_of_eq (Subtype.ext (Nat.Partition.ext hp))

private lemma restricted_prod_subtype_heq {a b c d : ℕ} {P Q : ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (hac : a = c) (hbd : b = d)
    {p₁ : ↥(restricted a P) × ↥(restricted b Q)}
    {p₂ : ↥(restricted c P) × ↥(restricted d Q)}
    (hp₁ : p₁.1.val.parts = p₂.1.val.parts) (hp₂ : p₁.2.val.parts = p₂.2.val.parts) : p₁ ≍ p₂ := by
  subst hac hbd
  exact heq_of_eq (Prod.ext (Subtype.ext (Nat.Partition.ext hp₁))
    (Subtype.ext (Nat.Partition.ext hp₂)))

private def zerosSplitFwd
    (np : Σ n : ℕ, ↥(onesCountFilter (n + 1) 0)) :
    Σ mr : ℕ × ℕ, ↥(restricted mr.2 (fun a ↦ 2 ≤ a ∧ a ≤ mr.1 + 2)) :=
  let n := np.1
  let p := np.2.val
  have hp0 : p.onesCount = 0 := mem_onesCountFilter.mp np.2.property
  have hnot1 : (1 : ℕ) ∉ p.parts := fun h1 ↦ by
    have hc := Multiset.count_pos.mpr h1
    rw [← onesCount_def, hp0] at hc
    omega
  have hm_mem : p.largestPart ∈ p.parts := p.largestPart_mem_parts (Nat.succ_pos n)
  have hm_ne1 : p.largestPart ≠ 1 := fun h1 ↦ hnot1 (Eq.mp (congrArg (· ∈ p.parts) h1) hm_mem)
  have hm_pos : 0 < p.largestPart := p.largestPart_pos (Nat.succ_pos n)
  have hm2 : 2 ≤ p.largestPart := by omega
  let m := p.largestPart - 2
  have hm_eq : m + 2 = p.largestPart := Nat.sub_add_cancel hm2
  have hm_le : m + 2 ≤ n + 1 := by rw [hm_eq]; exact p.largestPart_le
  let r := n + 1 - (m + 2)
  have hm_mem' : m + 2 ∈ p.parts := by rw [hm_eq]; exact hm_mem
  let p₀ : r.Partition :=
    { parts := p.parts.erase (m + 2)
      parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha)
      parts_sum := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hm_mem')
        rw [Multiset.sum_cons, p.parts_sum] at hs
        omega }
  have hp₀_mem : p₀ ∈ restricted r (fun a ↦ 2 ≤ a ∧ a ≤ m + 2) := mem_restricted.mpr fun a ha ↦ by
    have ha_mem := Multiset.mem_of_mem_erase ha
    have ha_pos := p.parts_pos ha_mem
    have ha_ne1 : a ≠ 1 := fun h1 ↦ hnot1 (Eq.mp (congrArg (· ∈ p.parts) h1) ha_mem)
    exact ⟨by omega, (p.le_largestPart_of_mem ha_mem).trans_eq hm_eq.symm⟩
  ⟨(m, r), ⟨p₀, hp₀_mem⟩⟩

private def zerosSplitBwd
    (mrp : Σ mr : ℕ × ℕ, ↥(restricted mr.2 (fun a ↦ 2 ≤ a ∧ a ≤ mr.1 + 2))) :
    Σ n : ℕ, ↥(onesCountFilter (n + 1) 0) :=
  let m := mrp.1.1
  let r := mrp.1.2
  let p₀ := mrp.2.val
  have hp₀ := mem_restricted.mp mrp.2.property
  let p : (m + 1 + r + 1).Partition :=
    { parts := (m + 2) ::ₘ p₀.parts
      parts_pos := fun ha ↦ by
        rcases Multiset.mem_cons.mp ha with rfl | ha'
        · omega
        · exact p₀.parts_pos ha'
      parts_sum := by rw [Multiset.sum_cons, p₀.parts_sum]; omega }
  have hp_ones : p.onesCount = 0 := by
    rw [onesCount_def, Multiset.count_eq_zero]
    intro h1
    rcases Multiset.mem_cons.mp h1 with h | h
    · omega
    · exact absurd (hp₀ 1 h).1 (by omega)
  ⟨m + 1 + r, ⟨p, mem_onesCountFilter.mpr hp_ones⟩⟩

private def zerosSplitEquiv :
    (Σ n : ℕ, ↥(onesCountFilter (n + 1) 0)) ≃
      Σ mr : ℕ × ℕ, ↥(restricted mr.2 (fun a ↦ 2 ≤ a ∧ a ≤ mr.1 + 2)) where
  toFun := zerosSplitFwd
  invFun := zerosSplitBwd
  left_inv np := by
    rcases np with ⟨n, ⟨p, hp⟩⟩
    have hp0 : p.onesCount = 0 := mem_onesCountFilter.mp hp
    have hnot1 : (1 : ℕ) ∉ p.parts := fun h1 ↦ by
      have hc := Multiset.count_pos.mpr h1
      rw [← onesCount_def, hp0] at hc
      omega
    have hm_pos : 0 < p.largestPart := p.largestPart_pos (Nat.succ_pos n)
    have hm_mem : p.largestPart ∈ p.parts := p.largestPart_mem_parts (Nat.succ_pos n)
    have hm_ne1 : p.largestPart ≠ 1 := fun h1 ↦ hnot1 (Eq.mp (congrArg (· ∈ p.parts) h1) hm_mem)
    have hm2 : 2 ≤ p.largestPart := by omega
    have hm_eq : (p.largestPart - 2) + 2 = p.largestPart := Nat.sub_add_cancel hm2
    have hm_le : p.largestPart ≤ n + 1 := p.largestPart_le
    have hlen : (zerosSplitBwd (zerosSplitFwd ⟨n, ⟨p, hp⟩⟩)).1 = n := by
      change (p.largestPart - 2) + 1 + (n + 1 - (p.largestPart - 2 + 2)) = n
      omega
    refine Sigma.ext hlen ?_
    refine onesCountFilter_subtype_heq (congrArg (· + 1) hlen) ?_
    change (p.largestPart - 2 + 2) ::ₘ (p.parts.erase (p.largestPart - 2 + 2)) = p.parts
    have hm_mem' : (p.largestPart - 2) + 2 ∈ p.parts := by rw [hm_eq]; exact hm_mem
    exact Multiset.cons_erase hm_mem'
  right_inv mrp := by
    rcases mrp with ⟨⟨m, r⟩, ⟨p₀, hp₀⟩⟩
    have hp₀' := mem_restricted.mp hp₀
    let p : (m + 1 + r + 1).Partition := (zerosSplitBwd ⟨(m, r), ⟨p₀, hp₀⟩⟩).2.val
    have hmax : p.largestPart = m + 2 := by
      refine (p.largestPart_eq_iff (by omega)).mpr ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
      change a ∈ (m + 2) ::ₘ p₀.parts at ha
      rcases Multiset.mem_cons.mp ha with rfl | ha'
      · exact le_rfl
      · exact (hp₀' a ha').2
    have hm_eq : (zerosSplitFwd (zerosSplitBwd ⟨(m, r), ⟨p₀, hp₀⟩⟩)).1.1 = m := by
      change p.largestPart - 2 = m
      rw [hmax]; omega
    have hr_eq : (zerosSplitFwd (zerosSplitBwd ⟨(m, r), ⟨p₀, hp₀⟩⟩)).1.2 = r := by
      change m + 1 + r + 1 - (p.largestPart - 2 + 2) = r
      rw [hmax]; omega
    refine Sigma.ext (Prod.ext hm_eq hr_eq) ?_
    refine zerosSplit_subtype_heq hm_eq hr_eq ?_
    change p.parts.erase (p.largestPart - 2 + 2) = p₀.parts
    have hparts : p.parts = (m + 2) ::ₘ p₀.parts := rfl
    rw [hmax, Nat.sub_add_cancel (by omega : 2 ≤ m + 2), hparts, Multiset.erase_cons_head]

private lemma tsum_onesCount_zero {q x : ℂ} (hq : ‖q‖ < 1) (hqx : ‖q * x‖ < 1)
    (hqxinv : ‖q * x⁻¹‖ < 1) :
    (x - 1) * q + ∑' n : ℕ, (∑ p ∈ onesCountFilter n 0, x ^ p.crank) * q ^ n =
      (1 - q) / TauCeti.qPochhammerInf (q * x) q := by
  have hRsum := summable_card_mul_max_norm_crank hq hqx hqxinv
  let F : (Σ n : ℕ, ↥(onesCountFilter (n + 1) 0)) → ℂ := fun np ↦
    x ^ np.2.val.crank * q ^ (np.1 + 1)
  have hF_norm : Summable fun np ↦ ‖F np‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hsucc := hRsum.comp_injective Nat.succ_injective
    refine hsucc.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_attach (onesCountFilter (n + 1) 0) fun p ↦ ‖x ^ p.crank * q ^ (n + 1)‖]
    exact sum_onesCountFilter_norm_le (n + 1) 0
  have hF_sum : Summable F := hF_norm.of_norm
  have houter : Summable fun n : ℕ ↦ (∑ p ∈ onesCountFilter n 0, x ^ p.crank) * q ^ n := by
    refine (hRsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_).of_norm
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (sum_onesCountFilter_norm_le n 0)
  have h0_term : (∑ p ∈ onesCountFilter 0 0, x ^ p.crank) * q ^ 0 = 1 := by
    have hset : onesCountFilter 0 0 = {indiscrete 0} := by
      ext p; simp [mem_onesCountFilter, Subsingleton.elim p (indiscrete 0)]
    rw [hset, Finset.sum_singleton, crank_zero, zpow_zero, pow_zero, mul_one]
  let g₀ : ℕ × ℕ → ℂ := fun mr ↦
    (#(restricted mr.2 (fun a ↦ 2 ≤ a ∧ a ≤ mr.1 + 2)) : ℂ) * (q * x) ^ (mr.1 + 2) * q ^ mr.2
  have hg₀_norm : Summable fun mr : ℕ × ℕ ↦ ‖g₀ mr‖ := by
    have hm_sum : Summable fun m : ℕ ↦ ‖q * x‖ ^ (m + 2) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hqx).comp_injective (add_left_injective 2)
    have hr_sum : Summable fun r : ℕ ↦ (Fintype.card r.Partition : ℝ) * ‖q‖ ^ r :=
      card_mul_max_norm_lt_one_summable (norm_nonneg q) hq
    have hprod_sum : Summable fun mr : ℕ × ℕ ↦
        ‖q * x‖ ^ (mr.1 + 2) * ((Fintype.card mr.2.Partition : ℝ) * ‖q‖ ^ mr.2) := by
      have h1 : Summable fun m : ℕ ↦ ‖‖q * x‖ ^ (m + 2)‖ := by
        simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hm_sum
      have h2 : Summable fun r : ℕ ↦ ‖(Fintype.card r.Partition : ℝ) * ‖q‖ ^ r‖ := by
        simpa [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))]
          using hr_sum
      exact summable_mul_of_summable_norm h1 h2
    refine hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, r⟩ ↦ ?_
    dsimp only [g₀]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    have hle : (#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ m + 2)) : ℝ) ≤
        (Fintype.card r.Partition : ℝ) := by
      exact_mod_cast card_restricted_le r _
    calc (#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ m + 2)) : ℝ) * ‖q * x‖ ^ (m + 2) * ‖q‖ ^ r
        = ‖q * x‖ ^ (m + 2) * ((#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ m + 2)) : ℝ) * ‖q‖ ^ r) := by
          ring
      _ ≤ ‖q * x‖ ^ (m + 2) * ((Fintype.card r.Partition : ℝ) * ‖q‖ ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg _) _))
            (pow_nonneg (norm_nonneg _) _)
  have hT_sum : Summable (F ∘ zerosSplitEquiv.symm) :=
    zerosSplitEquiv.symm.summable_iff.mpr hF_sum
  have hT_val : ∀ mr : ℕ × ℕ,
      (∑' p₀ : ↥(restricted mr.2 (fun a ↦ 2 ≤ a ∧ a ≤ mr.1 + 2)),
        F (zerosSplitEquiv.symm ⟨mr, p₀⟩)) = g₀ mr := by
    intro ⟨m, r⟩
    have hconst : ∀ p₀ : ↥(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ m + 2)),
        F (zerosSplitEquiv.symm ⟨(m, r), p₀⟩) = (q * x) ^ (m + 2) * q ^ r := fun ⟨p₀, hp₀⟩ ↦ by
      have hp₀' := mem_restricted.mp hp₀
      let p : (m + 1 + r + 1).Partition :=
        { parts := (m + 2) ::ₘ p₀.parts
          parts_pos := fun ha ↦ by
            rcases Multiset.mem_cons.mp ha with rfl | ha'
            · omega
            · exact p₀.parts_pos ha'
          parts_sum := by rw [Multiset.sum_cons, p₀.parts_sum]; omega }
      have hp_ones : p.onesCount = 0 := by
        rw [onesCount_def, Multiset.count_eq_zero]
        intro h1
        rcases Multiset.mem_cons.mp h1 with h | h
        · omega
        · exact absurd (hp₀' 1 h).1 (by omega)
      have hmax : p.largestPart = m + 2 := by
        refine (p.largestPart_eq_iff (by omega)).mpr ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
        rcases Multiset.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact (hp₀' a ha').2
      have hcr : p.crank = ((m + 2 : ℕ) : ℤ) := by
        rw [crank_def, ite_eq_left hp_ones, hmax]
      change x ^ p.crank * q ^ (m + 1 + r + 1) = (q * x) ^ (m + 2) * q ^ r
      rw [hcr, zpow_natCast, show m + 1 + r + 1 = (m + 2) + r by omega, pow_add, mul_pow]
      ring
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    simp only [g₀, mul_assoc]
  have htail_eq :
      (∑' n : ℕ, (∑ p ∈ onesCountFilter (n + 1) 0, x ^ p.crank) * q ^ (n + 1)) =
        ∑' m : ℕ, (1 - q) * ((q * x) ^ (m + 2) / TauCeti.qPochhammer q q (m + 2)) := by
    calc (∑' n : ℕ, (∑ p ∈ onesCountFilter (n + 1) 0, x ^ p.crank) * q ^ (n + 1))
        = ∑' n : ℕ, ∑' p : ↥(onesCountFilter (n + 1) 0), F ⟨n, p⟩ := by
          refine tsum_congr fun n ↦ ?_
          rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_mul]
          exact (Finset.sum_attach (onesCountFilter (n + 1) 0)
            fun p ↦ x ^ p.crank * q ^ (n + 1)).symm
      _ = ∑' np : (Σ n : ℕ, ↥(onesCountFilter (n + 1) 0)), F np :=
          (hF_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
      _ = ∑' y, (F ∘ zerosSplitEquiv.symm) y := (zerosSplitEquiv.symm.tsum_eq F).symm
      _ = ∑' mr : ℕ × ℕ, ∑' p₀, F (zerosSplitEquiv.symm ⟨mr, p₀⟩) :=
          hT_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable
      _ = ∑' mr : ℕ × ℕ, g₀ mr := tsum_congr hT_val
      _ = ∑' m : ℕ, ∑' r : ℕ, g₀ (m, r) := hg₀_norm.of_norm.tsum_prod' fun m ↦ by
          refine (hg₀_norm.of_norm.prod_factor m)
      _ = ∑' m : ℕ, (q * x) ^ (m + 2) *
            ∑' r : ℕ, (#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ m + 2)) : ℂ) * q ^ r := by
          refine tsum_congr fun m ↦ ?_
          rw [← tsum_mul_left]
          refine tsum_congr fun r ↦ ?_
          dsimp only [g₀]; ring
      _ = ∑' m : ℕ, (q * x) ^ (m + 2) * ((1 - q) / TauCeti.qPochhammer q q (m + 2)) := by
          refine tsum_congr fun m ↦ ?_
          rw [tsum_restricted_Icc_two hq (by omega)]
      _ = ∑' m : ℕ, (1 - q) * ((q * x) ^ (m + 2) / TauCeti.qPochhammer q q (m + 2)) := by
          refine tsum_congr fun m ↦ by ring
  have heuler :
      ∑' m : ℕ, (q * x) ^ m / TauCeti.qPochhammer q q m =
        1 / TauCeti.qPochhammerInf (q * x) q :=
    QCalculus.tsum_inv_qPochhammer_mul_pow hq hqx
  have heuler_summ : Summable fun m : ℕ ↦ (q * x) ^ m / TauCeti.qPochhammer q q m :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hqx).summable
  have heuler_split :
      (1 : ℂ) + (q * x) / (1 - q) +
          ∑' m : ℕ, (q * x) ^ (m + 2) / TauCeti.qPochhammer q q (m + 2) =
        1 / TauCeti.qPochhammerInf (q * x) q := by
    rw [← heuler, heuler_summ.tsum_eq_zero_add]
    have hs1 : Summable fun m : ℕ ↦ (q * x) ^ (m + 1) / TauCeti.qPochhammer q q (m + 1) :=
      heuler_summ.comp_injective Nat.succ_injective
    rw [hs1.tsum_eq_zero_add]
    simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, zero_add, pow_one,
      TauCeti.qPochhammer_one]
    ring
  have h1q : 1 - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  have heuler_mul := congrArg (fun z : ℂ ↦ (1 - q) * z) heuler_split
  rw [mul_add, mul_add, mul_one, mul_div_cancel₀ _ h1q, mul_one_div] at heuler_mul
  rw [houter.tsum_eq_zero_add, h0_term, htail_eq, tsum_mul_left]
  linear_combination heuler_mul

private def posOnesSplitEquiv (k : ℕ) :
    (Σ n : ℕ, ↥(onesCountFilter n (k + 1))) ≃
      Σ rs : ℕ × ℕ,
        ↥(restricted rs.1 (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)) ×
          ↥(restricted rs.2 (fun a ↦ k + 1 < a)) where
  toFun np :=
    let p := np.2.val
    have hones : p.parts.count 1 = k + 1 := by
      simpa [onesCount_def] using mem_onesCountFilter.mp np.2.property
    let m₁ := p.parts.filter fun a ↦ 2 ≤ a ∧ a ≤ k + 1
    let m₂ := p.parts.filter fun a ↦ k + 1 < a
    have hparts_eq : p.parts = Multiset.replicate (k + 1) 1 + m₁ + m₂ := by
      ext a
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
        Multiset.count_replicate]
      rcases (by omega : a = 0 ∨ a = 1 ∨ (2 ≤ a ∧ a ≤ k + 1) ∨ k + 1 < a) with
        rfl | rfl | ha | ha
      · have h0 : p.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
          have := p.parts_pos hm; omega
        simp [h0]
      · simp [hones]
      · have ha1 : (1 : ℕ) ≠ a := by omega
        have ha2 : ¬ k + 1 < a := by omega
        simp [ha1, ha, ha2]
      · have ha1 : (1 : ℕ) ≠ a := by omega
        have ha2 : ¬ (2 ≤ a ∧ a ≤ k + 1) := by omega
        simp [ha1, ha2, ha]
    let p₁ : m₁.sum.Partition :=
      { parts := m₁
        parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
        parts_sum := rfl }
    let p₂ : m₂.sum.Partition :=
      { parts := m₂
        parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
        parts_sum := rfl }
    ⟨(m₁.sum, m₂.sum),
      (⟨p₁, mem_restricted.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩,
       ⟨p₂, mem_restricted.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2⟩)⟩
  invFun rsp :=
    let r := rsp.1.1
    let s := rsp.1.2
    let p₁ := rsp.2.1.val
    let p₂ := rsp.2.2.val
    have hp₁ := mem_restricted.mp rsp.2.1.property
    have hp₂ := mem_restricted.mp rsp.2.2.property
    let parts := Multiset.replicate (k + 1) 1 + p₁.parts + p₂.parts
    let p : (k + 1 + r + s).Partition :=
      { parts := parts
        parts_pos := fun ha ↦ by
          simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at ha
          rcases ha with (⟨_, rfl⟩ | ha) | ha
          · exact Nat.one_pos
          · exact p₁.parts_pos ha
          · exact p₂.parts_pos ha
        parts_sum := by
          simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
            p₁.parts_sum, p₂.parts_sum]
          omega }
    have hp_ones : p.onesCount = k + 1 := by
      have h1 : (1 : ℕ) ∉ p₁.parts := fun hm ↦ by have := (hp₁ 1 hm).1; omega
      have h2 : (1 : ℕ) ∉ p₂.parts := fun hm ↦ by have := hp₂ 1 hm; omega
      rw [onesCount_def]
      change parts.count 1 = k + 1
      simp [parts, Multiset.count_add, Multiset.count_eq_zero.mpr h1,
        Multiset.count_eq_zero.mpr h2]
    ⟨k + 1 + r + s, ⟨p, mem_onesCountFilter.mpr hp_ones⟩⟩
  left_inv np := by
    rcases np with ⟨n, ⟨p, hp⟩⟩
    have hones : p.parts.count 1 = k + 1 := by
      simpa [onesCount_def] using mem_onesCountFilter.mp hp
    let m₁ := p.parts.filter fun a ↦ 2 ≤ a ∧ a ≤ k + 1
    let m₂ := p.parts.filter fun a ↦ k + 1 < a
    have hparts_eq : p.parts = Multiset.replicate (k + 1) 1 + m₁ + m₂ := by
      ext a
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
        Multiset.count_replicate]
      rcases (by omega : a = 0 ∨ a = 1 ∨ (2 ≤ a ∧ a ≤ k + 1) ∨ k + 1 < a) with
        rfl | rfl | ha | ha
      · have h0 : p.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun hm ↦ by
          have := p.parts_pos hm; omega
        simp [h0]
      · simp [hones]
      · have ha1 : (1 : ℕ) ≠ a := by omega
        have ha2 : ¬ k + 1 < a := by omega
        simp [ha1, ha, ha2]
      · have ha1 : (1 : ℕ) ≠ a := by omega
        have ha2 : ¬ (2 ≤ a ∧ a ≤ k + 1) := by omega
        simp [ha1, ha2, ha]
    have hsum : k + 1 + m₁.sum + m₂.sum = n := by
      have hs := congrArg Multiset.sum hparts_eq
      rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        p.parts_sum] at hs
      exact hs.symm
    exact Sigma.ext hsum (onesCountFilter_subtype_heq hsum hparts_eq.symm)
  right_inv rsp := by
    rcases rsp with ⟨⟨r, s⟩, ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩⟩
    have hp₁' := mem_restricted.mp hp₁
    have hp₂' := mem_restricted.mp hp₂
    let parts := Multiset.replicate (k + 1) 1 + p₁.parts + p₂.parts
    have hm₁ : parts.filter (fun a ↦ 2 ≤ a ∧ a ≤ k + 1) = p₁.parts := by
      ext a
      rw [Multiset.count_filter]
      split_ifs with ha
      · have hnot0 : a ≠ 1 := by omega
        have hnot2 : a ∉ p₂.parts := fun hm ↦ by have := hp₂' a hm; omega
        change (parts.count a) = p₁.parts.count a
        rw [show parts = Multiset.replicate (k + 1) 1 + p₁.parts + p₂.parts from rfl,
          Multiset.count_add, Multiset.count_add, Multiset.count_replicate, ite_eq_right hnot0.symm,
          zero_add, Multiset.count_eq_zero.mpr hnot2, add_zero]
      · exact (Multiset.count_eq_zero.mpr fun hm ↦ ha (hp₁' a hm)).symm
    have hm₂ : parts.filter (fun a ↦ k + 1 < a) = p₂.parts := by
      ext a
      rw [Multiset.count_filter]
      split_ifs with ha
      · have hnot0 : a ≠ 1 := by omega
        have hnot1 : a ∉ p₁.parts := fun hm ↦ by have := (hp₁' a hm).2; omega
        change (parts.count a) = p₂.parts.count a
        rw [show parts = Multiset.replicate (k + 1) 1 + p₁.parts + p₂.parts from rfl,
          Multiset.count_add, Multiset.count_add, Multiset.count_replicate, ite_eq_right hnot0.symm,
          zero_add, Multiset.count_eq_zero.mpr hnot1, zero_add]
      · exact (Multiset.count_eq_zero.mpr fun hm ↦ ha (hp₂' a hm)).symm
    have hr : (parts.filter (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)).sum = r := by
      rw [hm₁, p₁.parts_sum]
    have hs : (parts.filter (fun a ↦ k + 1 < a)).sum = s := by
      rw [hm₂, p₂.parts_sum]
    refine Sigma.ext (Prod.ext hr hs) ?_
    exact restricted_prod_subtype_heq hr hs hm₁ hm₂

private lemma tsum_onesCount_succ {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) (k : ℕ) :
    (∑' n : ℕ, (∑ p ∈ onesCountFilter n (k + 1), x ^ p.crank) * q ^ n) =
      ((1 - q) / TauCeti.qPochhammerInf (q * x) q) *
        (TauCeti.qPochhammer (q * x) q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
          (q * x⁻¹) ^ (k + 1)) := by
  have hRsum := summable_card_mul_max_norm_crank hq hqx hqxinv
  let F : (Σ n : ℕ, ↥(onesCountFilter n (k + 1))) → ℂ := fun np ↦ x ^ np.2.val.crank * q ^ np.1
  have hF_norm : Summable fun np ↦ ‖F np‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    refine hRsum.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_attach (onesCountFilter n (k + 1)) fun p ↦ ‖x ^ p.crank * q ^ n‖]
    exact sum_onesCountFilter_norm_le n (k + 1)
  have hF_sum : Summable F := hF_norm.of_norm
  have hT_sum : Summable (F ∘ (posOnesSplitEquiv k).symm) :=
    (posOnesSplitEquiv k).symm.summable_iff.mpr hF_sum
  let a : ℕ → ℂ := fun r ↦ (#(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)) : ℂ) * q ^ r
  let b : ℕ → ℂ := fun s ↦ (∑ p₂ ∈ restricted s (k + 1 < ·), x ^ p₂.parts.card) * q ^ s
  have ha_norm : Summable fun r ↦ ‖a r‖ := summable_norm_restricted hq _
  have hb_norm : Summable fun s ↦ ‖b s‖ := summable_norm_partCard hq hqx _
  have hprod_norm : Summable fun rs : ℕ × ℕ ↦ ‖(q * x⁻¹) ^ (k + 1) * (a rs.1 * b rs.2)‖ := by
    have h0 := (summable_mul_of_summable_norm ha_norm hb_norm).norm.mul_left ‖(q * x⁻¹) ^ (k + 1)‖
    refine h0.congr fun rs ↦ ?_
    simp only [norm_mul]
  have hT_val : ∀ rs : ℕ × ℕ,
      (∑' pair : ↥(restricted rs.1 (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)) ×
          ↥(restricted rs.2 (fun a ↦ k + 1 < a)),
        F ((posOnesSplitEquiv k).symm ⟨rs, pair⟩)) = (q * x⁻¹) ^ (k + 1) * (a rs.1 * b rs.2) := by
    intro ⟨r, s⟩
    have hterm :
        ∀ p₁ : ↥(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)),
        ∀ p₂ : ↥(restricted s (fun a ↦ k + 1 < a)),
          F ((posOnesSplitEquiv k).symm ⟨(r, s), (p₁, p₂)⟩) =
            (q * x⁻¹) ^ (k + 1) * (q ^ r * (x ^ p₂.val.parts.card * q ^ s)) := by
      intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      have hp₁' := mem_restricted.mp hp₁
      have hp₂' := mem_restricted.mp hp₂
      let parts := Multiset.replicate (k + 1) 1 + p₁.parts + p₂.parts
      let p : (k + 1 + r + s).Partition :=
        { parts := parts
          parts_pos := fun ha ↦ by
            simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at ha
            rcases ha with (⟨_, rfl⟩ | ha) | ha
            · exact Nat.one_pos
            · exact p₁.parts_pos ha
            · exact p₂.parts_pos ha
          parts_sum := by
            simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
              p₁.parts_sum, p₂.parts_sum] }
      have hp_ones : p.onesCount = k + 1 := by
        have h1 : (1 : ℕ) ∉ p₁.parts := fun hm ↦ by have := (hp₁' 1 hm).1; omega
        have h2 : (1 : ℕ) ∉ p₂.parts := fun hm ↦ by have := hp₂' 1 hm; omega
        rw [onesCount_def]
        change parts.count 1 = k + 1
        simp [parts, Multiset.count_add, Multiset.count_eq_zero.mpr h1,
          Multiset.count_eq_zero.mpr h2]
      have hgt : p.gtOnesCount = p₂.parts.card := by
        rw [gtOnesCount_def, hp_ones]
        have hf0 : (Multiset.replicate (k + 1) 1).filter (k + 1 < ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun a ha ↦ by
            rcases Multiset.mem_replicate.mp ha with ⟨_, rfl⟩; omega
        have hf1 : p₁.parts.filter (k + 1 < ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun a ha ↦ by have := (hp₁' a ha).2; omega
        have hf2 : p₂.parts.filter (k + 1 < ·) = p₂.parts :=
          Multiset.filter_eq_self.mpr fun a ha ↦ hp₂' a ha
        change (parts.filter (k + 1 < ·)).card = p₂.parts.card
        rw [show parts = Multiset.replicate (k + 1) 1 + p₁.parts + p₂.parts from rfl,
          Multiset.filter_add, Multiset.filter_add, hf0, hf1, hf2, zero_add, zero_add]
      have hcr : p.crank = (p₂.parts.card : ℤ) - ((k + 1 : ℕ) : ℤ) := by
        rw [crank_def, ite_eq_right (by omega), hgt, hp_ones]
      change x ^ p.crank * q ^ (k + 1 + r + s) =
        (q * x⁻¹) ^ (k + 1) * (q ^ r * (x ^ p₂.parts.card * q ^ s))
      rw [hcr, zpow_sub₀ hx, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow,
        pow_add, pow_add, mul_pow]
      ring
    rw [tsum_fintype, Fintype.sum_prod_type]
    have heq :
        (∑ p₁ : ↥(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)),
          ∑ p₂ : ↥(restricted s (fun a ↦ k + 1 < a)),
            F ((posOnesSplitEquiv k).symm ⟨(r, s), (p₁, p₂)⟩)) =
          ∑ p₁ : ↥(restricted r (fun a ↦ 2 ≤ a ∧ a ≤ k + 1)),
            ∑ p₂ : ↥(restricted s (fun a ↦ k + 1 < a)),
              (q * x⁻¹) ^ (k + 1) * (q ^ r * (x ^ p₂.val.parts.card * q ^ s)) := by
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ hterm p₁ p₂
    rw [heq]
    simp only [Finset.sum_const, Finset.univ_eq_attach, Finset.card_attach, nsmul_eq_mul]
    rw [Finset.sum_attach (restricted s (k + 1 < ·))
      fun p₂ ↦ (q * x⁻¹) ^ (k + 1) * (q ^ r * (x ^ p₂.parts.card * q ^ s))]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, a, b]
    ring
  calc (∑' n : ℕ, (∑ p ∈ onesCountFilter n (k + 1), x ^ p.crank) * q ^ n)
      = ∑' n : ℕ, ∑' p : ↥(onesCountFilter n (k + 1)), F ⟨n, p⟩ := by
        refine tsum_congr fun n ↦ ?_
        rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_mul]
        exact (Finset.sum_attach (onesCountFilter n (k + 1))
          fun p ↦ x ^ p.crank * q ^ n).symm
    _ = ∑' np : (Σ n : ℕ, ↥(onesCountFilter n (k + 1))), F np :=
        (hF_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
    _ = ∑' y, (F ∘ (posOnesSplitEquiv k).symm) y := ((posOnesSplitEquiv k).symm.tsum_eq F).symm
    _ = ∑' rs : ℕ × ℕ, ∑' pair, F ((posOnesSplitEquiv k).symm ⟨rs, pair⟩) :=
        hT_sum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable
    _ = ∑' rs : ℕ × ℕ, (q * x⁻¹) ^ (k + 1) * (a rs.1 * b rs.2) := tsum_congr hT_val
    _ = (q * x⁻¹) ^ (k + 1) * ∑' rs : ℕ × ℕ, a rs.1 * b rs.2 := tsum_mul_left
    _ = (q * x⁻¹) ^ (k + 1) * ((∑' r : ℕ, a r) * ∑' s : ℕ, b s) := by
        rw [tsum_mul_tsum_of_summable_norm ha_norm hb_norm]
    _ = (q * x⁻¹) ^ (k + 1) *
          (((1 - q) / TauCeti.qPochhammer q q (k + 1)) *
            (TauCeti.qPochhammer (q * x) q (k + 1) / TauCeti.qPochhammerInf (q * x) q)) := by
        rw [tsum_restricted_Icc_two hq (by omega), tsum_restricted_gt hq hqx (k + 1)]
    _ = ((1 - q) / TauCeti.qPochhammerInf (q * x) q) *
          (TauCeti.qPochhammer (q * x) q (k + 1) / TauCeti.qPochhammer q q (k + 1) *
            (q * x⁻¹) ^ (k + 1)) := by ring

/-! ### Garvan's Analytic Generating Function Identity -/

/-- **Garvan's crank generating function**: for $q, x \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$x \ne 0$, $\lVert q x \rVert < 1$, and $\lVert q x^{-1} \rVert < 1$,
$$(x - 1) q + \sum_{n = 0}^\infty \left(\sum_{p \vdash n} x^{\mathrm{crank}(p)}\right) q^n
  = \frac{(q; q)_\infty}{(q x; q)_\infty (q x^{-1}; q)_\infty}.$$ -/
theorem garvan_crank_genFun {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    (x - 1) * q + ∑' n : ℕ, (∑ p : n.Partition, x ^ p.crank) * q ^ n =
      TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (q * x⁻¹) q) := by
  set R : ℝ := max ‖q‖ (max ‖q * x‖ ‖q * x⁻¹‖)
  have hR0 : 0 ≤ R := (norm_nonneg q).trans (le_max_left _ _)
  have hRsum : Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * R ^ n :=
    summable_card_mul_max_norm_crank hq hqx hqxinv
  let f : ℕ → ℕ → ℂ := fun n k ↦
    (∑ p ∈ onesCountFilter n k, x ^ p.crank) * q ^ n
  have hrow_sum : ∀ n : ℕ,
      (∑' k : ℕ, f n k) = (∑ p : n.Partition, x ^ p.crank) * q ^ n := by
    intro n
    have hf0 : ∀ k ∉ Finset.Iic n, f n k = 0 := fun k hk ↦ by
      simp [f, onesCountFilter_eq_empty_of_lt (not_le.mp (Finset.mem_Iic.not.mp hk))]
    rw [tsum_eq_sum hf0, ← Finset.sum_mul]
    congr 1
    change (∑ i ∈ Finset.Iic n, ∑ p ∈ (Finset.univ : Finset n.Partition) with p.onesCount = i,
      x ^ p.crank) = ∑ p : n.Partition, x ^ p.crank
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (fun p _ ↦ Finset.mem_Iic.mpr (onesCount_le_weight p))
      fun p : n.Partition ↦ x ^ p.crank
  have hf_norm_row : ∀ n : ℕ, ∑ k ∈ Finset.Iic n, ‖f n k‖ ≤
      (Fintype.card n.Partition : ℝ) * R ^ n := by
    intro n
    calc ∑ k ∈ Finset.Iic n, ‖(∑ p ∈ onesCountFilter n k, x ^ p.crank) * q ^ n‖
        = ∑ k ∈ Finset.Iic n, ‖∑ p ∈ onesCountFilter n k, x ^ p.crank * q ^ n‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
      _ ≤ ∑ k ∈ Finset.Iic n, ∑ p ∈ onesCountFilter n k, ‖x ^ p.crank * q ^ n‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ p : n.Partition, ‖x ^ p.crank * q ^ n‖ :=
          Finset.sum_fiberwise_of_maps_to (fun p _ ↦ Finset.mem_Iic.mpr (onesCount_le_weight p)) _
      _ ≤ ∑ _p : n.Partition, R ^ n := Finset.sum_le_sum fun p _ ↦ crank_norm_mul_pow_le p
      _ = (Fintype.card n.Partition : ℝ) * R ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf_norm : Summable fun nk : ℕ × ℕ ↦ ‖f nk.1 nk.2‖ := by
    refine summable_of_sum_le (c := ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * R ^ n)
      (fun _ ↦ norm_nonneg _) fun u ↦ ?_
    set N := max ((u.image Prod.fst).sup id) ((u.image Prod.snd).sup id)
    have hsub : u ⊆ Finset.Iic N ×ˢ Finset.Iic N := by
      intro ⟨n, k⟩ hnk
      have hn : n ≤ (u.image Prod.fst).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(n, k), hnk, rfl⟩)
      have hk : k ≤ (u.image Prod.snd).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(n, k), hnk, rfl⟩)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Iic.mpr (hn.trans (le_max_left _ _)),
         Finset.mem_Iic.mpr (hk.trans (le_max_right _ _))⟩
    have hsum_box :
        ∑ nk ∈ Finset.Iic N ×ˢ Finset.Iic N, ‖f nk.1 nk.2‖ ≤
          ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * R ^ n := by
      rw [Finset.sum_product]
      calc ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Iic N, ‖f n k‖
          = ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Iic n, ‖f n k‖ := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hnN : n ≤ N := Finset.mem_Iic.mp hn
            refine (Finset.sum_subset (Finset.Iic_subset_Iic.mpr hnN) fun k _ hk ↦ ?_).symm
            simp [f, onesCountFilter_eq_empty_of_lt (not_le.mp (Finset.mem_Iic.not.mp hk))]
        _ ≤ ∑ n ∈ Finset.Iic N, (Fintype.card n.Partition : ℝ) * R ^ n :=
            Finset.sum_le_sum fun n _ ↦ hf_norm_row n
        _ ≤ ∑' n : ℕ, (Fintype.card n.Partition : ℝ) * R ^ n :=
            hRsum.sum_le_tsum (Finset.Iic N) fun n _ ↦
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR0 _)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans hsum_box
  have hf_sum : Summable (Function.uncurry f) := hf_norm.of_norm
  have hcol_sum : Summable fun k : ℕ ↦ ∑' n : ℕ, f n k := hf_sum.prod_symm.prod
  have hqb_sum : Summable fun k : ℕ ↦
      TauCeti.qPochhammer (q * x) q k / TauCeti.qPochhammer q q k * (q * x⁻¹) ^ k :=
    QCalculus.summable_qBinomial_term (q * x) hq hqxinv
  set C : ℂ := (1 - q) / TauCeti.qPochhammerInf (q * x) q
  have hsplit_col :
      (x - 1) * q + ∑' k : ℕ, ∑' n : ℕ, f n k =
        C * ∑' k : ℕ,
          TauCeti.qPochhammer (q * x) q k / TauCeti.qPochhammer q q k * (q * x⁻¹) ^ k := by
    rw [hcol_sum.tsum_eq_zero_add, ← add_assoc,
      tsum_onesCount_zero hq hqx hqxinv, hqb_sum.tsum_eq_zero_add, mul_add]
    congr 1
    · simp [C]
    · rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      exact tsum_onesCount_succ hq hx hqx hqxinv k
  calc (x - 1) * q + ∑' n : ℕ, (∑ p : n.Partition, x ^ p.crank) * q ^ n
      = (x - 1) * q + ∑' n : ℕ, ∑' k : ℕ, f n k := by simp_rw [hrow_sum]
    _ = (x - 1) * q + ∑' k : ℕ, ∑' n : ℕ, f n k := by rw [hf_sum.tsum_comm]
    _ = C * ∑' k : ℕ,
          TauCeti.qPochhammer (q * x) q k / TauCeti.qPochhammer q q k * (q * x⁻¹) ^ k := hsplit_col
    _ = C * (TauCeti.qPochhammerInf (q * x * (q * x⁻¹)) q /
          TauCeti.qPochhammerInf (q * x⁻¹) q) := by
        rw [QCalculus.tsum_qBinomial (q * x) hq hqxinv]
    _ = TauCeti.qPochhammerInf q q /
          (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (q * x⁻¹) q) := by
        have hqx_eq : q * x * (q * x⁻¹) = q * q := by field_simp [hx]
        have hmul : (1 - q) * TauCeti.qPochhammerInf (q * q) q = TauCeti.qPochhammerInf q q :=
          (TauCeti.qPochhammerInf_eq_mul_shift hq q).symm
        dsimp only [C]
        rw [hqx_eq]
        calc (1 - q) / TauCeti.qPochhammerInf (q * x) q *
              (TauCeti.qPochhammerInf (q * q) q / TauCeti.qPochhammerInf (q * x⁻¹) q)
            = ((1 - q) * TauCeti.qPochhammerInf (q * q) q) /
                (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (q * x⁻¹) q) := by
              ring
          _ = TauCeti.qPochhammerInf q q /
                (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (q * x⁻¹) q) := by
              rw [hmul]

/-- **Garvan's crank generating function** (signed-count $C(m, n)$ form): for $q, x \in \mathbb{C}$
with $\lVert q \rVert < 1$, $x \ne 0$, $\lVert q x \rVert < 1$, and $\lVert q x^{-1} \rVert < 1$,
$$\sum_{n = 0}^\infty \left(\sum_{m = -n}^n C(m, n)\, x^m\right) q^n
  = \frac{(q; q)_\infty}{(q x; q)_\infty (q x^{-1}; q)_\infty}.$$ -/
theorem crankCount_genFun {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    ∑' n : ℕ, (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n =
      TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf (q * x) q * TauCeti.qPochhammerInf (q * x⁻¹) q) := by
  let g₁ : ℕ → ℂ := fun n ↦
    (∑ m ∈ Finset.Icc (-(n : ℤ)) n, (crankCount m n : ℂ) * x ^ m) * q ^ n
  let g₂ : ℕ → ℂ := fun n ↦ (∑ p : n.Partition, x ^ p.crank) * q ^ n
  have hs₁ : Summable g₁ := summable_crankCountGenTerm hq hqx hqxinv
  have hs₂ : Summable g₂ := summable_crankGenTerm hq hqx hqxinv
  have hs₁' : Summable fun n ↦ g₁ (n + 1) := hs₁.comp_injective Nat.succ_injective
  have hs₂' : Summable fun n ↦ g₂ (n + 1) := hs₂.comp_injective Nat.succ_injective
  have htail : ∑' n : ℕ, g₁ (n + 2) = ∑' n : ℕ, g₂ (n + 2) :=
    tsum_congr fun n ↦ by simp only [g₁, g₂, sum_Icc_crankCount_eq (by omega : n + 2 ≠ 1) x]
  have h0 : g₁ 0 = g₂ 0 := by
    simp only [g₁, g₂, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      crankCount_zero, ↓reduceIte, Int.cast_one, zpow_zero, pow_zero, mul_one,
      Finset.univ_unique, crank_zero]
  have h1 : g₁ 1 = (x - 1) * q + g₂ 1 := by
    have hicc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    have hp1 : (indiscrete 1).crank = -1 := by simp
    simp only [g₁, g₂, hicc]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      crankCount_neg_one_one, crankCount_zero_one, crankCount_one_one, Finset.univ_unique,
      Finset.sum_singleton]
    have hdef : default = indiscrete 1 := Subsingleton.elim _ _
    rw [hdef, hp1]
    simp only [Int.cast_one, Int.cast_neg, pow_one, zpow_neg, zpow_one, zpow_zero, mul_one]
    ring
  have hsum_eq : ∑' n : ℕ, g₁ n = (x - 1) * q + ∑' n : ℕ, g₂ n := by
    rw [hs₁.tsum_eq_zero_add, hs₁'.tsum_eq_zero_add, hs₂.tsum_eq_zero_add, hs₂'.tsum_eq_zero_add,
      h0, h1, htail]
    ring
  rw [hsum_eq, garvan_crank_genFun hq hx hqx hqxinv]

/-- Infinite-product form of **Garvan's crank generating function**: for $q, x \in \mathbb{C}$ with
$\lVert q \rVert < 1$, $x \ne 0$, $\lVert q x \rVert < 1$, and $\lVert q x^{-1} \rVert < 1$,
$$(x - 1) q + \sum_{n = 0}^\infty \left(\sum_{p \vdash n} x^{\mathrm{crank}(p)}\right) q^n
  = \frac{\prod_{k = 0}^\infty (1 - q^{k + 1})}
    {\left(\prod_{k = 0}^\infty (1 - q x q^k)\right)
     \left(\prod_{k = 0}^\infty (1 - q x^{-1} q^k)\right)}.$$ -/
theorem garvan_crank_genFun_prod {q x : ℂ} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hqx : ‖q * x‖ < 1) (hqxinv : ‖q * x⁻¹‖ < 1) :
    (x - 1) * q + ∑' n : ℕ, (∑ p : n.Partition, x ^ p.crank) * q ^ n =
      (∏' k : ℕ, (1 - q ^ (k + 1))) /
        ((∏' k : ℕ, (1 - q * x * q ^ k)) * ∏' k : ℕ, (1 - q * x⁻¹ * q ^ k)) := by
  rw [garvan_crank_genFun hq hx hqx hqxinv, QSeries.qPochhammerInf_self_eq_tprod hq,
    QSeries.qPochhammerInf_eq_tprod (q * x) hq, QSeries.qPochhammerInf_eq_tprod (q * x⁻¹) hq]

/-! ### Concrete Specialization and Non-Vacuity Witnesses -/

/-- Concrete witnesses for Garvan's crank generating function: specialization at `(q, x) = (1/2, 1)`
recovering Euler's partition generating function and nontrivial nonvanishing evaluation at
`(q, x) = (1/4, 2)`. -/
theorem garvan_crank_gf_witnesses :
    (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * (1 / 2 : ℂ) ^ n =
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2))⁻¹) ∧
    ((2 - 1 : ℂ) * (1 / 4 : ℂ) +
        ∑' n : ℕ, (∑ p : n.Partition, (2 : ℂ) ^ p.crank) * (1 / 4 : ℂ) ^ n =
      TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) /
        (TauCeti.qPochhammerInf (1 / 2) (1 / 4) * TauCeti.qPochhammerInf (1 / 8) (1 / 4))) ∧
    (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 4) /
      (TauCeti.qPochhammerInf (1 / 2) (1 / 4) * TauCeti.qPochhammerInf (1 / 8) (1 / 4)) ≠ 0) := by
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h14 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have h18 : ‖(1 / 8 : ℂ)‖ < 1 := by norm_num
  have hne12 : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h12 h12
  have hspec1 := garvan_crank_genFun (q := (1 / 2 : ℂ)) (x := 1) h12 one_ne_zero
    (by norm_num) (by norm_num)
  simp only [sub_self, zero_mul, zero_add, one_zpow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, inv_one] at hspec1
  rw [div_mul_cancel_right₀ hne12] at hspec1
  have hspec2 := garvan_crank_genFun (q := (1 / 4 : ℂ)) (x := 2) h14 (by norm_num)
    (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℂ) * 2 = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) * 2⁻¹ = 1 / 8 by norm_num] at hspec2
  refine ⟨hspec1, hspec2, div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h14 h14)
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h14 h12)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one h14 h18))⟩

end Nat.Partition
