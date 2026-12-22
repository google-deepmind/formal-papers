module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# $\ell$-Regular Partitions, Pentagonal Reciprocity, and Analytic Generating Functions

Enumerative foundations and generating functions for $\ell$-regular partitions ($b_\ell(n)$,
partitions with no part divisible by $\ell$) on `Nat.Partition`, formal infinite products and
pentagonal reciprocity in `PowerSeries.WithPiTopology`, and analytic unit-disc evaluations in terms
of `TauCeti.qPochhammerInf` for `partitionSeries`, `regularPartitionSeries`, `podSeries`,
`distinctsSeries`, and `overpartitionSeries`.

## Main declarations

- `Nat.Partition.regularPartitions`, `Nat.Partition.regularPartitionCount`,
  `Nat.Partition.regularPartitionSeries` (with API and general non-vacuity witness for `2 ≤ l`).
- `Nat.Partition.hasProd_regularPartitionSeries`,
  `Nat.Partition.hasProd_regularPartitionSeries_of_ne_zero`,
  `Nat.Partition.regularPartitionSeries_mul_pentagonalSeries`,
  `Nat.Partition.regularPartitionSeries_eq_expand_mul_partitionSeries`,
  `Nat.Partition.regularPartitionSeries_eq_tprod`,
  `Nat.Partition.regularPartitionSeries_eq_tprod_inv`,
  `Nat.Partition.sum_Icc_pentagonal_regularPartitionCount`.
- `Nat.Partition.hasSum_restricted_eval`, `Nat.Partition.summable_norm_restricted_eval`,
  `Nat.Partition.hasSum_restricted_eval_norm_lt_one`, `Nat.Partition.hasSum_partitionSeries_eval`,
  `Nat.Partition.hasSum_regularPartitionSeries_eval`, `Nat.Partition.hasSum_podSeries_eval`,
  `Nat.Partition.hasSum_distinctsSeries_eval`, `Nat.Partition.hasSum_overpartitionSeries_eval`.

## References

* Xiangyu Ding, Lisa Hui Sun, *Truncated theta series from the Bailey lattice*, arXiv:2403.11608
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Private Helpers -/

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem ringInverse_eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = b⁻¹ := by
  have h0 : b.constantCoeff ≠ 0 := fun hc ↦ by
    have h1 := congrArg PowerSeries.constantCoeff h; simp [hc] at h1
  rw [eq_ringInverse_of_mul_eq_one (R := K) h]
  calc a = a * (b * b⁻¹) := by rw [PowerSeries.mul_inv_cancel b h0, mul_one]
    _ = (a * b) * b⁻¹ := (mul_assoc a b _).symm
    _ = b⁻¹ := by rw [h, one_mul]

private theorem tsum_X_pow_eq_ringInverse {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, (X : R⟦X⟧) ^ (m * j)) = Ring.inverse (1 - X ^ m : R⟦X⟧) := by
  symm; refine eq_ringInverse_of_mul_eq_one (R := R) ?_; simp_rw [pow_mul]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp [hm])

private theorem hasProd_one_sub_X_pow_mul_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    (m : ℕ) (hm : m ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (m * (n + 1)) : R⟦X⟧)) (expand m hm (pentagonalSeries R)) :=
  (PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) m hm).congr_fun fun _ ↦ by
      simp [← pow_mul]

private theorem hasProd_partitionSeries_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧)) (partitionSeries R) :=
  (hasProd_partitionSeries R).congr_fun fun n ↦
    (tsum_X_pow_eq_ringInverse (Nat.succ_ne_zero n)).symm

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem card_eq_one_zero (s : Finset (Nat.Partition 0)) (h : default ∈ s) : s.card = 1 := by
  rw [show s = {default} by ext p; simp [Subsingleton.elim p default, h], Finset.card_singleton]

private theorem mul_succ_sub_one_injective {l : ℕ} (hl : 0 < l) :
    Function.Injective (fun k : ℕ ↦ l * (k + 1) - 1) := fun a b hab ↦ by
  dsimp only at hab
  have ha : 1 ≤ l * (a + 1) := Nat.mul_pos hl (Nat.succ_pos a)
  have hb : 1 ≤ l * (b + 1) := Nat.mul_pos hl (Nat.succ_pos b)
  have heq : l * (a + 1) = l * (b + 1) := by omega
  exact Nat.succ_inj.mp (Nat.mul_left_cancel hl heq)

private theorem not_dvd_succ_of_notMem_range {l i : ℕ}
    (hi : i ∉ Set.range (fun k : ℕ ↦ l * (k + 1) - 1)) : ¬ l ∣ i + 1 := fun ⟨m, hm⟩ ↦ by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp at hm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmpos
    exact hi ⟨k, by dsimp only; rw [← hm]; omega⟩

private theorem one_sub_pow_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) : (1 : 𝕜) - q ^ m ≠ 0 := fun h0 ↦ by
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm
  rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem card_restricted_eq_weightedPartitionCountOn (P : ℕ → Prop) [DecidablePred P]
    (n : ℕ) :
    #(restricted n P) =
      Combinatorics.weightedPartitionCountOn {a | 1 ≤ a ∧ P a} (fun _ ↦ 1) n := by
  let S : Set ℕ := {a | 1 ≤ a ∧ P a}
  suffices hs : (PowerSeries.mk fun m ↦ (#(restricted m P) : ℤ)) =
      PowerSeries.weightedPartitionSeries ℤ (S.indicator (fun _ ↦ 1)) by
    have hcoeff := congrArg (PowerSeries.coeff n) hs
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries,
      ← Combinatorics.weightedPartitionCountOn_def] at hcoeff
    exact Nat.cast_injective hcoeff
  let _ : TopologicalSpace ℤ := ⊥
  have hdisc : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := hasProd_powerSeriesMk_card_restricted ℤ P
  have h2 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (S.indicator (fun _ ↦ 1))
  have hfac : (fun i : ℕ ↦ if P (i + 1) then ∑' j : ℕ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
      fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
          (S.indicator (fun _ ↦ 1) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    ext1 m
    by_cases hm : P (m + 1)
    · have hmem : m + 1 ∈ S := ⟨Nat.succ_pos m, hm⟩
      rw [ite_eq_left hm, Set.indicator_of_mem hmem, pow_one,
        tsum_X_pow_eq_ringInverse m.succ_ne_zero]
      set u := PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero
      have hu : (u : ℤ⟦X⟧) = 1 - X ^ (m + 1) := PowerSeries.val_oneSubXPowUnit _ _
      rw [← hu]
      exact eq_ringInverse_of_mul_eq_one (a := ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) (b := (u : ℤ⟦X⟧))
        (Units.inv_mul u)
    · have hnot : m + 1 ∉ S := fun h ↦ hm h.2
      rw [ite_eq_right hm, Set.indicator_of_notMem hnot, pow_zero, Units.val_one]
  rw [hfac] at h1; exact h1.unique h2

private theorem tprod_one_sub_pow_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) = TauCeti.qPochhammerInf q q := by
  have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1 + 1) := by
    simpa only [← pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - q ^ (n + 1)) hm]
  simp only [zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun n ↦ by rw [pow_succ])

private theorem tprod_one_add_pow_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) = TauCeti.qPochhammerInf (-q) q := by
  have hm : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1 + 1) := by
    simpa only [mul_neg, sub_neg_eq_add, ← pow_succ] using
      TauCeti.multipliable_one_sub_pow_mul hq (-q)
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + q ^ (n + 1)) hm]
  simp only [zero_add, pow_one, sub_neg_eq_add]
  exact congrArg ((1 + q) * ·)
    (tprod_congr fun n ↦ by rw [mul_neg, sub_neg_eq_add, ← pow_succ])

private theorem tprod_one_add_pow_odd_eq_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (2 * n + 1))) = TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hm : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * (n + 1) + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 (-q)).congr fun n ↦ by
      rw [mul_neg, sub_neg_eq_add, ← pow_mul]; ring_nf
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + q ^ (2 * n + 1)) hm]
  simp only [mul_zero, zero_add, pow_one, sub_neg_eq_add]
  exact congrArg ((1 + q) * ·)
    (tprod_congr fun n ↦ by rw [mul_neg, sub_neg_eq_add, ← pow_mul]; ring_nf)

private theorem qPochhammerInf_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) : TauCeti.qPochhammerInf q q ≠ 0 := by
  rw [← tprod_one_sub_pow_eq_qPochhammerInf hq]
  exact TauCeti.tprod_one_sub_pow_ne_zero hq

/-! ### $\ell$-Regular Partitions and Generating Series -/

section RegularPartitions

/-- The finite set of $\ell$-regular partitions of `n` (no part divisible by `l`). -/
def regularPartitions (l n : ℕ) : Finset (Nat.Partition n) :=
  restricted n (fun a ↦ ¬ l ∣ a)

/-- Definitional unfolding of `Nat.Partition.regularPartitions`. -/
theorem regularPartitions_def (l n : ℕ) :
    regularPartitions l n = restricted n (fun a ↦ ¬ l ∣ a) := rfl

@[simp, grind =]
theorem mem_regularPartitions {l n : ℕ} {p : Nat.Partition n} :
    p ∈ regularPartitions l n ↔ ∀ a ∈ p.parts, ¬ l ∣ a := by
  simp [regularPartitions_def, restricted]

/-- The counting function $b_\ell(n)$ of $\ell$-regular partitions of `n`. -/
def regularPartitionCount (l n : ℕ) : ℕ := (regularPartitions l n).card

/-- Definitional unfolding of `Nat.Partition.regularPartitionCount`. -/
theorem regularPartitionCount_def (l n : ℕ) :
    regularPartitionCount l n = (regularPartitions l n).card := rfl

@[simp]
theorem regularPartitionCount_zero (l : ℕ) : regularPartitionCount l 0 = 1 := by
  rw [regularPartitionCount_def, card_eq_one_zero _ (by simp)]

/-- For `l = 1`, `regularPartitionCount 1 n = if n = 0 then 1 else 0`. -/
theorem regularPartitionCount_one_left (n : ℕ) :
    regularPartitionCount 1 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne', regularPartitionCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_regularPartitions] at hp
    have hne : p.parts ≠ 0 := fun h0 ↦ by
      have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    exact hp a ha (one_dvd a)

/-- For `l = 0`, `regularPartitionCount 0 n = Fintype.card n.Partition`. -/
theorem regularPartitionCount_zero_left (n : ℕ) :
    regularPartitionCount 0 n = Fintype.card n.Partition := by
  rw [regularPartitionCount_def, show regularPartitions 0 n = Finset.univ by
    ext p; simp only [mem_regularPartitions, Finset.mem_univ, iff_true, zero_dvd_iff]
    intro a ha; exact (p.parts_pos ha).ne', Finset.card_univ]

/-- For every `l ≠ 1`, `regularPartitionCount l 1 = 1`. -/
theorem regularPartitionCount_one_of_ne_one {l : ℕ} (hl : l ≠ 1) :
    regularPartitionCount l 1 = 1 := by
  rw [regularPartitionCount_def, show regularPartitions l 1 = {default} by
    ext p; simp only [mem_regularPartitions, Finset.mem_singleton, Subsingleton.elim p default]
    rw [iff_true]; intro a ha
    have ha1 : a = 1 := by simpa [partition_one_parts default] using ha
    subst ha1; exact mt Nat.dvd_one.mp hl, Finset.card_singleton]

/-- `2`-regular partitions coincide with odd partitions `odds n`. -/
theorem regularPartitions_two (n : ℕ) : regularPartitions 2 n = odds n := by
  ext p; simp [odds, restricted, even_iff_two_dvd]

/-- Ordinary generating formal power series
$\sum_{n \ge 0} b_\ell(n) X^n \in R\llbracket X \rrbracket$ of $\ell$-regular partitions. -/
noncomputable def regularPartitionSeries (R : Type*) [Semiring R] (l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (regularPartitionCount l n : R)

/-- Definitional unfolding of `Nat.Partition.regularPartitionSeries`. -/
theorem regularPartitionSeries_def (R : Type*) [Semiring R] (l : ℕ) :
    regularPartitionSeries R l = PowerSeries.mk fun n ↦ (regularPartitionCount l n : R) := rfl

@[simp, grind =]
theorem coeff_regularPartitionSeries (R : Type*) [Semiring R] (l n : ℕ) :
    (regularPartitionSeries R l).coeff n = (regularPartitionCount l n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_regularPartitionSeries (R : Type*) [Semiring R] (l : ℕ) :
    (regularPartitionSeries R l).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_regularPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : ℕ) :
    PowerSeries.map f (regularPartitionSeries R l) = regularPartitionSeries S l :=
  PowerSeries.ext fun _ ↦ by simp

/-- At `l = 1`, `regularPartitionSeries R 1 = 1`. -/
theorem regularPartitionSeries_one (R : Type*) [Semiring R] :
    regularPartitionSeries R 1 = 1 := by
  ext n; rw [coeff_regularPartitionSeries, regularPartitionCount_one_left, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- At `l = 0`, `regularPartitionSeries R 0 = partitionSeries R`. -/
theorem regularPartitionSeries_zero (R : Type*) [Semiring R] :
    regularPartitionSeries R 0 = partitionSeries R := by
  ext n; rw [coeff_regularPartitionSeries, regularPartitionCount_zero_left, coeff_partitionSeries]

/-- At `l = 2`, `regularPartitionSeries R 2 = oddsSeries R`. -/
theorem regularPartitionSeries_two (R : Type*) [Semiring R] :
    regularPartitionSeries R 2 = oddsSeries R := by
  ext n; simp [regularPartitionCount_def, regularPartitions_two, oddsSeries_def]

/-- Non-vacuity and non-tautology witness for `regularPartitions l` at `n = l` when `2 ≤ l`:
`[l - 1, 1] ∈ regularPartitions l l` while `indiscrete l ∉ regularPartitions l l`. -/
theorem exists_mem_regularPartitions_and_not {l : ℕ} (hl : 2 ≤ l) :
    (∃ p : Nat.Partition l, p ∈ regularPartitions l l) ∧
      (∃ p : Nat.Partition l, p ∉ regularPartitions l l) := by
  refine ⟨⟨ofList l [l - 1, 1] (fun a ha ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> omega) (by simp; omega), ?_⟩,
    ⟨indiscrete l, ?_⟩⟩
  · simp only [mem_regularPartitions, ofList, Multiset.mem_coe, List.mem_cons,
      List.not_mem_nil, or_false]
    intro a ha
    rcases ha with rfl | rfl
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · exact mt Nat.dvd_one.mp (by omega)
  · simp [indiscrete_parts (by omega : l ≠ 0)]

end RegularPartitions

/-! ### Infinite Products and Pentagonal Reciprocity for $\ell$-Regular Partitions -/

section InfiniteProductsAndPentagonal

private theorem hasProd_regularPartitionSeries_discrete (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (l : ℕ) :
    HasProd (fun n : ℕ ↦ if ¬ l ∣ n + 1 then Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧) else 1)
      (regularPartitionSeries R l) := by
  have hres : HasProd
      (fun i : ℕ ↦ if ¬ l ∣ i + 1 then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (regularPartitionSeries R l) := by
    simpa only [regularPartitionSeries_def, regularPartitionCount_def, regularPartitions_def] using
      hasProd_powerSeriesMk_card_restricted R (fun a ↦ ¬ l ∣ a)
  exact hres.congr_fun fun i ↦ by
    by_cases hi : l ∣ i + 1
    · simp [hi]
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      exact (tsum_X_pow_eq_ringInverse (R := R) (Nat.succ_ne_zero i)).symm

/-- Infinite product representation
$\prod_{n \ge 0,\; \ell \nmid (n + 1)} (1 - X^{n + 1})^{-1} = \sum_{n \ge 0} b_\ell(n) X^n$ in
`PowerSeries.WithPiTopology` for any `l : ℕ` over any topological commutative ring `R`. -/
theorem hasProd_regularPartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] (l : ℕ) :
    HasProd (fun n : ℕ ↦ if ¬ l ∣ n + 1 then Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧) else 1)
      (regularPartitionSeries R l) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_regularPartitionSeries_discrete R l) d

/-- Denominator-free pentagonal relation for $\ell$-regular partitions: for `l ≠ 0` over any
commutative ring `R`,
`regularPartitionSeries R l * pentagonalSeries R = expand l hl (pentagonalSeries R)`. -/
theorem regularPartitionSeries_mul_pentagonalSeries (R : Type*) [CommRing R] {l : ℕ}
    (hl : l ≠ 0) :
    regularPartitionSeries R l * pentagonalSeries R = expand l hl (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_regularPartitionSeries_discrete R l).mul
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hfac :
      (fun i : ℕ ↦
        (if ¬ l ∣ i + 1 then Ring.inverse (1 - X ^ (i + 1) : R⟦X⟧) else 1) *
          (1 - X ^ (i + 1))) =
        fun i : ℕ ↦ if l ∣ i + 1 then (1 - X ^ (i + 1) : R⟦X⟧) else 1 := by
    ext1 i
    by_cases hi : l ∣ i + 1
    · simp [hi]
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      exact Ring.inverse_mul_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))
  rw [hfac] at hmul
  let e : ℕ → ℕ := fun k ↦ l * (k + 1) - 1
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  have hreidx : HasProd (fun k : ℕ ↦ (1 - X ^ (l * (k + 1)) : R⟦X⟧))
      (regularPartitionSeries R l * pentagonalSeries R) := by
    refine (((mul_succ_sub_one_injective hlpos).hasProd_iff fun i hi ↦ by
      simp [not_dvd_succ_of_notMem_range hi]).mpr hmul).congr_fun fun k ↦ ?_
    have hge : 1 ≤ l * (k + 1) := Nat.mul_pos hlpos (Nat.succ_pos k)
    have hk1 : e k + 1 = l * (k + 1) := by dsimp only [e]; omega
    dsimp only [Function.comp_apply]
    rw [hk1, ite_eq_left ⟨k + 1, rfl⟩]
  exact hreidx.unique (hasProd_one_sub_X_pow_mul_succ (R := R) l hl)

/-- Factorization `regularPartitionSeries R l = expand l hl (pentagonalSeries R) *
partitionSeries R` over any commutative ring `R` for `l ≠ 0`. -/
theorem regularPartitionSeries_eq_expand_mul_partitionSeries (R : Type*) [CommRing R] {l : ℕ}
    (hl : l ≠ 0) :
    regularPartitionSeries R l = expand l hl (pentagonalSeries R) * partitionSeries R := by
  calc regularPartitionSeries R l
      = regularPartitionSeries R l * (pentagonalSeries R * partitionSeries R) := by
          rw [pentagonalSeries_mul_partitionSeries, mul_one]
    _ = (regularPartitionSeries R l * pentagonalSeries R) * partitionSeries R :=
          (mul_assoc _ _ _).symm
    _ = expand l hl (pentagonalSeries R) * partitionSeries R := by
          rw [regularPartitionSeries_mul_pentagonalSeries R hl]

/-- Quotient infinite product representation
$\prod_{n \ge 0} (1 - X^{\ell(n + 1)}) (1 - X^{n + 1})^{-1} = \sum_{n \ge 0} b_\ell(n) X^n$ for
`l ≠ 0` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_regularPartitionSeries_of_ne_zero (R : Type*) [CommRing R] [TopologicalSpace R]
    {l : ℕ} (hl : l ≠ 0) :
    HasProd (fun n : ℕ ↦ (1 - X ^ (l * (n + 1))) * Ring.inverse (1 - X ^ (n + 1) : R⟦X⟧))
      (regularPartitionSeries R l) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_one_sub_X_pow_mul_succ (R := R) l hl).mul
    (hasProd_partitionSeries_discrete R)
  rw [← regularPartitionSeries_eq_expand_mul_partitionSeries R hl] at hmul
  exact eventually_coeff_of_hasProd_discrete hmul d

/-- Quotient infinite product representation of `regularPartitionSeries R l` over a Hausdorff
topological commutative ring `R` for `l ≠ 0`. -/
theorem regularPartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {l : ℕ} (hl : l ≠ 0) :
    regularPartitionSeries R l =
      (∏' n : ℕ, (1 - X ^ (l * (n + 1)))) * Ring.inverse (∏' n : ℕ, (1 - X ^ (n + 1))) := by
  rw [regularPartitionSeries_eq_expand_mul_partitionSeries R hl,
    (hasProd_one_sub_X_pow_mul_succ (R := R) l hl).tprod_eq,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    eq_ringInverse_of_mul_eq_one (partitionSeries_mul_pentagonalSeries R)]

/-- Quotient infinite product representation of `regularPartitionSeries K l` over a Hausdorff
topological field `K` for `l ≠ 0`. -/
theorem regularPartitionSeries_eq_tprod_inv (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]
    {l : ℕ} (hl : l ≠ 0) :
    regularPartitionSeries K l =
      (∏' n : ℕ, (1 - X ^ (l * (n + 1)))) * (∏' n : ℕ, (1 - X ^ (n + 1)))⁻¹ := by
  rw [regularPartitionSeries_eq_tprod K hl]
  congr 1
  exact ringInverse_eq_inv_of_mul_eq_one (a := partitionSeries K) <| by
    rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
    exact partitionSeries_mul_pentagonalSeries K

/-- **Euler's pentagonal recurrence for $\ell$-regular partitions**: for `l ≠ 0` and every `n : ℕ`,
summing `(-1)^k * b_l(n - pentagonal k)` over `k ∈ [-n, n]` with `pentagonal k ≤ n` equals the sum
of `(-1)^m` over `m ∈ [-n, n]` satisfying `l * pentagonal m = n` (at most one such `m`). -/
theorem sum_Icc_pentagonal_regularPartitionCount {l : ℕ} (hl : l ≠ 0) (n : ℕ) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n),
      Int.negOnePow k * (regularPartitionCount l (n - pentagonal k) : ℤ) =
      ∑ m ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ l * pentagonal m = n),
        (Int.negOnePow m : ℤ) := by
  have hcoeff := congrArg (PowerSeries.coeff n) (regularPartitionSeries_mul_pentagonalSeries ℤ hl)
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [coeff_regularPartitionSeries] at hcoeff
  have hlhs :
      (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n),
        Int.negOnePow k * (regularPartitionCount l (n - pentagonal k) : ℤ)) =
        (expand l hl (pentagonalSeries ℤ)).coeff n := by
    rw [← hcoeff]
    refine Finset.sum_of_injOn pentagonal pentagonal_injective.injOn ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_range] at hk ⊢; omega
    · intro j hj hnot; simp only [Finset.mem_range] at hj
      have hj_not : j ∉ Set.range pentagonal := by
        rintro ⟨k, rfl⟩; apply hnot; refine ⟨k, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨neg_le_and_le_of_pentagonal_le (by omega), by omega⟩
      rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hj_not, zero_mul]
    · intro k _; rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
  rw [hlhs]
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  by_cases hmem : ∃ m ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ l * pentagonal m = n), True
  · obtain ⟨m, hm, _⟩ := hmem
    have hm_eq : l * pentagonal m = n := (Finset.mem_filter.mp hm).2
    have huniq :
        ((Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ l * pentagonal m = n)) = {m} := by
      ext m'; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun hm' ↦ pentagonal_injective
        (Nat.eq_of_mul_eq_mul_left hlpos (hm'.2.trans hm_eq.symm)), ?_⟩
      rintro rfl; exact ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1, hm_eq⟩
    rw [huniq, Finset.sum_singleton, ← hm_eq, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_pentagonalSeries_pentagonal, Int.cast_id]
  · push Not at hmem
    have hempty :
        (Finset.Icc (-(n : ℤ)) n).filter (fun m ↦ l * pentagonal m = n) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m hm hmul ↦ hmem m (Finset.mem_filter.mpr ⟨hm, hmul⟩)
    rw [hempty, Finset.sum_empty]
    by_cases hdvd : l ∣ n
    · obtain ⟨q, rfl⟩ := hdvd; rw [PowerSeries.coeff_expand_mul]
      have hq_not : q ∉ Set.range pentagonal := by
        rintro ⟨m, rfl⟩
        exact hmem m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          (neg_le_and_le_of_pentagonal_le (Nat.le_mul_of_pos_left _ hlpos)), rfl⟩)
      exact PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hq_not
    · exact PowerSeries.coeff_expand_of_not_dvd l hl (pentagonalSeries ℤ) hdvd

/-- Specialization of `sum_Icc_pentagonal_regularPartitionCount` when `n = l * pentagonal m`. -/
theorem sum_Icc_pentagonal_regularPartitionCount_of_eq {l : ℕ} (hl : l ≠ 0) {n : ℕ} {m : ℤ}
    (hm : l * pentagonal m = n) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n),
      Int.negOnePow k * (regularPartitionCount l (n - pentagonal k) : ℤ) =
      (Int.negOnePow m : ℤ) := by
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  have hm_mem : m ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun m' ↦ l * pentagonal m' = n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le
      (by rw [← hm]; exact Nat.le_mul_of_pos_left _ hlpos)), hm⟩
  rw [sum_Icc_pentagonal_regularPartitionCount hl n, Finset.sum_eq_single m]
  · intro m' hm' hne; exfalso
    exact hne (pentagonal_injective (Nat.eq_of_mul_eq_mul_left hlpos
      ((Finset.mem_filter.mp hm').2.trans hm.symm)))
  · exact fun hnot ↦ absurd hm_mem hnot

/-- Specialization of `sum_Icc_pentagonal_regularPartitionCount` when `n` is not of the form
`l * pentagonal m`. -/
theorem sum_Icc_pentagonal_regularPartitionCount_of_ne {l : ℕ} (hl : l ≠ 0) {n : ℕ}
    (hn : ∀ m : ℤ, l * pentagonal m ≠ n) :
    ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ pentagonal k ≤ n),
      Int.negOnePow k * (regularPartitionCount l (n - pentagonal k) : ℤ) = 0 := by
  rw [sum_Icc_pentagonal_regularPartitionCount hl n]
  exact Finset.sum_eq_zero fun m hm ↦ absurd (Finset.mem_filter.mp hm).2 (hn m)

end InfiniteProductsAndPentagonal

/-! ### Analytic Generating-Series Evaluations -/

section AnalyticEvaluations

/-- Absolute summability of `∑_{n ≥ 0} #(restricted n P) q^n` over any normed field `𝕜` for
`‖q‖ < 1`. -/
theorem summable_norm_restricted_eval {𝕜 : Type*} [NormedField 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(#(restricted n P) : 𝕜) * q ^ n‖) := by
  simp_rw [card_restricted_eq_weightedPartitionCountOn,
    Combinatorics.weightedPartitionCountOn_def]
  exact Combinatorics.summable_norm_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_indicator {a | 1 ≤ a ∧ P a}
      Combinatorics.hasPolyWeightGrowth_const_one) hq

private theorem indicator_pow_inv_eq_ite {𝕜 : Type*} [NormedField 𝕜]
    (P : ℕ → Prop) [DecidablePred P] (q : 𝕜) (i : ℕ) :
    ((1 - q ^ (i + 1)) ^ ({a | 1 ≤ a ∧ P a}.indicator (fun _ ↦ 1) (i + 1)))⁻¹ =
      if P (i + 1) then (1 - q ^ (i + 1))⁻¹ else 1 := by
  let S : Set ℕ := {a | 1 ≤ a ∧ P a}
  by_cases hi : P (i + 1)
  · have hmem : i + 1 ∈ S := ⟨Nat.succ_pos i, hi⟩
    rw [ite_eq_left hi, Set.indicator_of_mem hmem, pow_one]
  · have hnot : i + 1 ∉ S := fun h ↦ hi h.2
    rw [ite_eq_right hi, Set.indicator_of_notMem hnot, pow_zero, inv_one]

private theorem hasSum_restricted_eval_norm_lt_one_aux {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (P : ℕ → Prop) [DecidablePred P] {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable (fun i : ℕ ↦ if P (i + 1) then (1 - q ^ (i + 1))⁻¹ else 1) :=
  (Combinatorics.multipliable_inv_one_sub_pow (𝕜 := 𝕜)
    (Combinatorics.hasPolyWeightGrowth_indicator {a | 1 ≤ a ∧ P a}
      Combinatorics.hasPolyWeightGrowth_const_one) hq).congr
    (indicator_pow_inv_eq_ite P q)

/-- Analytic Euler product evaluation for `restricted n P` over any complete normed field `𝕜` for
`‖q‖ < 1`. -/
theorem hasSum_restricted_eval_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (P : ℕ → Prop) [DecidablePred P] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (#(restricted n P) : 𝕜) * q ^ n)
      (∏' i : ℕ, if P (i + 1) then (1 - q ^ (i + 1))⁻¹ else 1) := by
  let S : Set ℕ := {a | 1 ≤ a ∧ P a}
  have hS := Combinatorics.hasSum_weightedPartitionCount_mul_pow_tprod (𝕜 := 𝕜)
    (Combinatorics.hasPolyWeightGrowth_indicator S Combinatorics.hasPolyWeightGrowth_const_one) hq
  have hfn : (fun n : ℕ ↦
      (Combinatorics.weightedPartitionCount (S.indicator (fun _ ↦ 1)) n : 𝕜) * q ^ n) =
      fun n : ℕ ↦ (#(restricted n P) : 𝕜) * q ^ n := by
    ext1 n; rw [← Combinatorics.weightedPartitionCountOn_def,
      ← card_restricted_eq_weightedPartitionCountOn P n]
  rw [hfn, tprod_congr (indicator_pow_inv_eq_ite P q)] at hS
  exact hS

/-- Real analytic Euler product evaluation for `restricted n P` on `[0, 1)`. -/
theorem hasSum_restricted_eval (P : ℕ → Prop) [DecidablePred P] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (#(restricted n P) : ℝ) * q ^ n)
      (∏' i : ℕ, if P (i + 1) then (1 - q ^ (i + 1))⁻¹ else 1) :=
  hasSum_restricted_eval_norm_lt_one P (by rwa [Real.norm_of_nonneg hq0])

/-- Analytic evaluation of Euler's partition generating series on `‖q‖ < 1`:
`∑_{n ≥ 0} p(n) q^n = (q; q)_∞⁻¹`. -/
theorem hasSum_partitionSeries_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Fintype.card n.Partition : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf q q)⁻¹ := by
  have hres := hasSum_restricted_eval_norm_lt_one (𝕜 := 𝕜) (fun _ ↦ True) hq
  have hcard : ∀ n : ℕ, #(restricted n (fun _ ↦ True)) = Fintype.card n.Partition := fun n ↦ by
    simp [restricted]
  simp_rw [hcard, ite_true] at hres
  have hm : Multipliable fun i : ℕ ↦ 1 - q ^ (i + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : 𝕜)
  have htprod : (∏' i : ℕ, (1 - q ^ (i + 1))⁻¹) = (TauCeti.qPochhammerInf q q)⁻¹ := by
    rw [hm.tprod_inv₀ (TauCeti.tprod_one_sub_pow_ne_zero hq),
      tprod_one_sub_pow_eq_qPochhammerInf hq]
  rwa [htprod] at hres

/-- Analytic evaluation of the $\ell$-regular partition generating series (`1 ≤ l`) on `‖q‖ < 1`:
`∑_{n ≥ 0} b_l(n) q^n = (q^l; q^l)_∞ / (q; q)_∞`. -/
theorem hasSum_regularPartitionSeries_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {l : ℕ} (hl : 1 ≤ l) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (regularPartitionCount l n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ l) (q ^ l) / TauCeti.qPochhammerInf q q) := by
  have hres := hasSum_restricted_eval_norm_lt_one (𝕜 := 𝕜) (fun a ↦ ¬ l ∣ a) hq
  simp_rw [← regularPartitions_def, ← regularPartitionCount_def] at hres
  have hmult_reg := hasSum_restricted_eval_norm_lt_one_aux (𝕜 := 𝕜) (fun a ↦ ¬ l ∣ a) hq
  have hm_den : Multipliable fun i : ℕ ↦ 1 - q ^ (i + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : 𝕜)
  have hprod_mul :
      (∏' i : ℕ, if ¬ l ∣ i + 1 then (1 - q ^ (i + 1))⁻¹ else 1) *
          TauCeti.qPochhammerInf q q =
        TauCeti.qPochhammerInf (q ^ l) (q ^ l) := by
    rw [← tprod_one_sub_pow_eq_qPochhammerInf hq, ← hmult_reg.tprod_mul hm_den]
    have hfac :
        (fun i : ℕ ↦ (if ¬ l ∣ i + 1 then (1 - q ^ (i + 1))⁻¹ else 1) * (1 - q ^ (i + 1))) =
          fun i : ℕ ↦ if l ∣ i + 1 then 1 - q ^ (i + 1) else 1 := by
      ext1 i
      by_cases hi : l ∣ i + 1
      · simp [hi]
      · simp only [hi, not_false_eq_true, ↓reduceIte]
        exact inv_mul_cancel₀ (one_sub_pow_ne_zero_of_norm_lt_one hq (Nat.succ_ne_zero i))
    rw [hfac]
    let e : ℕ → ℕ := fun k ↦ l * (k + 1) - 1
    have he_supp : Function.mulSupport (fun i : ℕ ↦ if l ∣ i + 1 then 1 - q ^ (i + 1) else 1) ⊆
        Set.range e := fun i hi ↦ by
      rw [Function.mem_mulSupport] at hi; by_contra hnot
      simp [not_dvd_succ_of_notMem_range hnot] at hi
    rw [← (mul_succ_sub_one_injective hl).tprod_eq he_supp,
      ← tprod_one_sub_pow_eq_qPochhammerInf
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))]
    refine tprod_congr fun k ↦ ?_
    have hge : 1 ≤ l * (k + 1) := Nat.mul_pos hl (Nat.succ_pos k)
    have hk1 : e k + 1 = l * (k + 1) := by dsimp only [e]; omega
    rw [hk1, ite_eq_left ⟨k + 1, rfl⟩, pow_mul]
  rwa [eq_div_of_mul_eq (qPochhammerInf_self_ne_zero_of_norm_lt_one hq) hprod_mul] at hres

/-- Analytic evaluation of the distinct-part partition generating series on `‖q‖ < 1`:
`∑_{n ≥ 0} q(n) q^n = (-q; q)_∞`. -/
theorem hasSum_distinctsSeries_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (#(distincts n) : 𝕜) * q ^ n) (TauCeti.qPochhammerInf (-q) q) := by
  have hres := hasSum_restricted_eval_norm_lt_one (𝕜 := 𝕜) (fun a ↦ ¬ Even a) hq
  have hcard : ∀ n : ℕ, #(restricted n (fun a ↦ ¬ Even a)) = #(distincts n) := fun n ↦ by
    rw [← odds, card_odds_eq_card_distincts]
  simp_rw [hcard] at hres
  let e : ℕ → ℕ := fun k ↦ 2 * k
  have he_inj : Function.Injective e := fun a b hab ↦ by dsimp only [e] at hab; omega
  have he_supp :
      Function.mulSupport (fun i : ℕ ↦ if ¬ Even (i + 1) then (1 - q ^ (i + 1))⁻¹ else 1) ⊆
        Set.range e := fun i hi ↦ by
    rw [Function.mem_mulSupport] at hi; by_contra hnot
    have hev : Even (i + 1) := by
      have hne : ¬ Even i := fun ⟨k, hk⟩ ↦ hnot ⟨k, by dsimp only [e]; omega⟩
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hne; exact ⟨k + 1, by ring⟩
    simp [hev] at hi
  have hreidx :
      (∏' i : ℕ, if ¬ Even (i + 1) then (1 - q ^ (i + 1))⁻¹ else 1) =
        ∏' k : ℕ, (1 - q ^ (2 * k + 1))⁻¹ := by
    rw [← he_inj.tprod_eq he_supp]
    exact tprod_congr fun k ↦ by simp [e]
  have hinv : (∏' k : ℕ, (1 - q ^ (2 * k + 1))⁻¹) = TauCeti.qPochhammerInf (-q) q := by
    rw [(TauCeti.multipliable_one_sub_pow_odd hq).tprod_inv₀
        (TauCeti.tprod_one_sub_pow_odd_ne_zero hq),
      ← tprod_one_add_pow_eq_qPochhammerInf hq]
    exact inv_eq_of_mul_eq_one_left (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq)
  rwa [hreidx, hinv] at hres

/-- Analytic evaluation of the `pod(n)` generating series on `‖q‖ < 1`:
`∑_{n ≥ 0} pod(n) q^n = (-q; q^2)_∞ / (q^2; q^2)_∞`. -/
theorem hasSum_podSeries_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (podCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hres := hasSum_restricted_eval_norm_lt_one (𝕜 := 𝕜) (fun a ↦ a % 4 ≠ 2) hq
  have hcard : ∀ n : ℕ, #(restricted n (fun a ↦ a % 4 ≠ 2)) = podCount n := fun n ↦ by
    rw [← notTwoModFour_def, ← notTwoModFourCount_def, notTwoModFourCount_eq_podCount]
  simp_rw [hcard] at hres
  have hmult_pod := hasSum_restricted_eval_norm_lt_one_aux (𝕜 := 𝕜) (fun a ↦ a % 4 ≠ 2) hq
  have hm_den : Multipliable fun i : ℕ ↦ 1 - q ^ (i + 1) := by
    simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq (1 : 𝕜)
  let e : ℕ → ℕ := fun k ↦ 4 * k + 1
  have he_inj : Function.Injective e := fun a b hab ↦ by dsimp only [e] at hab; omega
  have he_supp :
      Function.mulSupport (fun i : ℕ ↦ if (i + 1) % 4 = 2 then 1 - q ^ (i + 1) else 1) ⊆
        Set.range e := fun i hi ↦ by
    rw [Function.mem_mulSupport] at hi; by_contra hnot
    have hne : (i + 1) % 4 ≠ 2 := fun h2 ↦ hnot ⟨(i + 1) / 4, by dsimp only [e]; omega⟩
    simp [hne] at hi
  have hprod_mul :
      (∏' i : ℕ, if (i + 1) % 4 ≠ 2 then (1 - q ^ (i + 1))⁻¹ else 1) *
          TauCeti.qPochhammerInf q q =
        ∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1)) := by
    rw [← tprod_one_sub_pow_eq_qPochhammerInf hq, ← hmult_pod.tprod_mul hm_den]
    have hfac :
        (fun i : ℕ ↦ (if (i + 1) % 4 ≠ 2 then (1 - q ^ (i + 1))⁻¹ else 1) * (1 - q ^ (i + 1))) =
          fun i : ℕ ↦ if (i + 1) % 4 = 2 then 1 - q ^ (i + 1) else 1 := by
      ext1 i; by_cases hi : (i + 1) % 4 = 2
      · simp [hi]
      · simp only [ne_eq, hi, not_false_eq_true, ↓reduceIte]
        exact inv_mul_cancel₀ (one_sub_pow_ne_zero_of_norm_lt_one hq (Nat.succ_ne_zero i))
    rw [hfac, ← he_inj.tprod_eq he_supp]
    refine tprod_congr fun k ↦ ?_
    have hmod : (e k + 1) % 4 = 2 := by dsimp only [e]; omega
    rw [ite_eq_left hmod, show e k + 1 = 2 * (2 * k + 1) by dsimp only [e]; omega, pow_mul]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hid :
      (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1))) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf q q := by
    calc (∏' k : ℕ, (1 - (q ^ 2) ^ (2 * k + 1))) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
        = ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1)))) *
            ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
            rw [← TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq,
              tprod_one_sub_pow_eq_qPochhammerInf hq2]
      _ = (∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
            ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) := by ring
      _ = TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf q q := by
            rw [tprod_one_add_pow_odd_eq_qPochhammerInf hq,
              ← TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq,
              tprod_one_sub_pow_eq_qPochhammerInf hq]
  have hcancel :
      (∏' i : ℕ, if (i + 1) % 4 ≠ 2 then (1 - q ^ (i + 1))⁻¹ else 1) *
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        TauCeti.qPochhammerInf (-q) (q ^ 2) := by
    refine mul_right_cancel₀ (qPochhammerInf_self_ne_zero_of_norm_lt_one hq) ?_
    calc (∏' i : ℕ, if (i + 1) % 4 ≠ 2 then (1 - q ^ (i + 1))⁻¹ else 1) *
            TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q q
        = ((∏' i : ℕ, if (i + 1) % 4 ≠ 2 then (1 - q ^ (i + 1))⁻¹ else 1) *
            TauCeti.qPochhammerInf q q) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by ring
      _ = TauCeti.qPochhammerInf (-q) (q ^ 2) * TauCeti.qPochhammerInf q q := by
            rw [hprod_mul, hid]
  rwa [eq_div_of_mul_eq (qPochhammerInf_self_ne_zero_of_norm_lt_one hq2) hcancel] at hres

/-- Analytic evaluation of the overpartition generating series on `‖q‖ < 1`:
`∑_{n ≥ 0} \overline{p}(n) q^n = (-q; q)_∞ / (q; q)_∞`. -/
theorem hasSum_overpartitionSeries_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (overpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) := by
  have hd := hasSum_distinctsSeries_eval (𝕜 := 𝕜) hq
  have hp := hasSum_partitionSeries_eval (𝕜 := 𝕜) hq
  have hdn : Summable (fun n : ℕ ↦ ‖(#(distincts n) : 𝕜) * q ^ n‖) :=
    (summable_norm_restricted_eval (𝕜 := 𝕜) (fun a ↦ ¬ Even a) hq).congr fun n ↦ by
      rw [← odds, card_odds_eq_card_distincts]
  have hpn : Summable (fun n : ℕ ↦ ‖(Fintype.card n.Partition : 𝕜) * q ^ n‖) :=
    (summable_norm_restricted_eval (𝕜 := 𝕜) (fun _ ↦ True) hq).congr fun n ↦ by simp [restricted]
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hdn hpn)
  have heq : TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
        ((#(distincts kl.1) : 𝕜) * q ^ kl.1) * ((Fintype.card kl.2.Partition : 𝕜) * q ^ kl.2) := by
    rw [div_eq_mul_inv, ← hd.tsum_eq, ← hp.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hdn hpn
  have hcongr :
      (fun n : ℕ ↦ ∑ kl ∈ Finset.antidiagonal n,
        ((#(distincts kl.1) : 𝕜) * q ^ kl.1) * ((Fintype.card kl.2.Partition : 𝕜) * q ^ kl.2)) =
        fun n : ℕ ↦ (overpartitionCount n : 𝕜) * q ^ n := by
    ext1 n; rw [overpartitionCount_eq_sum_antidiagonal, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Nat.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  rw [heq, hcongr]
  exact (hcongr ▸ hsum).hasSum

end AnalyticEvaluations

end Nat.Partition
