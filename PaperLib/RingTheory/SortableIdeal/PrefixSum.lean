module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Prefix Cumulative Sums and Sorted Variable Tuples on `Fin n →₀ ℕ`

For exponent vectors `α : Fin n →₀ ℕ`, this module defines cumulative prefix sums
`Finsupp.prefixExpSum α r = ∑ i ≤ r, α i` and canonical weakly increasing variable tuples
`Finsupp.sortedVarTuple α : Fin α.degree → Fin n`. It establishes linearity, monotonicity,
injectivity of `prefixExpSum`, the Galois equivalence
`sortedVarTuple α k ≤ r ↔ k.val < prefixExpSum α r`, exact recovery
`∑ k, Finsupp.single (sortedVarTuple α k) 1 = α`, and uniqueness of monotone variable-tuple
presentations.

## Main declarations

- `Finsupp.prefixExpSum`: cumulative prefix sum `∑ i ∈ Finset.Iic r, α i`.
- `Finsupp.prefixExpSum_mono`, `Finsupp.prefixExpSum_le_degree`, `Finsupp.prefixExpSum_last`,
  `Finsupp.prefixExpSum_eq_iff`, `Finsupp.prefixExpSum_injective`.
- `Finsupp.sortedVarTuple`: monotone sorted variable tuple `Fin α.degree → Fin n`.
- `Finsupp.sortedVarTuple_le_iff`, `Finsupp.sortedVarTuple_mono`,
  `Finsupp.card_filter_sortedVarTuple_le`, `Finsupp.sum_single_sortedVarTuple`,
  `Finsupp.degree_sum_single_one`, `Finsupp.eq_sortedVarTuple_of_monotone`,
  `Finsupp.sortedVarTuple_cast_eq_of_monotone`.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finsupp

section PrefixExpSum
variable {n : ℕ}

/-- Prefix cumulative exponent sum `∑ i ∈ Finset.Iic r, α i` of `α : Fin n →₀ ℕ` up to `r`. -/
def prefixExpSum (α : Fin n →₀ ℕ) (r : Fin n) : ℕ :=
  ∑ i ∈ Finset.Iic r, α i

/-- Definitional unfolding of `Finsupp.prefixExpSum`. -/
lemma prefixExpSum_def (α : Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum α r = ∑ i ∈ Finset.Iic r, α i := rfl

@[simp, grind =] lemma prefixExpSum_zero (r : Fin n) :
    prefixExpSum (0 : Fin n →₀ ℕ) r = 0 := by simp [prefixExpSum_def]

@[simp, grind =] lemma prefixExpSum_add (α β : Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum (α + β) r = prefixExpSum α r + prefixExpSum β r := by
  simp [prefixExpSum_def, Finset.sum_add_distrib]

@[simp, grind =] lemma prefixExpSum_nsmul (k : ℕ) (α : Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum (k • α) r = k * prefixExpSum α r := by simp [prefixExpSum_def, Finset.mul_sum]

/-- `prefixExpSum` commutes with finite sums of exponent tuples. -/
lemma prefixExpSum_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum (∑ x ∈ s, f x) r = ∑ x ∈ s, prefixExpSum (f x) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih => rw [Finset.sum_insert ha, prefixExpSum_add, ih, Finset.sum_insert ha]

@[simp, grind =] lemma prefixExpSum_single (i : Fin n) (c : ℕ) (r : Fin n) :
    prefixExpSum (Finsupp.single i c) r = if i ≤ r then c else 0 := by
  rw [prefixExpSum_def]
  split_ifs with h
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
      (fun hnot ↦ False.elim (hnot (Finset.mem_Iic.mpr h))), Finsupp.single_eq_same]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i ≠ j := fun hij ↦ h (hij ▸ Finset.mem_Iic.mp hj)
    simp [hne]

/-- `r ↦ prefixExpSum α r` is monotone on `Fin n`. -/
theorem prefixExpSum_mono (α : Fin n →₀ ℕ) : Monotone (prefixExpSum α) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr h)

/-- Every prefix cumulative sum of `α` is bounded above by `α.degree`. -/
theorem prefixExpSum_le_degree (α : Fin n →₀ ℕ) (r : Fin n) :
    prefixExpSum α r ≤ α.degree := by
  rw [prefixExpSum_def, Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- At the last index `⟨n - 1, _⟩` (for `0 < n`), `prefixExpSum α` equals `α.degree`. -/
@[simp, grind =] theorem prefixExpSum_last (α : Fin n →₀ ℕ) (hn : 0 < n) :
    prefixExpSum α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = α.degree := by
  rw [prefixExpSum_def, Finsupp.degree_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega

private lemma prefixExpSum_zero_index (α : Fin n →₀ ℕ) (hn : 0 < n) :
    prefixExpSum α ⟨0, hn⟩ = α ⟨0, hn⟩ := by
  rw [prefixExpSum_def]
  have hIic : Finset.Iic (⟨0, hn⟩ : Fin n) = {⟨0, hn⟩} := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
  rw [hIic, Finset.sum_singleton]

private lemma prefixExpSum_succ_index (α : Fin n →₀ ℕ) {k : ℕ} (hk : k + 1 < n) :
    prefixExpSum α ⟨k + 1, hk⟩ =
      prefixExpSum α ⟨k, Nat.lt_of_succ_lt hk⟩ + α ⟨k + 1, hk⟩ := by
  rw [prefixExpSum_def, prefixExpSum_def]
  have hIic : Finset.Iic (⟨k + 1, hk⟩ : Fin n) =
      insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega
  have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.Iic ⟨k, Nat.lt_of_succ_lt hk⟩ := by simp [Fin.le_def]
  rw [hIic, Finset.sum_insert hnot, add_comm]

/-- Two exponent tuples on `Fin n` have identical prefix cumulative sums iff they are equal. -/
theorem prefixExpSum_eq_iff {α β : Fin n →₀ ℕ} :
    (∀ r : Fin n, prefixExpSum α r = prefixExpSum β r) ↔ α = β := by
  refine ⟨fun h ↦ Finsupp.ext fun r ↦ ?_, fun h ↦ h ▸ fun _ ↦ rfl⟩
  rcases r with ⟨_ | k, hm⟩
  · simpa [prefixExpSum_zero_index _ hm] using h ⟨0, hm⟩
  · have h1 := h ⟨k + 1, hm⟩
    have h0 := h ⟨k, Nat.lt_of_succ_lt hm⟩
    rw [prefixExpSum_succ_index α hm, prefixExpSum_succ_index β hm, h0] at h1
    omega

/-- `prefixExpSum` is injective on `Fin n →₀ ℕ`. -/
theorem prefixExpSum_injective : Function.Injective (prefixExpSum (n := n)) :=
  fun _ _ h ↦ prefixExpSum_eq_iff.mp (congrFun h)

/-- Helper witnessing nonemptiness of `{r : Fin n | k.val < prefixExpSum α r}` for
`k : Fin α.degree`. -/
lemma nonempty_filter_lt_prefixExpSum (α : Fin n →₀ ℕ) (k : Fin α.degree) :
    (Finset.univ.filter fun r : Fin n ↦ k.val < prefixExpSum α r).Nonempty := by
  have hd : 0 < α.degree := Nat.zero_lt_of_lt k.isLt
  have hn : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    clear k; subst h0
    rw [Finsupp.degree_eq_sum] at hd; simp at hd
  exact ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, by simp [prefixExpSum_last α hn, k.isLt]⟩

/-- Monotone sorted variable tuple `Fin α.degree → Fin n` listing each variable `i` with
multiplicity `α i` in nondecreasing order. -/
def sortedVarTuple (α : Fin n →₀ ℕ) (k : Fin α.degree) : Fin n :=
  (Finset.univ.filter fun r : Fin n ↦ k.val < prefixExpSum α r).min'
    (nonempty_filter_lt_prefixExpSum α k)

/-- Definitional unfolding of `Finsupp.sortedVarTuple`. -/
lemma sortedVarTuple_def (α : Fin n →₀ ℕ) (k : Fin α.degree) :
    sortedVarTuple α k =
      (Finset.univ.filter fun r : Fin n ↦ k.val < prefixExpSum α r).min'
        (nonempty_filter_lt_prefixExpSum α k) := rfl

/-- Galois connection `sortedVarTuple α k ≤ r ↔ k.val < prefixExpSum α r`. -/
@[grind =] theorem sortedVarTuple_le_iff {α : Fin n →₀ ℕ} {k : Fin α.degree} {r : Fin n} :
    sortedVarTuple α k ≤ r ↔ k.val < prefixExpSum α r := by
  rw [sortedVarTuple_def]
  refine ⟨fun hle ↦ ?_, fun hlt ↦ Finset.min'_le _ r (by simp [hlt])⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun s : Fin n ↦ k.val < prefixExpSum α s)
    (nonempty_filter_lt_prefixExpSum α k)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact lt_of_lt_of_le hmem (prefixExpSum_mono α hle)

/-- `sortedVarTuple α` is monotone from `Fin α.degree` to `Fin n`. -/
theorem sortedVarTuple_mono (α : Fin n →₀ ℕ) : Monotone (sortedVarTuple α) := fun _ _ hk ↦
  sortedVarTuple_le_iff.mpr (lt_of_le_of_lt (Fin.le_def.mp hk) (sortedVarTuple_le_iff.mp le_rfl))

/-- Cardinality of the initial segment `{k : Fin m | k.val < b}` when `b ≤ m`. -/
lemma card_fin_filter_lt {m b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ k.val < b).card = b := by
  have heq : (Finset.univ.filter fun k : Fin m ↦ k.val < b) =
      (Finset.univ : Finset (Fin b)).map ⟨Fin.castLE hb, Fin.castLE_injective hb⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The number of positions `k` with `sortedVarTuple α k ≤ r` equals `prefixExpSum α r`. -/
@[simp] theorem card_filter_sortedVarTuple_le (α : Fin n →₀ ℕ) (r : Fin n) :
    (Finset.univ.filter fun k : Fin α.degree ↦ sortedVarTuple α k ≤ r).card = prefixExpSum α r :=
  by
  have hcongr : (Finset.univ.filter fun k : Fin α.degree ↦ sortedVarTuple α k ≤ r) =
      Finset.univ.filter fun k : Fin α.degree ↦ k.val < prefixExpSum α r := by
    ext k; simp [sortedVarTuple_le_iff]
  rw [hcongr, card_fin_filter_lt (prefixExpSum_le_degree α r)]

/-- Summing unit exponents along `sortedVarTuple α` recovers `α`. -/
@[simp] theorem sum_single_sortedVarTuple (α : Fin n →₀ ℕ) :
    (∑ k : Fin α.degree, Finsupp.single (sortedVarTuple α k) 1) = α := by
  refine prefixExpSum_eq_iff.mp fun r ↦ ?_
  rw [prefixExpSum_sum]; simp [Finset.sum_boole]

/-- Total degree of `∑ k : Fin d, Finsupp.single (u k) 1` equals `d`. -/
lemma degree_sum_single_one {d : ℕ} (u : Fin d → Fin n) :
    (∑ k : Fin d, Finsupp.single (u k) 1).degree = d := by rw [map_sum]; simp

/-- Galois characterization of `u j ≤ r` via `prefixExpSum` for any monotone `u : Fin d → Fin n`.
-/
lemma monotone_tuple_le_iff_lt_prefixExpSum {d : ℕ} {u : Fin d → Fin n} (hu : Monotone u)
    {j : Fin d} {r : Fin n} :
    u j ≤ r ↔ j.val < prefixExpSum (∑ k : Fin d, Finsupp.single (u k) 1) r := by
  set S : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ u k ≤ r
  have hcard : S.card = prefixExpSum (∑ k : Fin d, Finsupp.single (u k) 1) r := by
    rw [prefixExpSum_sum]; simp [S, Finset.sum_boole]
  have hsub : S ⊆ Finset.univ.filter fun k : Fin d ↦ k.val < S.card := fun k hk ↦ by
    have hIic : Finset.Iic k ⊆ S := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (hu (Finset.mem_Iic.mp hi)).trans hk
    have hc := Finset.card_le_card hIic
    have hcard_Iic : (Finset.Iic k).card = k.val + 1 := by
      have heq : Finset.Iic k = Finset.univ.filter fun i : Fin d ↦ i.val < k.val + 1 := by
        ext i; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [heq, card_fin_filter_lt (by omega)]
    rw [hcard_Iic] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hScard_le : S.card ≤ d := (Finset.card_le_univ S).trans (by simp)
  have hSeq : S = Finset.univ.filter fun k : Fin d ↦ k.val < S.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_fin_filter_lt hScard_le])
  have hmem : j ∈ S ↔ u j ≤ r := by simp [S]
  rw [← hmem, hSeq, ← hcard]; simp

/-- **Uniqueness of the sorted variable tuple.** Any monotone tuple `u : Fin α.degree → Fin n`
whose unit-exponent sum equals `α` coincides with `sortedVarTuple α`. -/
theorem eq_sortedVarTuple_of_monotone {α : Fin n →₀ ℕ} {u : Fin α.degree → Fin n}
    (hu : Monotone u) (hsum : (∑ k : Fin α.degree, Finsupp.single (u k) 1) = α) :
    u = sortedVarTuple α := by
  have hp : ∀ r : Fin n, prefixExpSum (∑ j : Fin α.degree, Finsupp.single (u j) 1) r =
      prefixExpSum α r := fun r ↦ by rw [hsum]
  funext k
  refine le_antisymm ?_ ?_
  · exact (monotone_tuple_le_iff_lt_prefixExpSum hu).mpr
      ((hp (sortedVarTuple α k)).symm ▸ sortedVarTuple_le_iff.mp le_rfl)
  · exact sortedVarTuple_le_iff.mpr ((hp (u k)) ▸
      (monotone_tuple_le_iff_lt_prefixExpSum hu).mp le_rfl)

/-- Cast-invariant uniqueness of `sortedVarTuple` for monotone `u : Fin d → Fin n`. -/
theorem sortedVarTuple_cast_eq_of_monotone {d : ℕ} {α : Fin n →₀ ℕ} {u : Fin d → Fin n}
    (hu : Monotone u) (hsum : (∑ k : Fin d, Finsupp.single (u k) 1) = α)
    (hd : d = α.degree) (k : Fin d) :
    sortedVarTuple α (k.cast hd) = u k := by
  subst hd; exact (congrFun (eq_sortedVarTuple_of_monotone hu hsum) k).symm

end PrefixExpSum

end Finsupp
