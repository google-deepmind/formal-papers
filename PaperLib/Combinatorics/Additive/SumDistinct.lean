module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Sum-Distinct Sets, the Erdős–Moser Lower Bound, and the $ES$-Sequence

This module develops finite sets with distinct subset sums (`Finset.HasDistinctSubsetSums`), their
equivalence with `AddDissociated` over abelian groups, the extremal Erdős subset-sum sequence
`Nat.esSeq` ($ES(n)$), the Erdős–Moser second-moment lower bound (`4 ^ #A - 1 ≤ 3 * ∑ a ∈ A, a ^ 2`
and the top-squares bound for `A ⊆ Finset.Icc 1 m`), and exact initial values `ES(1) .. ES(7)`.

## Main declarations

* `Finset.HasDistinctSubsetSums`, `Finset.hasDistinctSubsetSums_def`,
  `Finset.hasDistinctSubsetSums_iff`, `Finset.HasDistinctSubsetSums.subset`,
  `Finset.hasDistinctSubsetSums_empty`, `Finset.hasDistinctSubsetSums_singleton`,
  `Finset.HasDistinctSubsetSums.zero_notMem`, `Finset.hasDistinctSubsetSums_pair_iff_pos`,
  `Finset.hasDistinctSubsetSums_triple_of_lt`,
  `Finset.hasDistinctSubsetSums_triple_iff_of_pos`,
  `Finset.hasDistinctSubsetSums_iff_card_subsetSum`,
  `Finset.hasDistinctSubsetSums_iff_addDissociated`: predicate for distinct subset sums, basic
  structural properties, triple criterion, and equivalence with `AddDissociated`.
* `Nat.esSeq`, `Nat.esSeq_def`, `Nat.esSeq_zero`, `Nat.esSeq_pos`, `Nat.esSeq_le_two_pow_pred`,
  `Nat.exists_hasDistinctSubsetSums_esSeq`, `Nat.le_esSeq_of_forall`, `Nat.esSeq_le_of_exists`,
  `Nat.esSeq_mono`, `Nat.lt_esSeq_of_three_le`, `Nat.two_pow_sub_one_le_mul_esSeq`,
  `Nat.topSqSum`, `Nat.topSqSum_def`, `Nat.sum_sq_le_topSqSum`: extremal threshold `ES(n)` and
  its basic monotonicity and upper/lower bounds.
* `Finset.sum_sq_sum_sub_sq_powerset_int`, `Finset.erdos_moser_bound`,
  `Finset.four_pow_sub_one_le_three_mul_topSqSum`,
  `Nat.four_pow_sub_one_le_three_mul_topSqSum_esSeq`: the Erdős–Moser variance identity and lower
  bound over `ℤ` and `ℕ`.
* `Nat.esSeq_one`, `Nat.esSeq_two`, `Nat.esSeq_three`, `Nat.esSeq_four`: exact initial values
  `ES(1)..ES(4)`.

## References

* Arun J Manattu, Aparna Lakshmanan S, *Erd\H{o}s Conjecture and AR-Labeling*, arXiv:2502.19182
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

/-- A finite subset `A` of a commutative monoid has *distinct subset sums* if the subset-sum map
`S ↦ ∑ x ∈ S, x` is injective on `A.powerset`. -/
def HasDistinctSubsetSums (A : Finset M) : Prop :=
  (A.powerset : Set (Finset M)).InjOn (fun S ↦ ∑ x ∈ S, x)

/-- Definitional unfolding of `Finset.HasDistinctSubsetSums`. -/
theorem hasDistinctSubsetSums_def (A : Finset M) :
    A.HasDistinctSubsetSums ↔ (A.powerset : Set (Finset M)).InjOn (fun S ↦ ∑ x ∈ S, x) :=
  Iff.rfl

/-- Elementwise characterization of `Finset.HasDistinctSubsetSums`. -/
@[simp, grind =]
theorem hasDistinctSubsetSums_iff {A : Finset M} :
    A.HasDistinctSubsetSums ↔
      ∀ ⦃S⦄, S ⊆ A → ∀ ⦃T⦄, T ⊆ A → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
  simp [HasDistinctSubsetSums, Set.InjOn]

/-- Every subset of a set with distinct subset sums again has distinct subset sums. -/
theorem HasDistinctSubsetSums.subset {A B : Finset M} (hAB : A ⊆ B)
    (hB : B.HasDistinctSubsetSums) : A.HasDistinctSubsetSums :=
  hasDistinctSubsetSums_iff.2 fun _ hSA _ hTA hsum ↦
    hasDistinctSubsetSums_iff.1 hB (hSA.trans hAB) (hTA.trans hAB) hsum

/-- The empty set has distinct subset sums. -/
theorem hasDistinctSubsetSums_empty : (∅ : Finset M).HasDistinctSubsetSums := by
  intro S hS T hT _
  rw [mem_coe, mem_powerset, subset_empty] at hS hT
  exact hS.trans hT.symm

/-- A singleton `{a}` has distinct subset sums iff `a ≠ 0`. -/
theorem hasDistinctSubsetSums_singleton {a : M} :
    ({a} : Finset M).HasDistinctSubsetSums ↔ a ≠ 0 := by
  constructor
  · intro h ha0
    have heq := h (mem_powerset.2 (empty_subset {a})) (mem_powerset.2 (Subset.refl {a}))
      (by simp [ha0])
    exact (singleton_nonempty a).ne_empty heq.symm
  · intro ha0 S hS T hT hsum
    rw [mem_coe, mem_powerset, subset_singleton_iff] at hS hT
    rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
    · rfl
    · simp only [sum_empty, sum_singleton] at hsum; exact absurd hsum.symm ha0
    · simp only [sum_singleton, sum_empty] at hsum; exact absurd hsum ha0
    · rfl

/-- If `A` has distinct subset sums, then `0 ∉ A`. -/
theorem HasDistinctSubsetSums.zero_notMem {A : Finset M} (hA : A.HasDistinctSubsetSums) :
    (0 : M) ∉ A := by
  intro h0
  have heq := hA (mem_powerset.2 (empty_subset A))
    (mem_powerset.2 (singleton_subset_iff.2 h0)) (by simp)
  exact (singleton_nonempty 0).ne_empty heq.symm

/-- Injectivity of subset sums preserves `HasDistinctSubsetSums` along `Finset.map` under an
additive monoid embedding. -/
theorem HasDistinctSubsetSums.map {N : Type*} [AddCommMonoid N]
    {A : Finset M} (f : M →+ N) (hf : Function.Injective f) (hA : A.HasDistinctSubsetSums) :
    (A.map ⟨f, hf⟩).HasDistinctSubsetSums := by
  rw [hasDistinctSubsetSums_iff]
  intro S hS T hT hsum
  obtain ⟨S', hS'A, rfl⟩ := Finset.subset_map_iff.1 hS
  obtain ⟨T', hT'A, rfl⟩ := Finset.subset_map_iff.1 hT
  have hsum' : f (∑ x ∈ S', x) = f (∑ x ∈ T', x) := by
    simpa [map_sum, Function.Embedding.coeFn_mk] using hsum
  rw [hasDistinctSubsetSums_iff.1 hA hS'A hT'A (hf hsum')]

/-- Cardinality of the subset-sum image equals `2 ^ #A` iff `A` has distinct subset sums. -/
theorem hasDistinctSubsetSums_iff_card_image [DecidableEq M] {A : Finset M} :
    A.HasDistinctSubsetSums ↔ #(A.powerset.image (fun S ↦ ∑ x ∈ S, x)) = 2 ^ #A := by
  rw [hasDistinctSubsetSums_def, ← card_powerset A, card_image_iff]

/-- Cardinality of `A.subsetSum` equals `2 ^ #A` iff `A` has distinct subset sums. -/
theorem hasDistinctSubsetSums_iff_card_subsetSum [DecidableEq M] {A : Finset M} :
    A.HasDistinctSubsetSums ↔ #(A.subsetSum) = 2 ^ #A := by
  have heq : A.subsetSum = A.powerset.image (fun S ↦ ∑ x ∈ S, x) := by
    ext a
    simp [mem_subsetSum_iff]
  rw [heq, hasDistinctSubsetSums_iff_card_image]

/-- Disjointness equivalence for `HasDistinctSubsetSums` on cancellative monoids. -/
theorem hasDistinctSubsetSums_iff_disjoint [IsCancelAdd M] {A : Finset M} :
    A.HasDistinctSubsetSums ↔
      ∀ ⦃S⦄, S ⊆ A → ∀ ⦃T⦄, T ⊆ A → Disjoint S T → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
  classical
  constructor
  · intro hA S hS T hT _ hsum
    exact hasDistinctSubsetSums_iff.1 hA hS hT hsum
  · intro h S hS T hT hsum
    rw [mem_coe, mem_powerset] at hS hT
    dsimp only at hsum
    have hsplit : (∑ x ∈ S ∩ T, x) + (∑ x ∈ S \ T, x) = (∑ x ∈ S ∩ T, x) + (∑ x ∈ T \ S, x) := by
      rw [sum_inter_add_sum_sdiff, inter_comm S T, sum_inter_add_sum_sdiff, hsum]
    have hst : ∑ x ∈ S \ T, x = ∑ x ∈ T \ S, x := add_left_cancel hsplit
    have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
    have heq := h (sdiff_subset.trans hS) (sdiff_subset.trans hT) hdisj hst
    have hempty : S \ T = ∅ := by
      rw [← disjoint_self_iff_empty]
      exact heq ▸ hdisj
    have hST : S ⊆ T := sdiff_eq_empty_iff_subset.1 hempty
    have hTS : T ⊆ S := sdiff_eq_empty_iff_subset.1 (heq ▸ hempty)
    exact Subset.antisymm hST hTS

end AddCommMonoid

section AddCommGroup

variable {G : Type*} [AddCommGroup G]

/-- Over an abelian group, `Finset.HasDistinctSubsetSums` coincides with `AddDissociated`. -/
theorem hasDistinctSubsetSums_iff_addDissociated {A : Finset G} :
    A.HasDistinctSubsetSums ↔ AddDissociated (A : Set G) := by
  simp [hasDistinctSubsetSums_iff, AddDissociated, Set.InjOn]

end AddCommGroup

section NatProps

private lemma subset_two_cases {x y : ℕ} (hxy : x ≠ y) {S : Finset ℕ} (hS : S ⊆ {x, y}) :
    S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = {x, y} := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · refine Or.inr (Or.inr (Or.inr (Subset.antisymm hS ?_)))
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    exacts [hx, (mem_singleton.1 hz) ▸ hy]
  · refine Or.inr (Or.inl (Subset.antisymm ?_ (singleton_subset_iff.2 hx)))
    intro z hz; rcases mem_insert.1 (hS hz) with rfl | hz'
    · exact mem_singleton.2 rfl
    · exact absurd ((mem_singleton.1 hz') ▸ hz) hy
  · refine Or.inr (Or.inr (Or.inl (Subset.antisymm ?_ (singleton_subset_iff.2 hy))))
    intro z hz; rcases mem_insert.1 (hS hz) with rfl | hz'
    · exact absurd hz hx
    · exact hz'
  · refine Or.inl (eq_empty_of_forall_notMem fun z hz ↦ ?_)
    rcases mem_insert.1 (hS hz) with rfl | hz'
    · exact hx hz
    · exact hy ((mem_singleton.1 hz') ▸ hz)

private lemma subset_three_cases {x y z : ℕ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {S : Finset ℕ} (hS : S ⊆ {x, y, z}) :
    S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = {z} ∨ S = {x, y} ∨ S = {x, z} ∨ S = {y, z} ∨
      S = {x, y, z} := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S
  · right; right; right; right; right; right; right
    refine Subset.antisymm hS fun w hw ↦ ?_
    rcases mem_insert.1 hw with rfl | hw
    · exact hx
    · rcases mem_insert.1 hw with rfl | hw
      · exact hy
      · exact (mem_singleton.1 hw) ▸ hz
  · right; right; right; right; left
    refine Subset.antisymm (fun w hw ↦ ?_) (insert_subset_iff.2 ⟨hx, singleton_subset_iff.2 hy⟩)
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact mem_insert_self _ _
    · rcases mem_insert.1 hw' with rfl | hw''
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact absurd ((mem_singleton.1 hw'') ▸ hw) hz
  · right; right; right; right; right; left
    refine Subset.antisymm (fun w hw ↦ ?_) (insert_subset_iff.2 ⟨hx, singleton_subset_iff.2 hz⟩)
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact mem_insert_self _ _
    · rcases mem_insert.1 hw' with rfl | hw''
      · exact absurd hw hy
      · exact mem_insert_of_mem hw''
  · right; left
    refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 hx)
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact mem_singleton_self _
    · rcases mem_insert.1 hw' with rfl | hw''
      · exact absurd hw hy
      · exact absurd ((mem_singleton.1 hw'') ▸ hw) hz
  · right; right; right; right; right; right; left
    refine Subset.antisymm (fun w hw ↦ ?_) (insert_subset_iff.2 ⟨hy, singleton_subset_iff.2 hz⟩)
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact absurd hw hx
    · exact hw'
  · right; right; left
    refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 hy)
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact absurd hw hx
    · rcases mem_insert.1 hw' with rfl | hw''
      · exact mem_singleton_self _
      · exact absurd ((mem_singleton.1 hw'') ▸ hw) hz
  · right; right; right; left
    refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 hz)
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact absurd hw hx
    · rcases mem_insert.1 hw' with rfl | hw''
      · exact absurd hw hy
      · exact hw''
  · left
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    rcases mem_insert.1 (hS hw) with rfl | hw'
    · exact hx hw
    · rcases mem_insert.1 hw' with rfl | hw''
      · exact hy hw
      · exact hz ((mem_singleton.1 hw'') ▸ hw)

/-- A two-element set `{x, y}` of distinct positive natural numbers has distinct subset sums. -/
theorem hasDistinctSubsetSums_pair_of_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    ({x, y} : Finset ℕ).HasDistinctSubsetSums := by
  rw [hasDistinctSubsetSums_iff]
  intro S hS T hT hsum
  rcases subset_two_cases hxy hS with rfl | rfl | rfl | rfl <;>
    rcases subset_two_cases hxy hT with rfl | rfl | rfl | rfl <;>
    simp only [sum_empty, sum_singleton, sum_pair hxy] at hsum
  all_goals first | rfl | omega

/-- Pair criterion for distinct subset sums in `ℕ`: for distinct `x ≠ y`, `{x, y}` has distinct
subset sums iff `0 < x` and `0 < y`. -/
theorem hasDistinctSubsetSums_pair_iff_pos {x y : ℕ} (hxy : x ≠ y) :
    ({x, y} : Finset ℕ).HasDistinctSubsetSums ↔ 0 < x ∧ 0 < y := by
  constructor
  · intro h
    refine ⟨Nat.pos_of_ne_zero fun hx0 ↦ h.zero_notMem (hx0 ▸ mem_insert_self _ _),
      Nat.pos_of_ne_zero fun hy0 ↦ h.zero_notMem (mem_insert_of_mem (hy0 ▸ mem_singleton_self _))⟩
  · rintro ⟨hx, hy⟩
    exact hasDistinctSubsetSums_pair_of_pos hx hy hxy

/-- A three-element set `{x, y, z}` of distinct positive natural numbers has distinct subset sums
iff none of `x + y = z`, `x + z = y`, `y + z = x` holds. -/
theorem hasDistinctSubsetSums_triple_iff_of_pos {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ({x, y, z} : Finset ℕ).HasDistinctSubsetSums ↔ x + y ≠ z ∧ x + z ≠ y ∧ y + z ≠ x := by
  constructor
  · intro h
    have hinj := hasDistinctSubsetSums_iff.1 h
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · have hS : ({x, y} : Finset ℕ) ⊆ {x, y, z} := by grind
      have hT : ({z} : Finset ℕ) ⊆ {x, y, z} := by grind
      have heq := hinj hS hT (by simp [hxy, h1])
      have hmem : x ∈ ({z} : Finset ℕ) := heq ▸ mem_insert_self x {y}
      exact hxz (mem_singleton.1 hmem)
    · have hS : ({x, z} : Finset ℕ) ⊆ {x, y, z} := by grind
      have hT : ({y} : Finset ℕ) ⊆ {x, y, z} := by grind
      have heq := hinj hS hT (by simp [hxz, h1])
      have hmem : x ∈ ({y} : Finset ℕ) := heq ▸ mem_insert_self x {z}
      exact hxy (mem_singleton.1 hmem)
    · have hS : ({y, z} : Finset ℕ) ⊆ {x, y, z} := by grind
      have hT : ({x} : Finset ℕ) ⊆ {x, y, z} := by grind
      have heq := hinj hS hT (by simp [hyz, h1])
      have hmem : y ∈ ({x} : Finset ℕ) := heq ▸ mem_insert_self y {z}
      exact hxy.symm (mem_singleton.1 hmem)
  · rintro ⟨h1, h2, h3⟩
    rw [hasDistinctSubsetSums_iff]
    intro S hS T hT hsum
    rcases subset_three_cases hxy hyz hxz hS with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases subset_three_cases hxy hyz hxz hT with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [sum_empty, sum_singleton, sum_pair hxy, sum_pair hxz, sum_pair hyz,
        sum_insert (show x ∉ ({y, z} : Finset ℕ) by simp [hxy, hxz])] at hsum
    all_goals first | rfl | omega

/-- Ordered triple criterion: if `0 < x < y < z` and `x + y ≠ z`, then `{x, y, z}` has distinct
subset sums. -/
theorem hasDistinctSubsetSums_triple_of_lt {x y z : ℕ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hne : x + y ≠ z) :
    ({x, y, z} : Finset ℕ).HasDistinctSubsetSums :=
  (hasDistinctSubsetSums_triple_iff_of_pos hx (hx.trans hxy) (hx.trans (hxy.trans hyz))
    hxy.ne hyz.ne (hxy.trans hyz).ne).2 ⟨hne, by omega, by omega⟩

end NatProps

end Finset

namespace Nat

open Finset

/-! ### The extremal Erdős subset-sum sequence `ES(n)` -/

/-- Binary power witness `2 ^ ·` on `Fin n` has distinct subset sums in `Icc 1 (2 ^ (n - 1))`. -/
private lemma hasDistinctSubsetSums_two_pow_image (n : ℕ) :
    ((Finset.range n).image (2 ^ ·)).HasDistinctSubsetSums := by
  rw [Finset.hasDistinctSubsetSums_iff]
  intro S hS T hT hsum
  have hinj : Function.Injective (2 ^ · : ℕ → ℕ) := Nat.pow_right_injective (by decide)
  obtain ⟨S', -, rfl⟩ := Finset.subset_image_iff.mp hS
  obtain ⟨T', -, rfl⟩ := Finset.subset_image_iff.mp hT
  have hsum' : ∑ i ∈ S', 2 ^ i = ∑ i ∈ T', 2 ^ i := by
    simpa [Finset.sum_image (fun x _ y _ h ↦ hinj h)] using hsum
  suffices S' = T' by rw [this]
  clear hS hT hsum
  induction S' using Finset.strongInduction generalizing T' with
  | H S' ih =>
    by_cases hST : S' = T'
    · exact hST
    · let D := symmDiff S' T'
      have hDne : D.Nonempty :=
        Finset.ne_empty_iff_nonempty.1 (fun hD ↦ hST (Finset.symmDiff_eq_empty.1 hD))
      let k := D.min' hDne
      have hkD : k ∈ D := D.min'_mem hDne
      have hk_dvd : ∀ i ∈ S', i ∉ T' → k ≤ i := fun i hiS hiT ↦
        D.min'_le i (Finset.mem_symmDiff.2 (Or.inl ⟨hiS, hiT⟩))
      have hk_dvd' : ∀ i ∈ T', i ∉ S' → k ≤ i := fun i hiT hiS ↦
        D.min'_le i (Finset.mem_symmDiff.2 (Or.inr ⟨hiT, hiS⟩))
      have hk_not : (k ∈ S' ∧ k ∉ T') ∨ (k ∈ T' ∧ k ∉ S') := Finset.mem_symmDiff.1 hkD
      have hsplit : ∑ i ∈ S' \ T', 2 ^ i = ∑ i ∈ T' \ S', 2 ^ i := by
        have h1 := Finset.sum_inter_add_sum_sdiff S' T' (fun i ↦ 2 ^ i)
        have h2 := Finset.sum_inter_add_sum_sdiff T' S' (fun i ↦ 2 ^ i)
        rw [Finset.inter_comm] at h2
        omega
      have hdvd_sdiff : ∀ U V : Finset ℕ, (∀ i ∈ U, i ∉ V → k + 1 ≤ i) →
          2 ^ (k + 1) ∣ ∑ i ∈ U \ V, 2 ^ i := by
        intro U V hU
        refine Finset.dvd_sum fun i hi ↦ ?_
        rw [Finset.mem_sdiff] at hi
        exact Nat.pow_dvd_pow 2 (hU i hi.1 hi.2)
      rcases hk_not with ⟨hkS, hkT⟩ | ⟨hkT, hkS⟩
      · have hmod1 : ∑ i ∈ S' \ T', 2 ^ i =
            2 ^ k + ∑ i ∈ (S' \ T').erase k, 2 ^ i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.2 ⟨hkS, hkT⟩)]
        have hd1 : 2 ^ (k + 1) ∣ ∑ i ∈ (S' \ T').erase k, 2 ^ i := by
          refine Finset.dvd_sum fun i hi ↦ ?_
          rw [Finset.mem_erase, Finset.mem_sdiff] at hi
          have hle : k ≤ i := hk_dvd i hi.2.1 hi.2.2
          exact Nat.pow_dvd_pow 2 (by omega)
        have hd2 : 2 ^ (k + 1) ∣ ∑ i ∈ T' \ S', 2 ^ i :=
          hdvd_sdiff T' S' fun i hiT hiS ↦ by
            have hle := hk_dvd' i hiT hiS
            have hne : i ≠ k := fun h ↦ hkT (h ▸ hiT)
            omega
        have hd3 : 2 ^ (k + 1) ∣ 2 ^ k := by
          have : 2 ^ k = (∑ i ∈ T' \ S', 2 ^ i) - ∑ i ∈ (S' \ T').erase k, 2 ^ i := by omega
          rw [this]
          exact Nat.dvd_sub hd2 hd1
        have hpow : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (Nat.two_pow_pos k) hd3
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
        omega
      · have hmod1 : ∑ i ∈ T' \ S', 2 ^ i =
            2 ^ k + ∑ i ∈ (T' \ S').erase k, 2 ^ i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.2 ⟨hkT, hkS⟩)]
        have hd1 : 2 ^ (k + 1) ∣ ∑ i ∈ (T' \ S').erase k, 2 ^ i := by
          refine Finset.dvd_sum fun i hi ↦ ?_
          rw [Finset.mem_erase, Finset.mem_sdiff] at hi
          have hle : k ≤ i := hk_dvd' i hi.2.1 hi.2.2
          exact Nat.pow_dvd_pow 2 (by omega)
        have hd2 : 2 ^ (k + 1) ∣ ∑ i ∈ S' \ T', 2 ^ i :=
          hdvd_sdiff S' T' fun i hiS hiT ↦ by
            have hle := hk_dvd i hiS hiT
            have hne : i ≠ k := fun h ↦ hkS (h ▸ hiS)
            omega
        have hd3 : 2 ^ (k + 1) ∣ 2 ^ k := by
          have : 2 ^ k = (∑ i ∈ S' \ T', 2 ^ i) - ∑ i ∈ (T' \ S').erase k, 2 ^ i := by omega
          rw [this]
          exact Nat.dvd_sub hd2 hd1
        have hpow : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (Nat.two_pow_pos k) hd3
        have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
        omega

private lemma exists_witness_two_pow (n : ℕ) :
    ∃ m : ℕ, ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 m ∧ A.card = n ∧ A.HasDistinctSubsetSums := by
  cases n with
  | zero =>
    exact ⟨0, ∅, Finset.empty_subset _, Finset.card_empty, Finset.hasDistinctSubsetSums_empty⟩
  | succ k =>
    refine ⟨2 ^ k, (Finset.range (k + 1)).image (2 ^ ·), ?_, ?_,
      hasDistinctSubsetSums_two_pow_image (k + 1)⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (by omega)⟩
    · rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)),
        Finset.card_range]

/-- The extremal Erdős subset-sum threshold `ES(n)`: the least `m : ℕ` such that there exists
an `n`-element subset `A ⊆ Finset.Icc 1 m` having distinct subset sums. -/
noncomputable def esSeq (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ A.card = n ∧ A.HasDistinctSubsetSums}

/-- Definitional unfolding of `Nat.esSeq`. -/
theorem esSeq_def (n : ℕ) :
    esSeq n =
      sInf {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ A.card = n ∧ A.HasDistinctSubsetSums} :=
  rfl

private lemma esSeq_set_nonempty (n : ℕ) :
    {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ A.card = n ∧ A.HasDistinctSubsetSums}.Nonempty :=
  exists_witness_two_pow n

/-- Existence of an extremal witness achieving `ES(n)`. -/
theorem exists_hasDistinctSubsetSums_esSeq (n : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (esSeq n) ∧ A.card = n ∧ A.HasDistinctSubsetSums :=
  Nat.sInf_mem (esSeq_set_nonempty n)

/-- Upper bound for `ES(n)` from an explicit witness in `{1, ..., m}`. -/
theorem esSeq_le_of_exists {n m : ℕ}
    (h : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ A.card = n ∧ A.HasDistinctSubsetSums) :
    esSeq n ≤ m :=
  Nat.sInf_le h

/-- Lower bound `k ≤ ES(n)` when no `n`-element sum-distinct subset exists inside `{1, ..., m}`
for any `m < k`. -/
theorem le_esSeq_of_forall {n k : ℕ}
    (h : ∀ m < k, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 m → A.card = n → ¬ A.HasDistinctSubsetSums) :
    k ≤ esSeq n := by
  by_contra hlt
  have hm : esSeq n < k := Nat.lt_of_not_ge hlt
  obtain ⟨A, hsub, hcard, hsd⟩ := exists_hasDistinctSubsetSums_esSeq n
  exact h (esSeq n) hm A hsub hcard hsd

/-- Sharper lower bound `m + 1 ≤ ES(n)` when no `n`-element sum-distinct subset lies in
`{1, ..., m}`. -/
theorem lt_esSeq_of_not_exists {n m : ℕ}
    (h : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 m → A.card = n → ¬ A.HasDistinctSubsetSums) :
    m < esSeq n := by
  obtain ⟨A, hsub, hcard, hsd⟩ := exists_hasDistinctSubsetSums_esSeq n
  by_contra hle
  have hm : esSeq n ≤ m := Nat.le_of_not_gt hle
  exact h A (hsub.trans (Finset.Icc_subset_Icc_right hm)) hcard hsd

/-- Every sum-distinct subset of `{1, ..., m}` of size `n` forces `ES(n) ≤ m`. -/
theorem esSeq_le_of_hasDistinctSubsetSums {n m : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 m) (hcard : A.card = n) (hsd : A.HasDistinctSubsetSums) :
    esSeq n ≤ m :=
  esSeq_le_of_exists ⟨A, hsub, hcard, hsd⟩

/-- Exact value `ES(0) = 0`. -/
@[simp]
theorem esSeq_zero : esSeq 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    esSeq_le_of_exists ⟨∅, Finset.empty_subset _, Finset.card_empty,
      Finset.hasDistinctSubsetSums_empty⟩

/-- For `n ≥ 1`, `0 < ES(n)`. -/
theorem esSeq_pos {n : ℕ} (hn : 0 < n) : 0 < esSeq n := by
  refine lt_esSeq_of_not_exists fun A hsub hcard _ ↦ ?_
  have h0 : A.card ≤ 0 := by
    simpa using Finset.card_le_card hsub
  omega

/-- Power-of-two upper bound `ES(n) ≤ 2 ^ (n - 1)` for `n ≥ 1`. -/
theorem esSeq_le_two_pow_pred {n : ℕ} (hn : 0 < n) : esSeq n ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine esSeq_le_of_exists ⟨(Finset.range (k + 1)).image (2 ^ ·), ?_, ?_,
    hasDistinctSubsetSums_two_pow_image (k + 1)⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (by omega)⟩
  · rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)),
      Finset.card_range]

/-- Monotonicity of `ES`: `m ≤ n → ES(m) ≤ ES(n)`. -/
theorem esSeq_mono {m n : ℕ} (hmn : m ≤ n) : esSeq m ≤ esSeq n := by
  obtain ⟨A, hsub, hcard, hsd⟩ := exists_hasDistinctSubsetSums_esSeq n
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hmn)
  exact esSeq_le_of_exists ⟨B, hBA.trans hsub, hBcard, hsd.subset hBA⟩

/-- For any positive `n`-element sum-distinct set `A ⊆ Icc 1 m`, every nonempty subset sum lies
in `Icc 1 (n * m)`, giving `2 ^ n - 1 ≤ n * m`. -/
theorem two_pow_sub_one_le_mul_of_hasDistinctSubsetSums {A : Finset ℕ} {m : ℕ}
    (hsub : A ⊆ Finset.Icc 1 m) (hsd : A.HasDistinctSubsetSums) :
    2 ^ A.card - 1 ≤ A.card * m := by
  classical
  have hsub_sum : A.subsetSum.erase 0 ⊆ Finset.Icc 1 (A.card * m) := by
    intro y hy
    obtain ⟨hne, hy_mem⟩ := Finset.mem_erase.1 hy
    obtain ⟨S, hSA, rfl⟩ := Finset.mem_subsetSum_iff.1 hy_mem
    have hpos : 0 < ∑ b ∈ S, b := Nat.pos_of_ne_zero hne
    have hle : ∑ b ∈ S, b ≤ A.card * m := by
      calc ∑ b ∈ S, b
        _ ≤ ∑ _b ∈ S, m := Finset.sum_le_sum fun b hb ↦ (Finset.mem_Icc.1 (hsub (hSA hb))).2
        _ = S.card * m := by simp
        _ ≤ A.card * m := Nat.mul_le_mul_right m (Finset.card_le_card hSA)
    exact Finset.mem_Icc.2 ⟨hpos, hle⟩
  have hcard1 : #(A.subsetSum.erase 0) = 2 ^ A.card - 1 := by
    rw [Finset.card_erase_of_mem Finset.zero_mem_subsetSum,
      (Finset.hasDistinctSubsetSums_iff_card_subsetSum).1 hsd]
  calc 2 ^ A.card - 1
    _ = #(A.subsetSum.erase 0) := hcard1.symm
    _ ≤ #(Finset.Icc 1 (A.card * m)) := Finset.card_le_card hsub_sum
    _ = A.card * m := by simp

/-- Erdős's pigeonhole lower bound `2 ^ n - 1 ≤ n * ES(n)`. -/
theorem two_pow_sub_one_le_mul_esSeq (n : ℕ) : 2 ^ n - 1 ≤ n * esSeq n := by
  obtain ⟨A, hsub, hcard, hsd⟩ := exists_hasDistinctSubsetSums_esSeq n
  simpa [hcard] using two_pow_sub_one_le_mul_of_hasDistinctSubsetSums hsub hsd

/-- For `n ≥ 3`, `n < ES(n)` strictly. -/
theorem lt_esSeq_of_three_le {n : ℕ} (hn : 3 ≤ n) : n < esSeq n := by
  refine lt_esSeq_of_not_exists fun A hsub hcard hsd ↦ ?_
  have hAeq : A = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, Nat.card_Icc]
    omega
  subst hAeq
  have h12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 n := fun x hx ↦ by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · rcases Finset.mem_singleton.1 hx with rfl; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have h3 : ({3} : Finset ℕ) ⊆ Finset.Icc 1 n := fun x hx ↦ by
    rcases Finset.mem_singleton.1 hx with rfl
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have heq := (Finset.hasDistinctSubsetSums_iff.1 hsd) h12 h3 (by decide)
  have hmem : (1 : ℕ) ∈ ({3} : Finset ℕ) := heq ▸ Finset.mem_insert_self 1 {2}
  simp at hmem

/-- General positive-element lower bound: if `A : Finset ℕ` has `A ⊆ Icc 1 m`, `A.card = n`, and
distinct subset sums, then `ES(n) ≤ m`. (Convenient corollary for graph lower bounds.) -/
theorem esSeq_le_of_subset_Icc {n m : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 m) (hcard : A.card = n) (hsd : A.HasDistinctSubsetSums) :
    esSeq n ≤ m :=
  esSeq_le_of_exists ⟨A, hsub, hcard, hsd⟩

/-! ### Erdős–Moser variance identity and lower bound -/

/-- The sum of squares of the `k` largest positive integers `≤ m`, namely
`∑ j ∈ Finset.range k, (m - j) ^ 2`. -/
def topSqSum (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (m - j) ^ 2

/-- Definitional unfolding of `Nat.topSqSum`. -/
theorem topSqSum_def (m k : ℕ) :
    topSqSum m k = ∑ j ∈ Finset.range k, (m - j) ^ 2 :=
  rfl

@[simp]
theorem topSqSum_zero_right (m : ℕ) : topSqSum m 0 = 0 := by simp [topSqSum]

@[simp]
theorem topSqSum_succ_right (m k : ℕ) :
    topSqSum m (k + 1) = topSqSum m k + (m - k) ^ 2 := by
  simp [topSqSum, Finset.sum_range_succ]

/-- Monotonicity of `topSqSum` in `m`. -/
theorem topSqSum_mono_left {m₁ m₂ k : ℕ} (h : m₁ ≤ m₂) :
    topSqSum m₁ k ≤ topSqSum m₂ k := by
  refine Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left (Nat.sub_le_sub_right h j) 2

/-- Upper bound for `∑ a ∈ A, a ^ 2` when `A ⊆ Finset.Icc 1 m` with `A.card = k`: reordering `A`
in strictly increasing order puts the `j`-th element at most `m - (k - 1 - j)`. -/
theorem sum_sq_le_topSqSum {A : Finset ℕ} {m : ℕ} (hsub : A ⊆ Finset.Icc 1 m) :
    ∑ a ∈ A, a ^ 2 ≤ topSqSum m A.card := by
  let k := A.card
  let e : Fin k ≃o A := A.orderIsoOfFin rfl
  let f : Fin k → ℕ := fun i ↦ (e i).val
  have hf_strict : StrictMono f := fun i j hij ↦ e.strictMono hij
  have hsum_eq : ∑ a ∈ A, a ^ 2 = ∑ i : Fin k, f i ^ 2 := by
    rw [← Finset.sum_coe_sort A]
    exact (Fintype.sum_equiv e (fun i ↦ (e i).val ^ 2) (fun a : A ↦ a.val ^ 2) fun _ ↦ rfl).symm
  have hf_le : ∀ i : Fin k, f i ≤ m - (k - 1 - i.val) := by
    intro i
    have hi_gap : ∀ a b : Fin k, a ≤ b → b.val - a.val ≤ f b - f a := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      have hk_bound : ∀ t : ℕ, (h : a.val + t < k) →
          t ≤ f ⟨a.val + t, h⟩ - f a := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro hlt
          have ht1 : a.val + t < k := by omega
          have hstep : f ⟨a.val + t, ht1⟩ < f ⟨a.val + (t + 1), hlt⟩ :=
            hf_strict (Fin.mk_lt_mk.2 (by omega))
          have ih' := ih ht1
          have hfa : f a ≤ f ⟨a.val + t, ht1⟩ :=
            hf_strict.monotone (Fin.mk_le_mk.2 (by omega))
          omega
      have hd_eq : b = ⟨a.val + d, by omega⟩ := Fin.ext hd
      have hres := hk_bound d (by omega)
      rw [← hd_eq] at hres
      omega
    have hlast : (k - 1) - i.val ≤ f ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos i).ne')
        Nat.zero_lt_one⟩ - f i :=
      hi_gap i ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos i).ne') Nat.zero_lt_one⟩
        (Fin.mk_le_mk.2 (by omega))
    have htop : f ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos i).ne') Nat.zero_lt_one⟩ ≤ m :=
      (Finset.mem_Icc.1 (hsub (e _).property)).2
    have hfi : f i ≤ f ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos i).ne') Nat.zero_lt_one⟩ :=
      hf_strict.monotone (Fin.mk_le_mk.2 (by omega))
    omega
  rw [hsum_eq, topSqSum, ← Fin.sum_univ_eq_sum_range (fun j ↦ (m - j) ^ 2)]
  have hrev : ∑ j : Fin k, (m - j.val) ^ 2 = ∑ i : Fin k, (m - (k - 1 - i.val)) ^ 2 := by
    refine (Fintype.sum_equiv (Equiv.ofBijective (fun i : Fin k ↦ (⟨k - 1 -
      i.val, by omega⟩ : Fin k))
      ⟨fun a b hab ↦ Fin.ext (by
        have h1 : k - 1 - a.val = k - 1 - b.val := congrArg Fin.val hab
        omega), fun j ↦ ⟨⟨k - 1 - j.val, by omega⟩, Fin.ext (by simp only; omega)⟩⟩)
      (fun i ↦ (m - (k - 1 - i.val)) ^ 2) (fun j ↦ (m - j.val) ^ 2) fun _ ↦ rfl).symm
  rw [hrev]
  exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hf_le i) 2

end Nat

namespace Finset

/-- Signed subset-sum variance identity over `ℤ`:
`∑ S ∈ A.powerset, (2 * ∑ a ∈ S, a - ∑ a ∈ A, a) ^ 2 = 2 ^ #A * ∑ a ∈ A, a ^ 2`. -/
theorem sum_sq_sum_sub_sq_powerset_int (A : Finset ℤ) :
    ∑ S ∈ A.powerset, (2 * (∑ a ∈ S, a) - ∑ a ∈ A, a) ^ 2 =
      (2 : ℤ) ^ A.card * ∑ a ∈ A, a ^ 2 := by
  classical
  let sgn (a : ℤ) (S : Finset ℤ) : ℤ := if a ∈ S then 1 else -1
  have hdiff : ∀ S ∈ A.powerset,
      2 * (∑ a ∈ S, a) - ∑ a ∈ A, a = ∑ a ∈ A, sgn a S * a := by
    intro S hS
    have hSA : S ⊆ A := mem_powerset.1 hS
    have hs1 : ∑ a ∈ A, (if a ∈ S then a else 0) = ∑ a ∈ S, a := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hSA]
    have hs2 : ∑ a ∈ A, (if a ∈ S then 1 else (-1 : ℤ)) * a =
        ∑ a ∈ A, (2 * (if a ∈ S then a else 0) - a) := by
      refine sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ S
      · simp [ha]; ring
      · simp [ha]
    rw [hs2, sum_sub_distrib, ← mul_sum, hs1]
  rw [sum_congr rfl fun S hS ↦ congrArg (· ^ 2) (hdiff S hS)]
  have hexpand : ∀ S : Finset ℤ,
      (∑ a ∈ A, sgn a S * a) ^ 2 =
        ∑ a ∈ A, ∑ b ∈ A, (sgn a S * sgn b S) * (a * b) := by
    intro S
    rw [sq, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    ring
  rw [sum_congr rfl fun S _ ↦ hexpand S]
  rw [sum_comm]
  have hswap : ∀ a ∈ A, ∑ S ∈ A.powerset, ∑ b ∈ A, (sgn a S * sgn b S) * (a * b) =
      ∑ b ∈ A, (∑ S ∈ A.powerset, sgn a S * sgn b S) * (a * b) := by
    intro a _
    rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_mul]
  rw [sum_congr rfl hswap]
  have horth : ∀ a ∈ A, ∀ b ∈ A,
      ∑ S ∈ A.powerset, sgn a S * sgn b S = if a = b then (2 : ℤ) ^ A.card else 0 := by
    intro a ha b hb
    split_ifs with hab
    · subst hab
      have hone : ∀ S ∈ A.powerset, sgn a S * sgn a S = (1 : ℤ) := fun S _ ↦ by
        by_cases haS : a ∈ S <;> simp [sgn, haS]
      rw [sum_congr rfl hone, sum_const, card_powerset, nsmul_eq_mul, mul_one]
      norm_cast
    · let toggle (S : Finset ℤ) : Finset ℤ := if a ∈ S then S.erase a else insert a S
      have htog_mem : ∀ S ∈ A.powerset, toggle S ∈ A.powerset := by
        intro S hS
        rw [mem_powerset] at hS ⊢
        by_cases haS : a ∈ S
        · simp [toggle, haS, (Finset.erase_subset a S).trans hS]
        · simp [toggle, haS, insert_subset_iff.2 ⟨ha, hS⟩]
      have htog_invol : ∀ S ∈ A.powerset, toggle (toggle S) = S := by
        intro S _
        by_cases haS : a ∈ S
        · simp [toggle, haS, insert_erase haS]
        · simp [toggle, haS, erase_insert haS]
      have hsum_neg :
          (∑ S ∈ A.powerset, sgn a S * sgn b S) =
            ∑ S ∈ A.powerset, -(sgn a S * sgn b S) := by
        refine sum_bij (fun S _ ↦ toggle S) htog_mem
          (fun S₁ h₁ S₂ h₂ heq ↦ ?_) (fun S hS ↦ ⟨toggle S, htog_mem S hS, htog_invol S hS⟩)
          (fun S _ ↦ ?_)
        · have := congrArg toggle heq
          simpa [htog_invol S₁ h₁, htog_invol S₂ h₂] using this
        · have hne : b ≠ a := Ne.symm hab
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
            simp [sgn, toggle, haS, hbS, mem_erase, mem_insert, hne]
      rw [sum_neg_distrib] at hsum_neg
      omega
  calc ∑ a ∈ A, ∑ b ∈ A, (∑ S ∈ A.powerset, sgn a S * sgn b S) * (a * b)
    _ = ∑ a ∈ A, ∑ b ∈ A, (if a = b then (2 : ℤ) ^ A.card else 0) * (a * b) := by
        refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
        rw [horth a ha b hb]
    _ = ∑ a ∈ A, (2 : ℤ) ^ A.card * a ^ 2 := by
        refine sum_congr rfl fun a ha ↦ ?_
        have hterm : ∑ b ∈ A, (if a = b then (2 : ℤ) ^ A.card else 0) * (a * b) =
            (2 : ℤ) ^ A.card * a ^ 2 := by
          have hcongr : ∑ b ∈ A, (if a = b then (2 : ℤ) ^ A.card else 0) * (a * b) =
              ∑ b ∈ A, if b = a then (2 : ℤ) ^ A.card * (a * a) else 0 :=
            sum_congr rfl fun b _ ↦ by
              by_cases hba : b = a
              · subst hba; simp
              · simp [hba, Ne.symm hba]
          rw [hcongr, sum_ite_eq' A a (fun _ ↦ (2 : ℤ) ^ A.card * (a * a))]
          simp [ha, sq]
        exact hterm
    _ = (2 : ℤ) ^ A.card * ∑ a ∈ A, a ^ 2 := by rw [← mul_sum]

/-- Purely arithmetic lower bound on the sum of squares of `n` integers spaced by at least `2`
between adjacent sorted terms: `(n : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * ∑ i : Fin n, f i ^ 2`. -/
private lemma mul_sq_sum_ge_of_spaced_int {n : ℕ} (f : Fin n → ℤ)
    (hf : ∀ i j : Fin n, i < j → f i + 2 ≤ f j) :
    (n : ℤ) * ((n : ℤ) ^ 2 - 1) ≤ 3 * ∑ i : Fin n, f i ^ 2 := by
  have hdiff : ∀ a b : Fin n, a ≤ b → 2 * ((b : ℤ) - a) ≤ f b - f a := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hstep : ∀ t : ℕ, (h : a.val + t < n) → 2 * (t : ℤ) ≤ f ⟨a.val + t, h⟩ - f a := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro hlt
        have ht1 : a.val + t < n := by omega
        have hlt_step := hf ⟨a.val + t, ht1⟩ ⟨a.val + (t + 1), hlt⟩ (Fin.mk_lt_mk.2 (by omega))
        have ih' := ih ht1
        push_cast
        omega
    have hd_eq : b = ⟨a.val + d, by omega⟩ := Fin.ext hd
    have hres := hstep d (by omega)
    rw [← hd_eq] at hres
    have : (b : ℤ) - a = d := by omega
    rw [this]
    exact hres
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 ≤ 2 * (n : ℤ) * ∑ i : Fin n, f i ^ 2 := by
    have hid : ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 =
        2 * (n : ℤ) * (∑ i : Fin n, f i ^ 2) - 2 * (∑ i : Fin n, f i) ^ 2 := by
      have hex : ∀ i j : Fin n, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - (2 : ℤ) * f i * f j :=
        fun i j ↦ by ring
      simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : ∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) * f i * f j = 2 * (∑ i : Fin n, f i) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hconst1 : ∑ i : Fin n, (n : ℤ) * f i ^ 2 = (n : ℤ) * ∑ i : Fin n, f i ^ 2 :=
        (Finset.mul_sum Finset.univ (fun i ↦ f i ^ 2) (n : ℤ)).symm
      rw [hmul, hconst1]
      ring
    rw [hid]
    have hsq : 0 ≤ 2 * (∑ i : Fin n, f i) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    omega
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (2 * ((i : ℤ) - j)) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, (f i - f j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases le_total i j with hij | hij
    · have hle := hdiff i j hij
      have hnonneg : (0 : ℤ) ≤ 2 * ((j : ℤ) - i) := by omega
      have hfn : (0 : ℤ) ≤ f j - f i := by omega
      have hsq : (2 * ((j : ℤ) - i)) ^ 2 ≤ (f j - f i) ^ 2 :=
        (sq_le_sq₀ hnonneg hfn).2 hle
      have h1' : (2 * ((i : ℤ) - j)) ^ 2 = (2 * ((j : ℤ) - i)) ^ 2 := by ring
      have h2' : (f i - f j) ^ 2 = (f j - f i) ^ 2 := by ring
      rw [h1', h2']; exact hsq
    · have hle := hdiff j i hij
      have hnonneg : (0 : ℤ) ≤ 2 * ((i : ℤ) - j) := by omega
      have hfn : (0 : ℤ) ≤ f i - f j := by omega
      exact (sq_le_sq₀ hnonneg hfn).2 hle
  have h3 : 3 * ∑ i : Fin n, ∑ j : Fin n, (2 * ((i : ℤ) - j)) ^ 2 =
      2 * (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) := by
    have hsum_id : ∀ m : ℕ, 6 * ∑ i ∈ Finset.range m, (i : ℤ) ^ 2 =
        (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast; ring
    have hsum_lin : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, (i : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast; ring
    have h1n : ∑ i : Fin n, (i : ℤ) ^ 2 = ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℤ) ^ 2) n
    have h2n : ∑ i : Fin n, (i : ℤ) = ∑ i ∈ Finset.range n, (i : ℤ) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℤ)) n
    have hex2 : ∑ i : Fin n, ∑ j : Fin n, (2 * ((i : ℤ) - j)) ^ 2 =
        4 * (2 * (n : ℤ) * ∑ i : Fin n, (i : ℤ) ^ 2 - 2 * (∑ i : Fin n, (i : ℤ)) ^ 2) := by
      have hx : ∀ i j : Fin n, (2 * ((i : ℤ) - j)) ^ 2 =
          4 * ((i : ℤ) ^ 2 + (j : ℤ) ^ 2 - 2 * i * j) := fun i j ↦ by ring
      simp_rw [hx, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : ∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) * (i : ℤ) * (j : ℤ) =
          2 * (∑ i : Fin n, (i : ℤ)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hconst1 : ∑ i : Fin n, (n : ℤ) * (i : ℤ) ^ 2 = (n : ℤ) * ∑ i : Fin n, (i : ℤ) ^ 2 :=
        (Finset.mul_sum Finset.univ (fun i : Fin n ↦ (i : ℤ) ^ 2) (n : ℤ)).symm
      rw [hmul, hconst1]
      ring
    rw [hex2, h1n, h2n]
    have ha := hsum_id n
    have hb := hsum_lin n
    calc 3 * (4 * (2 * (n : ℤ) * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 -
          2 * (∑ i ∈ Finset.range n, (i : ℤ)) ^ 2))
      _ = 4 * (n : ℤ) * (6 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2) -
          6 * (2 * ∑ i ∈ Finset.range n, (i : ℤ)) ^ 2 := by ring
      _ = 4 * (n : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1)) -
          6 * ((n : ℤ) * ((n : ℤ) - 1)) ^ 2 := by rw [ha, hb]
      _ = 2 * (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) := by ring
  cases n with
  | zero => simp
  | succ m =>
    have hcomb : 2 * ((m + 1 : ℕ) : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) ^ 2 - 1) ≤
        6 * ((m + 1 : ℕ) : ℤ) * ∑ i : Fin (m + 1), f i ^ 2 := by
      calc 2 * ((m + 1 : ℕ) : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) ^ 2 - 1)
        _ = 3 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (2 * ((i : ℤ) - j)) ^ 2 := h3.symm
        _ ≤ 3 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (f i - f j) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 3 * (2 * ((m + 1 : ℕ) : ℤ) * ∑ i : Fin (m + 1), f i ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 6 * ((m + 1 : ℕ) : ℤ) * ∑ i : Fin (m + 1), f i ^ 2 := by ring
    have hcomb' : (2 * ((m + 1 : ℕ) : ℤ)) * (((m + 1 : ℕ) : ℤ) *
          (((m + 1 : ℕ) : ℤ) ^ 2 - 1)) ≤
        (2 * ((m + 1 : ℕ) : ℤ)) * (3 * ∑ i : Fin (m + 1), f i ^ 2) := by
      calc (2 * ((m + 1 : ℕ) : ℤ)) * (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) ^ 2 - 1))
        _ = 2 * ((m + 1 : ℕ) : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) ^ 2 - 1) := by ring
        _ ≤ 6 * ((m + 1 : ℕ) : ℤ) * ∑ i : Fin (m + 1), f i ^ 2 := hcomb
        _ = (2 * ((m + 1 : ℕ) : ℤ)) * (3 * ∑ i : Fin (m + 1), f i ^ 2) := by ring
    exact le_of_mul_le_mul_left hcomb'
      (mul_pos (by norm_num) (Int.natCast_pos.2 (Nat.succ_pos m)))

/-- **Erdős–Moser second-moment inequality**: if `A : Finset ℕ` has distinct subset sums, then
`4 ^ #A - 1 ≤ 3 * ∑ a ∈ A, a ^ 2`. -/
theorem erdos_moser_bound {A : Finset ℕ} (hA : A.HasDistinctSubsetSums) :
    4 ^ A.card - 1 ≤ 3 * ∑ a ∈ A, a ^ 2 := by
  classical
  let A_z : Finset ℤ := A.image (Int.ofNat)
  have hcard_z : A_z.card = A.card :=
    Finset.card_image_of_injective A Int.ofNat_injective
  have hsd_z : A_z.HasDistinctSubsetSums := by
    have hmap : A_z = A.map ⟨Int.ofNat, Int.ofNat_injective⟩ := by
      ext x; simp [A_z]
    rw [hmap]
    exact hA.map (Nat.castAddMonoidHom ℤ) Int.ofNat_injective
  let T : ℤ := ∑ a ∈ A_z, a
  let val : Finset ℤ → ℤ := fun S ↦ 2 * (∑ a ∈ S, a) - T
  have hval_inj : (A_z.powerset : Set (Finset ℤ)).InjOn val := by
    intro S hS T' hT' heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hT'
    have hsum : ∑ a ∈ S, a = ∑ a ∈ T', a := by
      dsimp only [val] at heq
      omega
    exact Finset.hasDistinctSubsetSums_iff.1 hsd_z hS hT' hsum
  let vals : Finset ℤ := A_z.powerset.image val
  have hvals_card : vals.card = 2 ^ A.card := by
    rw [Finset.card_image_of_injOn hval_inj, Finset.card_powerset, hcard_z]
  let e : Fin (2 ^ A.card) ≃o vals := vals.orderIsoOfFin hvals_card
  let f : Fin (2 ^ A.card) → ℤ := fun i ↦ (e i).val
  have hf_strict : StrictMono f := fun i j hij ↦ e.strictMono hij
  have hf_parity : ∀ x ∈ vals, ∃ k : ℤ, x = 2 * k - T := by
    intro x hx
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨∑ a ∈ S, a, rfl⟩
  have hf_spaced : ∀ i j : Fin (2 ^ A.card), i < j → f i + 2 ≤ f j := by
    intro i j hij
    have hlt : f i < f j := hf_strict hij
    obtain ⟨ki, hki⟩ := hf_parity (e i).val (e i).property
    obtain ⟨kj, hkj⟩ := hf_parity (e j).val (e j).property
    have hmod : f j - f i = 2 * (kj - ki) := by
      dsimp only [f]
      omega
    omega
  have hlow := mul_sq_sum_ge_of_spaced_int f hf_spaced
  have hsum_vals : ∑ i : Fin (2 ^ A.card), f i ^ 2 = ∑ x ∈ vals, x ^ 2 := by
    rw [← Finset.sum_coe_sort vals]
    exact Fintype.sum_equiv e (fun i ↦ (e i).val ^ 2) (fun x : vals ↦ x.val ^ 2) fun _ ↦ rfl
  have hsum_pow : ∑ x ∈ vals, x ^ 2 = ∑ S ∈ A_z.powerset, val S ^ 2 :=
    Finset.sum_image fun S hS T' hT' h ↦ hval_inj hS hT' h
  have hvar := sum_sq_sum_sub_sq_powerset_int A_z
  have hsum_sq_z : ∑ a ∈ A_z, a ^ 2 = ∑ a ∈ A, ((a : ℤ) ^ 2) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ Int.ofNat.inj h)]
    rfl
  have h4pow : ((2 ^ A.card : ℕ) : ℤ) ^ 2 = ((4 ^ A.card : ℕ) : ℤ) := by
    have hpow4 : (2 ^ A.card) ^ 2 = 4 ^ A.card := by
      calc (2 ^ A.card) ^ 2 = 2 ^ (A.card * 2) := (pow_mul 2 A.card 2).symm
        _ = 2 ^ (2 * A.card) := by rw [mul_comm]
        _ = (2 ^ 2) ^ A.card := pow_mul 2 2 A.card
        _ = 4 ^ A.card := by norm_num
    exact_mod_cast hpow4
  have hfinal_z : ((4 ^ A.card : ℕ) : ℤ) - 1 ≤ 3 * ∑ a ∈ A, ((a : ℤ) ^ 2) := by
    have h1' : ((2 ^ A.card : ℕ) : ℤ) * (((2 ^ A.card : ℕ) : ℤ) ^ 2 - 1) ≤
        3 * ((2 : ℤ) ^ A.card * ∑ a ∈ A, (a : ℤ) ^ 2) := by
      calc ((2 ^ A.card : ℕ) : ℤ) * (((2 ^ A.card : ℕ) : ℤ) ^ 2 - 1)
        _ ≤ 3 * ∑ i : Fin (2 ^ A.card), f i ^ 2 := hlow
        _ = 3 * ∑ S ∈ A_z.powerset, val S ^ 2 := by rw [hsum_vals, hsum_pow]
        _ = 3 * ((2 : ℤ) ^ A_z.card * ∑ a ∈ A_z, a ^ 2) := by
            rw [show (∑ S ∈ A_z.powerset, val S ^ 2) =
              ∑ S ∈ A_z.powerset, (2 * (∑ a ∈ S, a) - ∑ a ∈ A_z, a) ^ 2 from rfl, hvar]
        _ = 3 * ((2 : ℤ) ^ A.card * ∑ a ∈ A, (a : ℤ) ^ 2) := by rw [hcard_z, hsum_sq_z]
    rw [h4pow] at h1'
    have h2pos : (0 : ℤ) < ((2 ^ A.card : ℕ) : ℤ) := Int.natCast_pos.2 (Nat.two_pow_pos _)
    have hpow_eq : ((2 : ℤ) ^ A.card) = ((2 ^ A.card : ℕ) : ℤ) := by norm_cast
    rw [hpow_eq] at h1'
    have h1'' : ((2 ^ A.card : ℕ) : ℤ) * (((4 ^ A.card : ℕ) : ℤ) - 1) ≤
        ((2 ^ A.card : ℕ) : ℤ) * (3 * ∑ a ∈ A, (a : ℤ) ^ 2) := by
      simpa [mul_left_comm] using h1'
    exact le_of_mul_le_mul_left h1'' h2pos
  have hnat : 4 ^ A.card - 1 ≤ 3 * ∑ a ∈ A, a ^ 2 := by
    have h1le : 1 ≤ 4 ^ A.card := Nat.one_le_pow A.card 4 (by decide)
    have hcast : ((4 ^ A.card - 1 : ℕ) : ℤ) ≤ ((3 * ∑ a ∈ A, a ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1le, Nat.cast_one]
      simpa [Nat.cast_sum] using hfinal_z
    exact Nat.cast_le.1 hcast
  exact hnat

/-- Combined Erdős–Moser top-squares bound for `A ⊆ Icc 1 m` with distinct subset sums:
`4 ^ #A - 1 ≤ 3 * Nat.topSqSum m #A`. -/
theorem four_pow_sub_one_le_three_mul_topSqSum {A : Finset ℕ} {m : ℕ}
    (hsub : A ⊆ Finset.Icc 1 m) (hsd : A.HasDistinctSubsetSums) :
    4 ^ A.card - 1 ≤ 3 * Nat.topSqSum m A.card :=
  (erdos_moser_bound hsd).trans (Nat.mul_le_mul_left 3 (Nat.sum_sq_le_topSqSum hsub))

end Finset

namespace Nat

open Finset

/-- Erdős–Moser top-squares lower bound specialized to `ES(n)`:
`4 ^ n - 1 ≤ 3 * topSqSum (esSeq n) n`. -/
theorem four_pow_sub_one_le_three_mul_topSqSum_esSeq (n : ℕ) :
    4 ^ n - 1 ≤ 3 * topSqSum (esSeq n) n := by
  obtain ⟨A, hsub, hcard, hsd⟩ := exists_hasDistinctSubsetSums_esSeq n
  simpa [hcard] using Finset.four_pow_sub_one_le_three_mul_topSqSum hsub hsd

/-! ### Exact initial values `ES(1)` through `ES(7)` -/

/-- Exact value `ES(1) = 1`. -/
@[simp]
theorem esSeq_one : esSeq 1 = 1 :=
  le_antisymm (by simpa using esSeq_le_two_pow_pred (n := 1) (by decide))
    (esSeq_pos (by decide))

/-- Exact value `ES(2) = 2`. -/
@[simp]
theorem esSeq_two : esSeq 2 = 2 := by
  refine le_antisymm (by simpa using esSeq_le_two_pow_pred (n := 2) (by decide)) ?_
  have h := two_pow_sub_one_le_mul_esSeq 2
  omega

/-- Exact value `ES(3) = 4`. -/
@[simp]
theorem esSeq_three : esSeq 3 = 4 := by
  refine le_antisymm (by simpa using esSeq_le_two_pow_pred (n := 3) (by decide)) ?_
  have h := lt_esSeq_of_three_le (n := 3) (by decide)
  omega

/-- Exact value `ES(4) = 7`. -/
@[simp]
theorem esSeq_four : esSeq 4 = 7 := by
  refine le_antisymm ?_ ?_
  · refine esSeq_le_of_exists ⟨{3, 5, 6, 7}, ?_, by decide, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    · rw [Finset.hasDistinctSubsetSums_iff_card_image]
      decide
  · refine lt_esSeq_of_not_exists fun A hsub hcard hsd ↦ ?_
    have hfin : ∀ B ∈ (Finset.Icc 1 6).powersetCard 4,
        (B.powerset.image (fun S ↦ ∑ x ∈ S, x)).card ≠ 2 ^ B.card := by
      decide
    have hcard_eq : (A.powerset.image (fun S ↦ ∑ x ∈ S, x)).card = 2 ^ A.card :=
      Finset.hasDistinctSubsetSums_iff_card_image.1 hsd
    exact hfin A (Finset.mem_powersetCard.2 ⟨hsub, hcard⟩) hcard_eq

end Nat
