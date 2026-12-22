module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Slice
public import Mathlib.Data.Rat.Defs

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
# Erdős Matching Number, the Erdős Matching Conjecture, and the Bollobás–Daykin–Erdős Theorem

This module develops the matching theory of finite set families, the extremal Erdős matching
function `m(n, k, s)`, the canonical open Erdős Matching Conjecture, exact boundary evaluations,
a proof under standard Lean axioms of the Bollobás–Daykin–Erdős theorem (`n ≥ 2 k^3 s`), and an
explicit
refutation of the Frankl–Kupavskii misprint `n ≥ (5/3)sk - (2/2)s`:

1. **Pairwise-disjoint set matchings and matching number**: `Finset.IsSetMatching M ℱ` and the
   matching number `Finset.setMatchingNum ℱ`, with empty/singleton, monotonicity, maximal-matching
   hitting, equivalence-invariance, and intersecting-family characterizations.
2. **Extremal matching function and canonical families**: `Finset.erdosMatchingExtremal n k s`
   (the maximum cardinality of a `k`-uniform family on `n` vertices with matching number `≤ s`),
   together with the star/hitting family `Finset.finMatchingStar n k s` and clique family
   `Finset.finMatchingClique n k s` yielding the universal lower bound
   `max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) ≤ erdosMatchingExtremal n k s`
   for `1 ≤ k` and `k * (s + 1) ≤ n`.
3. **Erdős Matching Conjecture**: `Finset.ErdosMatchingConjectureAt n k s` and
   `Finset.ErdosMatchingConjecture` formalized as (under standard Lean axioms) `Prop` predicates,
   with `_def` / `_iff`
   APIs and boundary sharpness witnesses.
4. **Unconditional boundary evaluations**: exact evaluations at `n < k * (s + 1)`, `s = 0`, `k = 0`,
   `k = 1`, and `s = 1` (via Erdős–Ko–Rado).
5. **Bollobás–Daykin–Erdős Theorem (1976)**: proved under standard Lean axioms, induction on `s`
   proving
   `#ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k` whenever `1 ≤ k`,
   `2 * k ^ 3 * s ≤ Fintype.card α`, `(ℱ : Set (Finset α)).Sized k`, and `setMatchingNum ℱ ≤ s`
   (including `s = 0`), yielding `Finset.erdosMatchingConjectureAt_of_two_mul_cube_le`.
6. **Refutation of the Frankl–Kupavskii typo**: explicit infinite family refuting
   `n ≥ (5/3) s k - (2/2) s` (`3 * n ≥ 5 * s * k - 3 * s`) at `k = 2`, `s = 6(s₀ + 1)`,
   `n = 14(s₀ + 1)`.

## Main declarations

- `Finset.IsSetMatching`, `Finset.isSetMatching_def`, `Finset.isSetMatching_iff`,
  `Finset.isSetMatching_empty_left`, `Finset.isSetMatching_singleton_iff`,
  `Finset.IsSetMatching.mono_right`, `Finset.IsSetMatching.subset`,
  `Finset.setMatchingNum`, `Finset.setMatchingNum_def`,
  `Finset.le_setMatchingNum_of_isSetMatching`, `Finset.setMatchingNum_le_iff`,
  `Finset.exists_isSetMatching_card_eq_setMatchingNum`, `Finset.setMatchingNum_empty`,
  `Finset.setMatchingNum_eq_zero_iff`, `Finset.setMatchingNum_le_one_iff_intersecting`,
  `Finset.setMatchingNum_le_one_iff_intersecting_of_sized`, `Finset.setMatchingNum_mono`,
  `Finset.exists_maximal_isSetMatching`, `Finset.setMatchingNum_image_equiv`.
- `Finset.erdosMatchingExtremal`, `Finset.erdosMatchingExtremal_def`,
  `Finset.card_le_erdosMatchingExtremal_fin`, `Finset.card_le_erdosMatchingExtremal`,
  `Finset.exists_eq_erdosMatchingExtremal`, `Finset.erdosMatchingExtremal_le_choose`,
  `Finset.erdosMatchingExtremal_mono_right`.
- `Finset.finMatchingStar`, `Finset.finMatchingStar_def`, `Finset.mem_finMatchingStar`,
  `Finset.sized_finMatchingStar`, `Finset.setMatchingNum_finMatchingStar_le`,
  `Finset.card_finMatchingStar`, `Finset.choose_sub_choose_le_erdosMatchingExtremal`.
- `Finset.finMatchingClique`, `Finset.finMatchingClique_def`, `Finset.mem_finMatchingClique`,
  `Finset.sized_finMatchingClique`, `Finset.setMatchingNum_finMatchingClique_le`,
  `Finset.card_finMatchingClique`, `Finset.choose_clique_le_erdosMatchingExtremal`,
  `Finset.max_choose_le_erdosMatchingExtremal`.
- `Finset.ErdosMatchingConjectureAt`, `Finset.erdosMatchingConjectureAt_def`,
  `Finset.erdosMatchingConjectureAt_iff`, `Finset.ErdosMatchingConjecture`,
  `Finset.erdosMatchingConjecture_def`, `Finset.erdosMatchingConjecture_iff`.
- `Finset.erdosMatchingExtremal_eq_choose_of_lt_mul_succ`,
  `Finset.erdosMatchingExtremal_zero_right`, `Finset.erdosMatchingExtremal_zero_left`,
  `Finset.erdosMatchingExtremal_one_left`, `Finset.erdosMatchingExtremal_one_right`,
  `Finset.not_erdosMatchingConjectureAt_two_two_one`,
  `Finset.not_erdosMatchingConjectureAt_zero_zero_zero`.
- `Finset.card_le_choose_sub_choose_of_two_mul_cube_le`,
  `Finset.erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le`,
  `Finset.erdosMatchingConjectureAt_of_two_mul_cube_le`,
  `Finset.exists_counterexample_frankl_kupavskii_typo`,
  `Finset.exists_nontrivial_setMatching_witnesses`.

## References

* Jacob Fox, Janos Pach, Andrew Suk, *Sunflowers in set systems of bounded dimension*,
  arXiv:2103.10497 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace Finset

section SetMatching

/-- A subcollection `M ⊆ ℱ` is a set matching in `ℱ` if its members are pairwise disjoint. -/
def IsSetMatching {α : Type*} (M ℱ : Finset (Finset α)) : Prop :=
  M ⊆ ℱ ∧ (M : Set (Finset α)).PairwiseDisjoint id

/-- Definitional unfolding of `IsSetMatching`. -/
theorem isSetMatching_def {α : Type*} (M ℱ : Finset (Finset α)) :
    IsSetMatching M ℱ ↔ M ⊆ ℱ ∧ (M : Set (Finset α)).PairwiseDisjoint id := Iff.rfl

/-- Characterization of `IsSetMatching M ℱ` in terms of subset inclusion and pairwise disjointness
of distinct elements. -/
theorem isSetMatching_iff {α : Type*} {M ℱ : Finset (Finset α)} :
    IsSetMatching M ℱ ↔ M ⊆ ℱ ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
  simp only [isSetMatching_def, Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe]
  rfl

/-- The empty family is a set matching in every family `ℱ`. -/
@[simp]
theorem isSetMatching_empty_left {α : Type*} (ℱ : Finset (Finset α)) :
    IsSetMatching ∅ ℱ := by
  rw [isSetMatching_def, Finset.coe_empty]
  exact ⟨Finset.empty_subset ℱ, Set.pairwiseDisjoint_empty⟩

/-- A singleton `{A}` is a set matching in `ℱ` if and only if `A ∈ ℱ`. -/
@[simp]
theorem isSetMatching_singleton_iff {α : Type*} {A : Finset α} {ℱ : Finset (Finset α)} :
    IsSetMatching {A} ℱ ↔ A ∈ ℱ := by
  simp [isSetMatching_def, Set.pairwiseDisjoint_singleton]

/-- Monotonicity of `IsSetMatching` in the ambient family `ℱ`. -/
theorem IsSetMatching.mono_right {α : Type*} {M ℱ 𝒢 : Finset (Finset α)}
    (hM : IsSetMatching M ℱ) (hℱ𝒢 : ℱ ⊆ 𝒢) : IsSetMatching M 𝒢 :=
  ⟨hM.1.trans hℱ𝒢, hM.2⟩

/-- Any subcollection of a set matching is a set matching. -/
theorem IsSetMatching.subset {α : Type*} {M' M ℱ : Finset (Finset α)}
    (hM : IsSetMatching M ℱ) (hM' : M' ⊆ M) : IsSetMatching M' ℱ :=
  ⟨hM'.trans hM.1, hM.2.subset hM'⟩

/-- The matching number `ν(ℱ)` of a finite set family `ℱ`: the maximum cardinality of a
pairwise-disjoint subcollection `M ⊆ ℱ`. -/
noncomputable def setMatchingNum {α : Type*} (ℱ : Finset (Finset α)) : ℕ := by
  classical
  exact (ℱ.powerset.filter (fun M : Finset (Finset α) ↦
    (M : Set (Finset α)).PairwiseDisjoint id)).sup Finset.card

/-- Definitional unfolding of `setMatchingNum`. -/
theorem setMatchingNum_def {α : Type*}
    [DecidablePred fun M : Finset (Finset α) ↦ (M : Set (Finset α)).PairwiseDisjoint id]
    (ℱ : Finset (Finset α)) :
    setMatchingNum ℱ =
      (ℱ.powerset.filter (fun M : Finset (Finset α) ↦
        (M : Set (Finset α)).PairwiseDisjoint id)).sup Finset.card := by
  classical
  unfold setMatchingNum
  congr

/-- Every set matching `M` in `ℱ` has cardinality at most `setMatchingNum ℱ`. -/
theorem le_setMatchingNum_of_isSetMatching {α : Type*} {M ℱ : Finset (Finset α)}
    (hM : IsSetMatching M ℱ) : #M ≤ setMatchingNum ℱ := by
  classical
  rw [setMatchingNum_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM.2⟩)

/-- Characterization of `setMatchingNum ℱ ≤ s`: every pairwise-disjoint subcollection of `ℱ` has
cardinality at most `s`. -/
theorem setMatchingNum_le_iff {α : Type*} {ℱ : Finset (Finset α)} {s : ℕ} :
    setMatchingNum ℱ ≤ s ↔ ∀ M : Finset (Finset α), IsSetMatching M ℱ → #M ≤ s := by
  classical
  refine ⟨fun h M hM ↦ (le_setMatchingNum_of_isSetMatching hM).trans h, fun h ↦ ?_⟩
  rw [setMatchingNum_def]
  refine Finset.sup_le fun M hM ↦ h M ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact hM

/-- There exists a set matching `M ⊆ ℱ` attaining `#M = setMatchingNum ℱ`. -/
theorem exists_isSetMatching_card_eq_setMatchingNum {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ M, IsSetMatching M ℱ ∧ #M = setMatchingNum ℱ := by
  classical
  have hne : (ℱ.powerset.filter
      (fun M : Finset (Finset α) ↦ (M : Set (Finset α)).PairwiseDisjoint id)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      rw [Finset.coe_empty]
      exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact ⟨M, hM, hmax.symm⟩

/-- The matching number of the empty family is `0`. -/
@[simp]
theorem setMatchingNum_empty {α : Type*} : setMatchingNum (∅ : Finset (Finset α)) = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  rw [setMatchingNum_le_iff]
  intro M hM
  rw [Finset.subset_empty.mp hM.1, Finset.card_empty]

/-- The matching number of `ℱ` is `0` if and only if `ℱ = ∅`. -/
@[simp]
theorem setMatchingNum_eq_zero_iff {α : Type*} {ℱ : Finset (Finset α)} :
    setMatchingNum ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_, ?_⟩
  · have h1 := le_setMatchingNum_of_isSetMatching (isSetMatching_singleton_iff.mpr hA)
    rw [Finset.card_singleton, h] at h1
    omega
  · rintro rfl
    exact setMatchingNum_empty

/-- Assuming `∅ ∉ ℱ`, `setMatchingNum ℱ ≤ 1` if and only if `(ℱ : Set (Finset α)).Intersecting`. -/
theorem setMatchingNum_le_one_iff_intersecting {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (h0 : ∅ ∉ ℱ) :
    setMatchingNum ℱ ≤ 1 ↔ (ℱ : Set (Finset α)).Intersecting := by
  rw [setMatchingNum_le_iff]
  refine ⟨fun h A hA B hB hdisj ↦ ?_, fun hint M hM ↦ ?_⟩
  · by_cases hAB : A = B
    · subst hAB
      rw [disjoint_self, Finset.bot_eq_empty] at hdisj
      exact h0 (hdisj ▸ hA)
    · have hM : IsSetMatching {A, B} ℱ := by
        rw [isSetMatching_iff]
        refine ⟨Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB), ?_⟩
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hX
        · rcases Finset.mem_insert.mp hY with rfl | hY
          · exact (hXY rfl).elim
          · rw [Finset.mem_singleton.mp hY]
            exact hdisj
        · obtain rfl := Finset.mem_singleton.mp hX
          rcases Finset.mem_insert.mp hY with rfl | hY
          · exact hdisj.symm
          · obtain rfl := Finset.mem_singleton.mp hY
            exact (hXY rfl).elim
      have hle := h {A, B} hM
      rw [Finset.card_pair hAB] at hle
      omega
  · by_contra hgt
    have h1 : 1 < #M := by omega
    obtain ⟨A, hAM, B, hBM, hAB⟩ := Finset.one_lt_card.mp h1
    exact hint (hM.1 hAM) (hM.1 hBM) (hM.2 hAM hBM hAB)

/-- For a `k`-uniform family `ℱ` with `1 ≤ k`, `setMatchingNum ℱ ≤ 1` is equivalent to
`(ℱ : Set (Finset α)).Intersecting`. -/
theorem setMatchingNum_le_one_iff_intersecting_of_sized {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hsz : (ℱ : Set (Finset α)).Sized k) :
    setMatchingNum ℱ ≤ 1 ↔ (ℱ : Set (Finset α)).Intersecting := by
  apply setMatchingNum_le_one_iff_intersecting
  intro h0
  have := hsz h0
  rw [Finset.card_empty] at this
  omega

/-- Monotonicity of `setMatchingNum` with respect to subset inclusion. -/
theorem setMatchingNum_mono {α : Type*} {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    setMatchingNum ℱ ≤ setMatchingNum 𝒢 := by
  rw [setMatchingNum_le_iff]
  intro M hM
  exact le_setMatchingNum_of_isSetMatching (hM.mono_right hℱ𝒢)

/-- Any family `ℱ` contains a set matching `M` of cardinality `setMatchingNum ℱ` that meets every
nonempty member of `ℱ`. -/
theorem exists_maximal_isSetMatching {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ M, IsSetMatching M ℱ ∧ #M = setMatchingNum ℱ ∧
      ∀ A ∈ ℱ, A ≠ ∅ → ∃ B ∈ M, ¬ Disjoint A B := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  refine ⟨M, hM, hcard, fun A hA hAne ↦ ?_⟩
  by_contra hdisj
  push Not at hdisj
  have hAM : A ∉ M := fun hmem ↦ by
    have := disjoint_self.mp (hdisj A hmem)
    exact hAne this
  have hM' : IsSetMatching (insert A M) ℱ := by
    rw [isSetMatching_def]
    refine ⟨Finset.insert_subset hA hM.1, ?_⟩
    rw [Finset.coe_insert]
    exact hM.2.insert fun B hB _ ↦ hdisj B hB
  have hle := le_setMatchingNum_of_isSetMatching hM'
  rw [Finset.card_insert_of_notMem hAM, hcard] at hle
  omega

/-- Equivalence invariance of `setMatchingNum` under mapping each member by an equivalence
`e : α ≃ β`. -/
theorem setMatchingNum_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    setMatchingNum (ℱ.image (Finset.map e.toEmbedding)) = setMatchingNum ℱ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [setMatchingNum_le_iff]
    intro M hM
    let N : Finset (Finset α) := M.image (Finset.map e.symm.toEmbedding)
    have hN : IsSetMatching N ℱ := by
      rw [isSetMatching_iff]
      refine ⟨?_, ?_⟩
      · intro A hA
        rw [Finset.mem_image] at hA
        obtain ⟨B, hBM, rfl⟩ := hA
        obtain ⟨A', hA'ℱ, hmap⟩ := Finset.mem_image.mp (hM.1 hBM)
        have hEq : B.map e.symm.toEmbedding = A' := by
          rw [← hmap, Finset.map_map]
          simp
        exact hEq ▸ hA'ℱ
      · intro A hA B hB hAB
        rw [Finset.mem_image] at hA hB
        obtain ⟨A', hA'M, rfl⟩ := hA
        obtain ⟨B', hB'M, rfl⟩ := hB
        have hne : A' ≠ B' := fun h ↦ hAB (congrArg (Finset.map e.symm.toEmbedding) h)
        exact (Finset.disjoint_map e.symm.toEmbedding).mpr (hM.2 hA'M hB'M hne)
    calc #M = #N := by
          rw [Finset.card_image_of_injective _ (Finset.map_injective e.symm.toEmbedding)]
      _ ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hN
  · rw [setMatchingNum_le_iff]
    intro M hM
    let N : Finset (Finset β) := M.image (Finset.map e.toEmbedding)
    have hN : IsSetMatching N (ℱ.image (Finset.map e.toEmbedding)) := by
      rw [isSetMatching_iff]
      refine ⟨Finset.image_subset_image hM.1, ?_⟩
      intro A hA B hB hAB
      rw [Finset.mem_image] at hA hB
      obtain ⟨A', hA'M, rfl⟩ := hA
      obtain ⟨B', hB'M, rfl⟩ := hB
      have hne : A' ≠ B' := fun h ↦ hAB (congrArg (Finset.map e.toEmbedding) h)
      exact (Finset.disjoint_map e.toEmbedding).mpr (hM.2 hA'M hB'M hne)
    calc #M = #N := by
          rw [Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      _ ≤ setMatchingNum (ℱ.image (Finset.map e.toEmbedding)) :=
          le_setMatchingNum_of_isSetMatching hN

end SetMatching

section ExtremalAndCanonicalFamilies

/-- Cardinality of the initial segment `{i : Fin n | i.val < m}` equals `min n m`. -/
private lemma card_filter_val_lt (n m : ℕ) :
    #(Finset.univ.filter (fun i : Fin n ↦ i.val < m)) = min n m := by
  have him : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).image Fin.val =
      Finset.range (min n m) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i, him, hx⟩ ↦ hx ▸ ⟨i.isLt, him⟩, fun ⟨hxn, hxm⟩ ↦ ⟨⟨x, hxn⟩, hxm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]

/-- The Erdős matching extremal function `m(n, k, s)`: the maximum cardinality of a `k`-uniform
family `ℱ ⊆ Finset (Fin n)` with matching number `setMatchingNum ℱ ≤ s`. -/
noncomputable def erdosMatchingExtremal (n k s : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter
    (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ ≤ s)).sup Finset.card

/-- Definitional unfolding of `erdosMatchingExtremal`. -/
theorem erdosMatchingExtremal_def (n k s : ℕ) [DecidablePred fun ℱ : Finset (Finset (Fin n)) ↦
    setMatchingNum ℱ ≤ s] :
    erdosMatchingExtremal n k s =
      (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter
        (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ ≤ s)).sup Finset.card := by
  unfold erdosMatchingExtremal
  congr

/-- Any `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` has cardinality at most
`erdosMatchingExtremal n k s`. -/
theorem card_le_erdosMatchingExtremal_fin {n k s : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ erdosMatchingExtremal n k s := by
  classical
  rw [erdosMatchingExtremal_def]
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun A hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hsz hA⟩, hm⟩

/-- Any `k`-uniform family `ℱ` on an arbitrary finite type `α` of cardinality `n` with
`setMatchingNum ℱ ≤ s` has cardinality at most `erdosMatchingExtremal n k s`. -/
theorem card_le_erdosMatchingExtremal {α : Type*} [Fintype α] {n k s : ℕ}
    (hn : Fintype.card α = n) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ erdosMatchingExtremal n k s := by
  classical
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let 𝒢 : Finset (Finset (Fin n)) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin n))).Sized k := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    rw [Finset.card_map]
    exact hsz hA
  have hm𝒢 : setMatchingNum 𝒢 ≤ s := by
    rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := by
        rw [Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
    _ ≤ erdosMatchingExtremal n k s := card_le_erdosMatchingExtremal_fin hsz𝒢 hm𝒢

/-- There exists a `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` attaining
`#ℱ = erdosMatchingExtremal n k s`. -/
theorem exists_eq_erdosMatchingExtremal (n k s : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      setMatchingNum ℱ ≤ s ∧
      #ℱ = erdosMatchingExtremal n k s := by
  classical
  have hne : (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter
      (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ ≤ s)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨ℱ, hℱ, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hℱ
  refine ⟨ℱ, fun A hA ↦ (Finset.mem_powersetCard.mp (hℱ.1 hA)).2, hℱ.2, hmax.symm⟩

/-- The extremal matching number `erdosMatchingExtremal n k s` is at most `n.choose k`. -/
theorem erdosMatchingExtremal_le_choose (n k s : ℕ) :
    erdosMatchingExtremal n k s ≤ n.choose k := by
  obtain ⟨ℱ, hsz, _, hcard⟩ := exists_eq_erdosMatchingExtremal n k s
  rw [← hcard]
  have hsub : ℱ ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := fun A hA ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hsz hA⟩
  calc #ℱ ≤ #((Finset.univ : Finset (Fin n)).powersetCard k) := Finset.card_le_card hsub
    _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of `erdosMatchingExtremal n k s` in `s`. -/
theorem erdosMatchingExtremal_mono_right {n k s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    erdosMatchingExtremal n k s₁ ≤ erdosMatchingExtremal n k s₂ := by
  obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k s₁
  rw [← hcard]
  exact card_le_erdosMatchingExtremal_fin hsz (hm.trans hs)

/-- The canonical `k`-uniform star/hitting family on `Fin n` with hitting set `{0, ..., s - 1}`:
all `k`-subsets of `Fin n` intersecting `{i : Fin n | i.val < s}`. -/
def finMatchingStar (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun F ↦ ∃ i : Fin n, i.val < s ∧ i ∈ F)

/-- Definitional unfolding of `finMatchingStar`. -/
theorem finMatchingStar_def (n k s : ℕ) :
    finMatchingStar n k s =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun F ↦ ∃ i : Fin n, i.val < s ∧ i ∈ F) := rfl

/-- Membership characterization for `finMatchingStar n k s`. -/
@[simp, grind =]
theorem mem_finMatchingStar {n k s : ℕ} {F : Finset (Fin n)} :
    F ∈ finMatchingStar n k s ↔ #F = k ∧ ∃ i : Fin n, i.val < s ∧ i ∈ F := by
  simp [finMatchingStar_def]

/-- Every member of `finMatchingStar n k s` has cardinality `k`. -/
theorem sized_finMatchingStar (n k s : ℕ) :
    (finMatchingStar n k s : Set (Finset (Fin n))).Sized k :=
  fun _F hF ↦ (mem_finMatchingStar.mp hF).1

/-- The matching number of `finMatchingStar n k s` is at most `s`. -/
theorem setMatchingNum_finMatchingStar_le (n k s : ℕ) :
    setMatchingNum (finMatchingStar n k s) ≤ s := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < s)
  have hS_le : #S ≤ s := by
    have hsub : S.image Fin.val ⊆ Finset.range s := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hiS, rfl⟩ := hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hiS).2
    calc #S = #(S.image Fin.val) := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ #(Finset.range s) := Finset.card_le_card hsub
      _ = s := Finset.card_range s
  have hle_sum : #M ≤ ∑ F ∈ M, #(F ∩ S) := by
    calc #M = ∑ _F ∈ M, 1 := by simp
      _ ≤ ∑ F ∈ M, #(F ∩ S) := by
          refine Finset.sum_le_sum fun F hFM ↦ ?_
          obtain ⟨_, i, his, hiF⟩ := mem_finMatchingStar.mp (hM.1 hFM)
          exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiF,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, his⟩⟩⟩
  have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun F ↦ F ∩ S) :=
    fun F hF G hG hFG ↦ (hM.2 hF hG hFG).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_eq : ∑ F ∈ M, #(F ∩ S) = #(M.biUnion (fun F ↦ F ∩ S)) :=
    (Finset.card_biUnion hdisj).symm
  have hsub_S : M.biUnion (fun F ↦ F ∩ S) ⊆ S := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨F, _, hiFS⟩ := hi
    exact (Finset.mem_inter.mp hiFS).2
  calc #M ≤ ∑ F ∈ M, #(F ∩ S) := hle_sum
    _ = #(M.biUnion (fun F ↦ F ∩ S)) := hsum_eq
    _ ≤ #S := Finset.card_le_card hsub_S
    _ ≤ s := hS_le

/-- Exact cardinality of `finMatchingStar n k s`: `n.choose k - (n - s).choose k`. -/
theorem card_finMatchingStar (n k s : ℕ) :
    #(finMatchingStar n k s) = n.choose k - (n - s).choose k := by
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let comp : Finset (Finset (Fin n)) := U.filter (fun F ↦ ∀ i ∈ F, s ≤ i.val)
  have hdisj : Disjoint (finMatchingStar n k s) comp := by
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    obtain ⟨_, i, his, hiF⟩ := mem_finMatchingStar.mp hF1
    have hle := (Finset.mem_filter.mp hF2).2 i hiF
    omega
  have hunion : finMatchingStar n k s ∪ comp = U := by
    ext F
    simp only [Finset.mem_union, finMatchingStar_def, Finset.mem_filter, comp, U]
    constructor
    · rintro (⟨hFU, _⟩ | ⟨hFU, _⟩) <;> exact hFU
    · intro hFU
      by_cases h : ∃ i : Fin n, i.val < s ∧ i ∈ F
      · exact Or.inl ⟨hFU, h⟩
      · refine Or.inr ⟨hFU, fun i hiF ↦ ?_⟩
        push Not at h
        by_contra hlt
        exact h i (by omega) hiF
  have hU : #U = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcomp : #comp = (n - s).choose k := by
    let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val)
    have hcomp_eq : comp = T.powersetCard k := by
      ext F
      simp only [comp, U, T, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_univ, true_and]
      tauto
    have hT : #T = n - s := by
      have hcard_lt := card_filter_val_lt n s
      have hdisjT : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.val < s)) T := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        omega
      have hunionT : Finset.univ.filter (fun i : Fin n ↦ i.val < s) ∪ T = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T, iff_true]
        exact lt_or_ge i.val s
      have hsum := Finset.card_union_of_disjoint hdisjT
      rw [hunionT, Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum
      omega
    rw [hcomp_eq, Finset.card_powersetCard, hT]
  have hle_choose : (n - s).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n s)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hU, hcomp] at hsum
  omega

/-- Lower bound from the star/hitting family:
`n.choose k - (n - s).choose k ≤ erdosMatchingExtremal n k s`. -/
theorem choose_sub_choose_le_erdosMatchingExtremal (n k s : ℕ) :
    n.choose k - (n - s).choose k ≤ erdosMatchingExtremal n k s := by
  rw [← card_finMatchingStar n k s]
  exact card_le_erdosMatchingExtremal_fin (sized_finMatchingStar n k s)
    (setMatchingNum_finMatchingStar_le n k s)

/-- The canonical `k`-uniform clique family on `Fin n`: all `k`-subsets contained in the initial
segment `{i : Fin n | i.val < k * (s + 1) - 1}`. -/
def finMatchingClique (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter
    (fun F ↦ ∀ i ∈ F, i.val < k * (s + 1) - 1)

/-- Definitional unfolding of `finMatchingClique`. -/
theorem finMatchingClique_def (n k s : ℕ) :
    finMatchingClique n k s =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun F ↦ ∀ i ∈ F, i.val < k * (s + 1) - 1) := rfl

/-- Membership characterization for `finMatchingClique n k s`. -/
@[simp, grind =]
theorem mem_finMatchingClique {n k s : ℕ} {F : Finset (Fin n)} :
    F ∈ finMatchingClique n k s ↔ #F = k ∧ ∀ i ∈ F, i.val < k * (s + 1) - 1 := by
  simp [finMatchingClique_def]

/-- Every member of `finMatchingClique n k s` has cardinality `k`. -/
theorem sized_finMatchingClique (n k s : ℕ) :
    (finMatchingClique n k s : Set (Finset (Fin n))).Sized k :=
  fun _F hF ↦ (mem_finMatchingClique.mp hF).1

/-- For `1 ≤ k`, the matching number of `finMatchingClique n k s` is at most `s`. -/
theorem setMatchingNum_finMatchingClique_le (n k s : ℕ) (hk : 1 ≤ k) :
    setMatchingNum (finMatchingClique n k s) ≤ s := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1)
  have hsub : M.biUnion id ⊆ T := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨F, hFM, hiF⟩ := hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (mem_finMatchingClique.mp (hM.1 hFM)).2 i hiF⟩
  have hcard_union : #(M.biUnion id) = #M * k := by
    rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
    calc ∑ A ∈ M, #A = ∑ _A ∈ M, k :=
          Finset.sum_congr rfl fun A hA ↦ (mem_finMatchingClique.mp (hM.1 hA)).1
      _ = #M * k := by simp
  have hT : #T ≤ k * (s + 1) - 1 := by
    rw [show T = Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1) from rfl,
      card_filter_val_lt]
    exact min_le_right _ _
  have hle : #M * k ≤ k * (s + 1) - 1 := by
    calc #M * k = #(M.biUnion id) := hcard_union.symm
      _ ≤ #T := Finset.card_le_card hsub
      _ ≤ k * (s + 1) - 1 := hT
  have hpos : 1 ≤ k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
  by_contra hgt
  have hs1 : s + 1 ≤ #M := by omega
  have hmul : k * (s + 1) ≤ #M * k := by
    calc k * (s + 1) = (s + 1) * k := Nat.mul_comm _ _
      _ ≤ #M * k := Nat.mul_le_mul_right k hs1
  omega

/-- Whenever `k * (s + 1) - 1 ≤ n`, the clique family `finMatchingClique n k s` has cardinality
`(k * (s + 1) - 1).choose k`. -/
theorem card_finMatchingClique (n k s : ℕ) (h : k * (s + 1) - 1 ≤ n) :
    #(finMatchingClique n k s) = (k * (s + 1) - 1).choose k := by
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1)
  have hcl : finMatchingClique n k s = T.powersetCard k := by
    ext F
    simp only [finMatchingClique_def, T, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_univ, true_and]
    tauto
  have hT : #T = k * (s + 1) - 1 := by
    rw [show T = Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1) from rfl,
      card_filter_val_lt, min_eq_right h]
  rw [hcl, Finset.card_powersetCard, hT]

/-- Lower bound from the clique family: whenever `1 ≤ k` and `k * (s + 1) - 1 ≤ n`,
`(k * (s + 1) - 1).choose k ≤ erdosMatchingExtremal n k s`. -/
theorem choose_clique_le_erdosMatchingExtremal {n k s : ℕ} (hk : 1 ≤ k)
    (h : k * (s + 1) - 1 ≤ n) :
    (k * (s + 1) - 1).choose k ≤ erdosMatchingExtremal n k s := by
  rw [← card_finMatchingClique n k s h]
  exact card_le_erdosMatchingExtremal_fin (sized_finMatchingClique n k s)
    (setMatchingNum_finMatchingClique_le n k s hk)

/-- Combined lower bound for the Erdős matching extremal function: whenever `1 ≤ k` and
`k * (s + 1) ≤ n`, `max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) ≤
erdosMatchingExtremal n k s`. -/
theorem max_choose_le_erdosMatchingExtremal {n k s : ℕ} (hk : 1 ≤ k)
    (hn : k * (s + 1) ≤ n) :
    max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) ≤
      erdosMatchingExtremal n k s :=
  max_le (choose_sub_choose_le_erdosMatchingExtremal n k s)
    (choose_clique_le_erdosMatchingExtremal hk (Nat.sub_le _ 1 |>.trans hn))

end ExtremalAndCanonicalFamilies

section Conjecture

/-- The pointwise Erdős Matching Conjecture at `(n, k, s)`:
`erdosMatchingExtremal n k s = max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)`. -/
def ErdosMatchingConjectureAt (n k s : ℕ) : Prop :=
  erdosMatchingExtremal n k s =
    max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)

/-- Definitional unfolding of `ErdosMatchingConjectureAt`. -/
theorem erdosMatchingConjectureAt_def (n k s : ℕ) :
    ErdosMatchingConjectureAt n k s ↔
      erdosMatchingExtremal n k s =
        max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) := Iff.rfl

/-- Characterization of `ErdosMatchingConjectureAt n k s` when `1 ≤ k` and `k * (s + 1) ≤ n` as
the upper bound matching the canonical lower bound. -/
theorem erdosMatchingConjectureAt_iff {n k s : ℕ} (hk : 1 ≤ k) (hn : k * (s + 1) ≤ n) :
    ErdosMatchingConjectureAt n k s ↔
      erdosMatchingExtremal n k s ≤
        max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (max_choose_le_erdosMatchingExtremal hk hn)⟩

/-- The **Erdős Matching Conjecture** (1965): for all `1 ≤ k`, `1 ≤ s`, and `k * (s + 1) ≤ n`,
the maximum cardinality of a `k`-uniform family on `n` elements with no `s + 1` pairwise disjoint
sets equals `max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)`. -/
def ErdosMatchingConjecture : Prop :=
  ∀ ⦃n k s : ℕ⦄, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → ErdosMatchingConjectureAt n k s

/-- Definitional unfolding of `ErdosMatchingConjecture`. -/
theorem erdosMatchingConjecture_def :
    ErdosMatchingConjecture ↔
      ∀ ⦃n k s : ℕ⦄, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → ErdosMatchingConjectureAt n k s :=
  Iff.rfl

/-- Characterization of `ErdosMatchingConjecture` as the universal upper bound across all
`1 ≤ k`, `1 ≤ s`, and `k * (s + 1) ≤ n`. -/
theorem erdosMatchingConjecture_iff :
    ErdosMatchingConjecture ↔
      ∀ ⦃n k s : ℕ⦄, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
        erdosMatchingExtremal n k s ≤
          max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) := by
  refine ⟨fun h n k s hk hs hn ↦ (erdosMatchingConjectureAt_iff hk hn).mp (h hk hs hn), ?_⟩
  intro h n k s hk hs hn
  exact (erdosMatchingConjectureAt_iff hk hn).mpr (h hk hs hn)

end Conjecture

section BoundaryEvaluations

/-- When `n < k * (s + 1)`, every `k`-uniform family on `Fin n` automatically has matching number
at most `s`, so `erdosMatchingExtremal n k s = n.choose k`. -/
theorem erdosMatchingExtremal_eq_choose_of_lt_mul_succ {n k s : ℕ} (hn : n < k * (s + 1)) :
    erdosMatchingExtremal n k s = n.choose k := by
  refine le_antisymm (erdosMatchingExtremal_le_choose n k s) ?_
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hm : setMatchingNum U ≤ s := by
    rw [setMatchingNum_le_iff]
    intro M hM
    have hcard_union : #(M.biUnion id) = #M * k := by
      rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
      calc ∑ A ∈ M, #A = ∑ _A ∈ M, k :=
            Finset.sum_congr rfl fun A hA ↦ (Finset.mem_powersetCard.mp (hM.1 hA)).2
        _ = #M * k := by simp
    have hle : #M * k ≤ n := by
      calc #M * k = #(M.biUnion id) := hcard_union.symm
        _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    by_contra hgt
    have hs1 : s + 1 ≤ #M := by omega
    have hmul : k * (s + 1) ≤ #M * k := by
      calc k * (s + 1) = (s + 1) * k := Nat.mul_comm _ _
        _ ≤ #M * k := Nat.mul_le_mul_right k hs1
    omega
  have hU := card_le_erdosMatchingExtremal_fin (Set.sized_powersetCard Finset.univ k) hm
  simpa [U] using hU

/-- At `s = 0`, no nonempty family has matching number `0`, so `erdosMatchingExtremal n k 0 = 0`. -/
@[simp]
theorem erdosMatchingExtremal_zero_right (n k : ℕ) :
    erdosMatchingExtremal n k 0 = 0 := by
  obtain ⟨ℱ, _, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k 0
  rw [← hcard]
  have h0 : setMatchingNum ℱ = 0 := Nat.le_zero.mp hm
  rw [setMatchingNum_eq_zero_iff] at h0
  rw [h0, Finset.card_empty]

/-- At `k = 0` and `1 ≤ s`, `{∅}` is the unique nonempty `0`-uniform family, giving
`erdosMatchingExtremal n 0 s = 1`. -/
theorem erdosMatchingExtremal_zero_left (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    erdosMatchingExtremal n 0 s = 1 := by
  refine le_antisymm ?_ ?_
  · calc erdosMatchingExtremal n 0 s ≤ n.choose 0 := erdosMatchingExtremal_le_choose n 0 s
      _ = 1 := Nat.choose_zero_right n
  · let ℱ : Finset (Finset (Fin n)) := {∅}
    have hsz : (ℱ : Set (Finset (Fin n))).Sized 0 := by
      intro A hA
      rw [Finset.mem_coe, Finset.mem_singleton] at hA
      rw [hA, Finset.card_empty]
    have hm : setMatchingNum ℱ ≤ s := by
      rw [setMatchingNum_le_iff]
      intro M hM
      calc #M ≤ #ℱ := Finset.card_le_card hM.1
        _ = 1 := Finset.card_singleton _
        _ ≤ s := hs
    simpa [ℱ] using card_le_erdosMatchingExtremal_fin hsz hm

/-- At `k = 1`, singletons are pairwise disjoint whenever distinct, so
`erdosMatchingExtremal n 1 s = min n s`. -/
theorem erdosMatchingExtremal_one_left (n s : ℕ) :
    erdosMatchingExtremal n 1 s = min n s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n 1 s
    rw [← hcard]
    refine le_min ?_ ?_
    · calc #ℱ = erdosMatchingExtremal n 1 s := hcard
        _ ≤ n.choose 1 := erdosMatchingExtremal_le_choose n 1 s
        _ = n := Nat.choose_one_right n
    · have hM : IsSetMatching ℱ ℱ := by
        rw [isSetMatching_iff]
        refine ⟨Subset.rfl, fun A hA B hB hne ↦ ?_⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hsz hA)
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hsz hB)
        rw [Finset.disjoint_singleton]
        intro hab
        exact hne (by rw [hab])
      exact (le_setMatchingNum_of_isSetMatching hM).trans hm
  · let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < min n s)
    let ℱ : Finset (Finset (Fin n)) := T.image singleton
    have hsz : (ℱ : Set (Finset (Fin n))).Sized 1 := by
      intro A hA
      rw [Finset.mem_coe, Finset.mem_image] at hA
      obtain ⟨i, _, rfl⟩ := hA
      exact Finset.card_singleton i
    have hT : #T = min n s := by
      rw [show T = Finset.univ.filter (fun i : Fin n ↦ i.val < min n s) from rfl,
        card_filter_val_lt, min_eq_right (min_le_left n s)]
    have hℱ : #ℱ = min n s := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, hT]
    have hm : setMatchingNum ℱ ≤ s := by
      rw [setMatchingNum_le_iff]
      intro M hM
      calc #M ≤ #ℱ := Finset.card_le_card hM.1
        _ = min n s := hℱ
        _ ≤ s := min_le_right n s
    rw [← hℱ]
    exact card_le_erdosMatchingExtremal_fin hsz hm

/-- At `s = 1` with `1 ≤ k` and `2 * k ≤ n`, Erdős–Ko–Rado evaluates the extremal matching number:
`erdosMatchingExtremal n k 1 = (n - 1).choose (k - 1)` (equivalently
`n.choose k - (n - 1).choose k`). -/
theorem erdosMatchingExtremal_one_right {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    erdosMatchingExtremal n k 1 = (n - 1).choose (k - 1) := by
  have hpascal : n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
    have hn : 1 ≤ n := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ', Nat.add_sub_cancel_right]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k 1
    rw [← hcard]
    have hint : (ℱ : Set (Finset (Fin n))).Intersecting :=
      (setMatchingNum_le_one_iff_intersecting_of_sized hk hsz).mp hm
    have hekr := PaperLib.Finset.card_le_choose_pred_of_sized_intersecting hk
      (by simpa [Fintype.card_fin] using h2k) hsz hint
    simpa [Fintype.card_fin] using hekr
  · rw [← hpascal]
    exact choose_sub_choose_le_erdosMatchingExtremal n k 1

/-- Boundary sharpness for `k * (s + 1) ≤ n`: at `(n, k, s) = (2, 2, 1)`,
`erdosMatchingExtremal 2 2 1 = 1 ≠ 3`. -/
theorem not_erdosMatchingConjectureAt_two_two_one :
    ¬ ErdosMatchingConjectureAt 2 2 1 := by
  rw [erdosMatchingConjectureAt_def, erdosMatchingExtremal_eq_choose_of_lt_mul_succ (by decide)]
  decide

/-- Boundary sharpness for `1 ≤ k` and `1 ≤ s`: at `(n, k, s) = (0, 0, 0)`,
`erdosMatchingExtremal 0 0 0 = 0 ≠ 1`. -/
theorem not_erdosMatchingConjectureAt_zero_zero_zero :
    ¬ ErdosMatchingConjectureAt 0 0 0 := by
  rw [erdosMatchingConjectureAt_def, erdosMatchingExtremal_zero_right]
  decide

end BoundaryEvaluations

section BollobasDaykinErdos

/-- Binomial difference telescoping: for `m ≤ n` and `1 ≤ k`,
`n.choose k - (n - m).choose k = ∑ i ∈ Finset.range m, (n - 1 - i).choose (k - 1)`. -/
private lemma choose_sub_choose_eq_sum_range (n k m : ℕ) (hk : 1 ≤ k) (hm : m ≤ n) :
    n.choose k - (n - m).choose k = ∑ i ∈ Finset.range m, (n - 1 - i).choose (k - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmn : m ≤ n := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ, ← ih hmn]
    have hstep : (n - m).choose k = (n - (m + 1)).choose k + (n - 1 - m).choose (k - 1) := by
      have hpos : 1 ≤ n - m := by omega
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hpos
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hu1 : n - (m + 1) = u := by omega
      have hu2 : n - 1 - m = u := by omega
      rw [hu, hu1, hu2, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.add_comm]
    have hle : (n - m).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n m)
    omega

/-- Binomial upper ratio: for `b ≤ a`, `(b + 1 - r) ^ r * a.choose r ≤ a ^ r * b.choose r`. -/
private lemma pow_mul_choose_le_pow_mul_choose :
    ∀ (r b a : ℕ), b ≤ a → (b + 1 - r) ^ r * a.choose r ≤ a ^ r * b.choose r
  | 0, _, _, _ => by simp
  | r + 1, 0, _, _ => by simp
  | r + 1, b' + 1, 0, hba => by omega
  | r + 1, b' + 1, a' + 1, hba => by
    rcases lt_or_ge b' r with hbr | hrb
    · have h0 : b' + 1 + 1 - (r + 1) = 0 := by omega
      simp [h0]
    · have hb'a' : b' ≤ a' := by omega
      have ih := pow_mul_choose_le_pow_mul_choose r b' a' hb'a'
      have hbase : b' + 1 + 1 - (r + 1) = b' - r + 1 := by omega
      have hbase' : b' + 1 - r = b' - r + 1 := by omega
      rw [hbase]
      rw [hbase'] at ih
      have habs_a := Nat.add_one_mul_choose_eq a' r
      have habs_b := Nat.add_one_mul_choose_eq b' r
      have hstep1 : (b' - r + 1) ^ (r + 1) * ((a' + 1).choose (r + 1) * (r + 1)) =
          (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) := by
        rw [pow_succ, ← habs_a]
        ring
      have hmul1 : (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) ≤
          (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r) :=
        Nat.mul_le_mul_left _ ih
      have hcoef : (b' - r + 1) * a' ^ r ≤ (a' + 1) ^ r * (b' + 1) := by
        calc (b' - r + 1) * a' ^ r ≤ (b' + 1) * a' ^ r :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ (b' + 1) * (a' + 1) ^ r :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a') r)
          _ = (a' + 1) ^ r * (b' + 1) := Nat.mul_comm _ _
      have hmul2 : (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r) ≤
          (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := by
        calc (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r)
            = (a' + 1) * ((b' - r + 1) * a' ^ r) * b'.choose r := by ring
          _ ≤ (a' + 1) * ((a' + 1) ^ r * (b' + 1)) * b'.choose r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoef)
          _ = (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := by
              rw [pow_succ']
              ring
      have hall : ((b' - r + 1) ^ (r + 1) * (a' + 1).choose (r + 1)) * (r + 1) ≤
          ((a' + 1) ^ (r + 1) * (b' + 1).choose (r + 1)) * (r + 1) := by
        calc ((b' - r + 1) ^ (r + 1) * (a' + 1).choose (r + 1)) * (r + 1)
            = (b' - r + 1) ^ (r + 1) * ((a' + 1).choose (r + 1) * (r + 1)) :=
              Nat.mul_assoc _ _ _
          _ = (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) := hstep1
          _ ≤ (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := hmul1.trans hmul2
          _ = (a' + 1) ^ (r + 1) * ((b' + 1).choose (r + 1) * (r + 1)) := by rw [habs_b]
          _ = ((a' + 1) ^ (r + 1) * (b' + 1).choose (r + 1)) * (r + 1) :=
              (Nat.mul_assoc _ _ _).symm
      exact Nat.le_of_mul_le_mul_right hall (Nat.succ_pos r)

/-- Key binomial threshold comparison for Bollobás–Daykin–Erdős: whenever `2 ≤ k`, `2 ≤ s`, and
`2 * k ^ 3 * s ≤ n`, `k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤ n.choose k - (n - s).choose k`. -/
private lemma sq_mul_sq_mul_choose_sub_two_le {n k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hn : 2 * k ^ 3 * s ≤ n) :
    k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤ n.choose k - (n - s).choose k := by
  have hk3 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  have hn16 : 16 * s ≤ n := by
    calc 16 * s ≤ (2 * k ^ 3) * s := Nat.mul_le_mul_right s (by omega)
      _ = 2 * k ^ 3 * s := rfl
      _ ≤ n := hn
  have hsn : s ≤ n := by omega
  have hsum_ge : s * (n - s).choose (k - 1) ≤ n.choose k - (n - s).choose k := by
    rw [choose_sub_choose_eq_sum_range n k s (by omega) hsn]
    calc s * (n - s).choose (k - 1)
        = ∑ _i ∈ Finset.range s, (n - s).choose (k - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range s, (n - 1 - i).choose (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ Nat.choose_le_choose (k - 1) ?_
          have his : i < s := Finset.mem_range.mp hi
          omega
  suffices hmain : k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤
      s * (n - s).choose (k - 1) from hmain.trans hsum_ge
  have hk_le : k * s ≤ k ^ 3 * s :=
    Nat.mul_le_mul_right s (Nat.le_self_pow (by decide) k)
  have hs_le : s ≤ k ^ 3 * s := by
    calc s = 1 * s := (Nat.one_mul s).symm
      _ ≤ k ^ 3 * s := Nat.mul_le_mul_right s (by omega)
  have hk_le1 : k ≤ k * s := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * s := Nat.mul_le_mul_left k (by omega)
  have hks_le_n : k + s ≤ n := by
    calc k + s ≤ k * s + s := Nat.add_le_add_right hk_le1 s
      _ ≤ k ^ 3 * s + k ^ 3 * s := Nat.add_le_add hk_le hs_le
      _ = 2 * k ^ 3 * s := by ring
      _ ≤ n := hn
  have habs_ns : (n - s - (k - 2)) * (n - s).choose (k - 2) =
      (k - 1) * (n - s).choose (k - 1) := by
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    have h1 : k'' + 2 - 2 = k'' := by omega
    have h2 : k'' + 2 - 1 = k'' + 1 := by omega
    rw [h1, h2]
    have hp := Nat.choose_succ_right_eq (n - s) k''
    calc (n - s - k'') * (n - s).choose k''
        = (n - s).choose k'' * (n - s - k'') := Nat.mul_comm _ _
      _ = (n - s).choose (k'' + 1) * (k'' + 1) := hp.symm
      _ = (k'' + 1) * (n - s).choose (k'' + 1) := Nat.mul_comm _ _
  have hba : n - s ≤ n - 2 := by omega
  have hpow_cmp := pow_mul_choose_le_pow_mul_choose (k - 2) (n - s) (n - 2) hba
  have hbernoulli : ∀ (r m u : ℕ), u ≤ m →
      m ^ r ≤ u ^ r + r * (m - u) * m ^ (r - 1) := by
    intro r m u hum
    induction r with
    | zero => simp
    | succ r ih =>
      rcases r with _ | r
      · simp [Nat.add_sub_of_le hum]
      · have h2 : u ^ (r + 2) = u * u ^ (r + 1) := pow_succ' u (r + 1)
        calc m ^ (r + 2)
            = u * m ^ (r + 1) + (m - u) * m ^ (r + 1) := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hum, pow_succ']
          _ ≤ u * (u ^ (r + 1) + (r + 1) * (m - u) * m ^ r) + (m - u) * m ^ (r + 1) := by
              gcongr
              simpa using ih
          _ = u ^ (r + 2) + (r + 1) * (m - u) * (u * m ^ r) + (m - u) * m ^ (r + 1) := by
              rw [h2]
              ring
          _ ≤ u ^ (r + 2) + (r + 1) * (m - u) * (m * m ^ r) + (m - u) * m ^ (r + 1) := by
              gcongr
          _ = u ^ (r + 2) + (r + 2) * (m - u) * m ^ (r + 1) := by
              rw [← pow_succ']
              ring
  have hchoose2 : (n - 2).choose (k - 2) ≤ 2 * (n - s).choose (k - 2) := by
    rcases eq_or_lt_of_le hk with rfl | hk3'
    · simp
    · set u := n - s + 1 - (k - 2)
      have hu_def : u = n - s + 1 - (k - 2) := rfl
      have hum : u ≤ n - 2 := by rw [hu_def]; omega
      have hdiff : n - 2 - u = s + k - 5 := by rw [hu_def]; omega
      have hsmall : 2 * ((k - 2) * (n - 2 - u)) ≤ n - 2 := by
        rw [hdiff]
        obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 3 := ⟨k - 3, by omega⟩
        obtain ⟨s'', rfl⟩ : ∃ s'', s = s'' + 2 := ⟨s - 2, by omega⟩
        have h1 : k'' + 3 - 2 = k'' + 1 := by omega
        have h2 : s'' + 2 + (k'' + 3) - 5 = s'' + k'' := by omega
        rw [h1, h2]
        have hid : 2 * (k'' + 3) ^ 3 * (s'' + 2) =
            2 * ((k'' + 1) * (s'' + k'')) + 2 +
              (2 * k'' ^ 3 * s'' + 4 * k'' ^ 3 + 18 * k'' ^ 2 * s'' + 34 * k'' ^ 2 +
                52 * k'' * s'' + 106 * k'' + 52 * s'' + 106) := by ring
        omega
      have hr1 : 1 ≤ k - 2 := by omega
      have hb := hbernoulli (k - 2) (n - 2) u hum
      have hterm : 2 * ((k - 2) * (n - 2 - u) * (n - 2) ^ (k - 2 - 1)) ≤ (n - 2) ^ (k - 2) := by
        calc 2 * ((k - 2) * (n - 2 - u) * (n - 2) ^ (k - 2 - 1))
            = (2 * ((k - 2) * (n - 2 - u))) * (n - 2) ^ (k - 2 - 1) := by ring
          _ ≤ (n - 2) * (n - 2) ^ (k - 2 - 1) := Nat.mul_le_mul_right _ hsmall
          _ = (n - 2) ^ (k - 2) := by conv_rhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      have hpow2 : (n - 2) ^ (k - 2) ≤ 2 * u ^ (k - 2) := by omega
      have hu_pos : 0 < u ^ (k - 2) := Nat.pow_pos (by rw [hu_def]; omega)
      refine Nat.le_of_mul_le_mul_left ?_ hu_pos
      calc u ^ (k - 2) * (n - 2).choose (k - 2)
          ≤ (n - 2) ^ (k - 2) * (n - s).choose (k - 2) := hpow_cmp
        _ ≤ (2 * u ^ (k - 2)) * (n - s).choose (k - 2) := Nat.mul_le_mul_right _ hpow2
        _ = u ^ (k - 2) * (2 * (n - s).choose (k - 2)) := by ring
  have hcoef : 2 * k ^ 2 * s ^ 2 * (k - 1) ≤ s * (n - s - (k - 2)) := by
    have hstep : 2 * k ^ 2 * s * (k - 1) + s + (k - 2) ≤ 2 * k ^ 3 * s := by
      obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
      obtain ⟨s2, rfl⟩ : ∃ s2, s = s2 + 2 := ⟨s - 2, by omega⟩
      have h1 : k2 + 2 - 1 = k2 + 1 := by omega
      have h2 : k2 + 2 - 2 = k2 := by omega
      rw [h1, h2]
      have hid : 2 * (k2 + 2) ^ 3 * (s2 + 2) =
          (2 * (k2 + 2) ^ 2 * (s2 + 2) * (k2 + 1) + (s2 + 2) + k2) +
            (2 * k2 ^ 2 * s2 + 4 * k2 ^ 2 + 8 * k2 * s2 + 15 * k2 + 7 * s2 + 14) := by ring
      omega
    have hle1 : 2 * k ^ 2 * s * (k - 1) ≤ n - s - (k - 2) := by omega
    calc 2 * k ^ 2 * s ^ 2 * (k - 1)
        = s * (2 * k ^ 2 * s * (k - 1)) := by ring
      _ ≤ s * (n - s - (k - 2)) := Nat.mul_le_mul_left s hle1
  have hmul_all : (k - 1) * (k ^ 2 * s ^ 2 * (n - 2).choose (k - 2)) ≤
      (k - 1) * (s * (n - s).choose (k - 1)) := by
    calc (k - 1) * (k ^ 2 * s ^ 2 * (n - 2).choose (k - 2))
        ≤ (k - 1) * (k ^ 2 * s ^ 2 * (2 * (n - s).choose (k - 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose2)
      _ = (2 * k ^ 2 * s ^ 2 * (k - 1)) * (n - s).choose (k - 2) := by ring
      _ ≤ (s * (n - s - (k - 2))) * (n - s).choose (k - 2) :=
          Nat.mul_le_mul_right _ hcoef
      _ = s * ((n - s - (k - 2)) * (n - s).choose (k - 2)) := by ring
      _ = s * ((k - 1) * (n - s).choose (k - 1)) := by rw [habs_ns]
      _ = (k - 1) * (s * (n - s).choose (k - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_all (by omega)

/-- Counting `k`-subsets of `Fin n` containing a vertex `x` and meeting a set `U` disjoint from
`{x}`: at most `#U * (n - 2).choose (k - 2)`. -/
private lemma card_filter_mem_and_not_disjoint_le {n k : ℕ} (x : Fin n)
    (U : Finset (Fin n)) (hxU : x ∉ U) {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized k)
    (hx : ∀ F ∈ 𝒢, x ∈ F) (hU : ∀ F ∈ 𝒢, ¬ Disjoint F U) :
    #𝒢 ≤ #U * (n - 2).choose (k - 2) := by
  have hsub : 𝒢 ⊆ U.biUnion (fun y ↦
      ((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
        (fun Q ↦ insert x (insert y Q))) := by
    intro F hF
    obtain ⟨y, hyF, hyU⟩ := Finset.not_disjoint_iff.mp (hU F hF)
    have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
    have hpair : ({x, y} : Finset (Fin n)) ⊆ F :=
      Finset.insert_subset (hx F hF) (Finset.singleton_subset_iff.mpr hyF)
    rw [Finset.mem_biUnion]
    refine ⟨y, hyU, ?_⟩
    rw [Finset.mem_image]
    refine ⟨F \ {x, y}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩, ?_⟩
      rw [Finset.card_sdiff_of_subset hpair, hsz hF, Finset.card_pair hxy]
    · ext z
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | ⟨hz, _⟩) <;> [exact hx F hF; exact hyF; exact hz],
        fun hz ↦ by
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzy : z = y
            · exact Or.inr (Or.inl hzy)
            · exact Or.inr (Or.inr ⟨hz, by simp [hzx, hzy]⟩)⟩
  calc #𝒢 ≤ #(U.biUnion (fun y ↦
        ((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
          (fun Q ↦ insert x (insert y Q)))) := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ U, #(((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
          (fun Q ↦ insert x (insert y Q))) := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ U, (n - 2).choose (k - 2) := by
        refine Finset.sum_le_sum fun y hyU ↦ ?_
        have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
        calc #(((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
              (fun Q ↦ insert x (insert y Q)))
            ≤ #((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)) :=
              Finset.card_image_le
          _ = (#(Finset.univ \ ({x, y} : Finset (Fin n)))).choose (k - 2) :=
              Finset.card_powersetCard _ _
          _ = (n - 2).choose (k - 2) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_pair hxy]
    _ = #U * (n - 2).choose (k - 2) := by simp

/-- Auxiliary `Fin n` formulation of the Bollobás–Daykin–Erdős upper bound, proved by induction
on `s` across all ambient sizes `n`. -/
private theorem card_le_choose_sub_choose_fin {k : ℕ} (hk : 1 ≤ k) :
    ∀ {s n : ℕ}, 2 * k ^ 3 * s ≤ n → ∀ {ℱ : Finset (Finset (Fin n))},
      (ℱ : Set (Finset (Fin n))).Sized k → setMatchingNum ℱ ≤ s →
      #ℱ ≤ n.choose k - (n - s).choose k
  | 0, n, _, ℱ, _, hm => by
    have h0 : ℱ = ∅ := setMatchingNum_eq_zero_iff.mp (Nat.le_zero.mp hm)
    simp [h0]
  | s' + 1, n, hn, ℱ, hsz, hm => by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hle := card_le_erdosMatchingExtremal_fin hsz hm
      have hsn : s' + 1 ≤ n := by omega
      rw [erdosMatchingExtremal_one_left, min_eq_right hsn] at hle
      rw [Nat.choose_one_right, Nat.choose_one_right]
      omega
    · rcases Nat.eq_zero_or_pos s' with rfl | hs'
      · have h2k : 2 * k ≤ n := by
          have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
          omega
        have hle := card_le_erdosMatchingExtremal_fin hsz hm
        rw [erdosMatchingExtremal_one_right (by omega) h2k] at hle
        have hpascal : n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ']
          omega
        rwa [hpascal]
      · set s := s' + 1
        have hs_def : s = s' + 1 := rfl
        have hs2 : 2 ≤ s := by omega
        have hk3 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk2 3
        have hn16 : 16 * s ≤ n := by
          calc 16 * s ≤ (2 * k ^ 3) * s := Nat.mul_le_mul_right s (by omega)
            _ = 2 * k ^ 3 * s := rfl
            _ ≤ n := hn
        have hn_pos : 1 ≤ n := by omega
        by_cases hm' : setMatchingNum ℱ ≤ s'
        · have hn' : 2 * k ^ 3 * s' ≤ n := by
            calc 2 * k ^ 3 * s' ≤ 2 * k ^ 3 * (s' + 1) :=
                  Nat.mul_le_mul_left _ (Nat.le_succ s')
              _ ≤ n := hn
          have hle' := card_le_choose_sub_choose_fin hk hn' hsz hm'
          have hmono_sub : (n - s).choose k ≤ (n - s').choose k :=
            Nat.choose_le_choose k (by omega)
          have hchoose_le : (n - s').choose k ≤ n.choose k :=
            Nat.choose_le_choose k (Nat.sub_le n s')
          omega
        · -- `setMatchingNum ℱ = s`: split on whether a vertex of degree exceeding `D` exists.
          set D := k * s * (n - 2).choose (k - 2)
          have hD_def : D = k * s * (n - 2).choose (k - 2) := rfl
          by_cases hhigh : ∃ x : Fin n, D < #(ℱ.filter (fun F ↦ x ∈ F))
          · -- High-degree vertex reduction: remove `x` and apply induction at `(s', n - 1)`.
            obtain ⟨x, hxD⟩ := hhigh
            let ℱ_in := ℱ.filter (fun F ↦ x ∈ F)
            let ℱ_out := ℱ.filter (fun F ↦ x ∉ F)
            have hℱ_in_def : ℱ_in = ℱ.filter (fun F ↦ x ∈ F) := rfl
            have hpart : #ℱ = #ℱ_in + #ℱ_out := by
              have hdisj_io : Disjoint ℱ_in ℱ_out := by
                rw [Finset.disjoint_left]
                intro F h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              have hunion_io : ℱ_in ∪ ℱ_out = ℱ := by
                ext F
                simp only [Finset.mem_union, ℱ_in, ℱ_out, Finset.mem_filter]
                tauto
              rw [← hunion_io, Finset.card_union_of_disjoint hdisj_io]
            have hin_le : #ℱ_in ≤ (n - 1).choose (k - 1) := by
              have hsub_in : ℱ_in ⊆ ((Finset.univ.erase x).powersetCard (k - 1)).image
                  (insert x) := by
                intro F hF
                have hxF : x ∈ F := (Finset.mem_filter.mp hF).2
                have hFℱ : F ∈ ℱ := (Finset.mem_filter.mp hF).1
                rw [Finset.mem_image]
                refine ⟨F.erase x, ?_, Finset.insert_erase hxF⟩
                rw [Finset.mem_powersetCard]
                refine ⟨fun y hy ↦ Finset.mem_erase.mpr
                  ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩, ?_⟩
                rw [Finset.card_erase_of_mem hxF, hsz hFℱ]
              calc #ℱ_in ≤ #(((Finset.univ.erase x).powersetCard (k - 1)).image (insert x)) :=
                    Finset.card_le_card hsub_in
                _ ≤ #((Finset.univ.erase x).powersetCard (k - 1)) := Finset.card_image_le
                _ = (n - 1).choose (k - 1) := by
                    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
                      Finset.card_univ, Fintype.card_fin]
            have hm_out : setMatchingNum ℱ_out ≤ s' := by
              by_contra hgt
              have hs_le : s ≤ setMatchingNum ℱ_out := by omega
              obtain ⟨M_full, hM_full, hcard_full⟩ :=
                exists_isSetMatching_card_eq_setMatchingNum ℱ_out
              obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hcard_full ▸ hs_le)
              have hM' : IsSetMatching M' ℱ_out := hM_full.subset hM'sub
              let U := M'.biUnion id
              have hxU : x ∉ U := by
                intro hxU
                rw [Finset.mem_biUnion] at hxU
                obtain ⟨F, hFM', hxF⟩ := hxU
                exact (Finset.mem_filter.mp (hM'.1 hFM')).2 hxF
              have hU_card : #U = k * s := by
                rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM'.2 hA hB hne)]
                calc ∑ A ∈ M', #A = ∑ _A ∈ M', k :=
                      Finset.sum_congr rfl fun A hA ↦ hsz (Finset.mem_filter.mp (hM'.1 hA)).1
                  _ = #M' * k := by simp
                  _ = k * s := by rw [hM'card, Nat.mul_comm]
              have hinter : ∀ F ∈ ℱ_in, ¬ Disjoint F U := by
                intro F hFin hdisj
                have hFℱ : F ∈ ℱ := (Finset.mem_filter.mp hFin).1
                have hxF : x ∈ F := (Finset.mem_filter.mp hFin).2
                have hFM' : F ∉ M' := fun hmem ↦ hxU (Finset.mem_biUnion.mpr ⟨F, hmem, hxF⟩)
                have hins : IsSetMatching (insert F M') ℱ := by
                  rw [isSetMatching_def]
                  refine ⟨Finset.insert_subset hFℱ (hM'.1.trans (Finset.filter_subset _ _)), ?_⟩
                  rw [Finset.coe_insert]
                  refine hM'.2.insert fun B hB _ ↦ hdisj.mono_right ?_
                  intro z hz
                  exact Finset.mem_biUnion.mpr ⟨B, hB, hz⟩
                have hle_num := (le_setMatchingNum_of_isSetMatching hins).trans hm
                rw [Finset.card_insert_of_notMem hFM', hM'card] at hle_num
                omega
              have hsz_in : (ℱ_in : Set (Finset (Fin n))).Sized k :=
                fun F hF ↦ hsz (Finset.mem_filter.mp hF).1
              have hle_D := card_filter_mem_and_not_disjoint_le x U hxU hsz_in
                (fun F hF ↦ (Finset.mem_filter.mp hF).2) hinter
              rw [hU_card, ← hD_def, hℱ_in_def] at hle_D
              exact not_lt_of_ge hle_D hxD
            -- Transport `ℱ_out` to `{y : Fin n // y ≠ x} ≃ Fin (n - 1)` and apply induction:
            let α' := {y : Fin n // y ≠ x}
            have hcard_α' : Fintype.card α' = n - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            let e : α' ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard_α'
            let 𝒢' : Finset (Finset α') :=
              ℱ_out.image (fun F ↦ F.subtype (fun y : Fin n ↦ y ≠ x))
            have hmap_𝒢' :
                𝒢'.image (fun A : Finset α' ↦ A.map ⟨Subtype.val, Subtype.val_injective⟩) =
                  ℱ_out := by
              ext F
              simp only [Finset.mem_image, 𝒢']
              constructor
              · rintro ⟨A, ⟨G, hG, rfl⟩, rfl⟩
                have hGx : x ∉ G := (Finset.mem_filter.mp hG).2
                have hEq : (G.subtype fun y : Fin n ↦ y ≠ x).map
                    ⟨Subtype.val, Subtype.val_injective⟩ = G := by
                  ext y
                  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
                    Subtype.exists, exists_and_right, exists_eq_right]
                  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun hyx ↦ hGx (hyx ▸ hy), hy⟩⟩
                rwa [hEq]
              · intro hF
                have hFx : x ∉ F := (Finset.mem_filter.mp hF).2
                refine ⟨F.subtype (fun y : Fin n ↦ y ≠ x), ⟨F, hF, rfl⟩, ?_⟩
                ext y
                simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
                  Subtype.exists, exists_and_right, exists_eq_right]
                exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun hyx ↦ hFx (hyx ▸ hy), hy⟩⟩
            have hcard_𝒢' : #𝒢' = #ℱ_out := by
              have hinj := Finset.map_injective (⟨Subtype.val, Subtype.val_injective⟩ : α' ↪ Fin n)
              rw [← hmap_𝒢', Finset.card_image_of_injective _ hinj]
            have hsz_𝒢' : (𝒢' : Set (Finset α')).Sized k := by
              intro A hA
              rw [Finset.mem_coe, Finset.mem_image] at hA
              obtain ⟨F, hF, rfl⟩ := hA
              have hFx : x ∉ F := (Finset.mem_filter.mp hF).2
              have hsub_eq : F.filter (fun y : Fin n ↦ y ≠ x) = F :=
                Finset.filter_true_of_mem fun y hy hyx ↦ hFx (hyx ▸ hy)
              rw [Finset.card_subtype, hsub_eq]
              exact hsz (Finset.mem_filter.mp hF).1
            have hm_𝒢' : setMatchingNum 𝒢' ≤ s' := by
              rw [setMatchingNum_le_iff]
              intro M hM
              let N := M.image (fun A : Finset α' ↦ A.map ⟨Subtype.val, Subtype.val_injective⟩)
              have hN : IsSetMatching N ℱ_out := by
                rw [isSetMatching_iff]
                refine ⟨?_, ?_⟩
                · intro B hB
                  rw [← hmap_𝒢']
                  exact Finset.image_subset_image hM.1 hB
                · intro A hA B hB hAB
                  rw [Finset.mem_image] at hA hB
                  obtain ⟨A', hA'M, rfl⟩ := hA
                  obtain ⟨B', hB'M, rfl⟩ := hB
                  have hne : A' ≠ B' := fun h ↦ hAB (by rw [h])
                  exact (Finset.disjoint_map _).mpr (hM.2 hA'M hB'M hne)
              have hinj := Finset.map_injective (⟨Subtype.val, Subtype.val_injective⟩ : α' ↪ Fin n)
              calc #M = #N := (Finset.card_image_of_injective _ hinj).symm
                _ ≤ setMatchingNum ℱ_out := le_setMatchingNum_of_isSetMatching hN
                _ ≤ s' := hm_out
            let ℋ : Finset (Finset (Fin (n - 1))) := 𝒢'.image (Finset.map e.toEmbedding)
            have hsz_ℋ : (ℋ : Set (Finset (Fin (n - 1)))).Sized k := by
              intro B hB
              rw [Finset.mem_coe, Finset.mem_image] at hB
              obtain ⟨A, hA, rfl⟩ := hB
              rw [Finset.card_map]
              exact hsz_𝒢' hA
            have hm_ℋ : setMatchingNum ℋ ≤ s' := by
              rwa [setMatchingNum_image_equiv]
            have hn' : 2 * k ^ 3 * s' ≤ n - 1 := by
              have hstep : 2 * k ^ 3 * s' + 1 ≤ n := by
                calc 2 * k ^ 3 * s' + 1 ≤ 2 * k ^ 3 * s' + 2 * k ^ 3 :=
                      Nat.add_le_add_left (by omega) _
                  _ = 2 * k ^ 3 * (s' + 1) := by ring
                  _ ≤ n := hn
              omega
            have hout_le : #ℱ_out ≤ (n - 1).choose k - (n - 1 - s').choose k := by
              have he_inj := Finset.map_injective e.toEmbedding
              calc #ℱ_out = #𝒢' := hcard_𝒢'.symm
                _ = #ℋ := (Finset.card_image_of_injective _ he_inj).symm
                _ ≤ (n - 1).choose k - (n - 1 - s').choose k :=
                    card_le_choose_sub_choose_fin hk hn' hsz_ℋ hm_ℋ
            have hpascal_n : (n - 1).choose (k - 1) + (n - 1).choose k = n.choose k := by
              obtain ⟨n', hn'eq⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              obtain ⟨k', hk'eq⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [hn'eq, hk'eq, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ',
                Nat.add_comm]
            have hsub_eq : n - 1 - s' = n - s := by omega
            have hle_sub : (n - s).choose k ≤ (n - 1).choose k :=
              Nat.choose_le_choose k (by omega)
            rw [hsub_eq] at hout_le
            omega
          · -- Low-degree case: every vertex has degree `≤ D = k * s * (n - 2).choose (k - 2)`.
            push Not at hhigh
            have hm_eq : setMatchingNum ℱ = s := by omega
            obtain ⟨M, hM, hMcard, hhit⟩ := exists_maximal_isSetMatching ℱ
            rw [hm_eq] at hMcard
            let U := M.biUnion id
            have hU_card : #U = k * s := by
              rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
              calc ∑ A ∈ M, #A = ∑ _A ∈ M, k :=
                    Finset.sum_congr rfl fun A hA ↦ hsz (hM.1 hA)
                _ = #M * k := by simp
                _ = k * s := by rw [hMcard, Nat.mul_comm]
            have hsub_U : ℱ ⊆ U.biUnion (fun x ↦ ℱ.filter (fun F ↦ x ∈ F)) := by
              intro F hF
              have hFne : F ≠ ∅ := by
                intro h0
                have := hsz hF
                rw [h0, Finset.card_empty] at this
                omega
              obtain ⟨B, hBM, hndisj⟩ := hhit F hF hFne
              obtain ⟨x, hxF, hxB⟩ := Finset.not_disjoint_iff.mp hndisj
              exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩,
                Finset.mem_filter.mpr ⟨hF, hxF⟩⟩
            have hcard_le : #ℱ ≤ k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) := by
              calc #ℱ ≤ #(U.biUnion (fun x ↦ ℱ.filter (fun F ↦ x ∈ F))) :=
                    Finset.card_le_card hsub_U
                _ ≤ ∑ x ∈ U, #(ℱ.filter (fun F ↦ x ∈ F)) := Finset.card_biUnion_le
                _ ≤ ∑ _x ∈ U, D := Finset.sum_le_sum fun x _ ↦ hhigh x
                _ = #U * D := by simp
                _ = k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) := by
                    rw [hU_card, hD_def]
                    ring
            exact hcard_le.trans (sq_mul_sq_mul_choose_sub_two_le hk2 hs2 hn)

/-- **Bollobás–Daykin–Erdős Theorem** (1976): for any finite type `α`, any `1 ≤ k` and `s : ℕ`
satisfying `2 * k ^ 3 * s ≤ Fintype.card α`, and any `k`-uniform family `ℱ : Finset (Finset α)`
with `setMatchingNum ℱ ≤ s`, `#ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k`. -/
theorem card_le_choose_sub_choose_of_two_mul_cube_le {α : Type*} [Fintype α]
    {k s : ℕ} (hk : 1 ≤ k) (hn : 2 * k ^ 3 * s ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let 𝒢 : Finset (Finset (Fin (Fintype.card α))) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin (Fintype.card α)))).Sized k := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    rw [Finset.card_map]
    exact hsz hA
  have hm𝒢 : setMatchingNum 𝒢 ≤ s := by
    rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := (Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)).symm
    _ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k :=
        card_le_choose_sub_choose_fin hk hn hsz𝒢 hm𝒢

/-- Exact evaluation of `erdosMatchingExtremal n k s` in the Bollobás–Daykin–Erdős regime
`1 ≤ k` and `2 * k ^ 3 * s ≤ n`: `erdosMatchingExtremal n k s = n.choose k - (n - s).choose k`. -/
theorem erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le
    {n k s : ℕ} (hk : 1 ≤ k) (hn : 2 * k ^ 3 * s ≤ n) :
    erdosMatchingExtremal n k s = n.choose k - (n - s).choose k := by
  refine le_antisymm ?_ (choose_sub_choose_le_erdosMatchingExtremal n k s)
  obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k s
  rw [← hcard]
  simpa [Fintype.card_fin] using card_le_choose_sub_choose_of_two_mul_cube_le hk
    (by simpa [Fintype.card_fin] using hn) hsz hm

/-- The Erdős Matching Conjecture holds unconditionally in the Bollobás–Daykin–Erdős regime
`1 ≤ k`, `1 ≤ s`, and `2 * k ^ 3 * s ≤ n`. -/
theorem erdosMatchingConjectureAt_of_two_mul_cube_le
    {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hn : 2 * k ^ 3 * s ≤ n) :
    ErdosMatchingConjectureAt n k s := by
  have hk_s1 : k * (s + 1) ≤ n := by
    have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
    have h1 : k * (s + 1) ≤ k * (2 * s) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (2 * s) ≤ 2 * k ^ 3 * s := by
      calc k * (2 * s) = 2 * k * s := by ring
        _ ≤ 2 * k ^ 3 * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hk3)
    exact (h1.trans h2).trans hn
  have hcl_le : (k * (s + 1) - 1).choose k ≤ n.choose k - (n - s).choose k := by
    calc (k * (s + 1) - 1).choose k
        ≤ erdosMatchingExtremal n k s :=
          choose_clique_le_erdosMatchingExtremal hk ((Nat.sub_le _ 1).trans hk_s1)
      _ = n.choose k - (n - s).choose k :=
          erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le hk hn
  rw [erdosMatchingConjectureAt_def,
    erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le hk hn,
    max_eq_left hcl_le]

end BollobasDaykinErdos

section SharpnessAndWitnesses

/-- **Refutation of the Frankl–Kupavskii misprint** `n ≥ (5/3) s k - (2/2) s`:
for EVERY candidate threshold `s₀ : ℕ`, there exist `n`, `k ≥ 1`, and `s ≥ s₀` (specifically
`k = 2`, `s = 6 * (s₀ + 1)`, `n = 14 * (s₀ + 1)`) satisfying `(5/3 : ℚ) * s * k - (2/2 : ℚ) * s ≤ n`
(equivalently `5 * s * k ≤ 3 * n + 3 * s`) and `k * (s + 1) ≤ n` for which the clique family
`finMatchingClique n k s` strictly beats the star bound:
`n.choose k - (n - s).choose k < erdosMatchingExtremal n k s`
(hence `erdosMatchingExtremal n k s ≠ n.choose k - (n - s).choose k`). -/
theorem exists_counterexample_frankl_kupavskii_typo (s₀ : ℕ) :
    ∃ n k s : ℕ,
      1 ≤ k ∧ s₀ ≤ s ∧ k * (s + 1) ≤ n ∧
      (5 / 3 : ℚ) * (s : ℚ) * (k : ℚ) - (2 / 2 : ℚ) * (s : ℚ) ≤ (n : ℚ) ∧
      n.choose k - (n - s).choose k < erdosMatchingExtremal n k s := by
  let m := s₀ + 1
  refine ⟨14 * m, 2, 6 * m, by decide, by omega, by omega, ?_, ?_⟩
  · have hEq : (5 / 3 : ℚ) * ((6 * m : ℕ) : ℚ) * ((2 : ℕ) : ℚ) -
        (2 / 2 : ℚ) * ((6 * m : ℕ) : ℚ) = ((14 * m : ℕ) : ℚ) := by
      push_cast
      ring
    exact hEq.le
  · have hcl_le : (2 * (6 * m + 1) - 1).choose 2 ≤ erdosMatchingExtremal (14 * m) 2 (6 * m) :=
      choose_clique_le_erdosMatchingExtremal (by decide) (by omega)
    suffices hlt : (14 * m).choose 2 - (14 * m - 6 * m).choose 2 <
        (2 * (6 * m + 1) - 1).choose 2 from hlt.trans_le hcl_le
    have hsub1 : 14 * m - 6 * m = 8 * m := by omega
    have hsub2 : 2 * (6 * m + 1) - 1 = 12 * m + 1 := by omega
    rw [hsub1, hsub2, Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
    have h14 : 14 * m * (14 * m - 1) / 2 = 7 * m * (14 * m - 1) := by
      have : 14 * m * (14 * m - 1) = (7 * m * (14 * m - 1)) * 2 := by ring
      rw [this, Nat.mul_div_cancel _ (by decide)]
    have h8 : 8 * m * (8 * m - 1) / 2 = 4 * m * (8 * m - 1) := by
      have : 8 * m * (8 * m - 1) = (4 * m * (8 * m - 1)) * 2 := by ring
      rw [this, Nat.mul_div_cancel _ (by decide)]
    have h12 : (12 * m + 1) * (12 * m + 1 - 1) / 2 = 6 * m * (12 * m + 1) := by
      have h12' : 12 * m + 1 - 1 = 12 * m := by omega
      rw [h12']
      have : (12 * m + 1) * (12 * m) = (6 * m * (12 * m + 1)) * 2 := by ring
      rw [this, Nat.mul_div_cancel _ (by decide)]
    rw [h14, h8, h12]
    obtain ⟨t, hm_eq⟩ : ∃ t, m = t + 1 := ⟨s₀, rfl⟩
    rw [hm_eq]
    have ha : 14 * (t + 1) - 1 = 14 * t + 13 := by omega
    have hb : 8 * (t + 1) - 1 = 8 * t + 7 := by omega
    rw [ha, hb]
    have hle_sub : 4 * (t + 1) * (8 * t + 7) ≤ 7 * (t + 1) * (14 * t + 13) := by
      have hid1 : 7 * (t + 1) * (14 * t + 13) =
          4 * (t + 1) * (8 * t + 7) + (66 * t ^ 2 + 129 * t + 63) := by ring
      omega
    rw [Nat.sub_lt_iff_lt_add hle_sub]
    have hid2 : 6 * (t + 1) * (12 * (t + 1) + 1) + 4 * (t + 1) * (8 * t + 7) =
        7 * (t + 1) * (14 * t + 13) + (6 * t ^ 2 + 21 * t + 15) := by ring
    omega

/-- Non-vacuity witness simultaneously instantiating non-empty `2`-uniform families in both the
clique-extremal regime `(n, k, s) = (5, 2, 2)` and the Bollobás–Daykin–Erdős star-extremal regime
`(n, k, s) = (16, 2, 1)`. -/
theorem exists_nontrivial_setMatching_witnesses :
    (∃ ℱ : Finset (Finset (Fin 5)),
      ℱ.Nonempty ∧ (ℱ : Set (Finset (Fin 5))).Sized 2 ∧
      setMatchingNum ℱ ≤ 2 ∧ #ℱ = 10 ∧
      Nat.choose 5 2 - Nat.choose (5 - 2) 2 < #ℱ) ∧
    (erdosMatchingExtremal 16 2 1 = 15 ∧ ErdosMatchingConjectureAt 16 2 1) := by
  refine ⟨⟨finMatchingClique 5 2 2, ?_, sized_finMatchingClique 5 2 2,
    setMatchingNum_finMatchingClique_le 5 2 2 (by decide), ?_, ?_⟩, ?_, ?_⟩
  · rw [← Finset.card_pos, card_finMatchingClique 5 2 2 (by decide)]
    decide
  · rw [card_finMatchingClique 5 2 2 (by decide)]
    decide
  · rw [card_finMatchingClique 5 2 2 (by decide)]
    decide
  · rw [erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le (by decide) (by decide)]
    decide
  · exact erdosMatchingConjectureAt_of_two_mul_cube_le (by decide) (by decide) (by decide)

end SharpnessAndWitnesses

end Finset
