module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import PaperLib.Combinatorics.SetFamily.SetPair
import Mathlib.Tactic

/-!
# Finite Transversal Numbers, Family Isomorphisms, and Maximal Intersecting Families

This module develops the finite transversal number `τ(ℱ)` of a finite set family `ℱ : Finset
(Finset α)` via `Hypergraph.vertexCoverNum`, minimal `t`-transversal families and Bollobás's
minimal-transversal bound, set-family isomorphisms preserving cardinality, uniformity,
intersectingness, transversal number, and maximum degrees, and the structural theory of maximal
intersecting families (minimal intersecting bases, the `2`-uniform star-or-triangle dichotomy,
spread-link peeling, and exponential layer bounds).

## Main declarations

- `Finset.transversalNum`, `Finset.transversalNum_def`, `Finset.transversalNum_empty`,
  `Finset.transversalNum_eq_top_iff_empty_mem`, `Finset.transversalNum_lt_top_iff_empty_notMem`,
  `Finset.IsTransversal.transversalNum_le`, `Finset.le_transversalNum_iff`,
  `Finset.exists_isTransversal_card_eq_transversalNum`, `Finset.transversalNum_mono`,
  `Finset.transversalNum_le_card_of_mem`, `Finset.transversalNum_eq_one_iff`,
  `Finset.transversalNum_sdiff_singleton_le`: extended transversal number `τ(ℱ) : ℕ∞` and its API.
- `Finset.IsMinimalTransversalFamily`, `Finset.isMinimalTransversalFamily_def`,
  `Finset.isMinimalTransversalFamily_iff`, `Finset.IsMinimalTransversalFamily.empty_notMem`,
  `Finset.exists_disjoint_isTransversal_erase_of_isMinimalTransversalFamily`,
  `Finset.exists_notMem_forall_mem_of_isMinimalTransversalFamily_two`,
  `Finset.exists_subset_isMinimalTransversalFamily`,
  `Finset.card_le_choose_of_isMinimalTransversalFamily`,
  `Finset.card_le_add_one_of_isMinimalTransversalFamily_two`: minimal `t`-transversal families and
  Bollobás's upper bound `#ℱ ≤ (s + t - 1).choose s`.
- `Finset.FamilyIsomorphic`, `Finset.familyIsomorphic_def`, `Finset.familyIsomorphic_iff`,
  `Finset.FamilyIsomorphic.refl`, `Finset.FamilyIsomorphic.symm`,
  `Finset.FamilyIsomorphic.trans`, `Finset.FamilyIsomorphic.card_eq`,
  `Finset.FamilyIsomorphic.sized_iff`, `Finset.FamilyIsomorphic.intersecting_iff`,
  `Finset.FamilyIsomorphic.transversalNum_eq`,
  `Finset.FamilyIsomorphic.isMinimalTransversalFamily_iff`,
  `Finset.FamilyIsomorphic.maxDegreeAt_eq`, `Finset.FamilyIsomorphic.maxDegreeAt_one_eq`:
  isomorphism of finite set families and invariant preservation.
- `Finset.IsMaximalIntersecting`, `Finset.isMaximalIntersecting_def`,
  `Finset.isMaximalIntersecting_iff`, `Finset.IsMaximalIntersecting.intersecting`,
  `Finset.IsMaximalIntersecting.isAntichain`, `Finset.exists_isMaximalIntersecting_basis`,
  `Finset.isStarFamily_or_card_le_three_of_sized_two_intersecting`,
  `Finset.exists_linkAt_isRSpread_of_pow_lt_card`,
  `Finset.intersecting_insert_sdiff_starAt_of_isRSpread`,
  `Finset.card_filter_eq_le_pow_of_isMaximalIntersecting`: maximal intersecting bases, `2`-uniform
  dichotomy, spread-link peeling, and exponential layer bounds.
- `Finset.exists_transversalNum_eq_one_and_two_fin_three`,
  `Finset.exists_isMinimalTransversalFamily_two_fin_three`,
  `Finset.exists_not_isMinimalTransversalFamily_two_fin_three`,
  `Finset.exists_isMaximalIntersecting_and_not_fin_three`,
  `Finset.exists_familyIsomorphic_and_not_fin_four`: `[Nontrivial]` positive and negative
  witnesses on `Fin 3` and `Fin 4`.

## References

* Andrey Kupavskii, *Intersecting families with covering number $3$*, arXiv:2405.02621 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Finite transversal number, minimal transversal families, and Bollobás bound -/

section TransversalNumber

variable {α : Type*}

/-- The *transversal number* `τ(ℱ) : ℕ∞` of a finite set family `ℱ : Finset (Finset α)`,
defined as the extended vertex-cover number of `ℱ.toSimpleHypergraph` (equal to `⊤` iff
`∅ ∈ ℱ`). -/
noncomputable def transversalNum (ℱ : Finset (Finset α)) : ℕ∞ :=
  ℱ.toSimpleHypergraph.vertexCoverNum

/-- Definitional unfolding of `Finset.transversalNum`. -/
lemma transversalNum_def (ℱ : Finset (Finset α)) :
    ℱ.transversalNum = ℱ.toSimpleHypergraph.vertexCoverNum := rfl

/-- The empty set family has transversal number `0`. -/
@[simp]
theorem transversalNum_empty : (∅ : Finset (Finset α)).transversalNum = 0 := by
  classical
  rw [transversalNum_def]
  refine nonpos_iff_eq_zero.mp ?_
  have hcov : (∅ : Finset (Finset α)).toSimpleHypergraph.IsVertexCover (∅ : Set α) := by
    rw [← Finset.coe_empty, isVertexCover_toSimpleHypergraph_iff, isTransversal_iff]
    simp
  simpa using hcov.vertexCoverNum_le_encard

/-- Every finite transversal `T` of `ℱ` has cardinality at least `ℱ.transversalNum`. -/
theorem IsTransversal.transversalNum_le [DecidableEq α] {ℱ : Finset (Finset α)} {T : Finset α}
    (hT : ℱ.IsTransversal T) : ℱ.transversalNum ≤ (#T : ℕ∞) := by
  rw [transversalNum_def]
  have hcov : ℱ.toSimpleHypergraph.IsVertexCover (T : Set α) :=
    isVertexCover_toSimpleHypergraph_iff.mpr hT
  simpa using hcov.vertexCoverNum_le_encard

/-- Lower bound characterization of `ℱ.transversalNum` via all finite transversals of `ℱ`. -/
theorem le_transversalNum_iff [DecidableEq α] {ℱ : Finset (Finset α)} {n : ℕ∞} :
    n ≤ ℱ.transversalNum ↔ ∀ T : Finset α, ℱ.IsTransversal T → n ≤ (#T : ℕ∞) := by
  classical
  refine ⟨fun h T hT ↦ h.trans hT.transversalNum_le, fun h ↦ ?_⟩
  rw [transversalNum_def, Hypergraph.vertexCoverNum_def]
  refine le_sInf ?_
  rintro _ ⟨T, hT, rfl⟩
  by_cases hfin : T.Finite
  · let T₀ : Finset α := hfin.toFinset
    have hT₀coe : (T₀ : Set α) = T := hfin.coe_toFinset
    have hT₀tr : ℱ.IsTransversal T₀ :=
      isVertexCover_toSimpleHypergraph_iff.mp (hT₀coe.symm ▸ hT)
    simpa [T₀, hfin.encard_eq_coe_toFinset_card] using h T₀ hT₀tr
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

/-- When `∅ ∉ ℱ`, `ℱ` admits a finite transversal whose cardinality equals `ℱ.transversalNum`. -/
theorem exists_isTransversal_card_eq_transversalNum [DecidableEq α] {ℱ : Finset (Finset α)}
    (h0 : ∅ ∉ ℱ) :
    ∃ T : Finset α, ℱ.IsTransversal T ∧ (#T : ℕ∞) = ℱ.transversalNum := by
  classical
  let U : Finset α := ℱ.biUnion id
  let S : Finset (Finset α) := U.powerset.filter ℱ.IsTransversal
  have hU : ℱ.IsTransversal U := by
    rw [isTransversal_iff]
    intro E hE
    have hEne : E.Nonempty := ne_empty_iff_nonempty.mp fun hEq ↦ h0 (hEq ▸ hE)
    obtain ⟨x, hxE⟩ := hEne
    exact ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨E, hE, hxE⟩, hxE⟩⟩
  have hSne : S.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hU⟩⟩
  obtain ⟨T, hTS, hTmin⟩ := S.exists_min_image Finset.card hSne
  have hTtr : ℱ.IsTransversal T := (mem_filter.mp hTS).2
  refine ⟨T, hTtr, le_antisymm ?_ hTtr.transversalNum_le⟩
  rw [le_transversalNum_iff]
  intro T' hT'
  have hT'U : ℱ.IsTransversal (T' ∩ U) := by
    rw [isTransversal_iff]
    intro E hE
    obtain ⟨x, hx⟩ := hT' E hE
    rw [mem_inter] at hx
    exact ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨hx.1, mem_biUnion.mpr ⟨E, hE, hx.2⟩⟩, hx.2⟩⟩
  have hmem : T' ∩ U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hT'U⟩
  exact Nat.cast_le.mpr ((hTmin (T' ∩ U) hmem).trans (card_le_card inter_subset_left))

/-- The transversal number of `ℱ` is `⊤` if and only if `∅ ∈ ℱ`. -/
theorem transversalNum_eq_top_iff_empty_mem {ℱ : Finset (Finset α)} :
    ℱ.transversalNum = ⊤ ↔ ∅ ∈ ℱ := by
  classical
  constructor
  · intro htop
    by_contra h0
    obtain ⟨T, _, hcard⟩ := exists_isTransversal_card_eq_transversalNum h0
    rw [htop] at hcard
    exact ENat.natCast_ne_top #T hcard
  · intro h0
    refine eq_top_iff.mpr (le_transversalNum_iff.mpr fun T hT ↦ ?_)
    obtain ⟨x, hx⟩ := hT ∅ h0
    simp at hx

/-- The transversal number of `ℱ` is finite (`< ⊤`) if and only if `∅ ∉ ℱ`. -/
theorem transversalNum_lt_top_iff_empty_notMem {ℱ : Finset (Finset α)} :
    ℱ.transversalNum < ⊤ ↔ ∅ ∉ ℱ := by
  rw [lt_top_iff_ne_top, not_iff_not, transversalNum_eq_top_iff_empty_mem]

/-- Monotonicity of `Finset.transversalNum` under inclusion of families. -/
theorem transversalNum_mono {ℱ₁ ℱ₂ : Finset (Finset α)} (hsub : ℱ₁ ⊆ ℱ₂) :
    ℱ₁.transversalNum ≤ ℱ₂.transversalNum := by
  classical
  exact le_transversalNum_iff.mpr fun _ hT ↦
    IsTransversal.transversalNum_le (fun E hE ↦ hT E (hsub hE))

/-- In any intersecting family `ℱ`, every member `E ∈ ℱ` is a transversal of `ℱ`, so
`ℱ.transversalNum ≤ #E`. -/
theorem transversalNum_le_card_of_mem [DecidableEq α] {ℱ : Finset (Finset α)}
    (hint : (ℱ : Set (Finset α)).Intersecting) {E : Finset α} (hE : E ∈ ℱ) :
    ℱ.transversalNum ≤ (#E : ℕ∞) := by
  refine IsTransversal.transversalNum_le ?_
  intro F hF
  exact not_disjoint_iff_nonempty_inter.mp (hint hE hF)

/-- For a nonempty family `ℱ` avoiding `∅`, `ℱ.transversalNum = 1` if and only if `ℱ` is a star
family. -/
theorem transversalNum_eq_one_iff {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) (h0 : ∅ ∉ ℱ) :
    ℱ.transversalNum = 1 ↔ (ℱ : Set (Finset α)).IsStarFamily := by
  classical
  constructor
  · intro htau
    obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq_transversalNum h0
    rw [htau] at hcard
    have hT1 : #T = 1 := by exact_mod_cast hcard
    obtain ⟨x, rfl⟩ := card_eq_one.mp hT1
    refine ⟨x, fun E hE ↦ ?_⟩
    obtain ⟨y, hy⟩ := hT E hE
    rw [mem_inter, mem_singleton] at hy
    exact hy.1 ▸ hy.2
  · rintro ⟨x, hx⟩
    refine le_antisymm ?_ ?_
    · have htr : ℱ.IsTransversal {x} := fun E hE ↦
        ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hx (mem_coe.mpr hE)⟩⟩
      simpa using htr.transversalNum_le
    · by_contra! hlt
      have hzero : ℱ.transversalNum = 0 := Order.lt_one_iff.mp hlt
      obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq_transversalNum h0
      rw [hzero] at hcard
      have hT0 : T = ∅ := card_eq_zero.mp (by exact_mod_cast hcard)
      subst hT0
      obtain ⟨E, hE⟩ := hℱ
      obtain ⟨y, hy⟩ := hT E hE
      simp at hy

/-- Deleting all sets containing a vertex `x` decreases `transversalNum` by at most `1`. -/
theorem transversalNum_sdiff_singleton_le [DecidableEq α] (ℱ : Finset (Finset α)) (x : α) :
    ℱ.transversalNum ≤ (ℱ.filter (x ∉ ·)).transversalNum + 1 := by
  by_cases h0 : ∅ ∈ ℱ.filter (x ∉ ·)
  · rw [transversalNum_eq_top_iff_empty_mem.mpr h0, top_add]
    exact le_top
  · obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq_transversalNum h0
    have hTx : ℱ.IsTransversal (insert x T) := by
      intro E hE
      by_cases hxE : x ∈ E
      · exact ⟨x, mem_inter.mpr ⟨mem_insert_self x T, hxE⟩⟩
      · obtain ⟨y, hy⟩ := hT E (mem_filter.mpr ⟨hE, hxE⟩)
        rw [mem_inter] at hy
        exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem hy.1, hy.2⟩⟩
    calc
      ℱ.transversalNum ≤ (#(insert x T) : ℕ∞) := hTx.transversalNum_le
      _ ≤ (#T + 1 : ℕ∞) := by
        norm_cast
        exact card_insert_le x T
      _ = (ℱ.filter (x ∉ ·)).transversalNum + 1 := by rw [hcard]

/-- A finite set family `ℱ : Finset (Finset α)` is a *minimal `t`-transversal family* (`τ`-critical
of order `t`) if `ℱ.transversalNum = t` and every strict subfamily `ℱ' ⊂ ℱ` has
`ℱ'.transversalNum < t`. -/
def IsMinimalTransversalFamily (ℱ : Finset (Finset α)) (t : ℕ) : Prop :=
  ℱ.transversalNum = (t : ℕ∞) ∧ ∀ ℱ' ⊂ ℱ, ℱ'.transversalNum < (t : ℕ∞)

/-- Definitional unfolding of `Finset.IsMinimalTransversalFamily`. -/
lemma isMinimalTransversalFamily_def (ℱ : Finset (Finset α)) (t : ℕ) :
    ℱ.IsMinimalTransversalFamily t ↔
      ℱ.transversalNum = (t : ℕ∞) ∧ ∀ ℱ' ⊂ ℱ, ℱ'.transversalNum < (t : ℕ∞) := Iff.rfl

/-- Characterization of `Finset.IsMinimalTransversalFamily`. -/
@[grind =]
theorem isMinimalTransversalFamily_iff {ℱ : Finset (Finset α)} {t : ℕ} :
    ℱ.IsMinimalTransversalFamily t ↔
      ℱ.transversalNum = (t : ℕ∞) ∧ ∀ ℱ' ⊂ ℱ, ℱ'.transversalNum < (t : ℕ∞) := Iff.rfl

/-- Any minimal `t`-transversal family avoids the empty set. -/
theorem IsMinimalTransversalFamily.empty_notMem {ℱ : Finset (Finset α)} {t : ℕ}
    (hℱ : ℱ.IsMinimalTransversalFamily t) : ∅ ∉ ℱ := by
  rw [← transversalNum_lt_top_iff_empty_notMem, hℱ.1]
  exact ENat.natCast_lt_top t

/-- In a minimal `t`-transversal family `ℱ`, every member `H ∈ ℱ` admits a `(t - 1)`-bounded
transversal `B` of `ℱ.erase H` that is disjoint from `H`. -/
theorem exists_disjoint_isTransversal_erase_of_isMinimalTransversalFamily [DecidableEq α]
    {ℱ : Finset (Finset α)} {t : ℕ} (hℱ : ℱ.IsMinimalTransversalFamily t) {H : Finset α}
    (hH : H ∈ ℱ) :
    ∃ B : Finset α, #B ≤ t - 1 ∧ Disjoint B H ∧ (ℱ.erase H).IsTransversal B := by
  have hlt : (ℱ.erase H).transversalNum < (t : ℕ∞) := hℱ.2 (ℱ.erase H) (erase_ssubset hH)
  have h0 : ∅ ∉ ℱ.erase H := fun hm ↦ hℱ.empty_notMem (mem_of_mem_erase hm)
  obtain ⟨B, hBtr, hBcard⟩ := exists_isTransversal_card_eq_transversalNum h0
  rw [← hBcard] at hlt
  have hBlt : #B < t := by exact_mod_cast hlt
  refine ⟨B, by omega, ?_, hBtr⟩
  rw [disjoint_left]
  intro x hxB hxH
  have hFtr : ℱ.IsTransversal B := by
    intro E hE
    by_cases hEH : E = H
    · exact ⟨x, mem_inter.mpr ⟨hxB, hEH ▸ hxH⟩⟩
    · exact hBtr E (mem_erase.mpr ⟨hEH, hE⟩)
  have hle : (t : ℕ∞) ≤ (#B : ℕ∞) := hℱ.1 ▸ hFtr.transversalNum_le
  exact (not_lt_of_ge hle) hlt

/-- Specialization to `t = 2`: in a minimal `2`-transversal family `ℱ`, every member `H ∈ ℱ`
admits a vertex `i ∉ H` belonging to every other member of `ℱ`. -/
theorem exists_notMem_forall_mem_of_isMinimalTransversalFamily_two
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsMinimalTransversalFamily 2) {H : Finset α}
    (hH : H ∈ ℱ) :
    ∃ i : α, i ∉ H ∧ ∀ H' ∈ ℱ, H' ≠ H → i ∈ H' := by
  classical
  obtain ⟨B, hBcard, hBdisj, hBtr⟩ :=
    exists_disjoint_isTransversal_erase_of_isMinimalTransversalFamily hℱ hH
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have hle : ℱ.transversalNum ≤ 1 := by
      have hHne : H.Nonempty := ne_empty_iff_nonempty.mp fun hEq ↦ hℱ.empty_notMem (hEq ▸ hH)
      obtain ⟨y, hyH⟩ := hHne
      have htr_y : ℱ.IsTransversal {y} := by
        intro E hE
        by_cases hEH : E = H
        · exact ⟨y, mem_inter.mpr ⟨mem_singleton_self y, hEH ▸ hyH⟩⟩
        · obtain ⟨z, hz⟩ := hBtr E (mem_erase.mpr ⟨hEH, hE⟩)
          simp at hz
      simpa using htr_y.transversalNum_le
    rw [hℱ.1] at hle
    exact absurd hle (by decide)
  have hB1 : #B = 1 := by
    have := hBne.card_pos
    omega
  obtain ⟨i, rfl⟩ := card_eq_one.mp hB1
  refine ⟨i, disjoint_singleton_left.mp hBdisj, fun H' hH' hne ↦ ?_⟩
  obtain ⟨j, hj⟩ := hBtr H' (mem_erase.mpr ⟨hne, hH'⟩)
  rw [mem_inter, mem_singleton] at hj
  exact hj.1 ▸ hj.2

/-- Any family `ℱ` avoiding `∅` with `t ≤ ℱ.transversalNum` contains a minimal `t`-transversal
subfamily `ℱ' ⊆ ℱ`. -/
theorem exists_subset_isMinimalTransversalFamily {ℱ : Finset (Finset α)} {t : ℕ}
    (ht : (t : ℕ∞) ≤ ℱ.transversalNum) (h0 : ∅ ∉ ℱ) :
    ∃ ℱ' ⊆ ℱ, ℱ'.IsMinimalTransversalFamily t := by
  classical
  let S : Finset (Finset (Finset α)) :=
    ℱ.powerset.filter fun ℱ' ↦ (t : ℕ∞) ≤ ℱ'.transversalNum
  have hSne : S.Nonempty := ⟨ℱ, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ht⟩⟩
  obtain ⟨ℱ', hℱ'S, hℱ'min⟩ := S.exists_min_image Finset.card hSne
  rw [mem_filter, mem_powerset] at hℱ'S
  refine ⟨ℱ', hℱ'S.1, le_antisymm ?_ hℱ'S.2, fun ℱ'' hssub ↦ ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      have hcard0 : #ℱ' = 0 :=
        Nat.le_zero.mp (hℱ'min ∅ (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset ℱ), by
          rw [transversalNum_empty]; exact le_rfl⟩))
      rw [card_eq_zero.mp hcard0, transversalNum_empty]
      rfl
    · have hℱ'ne : ℱ'.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hle := hℱ'S.2
        rw [hemp, transversalNum_empty] at hle
        exact ht0 (Nat.cast_injective (nonpos_iff_eq_zero.mp hle))
      obtain ⟨E, hE⟩ := hℱ'ne
      have hEne : E.Nonempty := ne_empty_iff_nonempty.mp fun hEq ↦ h0 (hℱ'S.1 (hEq ▸ hE))
      obtain ⟨x, hxE⟩ := hEne
      have hlt_erase : (ℱ'.erase E).transversalNum < (t : ℕ∞) := by
        by_contra! hge
        have hmem : ℱ'.erase E ∈ S :=
          mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset E ℱ').trans hℱ'S.1), hge⟩
        exact absurd (hℱ'min (ℱ'.erase E) hmem) (not_le_of_gt (card_erase_lt_of_mem hE))
      have hsub_filt : ℱ'.filter (x ∉ ·) ⊆ ℱ'.erase E := fun F hF ↦
        mem_erase.mpr ⟨fun hEq ↦ (mem_filter.mp hF).2 (hEq ▸ hxE), (mem_filter.mp hF).1⟩
      have hle_filt : (ℱ'.filter (x ∉ ·)).transversalNum < (t : ℕ∞) :=
        (transversalNum_mono hsub_filt).trans_lt hlt_erase
      have h0filt : ∅ ∉ ℱ'.filter (x ∉ ·) := fun hm ↦ h0 (hℱ'S.1 (mem_filter.mp hm).1)
      obtain ⟨T, hTtr, hTcard⟩ := exists_isTransversal_card_eq_transversalNum h0filt
      rw [← hTcard] at hle_filt
      have hTlt : #T < t := by exact_mod_cast hle_filt
      have hTx : ℱ'.IsTransversal (insert x T) := by
        intro F hF
        by_cases hxF : x ∈ F
        · exact ⟨x, mem_inter.mpr ⟨mem_insert_self x T, hxF⟩⟩
        · obtain ⟨y, hy⟩ := hTtr F (mem_filter.mpr ⟨hF, hxF⟩)
          rw [mem_inter] at hy
          exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem hy.1, hy.2⟩⟩
      exact hTx.transversalNum_le.trans (by exact_mod_cast (card_insert_le x T).trans hTlt)
  · by_contra! hge
    have hmem : ℱ'' ∈ S :=
      mem_filter.mpr ⟨mem_powerset.mpr (hssub.subset.trans hℱ'S.1), hge⟩
    exact absurd (hℱ'min ℱ'' hmem) (not_le_of_gt (card_lt_card hssub))

/-- **Bollobás minimal-transversal family bound.** If `1 ≤ t`, every member of `ℱ` has size at
most `s`, and `ℱ` is a minimal `t`-transversal family, then `#ℱ ≤ (s + t - 1).choose s`. -/
theorem card_le_choose_of_isMinimalTransversalFamily {ℱ : Finset (Finset α)} {s t : ℕ}
    (ht : 1 ≤ t) (hsz : ∀ H ∈ ℱ, #H ≤ s) (hℱ : ℱ.IsMinimalTransversalFamily t) :
    #ℱ ≤ (s + t - 1).choose s := by
  classical
  have hB : ∀ H : ℱ, ∃ B : Finset α, #B ≤ t - 1 ∧ Disjoint B H.val ∧
      (ℱ.erase H.val).IsTransversal B :=
    fun H ↦ exists_disjoint_isTransversal_erase_of_isMinimalTransversalFamily hℱ H.property
  let B : ℱ → Finset α := fun H ↦ (hB H).choose
  have hBspec : ∀ H : ℱ, #(B H) ≤ t - 1 ∧ Disjoint (B H) H.val ∧
      (ℱ.erase H.val).IsTransversal (B H) :=
    fun H ↦ (hB H).choose_spec
  have hcross : PaperLib.Finset.IsCrossDisjointPairs (fun H : ℱ ↦ H.val) B := by
    refine ⟨fun H ↦ (hBspec H).2.1.symm, fun H₁ H₂ hne hdisj ↦ ?_⟩
    have hne' : H₁.val ≠ H₂.val := Subtype.coe_ne_coe.mpr hne
    obtain ⟨x, hx⟩ := (hBspec H₂).2.2 H₁.val (mem_erase.mpr ⟨hne', H₁.property⟩)
    rw [mem_inter] at hx
    exact disjoint_left.mp hdisj hx.2 hx.1
  have hle := PaperLib.Finset.card_le_choose_add_of_isCrossDisjointPairs hcross
    (fun H ↦ hsz H.val H.property) (fun H ↦ (hBspec H).1)
  rw [Fintype.card_coe, show s + (t - 1) = s + t - 1 by omega] at hle
  exact hle

/-- Specialization of Bollobás's minimal-transversal bound to `t = 2`: any minimal `2`-transversal
family of sets of size at most `s` has cardinality at most `s + 1`. -/
theorem card_le_add_one_of_isMinimalTransversalFamily_two {ℱ : Finset (Finset α)} {s : ℕ}
    (hsz : ∀ H ∈ ℱ, #H ≤ s) (hℱ : ℱ.IsMinimalTransversalFamily 2) :
    #ℱ ≤ s + 1 := by
  have h := card_le_choose_of_isMinimalTransversalFamily (by omega : 1 ≤ 2) hsz hℱ
  simpa [show s + 2 - 1 = s + 1 by omega, Nat.choose_succ_self_right] using h

end TransversalNumber

/-! ### 2. Set-family isomorphism API -/

section FamilyIsomorphic

/-- Two finite set families `ℱ₁ : Finset (Finset α)` and `ℱ₂ : Finset (Finset β)` are
*isomorphic* if there is a bijection `e : α ≃ β` sending `ℱ₁` onto `ℱ₂`. -/
def FamilyIsomorphic {α β : Type*} (ℱ₁ : Finset (Finset α)) (ℱ₂ : Finset (Finset β)) : Prop :=
  ∃ e : α ≃ β, ℱ₁.map e.finsetCongr.toEmbedding = ℱ₂

/-- Definitional unfolding of `Finset.FamilyIsomorphic`. -/
lemma familyIsomorphic_def {α β : Type*} (ℱ₁ : Finset (Finset α)) (ℱ₂ : Finset (Finset β)) :
    FamilyIsomorphic ℱ₁ ℱ₂ ↔ ∃ e : α ≃ β, ℱ₁.map e.finsetCongr.toEmbedding = ℱ₂ := Iff.rfl

/-- Characterization of `Finset.FamilyIsomorphic`. -/
theorem familyIsomorphic_iff {α β : Type*} {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)} :
    FamilyIsomorphic ℱ₁ ℱ₂ ↔ ∃ e : α ≃ β, ℱ₁.map e.finsetCongr.toEmbedding = ℱ₂ := Iff.rfl

/-- Reflexivity of `Finset.FamilyIsomorphic`. -/
@[refl]
theorem FamilyIsomorphic.refl {α : Type*} (ℱ : Finset (Finset α)) :
    FamilyIsomorphic ℱ ℱ := by
  refine ⟨Equiv.refl α, ?_⟩
  ext A
  simp

/-- Symmetry of `Finset.FamilyIsomorphic`. -/
theorem FamilyIsomorphic.symm {α β : Type*} {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) : FamilyIsomorphic ℱ₂ ℱ₁ := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e.symm, ?_⟩
  ext A
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, rfl⟩
    have hBC : (C.map e.toEmbedding).map e.symm.toEmbedding = C := by
      ext x
      simp
    simpa [hBC] using hC
  · intro hA
    refine ⟨A.map e.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    ext x
    simp

/-- Transitivity of `Finset.FamilyIsomorphic`. -/
theorem FamilyIsomorphic.trans {α β γ : Type*} {ℱ₁ : Finset (Finset α)}
    {ℱ₂ : Finset (Finset β)} {ℱ₃ : Finset (Finset γ)}
    (h₁ : FamilyIsomorphic ℱ₁ ℱ₂) (h₂ : FamilyIsomorphic ℱ₂ ℱ₃) :
    FamilyIsomorphic ℱ₁ ℱ₃ := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  refine ⟨e₁.trans e₂, ?_⟩
  ext C
  simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map e₁.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    rw [map_map]
    rfl
  · rintro ⟨B, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨A, hA, ?_⟩
    rw [map_map]
    rfl

/-- Isomorphic set families have the same cardinality. -/
theorem FamilyIsomorphic.card_eq {α β : Type*} {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) : #ℱ₁ = #ℱ₂ := by
  obtain ⟨e, rfl⟩ := h
  exact (card_map e.finsetCongr.toEmbedding).symm

/-- Isomorphic set families have the same uniformity. -/
theorem FamilyIsomorphic.sized_iff {α β : Type*} {ℱ₁ : Finset (Finset α)}
    {ℱ₂ : Finset (Finset β)} {k : ℕ} (h : FamilyIsomorphic ℱ₁ ℱ₂) :
    (ℱ₁ : Set (Finset α)).Sized k ↔ (ℱ₂ : Set (Finset β)).Sized k := by
  obtain ⟨e, rfl⟩ := h
  constructor
  · intro hsz B hB
    rw [mem_coe, mem_map] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    simpa [Equiv.finsetCongr_apply] using hsz hA
  · intro hsz A hA
    have hB : e.finsetCongr A ∈ ℱ₁.map e.finsetCongr.toEmbedding :=
      mem_map_of_mem e.finsetCongr.toEmbedding hA
    simpa [Equiv.finsetCongr_apply] using hsz hB

/-- Isomorphic set families are simultaneously intersecting or non-intersecting. -/
theorem FamilyIsomorphic.intersecting_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)} (h : FamilyIsomorphic ℱ₁ ℱ₂) :
    (ℱ₁ : Set (Finset α)).Intersecting ↔ (ℱ₂ : Set (Finset β)).Intersecting := by
  obtain ⟨e, rfl⟩ := h
  constructor
  · intro hint B₁ hB₁ B₂ hB₂ hdisj
    rw [mem_coe, mem_map] at hB₁ hB₂
    obtain ⟨A₁, hA₁, rfl⟩ := hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := hB₂
    apply hint hA₁ hA₂
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact (disjoint_left.mp hdisj)
      (show e x ∈ e.finsetCongr.toEmbedding A₁ by
        rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]; exact mem_map_of_mem e.toEmbedding hx₁)
      (show e x ∈ e.finsetCongr.toEmbedding A₂ by
        rw [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]; exact mem_map_of_mem e.toEmbedding hx₂)
  · intro hint A₁ hA₁ A₂ hA₂ hdisj
    have hB₁ : e.finsetCongr A₁ ∈ ℱ₁.map e.finsetCongr.toEmbedding :=
      mem_map_of_mem e.finsetCongr.toEmbedding hA₁
    have hB₂ : e.finsetCongr A₂ ∈ ℱ₁.map e.finsetCongr.toEmbedding :=
      mem_map_of_mem e.finsetCongr.toEmbedding hA₂
    apply hint hB₁ hB₂
    rw [disjoint_left]
    intro y hy₁ hy₂
    simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding] at hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁
    obtain ⟨x₂, hx₂, hxEq⟩ := hy₂
    exact disjoint_left.mp hdisj hx₁ (e.injective hxEq ▸ hx₂)

private lemma isTransversal_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ℱ : Finset (Finset α)) (T : Finset α) :
    (ℱ.map e.finsetCongr.toEmbedding).IsTransversal (T.map e.toEmbedding) ↔ ℱ.IsTransversal T := by
  simp only [isTransversal_iff, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun E _ ↦ ?_
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_inter, mem_map, mem_map] at hy
    obtain ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxEq⟩⟩ := hy
    exact ⟨x₁, mem_inter.mpr ⟨hx₁, e.injective hxEq ▸ hx₂⟩⟩
  · rintro ⟨x, hx⟩
    rw [mem_inter] at hx
    exact ⟨e x, mem_inter.mpr
      ⟨mem_map_of_mem e.toEmbedding hx.1, mem_map_of_mem e.toEmbedding hx.2⟩⟩

private lemma transversalNum_le_of_familyIsomorphic {α β : Type*}
    {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)} (h : FamilyIsomorphic ℱ₁ ℱ₂) :
    ℱ₂.transversalNum ≤ ℱ₁.transversalNum := by
  classical
  obtain ⟨e, rfl⟩ := h
  rw [le_transversalNum_iff]
  intro T hT
  have hT' : (ℱ₁.map e.finsetCongr.toEmbedding).IsTransversal (T.map e.toEmbedding) :=
    (isTransversal_map_iff e ℱ₁ T).mpr hT
  simpa [card_map] using hT'.transversalNum_le

/-- Isomorphic set families have the same transversal number. -/
theorem FamilyIsomorphic.transversalNum_eq {α β : Type*}
    {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)} (h : FamilyIsomorphic ℱ₁ ℱ₂) :
    ℱ₁.transversalNum = ℱ₂.transversalNum :=
  le_antisymm (transversalNum_le_of_familyIsomorphic h.symm)
    (transversalNum_le_of_familyIsomorphic h)

private lemma isMinimalTransversalFamily_of_familyIsomorphic {α β : Type*}
    {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)} {t : ℕ}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) (hmin : ℱ₁.IsMinimalTransversalFamily t) :
    ℱ₂.IsMinimalTransversalFamily t := by
  classical
  obtain ⟨e, rfl⟩ := h
  refine ⟨(FamilyIsomorphic.transversalNum_eq ⟨e, rfl⟩).symm.trans hmin.1, fun 𝒢' hssub ↦ ?_⟩
  let ℱ' : Finset (Finset α) := 𝒢'.map e.symm.finsetCongr.toEmbedding
  have hℱ'sub : ℱ' ⊂ ℱ₁ := by
    refine ssubset_iff_subset_ne.mpr ⟨fun A hA ↦ ?_, fun hEq ↦ hssub.ne ?_⟩
    · rw [mem_map] at hA
      obtain ⟨B, hB, rfl⟩ := hA
      obtain ⟨A', hA', hA'eq⟩ := mem_map.mp (hssub.subset hB)
      have hEq' : e.symm.finsetCongr B = A' := by
        rw [← hA'eq]
        ext x
        simp
      exact hEq' ▸ hA'
    · ext B
      have hBmem : B ∈ 𝒢' ↔ e.symm.finsetCongr B ∈ ℱ' := by
        refine ⟨fun hB ↦ mem_map_of_mem _ hB, fun hB ↦ ?_⟩
        obtain ⟨C, hC, hCB⟩ := mem_map.mp hB
        exact (e.symm.finsetCongr.injective hCB) ▸ hC
      rw [hBmem, hEq]
      simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
      constructor
      · intro hB
        refine ⟨B.map e.symm.toEmbedding, hB, ?_⟩
        ext x
        simp
      · rintro ⟨A, hA, hAB⟩
        have hAB' : B.map e.symm.toEmbedding = A := by
          rw [← hAB]
          ext y
          simp
        exact hAB' ▸ hA
  have hIso' : FamilyIsomorphic ℱ' 𝒢' := ⟨e, by
    ext B
    simp only [ℱ', mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨A, ⟨C, hC, rfl⟩, rfl⟩
      have hCC : (C.map e.symm.toEmbedding).map e.toEmbedding = C := by ext x; simp
      simpa [hCC] using hC
    · intro hB
      refine ⟨B.map e.symm.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
      ext x
      simp⟩
  rw [← hIso'.transversalNum_eq]
  exact hmin.2 ℱ' hℱ'sub

/-- Isomorphic set families simultaneously satisfy or fail `IsMinimalTransversalFamily t`. -/
theorem FamilyIsomorphic.isMinimalTransversalFamily_iff {α β : Type*}
    {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)} {t : ℕ}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) :
    ℱ₁.IsMinimalTransversalFamily t ↔ ℱ₂.IsMinimalTransversalFamily t :=
  ⟨isMinimalTransversalFamily_of_familyIsomorphic h,
    isMinimalTransversalFamily_of_familyIsomorphic h.symm⟩

private lemma maxDegreeAt_le_of_familyIsomorphic {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) (t : ℕ) :
    ℱ₁.maxDegreeAt t ≤ ℱ₂.maxDegreeAt t := by
  obtain ⟨e, rfl⟩ := h
  rw [maxDegreeAt_le_iff]
  intro X hX
  have hstar :
      #(ℱ₁.starAt X) = #((ℱ₁.map e.finsetCongr.toEmbedding).starAt (X.map e.toEmbedding)) := by
    refine card_nbij (·.map e.toEmbedding) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA₁, hXA⟩ := mem_starAt.mp (mem_coe.mp hA)
      exact mem_coe.mpr (mem_starAt.mpr ⟨mem_map_of_mem e.finsetCongr.toEmbedding hA₁,
        map_subset_map.mpr hXA⟩)
    · intro _ _ _ _ hEq
      exact map_injective e.toEmbedding hEq
    · intro B hB
      obtain ⟨hB₁, hXB⟩ := mem_starAt.mp (mem_coe.mp hB)
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hB₁
      exact ⟨A, mem_coe.mpr (mem_starAt.mpr ⟨hA, map_subset_map.mp hXB⟩), rfl⟩
  rw [hstar]
  exact card_starAt_le_maxDegreeAt _ (by simpa [card_map] using hX)

/-- Isomorphic set families on finite ground types have the same maximum `t`-degree. -/
theorem FamilyIsomorphic.maxDegreeAt_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) (t : ℕ) :
    ℱ₁.maxDegreeAt t = ℱ₂.maxDegreeAt t :=
  le_antisymm (maxDegreeAt_le_of_familyIsomorphic h t)
    (maxDegreeAt_le_of_familyIsomorphic h.symm t)

/-- Isomorphic set families on finite ground types have the same maximum `1`-degree. -/
theorem FamilyIsomorphic.maxDegreeAt_one_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ℱ₁ : Finset (Finset α)} {ℱ₂ : Finset (Finset β)}
    (h : FamilyIsomorphic ℱ₁ ℱ₂) :
    ℱ₁.maxDegreeAt 1 = ℱ₂.maxDegreeAt 1 :=
  h.maxDegreeAt_eq 1

end FamilyIsomorphic

/-! ### 3. Maximal intersecting families and peeling -/

section MaximalIntersecting

variable {α : Type*} [DecidableEq α]

/-- A finite set family `𝒢 : Finset (Finset α)` is *maximal intersecting* (an inclusion-minimal
intersecting basis) if `𝒢` is intersecting, an antichain under inclusion, and no member `B ∈ 𝒢`
can be replaced by a strict subset `A ⊂ B` while preserving the intersecting property. -/
def IsMaximalIntersecting (𝒢 : Finset (Finset α)) : Prop :=
  (𝒢 : Set (Finset α)).Intersecting ∧ IsAntichain (· ⊆ ·) (𝒢 : Set (Finset α)) ∧
    ∀ B ∈ 𝒢, ∀ A ⊂ B, ¬ ((insert A (𝒢.erase B) : Finset (Finset α)) : Set (Finset α)).Intersecting

/-- Definitional unfolding of `Finset.IsMaximalIntersecting`. -/
lemma isMaximalIntersecting_def (𝒢 : Finset (Finset α)) :
    𝒢.IsMaximalIntersecting ↔
      (𝒢 : Set (Finset α)).Intersecting ∧ IsAntichain (· ⊆ ·) (𝒢 : Set (Finset α)) ∧
        ∀ B ∈ 𝒢, ∀ A ⊂ B,
          ¬ ((insert A (𝒢.erase B) : Finset (Finset α)) : Set (Finset α)).Intersecting := Iff.rfl

/-- Characterization of `Finset.IsMaximalIntersecting`. -/
@[grind =]
theorem isMaximalIntersecting_iff {𝒢 : Finset (Finset α)} :
    𝒢.IsMaximalIntersecting ↔
      (𝒢 : Set (Finset α)).Intersecting ∧ IsAntichain (· ⊆ ·) (𝒢 : Set (Finset α)) ∧
        ∀ B ∈ 𝒢, ∀ A ⊂ B,
          ¬ ((insert A (𝒢.erase B) : Finset (Finset α)) : Set (Finset α)).Intersecting := Iff.rfl

/-- Every maximal intersecting family is intersecting. -/
theorem IsMaximalIntersecting.intersecting {𝒢 : Finset (Finset α)}
    (h𝒢 : 𝒢.IsMaximalIntersecting) : (𝒢 : Set (Finset α)).Intersecting :=
  h𝒢.1

/-- Every maximal intersecting family is an antichain under inclusion. -/
theorem IsMaximalIntersecting.isAntichain {𝒢 : Finset (Finset α)}
    (h𝒢 : 𝒢.IsMaximalIntersecting) : IsAntichain (· ⊆ ·) (𝒢 : Set (Finset α)) :=
  h𝒢.2.1

/-- Every intersecting family `ℱ : Finset (Finset α)` admits a maximal intersecting basis `𝒢`
whose members lie inside members of `ℱ` and cover every member of `ℱ` from below. -/
theorem exists_isMaximalIntersecting_basis {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Intersecting) :
    ∃ 𝒢 : Finset (Finset α), 𝒢.IsMaximalIntersecting ∧
      (∀ F ∈ ℱ, ∃ G ∈ 𝒢, G ⊆ F) ∧ (∀ G ∈ 𝒢, ∃ F ∈ ℱ, G ⊆ F) := by
  have hstep : ∀ (n : ℕ) (𝒢 : Finset (Finset α)),
      (∑ G ∈ 𝒢, (#G + 1)) = n →
      (𝒢 : Set (Finset α)).Intersecting →
      (∀ F ∈ ℱ, ∃ G ∈ 𝒢, G ⊆ F) →
      (∀ G ∈ 𝒢, ∃ F ∈ ℱ, G ⊆ F) →
      ∃ 𝒢' : Finset (Finset α), 𝒢'.IsMaximalIntersecting ∧
        (∀ F ∈ ℱ, ∃ G ∈ 𝒢', G ⊆ F) ∧ (∀ G ∈ 𝒢', ∃ F ∈ ℱ, G ⊆ F) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro 𝒢 hsum hint hcov hsub
      by_cases hanti : IsAntichain (· ⊆ ·) (𝒢 : Set (Finset α))
      · by_cases hrep : ∃ B ∈ 𝒢, ∃ A ⊂ B,
            ((insert A (𝒢.erase B) : Finset (Finset α)) : Set (Finset α)).Intersecting
        · obtain ⟨B, hB, A, hAB, hint'⟩ := hrep
          let 𝒢₁ : Finset (Finset α) := insert A (𝒢.erase B)
          have hlt : (∑ G ∈ 𝒢₁, (#G + 1)) < n := by
            have hdecomp : ∑ G ∈ 𝒢, (#G + 1) = (#B + 1) + ∑ G ∈ 𝒢.erase B, (#G + 1) :=
              (add_sum_erase 𝒢 (fun G ↦ #G + 1) hB).symm
            have hcard : #A < #B := card_lt_card hAB
            by_cases hA_mem : A ∈ 𝒢.erase B
            · rw [show 𝒢₁ = 𝒢.erase B from insert_eq_of_mem hA_mem]
              omega
            · have hsum₁ : ∑ G ∈ 𝒢₁, (#G + 1) = (#A + 1) + ∑ G ∈ 𝒢.erase B, (#G + 1) :=
                sum_insert hA_mem
              omega
          refine ih _ hlt 𝒢₁ rfl hint' ?_ ?_
          · intro F hF
            obtain ⟨G, hG, hGF⟩ := hcov F hF
            by_cases hGB : G = B
            · exact ⟨A, mem_insert_self A _, hAB.subset.trans (hGB ▸ hGF)⟩
            · exact ⟨G, mem_insert_of_mem (mem_erase.mpr ⟨hGB, hG⟩), hGF⟩
          · intro G hG
            rcases mem_insert.mp hG with rfl | hG'
            · obtain ⟨F, hF, hBF⟩ := hsub B hB
              exact ⟨F, hF, hAB.subset.trans hBF⟩
            · exact hsub G (mem_of_mem_erase hG')
        · push Not at hrep
          exact ⟨𝒢, ⟨hint, hanti, hrep⟩, hcov, hsub⟩
      · have hex : ∃ A ∈ 𝒢, ∃ B ∈ 𝒢, A ≠ B ∧ A ⊆ B := by
          by_contra h
          push Not at h
          exact hanti fun A hA B hB hne hAB ↦ h A hA B hB hne hAB
        obtain ⟨A, hA, B, hB, hABne, hAB⟩ := hex
        let 𝒢₁ : Finset (Finset α) := 𝒢.erase B
        have hlt : (∑ G ∈ 𝒢₁, (#G + 1)) < n := by
          have hdecomp : ∑ G ∈ 𝒢, (#G + 1) = (#B + 1) + ∑ G ∈ 𝒢₁, (#G + 1) :=
            (add_sum_erase 𝒢 (fun G ↦ #G + 1) hB).symm
          omega
        refine ih _ hlt 𝒢₁ rfl (hint.mono (coe_subset.mpr (erase_subset B 𝒢))) ?_ ?_
        · intro F hF
          obtain ⟨G, hG, hGF⟩ := hcov F hF
          by_cases hGB : G = B
          · exact ⟨A, mem_erase.mpr ⟨hABne, hA⟩, hAB.trans (hGB ▸ hGF)⟩
          · exact ⟨G, mem_erase.mpr ⟨hGB, hG⟩, hGF⟩
        · intro G hG
          exact hsub G (mem_of_mem_erase hG)
  exact hstep _ ℱ rfl hℱ (fun F hF ↦ ⟨F, hF, Subset.rfl⟩) (fun G hG ↦ ⟨G, hG, Subset.rfl⟩)

/-- Every `2`-uniform intersecting family is either a star family or has cardinality at most `3`. -/
theorem isStarFamily_or_card_le_three_of_sized_two_intersecting {𝒢 : Finset (Finset α)}
    (hsz : (𝒢 : Set (Finset α)).Sized 2) (hint : (𝒢 : Set (Finset α)).Intersecting) :
    Set.IsStarFamily (𝒢 : Set (Finset α)) ∨ #𝒢 ≤ 3 := by
  by_cases hstar : Set.IsStarFamily (𝒢 : Set (Finset α))
  · exact Or.inl hstar
  · right
    by_cases hne : 𝒢.Nonempty
    · obtain ⟨E, hE⟩ := hne
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hsz hE)
      have hexB : ∃ B ∈ 𝒢, a ∉ B := by
        by_contra h
        push Not at h
        exact hstar ⟨a, fun F hF ↦ h F hF⟩
      have hexC : ∃ C ∈ 𝒢, b ∉ C := by
        by_contra h
        push Not at h
        exact hstar ⟨b, fun F hF ↦ h F hF⟩
      obtain ⟨B, hB, haB⟩ := hexB
      obtain ⟨C, hC, hbC⟩ := hexC
      have hbB : b ∈ B := by
        obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint hE hB)
        rcases mem_insert.mp hx.1 with rfl | hxb
        · exact absurd hx.2 haB
        · exact mem_singleton.mp hxb ▸ hx.2
      obtain ⟨c, hbc, hBeq⟩ : ∃ c ≠ b, B = {b, c} := by
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hsz hB)
        rcases mem_insert.mp hbB with rfl | hbv
        · exact ⟨v, huv.symm, rfl⟩
        · rw [mem_singleton.mp hbv]
          exact ⟨u, huv, pair_comm u v⟩
      subst hBeq
      have haC : a ∈ C := by
        obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint hE hC)
        rcases mem_insert.mp hx.1 with rfl | hxb
        · exact hx.2
        · exact absurd (mem_singleton.mp hxb ▸ hx.2) hbC
      have hcC : c ∈ C := by
        obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint hB hC)
        rcases mem_insert.mp hx.1 with rfl | hxc
        · exact absurd hx.2 hbC
        · exact mem_singleton.mp hxc ▸ hx.2
      have hac : a ≠ c := fun hEq ↦ haB (by simp [hEq])
      have hCeq : C = {a, c} := (eq_of_subset_of_card_le
        (insert_subset haC (singleton_subset_iff.mpr hcC))
        (by rw [hsz hC, card_pair hac])).symm
      subst hCeq
      have hsub : 𝒢 ⊆ {{a, b}, {b, c}, {a, c}} := by
        intro G hG
        have hG2 : #G = 2 := hsz hG
        by_cases haG : a ∈ G
        · by_cases hbG : b ∈ G
          · have hEq : G = {a, b} :=
              (eq_of_subset_of_card_le (insert_subset haG (singleton_subset_iff.mpr hbG))
                (by rw [hG2, card_pair hab])).symm
            simp [hEq]
          · have hcG : c ∈ G := by
              obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint hB hG)
              rcases mem_insert.mp hx.1 with rfl | hxc
              · exact absurd hx.2 hbG
              · exact mem_singleton.mp hxc ▸ hx.2
            have hEq : G = {a, c} :=
              (eq_of_subset_of_card_le (insert_subset haG (singleton_subset_iff.mpr hcG))
                (by rw [hG2, card_pair hac])).symm
            simp [hEq]
        · have hbG : b ∈ G := by
            obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint hE hG)
            rcases mem_insert.mp hx.1 with rfl | hxb
            · exact absurd hx.2 haG
            · exact mem_singleton.mp hxb ▸ hx.2
          have hcG : c ∈ G := by
            obtain ⟨x, hx⟩ := not_disjoint_iff.mp (hint hC hG)
            rcases mem_insert.mp hx.1 with rfl | hxc
            · exact absurd hx.2 haG
            · exact mem_singleton.mp hxc ▸ hx.2
          have hEq : G = {b, c} :=
            (eq_of_subset_of_card_le (insert_subset hbG (singleton_subset_iff.mpr hcG))
              (by rw [hG2, card_pair hbc.symm])).symm
          simp [hEq]
      exact (card_le_card hsub).trans (by
        refine (card_insert_le _ _).trans ?_
        have hcard2 : #({({b, c} : Finset α), {a, c}} : Finset (Finset α)) ≤ 2 :=
          (card_insert_le _ _).trans (by simp)
        omega)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      omega

/-- Heavy-core extraction: if `1 ≤ r`, all sets in `𝒢` have cardinality at most `k`, and
`r ^ k < (#𝒢 : ℝ)`, then some `X : Finset α` with `#X < k` has an `r`-spread link `𝒢.linkAt X`. -/
theorem exists_linkAt_isRSpread_of_pow_lt_card {k : ℕ} {r : ℝ} {𝒢 : Finset (Finset α)}
    (hr : 1 ≤ r) (hsz : ∀ G ∈ 𝒢, #G ≤ k) (hcard : r ^ k < (#𝒢 : ℝ)) :
    ∃ X : Finset α, #X < k ∧ (𝒢.linkAt X).IsRSpread r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h𝒢ne : 𝒢.Nonempty := card_pos.mp (by exact_mod_cast (pow_pos hr_pos k).trans hcard)
  let U : Finset α := 𝒢.biUnion id
  let 𝒞 : Finset (Finset α) :=
    U.powerset.filter fun X ↦ r⁻¹ ^ #X * (#𝒢 : ℝ) ≤ (#(𝒢.starAt X) : ℝ)
  obtain ⟨X, hXmem, hXmax⟩ := exists_max_image 𝒞 Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset U), by simp⟩⟩
  have hXheavy : r⁻¹ ^ #X * (#𝒢 : ℝ) ≤ (#(𝒢.starAt X) : ℝ) := (mem_filter.mp hXmem).2
  have h𝒢pos : (0 : ℝ) < (#𝒢 : ℝ) := by exact_mod_cast h𝒢ne.card_pos
  have hXstar_ne : (𝒢.starAt X).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have h0 : r⁻¹ ^ #X * (#𝒢 : ℝ) ≤ 0 := by simpa [hemp] using hXheavy
    have hpos : 0 < r⁻¹ ^ #X * (#𝒢 : ℝ) := mul_pos (pow_pos (inv_pos.mpr hr_pos) #X) h𝒢pos
    linarith
  have hXsp : (𝒢.linkAt X).IsRSpread r := by
    refine ⟨hr_pos, by rw [← card_pos, card_linkAt]; exact hXstar_ne.card_pos, fun Y ↦ ?_⟩
    by_cases hY : Y = ∅
    · subst hY
      simp
    · by_cases hdisj : Disjoint X Y
      · have hlt : #X < #(X ∪ Y) := by
          rw [card_union_of_disjoint hdisj]
          exact Nat.lt_add_of_pos_right (ne_empty_iff_nonempty.mp hY).card_pos
        have hle_XY : (#(𝒢.starAt (X ∪ Y)) : ℝ) ≤ r⁻¹ ^ #(X ∪ Y) * (#𝒢 : ℝ) := by
          by_cases hsubU : X ∪ Y ⊆ U
          · have hnot : X ∪ Y ∉ 𝒞 := fun hm ↦ not_lt_of_ge (hXmax (X ∪ Y) hm) hlt
            simp only [𝒞, mem_filter, mem_powerset, hsubU, true_and, not_le] at hnot
            exact hnot.le
          · have hemp : 𝒢.starAt (X ∪ Y) = ∅ := eq_empty_iff_forall_notMem.mpr fun G hG ↦
              hsubU ((mem_starAt.mp hG).2.trans fun _x hx ↦
                mem_biUnion.mpr ⟨G, (mem_starAt.mp hG).1, hx⟩)
            rw [hemp, card_empty, Nat.cast_zero]
            exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) _) (Nat.cast_nonneg _)
        rw [card_starAt_linkAt_of_disjoint 𝒢 hdisj, card_linkAt]
        calc
          (#(𝒢.starAt (X ∪ Y)) : ℝ) ≤ r⁻¹ ^ #(X ∪ Y) * (#𝒢 : ℝ) := hle_XY
          _ = r⁻¹ ^ #Y * (r⁻¹ ^ #X * (#𝒢 : ℝ)) := by
            rw [card_union_of_disjoint hdisj, pow_add]
            ring
          _ ≤ r⁻¹ ^ #Y * (#(𝒢.starAt X) : ℝ) :=
            mul_le_mul_of_nonneg_left hXheavy (pow_nonneg (inv_nonneg.mpr hr_pos.le) #Y)
      · have hemp : (𝒢.linkAt X).starAt Y = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
          hdisj ((disjoint_of_mem_linkAt (mem_starAt.mp hP).1).symm.mono_right (mem_starAt.mp hP).2)
        rw [hemp, card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) #Y) (Nat.cast_nonneg _)
  obtain ⟨G₀, hG₀⟩ := hXstar_ne
  obtain ⟨hG₀𝒢, hXG₀⟩ := mem_starAt.mp hG₀
  have hXle : #X ≤ k := (card_le_card hXG₀).trans (hsz G₀ hG₀𝒢)
  have hXlt : #X < k := by
    by_contra hge
    have hXk : #X = k := by omega
    have hstar_le : #(𝒢.starAt X) ≤ 1 := card_le_one.mpr fun G₁ hG₁ G₂ hG₂ ↦ by
      obtain ⟨hG₁𝒢, hXG₁⟩ := mem_starAt.mp hG₁
      obtain ⟨hG₂𝒢, hXG₂⟩ := mem_starAt.mp hG₂
      exact (eq_of_subset_of_card_le hXG₁ (by rw [hXk]; exact hsz G₁ hG₁𝒢)).symm.trans
        (eq_of_subset_of_card_le hXG₂ (by rw [hXk]; exact hsz G₂ hG₂𝒢))
    have h1 : r⁻¹ ^ k * (#𝒢 : ℝ) ≤ 1 := (hXk ▸ hXheavy).trans (by exact_mod_cast hstar_le)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le k)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul, mul_one] at h2
    linarith
  exact ⟨X, hXlt, hXsp⟩

/-- **Spread-link peeling lemma.** If `𝒢' ⊆ 𝒢`, `𝒢` is intersecting with member sizes at most `m`,
`(m : ℝ) < r`, and `(𝒢'.linkAt X).IsRSpread r`, then `X` is nonempty and
`insert X (𝒢 \ 𝒢.starAt X)` remains intersecting. -/
theorem intersecting_insert_sdiff_starAt_of_isRSpread {m : ℕ} {r : ℝ}
    {𝒢 𝒢' : Finset (Finset α)} {X : Finset α}
    (hsub : 𝒢' ⊆ 𝒢) (hint : (𝒢 : Set (Finset α)).Intersecting)
    (hsz : ∀ G ∈ 𝒢, #G ≤ m) (hmr : (m : ℝ) < r) (hsp : (𝒢'.linkAt X).IsRSpread r) :
    X.Nonempty ∧
      ((insert X (𝒢 \ 𝒢.starAt X) : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  have hr_pos : 0 < r := hsp.1
  have hdisj_ex : ∀ B ∈ 𝒢, ∃ P ∈ 𝒢'.linkAt X, Disjoint P B := by
    intro B hB
    by_contra hall
    push Not at hall
    have hcov : 𝒢'.linkAt X ⊆ B.biUnion (fun x ↦ (𝒢'.linkAt X).starAt {x}) := fun P hP ↦ by
      obtain ⟨x, hxP, hxB⟩ := not_disjoint_iff.mp (hall P hP)
      exact mem_biUnion.mpr ⟨x, hxB, mem_starAt.mpr ⟨hP, singleton_subset_iff.mpr hxP⟩⟩
    have hcard_pos : (0 : ℝ) < (#(𝒢'.linkAt X) : ℝ) := by exact_mod_cast hsp.2.1.card_pos
    have hle_sum : (#(𝒢'.linkAt X) : ℝ) ≤ (#B : ℝ) * r⁻¹ * (#(𝒢'.linkAt X) : ℝ) := calc
      (#(𝒢'.linkAt X) : ℝ) ≤ ∑ x ∈ B, (#((𝒢'.linkAt X).starAt {x}) : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      _ ≤ ∑ _x ∈ B, (r⁻¹ * (#(𝒢'.linkAt X) : ℝ)) :=
        sum_le_sum fun x _ ↦ by simpa using hsp.2.2 {x}
      _ = (#B : ℝ) * r⁻¹ * (#(𝒢'.linkAt X) : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    have hB_le : (#B : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsz B hB
    have hdiv_lt : (#B : ℝ) * r⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hr_pos]
      linarith
    nlinarith
  have hXne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    obtain ⟨P₀, hP₀⟩ := hsp.2.1
    have hP₀mem : P₀ ∪ X ∈ 𝒢 := hsub (mem_linkAt.mp hP₀).2
    obtain ⟨P₁, hP₁, hdisj⟩ := hdisj_ex (P₀ ∪ X) hP₀mem
    have hP₁mem : P₁ ∪ X ∈ 𝒢 := hsub (mem_linkAt.mp hP₁).2
    have hnot := hint hP₁mem hP₀mem
    rw [hemp, union_empty] at hnot
    exact hnot (by simpa [hemp] using hdisj)
  refine ⟨hXne, fun A hA B hB ↦ ?_⟩
  rw [mem_coe, mem_insert] at hA hB
  rcases hA with hAX | hA' <;> rcases hB with hBX | hB'
  · rw [hAX, hBX]
    exact not_disjoint_iff.mpr ⟨hXne.choose, hXne.choose_spec, hXne.choose_spec⟩
  · rw [hAX]
    have hB𝒢 : B ∈ 𝒢 := (mem_sdiff.mp hB').1
    obtain ⟨P, hP, hdisjPB⟩ := hdisj_ex B hB𝒢
    have hPX : P ∪ X ∈ 𝒢 := hsub (mem_linkAt.mp hP).2
    intro hdisjXB
    exact hint hPX hB𝒢 (disjoint_union_left.mpr ⟨hdisjPB, hdisjXB⟩)
  · rw [hBX]
    have hA𝒢 : A ∈ 𝒢 := (mem_sdiff.mp hA').1
    obtain ⟨P, hP, hdisjPA⟩ := hdisj_ex A hA𝒢
    have hPX : P ∪ X ∈ 𝒢 := hsub (mem_linkAt.mp hP).2
    intro hdisjAX
    exact hint hPX hA𝒢 (disjoint_union_left.mpr ⟨hdisjPA, hdisjAX.symm⟩)
  · exact hint (mem_sdiff.mp hA').1 (mem_sdiff.mp hB').1

/-- **Exponential layer bound for maximal intersecting families.** If `𝒢` is maximal intersecting
with member sizes at most `m`, `(m : ℝ) < r`, and `𝒢₀ ⊆ 𝒢.filter (#· = d)`, then
`(#𝒢₀ : ℝ) ≤ r ^ d`. -/
theorem card_filter_eq_le_pow_of_isMaximalIntersecting {m d : ℕ} {r : ℝ}
    {𝒢 𝒢₀ : Finset (Finset α)} (h𝒢 : 𝒢.IsMaximalIntersecting)
    (hsz : ∀ G ∈ 𝒢, #G ≤ m) (hmr : (m : ℝ) < r)
    (h𝒢₀ : 𝒢₀ ⊆ 𝒢.filter (#· = d)) :
    (#𝒢₀ : ℝ) ≤ r ^ d := by
  by_contra! hlt
  have h𝒢₀ne : 𝒢₀.Nonempty := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hr_pos : 0 < r := hm_nonneg.trans_lt hmr
    exact card_pos.mp (by exact_mod_cast (pow_pos hr_pos d).trans hlt)
  obtain ⟨G₀, hG₀⟩ := h𝒢₀ne
  have hG₀𝒢 : G₀ ∈ 𝒢 := (mem_filter.mp (h𝒢₀ hG₀)).1
  have hG₀ne : G₀.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    apply h𝒢.intersecting hG₀𝒢 hG₀𝒢
    rw [hemp]
    exact disjoint_empty_left ∅
  have hm_ge1 : 1 ≤ m := hG₀ne.card_pos.trans_le (hsz G₀ hG₀𝒢)
  have hr_ge1 : 1 ≤ r := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    linarith
  have h𝒢₀_le : ∀ G ∈ 𝒢₀, #G ≤ d := fun G hG ↦ ((mem_filter.mp (h𝒢₀ hG)).2).le
  obtain ⟨X, hXd, hXsp⟩ := exists_linkAt_isRSpread_of_pow_lt_card hr_ge1 h𝒢₀_le hlt
  have h𝒢₀_sub : 𝒢₀ ⊆ 𝒢 := h𝒢₀.trans (filter_subset _ 𝒢)
  obtain ⟨hXne, hint_sdiff⟩ := intersecting_insert_sdiff_starAt_of_isRSpread
    h𝒢₀_sub h𝒢.intersecting hsz hmr hXsp
  obtain ⟨P, hP⟩ := hXsp.2.1
  have hPX_mem₀ : P ∪ X ∈ 𝒢₀ := (mem_linkAt.mp hP).2
  have hPX_mem : P ∪ X ∈ 𝒢 := h𝒢₀_sub hPX_mem₀
  have hPX_card : #(P ∪ X) = d := (mem_filter.mp (h𝒢₀ hPX_mem₀)).2
  have hXssub : X ⊂ P ∪ X := ssubset_iff_subset_ne.mpr
    ⟨subset_union_right, fun hEq ↦ by rw [← hEq] at hPX_card; omega⟩
  apply h𝒢.2.2 (P ∪ X) hPX_mem X hXssub
  intro A hA B hB
  rw [mem_coe, mem_insert] at hA hB
  rcases hA with hAX | hA' <;> rcases hB with hBX | hB'
  · rw [hAX, hBX]
    exact not_disjoint_iff.mpr ⟨hXne.choose, hXne.choose_spec, hXne.choose_spec⟩
  · rw [hAX]
    have hB𝒢 : B ∈ 𝒢 := mem_of_mem_erase hB'
    by_cases hXB : X ⊆ B
    · exact not_disjoint_iff.mpr ⟨hXne.choose, hXne.choose_spec, hXB hXne.choose_spec⟩
    · exact hint_sdiff (mem_coe.mpr (mem_insert_self X _))
        (mem_coe.mpr (mem_insert_of_mem (mem_sdiff.mpr ⟨hB𝒢, fun h ↦ hXB (mem_starAt.mp h).2⟩)))
  · rw [hBX]
    have hA𝒢 : A ∈ 𝒢 := mem_of_mem_erase hA'
    by_cases hXA : X ⊆ A
    · exact not_disjoint_iff.mpr ⟨hXne.choose, hXA hXne.choose_spec, hXne.choose_spec⟩
    · exact hint_sdiff
        (mem_coe.mpr (mem_insert_of_mem (mem_sdiff.mpr ⟨hA𝒢, fun h ↦ hXA (mem_starAt.mp h).2⟩)))
        (mem_coe.mpr (mem_insert_self X _))
  · exact h𝒢.intersecting (mem_of_mem_erase hA') (mem_of_mem_erase hB')

end MaximalIntersecting

/-! ### 4. Nontrivial witnesses -/

section Witnesses

private lemma isTransversal_triangle_fin_three_iff (T : Finset (Fin 3)) :
    ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).IsTransversal T ↔
      ((0 : Fin 3) ∈ T ∧ (1 : Fin 3) ∈ T) ∨
      ((1 : Fin 3) ∈ T ∧ (2 : Fin 3) ∈ T) ∨
      ((0 : Fin 3) ∈ T ∧ (2 : Fin 3) ∈ T) := by
  rw [isTransversal_iff]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, Finset.Nonempty, mem_inter]
  constructor
  · rintro ⟨⟨x, hxT, hx01⟩, ⟨y, hyT, hy12⟩, ⟨z, hzT, hz02⟩⟩
    rcases hx01 with rfl | rfl <;> rcases hy12 with rfl | rfl <;> rcases hz02 with rfl | rfl <;>
      first | exact Or.inl ⟨hxT, hyT⟩ | exact Or.inr (Or.inl ⟨hyT, hzT⟩) |
        exact Or.inr (Or.inr ⟨hxT, hzT⟩) | exact Or.inr (Or.inl ⟨hxT, hyT⟩) |
        exact Or.inl ⟨hzT, hxT⟩ | exact Or.inr (Or.inr ⟨hzT, hyT⟩)
  · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩)
    · exact ⟨⟨0, h0, by simp⟩, ⟨1, h1, by simp⟩, ⟨0, h0, by simp⟩⟩
    · exact ⟨⟨1, h1, by simp⟩, ⟨1, h1, by simp⟩, ⟨2, h2, by simp⟩⟩
    · exact ⟨⟨0, h0, by simp⟩, ⟨2, h2, by simp⟩, ⟨0, h0, by simp⟩⟩

private lemma transversalNum_triangle_fin_three_eq_two :
    ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).transversalNum = 2 := by
  refine le_antisymm ?_ ?_
  · have htr : ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).IsTransversal {0, 1} :=
      (isTransversal_triangle_fin_three_iff {0, 1}).mpr (Or.inl ⟨by simp, by simp⟩)
    simpa using htr.transversalNum_le
  · rw [le_transversalNum_iff]
    intro T hT
    rcases (isTransversal_triangle_fin_three_iff T).mp hT with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩
    · exact_mod_cast (by
        have : ({0, 1} : Finset (Fin 3)) ⊆ T := insert_subset h0 (singleton_subset_iff.mpr h1)
        simpa using card_le_card this : 2 ≤ #T)
    · exact_mod_cast (by
        have : ({1, 2} : Finset (Fin 3)) ⊆ T := insert_subset h1 (singleton_subset_iff.mpr h2)
        simpa using card_le_card this : 2 ≤ #T)
    · exact_mod_cast (by
        have : ({0, 2} : Finset (Fin 3)) ⊆ T := insert_subset h0 (singleton_subset_iff.mpr h2)
        simpa using card_le_card this : 2 ≤ #T)

/-- Concrete `[Nontrivial]` witnesses on `Fin 3` separating `transversalNum = 1` (the `2`-edge
star `{{0, 1}, {0, 2}}`) from `transversalNum = 2` (the triangle `{{0, 1}, {1, 2}, {0, 2}}`). -/
theorem exists_transversalNum_eq_one_and_two_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ ℱ₁ ℱ₂ : Finset (Finset (Fin 3)),
        ℱ₁.transversalNum = 1 ∧ ℱ₂.transversalNum = 2 := by
  let ℱ₁ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  let ℱ₂ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  refine ⟨inferInstance, ℱ₁, ℱ₂, ?_, transversalNum_triangle_fin_three_eq_two⟩
  rw [transversalNum_eq_one_iff ⟨{0, 1}, by simp [ℱ₁]⟩ (by decide)]
  exact ⟨0, fun A hA ↦ by
    simp only [ℱ₁, mem_coe, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl <;> simp⟩

/-- Concrete `[Nontrivial]` witness on `Fin 3`: the triangle `{{0, 1}, {1, 2}, {0, 2}}` is a
minimal `2`-transversal family attaining Bollobás's bound `#ℱ = 3 = 2 + 1`. -/
theorem exists_isMinimalTransversalFamily_two_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ ℱ : Finset (Finset (Fin 3)),
        ℱ.IsMinimalTransversalFamily 2 ∧ #ℱ = 3 := by
  let ℱ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  refine ⟨inferInstance, ℱ, ⟨transversalNum_triangle_fin_three_eq_two, fun ℱ' hssub ↦ ?_⟩,
    by decide⟩
  by_cases hne : ℱ'.Nonempty
  · obtain ⟨E, hE, hEnot⟩ := exists_of_ssubset hssub
    have hstar : (ℱ' : Set (Finset (Fin 3))).IsStarFamily := by
      simp only [ℱ, mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl | rfl
      · refine ⟨2, fun A hA ↦ ?_⟩
        have hA' := mem_coe.mp (hssub.subset (mem_coe.mp hA))
        simp only [ℱ, mem_insert, mem_singleton] at hA'
        rcases hA' with rfl | rfl | rfl
        · exact absurd (mem_coe.mp hA) hEnot
        · simp
        · simp
      · refine ⟨0, fun A hA ↦ ?_⟩
        have hA' := mem_coe.mp (hssub.subset (mem_coe.mp hA))
        simp only [ℱ, mem_insert, mem_singleton] at hA'
        rcases hA' with rfl | rfl | rfl
        · simp
        · exact absurd (mem_coe.mp hA) hEnot
        · simp
      · refine ⟨1, fun A hA ↦ ?_⟩
        have hA' := mem_coe.mp (hssub.subset (mem_coe.mp hA))
        simp only [ℱ, mem_insert, mem_singleton] at hA'
        rcases hA' with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd (mem_coe.mp hA) hEnot
    have h0 : ∅ ∉ ℱ' := fun hm ↦ by
      have hm' := hssub.subset hm
      simp only [ℱ, mem_insert, mem_singleton] at hm'
      rcases hm' with hm' | hm' | hm' <;> exact absurd hm' (by decide)
    rw [(transversalNum_eq_one_iff hne h0).mpr hstar]
    norm_num
  · rw [not_nonempty_iff_eq_empty.mp hne, transversalNum_empty]
    norm_num

/-- Concrete `[Nontrivial]` negative witness on `Fin 3` for `Finset.IsMinimalTransversalFamily`:
`{{0, 1}, {1, 2}, {0, 2}, {0, 1, 2}}` has transversal number `2` yet is not minimal `2`-transversal
because removing `{0, 1, 2}` leaves `{{0, 1}, {1, 2}, {0, 2}}`, which still has transversal
number `2`. -/
theorem exists_not_isMinimalTransversalFamily_two_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ ℱ' : Finset (Finset (Fin 3)),
        ℱ'.transversalNum = 2 ∧ ¬ ℱ'.IsMinimalTransversalFamily 2 := by
  let ℱ₀ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  let ℱ' : Finset (Finset (Fin 3)) := insert {0, 1, 2} ℱ₀
  have htau' : ℱ'.transversalNum = 2 := by
    refine le_antisymm ?_
      (transversalNum_triangle_fin_three_eq_two ▸ transversalNum_mono (subset_insert {0, 1, 2} ℱ₀))
    have htr : ℱ'.IsTransversal {0, 1} := fun A hA ↦ by
      rcases mem_insert.mp hA with rfl | hA0
      · exact ⟨0, by decide⟩
      · exact ((isTransversal_triangle_fin_three_iff {0, 1}).mpr (Or.inl ⟨by simp, by simp⟩)) A hA0
    simpa using htr.transversalNum_le
  refine ⟨inferInstance, ℱ', htau', fun hmin ↦ ?_⟩
  have hssub : ℱ₀ ⊂ ℱ' := ssubset_insert (by decide : ({0, 1, 2} : Finset (Fin 3)) ∉ ℱ₀)
  have hlt := hmin.2 ℱ₀ hssub
  rw [transversalNum_triangle_fin_three_eq_two] at hlt
  exact lt_irrefl (2 : ℕ∞) hlt

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 3` for
`Finset.IsMaximalIntersecting`: the triangle `{{0, 1}, {1, 2}, {0, 2}}` is maximal intersecting,
whereas the `2`-edge star `{{0, 1}, {0, 2}}` is intersecting and an antichain yet not maximal
intersecting. -/
theorem exists_isMaximalIntersecting_and_not_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ 𝒢₁ 𝒢₂ : Finset (Finset (Fin 3)),
        𝒢₁.IsMaximalIntersecting ∧
        (𝒢₂ : Set (Finset (Fin 3))).Intersecting ∧
        IsAntichain (· ⊆ ·) (𝒢₂ : Set (Finset (Fin 3))) ∧
        ¬ 𝒢₂.IsMaximalIntersecting := by
  let 𝒢₁ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  let 𝒢₂ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  have h₁_int : (𝒢₁ : Set (Finset (Fin 3))).Intersecting := by
    intro A hA B hB
    simp only [𝒢₁, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide
  have h₁_anti : IsAntichain (· ⊆ ·) (𝒢₁ : Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    simp only [𝒢₁, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))) (by decide)
    · exact hne rfl
    · exact absurd (hsub (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))) (by decide)
    · exact hne rfl
  have h₂_int : (𝒢₂ : Set (Finset (Fin 3))).Intersecting := by
    intro A hA B hB
    simp only [𝒢₂, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
  have h₂_anti : IsAntichain (· ⊆ ·) (𝒢₂ : Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    simp only [𝒢₂, mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))) (by decide)
    · exact hne rfl
  refine ⟨inferInstance, 𝒢₁, 𝒢₂, ⟨h₁_int, h₁_anti, fun B hB A hAB hint ↦ ?_⟩,
    h₂_int, h₂_anti, fun hmax ↦ ?_⟩
  · have hA1 : #A ≤ 1 := by
      have hB2 : #B = 2 := by
        simp only [𝒢₁, mem_insert, mem_singleton] at hB
        rcases hB with rfl | rfl | rfl <;> decide
      have := card_lt_card hAB
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA1 with hA0 | hA1'
    · rw [card_eq_zero.mp hA0] at hint
      have hmem0 : (∅ : Finset (Fin 3)) ∈ insert (∅ : Finset (Fin 3)) (𝒢₁.erase B) :=
        mem_insert_self _ _
      exact hint hmem0 hmem0 (disjoint_empty_left ∅)
    · obtain ⟨x, hx⟩ := card_eq_one.mp hA1'
      have hxB : x ∈ B := hAB.subset (hx ▸ mem_singleton_self x)
      subst hx
      have hdisj_ex : ∃ C ∈ 𝒢₁.erase B, Disjoint {x} C := by
        simp only [𝒢₁, mem_insert, mem_singleton] at hB
        rcases hB with rfl | rfl | rfl <;> fin_cases x
        · exact ⟨{1, 2}, by decide, by decide⟩
        · exact ⟨{0, 2}, by decide, by decide⟩
        · exact absurd hxB (by decide)
        · exact absurd hxB (by decide)
        · exact ⟨{0, 2}, by decide, by decide⟩
        · exact ⟨{0, 1}, by decide, by decide⟩
        · exact ⟨{1, 2}, by decide, by decide⟩
        · exact absurd hxB (by decide)
        · exact ⟨{0, 1}, by decide, by decide⟩
      obtain ⟨C, hC, hdisj⟩ := hdisj_ex
      exact hint (mem_coe.mpr (mem_insert_self _ _)) (mem_coe.mpr (mem_insert_of_mem hC)) hdisj
  · refine hmax.2.2 {0, 1} (by simp [𝒢₂]) {0} (by decide) ?_
    intro A hA B hB
    have hA' : A = {0} ∨ A = {0, 2} := by
      simpa [𝒢₂, show 𝒢₂.erase {0, 1} = {{0, 2}} by decide] using hA
    have hB' : B = {0} ∨ B = {0, 2} := by
      simpa [𝒢₂, show 𝒢₂.erase {0, 1} = {{0, 2}} by decide] using hB
    rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl <;> decide

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 4` for
`Finset.FamilyIsomorphic`: `{{0, 1}, {0, 2}}` and `{{1, 0}, {1, 2}}` are isomorphic via
`Equiv.swap 0 1`, whereas `{{0, 1}, {0, 2}}` and `{{0, 1}, {2, 3}}` (both `2`-uniform of
cardinality `2`) are not isomorphic. -/
theorem exists_familyIsomorphic_and_not_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ ℱ₁ ℱ₂ ℱ₃ : Finset (Finset (Fin 4)),
        FamilyIsomorphic ℱ₁ ℱ₂ ∧ ¬ FamilyIsomorphic ℱ₁ ℱ₃ := by
  let ℱ₁ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
  let ℱ₂ : Finset (Finset (Fin 4)) := {{1, 0}, {1, 2}}
  let ℱ₃ : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
  refine ⟨inferInstance, ℱ₁, ℱ₂, ℱ₃, ⟨Equiv.swap 0 1, ?_⟩, fun h ↦ ?_⟩
  · ext B
    simp only [ℱ₁, ℱ₂, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨A, rfl | rfl, rfl⟩
      · left; ext x; fin_cases x <;> decide
      · right; ext x; fin_cases x <;> decide
    · rintro (rfl | rfl)
      · exact ⟨{0, 1}, Or.inl rfl, by ext x; fin_cases x <;> decide⟩
      · exact ⟨{0, 2}, Or.inr rfl, by ext x; fin_cases x <;> decide⟩
  · have hint₁ : (ℱ₁ : Set (Finset (Fin 4))).Intersecting := by
      intro A hA B hB
      simp only [ℱ₁, mem_coe, mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
    have hint₃ : (ℱ₃ : Set (Finset (Fin 4))).Intersecting := h.intersecting_iff.mp hint₁
    have h01 : ({0, 1} : Finset (Fin 4)) ∈ ℱ₃ := by simp [ℱ₃]
    have h23 : ({2, 3} : Finset (Fin 4)) ∈ ℱ₃ := by simp [ℱ₃]
    exact hint₃ h01 h23 (by decide)

end Witnesses

end Finset
