module

public import PaperLib.Combinatorics.Hypergraph.IntersectingFourPartite

/-!
# Five-Partite Intersecting Projections and Fiber Counting

This module collects paper-independent tools for intersecting `5`-partite `5`-uniform hypergraphs
(`Hypergraph.IsPartiteWith`) over `Fin 5` matching projections: permutation invariance of
`IsPartiteWith.partVertex`, coordinate intersection between hyperedges, `Fin 5` tuple fiber and
multiplicity counting (`Hypergraph.fiveTupleFiber`, `Hypergraph.fiveTupleMulti`), and tail/base
intersection inequalities for `5` hyperedges with pairwise disjoint projections onto parts `0` and
`1`. All results are proved under standard Lean axioms.

## Main declarations

- `Hypergraph.IsPartiteWith.partVertex_perm`,
  `Hypergraph.IsPartiteWith.partVertex_perm_swap_of_ne`,
  `Hypergraph.IsPartiteWith.exists_partVertex_eq_of_inter`: permutation and intersection behavior of
  `IsPartiteWith.partVertex`.
- `Hypergraph.fiveTupleFiber`, `Hypergraph.fiveTupleMulti`,
  `Hypergraph.pairwiseDisjoint_fiveTupleFiber`, `Hypergraph.sum_fiveTupleFiber_card_le`,
  `Hypergraph.sum_fiveTupleFiber_card_image`, `Hypergraph.card_fiveTupleMulti_mul_le_five`,
  `Hypergraph.card_image_le_three_of_two_le_fiveTupleMulti_two`,
  `Hypergraph.image_card_le_two_of_fiveTupleMulti_two_three`,
  `Hypergraph.image_card_le_two_of_four_le_fiveTupleFiber`,
  `Hypergraph.exists_image_card_le_two_of_pairwise`: `Fin 5` tuple fiber and image-size
  combinatorics.
- `Hypergraph.IsPartiteWith.hit_base_of_inter_five`,
  `Hypergraph.IsPartiteWith.inter_fin5_contradiction`,
  `Hypergraph.IsPartiteWith.three_le_card_tail_hits_five`,
  `Hypergraph.IsPartiteWith.card_le_two_of_miss_tail_five`,
  `Hypergraph.IsPartiteWith.pairwise_tail_eq_five`,
  `Hypergraph.IsPartiteWith.three_le_add_fiveTupleFiber_card_five`: tail and base intersection
  bounds for `5`-partite intersecting hypergraphs.

## References

* Patrick White, *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
  number two*, arXiv:2609.14281 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section PartitionIntersection

variable {V : Type*}

/-- Permuting part indices via `σ` transports `partVertex` by evaluating at `σ k`. -/
theorem IsPartiteWith.partVertex_perm {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (σ : Equiv.Perm (Fin r)) {e : Set V} (he : e ∈ E(H)) (k : Fin r) :
    (hP.perm σ).partVertex he k = hP.partVertex he (σ k) :=
  (hP.perm σ).partVertex_eq_of_mem he (hP.partVertex_mem_edge he (σ k))
    (hP.partVertex_mem_part he (σ k))

/-- Swapping two parts `a` and `b` distinct from `k` fixes `partVertex · k`. -/
theorem IsPartiteWith.partVertex_perm_swap_of_ne {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {a b k : Fin r} (ha : k ≠ a) (hb : k ≠ b)
    {e : Set V} (he : e ∈ E(H)) :
    (hP.perm (Equiv.swap a b)).partVertex he k = hP.partVertex he k := by
  rw [hP.partVertex_perm, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Any two hyperedges of an intersecting `r`-partite hypergraph agree on some part `i : Fin r`. -/
theorem IsPartiteWith.exists_partVertex_eq_of_inter {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {g₁ g₂ : Set V} (hg₁ : g₁ ∈ E(H)) (hg₂ : g₂ ∈ E(H)) :
    ∃ i : Fin r, hP.partVertex hg₁ i = hP.partVertex hg₂ i := by
  obtain ⟨v, hv₁, hv₂⟩ := hinter.exists_mem_set hg₁ hg₂
  have hvV : v ∈ ⋃ i, P i := hP.iUnion_eq ▸ H.mem_vertexSet_of_mem_edgeSet hg₁ hv₁
  obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvV
  exact ⟨i, (hP.partVertex_eq_of_mem hg₁ hv₁ hvi).trans
    (hP.partVertex_eq_of_mem hg₂ hv₂ hvi).symm⟩

end PartitionIntersection

section TupleFibers

/-- Fiber `{t : Fin 5 | u t = y}` of a `5`-tuple `u : Fin 5 → α` at `y : α`. -/
def fiveTupleFiber {α : Type*} [DecidableEq α] (u : Fin 5 → α) (y : α) : Finset (Fin 5) :=
  Finset.univ.filter fun t ↦ u t = y

/-- Definitional unfolding of `Hypergraph.fiveTupleFiber`. -/
lemma fiveTupleFiber_def {α : Type*} [DecidableEq α] (u : Fin 5 → α) (y : α) :
    fiveTupleFiber u y = Finset.univ.filter fun t ↦ u t = y := by rfl

/-- Membership characterization for `Hypergraph.fiveTupleFiber`. -/
@[simp, grind =]
lemma mem_fiveTupleFiber_iff {α : Type*} [DecidableEq α] {u : Fin 5 → α} {y : α} {t : Fin 5} :
    t ∈ fiveTupleFiber u y ↔ u t = y := by
  simp [fiveTupleFiber]

/-- Set of values `y` in the image of `u : Fin 5 → α` whose fiber has cardinality at least `k`. -/
def fiveTupleMulti {α : Type*} [DecidableEq α] (u : Fin 5 → α) (k : ℕ) : Finset α :=
  (Finset.univ.image u).filter fun y ↦ k ≤ (fiveTupleFiber u y).card

/-- Definitional unfolding of `Hypergraph.fiveTupleMulti`. -/
lemma fiveTupleMulti_def {α : Type*} [DecidableEq α] (u : Fin 5 → α) (k : ℕ) :
    fiveTupleMulti u k = (Finset.univ.image u).filter fun y ↦ k ≤ (fiveTupleFiber u y).card := by
  rfl

/-- Membership characterization for `Hypergraph.fiveTupleMulti`. -/
@[simp, grind =]
lemma mem_fiveTupleMulti_iff {α : Type*} [DecidableEq α] {u : Fin 5 → α} {k : ℕ} {y : α} :
    y ∈ fiveTupleMulti u k ↔ y ∈ Finset.univ.image u ∧ k ≤ (fiveTupleFiber u y).card := by
  simp [fiveTupleMulti]

/-- Fibers of `u : Fin 5 → α` over distinct values in `S` are pairwise disjoint. -/
theorem pairwiseDisjoint_fiveTupleFiber {α : Type*} [DecidableEq α]
    (u : Fin 5 → α) (S : Finset α) :
    (S : Set α).PairwiseDisjoint (fiveTupleFiber u) := fun _ _ _ _ hne ↦ by
  rw [Function.onFun, Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [mem_fiveTupleFiber_iff] at ht₁ ht₂
  exact hne (ht₁.symm.trans ht₂)

/-- The sum of fiber cardinalities of `u : Fin 5 → α` over any finite subset `S` is at most `5`. -/
theorem sum_fiveTupleFiber_card_le {α : Type*} [DecidableEq α] (u : Fin 5 → α) (S : Finset α) :
    ∑ y ∈ S, (fiveTupleFiber u y).card ≤ 5 := by
  calc ∑ y ∈ S, (fiveTupleFiber u y).card = (S.biUnion (fiveTupleFiber u)).card :=
        (Finset.card_biUnion (pairwiseDisjoint_fiveTupleFiber u S)).symm
    _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ _
    _ = 5 := Fintype.card_fin 5

/-- The sum of fiber cardinalities of `u : Fin 5 → α` over its full image equals `5`. -/
theorem sum_fiveTupleFiber_card_image {α : Type*} [DecidableEq α] (u : Fin 5 → α) :
    ∑ y ∈ Finset.univ.image u, (fiveTupleFiber u y).card = 5 := by
  have huniv : (Finset.univ.image u).biUnion (fiveTupleFiber u) = Finset.univ := by
    ext t; simp
  rw [← Finset.card_biUnion (pairwiseDisjoint_fiveTupleFiber u _), huniv, Finset.card_univ,
    Fintype.card_fin]

/-- Counting bound `(fiveTupleMulti u k).card * k ≤ 5`. -/
theorem card_fiveTupleMulti_mul_le_five {α : Type*} [DecidableEq α] (u : Fin 5 → α) (k : ℕ) :
    (fiveTupleMulti u k).card * k ≤ 5 := by
  calc (fiveTupleMulti u k).card * k = ∑ _ ∈ fiveTupleMulti u k, k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ fiveTupleMulti u k, (fiveTupleFiber u y).card :=
        Finset.sum_le_sum fun y hy ↦ (mem_fiveTupleMulti_iff.mp hy).2
    _ ≤ 5 := sum_fiveTupleFiber_card_le u (fiveTupleMulti u k)

/-- If at least `2` values of `u : Fin 5 → α` occur with multiplicity `≥ 2`, the image of `u` has
cardinality at most `3`. -/
theorem card_image_le_three_of_two_le_fiveTupleMulti_two {α : Type*} [DecidableEq α]
    (u : Fin 5 → α) (h : 2 ≤ (fiveTupleMulti u 2).card) : (Finset.univ.image u).card ≤ 3 := by
  have hsub : fiveTupleMulti u 2 ⊆ Finset.univ.image u := Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hsub (f := fun y ↦ (fiveTupleFiber u y).card)
  rw [sum_fiveTupleFiber_card_image u] at hsplit
  have hM : (fiveTupleMulti u 2).card * 2 ≤ ∑ y ∈ fiveTupleMulti u 2, (fiveTupleFiber u y).card :=
    by
      calc (fiveTupleMulti u 2).card * 2 = ∑ _ ∈ fiveTupleMulti u 2, 2 := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ fiveTupleMulti u 2, (fiveTupleFiber u y).card :=
            Finset.sum_le_sum fun y hy ↦ (mem_fiveTupleMulti_iff.mp hy).2
  have hR : ((Finset.univ.image u) \ fiveTupleMulti u 2).card ≤
      ∑ y ∈ (Finset.univ.image u) \ fiveTupleMulti u 2, (fiveTupleFiber u y).card := by
    calc ((Finset.univ.image u) \ fiveTupleMulti u 2).card
          = ∑ _ ∈ (Finset.univ.image u) \ fiveTupleMulti u 2, 1 := by simp
      _ ≤ ∑ y ∈ (Finset.univ.image u) \ fiveTupleMulti u 2, (fiveTupleFiber u y).card :=
          Finset.sum_le_sum fun y hy ↦ by
            obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hy).1
            exact Finset.card_pos.mpr ⟨t, by simp⟩
  have hcard_eq : (Finset.univ.image u).card =
      ((Finset.univ.image u) \ fiveTupleMulti u 2).card + (fiveTupleMulti u 2).card :=
    (Finset.card_sdiff_add_card_eq_card hsub).symm
  omega

/-- If at least `2` values of `u : Fin 5 → α` occur twice and some value `z₀` occurs at least `3`
times, then the image of `u` has cardinality at most `2`. -/
theorem image_card_le_two_of_fiveTupleMulti_two_three {α : Type*} [DecidableEq α]
    (u : Fin 5 → α) (h2 : 2 ≤ (fiveTupleMulti u 2).card) {z₀ : α}
    (hz₀ : z₀ ∈ fiveTupleMulti u 3) :
    (Finset.univ.image u).card ≤ 2 := by
  have hz₀_mem : z₀ ∈ Finset.univ.image u := (mem_fiveTupleMulti_iff.mp hz₀).1
  have h3 : 3 ≤ (fiveTupleFiber u z₀).card := (mem_fiveTupleMulti_iff.mp hz₀).2
  have hhz0 : z₀ ∈ fiveTupleMulti u 2 := mem_fiveTupleMulti_iff.mpr ⟨hz₀_mem, by omega⟩
  obtain ⟨z₁, hz₁, hne⟩ : ∃ z₁ ∈ fiveTupleMulti u 2, z₁ ≠ z₀ := by
    by_contra! hall
    have hle1 : (fiveTupleMulti u 2).card ≤ 1 :=
      (Finset.card_le_card fun z hz ↦ Finset.mem_singleton.mpr (hall z hz)).trans_eq
        (Finset.card_singleton _)
    omega
  have h2' : 2 ≤ (fiveTupleFiber u z₁).card := (mem_fiveTupleMulti_iff.mp hz₁).2
  have hdisj : Disjoint (fiveTupleFiber u z₀) (fiveTupleFiber u z₁) :=
    pairwiseDisjoint_fiveTupleFiber u (fiveTupleMulti u 2) hhz0 hz₁ hne.symm
  have hle5 : (fiveTupleFiber u z₀ ∪ fiveTupleFiber u z₁).card ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  rw [Finset.card_union_of_disjoint hdisj] at hle5
  have huniv : fiveTupleFiber u z₀ ∪ fiveTupleFiber u z₁ = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]; omega)
  have him : Finset.univ.image u ⊆ {z₀, z₁} := fun y hy ↦ by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ t) with ht0 | ht1 <;>
      simp [mem_fiveTupleFiber_iff.mp ‹_›]
  exact (Finset.card_le_card him).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- If some value `y` has fiber cardinality at least `4` under `u : Fin 5 → α`, then the image of
`u` has cardinality at most `2`. -/
theorem image_card_le_two_of_four_le_fiveTupleFiber {α : Type*} [DecidableEq α]
    (u : Fin 5 → α) {y : α} (hy : 4 ≤ (fiveTupleFiber u y).card) :
    (Finset.univ.image u).card ≤ 2 := by
  have hcomp : (Finset.univ \ fiveTupleFiber u y).card + (fiveTupleFiber u y).card = 5 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (by omega : (Finset.univ \ fiveTupleFiber u y).card ≤ 1) with h0 | h1
  · have heq : Finset.univ \ fiveTupleFiber u y = ∅ := Finset.card_eq_zero.mp h0
    have him : Finset.univ.image u ⊆ {y} := fun z hz ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
      have ht : t ∈ fiveTupleFiber u y := by
        by_contra hnt
        exact Finset.notMem_empty _ (heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnt⟩)
      simp [mem_fiveTupleFiber_iff.mp ht]
    exact (Finset.card_le_card him).trans (by simp)
  · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
    have him : Finset.univ.image u ⊆ {y, u t₀} := fun z hz ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
      by_cases hty : u t = y
      · simp [hty]
      · have hmem : t ∈ Finset.univ \ fiveTupleFiber u y :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by simp [hty]⟩
        rw [ht₀, Finset.mem_singleton] at hmem
        simp [hmem]
    exact (Finset.card_le_card him).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- If three `5`-tuples `c, d, e : Fin 5 → α` pairwise agree in at least one coordinate for every
pair `s, t : Fin 5`, then at least one of `c, d, e` takes at most `2` distinct values. -/
theorem exists_image_card_le_two_of_pairwise {α : Type*} [DecidableEq α]
    (c d e : Fin 5 → α) (hpw : ∀ s t : Fin 5, c s = c t ∨ d s = d t ∨ e s = e t) :
    (Finset.univ.image c).card ≤ 2 ∨
    (Finset.univ.image d).card ≤ 2 ∨
    (Finset.univ.image e).card ≤ 2 := by
  by_contra! hgt
  obtain ⟨hc3, hd3, he3⟩ := hgt
  have hex : ∃ y₀ ∈ Finset.univ.image c, (fiveTupleFiber c y₀).card < 2 := by
    by_contra! hall
    have h6 : 6 ≤ ∑ y ∈ Finset.univ.image c, (fiveTupleFiber c y).card := by
      calc 6 ≤ (Finset.univ.image c).card * 2 := by omega
        _ = ∑ _ ∈ Finset.univ.image c, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ Finset.univ.image c, (fiveTupleFiber c y).card := Finset.sum_le_sum hall
    rw [sum_fiveTupleFiber_card_image c] at h6
    omega
  obtain ⟨y₀, hy₀, hfib_lt⟩ := hex
  obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.mp hy₀
  have hfib_eq : fiveTupleFiber c (c s₀) = {s₀} := by
    have hpos : 0 < (fiveTupleFiber c (c s₀)).card := Finset.card_pos.mpr ⟨s₀, by simp⟩
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (by omega : (fiveTupleFiber c (c s₀)).card = 1)
    have hs_eq : s₀ = t := Finset.mem_singleton.mp (ht ▸ (by simp : s₀ ∈ fiveTupleFiber c (c s₀)))
    exact hs_eq ▸ ht
  have hde : ∀ t : Fin 5, d t = d s₀ ∨ e t = e s₀ := fun t ↦ by
    by_cases hts : t = s₀
    · subst hts; exact Or.inl rfl
    · have hcn : c t ≠ c s₀ := fun heq ↦ by
        have ht : t ∈ fiveTupleFiber c (c s₀) := mem_fiveTupleFiber_iff.mpr heq
        rw [hfib_eq, Finset.mem_singleton] at ht
        exact hts ht
      exact (hpw t s₀).resolve_left hcn
  let A := (Finset.univ.erase s₀).filter fun t ↦ d t ≠ d s₀
  let B := (Finset.univ.erase s₀).filter fun t ↦ e t ≠ e s₀
  have hA2 : 2 ≤ A.card := by
    have him : Finset.univ.image d ⊆ insert (d s₀) (A.image d) := fun y hy ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases hdt : d t = d s₀
      · simp [hdt]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ hdt (congrArg d h), Finset.mem_univ t⟩, hdt⟩, rfl⟩)
    have hcard := (Finset.card_le_card him).trans (Finset.card_insert_le _ _)
    have hAim := Finset.card_image_le (f := d) (s := A)
    omega
  have hB2 : 2 ≤ B.card := by
    have him : Finset.univ.image e ⊆ insert (e s₀) (B.image e) := fun y hy ↦ by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
      by_cases het : e t = e s₀
      · simp [het]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ het (congrArg e h), Finset.mem_univ t⟩, het⟩, rfl⟩)
    have hcard := (Finset.card_le_card him).trans (Finset.card_insert_le _ _)
    have hBim := Finset.card_image_le (f := e) (s := B)
    omega
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun t htA htB ↦
    (hde t).elim (Finset.mem_filter.mp htA).2 (Finset.mem_filter.mp htB).2
  have hAB_sub : A ∪ B ⊆ Finset.univ.erase s₀ :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hAB_card : (A ∪ B).card ≤ 4 :=
    (Finset.card_le_card hAB_sub).trans (by simp [Finset.card_erase_of_mem])
  rw [Finset.card_union_of_disjoint hdisj] at hAB_card
  have hAeq : A.card = 2 := by omega
  have hBeq : B.card = 2 := by omega
  have hAB_eq : A ∪ B = Finset.univ.erase s₀ :=
    Finset.eq_of_subset_of_card_le hAB_sub
      (by rw [Finset.card_union_of_disjoint hdisj, hAeq, hBeq]; simp [Finset.card_erase_of_mem])
  have hcab : ∀ a ∈ A, ∀ b ∈ B, c a = c b := fun a ha b hb ↦ by
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj ha
    have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    have hea : e a = e s₀ := by_contra fun hne ↦ haB (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ha).1, hne⟩)
    have hdb : d b = d s₀ := by_contra fun hne ↦ hbA (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hb).1, hne⟩)
    exact (hpw a b).resolve_right (not_or.mpr
      ⟨hdb.symm ▸ (Finset.mem_filter.mp ha).2, (hea.symm ▸ (Finset.mem_filter.mp hb).2).symm⟩)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hconst : ∀ t ∈ Finset.univ.erase s₀, c t = c a₀ := fun t ht ↦ by
    rcases Finset.mem_union.mp (hAB_eq ▸ ht) with htA | htB
    · exact (hcab t htA b₀ hb₀).trans (hcab a₀ ha₀ b₀ hb₀).symm
    · exact (hcab a₀ ha₀ t htB).symm
  have him_c : Finset.univ.image c ⊆ {c s₀, c a₀} := fun y hy ↦ by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hy
    by_cases hts : t = s₀
    · simp [hts]
    · simp [hconst t (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩)]
  have hle2 : (Finset.univ.image c).card ≤ 2 :=
    (Finset.card_le_card him_c).trans ((Finset.card_insert_le _ _).trans (by simp))
  omega

end TupleFibers

section TailAndBaseHits

variable {V : Type*}

/-- If two edges `g₁, g₂` of an intersecting `5`-partite hypergraph miss one another in parts
`2, 3, 4`, then they agree on part `0` or part `1`. -/
theorem IsPartiteWith.hit_base_of_inter_five {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {g₁ g₂ : Set V} (hg₁ : g₁ ∈ E(H)) (hg₂ : g₂ ∈ E(H))
    (h2 : hP.partVertex hg₁ 2 ≠ hP.partVertex hg₂ 2)
    (h3 : hP.partVertex hg₁ 3 ≠ hP.partVertex hg₂ 3)
    (h4 : hP.partVertex hg₁ 4 ≠ hP.partVertex hg₂ 4) :
    hP.partVertex hg₁ 0 = hP.partVertex hg₂ 0 ∨ hP.partVertex hg₁ 1 = hP.partVertex hg₂ 1 := by
  obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter hg₁ hg₂
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi
  · exact absurd hi h2
  · exact absurd hi h3
  · exact absurd hi h4

/-- No two edges of an intersecting `5`-partite hypergraph can differ in all five parts. -/
theorem IsPartiteWith.inter_fin5_contradiction {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {g₁ g₂ : Set V} (hg₁ : g₁ ∈ E(H)) (hg₂ : g₂ ∈ E(H))
    (h0 : hP.partVertex hg₁ 0 ≠ hP.partVertex hg₂ 0)
    (h1 : hP.partVertex hg₁ 1 ≠ hP.partVertex hg₂ 1)
    (h2 : hP.partVertex hg₁ 2 ≠ hP.partVertex hg₂ 2)
    (h3 : hP.partVertex hg₁ 3 ≠ hP.partVertex hg₂ 3)
    (h4 : hP.partVertex hg₁ 4 ≠ hP.partVertex hg₂ 4) : False := by
  obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter hg₁ hg₂
  fin_cases i <;> contradiction

/-- Given `5` edges `f : Fin 5 → Set V` injective in parts `0` and `1`, every edge `g ∈ E(H)`
intersects at least `3` of them in parts `2, 3, 4`. -/
theorem IsPartiteWith.three_le_card_tail_hits_five [DecidableEq V] {H : Hypergraph V}
    {P : Fin 5 → Set V} (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {g : Set V} (hg : g ∈ E(H)) :
    3 ≤ (Finset.univ.filter fun t : Fin 5 ↦
      hP.partVertex (hf t) 2 = hP.partVertex hg 2 ∨
      hP.partVertex (hf t) 3 = hP.partVertex hg 3 ∨
      hP.partVertex (hf t) 4 = hP.partVertex hg 4).card := by
  let S₀ := Finset.univ.filter fun t : Fin 5 ↦ hP.partVertex (hf t) 0 = hP.partVertex hg 0
  let S₁ := Finset.univ.filter fun t : Fin 5 ↦ hP.partVertex (hf t) 1 = hP.partVertex hg 1
  have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    exact hx₀ (hs.trans ht.symm)
  have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    exact hx₁ (hs.trans ht.symm)
  have hcomp : (Finset.univ \ (S₀ ∪ S₁)).card + (S₀ ∪ S₁).card = 5 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hsubU := Finset.card_union_le S₀ S₁
  have hS3 : 3 ≤ (Finset.univ \ (S₀ ∪ S₁)).card := by omega
  refine hS3.trans (Finset.card_le_card fun t ht ↦ ?_)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, S₀, S₁,
    Finset.mem_filter, true_and, not_or] at ht
  obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter (hf t) hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i
  · exact absurd hi ht.1
  · exact absurd hi ht.2
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

/-- Any subset `S : Finset (Fin 5)` of base-disjoint edges all missing `g` in parts `2, 3, 4` has
cardinality at most `2`, and if `2 ≤ S.card` then `g` meets `S` in both part `0` and part `1`. -/
theorem IsPartiteWith.card_le_two_of_miss_tail_five {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {g : Set V} (hg : g ∈ E(H)) {S : Finset (Fin 5)}
    (hmiss : ∀ t ∈ S,
      hP.partVertex (hf t) 2 ≠ hP.partVertex hg 2 ∧
      hP.partVertex (hf t) 3 ≠ hP.partVertex hg 3 ∧
      hP.partVertex (hf t) 4 ≠ hP.partVertex hg 4) :
    S.card ≤ 2 ∧
      (2 ≤ S.card →
        (∃ t ∈ S, hP.partVertex hg 0 = hP.partVertex (hf t) 0) ∧
        (∃ t ∈ S, hP.partVertex hg 1 = hP.partVertex (hf t) 1)) := by
  classical
  let S₀ := S.filter fun t ↦ hP.partVertex (hf t) 0 = hP.partVertex hg 0
  let S₁ := S.filter fun t ↦ hP.partVertex (hf t) 1 = hP.partVertex hg 1
  have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦
    hx₀ ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
  have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦
    hx₁ ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
  have hsub : S ⊆ S₀ ∪ S₁ := fun t ht ↦ by
    obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter (hf t) hg
    have hm := hmiss t ht
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hi⟩)
    · exact absurd hi hm.1
    · exact absurd hi hm.2.1
    · exact absurd hi hm.2.2
  have hU := (Finset.card_le_card hsub).trans (Finset.card_union_le S₀ S₁)
  refine ⟨hU.trans (Nat.add_le_add hS₀ hS₁), fun hge2 ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  simp only [S₀, S₁, Finset.mem_filter] at ht₀ ht₁
  exact ⟨⟨t₀, ht₀.1, ht₀.2.symm⟩, ⟨t₁, ht₁.1, ht₁.2.symm⟩⟩

/-- Any two of the `5` base-disjoint edges `f s, f t` agree in part `2`, `3`, or `4`. -/
theorem IsPartiteWith.pairwise_tail_eq_five {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1)) (s t : Fin 5) :
    hP.partVertex (hf s) 2 = hP.partVertex (hf t) 2 ∨
    hP.partVertex (hf s) 3 = hP.partVertex (hf t) 3 ∨
    hP.partVertex (hf s) 4 = hP.partVertex (hf t) 4 := by
  by_cases hst : s = t
  · subst hst; exact Or.inl rfl
  · obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter (hf s) (hf t)
    fin_cases i
    · exact absurd (hx₀ hi) hst
    · exact absurd (hx₁ hi) hst
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

/-- If `g` avoids `f t` in part `2` for every `t : Fin 5`, then its fibers in parts `3` and `4`
have cardinalities summing to at least `3`. -/
theorem IsPartiteWith.three_le_add_fiveTupleFiber_card_five [DecidableEq V]
    {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {g : Set V} (hg : g ∈ E(H))
    (hcneq : ∀ t : Fin 5, hP.partVertex (hf t) 2 ≠ hP.partVertex hg 2) :
    3 ≤ (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 3) (hP.partVertex hg 3)).card +
        (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 4) (hP.partVertex hg 4)).card := by
  have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg
  have hsub : (Finset.univ.filter fun t : Fin 5 ↦
      hP.partVertex (hf t) 2 = hP.partVertex hg 2 ∨
      hP.partVertex (hf t) 3 = hP.partVertex hg 3 ∨
      hP.partVertex (hf t) 4 = hP.partVertex hg 4) ⊆
      fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 3) (hP.partVertex hg 3) ∪
      fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 4) (hP.partVertex hg 4) := fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with hc' | hd' | he'
    · exact absurd hc' (hcneq t)
    · exact Finset.mem_union_left _ (mem_fiveTupleFiber_iff.mpr hd')
    · exact Finset.mem_union_right _ (mem_fiveTupleFiber_iff.mpr he')
  exact h3.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))

end TailAndBaseHits

end Hypergraph
