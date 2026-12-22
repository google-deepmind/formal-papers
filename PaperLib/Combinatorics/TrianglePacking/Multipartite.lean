module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Multipartite Graphs and Edge--Triangle Polynomial Identities

This module develops vertex-fiber combinatorics, clique/edge/triangle counting formulas, clique
bounds and extension properties, and the exact edge--triangle polynomial identity for complete
multipartite simple graphs modeled canonically as `SimpleGraph.comap p (⊤ : SimpleGraph ι)`
for an arbitrary part assignment `p : V → ι`.

## Main declarations

- **Pure `Finset` symmetric-sum identities**:
  `Finset.sum_powersetCard_succ_insert_multipartite`, `Finset.sum_powersetCard_two_eq_sum_lt`,
  `Finset.sum_powersetCard_three_eq_sum_lt`, `Finset.powersetCard_poly_identity`.
- **Fiber finsets and cardinalities**: `SimpleGraph.fiberFinset`, `SimpleGraph.fiberFinset_def`,
  `SimpleGraph.mem_fiberFinset_iff`, `SimpleGraph.fiberCard`, `SimpleGraph.fiberCard_def`,
  `SimpleGraph.fiberCard_pos_iff`, `SimpleGraph.disjoint_fiberFinset`,
  `SimpleGraph.biUnion_fiberFinset`, `SimpleGraph.sum_fiberCard_eq`,
  `SimpleGraph.exists_max_fiberCard`.
- **Cliques, edges, triangles, and bounds on `SimpleGraph.comap p ⊤`**:
  `SimpleGraph.isCompleteMultipartite_comap_top`, `SimpleGraph.neighborFinset_comap_top`,
  `SimpleGraph.degree_comap_top`, `SimpleGraph.isClique_comap_top_iff`,
  `SimpleGraph.isNClique_comap_top_iff`, `SimpleGraph.mem_cliqueFinset_comap_top_iff`,
  `SimpleGraph.comap_top_cliqueFinset_eq`, `SimpleGraph.card_cliqueFinset_comap_top`,
  `SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two`, `SimpleGraph.card_edgeFinset_comap_top`,
  `SimpleGraph.card_edgeFinset_comap_top_eq_sum_lt`,
  `SimpleGraph.two_mul_card_edgeFinset_add_sum_sq_fiberCard`,
  `SimpleGraph.two_mul_card_edgeFinset_comap_top`,
  `SimpleGraph.two_mul_card_edgeFinset_comap_top_int`,
  `SimpleGraph.card_cliqueFinset_three_comap_top`,
  `SimpleGraph.card_cliqueFinset_three_comap_top_eq_sum_lt`,
  `SimpleGraph.IsClique.card_le_card_nonempty_fibers`,
  `SimpleGraph.exists_isNClique_comap_top_of_subset`,
  `SimpleGraph.IsNClique.exists_superset_isNClique_of_le`,
  `SimpleGraph.cliqueFree_comap_top_iff`,
  `SimpleGraph.cliqueFree_comap_top_of_card_nonempty_fibers_le`,
  `SimpleGraph.cliqueFree_comap_top_of_card_le`.
- **Complete multipartite edge--triangle polynomial identity**:
  `SimpleGraph.comap_top_poly_eq`, `SimpleGraph.comap_top_poly_nonpos`,
  `SimpleGraph.comap_top_poly_le`, `SimpleGraph.comap_top_poly_eq_zero_iff`,
  `SimpleGraph.comap_top_poly_eq_zero_of_card_le_three`,
  `SimpleGraph.comap_top_poly_eq_zero_of_card_nonempty_fibers_le_two`,
  `SimpleGraph.comap_top_poly_eq_zero_of_card_nonempty_fibers_le_three_of_pos`,
  `SimpleGraph.comap_top_poly_eq_zero_of_card_nonempty_fibers_le_three`,
  together with concrete `[Nontrivial]` equality and strict-inequality witnesses on `Fin 3` and
  `Fin 4`.
-/

@[expose] public section

namespace Finset

/-! ### Elementary Symmetric Sums over `Finset.powersetCard` -/

/-- Pascal-style recursion for the sum of `k`-fold products over `Finset.powersetCard` when
inserting a fresh element `l ∉ s`. -/
lemma sum_powersetCard_succ_insert_multipartite {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {l : ι} {s : Finset ι} (hl : l ∉ s) (k : ℕ) (f : ι → R) :
    ∑ S ∈ (insert l s).powersetCard (k + 1), ∏ i ∈ S, f i =
      (∑ S ∈ s.powersetCard (k + 1), ∏ i ∈ S, f i) +
        f l * ∑ S ∈ s.powersetCard k, ∏ i ∈ S, f i := by
  rw [powersetCard_succ_insert hl k, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun S hS ↦ ?_
    have hSl : l ∉ S := fun h ↦ hl ((mem_powersetCard.mp hS).1 h)
    rw [prod_insert hSl]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have h1 : l ∉ S₁ := fun h ↦ hl ((mem_powersetCard.mp hS₁).1 h)
    have h2 : l ∉ S₂ := fun h ↦ hl ((mem_powersetCard.mp hS₂).1 h)
    rw [← erase_insert h1, hEq, erase_insert h2]
  · rw [disjoint_left]
    intro S hS₁ hS₂
    rw [mem_image] at hS₂
    rcases hS₂ with ⟨T, _, rfl⟩
    exact hl ((mem_powersetCard.mp hS₁).1 (mem_insert_self l T))

/-- Over a linear order, the sum of products over `s.powersetCard 2` equals the ordered double
sum over pairs `(i, j)` in `s` with `i < j`. -/
lemma sum_powersetCard_two_eq_sum_lt {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (s : Finset ι) (f : ι → R) :
    ∑ S ∈ s.powersetCard 2, ∏ i ∈ S, f i =
      ∑ i ∈ s, ∑ j ∈ s with i < j, f i * f j := by
  have hprod : ∑ S ∈ s.powersetCard 2, ∏ i ∈ S, f i =
      ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 < p.2), f p.1 * f p.2 := by
    refine (sum_bij (fun p _ ↦ ({p.1, p.2} : Finset ι)) ?_ ?_ ?_ ?_).symm
    · intro ⟨i, j⟩ hij
      simp only [mem_filter, mem_product] at hij
      exact mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hij.1.1, singleton_subset_iff.mpr hij.1.2⟩,
          card_pair hij.2.ne⟩
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hEq
      simp only [mem_filter, mem_product] at h₁ h₂
      have hi₁ : i₁ ∈ ({i₂, j₂} : Finset ι) := hEq ▸ mem_insert_self i₁ {j₁}
      have hj₁ : j₁ ∈ ({i₂, j₂} : Finset ι) :=
        hEq ▸ mem_insert_of_mem (mem_singleton_self j₁)
      simp only [mem_insert, mem_singleton] at hi₁ hj₁
      rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
      · exact absurd h₁.2 (lt_irrefl _)
      · rfl
      · exact absurd (h₁.2.trans h₂.2) (lt_irrefl _)
      · exact absurd h₁.2 (lt_irrefl _)
    · intro S hS
      obtain ⟨hSs, hScard⟩ := mem_powersetCard.mp hS
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hScard
      have ha : a ∈ s := hSs (mem_insert_self a {b})
      have hb : b ∈ s := hSs (mem_insert_of_mem (mem_singleton_self b))
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hlt⟩, pair_comm b a⟩
    · intro ⟨i, j⟩ hij
      simp only [mem_filter, mem_product] at hij
      rw [prod_pair hij.2.ne]
  rw [hprod, sum_filter, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter]

private lemma triple_ext_of_lt {ι : Type*} [LinearOrder ι]
    {i₁ j₁ k₁ i₂ j₂ k₂ : ι} (hij₁ : i₁ < j₁) (hjk₁ : j₁ < k₁)
    (hij₂ : i₂ < j₂) (hjk₂ : j₂ < k₂)
    (hEq : ({i₁, j₁, k₁} : Finset ι) = {i₂, j₂, k₂}) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hle {a b c x : ι} (hab : a < b) (hbc : b < c)
      (hx : x ∈ ({a, b, c} : Finset ι)) : a ≤ x := by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact le_rfl
    · exact hab.le
    · exact (hab.trans hbc).le
  obtain rfl : i₁ = i₂ := le_antisymm
    (hle hij₁ hjk₁ (by rw [hEq]; exact mem_insert_self i₂ {j₂, k₂}))
    (hle hij₂ hjk₂ (by rw [← hEq]; exact mem_insert_self i₁ {j₁, k₁}))
  have hnot {b c : ι} (hb : i₁ < b) (hbc : b < c) : i₁ ∉ ({b, c} : Finset ι) := by
    simp [hb.ne, (hb.trans hbc).ne]
  have hpair : ({j₁, k₁} : Finset ι) = {j₂, k₂} := by
    simpa [erase_insert (hnot hij₁ hjk₁), erase_insert (hnot hij₂ hjk₂)] using
      congrArg (fun t : Finset ι ↦ t.erase i₁) hEq
  have hj₁ : j₁ ∈ ({j₂, k₂} : Finset ι) := hpair ▸ mem_insert_self j₁ {k₁}
  have hk₁ : k₁ ∈ ({j₂, k₂} : Finset ι) :=
    hpair ▸ mem_insert_of_mem (mem_singleton_self k₁)
  simp only [mem_insert, mem_singleton] at hj₁ hk₁
  rcases hj₁ with rfl | rfl <;> rcases hk₁ with rfl | rfl
  · exact absurd hjk₁ (lt_irrefl _)
  · exact ⟨rfl, rfl, rfl⟩
  · exact absurd (hjk₁.trans hjk₂) (lt_irrefl _)
  · exact absurd hjk₁ (lt_irrefl _)

/-- Over a linear order, the sum of products over `s.powersetCard 3` equals the ordered triple
sum over triples `(i, j, k)` in `s` with `i < j` and `j < k`. -/
lemma sum_powersetCard_three_eq_sum_lt {ι R : Type*} [LinearOrder ι] [CommSemiring R]
    (s : Finset ι) (f : ι → R) :
    ∑ S ∈ s.powersetCard 3, ∏ i ∈ S, f i =
      ∑ i ∈ s, ∑ j ∈ s with i < j, ∑ k ∈ s with j < k, f i * f j * f k := by
  have hprod : ∑ S ∈ s.powersetCard 3, ∏ i ∈ S, f i =
      ∑ p ∈ ((s ×ˢ s) ×ˢ s).filter (fun p ↦ p.1.1 < p.1.2 ∧ p.1.2 < p.2),
        f p.1.1 * f p.1.2 * f p.2 := by
    refine (sum_bij (fun p _ ↦ ({p.1.1, p.1.2, p.2} : Finset ι)) ?_ ?_ ?_ ?_).symm
    · intro ⟨⟨i, j⟩, k⟩ hijk
      simp only [mem_filter, mem_product] at hijk
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact insert_subset_iff.mpr ⟨hijk.1.1.1,
          insert_subset_iff.mpr ⟨hijk.1.1.2, singleton_subset_iff.mpr hijk.1.2⟩⟩
      · rw [card_insert_of_notMem (by simp [hijk.2.1.ne, (hijk.2.1.trans hijk.2.2).ne]),
          card_pair hijk.2.2.ne]
    · intro ⟨⟨i₁, j₁⟩, k₁⟩ h₁ ⟨⟨i₂, j₂⟩, k₂⟩ h₂ hEq
      simp only [mem_filter, mem_product] at h₁ h₂
      obtain ⟨rfl, rfl, rfl⟩ :=
        triple_ext_of_lt h₁.2.1 h₁.2.2 h₂.2.1 h₂.2.2 hEq
      rfl
    · intro S hS
      obtain ⟨hSs, hScard⟩ := mem_powersetCard.mp hS
      have hSne : S.Nonempty := card_pos.mp (by omega)
      let i := S.min' hSne
      have hiS : i ∈ S := min'_mem S hSne
      have hSe_card : (S.erase i).card = 2 := by rw [card_erase_of_mem hiS, hScard]
      have hSe_ne : (S.erase i).Nonempty := card_pos.mp (by omega)
      let j := (S.erase i).min' hSe_ne
      have hjSe : j ∈ S.erase i := min'_mem (S.erase i) hSe_ne
      have hjS : j ∈ S := erase_subset i S hjSe
      have hij : i < j := lt_of_le_of_ne (min'_le S j hjS) (ne_of_mem_erase hjSe).symm
      have hSee_card : ((S.erase i).erase j).card = 1 := by
        rw [card_erase_of_mem hjSe, hSe_card]
      obtain ⟨k, hkEq⟩ := card_eq_one.mp hSee_card
      have hkSee : k ∈ (S.erase i).erase j := hkEq ▸ mem_singleton_self k
      have hkSe : k ∈ S.erase i := erase_subset j _ hkSee
      have hkS : k ∈ S := erase_subset i _ hkSe
      have hjk : j < k := lt_of_le_of_ne (min'_le _ k hkSe) (ne_of_mem_erase hkSee).symm
      have hS_eq : ({i, j, k} : Finset ι) = S := by
        have h1 : insert j {k} = S.erase i := by rw [← hkEq, insert_erase hjSe]
        rw [h1, insert_erase hiS]
      exact ⟨((i, j), k), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_product.mpr ⟨hSs hiS, hSs hjS⟩, hSs hkS⟩,
          hij, hjk⟩, hS_eq⟩
    · intro ⟨⟨i, j⟩, k⟩ hijk
      simp only [mem_filter, mem_product] at hijk
      rw [prod_insert (by simp [hijk.2.1.ne, (hijk.2.1.trans hijk.2.2).ne]),
        prod_pair hijk.2.2.ne, mul_assoc]
  rw [hprod, sum_filter, sum_product, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · simp_rw [hij, true_and, ← sum_filter]
  · simp only [hij, false_and, ↓reduceIte, sum_const_zero]

/-- Exact algebraic identity relating elementary symmetric sums of degrees `1`, `2`, and `3`
on `s : Finset ι` relative to a distinguished index `l ∈ s`. -/
theorem powersetCard_poly_identity {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) {l : ι} (hl : l ∈ s) (c : ι → R) :
    c l * ((∑ S ∈ s.powersetCard 2, ∏ i ∈ S, c i) - c l * ((∑ i ∈ s, c i) - c l)) -
      ∑ S ∈ s.powersetCard 3, ∏ i ∈ S, c i =
    - ∑ S ∈ (s.erase l).powersetCard 3, ∏ i ∈ S, c i := by
  have hl' : l ∉ s.erase l := notMem_erase l s
  have hs : insert l (s.erase l) = s := insert_erase hl
  have h1 : ∑ i ∈ s, c i = c l + ∑ i ∈ s.erase l, c i := by
    conv_lhs => rw [← hs, sum_insert hl']
  have hone :
      ∑ S ∈ (s.erase l).powersetCard 1, ∏ i ∈ S, c i = ∑ i ∈ s.erase l, c i := by
    rw [powersetCard_one, sum_map]
    exact sum_congr rfl fun i _ ↦ prod_singleton _ _
  have h2 : ∑ S ∈ s.powersetCard 2, ∏ i ∈ S, c i =
      (∑ S ∈ (s.erase l).powersetCard 2, ∏ i ∈ S, c i) +
        c l * ∑ i ∈ s.erase l, c i := by
    conv_lhs => rw [← hs]
    rw [sum_powersetCard_succ_insert_multipartite hl' 1 c, hone]
  have h3 : ∑ S ∈ s.powersetCard 3, ∏ i ∈ S, c i =
      (∑ S ∈ (s.erase l).powersetCard 3, ∏ i ∈ S, c i) +
        c l * ∑ S ∈ (s.erase l).powersetCard 2, ∏ i ∈ S, c i := by
    conv_lhs => rw [← hs]
    rw [sum_powersetCard_succ_insert_multipartite hl' 2 c]
  rw [h1, h2, h3]
  ring

end Finset

namespace SimpleGraph

open Finset

/-! ### Section 1: Fiber Finsets and Cardinalities -/

section Fibers

variable {V ι : Type*} [Fintype V] [DecidableEq ι]

/-- The vertex fiber `p ⁻¹' {i}` as a `Finset V`. -/
def fiberFinset (p : V → ι) (i : ι) : Finset V :=
  Finset.univ.filter (fun v ↦ p v = i)

/-- Definitional equality unfolding `fiberFinset p i`. -/
lemma fiberFinset_def (p : V → ι) (i : ι) :
    fiberFinset p i = Finset.univ.filter (fun v ↦ p v = i) :=
  rfl

/-- Membership characterization for `fiberFinset p i`. -/
@[simp, grind =]
lemma mem_fiberFinset_iff {p : V → ι} {i : ι} {v : V} :
    v ∈ fiberFinset p i ↔ p v = i := by
  simp [fiberFinset]

/-- The cardinality of the vertex fiber `p ⁻¹' {i}`. -/
def fiberCard (p : V → ι) (i : ι) : ℕ :=
  (fiberFinset p i).card

/-- Definitional equality unfolding `fiberCard p i`. -/
lemma fiberCard_def (p : V → ι) (i : ι) :
    fiberCard p i = (fiberFinset p i).card :=
  rfl

/-- Nonemptiness of `fiberFinset p i` in terms of `fiberCard p i`. -/
lemma fiberCard_pos_iff {p : V → ι} {i : ι} :
    0 < fiberCard p i ↔ (fiberFinset p i).Nonempty :=
  Finset.card_pos

/-- Distinct indices yield disjoint vertex fibers. -/
lemma disjoint_fiberFinset (p : V → ι) {i j : ι} (hij : i ≠ j) :
    Disjoint (fiberFinset p i) (fiberFinset p j) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hij ((mem_fiberFinset_iff.mp hv₁).symm.trans (mem_fiberFinset_iff.mp hv₂))

/-- The vertex fibers `fiberFinset p i` cover `Finset.univ` when `ι` is finite. -/
lemma biUnion_fiberFinset [Fintype ι] [DecidableEq V] (p : V → ι) :
    (Finset.univ : Finset ι).biUnion (fiberFinset p) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_fiberFinset_iff, true_and, iff_true]
  exact ⟨p v, rfl⟩

/-- The sum of all fiber cardinalities `fiberCard p i` equals `Fintype.card V`. -/
theorem sum_fiberCard_eq [Fintype ι] (p : V → ι) :
    ∑ i : ι, fiberCard p i = Fintype.card V := by
  have h := Finset.card_eq_sum_card_fiberwise (f := p) (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset ι)) (fun _ _ ↦ Finset.mem_univ _)
  simpa [fiberCard_def, fiberFinset_def] using h.symm

/-- Whenever `ι` is nonempty, there exists an index `l : ι` maximizing `fiberCard p`. -/
theorem exists_max_fiberCard [Nonempty ι] (p : V → ι) :
    ∃ l : ι, ∀ i : ι, fiberCard p i ≤ fiberCard p l := by
  let s : Finset ι := insert (Classical.arbitrary ι) (Finset.univ.image p)
  obtain ⟨l, _, hl⟩ :=
    Finset.exists_max_image s (fiberCard p) ⟨_, Finset.mem_insert_self _ _⟩
  refine ⟨l, fun i ↦ ?_⟩
  by_cases hi : i ∈ s
  · exact hl i hi
  · have hfib : fiberFinset p i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact hi (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, mem_fiberFinset_iff.mp hv⟩))
    rw [fiberCard_def, hfib, Finset.card_empty]
    exact Nat.zero_le _

end Fibers

/-! ### Section 2: Cliques, Edges, Triangles, and Bounds on `SimpleGraph.comap p ⊤` -/

section ComapTop

/-- `SimpleGraph.comap p (⊤ : SimpleGraph ι)` is complete multipartite for every
`p : V → ι`. -/
lemma isCompleteMultipartite_comap_top {V ι : Type*} (p : V → ι) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsCompleteMultipartite := by
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  simp only [comap_adj, top_adj, ne_eq, not_not] at huv hvw ⊢
  exact huv.trans hvw

/-- The neighbor finset of `v` in `SimpleGraph.comap p ⊤` is the complement of its fiber. -/
lemma neighborFinset_comap_top {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (p : V → ι) (v : V) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).neighborFinset v = (fiberFinset p (p v))ᶜ := by
  ext w
  simp [ne_comm]

/-- The degree of `v` in `SimpleGraph.comap p ⊤` equals `Fintype.card V - fiberCard p (p v)`. -/
lemma degree_comap_top {V ι : Type*} [Fintype V] [DecidableEq ι] (p : V → ι) (v : V) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).degree v = Fintype.card V - fiberCard p (p v) := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_comap_top, Finset.card_compl,
    fiberCard_def]

/-- A set `s : Set V` is a clique in `SimpleGraph.comap p ⊤` iff `p` is injective on `s`. -/
lemma isClique_comap_top_iff {V ι : Type*} (p : V → ι) {s : Set V} :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsClique s ↔ Set.InjOn p s := by
  refine ⟨fun hs u hu v hv hpuv ↦ by_contra fun huv ↦ hs hu hv huv hpuv,
    fun hinj u hu v hv huv hpuv ↦ huv (hinj hu hv hpuv)⟩

/-- A finite set `K : Finset V` is a `k`-clique in `SimpleGraph.comap p ⊤` iff `p` is injective on
`K` and `K.card = k`. -/
lemma isNClique_comap_top_iff {V ι : Type*} (p : V → ι) {k : ℕ} {K : Finset V} :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsNClique k K ↔
      Set.InjOn p (K : Set V) ∧ K.card = k := by
  rw [isNClique_iff, isClique_comap_top_iff]

/-- Membership characterization for `(SimpleGraph.comap p ⊤).cliqueFinset k`. -/
lemma mem_cliqueFinset_comap_top_iff {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (p : V → ι) {k : ℕ} {K : Finset V} :
    K ∈ (SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset k ↔
      Set.InjOn p (K : Set V) ∧ K.card = k := by
  rw [mem_cliqueFinset_iff, isNClique_comap_top_iff]

/-- Explicit decomposition of `(SimpleGraph.comap p ⊤).cliqueFinset k` into `k`-element part
subsets `S` together with one vertex choice from each fiber `fiberFinset p i` (`i ∈ S`). -/
theorem comap_top_cliqueFinset_eq {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (p : V → ι) (k : ℕ) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset k =
      ((Finset.univ : Finset ι).powersetCard k).biUnion
        (fun S ↦ (S.pi (fiberFinset p)).image
          (fun f ↦ S.attach.image (fun i ↦ f i.val i.property))) := by
  classical
  ext K
  rw [mem_cliqueFinset_comap_top_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hinj, hcard⟩
    refine ⟨K.image p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, hcard]
    · have hex : ∀ i, i ∈ K.image p → ∃ v, v ∈ K ∧ p v = i :=
        fun i hi ↦ Finset.mem_image.mp hi
      let f : ∀ i ∈ K.image p, V := fun i hi ↦ (hex i hi).choose
      have hf_mem : f ∈ (K.image p).pi (fiberFinset p) :=
        Finset.mem_pi.mpr fun i hi ↦ mem_fiberFinset_iff.mpr (hex i hi).choose_spec.2
      refine Finset.mem_image.mpr ⟨f, hf_mem, Finset.ext fun v ↦ ?_⟩
      rw [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hex i.val i.property).choose_spec.1
      · intro hvK
        have hpv : p v ∈ K.image p := Finset.mem_image_of_mem p hvK
        refine ⟨⟨p v, hpv⟩, Finset.mem_attach _ _, ?_⟩
        exact hinj (hex (p v) hpv).choose_spec.1 hvK (hex (p v) hpv).choose_spec.2
  · rintro ⟨S, hS, hK⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hK
    have hf_mem : ∀ (i : ι) (hi : i ∈ S), p (f i hi) = i :=
      fun i hi ↦ mem_fiberFinset_iff.mp (Finset.mem_pi.mp hf i hi)
    have hfinj : Function.Injective (fun i : S ↦ f i.val i.property) := fun i₁ i₂ hEq ↦ by
      dsimp only at hEq
      have hp : i₁.val = i₂.val := by
        rw [← hf_mem i₁.val i₁.property, ← hf_mem i₂.val i₂.property, hEq]
      exact Subtype.ext hp
    refine ⟨?_, ?_⟩
    · rintro _ hu _ hv hp
      simp only [Finset.coe_image, Finset.coe_attach, Set.mem_image, Set.mem_univ,
        true_and, Subtype.exists] at hu hv
      rcases hu with ⟨i₁, hi₁, rfl⟩
      rcases hv with ⟨i₂, hi₂, rfl⟩
      have hiEq : i₁ = i₂ := by rwa [hf_mem i₁ hi₁, hf_mem i₂ hi₂] at hp
      subst hiEq; rfl
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach,
        (Finset.mem_powersetCard.mp hS).2]

/-- Exact formula for the number of `k`-cliques in `SimpleGraph.comap p (⊤ : SimpleGraph ι)`
as the `k`-th elementary symmetric sum of the fiber cardinalities `fiberCard p i`. -/
theorem card_cliqueFinset_comap_top {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (p : V → ι) (k : ℕ) :
    #((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset k) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, fiberCard p i := by
  classical
  let choiceImage (S : Finset ι) : Finset (Finset V) :=
    (S.pi (fiberFinset p)).image (fun f ↦ S.attach.image (fun i ↦ f i.val i.property))
  have himg (S : Finset ι) (f : ∀ i ∈ S, V) (hf : f ∈ S.pi (fiberFinset p)) :
      (S.attach.image (fun i ↦ f i.val i.property)).image p = S := by
    ext i
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, ⟨j, hj, rfl⟩, rfl⟩
      rwa [mem_fiberFinset_iff.mp (Finset.mem_pi.mp hf j hj)]
    · intro hi
      exact ⟨f i hi, ⟨i, hi, rfl⟩, mem_fiberFinset_iff.mp (Finset.mem_pi.mp hf i hi)⟩
  have hdisj : Set.PairwiseDisjoint
      ↑((Finset.univ : Finset ι).powersetCard k) choiceImage := by
    intro S₁ _ S₂ _ hne
    refine Finset.disjoint_left.mpr fun K hK₁ hK₂ ↦ hne ?_
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨f₂, hf₂, hEq⟩ := Finset.mem_image.mp hK₂
    rw [← himg S₁ f₁ hf₁, ← hEq, himg S₂ f₂ hf₂]
  rw [comap_top_cliqueFinset_eq p k, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hinj : Set.InjOn (fun f : ∀ i ∈ S, V ↦ S.attach.image (fun i ↦ f i.val i.property))
      ↑(S.pi (fiberFinset p)) := by
    intro f₁ hf₁ f₂ hf₂ hEq
    dsimp only at hEq
    funext i hi
    have hmem : f₁ i hi ∈ S.attach.image (fun j ↦ f₂ j.val j.property) := by
      rw [← hEq]
      exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach S ⟨i, hi⟩, rfl⟩
    obtain ⟨⟨j, hj⟩, _, hjEq⟩ := Finset.mem_image.mp hmem
    have hij : j = i := by
      rw [← mem_fiberFinset_iff.mp (Finset.mem_pi.mp hf₁ i hi),
        ← mem_fiberFinset_iff.mp (Finset.mem_pi.mp hf₂ j hj), hjEq]
    subst hij; exact hjEq.symm
  rw [Finset.card_image_of_injOn hinj, Finset.card_pi]
  rfl

/-- In any finite simple graph, the number of edges equals the number of `2`-cliques. -/
theorem card_edgeFinset_eq_card_cliqueFinset_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset = #(G.cliqueFinset 2) := by
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    rw [mem_cliqueFinset_iff, isNClique_iff]
    refine ⟨?_, G.card_toFinset_mem_edgeFinset ⟨e, he⟩⟩
    induction e with | _ u v
    have huv : G.Adj u v := mem_edgeFinset.mp he
    simpa [Sym2.toFinset_mk_eq, isClique_pair] using fun _ ↦ huv
  · intro e₁ _ e₂ _ hEq
    ext v; rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq]
  · intro K hK
    rw [mem_cliqueFinset_iff, isNClique_iff] at hK
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hK.2
    have hadj : G.Adj u v := hK.1 (by simp) (by simp) huv
    exact ⟨s(u, v), mem_edgeFinset.mpr hadj, Sym2.toFinset_mk_eq⟩

/-- Exact formula for the number of edges in `SimpleGraph.comap p (⊤ : SimpleGraph ι)` as the
sum of pairwise products of fiber cardinalities. -/
theorem card_edgeFinset_comap_top {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (p : V → ι) :
    #(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard 2, ∏ i ∈ S, fiberCard p i := by
  classical
  rw [card_edgeFinset_eq_card_cliqueFinset_two, card_cliqueFinset_comap_top]

/-- Ordered double-sum formula for `#(SimpleGraph.comap p ⊤).edgeFinset` when `ι` has a linear
order (in particular `ι = Fin m`). -/
theorem card_edgeFinset_comap_top_eq_sum_lt {V ι : Type*} [Fintype V] [Fintype ι]
    [LinearOrder ι] (p : V → ι) :
    #(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), fiberCard p i * fiberCard p j := by
  rw [card_edgeFinset_comap_top, Finset.sum_powersetCard_two_eq_sum_lt]

/-- Double-counting identity `2 * #E + ∑ i, (fiberCard p i)^2 = (card V)^2` in `ℕ` for
`SimpleGraph.comap p (⊤ : SimpleGraph ι)`. -/
theorem two_mul_card_edgeFinset_add_sum_sq_fiberCard {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (p : V → ι) :
    2 * #(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset + ∑ i : ι, fiberCard p i ^ 2 =
      Fintype.card V ^ 2 := by
  classical
  let G := SimpleGraph.comap p (⊤ : SimpleGraph ι)
  have h1 : 2 * #G.edgeFinset =
      #(Finset.univ.filter (fun uv : V × V ↦ p uv.1 ≠ p uv.2)) :=
    G.two_mul_card_edgeFinset
  have h2 : ∑ i : ι, fiberCard p i ^ 2 =
      #(Finset.univ.filter (fun uv : V × V ↦ p uv.1 = p uv.2)) := by
    have hbij : #(Finset.univ.filter (fun uv : V × V ↦ p uv.1 = p uv.2)) =
        ∑ i : ι, #(fiberFinset p i ×ˢ fiberFinset p i) := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun uv h₁ h₂ ↦
        hij ((mem_fiberFinset_iff.mp (Finset.mem_product.mp h₁).1).symm.trans
          (mem_fiberFinset_iff.mp (Finset.mem_product.mp h₂).1)))]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, mem_fiberFinset_iff]
      exact ⟨fun hp ↦ ⟨p u, rfl, hp.symm⟩, fun ⟨_, hi, hj⟩ ↦ hi.trans hj.symm⟩
    rw [hbij]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_product, fiberCard_def, sq]
  rw [h1, h2]
  have hpart : Finset.filter (fun uv : V × V ↦ p uv.1 ≠ p uv.2) Finset.univ =
      (Finset.filter (fun uv : V × V ↦ p uv.1 = p uv.2) Finset.univ)ᶜ := by ext uv; simp
  rw [hpart, Finset.card_compl_add_card, Fintype.card_prod, ← sq]

/-- Natural-number edge formula `2 * #E = (card V)^2 - ∑ i, (fiberCard p i)^2` for
`SimpleGraph.comap p (⊤ : SimpleGraph ι)`. -/
theorem two_mul_card_edgeFinset_comap_top {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (p : V → ι) :
    2 * #(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset =
      Fintype.card V ^ 2 - ∑ i : ι, fiberCard p i ^ 2 :=
  Nat.eq_sub_of_add_eq (two_mul_card_edgeFinset_add_sum_sq_fiberCard p)

/-- Integer edge formula `2 * (#E : ℤ) = (card V : ℤ)^2 - ∑ i, (fiberCard p i : ℤ)^2` for
`SimpleGraph.comap p (⊤ : SimpleGraph ι)`. -/
theorem two_mul_card_edgeFinset_comap_top_int {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (p : V → ι) :
    2 * (#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) =
      (Fintype.card V : ℤ) ^ 2 - ∑ i : ι, (fiberCard p i : ℤ) ^ 2 := by
  have h : ((2 * #(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset +
      ∑ i : ι, fiberCard p i ^ 2 : ℕ) : ℤ) = ((Fintype.card V ^ 2 : ℕ) : ℤ) :=
    congrArg Nat.cast (two_mul_card_edgeFinset_add_sum_sq_fiberCard p)
  push_cast at h
  linarith

/-- Exact formula for the number of triangles in `SimpleGraph.comap p (⊤ : SimpleGraph ι)`
as the sum of triple products of fiber cardinalities. -/
theorem card_cliqueFinset_three_comap_top {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] (p : V → ι) :
    #((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard 3, ∏ i ∈ S, fiberCard p i :=
  card_cliqueFinset_comap_top p 3

/-- Ordered triple-sum formula for `#((SimpleGraph.comap p ⊤).cliqueFinset 3)` when `ι` has a
linear order (in particular `ι = Fin m`). -/
theorem card_cliqueFinset_three_comap_top_eq_sum_lt {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [LinearOrder ι] (p : V → ι) :
    #((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k ∈ Finset.univ.filter (j < ·),
        fiberCard p i * fiberCard p j * fiberCard p k := by
  rw [card_cliqueFinset_three_comap_top, Finset.sum_powersetCard_three_eq_sum_lt]

/-- Every index in `K.image p` corresponds to a nonempty vertex fiber `fiberFinset p i`. -/
lemma image_subset_filter_nonempty_fiberFinset {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (p : V → ι) (K : Finset V) :
    K.image p ⊆ Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty) := by
  intro i hi
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, mem_fiberFinset_iff.mpr rfl⟩⟩

/-- Any clique in `SimpleGraph.comap p ⊤` has size at most the number of nonempty fibers of
`p`. -/
theorem IsClique.card_le_card_nonempty_fibers {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {p : V → ι} {K : Finset V}
    (hK : (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsClique (K : Set V)) :
    K.card ≤ (Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty)).card := by
  have hinj : Set.InjOn p (K : Set V) := (isClique_comap_top_iff p).mp hK
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card (image_subset_filter_nonempty_fiberFinset p K)

/-- Extending a clique `K` in `SimpleGraph.comap p ⊤` by a vertex `v` from an unused fiber
`fiberFinset p i` (`i ∉ K.image p`) yields a clique. -/
lemma IsClique.insert_of_mem_fiberFinset {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] {p : V → ι} {K : Finset V}
    (hK : (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsClique (K : Set V))
    {i : ι} {v : V} (hv : v ∈ fiberFinset p i) (hi : i ∉ K.image p) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsClique
      ((Insert.insert v K : Finset V) : Set V) := by
  rw [Finset.coe_insert]
  refine IsClique.insert hK fun u hu _ hEq ↦
    hi (Finset.mem_image.mpr ⟨u, hu, hEq.symm.trans (mem_fiberFinset_iff.mp hv)⟩)

/-- Extending a `k`-clique `K` in `SimpleGraph.comap p ⊤` by a vertex `v` from an unused fiber
`fiberFinset p i` (`i ∉ K.image p`) yields a `(k + 1)`-clique. -/
lemma IsNClique.insert_of_mem_fiberFinset {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] {p : V → ι} {k : ℕ} {K : Finset V}
    (hK : (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsNClique k K)
    {i : ι} {v : V} (hv : v ∈ fiberFinset p i) (hi : i ∉ K.image p) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsNClique (k + 1) (Insert.insert v K) := by
  have hvK : v ∉ K := fun hvmem ↦
    hi (Finset.mem_image.mpr ⟨v, hvmem, mem_fiberFinset_iff.mp hv⟩)
  exact ⟨IsClique.insert_of_mem_fiberFinset hK.isClique hv hi,
    by rw [Finset.card_insert_of_notMem hvK, hK.card_eq]⟩

/-- Every subset `S` of nonempty fibers supports a clique `K` of size `S.card` in
`SimpleGraph.comap p ⊤` with `K.image p = S`. -/
theorem exists_isNClique_comap_top_of_subset {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (p : V → ι) {S : Finset ι}
    (hS : S ⊆ Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty)) :
    ∃ K : Finset V,
      (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsNClique S.card K ∧ K.image p = S := by
  classical
  have hpick : ∀ i ∈ S, ∃ v : V, v ∈ fiberFinset p i :=
    fun i hi ↦ (Finset.mem_filter.mp (hS hi)).2
  let f : S → V := fun i ↦ (hpick i.val i.property).choose
  have hf_mem : ∀ i : S, p (f i) = i.val :=
    fun i ↦ mem_fiberFinset_iff.mp (hpick i.val i.property).choose_spec
  have hfinj : Function.Injective f := fun i₁ i₂ hEq ↦ by
    have hp : i₁.val = i₂.val := by rw [← hf_mem i₁, ← hf_mem i₂, hEq]
    exact Subtype.ext hp
  refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, ?_⟩
  · rw [isClique_comap_top_iff]
    rintro _ hx _ hy hp
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i₁, rfl⟩
    rcases hy with ⟨i₂, rfl⟩
    have hiEq : i₁ = i₂ := Subtype.ext (by rwa [hf_mem i₁, hf_mem i₂] at hp)
    subst hiEq; rfl
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe]
  · ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hpj⟩ ↦ by rwa [← hpj, hf_mem ⟨j, hj⟩],
      fun hi ↦ ⟨f ⟨i, hi⟩, ⟨i, hi, rfl⟩, hf_mem ⟨i, hi⟩⟩⟩

/-- Every `k`-clique in `SimpleGraph.comap p ⊤` extends to an `m`-clique whenever `k ≤ m` and
`m` is at most the number of nonempty fibers of `p`. -/
theorem IsNClique.exists_superset_isNClique_of_le {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {p : V → ι} {k m : ℕ} {K : Finset V}
    (hK : (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsNClique k K)
    (hk : k ≤ m) (hm : m ≤ (Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty)).card) :
    ∃ K' : Finset V,
      K ⊆ K' ∧ (SimpleGraph.comap p (⊤ : SimpleGraph ι)).IsNClique m K' := by
  classical
  let F := Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty)
  have hsub : K.image p ⊆ F := image_subset_filter_nonempty_fiberFinset p K
  have himg_card : (K.image p).card = k := by
    rw [Finset.card_image_of_injOn ((isClique_comap_top_iff p).mp hK.isClique), hK.card_eq]
  have hdiff_le : m - k ≤ (F \ K.image p).card := by
    rw [Finset.card_sdiff_of_subset hsub, himg_card]
    exact Nat.sub_le_sub_right hm k
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  obtain ⟨K_T, hKT, hKT_img⟩ :=
    exists_isNClique_comap_top_of_subset p (hTsub.trans Finset.sdiff_subset)
  have hdisj_img : Disjoint (K.image p) (K_T.image p) :=
    hKT_img ▸ Finset.disjoint_left.mpr fun i hiK hiT ↦ (Finset.mem_sdiff.mp (hTsub hiT)).2 hiK
  have hdisj : Disjoint K K_T := Finset.disjoint_left.mpr fun v hvK hvKT ↦
    Finset.disjoint_left.mp hdisj_img
      (Finset.mem_image_of_mem p hvK) (Finset.mem_image_of_mem p hvKT)
  refine ⟨K ∪ K_T, Finset.subset_union_left, ?_, ?_⟩
  · rw [isClique_comap_top_iff]
    intro u hu v hv hp
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huK | huT <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvK | hvT
    · exact ((isClique_comap_top_iff p).mp hK.isClique) huK hvK hp
    · exact absurd (Finset.mem_image.mpr ⟨v, hvT, hp.symm⟩)
        (Finset.disjoint_left.mp hdisj_img (Finset.mem_image_of_mem p huK))
    · exact absurd (Finset.mem_image.mpr ⟨u, huT, hp⟩)
        (Finset.disjoint_left.mp hdisj_img (Finset.mem_image_of_mem p hvK))
    · exact ((isClique_comap_top_iff p).mp hKT.isClique) huT hvT hp
  · rw [Finset.card_union_of_disjoint hdisj, hK.card_eq, hKT.card_eq, hTcard]
    exact Nat.add_sub_of_le hk

/-- `SimpleGraph.comap p (⊤ : SimpleGraph ι)` is `k`-clique-free if and only if the number of
nonempty fibers of `p` is strictly less than `k`. -/
theorem cliqueFree_comap_top_iff {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (p : V → ι) (k : ℕ) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).CliqueFree k ↔
      (Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty)).card < k := by
  constructor
  · intro hfree
    by_contra! hk
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hk
    obtain ⟨K, hK, _⟩ := exists_isNClique_comap_top_of_subset p hSsub
    exact hfree K (hScard ▸ hK)
  · intro hlt K hK
    have hle := hK.isClique.card_le_card_nonempty_fibers
    have hcard := hK.card_eq
    omega

/-- `SimpleGraph.comap p (⊤ : SimpleGraph ι)` has no `(m + 1)`-cliques when there are at most
`m` nonempty fibers. -/
theorem cliqueFree_comap_top_of_card_nonempty_fibers_le {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] (p : V → ι) {m : ℕ}
    (hm : (Finset.univ.filter (fun i ↦ (fiberFinset p i).Nonempty)).card ≤ m) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).CliqueFree (m + 1) :=
  (cliqueFree_comap_top_iff p (m + 1)).mpr (Nat.lt_succ_of_le hm)

/-- `SimpleGraph.comap p (⊤ : SimpleGraph ι)` has no `(m + 1)`-cliques whenever
`Fintype.card ι ≤ m`. -/
theorem cliqueFree_comap_top_of_card_le {V ι : Type*} [Fintype ι] (p : V → ι) {m : ℕ}
    (hm : Fintype.card ι ≤ m) :
    (SimpleGraph.comap p (⊤ : SimpleGraph ι)).CliqueFree (m + 1) := by
  intro K hK
  have hcard := hK.card_eq
  have hlt : Fintype.card ι < K.card := by omega
  obtain ⟨u, hu, v, hv, hne, hp⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun x _ ↦ Finset.mem_univ (p x))
  exact hK.isClique hu hv hne hp

end ComapTop

/-! ### Section 3: Complete Multipartite Edge--Triangle Polynomial Identity -/

section PolynomialIdentity

/-- Exact integer polynomial identity for `SimpleGraph.comap p (⊤ : SimpleGraph ι)` relative to
any distinguished part `l : ι`:
`r * (e - r * (n - r)) - t = - ∑ S ∈ (Finset.univ.erase l).powersetCard 3, ∏ i ∈ S, c i`,
where `r = fiberCard p l`, `n = Fintype.card V`, `e = #edgeFinset`, and `t = #(cliqueFinset 3)`. -/
theorem comap_top_poly_eq {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    (p : V → ι) (l : ι) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) =
    - ∑ S ∈ (Finset.univ.erase l).powersetCard 3, ∏ i ∈ S, (fiberCard p i : ℤ) := by
  have hn : (Fintype.card V : ℤ) = ∑ i : ι, (fiberCard p i : ℤ) := by
    exact_mod_cast (sum_fiberCard_eq p).symm
  have he : (#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard 2, ∏ i ∈ S, (fiberCard p i : ℤ) := by
    exact_mod_cast card_edgeFinset_comap_top p
  have ht : (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) =
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard 3, ∏ i ∈ S, (fiberCard p i : ℤ) := by
    exact_mod_cast card_cliqueFinset_three_comap_top p
  rw [hn, he, ht]
  exact Finset.powersetCard_poly_identity (Finset.univ : Finset ι) (Finset.mem_univ l)
    (fun i ↦ (fiberCard p i : ℤ))

/-- Nonpositivity of `r * (e - r * (n - r)) - t` for every complete multipartite graph
`SimpleGraph.comap p (⊤ : SimpleGraph ι)` and every distinguished index `l : ι`. -/
theorem comap_top_poly_nonpos {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (p : V → ι) (l : ι) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) ≤ 0 := by
  let img : Finset ι := insert l (Finset.univ.image p)
  let q : V → img := fun v ↦
    ⟨p v, Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (Finset.mem_univ v))⟩
  let l' : img := ⟨l, Finset.mem_insert_self l _⟩
  have hc : fiberCard q l' = fiberCard p l := by
    simp only [fiberCard_def, fiberFinset_def, q, l', Subtype.ext_iff]
  have he : #(SimpleGraph.comap q (⊤ : SimpleGraph img)).edgeFinset =
      #(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset := by
    refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
    induction e with | _ u v => simp [q, Subtype.ext_iff]
  have ht : #((SimpleGraph.comap q (⊤ : SimpleGraph img)).cliqueFinset 3) =
      #((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) := by
    refine congrArg Finset.card (Finset.ext fun K ↦ ?_)
    simp only [mem_cliqueFinset_comap_top_iff, Set.InjOn, q, Subtype.ext_iff]
  have hq : (fiberCard q l' : ℤ) *
        ((#(SimpleGraph.comap q (⊤ : SimpleGraph img)).edgeFinset : ℤ) -
          (fiberCard q l' : ℤ) * ((Fintype.card V : ℤ) - (fiberCard q l' : ℤ))) -
      (#((SimpleGraph.comap q (⊤ : SimpleGraph img)).cliqueFinset 3) : ℤ) ≤ 0 := by
    rw [comap_top_poly_eq q l']
    have hsum :
        0 ≤ ∑ S ∈ (Finset.univ.erase l').powersetCard 3, ∏ i ∈ S, (fiberCard q i : ℤ) :=
      Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun i _ ↦ Int.natCast_nonneg _
    linarith
  rw [hc, he, ht] at hq
  exact hq

/-- Triangle lower bound `r * (e - r * (n - r)) ≤ t` for every complete multipartite graph
`SimpleGraph.comap p (⊤ : SimpleGraph ι)` and every distinguished index `l : ι`. -/
theorem comap_top_poly_le {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (p : V → ι) (l : ι) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) ≤
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) :=
  sub_nonpos.mp (comap_top_poly_nonpos p l)

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]

/-- Exact characterization of equality `r * (e - r * (n - r)) - t = 0`: it holds if and only if
at most `2` nonempty fibers remain outside `l`. -/
theorem comap_top_poly_eq_zero_iff (p : V → ι) (l : ι) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) = 0 ↔
    ((Finset.univ.erase l).filter (fun i ↦ 0 < fiberCard p i)).card ≤ 2 := by
  rw [comap_top_poly_eq, neg_eq_zero]
  set E := (Finset.univ.erase l).filter (fun i ↦ 0 < fiberCard p i)
  have hnonneg : ∀ S ∈ (Finset.univ.erase l).powersetCard 3,
      0 ≤ ∏ i ∈ S, (fiberCard p i : ℤ) :=
    fun S _ ↦ Finset.prod_nonneg fun i _ ↦ Int.natCast_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hzero
    by_contra! hgt
    obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hS_pow : S ∈ (Finset.univ.erase l).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨hSE.trans (Finset.filter_subset _ _), hScard⟩
    have hpos : 0 < ∏ i ∈ S, (fiberCard p i : ℤ) :=
      Finset.prod_pos fun i hi ↦ Int.natCast_pos.mpr (Finset.mem_filter.mp (hSE hi)).2
    exact hpos.ne' (hzero S hS_pow)
  · intro hle S hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hnot : ¬ S ⊆ E := fun hSE ↦ by have := Finset.card_le_card hSE; omega
    obtain ⟨i, hiS, hiE⟩ := Finset.not_subset.mp hnot
    have hci : fiberCard p i = 0 := by
      by_contra hne
      exact hiE (Finset.mem_filter.mpr ⟨hSsub hiS, Nat.pos_of_ne_zero hne⟩)
    exact Finset.prod_eq_zero hiS (by simp [hci])

/-- When `Fintype.card ι ≤ 3` (allowing empty fibers), `r * (e - r * (n - r)) - t = 0` for
every distinguished index `l : ι`. -/
theorem comap_top_poly_eq_zero_of_card_le_three (p : V → ι) (l : ι)
    (hι : Fintype.card ι ≤ 3) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) = 0 := by
  rw [comap_top_poly_eq_zero_iff]
  have hle : ((Finset.univ.erase l).filter (fun i ↦ 0 < fiberCard p i)).card ≤
      (Finset.univ.erase l).card := Finset.card_filter_le _ _
  rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ] at hle
  omega

/-- When at most `2` fibers are nonempty, `r * (e - r * (n - r)) - t = 0` for every
distinguished index `l : ι`. -/
theorem comap_top_poly_eq_zero_of_card_nonempty_fibers_le_two (p : V → ι) (l : ι)
    (hF : (Finset.univ.filter (fun i ↦ 0 < fiberCard p i)).card ≤ 2) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) = 0 := by
  rw [comap_top_poly_eq_zero_iff]
  have hsub : (Finset.univ.erase l).filter (fun i ↦ 0 < fiberCard p i) ⊆
      Finset.univ.filter (fun i ↦ 0 < fiberCard p i) :=
    Finset.filter_subset_filter _ (Finset.erase_subset _ _)
  exact (Finset.card_le_card hsub).trans hF

/-- When at most `3` fibers are nonempty and `l` is a nonempty fiber,
`r * (e - r * (n - r)) - t = 0`. -/
theorem comap_top_poly_eq_zero_of_card_nonempty_fibers_le_three_of_pos (p : V → ι) (l : ι)
    (hF : (Finset.univ.filter (fun i ↦ 0 < fiberCard p i)).card ≤ 3)
    (hl : 0 < fiberCard p l) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) = 0 := by
  rw [comap_top_poly_eq_zero_iff]
  have heq : (Finset.univ.erase l).filter (fun i ↦ 0 < fiberCard p i) =
      (Finset.univ.filter (fun i ↦ 0 < fiberCard p i)).erase l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)]
  omega

/-- When at most `3` fibers are nonempty and `l` maximizes `fiberCard p`,
`r * (e - r * (n - r)) - t = 0`. -/
theorem comap_top_poly_eq_zero_of_card_nonempty_fibers_le_three (p : V → ι) (l : ι)
    (hF : (Finset.univ.filter (fun i ↦ 0 < fiberCard p i)).card ≤ 3)
    (hmax : ∀ i : ι, fiberCard p i ≤ fiberCard p l) :
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph ι)).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card V : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph ι)).cliqueFinset 3) : ℤ) = 0 := by
  rcases Nat.eq_zero_or_pos (fiberCard p l) with hl0 | hlpos
  · have hall : ∀ i : ι, fiberCard p i = 0 := fun i ↦ Nat.le_zero.mp ((hmax i).trans_eq hl0)
    have hF0 : Finset.univ.filter (fun i ↦ 0 < fiberCard p i) = ∅ := by ext i; simp [hall i]
    exact comap_top_poly_eq_zero_of_card_nonempty_fibers_le_two p l (by simp [hF0])
  · exact comap_top_poly_eq_zero_of_card_nonempty_fibers_le_three_of_pos p l hF hlpos

end PolynomialIdentity

/-! ### Section 4: Concrete `[Nontrivial]` Equality and Sharpness Witnesses -/

section Witnesses

private lemma fiberFinset_id_fin {m : ℕ} (i : Fin m) :
    fiberFinset (id : Fin m → Fin m) i = {i} := by
  ext j; simp

private lemma fiberCard_id_fin {m : ℕ} (i : Fin m) :
    fiberCard (id : Fin m → Fin m) i = 1 := by
  rw [fiberCard_def, fiberFinset_id_fin, Finset.card_singleton]

/-- Concrete witness on `K_{1,1,1}` (`id : Fin 3 → Fin 3`, `Nontrivial (Fin 3)`): the
edge--triangle polynomial vanishes identically. -/
theorem comap_top_poly_completeGraph_fin_three (l : Fin 3) :
    Nontrivial (Fin 3) ∧
      (fiberCard (id : Fin 3 → Fin 3) l : ℤ) *
          ((#(SimpleGraph.comap (id : Fin 3 → Fin 3)
              (⊤ : SimpleGraph (Fin 3))).edgeFinset : ℤ) -
            (fiberCard (id : Fin 3 → Fin 3) l : ℤ) *
              ((Fintype.card (Fin 3) : ℤ) - (fiberCard (id : Fin 3 → Fin 3) l : ℤ))) -
        (#((SimpleGraph.comap (id : Fin 3 → Fin 3)
            (⊤ : SimpleGraph (Fin 3))).cliqueFinset 3) : ℤ) = 0 :=
  ⟨inferInstance, comap_top_poly_eq_zero_of_card_le_three id l (by decide)⟩

/-- Concrete witness on `K_{1,1,1,1} = K_4` (`id : Fin 4 → Fin 4`, `Nontrivial (Fin 4)`): the
edge--triangle polynomial equals `-1 < 0`. -/
theorem comap_top_poly_completeGraph_fin_four (l : Fin 4) :
    Nontrivial (Fin 4) ∧
      (fiberCard (id : Fin 4 → Fin 4) l : ℤ) *
          ((#(SimpleGraph.comap (id : Fin 4 → Fin 4)
              (⊤ : SimpleGraph (Fin 4))).edgeFinset : ℤ) -
            (fiberCard (id : Fin 4 → Fin 4) l : ℤ) *
              ((Fintype.card (Fin 4) : ℤ) - (fiberCard (id : Fin 4 → Fin 4) l : ℤ))) -
        (#((SimpleGraph.comap (id : Fin 4 → Fin 4)
            (⊤ : SimpleGraph (Fin 4))).cliqueFinset 3) : ℤ) = -1 := by
  refine ⟨inferInstance, ?_⟩
  rw [comap_top_poly_eq]
  have hcard : (Finset.univ.erase l).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have hprod : ∀ S ∈ (Finset.univ.erase l).powersetCard 3,
      ∏ i ∈ S, (fiberCard (id : Fin 4 → Fin 4) i : ℤ) = 1 := fun S _ ↦ by
    simp [fiberCard_id_fin]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul]
  norm_num

/-- Concrete witness on the unbalanced complete `3`-partite graph `K_{2,1,1}`
(`Fin 4 → Fin 3`): the polynomial vanishes for every part index `l : Fin 3`. -/
theorem comap_top_poly_unbalanced_tripartite (l : Fin 3) :
    let p : Fin 4 → Fin 3 := fun v ↦ ⟨min v.val 2, by omega⟩
    (fiberCard p l : ℤ) *
        ((#(SimpleGraph.comap p (⊤ : SimpleGraph (Fin 3))).edgeFinset : ℤ) -
          (fiberCard p l : ℤ) * ((Fintype.card (Fin 4) : ℤ) - (fiberCard p l : ℤ))) -
      (#((SimpleGraph.comap p (⊤ : SimpleGraph (Fin 3))).cliqueFinset 3) : ℤ) = 0 := by
  intro p
  exact comap_top_poly_eq_zero_of_card_le_three p l (by decide)

/-- Sharpness witness for `comap_top_poly_eq_zero_of_card_nonempty_fibers_le_three`: for
`Fin.castSucc : Fin 3 → Fin 4`, there are exactly `3` nonempty fibers, yet choosing the empty
fourth index `l = 3` gives `-1 < 0`, showing why `l` must be nonempty or maximal. -/
theorem comap_top_poly_castSucc_fin_three_empty_part :
    (Finset.univ.filter (fun i : Fin 4 ↦ 0 < fiberCard Fin.castSucc i)).card = 3 ∧
      (fiberCard Fin.castSucc (3 : Fin 4) : ℤ) *
          ((#(SimpleGraph.comap Fin.castSucc (⊤ : SimpleGraph (Fin 4))).edgeFinset : ℤ) -
            (fiberCard Fin.castSucc (3 : Fin 4) : ℤ) *
              ((Fintype.card (Fin 3) : ℤ) - (fiberCard Fin.castSucc (3 : Fin 4) : ℤ))) -
        (#((SimpleGraph.comap Fin.castSucc
            (⊤ : SimpleGraph (Fin 4))).cliqueFinset 3) : ℤ) = -1 := by
  have hcard : ∀ v : Fin 3, fiberCard Fin.castSucc v.castSucc = 1 := fun v ↦ by
    have hfib : fiberFinset Fin.castSucc v.castSucc = {v} := by ext w; simp [Fin.ext_iff]
    rw [fiberCard_def, hfib, Finset.card_singleton]
  have hfib3 : fiberFinset Fin.castSucc (3 : Fin 4) = ∅ := by
    ext w
    have hw : w.val < 3 := w.isLt
    have h3 : (3 : Fin 4).val = 3 := rfl
    rw [mem_fiberFinset_iff, Fin.ext_iff, Fin.val_castSucc, h3]
    simp only [Finset.notMem_empty, iff_false]; omega
  have hc3 : fiberCard Fin.castSucc (3 : Fin 4) = 0 := by
    rw [fiberCard_def, hfib3, Finset.card_empty]
  have hne3 : ∀ i : Fin 4, i ≠ 3 → ∃ j : Fin 3, j.castSucc = i :=
    fun i hi ↦ ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
  refine ⟨?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ 0 < fiberCard Fin.castSucc i) =
        Finset.univ.erase 3 := by
      ext i
      rcases eq_or_ne i 3 with rfl | hne
      · simp [hc3]
      · obtain ⟨j, rfl⟩ := hne3 i hne
        simp [hne, hcard j]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · rw [comap_top_poly_eq]
    have herase : (Finset.univ.erase (3 : Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hpow := Finset.powersetCard_self (Finset.univ.erase (3 : Fin 4))
    rw [herase] at hpow
    rw [hpow, Finset.sum_singleton]
    have hprod : ∏ i ∈ Finset.univ.erase (3 : Fin 4), (fiberCard Fin.castSucc i : ℤ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      obtain ⟨j, rfl⟩ := hne3 i (Finset.mem_erase.mp hi).1
      exact congrArg Nat.cast (hcard j)
    rw [hprod]

end Witnesses

end SimpleGraph
