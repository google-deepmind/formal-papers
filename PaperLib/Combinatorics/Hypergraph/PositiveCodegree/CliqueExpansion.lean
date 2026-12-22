/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.PositiveCodegree.Families

/-!
# Clique Expansions of Complete Graphs and Greedy Shadow Expansion

This module defines the `r`-uniform clique expansion `H_{l+1}^r` (`cliqueExpansion r l`) obtained
from `K_{l+1}` by inserting `r - 2` private subdivision vertices into each edge, and establishes
its characterization of embeddings, shadow-clique projection, size-barrier freeness, and greedy
minimum positive codegree embedding criterion, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.UniformHypergraph.CliquePair`: ordered pair `(fst, snd)` with `fst < snd` in
  `Fin (l + 1)`, indexing the edges of `K_{l + 1}`.
- `PaperLib.UniformHypergraph.CliqueExpansionVert`: canonical vertex type
  `Fin (l + 1) ⊕ (CliquePair l × Fin (r - 2))` of `H_{l + 1}^r`.
- `PaperLib.UniformHypergraph.cliqueExpansionEdge`: the `r`-element hyperedge associated with a
  pair `p : CliquePair l`.
- `PaperLib.UniformHypergraph.cliqueExpansion`: the `r`-uniform clique expansion `H_{l + 1}^r`
  (`2 ≤ r`).

## Main results

- `PaperLib.UniformHypergraph.card_ordered_pairs_lt`,
  `PaperLib.UniformHypergraph.card_cliquePair`,
  `PaperLib.UniformHypergraph.card_cliqueExpansion_verts`: exact vertex and edge-index counts.
- `PaperLib.UniformHypergraph.embeds_cliqueExpansion_iff`: characterization of embeddings of
  `cliqueExpansion r l` into `H` via an injective core map `φ : Fin (l + 1) → V` and pairwise
  disjoint `(r - 2)`-vertex edge extensions.
- `PaperLib.UniformHypergraph.not_cliqueFree_shadowGraph_of_embeds_cliqueExpansion`: any
  `r`-graph (`2 ≤ r`) containing `cliqueExpansion r l` has an `(l + 1)`-clique in `H.shadowGraph`.
- `PaperLib.UniformHypergraph.not_cliqueFree_shadowGraph_genTriangle_of_embeds`: any `r`-graph
  (`2 ≤ r`) containing `genTriangle r` has an `(r + 1)`-clique in `H.shadowGraph`.
- `PaperLib.UniformHypergraph.not_embeds_cliqueExpansion_of_subset`: size-barrier freeness when
  all hyperedges lie in a subset `U` with `#U < (l + 1) + (r - 2) * (l + 1).choose 2`.
- `PaperLib.UniformHypergraph.embeds_cliqueExpansion_of_not_cliqueFree_shadowGraph`: greedy
  shadow-clique embedding whenever `H.shadowGraph` contains `K_{l + 1}` and every shadow
  `(r - 1)`-tuple satisfies `(l - 1) + (r - 2) * ((l + 1).choose 2 - 1) < #(H.coNeighborhood e)`.

## References

- D. Mubayi and Y. Zhao, *Co-degree density of hypergraphs*, J. Combin. Theory Ser. A **114**
  (2007), no. 6, 1118–1132, `doi:10.1016/j.jcta.2006.11.006`.
- P. Frankl and Z. Füredi, *Exact solution of some Turán-type problems*, J. Combin. Theory Ser. A
  **45** (1987), no. 2, 226–262, `doi:10.1016/0097-3165(87)90016-1`.
- P. Frankl, *An extremal problem for two families of sets*, European J. Combin. **3** (1982),
  no. 2, 125–127, `doi:10.1016/s0195-6698(82)80025-5`.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, Berlin, 2011,
  `doi:10.1007/978-3-642-17364-6`.
* Xizhi Liu, Sijie Ren, Jian Wang, *Positive codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem
  for the generalized triangle*, arXiv:2411.07090 (2024) (source licensed under CC BY 4.0).

## Tags

uniform hypergraph, clique expansion, shadow graph, positive codegree, greedy embedding
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace PaperLib.UniformHypergraph

section CliqueExpansion

variable {V : Type*}

/-- Ordered pair `(fst, snd)` with `fst < snd` in `Fin (l + 1)`, indexing edges of `K_{l + 1}`. -/
@[ext]
structure CliquePair (l : ℕ) : Type where
  /-- First endpoint index in `Fin (l + 1)`. -/
  fst : Fin (l + 1)
  /-- Second endpoint index in `Fin (l + 1)`. -/
  snd : Fin (l + 1)
  /-- Strict inequality `fst < snd` orienting the edge of `K_{l + 1}`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Endpoints of a `CliquePair l` are distinct. -/
lemma CliquePair.ne {l : ℕ} (p : CliquePair l) : p.fst ≠ p.snd := p.lt.ne

instance instFintypeCliquePair (l : ℕ) : Fintype (CliquePair l) :=
  Fintype.ofEquiv { p : Fin (l + 1) × Fin (l + 1) // p.1 < p.2 }
    { toFun := fun p ↦ ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun p ↦ ⟨(p.fst, p.snd), p.lt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The number of strictly ordered pairs `(i, j)` in `Fin n × Fin n` is `n.choose 2`. -/
theorem card_ordered_pairs_lt (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  have heq : { p : Fin n × Fin n // p.1 < p.2 } ≃ Σ j : Fin n, { i : Fin n // i < j } :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i, hij⟩⟩
      invFun := fun ⟨j, ⟨i, hij⟩⟩ ↦ ⟨(i, j), hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib : ∀ j : Fin n, Fintype.card { i : Fin n // i < j } = j.val := fun j ↦
    Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, hk.trans j.isLt⟩, hk⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } |>.trans (Fintype.card_fin j.val)
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  simp_rw [hfib, Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x), Finset.sum_range_id,
    Nat.choose_two_right]

/-- The number of ordered pairs in `CliquePair l` is `(l + 1).choose 2`. -/
theorem card_cliquePair (l : ℕ) :
    Fintype.card (CliquePair l) = (l + 1).choose 2 := by
  have heq : CliquePair l ≃ { p : Fin (l + 1) × Fin (l + 1) // p.1 < p.2 } :=
    { toFun := fun p ↦ ⟨(p.fst, p.snd), p.lt⟩
      invFun := fun p ↦ ⟨p.val.1, p.val.2, p.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, card_ordered_pairs_lt]

/-- Canonical vertex type of the `r`-uniform clique expansion `H_{l + 1}^r`:
`l + 1` core vertices together with `r - 2` subdivision vertices for each pair in `K_{l + 1}`. -/
abbrev CliqueExpansionVert (r l : ℕ) : Type :=
  Fin (l + 1) ⊕ (CliquePair l × Fin (r - 2))

/-- Vertex count of `CliqueExpansionVert r l`: `(l + 1) + (r - 2) * (l + 1).choose 2`. -/
theorem card_cliqueExpansion_verts (r l : ℕ) :
    Fintype.card (CliqueExpansionVert r l) =
      (l + 1) + (r - 2) * (l + 1).choose 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, card_cliquePair,
    Fintype.card_fin, Nat.mul_comm]

/-- The hyperedge of `cliqueExpansion r l` associated with pair `p : CliquePair l`. -/
@[expose]
def cliqueExpansionEdge (r l : ℕ) (p : CliquePair l) :
    Finset (CliqueExpansionVert r l) :=
  {Sum.inl p.fst, Sum.inl p.snd} ∪
    (univ.image (fun k : Fin (r - 2) ↦ Sum.inr (p, k)))

private lemma card_cliqueExpansionEdge {r l : ℕ} (hr : 2 ≤ r) (p : CliquePair l) :
    #(cliqueExpansionEdge r l p) = r := by
  have hp_ne : (Sum.inl p.fst : CliqueExpansionVert r l) ≠ Sum.inl p.snd :=
    fun h ↦ p.ne (Sum.inl.inj h)
  have hdisj : Disjoint
      ({Sum.inl p.fst, Sum.inl p.snd} : Finset (CliqueExpansionVert r l))
      (univ.image (fun k : Fin (r - 2) ↦ Sum.inr (p, k))) := by
    rw [Finset.disjoint_left]
    simp
  rw [cliqueExpansionEdge, card_union_of_disjoint hdisj, card_pair hp_ne,
    card_image_of_injective _ (fun k₁ k₂ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
    card_fin]
  omega

/-- The **`r`-uniform clique expansion** `H_{l + 1}^r` (`2 ≤ r`), obtained by inserting `r - 2`
pairwise disjoint new vertices into each edge of `K_{l + 1}`. -/
@[expose]
def cliqueExpansion (r l : ℕ) : UniformHypergraph r (CliqueExpansionVert r l) where
  edges := if hr : 2 ≤ r then univ.image (cliqueExpansionEdge r l) else ∅
  edge_card e he := by
    split_ifs at he with hr
    · rcases mem_image.mp he with ⟨p, _, rfl⟩
      exact card_cliqueExpansionEdge hr p
    · exact absurd he (notMem_empty e)

/-- Membership characterization for hyperedges of `cliqueExpansion r l`. -/
@[grind =]
lemma mem_edges_cliqueExpansion_iff {r l : ℕ}
    {e : Finset (CliqueExpansionVert r l)} :
    e ∈ (cliqueExpansion r l).edges ↔
      2 ≤ r ∧ ∃ p : CliquePair l, e = cliqueExpansionEdge r l p := by
  dsimp [cliqueExpansion]
  split_ifs with hr
  · simp [hr, eq_comm]
  · simp [hr]

/-- For `2 ≤ r`, `cliqueExpansionEdge r l p` is a hyperedge of `cliqueExpansion r l`. -/
lemma cliqueExpansionEdge_mem_edges {r l : ℕ} (hr : 2 ≤ r) (p : CliquePair l) :
    cliqueExpansionEdge r l p ∈ (cliqueExpansion r l).edges :=
  mem_edges_cliqueExpansion_iff.mpr ⟨hr, p, rfl⟩

/-- For `r < 2`, `cliqueExpansion r l` has no hyperedges. -/
@[simp]
lemma edges_cliqueExpansion_of_lt {r l : ℕ} (hr : r < 2) :
    (cliqueExpansion r l).edges = ∅ := by
  simp [cliqueExpansion, Nat.not_le.mpr hr]

/-- Characterization of embeddings of `cliqueExpansion r l` (`2 ≤ r`) into `H` via an injective
core map `φ : Fin (l + 1) → V` and pairwise disjoint `(r - 2)`-vertex extensions. -/
theorem embeds_cliqueExpansion_iff [DecidableEq V] {r l : ℕ} (hr : 2 ≤ r)
    (H : UniformHypergraph r V) :
    (cliqueExpansion r l).Embeds H ↔
      ∃ (φ : Fin (l + 1) → V) (S : CliquePair l → Finset V),
        Function.Injective φ ∧
        (∀ p, #(S p) = r - 2) ∧
        (∀ p, Disjoint (univ.image φ) (S p)) ∧
        Pairwise (fun p q ↦ Disjoint (S p) (S q)) ∧
        (∀ p, {φ p.fst, φ p.snd} ∪ S p ∈ H.edges) := by
  rw [embeds_iff]
  constructor
  · -- Step 1: Restrict an embedding `f` to the core `Fin (l + 1)` and pair blocks `S p`.
    rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    refine ⟨fun i ↦ f (Sum.inl i),
      fun p ↦ (univ.image (fun k : Fin (r - 2) ↦ Sum.inr (p, k))).image f,
      fun i₁ i₂ h ↦ Sum.inl.inj (hinj h), fun p ↦ ?_, fun p ↦ ?_, ?_, fun p ↦ ?_⟩
    · rw [card_image_of_injective _ hinj,
        card_image_of_injective _ (fun k₁ k₂ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
        card_fin]
    · rw [Finset.disjoint_left]
      simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨i, rfl⟩ ⟨_, ⟨k, rfl⟩, hEq⟩
      exact Sum.inl_ne_inr (hinj hEq.symm)
    · intro p q hpq
      rw [Finset.disjoint_left]
      simp only [mem_image, mem_univ, true_and]
      rintro _ ⟨_, ⟨k₁, rfl⟩, rfl⟩ ⟨_, ⟨k₂, rfl⟩, hEq⟩
      exact hpq (Prod.ext_iff.mp (Sum.inr.inj (hinj hEq.symm))).1
    · have himg : (cliqueExpansionEdge r l p).image f =
          {f (Sum.inl p.fst), f (Sum.inl p.snd)} ∪
            (univ.image (fun k : Fin (r - 2) ↦ Sum.inr (p, k))).image f := by
        rw [cliqueExpansionEdge, image_union, image_insert, image_singleton]
      rw [← himg]
      exact (isHom_iff.mp hhom) _ (cliqueExpansionEdge_mem_edges hr p)
  · -- Step 2: Assemble an injective homomorphism from `φ` and disjoint `(r - 2)`-blocks `S p`.
    rintro ⟨φ, S, hφ_inj, hS_card, hS_core, hS_pair, hS_edge⟩
    let eS : ∀ p : CliquePair l, Fin (r - 2) ≃ S p :=
      fun p ↦ (Equiv.cast (congrArg Fin (hS_card p).symm)).trans (S p).equivFin.symm
    let f : CliqueExpansionVert r l → V
      | Sum.inl i => φ i
      | Sum.inr (p, k) => (eS p k).val
    have hf_inj : Function.Injective f := by
      intro x y hxy
      rcases x with i | ⟨p, k⟩ <;> rcases y with j | ⟨q, m⟩
      · exact congrArg Sum.inl (hφ_inj hxy)
      · exfalso
        have hi : f (Sum.inl i) ∈ univ.image φ := mem_image_of_mem φ (mem_univ i)
        have hq : f (Sum.inr (q, m)) ∈ S q := (eS q m).property
        exact Finset.disjoint_left.mp (hS_core q) hi (hxy ▸ hq)
      · exfalso
        have hp : f (Sum.inr (p, k)) ∈ S p := (eS p k).property
        have hj : f (Sum.inl j) ∈ univ.image φ := mem_image_of_mem φ (mem_univ j)
        exact Finset.disjoint_left.mp (hS_core p) hj (hxy.symm ▸ hp)
      · by_cases hpq : p = q
        · subst hpq
          exact congrArg (fun idx ↦ Sum.inr (p, idx)) ((eS p).injective (Subtype.ext hxy))
        · exfalso
          dsimp only [f] at hxy
          exact Finset.disjoint_left.mp (hS_pair hpq) (eS p k).property (hxy ▸ (eS q m).property)
    have hf_hom : (cliqueExpansion r l).IsHom H f := by
      rw [isHom_iff]
      intro e he
      rcases mem_edges_cliqueExpansion_iff.mp he with ⟨_, p, rfl⟩
      have himg_S :
          (univ.image (fun k : Fin (r - 2) ↦ (Sum.inr (p, k) : CliqueExpansionVert r l))).image f =
            S p := by
        ext v
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact (eS p k).property
        · intro hv
          obtain ⟨k, hk⟩ := (eS p).surjective ⟨v, hv⟩
          exact ⟨Sum.inr (p, k), ⟨k, rfl⟩, congrArg Subtype.val hk⟩
      have himg : (cliqueExpansionEdge r l p).image f = {φ p.fst, φ p.snd} ∪ S p := by
        rw [cliqueExpansionEdge, image_union, image_insert, image_singleton, himg_S]
      rw [himg]
      exact hS_edge p
    exact ⟨f, isEmbed_iff.mpr ⟨hf_inj, hf_hom⟩⟩

/-- If `H` (`2 ≤ r`) contains `cliqueExpansion r l`, then `H.shadowGraph`
contains a `(l + 1)`-clique. -/
theorem not_cliqueFree_shadowGraph_of_embeds_cliqueExpansion [DecidableEq V] {r l : ℕ}
    (hr : 2 ≤ r) {H : UniformHypergraph r V} (hemb : (cliqueExpansion r l).Embeds H) :
    ¬ H.shadowGraph.CliqueFree (l + 1) := by
  rcases (embeds_cliqueExpansion_iff hr H).mp hemb with ⟨φ, S, hφ_inj, _, _, _, hS_edge⟩
  rw [not_cliqueFree_shadowGraph_iff H hr (l + 1)]
  refine ⟨univ.image φ, by rw [card_image_of_injective _ hφ_inj, card_fin], fun u hu v hv huv ↦ ?_⟩
  rcases mem_image.mp hu with ⟨i, _, rfl⟩
  rcases mem_image.mp hv with ⟨j, _, rfl⟩
  have hij : i ≠ j := fun h ↦ huv (congrArg φ h)
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · let p : CliquePair l := ⟨i, j, hij_lt⟩
    exact ⟨{φ i, φ j} ∪ S p, hS_edge p, subset_union_left⟩
  · let p : CliquePair l := ⟨j, i, hji_lt⟩
    refine ⟨{φ j, φ i} ∪ S p, hS_edge p, ?_⟩
    rw [Finset.pair_comm]
    exact subset_union_left

/-- If `H` (`2 ≤ r`) contains `genTriangle r`, then `H.shadowGraph`
contains a `(r + 1)`-clique. -/
theorem not_cliqueFree_shadowGraph_genTriangle_of_embeds [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) {H : UniformHypergraph r V} (hemb : (genTriangle r).Embeds H) :
    ¬ H.shadowGraph.CliqueFree (r + 1) := by
  rcases (embeds_genTriangle_iff hr H).mp hemb with
    ⟨S, x, y, T, hS, _, hxS, hyS, hxy, _, _, _, h1, h2, h3⟩
  rw [not_cliqueFree_shadowGraph_iff H hr (r + 1)]
  refine ⟨insert x (insert y S), ?_, fun u hu v hv huv ↦ ?_⟩
  · have hx_not : x ∉ insert y S := fun h ↦ (mem_insert.mp h).elim hxy hxS
    rw [card_insert_of_notMem hx_not, card_insert_of_notMem hyS, hS]
    omega
  · have hpair_sh : ∀ {a b : V} {E : Finset V}, E ∈ H.edges → a ∈ E → b ∈ E →
        ∃ E' ∈ H.edges, {a, b} ⊆ E' :=
      fun hE ha hb ↦ ⟨_, hE, insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩⟩
    rcases mem_insert.mp hu with hu_eq | hu <;> rcases mem_insert.mp hv with hv_eq | hv
    · exact absurd (hu_eq.trans hv_eq.symm) huv
    · rcases mem_insert.mp hv with hv_eq | hv
      · exact hpair_sh h3 (hu_eq.symm ▸ mem_insert_self x _)
          (hv_eq.symm ▸ mem_insert_of_mem (mem_insert_self y T))
      · exact hpair_sh h1 (hu_eq.symm ▸ mem_insert_self x S) (mem_insert_of_mem hv)
    · rcases mem_insert.mp hu with hu_eq | hu
      · exact hpair_sh h3 (hu_eq.symm ▸ mem_insert_of_mem (mem_insert_self y T))
          (hv_eq.symm ▸ mem_insert_self x _)
      · exact hpair_sh h1 (mem_insert_of_mem hu) (hv_eq.symm ▸ mem_insert_self x S)
    · rcases mem_insert.mp hu with hu_eq | hu <;> rcases mem_insert.mp hv with hv_eq | hv
      · exact absurd (hu_eq.trans hv_eq.symm) huv
      · exact hpair_sh h2 (hu_eq.symm ▸ mem_insert_self y S) (mem_insert_of_mem hv)
      · exact hpair_sh h2 (mem_insert_of_mem hu) (hv_eq.symm ▸ mem_insert_self y S)
      · exact hpair_sh h1 (mem_insert_of_mem hu) (mem_insert_of_mem hv)

/-- If every hyperedge of `H` (`2 ≤ r`) is contained in a vertex subset `U` with
`#U < (l + 1) + (r - 2) * (l + 1).choose 2` (`1 ≤ l`), then `H` is `H_{l+1}^r`-free. -/
theorem not_embeds_cliqueExpansion_of_subset [DecidableEq V] {r l : ℕ} (hr : 2 ≤ r)
    (hl : 1 ≤ l) {H : UniformHypergraph r V} {U : Finset V}
    (hU : ∀ E ∈ H.edges, E ⊆ U)
    (hU_card : #U < (l + 1) + (r - 2) * (l + 1).choose 2) :
    ¬ (cliqueExpansion r l).Embeds H := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hinj : Function.Injective f := (isEmbed_iff.mp hf).1
  have hhom : (cliqueExpansion r l).IsHom H f := (isEmbed_iff.mp hf).2
  have himg_sub : (univ : Finset (CliqueExpansionVert r l)).image f ⊆ U := by
    intro v hv
    rcases mem_image.mp hv with ⟨x, _, rfl⟩
    rcases x with i | ⟨p, k⟩
    · have hp_ex : ∃ p : CliquePair l, i = p.fst ∨ i = p.snd := by
        by_cases hi0 : i.val = 0
        · refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr (by omega)⟩,
            Or.inl (Fin.ext hi0)⟩
        · refine ⟨⟨⟨0, by omega⟩, i, Fin.mk_lt_mk.mpr (by omega)⟩, Or.inr rfl⟩
      rcases hp_ex with ⟨p, rfl | rfl⟩
      · have hE := (isHom_iff.mp hhom) _ (cliqueExpansionEdge_mem_edges hr p)
        exact hU _ hE (mem_image_of_mem f (mem_union_left _ (mem_insert_self _ _)))
      · have hE := (isHom_iff.mp hhom) _ (cliqueExpansionEdge_mem_edges hr p)
        exact hU _ hE (mem_image_of_mem f
          (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))))
    · have hE := (isHom_iff.mp hhom) _ (cliqueExpansionEdge_mem_edges hr p)
      exact hU _ hE (mem_image_of_mem f
        (mem_union_right _ (mem_image_of_mem _ (mem_univ k))))
  have hcard_le := card_le_card himg_sub
  rw [card_image_of_injective _ hinj, card_univ, card_cliqueExpansion_verts] at hcard_le
  omega

private lemma exists_edge_superset_pair_disjoint [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    {H : UniformHypergraph r V} {u v : V} (B : Finset V)
    (hcodeg : ∀ e ∈ H.shadow, #(B \ {u, v}) < #(H.coNeighborhood e))
    (hex : ∃ E ∈ H.edges, {u, v} ⊆ E) :
    ∃ E ∈ H.edges, {u, v} ⊆ E ∧ Disjoint (E \ {u, v}) B := by
  have hind : ∀ (k : ℕ) (E : Finset V), E ∈ H.edges → {u, v} ⊆ E →
      #((E \ {u, v}) ∩ B) = k →
      ∃ E' ∈ H.edges, {u, v} ⊆ E' ∧ Disjoint (E' \ {u, v}) B := by
    intro k
    induction k with
    | zero =>
      intro E hE huvE hk
      refine ⟨E, hE, huvE, Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hk)⟩
    | succ k ih =>
      intro E hE huvE hk
      have hne : ((E \ {u, v}) ∩ B).Nonempty := card_pos.mp (by omega)
      obtain ⟨z, hz⟩ := hne
      rcases mem_inter.mp hz with ⟨hz_sdiff, _hzB⟩
      rcases mem_sdiff.mp hz_sdiff with ⟨hzE, hz_pair⟩
      have hzu : z ≠ u := fun h ↦ hz_pair (by simp [h])
      have hzv : z ≠ v := fun h ↦ hz_pair (by simp [h])
      let e := E.erase z
      have he_sh : e ∈ H.shadow := UniformHypergraph.erase_mem_shadow hE hzE
      have he_card : #e = r - 1 := by
        rw [card_erase_of_mem hzE, H.edge_card E hE]
      have huv_e : {u, v} ⊆ e := insert_subset_iff.mpr
        ⟨mem_erase.mpr ⟨hzu.symm, huvE (mem_insert_self u {v})⟩,
         singleton_subset_iff.mpr (mem_erase.mpr ⟨hzv.symm, huvE (by simp)⟩)⟩
      have hlt : #(B \ {u, v}) < #(H.coNeighborhood e) := hcodeg e he_sh
      have hnot_sub : ¬ (H.coNeighborhood e ⊆ B \ {u, v}) :=
        fun hsub ↦ absurd (card_le_card hsub) (not_le_of_gt hlt)
      obtain ⟨w, hw_co, hw_not_sdiff⟩ := not_subset.mp hnot_sub
      have hw_not_e : w ∉ e := notMem_coNeighborhood_of_card hr he_card hw_co
      have hwu : w ≠ u := fun h ↦ hw_not_e (h ▸ huv_e (mem_insert_self u {v}))
      have hwv : w ≠ v := fun h ↦ hw_not_e (h ▸ huv_e (by simp))
      have hwB : w ∉ B := fun hwB ↦ hw_not_sdiff (mem_sdiff.mpr ⟨hwB, by simp [hwu, hwv]⟩)
      have hE' : insert w e ∈ H.edges := mem_coNeighborhood_iff.mp hw_co
      have huvE' : {u, v} ⊆ insert w e := huv_e.trans (subset_insert w e)
      have hinter_eq : ((insert w e \ {u, v}) ∩ B) = ((E \ {u, v}) ∩ B).erase z := by
        ext x
        simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton, mem_erase, e]
        by_cases hxw : x = w
        · subst hxw
          simp [hwB]
        · simp only [hxw, false_or]
          tauto
      have hk' : #((insert w e \ {u, v}) ∩ B) = k := by
        rw [hinter_eq, card_erase_of_mem hz, hk]
        omega
      exact ih (insert w e) hE' huvE' hk'
  rcases hex with ⟨E, hE, huvE⟩
  exact hind #((E \ {u, v}) ∩ B) E hE huvE rfl

/-- **Greedy shadow-clique expansion**: if `2 ≤ r`, `1 ≤ l`, `H.shadowGraph`
contains `K_{l + 1}`, and every shadow `(r - 1)`-tuple `e ∈ H.shadow` satisfies
`(l - 1) + (r - 2) * ((l + 1).choose 2 - 1) < #(H.coNeighborhood e)`, then
`cliqueExpansion r l` embeds into `H`. -/
theorem embeds_cliqueExpansion_of_not_cliqueFree_shadowGraph [DecidableEq V] {r l : ℕ}
    (hr : 2 ≤ r) {H : UniformHypergraph r V}
    (hcl : ¬ H.shadowGraph.CliqueFree (l + 1))
    (hcodeg : ∀ e ∈ H.shadow, (l - 1) + (r - 2) * ((l + 1).choose 2 - 1) < #(H.coNeighborhood e)) :
    (cliqueExpansion r l).Embeds H := by
  -- Step 1: Extract an `(l + 1)`-clique `K` in `H.shadowGraph` and enumerate `CliquePair l`.
  rcases (not_cliqueFree_shadowGraph_iff H hr (l + 1)).mp hcl with
    ⟨K, hK_card, hK_pair⟩
  let φ : Fin (l + 1) → V := fun i ↦ (K.equivFin.symm (Fin.cast hK_card.symm i)).val
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦
    Fin.cast_injective hK_card.symm (K.equivFin.symm.injective (Subtype.ext h))
  have hφ_mem : ∀ i : Fin (l + 1), φ i ∈ K := fun i ↦
    (K.equivFin.symm (Fin.cast hK_card.symm i)).property
  let m : ℕ := Fintype.card (CliquePair l)
  have hm_eq : m = (l + 1).choose 2 := card_cliquePair l
  let enum : Fin m → CliquePair l := (Fintype.equivFin (CliquePair l)).symm
  -- Step 2: Inductively construct pairwise disjoint `(r - 2)`-extensions for the first `k` pairs.
  have hind : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ S : Fin k → Finset V,
        (∀ i : Fin k, #(S i) = r - 2) ∧
        (∀ i : Fin k, Disjoint (univ.image φ) (S i)) ∧
        Pairwise (fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂)) ∧
        (∀ i : Fin k,
          let p := enum ⟨i.val, by omega⟩
          {φ p.fst, φ p.snd} ∪ S i ∈ H.edges) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, hS_card, hS_core, hS_pair, hS_edge⟩ := ih (by omega)
      let p : CliquePair l := enum ⟨k, hk⟩
      let B : Finset V := (univ.image φ) ∪ (univ.biUnion S)
      have hp_ne : φ p.fst ≠ φ p.snd := hφ_inj.ne p.ne
      have hpair_sub : ({φ p.fst, φ p.snd} : Finset V) ⊆ univ.image φ :=
        insert_subset_iff.mpr
          ⟨mem_image_of_mem φ (mem_univ p.fst),
           singleton_subset_iff.mpr (mem_image_of_mem φ (mem_univ p.snd))⟩
      have hB_sdiff_sub : B \ {φ p.fst, φ p.snd} ⊆
          ((univ.image φ) \ {φ p.fst, φ p.snd}) ∪ (univ.biUnion S) := by
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hxB, hx_pair⟩
        rcases mem_union.mp hxB with hx_core | hx_S
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx_core, hx_pair⟩)
        · exact mem_union_right _ hx_S
      have hB_card_le : #(B \ {φ p.fst, φ p.snd}) ≤
          (l - 1) + (r - 2) * ((l + 1).choose 2 - 1) := by
        calc
          #(B \ {φ p.fst, φ p.snd})
            ≤ #(((univ.image φ) \ {φ p.fst, φ p.snd}) ∪ (univ.biUnion S)) :=
              card_le_card hB_sdiff_sub
          _ ≤ #((univ.image φ) \ {φ p.fst, φ p.snd}) + #(univ.biUnion S) :=
              card_union_le _ _
          _ ≤ ((l + 1) - 2) + ∑ i : Fin k, #(S i) := by
              rw [card_sdiff_of_subset hpair_sub, card_image_of_injective _ hφ_inj,
                card_univ, Fintype.card_fin, card_pair hp_ne]
              exact Nat.add_le_add_left card_biUnion_le _
          _ = (l - 1) + k * (r - 2) := by
              simp only [hS_card, sum_const, card_fin, smul_eq_mul]
              omega
          _ ≤ (l - 1) + (r - 2) * ((l + 1).choose 2 - 1) := by
              rw [Nat.mul_comm k (r - 2)]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left (r - 2) (by omega)) _
      obtain ⟨E, hE_mem, hpair_E, hE_disj⟩ :=
        exists_edge_superset_pair_disjoint (by omega) B
          (fun e he ↦ lt_of_le_of_lt hB_card_le (hcodeg e he))
          (hK_pair (φ p.fst) (hφ_mem p.fst) (φ p.snd) (hφ_mem p.snd) hp_ne)
      let S_new : Finset V := E \ {φ p.fst, φ p.snd}
      have hS_new_card : #S_new = r - 2 := by
        rw [card_sdiff_of_subset hpair_E, H.edge_card E hE_mem, card_pair hp_ne]
      have hS_new_core : Disjoint (univ.image φ) S_new :=
        (hE_disj.mono_right subset_union_left).symm
      have hS_new_prev : ∀ i : Fin k, Disjoint (S i) S_new := fun i ↦
        (hE_disj.mono_right ((subset_biUnion_of_mem S (mem_univ i)).trans subset_union_right)).symm
      have hS_new_edge : {φ p.fst, φ p.snd} ∪ S_new ∈ H.edges := by
        rwa [union_sdiff_of_subset hpair_E]
      refine ⟨Fin.snoc S S_new, fun i ↦ ?_, fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hS_new_card
        · simpa [Fin.snoc_castSucc] using hS_card j
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hS_new_core
        · simpa [Fin.snoc_castSucc] using hS_core j
      · revert i₂ hi
        refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
        · intro i₂ hi
          revert hi
          refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
          · intro h
            exact absurd rfl h
          · intro _
            simpa [Fin.snoc_last, Fin.snoc_castSucc] using (hS_new_prev j₂).symm
        · intro i₂ hi
          revert hi
          refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
          · intro _
            simpa [Fin.snoc_castSucc, Fin.snoc_last] using hS_new_prev j₁
          · intro h
            simpa [Fin.snoc_castSucc] using hS_pair (fun hEq ↦ h (congrArg Fin.castSucc hEq))
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hS_new_edge
        · simpa [Fin.snoc_castSucc] using hS_edge j
  -- Step 3: Reindex the `m` blocks along `CliquePair l` and invoke `embeds_cliqueExpansion_iff`.
  obtain ⟨S_fin, hS_card, hS_core, hS_pair, hS_edge⟩ := hind m le_rfl
  let eqv := Fintype.equivFin (CliquePair l)
  let S : CliquePair l → Finset V := fun p ↦ S_fin (eqv p)
  rw [embeds_cliqueExpansion_iff hr H]
  refine ⟨φ, S, hφ_inj, fun p ↦ hS_card (eqv p), fun p ↦ hS_core (eqv p),
    fun p q hpq ↦ hS_pair (eqv.injective.ne hpq), fun p ↦ ?_⟩
  have hp_eq : enum ⟨(eqv p).val, (eqv p).isLt⟩ = p := by
    simp [enum, eqv]
  have he := hS_edge (eqv p)
  dsimp only at he
  rwa [hp_eq] at he

end CliqueExpansion

end PaperLib.UniformHypergraph
