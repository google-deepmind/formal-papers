module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.Hypergraph.CopyPacking
public import PaperLib.Combinatorics.Hypergraph.Linear
public import PaperLib.Combinatorics.Hypergraph.LooseForest
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Steiner `2`-Design Bridges, Linear Turán Calculus, and Loose Hypertrees

This module extends `PaperLib.Combinatorics.Hypergraph.LinearBerge` and
`PaperLib.Combinatorics.Hypergraph.Linear` over `TauCeti.UniformHypergraph` with:

1. **Steiner `2`-design bridge and disjoint-union linearity**: `IsLinear.of_embeds`,
   `IsLinear.restrict`, `isLinear_mapEquiv`, `IsLinear.sigmaUnion`, `IsLinear.disjointCopies`,
   `IsLinear.degree_mul_sub_one_le`, the Steiner `2`-design equality criterion
   `IsLinear.card_edges_mul_choose_eq_iff_isBIBD`, the `ofBIBD` constructor with regularity and size
   identities (`isLinear_ofBIBD`, `degree_mul_sub_one_of_isBIBD`,
   `card_edges_mul_choose_of_isBIBD`, `degree_ofBIBD_mul_sub_one`, `card_edges_ofBIBD_mul_choose`),
   and Playfair parallel uniqueness in `S(2, r, r ^ 2)` (`existsUnique_edge_disjoint_of_isBIBD_sq`).
2. **Additional linear Turán calculus**: attainment and lower-bound principles for
   `linearTuranNumber` (`exists_isLinear_isFree_card_edges_eq_linearTuranNumber`,
   `le_linearTuranNumber_of_exists`), binomial/quadratic bounds and family antitonicity
   (`linearTuranNumber_le_choose`, `linearTuranNumber_mul_choose_two_le`,
   `linearTuranNumber_mono_family`), and missing helpers for `linearExtremalNumber`
   (`le_linearExtremalNumber_of_exists`, `linearExtremalNumber_le_choose`,
   `linearExtremalNumber_mul_choose_two_le`, `linearExtremalNumber_activeCore_eq_of_le`).
3. **Graph expansions and loose hypertree embeddings**: `graphExpansion`,
   `mem_edges_graphExpansion_iff`, `card_edges_graphExpansion`, `isExactBerge_graphExpansion`,
   `isLinear_graphExpansion`, `isLooseForest_graphExpansion`,
   `isLooseHypertree_graphExpansion`, `IsLooseHypertree.embeds_sigmaUnion_iff`,
   `IsLooseHypertree.embeds_disjointCopies_iff`, and `embeds_graphExpansion_starGraph_iff`.
4. **Non-vacuity and separation witnesses**: the `ofBIBD`-realized `7`-edge `3`-regular Fano
   hypergraph on `Fin 7` (`fanoBIBDHypergraph`), strict separation between `linearExtremalNumber`
   (`= 1`) and `singleTuranNumber` (`= 4`) on `Fin 4` for `P_2^{(3)}`, and strict separation on
   `Fin 5` for `S_2^{(3)}`.
5. **Open conjecture interface**: `LinearPathFourConjectureAt` and `LinearPathFourConjecture`.

## Main declarations

- `TauCeti.UniformHypergraph.IsLinear.of_embeds`, `IsLinear.restrict`, `isLinear_mapEquiv`,
  `IsLinear.sigmaUnion`, `IsLinear.disjointCopies`, `IsLinear.degree_mul_sub_one_le`,
  `IsLinear.card_edges_mul_choose_eq_iff_isBIBD`
- `TauCeti.UniformHypergraph.ofBIBD`, `isLinear_ofBIBD`, `degree_mul_sub_one_of_isBIBD`,
  `card_edges_mul_choose_of_isBIBD`, `existsUnique_edge_disjoint_of_isBIBD_sq`
- `TauCeti.UniformHypergraph.exists_isLinear_isFree_card_edges_eq_linearTuranNumber`,
  `le_linearTuranNumber_of_exists`, `linearTuranNumber_le_choose`,
  `linearTuranNumber_mul_choose_two_le`, `linearTuranNumber_mono_family`,
  `le_linearExtremalNumber_of_exists`, `linearExtremalNumber_le_choose`,
  `linearExtremalNumber_mul_choose_two_le`, `linearExtremalNumber_activeCore_eq_of_le`
- `TauCeti.UniformHypergraph.graphExpansion`, `mem_edges_graphExpansion_iff`,
  `card_edges_graphExpansion`, `isExactBerge_graphExpansion`, `isLinear_graphExpansion`,
  `isLooseForest_graphExpansion`, `isLooseHypertree_graphExpansion`,
  `IsLooseHypertree.embeds_sigmaUnion_iff`, `IsLooseHypertree.embeds_disjointCopies_iff`,
  `embeds_graphExpansion_starGraph_iff`
- `TauCeti.UniformHypergraph.fanoBIBDHypergraph`,
  `isBIBD_edges_fanoBIBDHypergraph`, `isLinear_fanoBIBDHypergraph`, `card_edges_fanoBIBDHypergraph`,
  `degree_fanoBIBDHypergraph`, `linearExtremalNumber_expansion_pathGraph_three_four`,
  `singleTuranNumber_expansion_pathGraph_three_four`,
  `linearExtremalNumber_expansion_starGraph_two_five`,
  `four_le_singleTuranNumber_expansion_starGraph_two_five`
- `TauCeti.UniformHypergraph.LinearPathFourConjectureAt`,
  `TauCeti.UniformHypergraph.LinearPathFourConjecture`

## References

* Rajat Adak, Pragya Verma, *Bounds on Linear Turán Number for Trees*, arXiv:2601.17325 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Disjoint-Union Linearity and Steiner `2`-Design Bridge -/

section LinearUniform

variable {r : ℕ} {U V W : Type*}

/-- Any `r`-uniform hypergraph that embeds into a linear hypergraph is linear. -/
theorem IsLinear.of_embeds [DecidableEq V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (hH : H.IsLinear) (hemb : F.Embeds H) : F.IsLinear := by
  rcases embeds_iff.mp hemb with ⟨_, hf⟩; exact hf.isLinear hH

/-- Every subtype restriction `H.restrict S` of a linear hypergraph `H` is linear. -/
theorem IsLinear.restrict [DecidableEq V] {H : UniformHypergraph r V} (hH : H.IsLinear)
    (S : Finset V) : (H.restrict S).IsLinear :=
  hH.of_embeds (H.restrict_embeds S)

/-- Pushing forward along an equivalence `φ : U ≃ V` preserves and reflects linearity. -/
@[simp, grind =]
theorem isLinear_mapEquiv (φ : U ≃ V) (H : UniformHypergraph r U) :
    (H.mapEquiv φ).IsLinear ↔ H.IsLinear :=
  (H.isoMapEquiv φ).isLinear_iff.symm

private def disjointCopiesIsoSigmaUnion [DecidableEq W] (q : ℕ) (G : UniformHypergraph r W) :
    (disjointCopies q G).Iso (sigmaUnion (fun _ : Fin q ↦ G)) where
  toEquiv := (Equiv.sigmaEquivProd (Fin q) W).symm
  mem_edges_iff _ _ := by
    rw [mem_edges_disjointCopies_iff, mem_edges_sigmaUnion_iff]
    refine ⟨fun ⟨i, e₀, he₀, hEq⟩ ↦ ⟨i, e₀, he₀, by rw [← hEq, Finset.map_map]; rfl⟩,
      fun ⟨i, e₀, he₀, hEq⟩ ↦ ⟨i, e₀, he₀, ?_⟩⟩
    apply Finset.map_injective (Equiv.sigmaEquivProd (Fin q) W).symm.toEmbedding
    rw [← hEq, Finset.map_map]; rfl

/-- For arbitrary uniformity `r : ℕ`, the heterogeneous vertex-disjoint union `sigmaUnion F` of a
finite family of linear `r`-uniform hypergraphs is linear. -/
theorem IsLinear.sigmaUnion {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, DecidableEq (W i)] {F : ∀ i, UniformHypergraph r (W i)}
    (h : ∀ i, (F i).IsLinear) : (UniformHypergraph.sigmaUnion F).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_sigmaUnion_iff.mp he₁ with ⟨i₁, a₁, ha₁, rfl⟩
  rcases mem_edges_sigmaUnion_iff.mp he₂ with ⟨i₂, a₂, ha₂, rfl⟩
  by_cases hij : i₁ = i₂
  · subst hij
    have hane : a₁ ≠ a₂ := fun hEq ↦ hne (congrArg (Finset.map _) hEq)
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    rcases mem_map.mp (mem_inter.mp hx).1 with ⟨u₁, hu₁, rfl⟩
    rcases mem_map.mp (mem_inter.mp hx).2 with ⟨u₁', hu₁', hEq₁⟩
    rcases mem_map.mp (mem_inter.mp hy).1 with ⟨v₁, hv₁, rfl⟩
    rcases mem_map.mp (mem_inter.mp hy).2 with ⟨v₁', hv₁', hEq₂⟩
    exact congrArg (Sigma.mk i₁) (card_le_one.mp ((h i₁).card_inter_le_one ha₁ ha₂ hane)
      u₁ (mem_inter.mpr ⟨hu₁, sigma_mk_injective hEq₁ ▸ hu₁'⟩)
      v₁ (mem_inter.mpr ⟨hv₁, sigma_mk_injective hEq₂ ▸ hv₁'⟩))
  · refine card_le_one.mpr fun x hx ↦ ?_
    rcases mem_map.mp (mem_inter.mp hx).1 with ⟨_, _, rfl⟩
    rcases mem_map.mp (mem_inter.mp hx).2 with ⟨_, _, hEq⟩
    exact (hij (congrArg Sigma.fst hEq).symm).elim

/-- For arbitrary `r, k : ℕ`, the vertex-disjoint union `disjointCopies k F` of `k` copies of a
linear `r`-uniform hypergraph `F` is linear. -/
theorem IsLinear.disjointCopies {F : UniformHypergraph r W} (h : F.IsLinear) (k : ℕ) :
    (UniformHypergraph.disjointCopies k F).IsLinear := by
  classical
  exact (disjointCopiesIsoSigmaUnion k F).isLinear_iff.mpr (IsLinear.sigmaUnion fun _ ↦ h)

/-- Vertex-degree bound in a linear `r`-uniform hypergraph on a finite vertex type `V`:
`H.degree x * (r - 1) ≤ Fintype.card V - 1` for every `x : V`. -/
theorem IsLinear.degree_mul_sub_one_le [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hH : H.IsLinear) (x : V) :
    H.degree x * (r - 1) ≤ Fintype.card V - 1 := by
  have hdisj : (H.incEdges x : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.erase x) := by
    intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases mem_erase.mp hy₁ with ⟨hyx, hye₁⟩; rcases mem_erase.mp hy₂ with ⟨_, hye₂⟩
    exact hne (hH.eq_of_pair_subset (mem_incEdges_iff.mp he₁).1 (mem_incEdges_iff.mp he₂).1
      hyx.symm (mem_incEdges_iff.mp he₁).2 hye₁ (mem_incEdges_iff.mp he₂).2 hye₂)
  have hsub : (H.incEdges x).biUnion (fun e ↦ e.erase x) ⊆ (univ : Finset V).erase x := fun y hy ↦
    let ⟨_, _, hye⟩ := mem_biUnion.mp hy; mem_erase.mpr ⟨(mem_erase.mp hye).1, mem_univ y⟩
  calc H.degree x * (r - 1)
      = ∑ _e ∈ H.incEdges x, (r - 1) := by rw [degree_def, sum_const, smul_eq_mul]
    _ = ∑ e ∈ H.incEdges x, #(e.erase x) := sum_congr rfl fun e he ↦ by
          rcases mem_incEdges_iff.mp he with ⟨heH, hxe⟩
          rw [card_erase_of_mem hxe, H.edge_card e heH]
    _ = #((H.incEdges x).biUnion (fun e ↦ e.erase x)) := (card_biUnion hdisj).symm
    _ ≤ #((univ : Finset V).erase x) := card_le_card hsub
    _ = Fintype.card V - 1 := by rw [card_erase_of_mem (mem_univ x), card_univ]

private lemma sum_card_filter_powersetCard_two [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∑ T ∈ (univ : Finset V).powersetCard 2, #(H.edges.filter (T ⊆ ·)) =
      #H.edges * r.choose 2 := by
  calc ∑ T ∈ (univ : Finset V).powersetCard 2, #(H.edges.filter (T ⊆ ·))
      = ∑ T ∈ (univ : Finset V).powersetCard 2, ∑ e ∈ H.edges, if T ⊆ e then 1 else 0 :=
          sum_congr rfl fun _ _ ↦ card_filter _ _
    _ = ∑ e ∈ H.edges, ∑ T ∈ (univ : Finset V).powersetCard 2, if T ⊆ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ H.edges, #(((univ : Finset V).powersetCard 2).filter (· ⊆ e)) :=
          sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
    _ = ∑ e ∈ H.edges, #(e.powersetCard 2) := sum_congr rfl fun e _ ↦ by
          congr 1; ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
          exact and_comm
    _ = ∑ _e ∈ H.edges, r.choose 2 := sum_congr rfl fun e he ↦ by
          rw [card_powersetCard, H.edge_card e he]
    _ = #H.edges * r.choose 2 := by rw [sum_const, smul_eq_mul]

/-- **Steiner `2`-design equality criterion**: for `2 ≤ r` and `2 ≤ Fintype.card V`, a linear
`r`-uniform hypergraph `H` on `V` attains `#H.edges * r.choose 2 = (Fintype.card V).choose 2` if
and only if `H.edges` is a `(Fintype.card V, r, 1)`-BIBD (a Steiner `2`-design `S(2, r, |V|)`). -/
theorem IsLinear.card_edges_mul_choose_eq_iff_isBIBD [Fintype V] {H : UniformHypergraph r V}
    (hH : H.IsLinear) (hr : 2 ≤ r) (hV : 2 ≤ Fintype.card V) :
    #H.edges * r.choose 2 = (Fintype.card V).choose 2 ↔
      H.edges.IsBIBD (Fintype.card V) r 1 := by
  classical
  refine ⟨fun hEq ↦ ?_, fun hB ↦ by simpa using hB.card_mul_choose_eq⟩
  have hpos : 0 < (Fintype.card V).choose 2 := Nat.choose_pos hV
  have hBne : H.edges.Nonempty := card_pos.mp (by
    by_contra h0; rw [not_lt, Nat.le_zero] at h0; rw [h0, zero_mul] at hEq; omega)
  have hle_all : ∀ T ∈ (univ : Finset V).powersetCard 2, #(H.edges.filter (T ⊆ ·)) ≤ 1 := by
    intro T hT
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
    simpa [codegree_def] using hH.codegree_pair_le_one huv
  have hall_one : ∀ T : Finset V, #T = 2 → #(H.edges.filter (T ⊆ ·)) = 1 := fun T hT ↦ by
    have hTmem : T ∈ (univ : Finset V).powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ T, hT⟩
    by_contra hne1
    have hstrict := sum_lt_sum hle_all ⟨T, hTmem, lt_of_le_of_ne (hle_all T hTmem) hne1⟩
    rw [sum_card_filter_powersetCard_two H, sum_const, card_powersetCard, card_univ, smul_eq_mul,
      mul_one] at hstrict
    omega
  have hdes := Finset.isTDesign_of_card_filter_subset_eq rfl hBne hr H.edge_card
    (fun S₁ S₂ hS₁ hS₂ ↦ (hall_one S₁ hS₁).trans (hall_one S₂ hS₂).symm)
  rwa [hEq, Nat.div_self hpos, ← Finset.isBIBD_def] at hdes

/-! ### Steiner `2`-design hypergraph constructor and Playfair parallel uniqueness -/

/-- The `r`-uniform hypergraph on `V` whose hyperedges are the blocks of a `(v, r, 1)`-BIBD
(Steiner `2`-design `S(2, r, v)`). -/
def ofBIBD [Fintype V] {v : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v r 1) :
    UniformHypergraph r V where
  edges := B
  edge_card _ he := hB.card_block he

lemma ofBIBD_def [Fintype V] {v : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v r 1) :
    ofBIBD hB = ⟨B, fun _ he ↦ hB.card_block he⟩ := by rfl

@[simp, grind =]
lemma edges_ofBIBD [Fintype V] {v : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v r 1) :
    (ofBIBD hB).edges = B := by rfl

@[grind =]
lemma mem_edges_ofBIBD_iff [Fintype V] {v : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v r 1)
    {e : Finset V} : e ∈ (ofBIBD hB).edges ↔ e ∈ B := by rfl

@[simp]
lemma degree_ofBIBD [Fintype V] [DecidableEq V] {v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v r 1) (x : V) : (ofBIBD hB).degree x = #(B.filter (x ∈ ·)) := by
  rw [degree_def, incEdges_def, edges_ofBIBD]

/-- The `r`-uniform hypergraph `ofBIBD hB` of any `(v, r, 1)`-BIBD is linear. -/
theorem isLinear_ofBIBD [Fintype V] {v : ℕ} {B : Finset (Finset V)} (hB : B.IsBIBD v r 1) :
    (ofBIBD hB).IsLinear := by
  classical
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne; rw [edges_ofBIBD] at he₁ he₂
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  by_contra hxy
  have hf₁ : e₁ ∈ B.filter ({x, y} ⊆ ·) := mem_filter.mpr
    ⟨he₁, insert_subset (mem_inter.mp hx).1 (singleton_subset_iff.mpr (mem_inter.mp hy).1)⟩
  have hf₂ : e₂ ∈ B.filter ({x, y} ⊆ ·) := mem_filter.mpr
    ⟨he₂, insert_subset (mem_inter.mp hx).2 (singleton_subset_iff.mpr (mem_inter.mp hy).2)⟩
  have hle2 : 2 ≤ #(B.filter ({x, y} ⊆ ·)) := by
    simpa [card_pair hne] using card_le_card (insert_subset hf₁ (singleton_subset_iff.mpr hf₂))
  have heq1 := hB.card_filter_subset_eq (card_pair hxy); omega

/-- Point-degree identity for an `r`-uniform hypergraph whose hyperedges form a `(v, r, 1)`-BIBD:
`H.degree x * (r - 1) = v - 1` for every vertex `x : V`. -/
theorem degree_mul_sub_one_of_isBIBD [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {v : ℕ} (hB : H.edges.IsBIBD v r 1) (x : V) :
    H.degree x * (r - 1) = v - 1 := by
  simpa [degree_def, incEdges_def] using hB.card_filter_mem_mul_eq (by decide : 1 ≤ 2) x

/-- Total hyperedge identity for an `r`-uniform hypergraph whose hyperedges form a
`(v, r, 1)`-BIBD: `#H.edges * r.choose 2 = v.choose 2`. -/
theorem card_edges_mul_choose_of_isBIBD [Fintype V] {H : UniformHypergraph r V} {v : ℕ}
    (hB : H.edges.IsBIBD v r 1) : #H.edges * r.choose 2 = v.choose 2 := by
  simpa using hB.card_mul_choose_eq

/-- Point-degree identity for `ofBIBD hB`: `(ofBIBD hB).degree x * (r - 1) = v - 1`. -/
theorem degree_ofBIBD_mul_sub_one [Fintype V] [DecidableEq V] {v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v r 1) (x : V) : (ofBIBD hB).degree x * (r - 1) = v - 1 :=
  degree_mul_sub_one_of_isBIBD (H := ofBIBD hB) hB x

/-- Total hyperedge identity for `ofBIBD hB`: `#(ofBIBD hB).edges * r.choose 2 = v.choose 2`. -/
theorem card_edges_ofBIBD_mul_choose [Fintype V] {v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsBIBD v r 1) : #(ofBIBD hB).edges * r.choose 2 = v.choose 2 :=
  card_edges_mul_choose_of_isBIBD (H := ofBIBD hB) hB

/-- **Playfair parallel uniqueness in affine-order Steiner `2`-designs `S(2, r, r ^ 2)`**:
for any `2 ≤ r`, any `r`-uniform hypergraph `H` on a finite type `V` whose hyperedge family
`H.edges` forms an `(r ^ 2, r, 1)`-BIBD (so `Fintype.card V = r ^ 2`), any hyperedge `e ∈ H.edges`,
and any vertex `v ∉ e`, there exists a unique hyperedge `f ∈ H.edges` passing through `v` and
disjoint from `e`. -/
theorem existsUnique_edge_disjoint_of_isBIBD_sq [Fintype V] (hr : 2 ≤ r)
    {H : UniformHypergraph r V} (hB : H.edges.IsBIBD (r ^ 2) r 1) {e : Finset V} (he : e ∈ H.edges)
    {v : V} (hv : v ∉ e) : ∃! f ∈ H.edges, v ∈ f ∧ Disjoint f e := by
  classical
  have hlin : H.IsLinear := by
    have hEq : H = ofBIBD hB := by ext g; rw [edges_ofBIBD]
    exact hEq ▸ isLinear_ofBIBD hB
  have hsq : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show 2 + d - 1 = d + 1 by omega, show (2 + d) ^ 2 = (d ^ 2 + 4 * d + 3) + 1 by ring,
      Nat.add_sub_cancel]; ring
  have hdeg_mul : #(H.edges.filter (v ∈ ·)) * (r - 1) = (r + 1) * (r - 1) := by
    have hd := degree_mul_sub_one_of_isBIBD hB v
    rw [degree_def, incEdges_def] at hd
    exact hd.trans hsq
  have hdeg : #(H.edges.filter (v ∈ ·)) = r + 1 :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) hdeg_mul
  let Pv : Finset (Finset V) := H.edges.filter (v ∈ ·)
  let Meet : Finset (Finset V) := Pv.filter (fun f ↦ ¬ Disjoint f e)
  let Par : Finset (Finset V) := Pv.filter (fun f ↦ Disjoint f e)
  have hsum_inter : ∑ f ∈ Pv, #(f ∩ e) = r := by
    calc ∑ f ∈ Pv, #(f ∩ e)
        = ∑ f ∈ Pv, ∑ u ∈ e, if u ∈ f then 1 else 0 := sum_congr rfl fun f _ ↦ by
            rw [inter_comm, ← filter_mem_eq_inter, card_filter]
      _ = ∑ u ∈ e, ∑ f ∈ Pv, if u ∈ f then 1 else 0 := sum_comm
      _ = ∑ u ∈ e, #(Pv.filter (u ∈ ·)) := sum_congr rfl fun _ _ ↦ (card_filter _ _).symm
      _ = ∑ u ∈ e, #(H.edges.filter ({v, u} ⊆ ·)) := sum_congr rfl fun u _ ↦ by
            congr 1; ext f; simp [Pv, insert_subset_iff, singleton_subset_iff, and_assoc]
      _ = ∑ u ∈ e, 1 := sum_congr rfl fun u hu ↦
            hB.card_filter_subset_eq (card_pair fun hEq ↦ hv (hEq ▸ hu))
      _ = r := by rw [sum_const, smul_eq_mul, mul_one, hB.card_block he]
  have hsum_meet : ∑ f ∈ Pv, #(f ∩ e) = #Meet := by
    rw [← sum_filter_add_sum_filter_not Pv (fun f ↦ ¬ Disjoint f e)]
    have h1 : ∑ f ∈ Meet, #(f ∩ e) = #Meet := by
      calc ∑ f ∈ Meet, #(f ∩ e)
          = ∑ _f ∈ Meet, 1 := sum_congr rfl fun f hf ↦ by
              rcases mem_filter.mp hf with ⟨hfPv, hnd⟩
              rcases mem_filter.mp hfPv with ⟨hfB, hvf⟩
              have hle1 : #(f ∩ e) ≤ 1 := hlin.card_inter_le_one hfB he
                (fun hEq ↦ hv (hEq ▸ hvf))
              have hpos : 0 < #(f ∩ e) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hnd)
              omega
        _ = #Meet := by rw [sum_const, smul_eq_mul, mul_one]
    have h0 : ∑ f ∈ Pv.filter (fun f ↦ ¬ ¬ Disjoint f e), #(f ∩ e) = 0 :=
      sum_eq_zero fun f hf ↦ card_eq_zero.mpr <| disjoint_iff_inter_eq_empty.mp <|
        Decidable.not_not.mp (mem_filter.mp hf).2
    change ∑ f ∈ Meet, #(f ∩ e) + ∑ f ∈ Pv.filter (fun f ↦ ¬ ¬ Disjoint f e), #(f ∩ e) = #Meet
    rw [h1, h0, add_zero]
  have hsum : #Par + #Meet = #Pv := card_filter_add_card_filter_not _
  rw [← hsum_meet, hsum_inter, show #Pv = r + 1 from hdeg] at hsum
  obtain ⟨f₀, hf₀⟩ := card_eq_one.mp (by omega : #Par = 1)
  have hmem_iff : ∀ f : Finset V, (f ∈ H.edges ∧ v ∈ f ∧ Disjoint f e) ↔ f = f₀ := fun f ↦ by
    rw [← mem_singleton, ← hf₀]; simp only [Par, Pv, mem_filter, and_assoc]
  exact ⟨f₀, (hmem_iff f₀).mpr rfl, fun f hf ↦ (hmem_iff f).mp hf⟩

end LinearUniform

/-! ### 2. Additional Linear Turán Calculus -/

section LinearTuran

variable {r : ℕ} {U V W : Type*}

/-- If `(empty r (Fin n)).IsFree ℱ`, then some linear `ℱ`-free `r`-uniform hypergraph on `Fin n`
attains `linearTuranNumber r ℱ n`. -/
theorem exists_isLinear_isFree_card_edges_eq_linearTuranNumber {n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hempty : (empty r (Fin n)).IsFree ℱ) :
    ∃ H : UniformHypergraph r (Fin n),
      H.IsLinear ∧ H.IsFree ℱ ∧ #H.edges = linearTuranNumber r ℱ n := by
  rcases Finset.exists_mem_eq_sup (linearFreeHypergraphs r ℱ n)
    ⟨empty r (Fin n), mem_linearFreeHypergraphs_iff.mpr ⟨hempty, isLinear_empty⟩⟩
    (fun G ↦ #G.edges) with ⟨H, hH, hEq⟩
  rcases mem_linearFreeHypergraphs_iff.mp hH with ⟨hfree, hlin⟩
  exact ⟨H, hlin, hfree, by rw [linearTuranNumber_def, hEq]⟩

/-- Lower-bound witness principle for `linearTuranNumber`. -/
theorem le_linearTuranNumber_of_exists {n m : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (h : ∃ H : UniformHypergraph r (Fin n), H.IsLinear ∧ H.IsFree ℱ ∧ m ≤ #H.edges) :
    m ≤ linearTuranNumber r ℱ n := by
  rcases h with ⟨H, hlin, hfree, hm⟩; exact hm.trans (card_edges_le_linearTuranNumber hfree hlin)

/-- The linear Turán number `linearTuranNumber r ℱ n` never exceeds `n.choose r`. -/
theorem linearTuranNumber_le_choose (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    linearTuranNumber r ℱ n ≤ n.choose r :=
  (linearTuranNumber_le_turanNumber r ℱ n).trans (turanNumber_le_choose r ℱ n)

/-- Pair-counting upper bound `linearTuranNumber r ℱ n * r.choose 2 ≤ n.choose 2`. -/
theorem linearTuranNumber_mul_choose_two_le (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) (n : ℕ) :
    linearTuranNumber r ℱ n * r.choose 2 ≤ n.choose 2 := by
  by_cases hne : (linearFreeHypergraphs r ℱ n).Nonempty
  · rcases Finset.exists_mem_eq_sup (linearFreeHypergraphs r ℱ n) hne (fun G ↦ #G.edges) with
      ⟨H, hH, hEq⟩
    rw [linearTuranNumber_def, hEq]
    simpa [Fintype.card_fin] using
      (mem_linearFreeHypergraphs_iff.mp hH).2.card_edges_mul_choose_two_le
  · rw [not_nonempty_iff_eq_empty] at hne; simp [linearTuranNumber_def, hne]

/-- Enlarging the forbidden family does not increase the linear Turán number. -/
theorem linearTuranNumber_mono_family
    {ℱ₁ ℱ₂ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) (n : ℕ) :
    linearTuranNumber r ℱ₂ n ≤ linearTuranNumber r ℱ₁ n := by
  rw [linearTuranNumber_def, linearTuranNumber_def]
  refine Finset.sup_mono fun G hG ↦ ?_
  rcases mem_linearFreeHypergraphs_iff.mp hG with ⟨hfree, hlin⟩
  exact mem_linearFreeHypergraphs_iff.mpr
    ⟨isFree_iff.mpr fun F hF ↦ (isFree_iff.mp hfree) F (hsub hF), hlin⟩

/-! ### Additional single-hypergraph linear Turán helpers -/

/-- Lower-bound witness principle for `linearExtremalNumber`. -/
theorem le_linearExtremalNumber_of_exists [Fintype V] {n m : ℕ} {F : UniformHypergraph r V}
    (h : ∃ H : UniformHypergraph r (Fin n), H.IsLinear ∧ ¬ F.Embeds H ∧ m ≤ #H.edges) :
    m ≤ linearExtremalNumber F n := by
  rcases h with ⟨H, hlin, hH, hm⟩; exact hm.trans (card_edges_le_linearExtremalNumber hH hlin)

/-- `linearExtremalNumber F n` never exceeds `n.choose r`. -/
theorem linearExtremalNumber_le_choose [Fintype V] (F : UniformHypergraph r V) (n : ℕ) :
    linearExtremalNumber F n ≤ n.choose r :=
  (linearExtremalNumber_le_singleTuranNumber F n).trans (singleTuranNumber_le_choose F n)

/-- Pair-counting upper bound `linearExtremalNumber F n * r.choose 2 ≤ n.choose 2`. -/
theorem linearExtremalNumber_mul_choose_two_le [Fintype V] (F : UniformHypergraph r V)
    (n : ℕ) : linearExtremalNumber F n * r.choose 2 ≤ n.choose 2 := by
  rw [mul_comm]
  exact linearExtremalNumber_le_choose_div F n

/-- Deleting isolated vertices preserves `linearExtremalNumber` whenever `Fintype.card V ≤ n`. -/
theorem linearExtremalNumber_activeCore_eq_of_le [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r V} {n : ℕ} (hn : Fintype.card V ≤ n) :
    linearExtremalNumber F.activeCore n = linearExtremalNumber F n := by
  rw [linearExtremalNumber_def, linearExtremalNumber_def, linearTuranNumber_def,
    linearTuranNumber_def]
  congr 1; ext H; simp only [mem_linearFreeHypergraphs_iff, isFree_singletonFamily_iff]
  rw [← embeds_iff_activeCore_embeds_of_card_le (F := F) (by simpa using hn)]

end LinearTuran

/-! ### 3. Graph Expansions and Loose Hypertree Embeddings -/

section GraphExpansionsAndLooseTrees

variable {r : ℕ} {W V : Type*}

private def graphExpansionEdge [DecidableEq W] (F : SimpleGraph W) (r : ℕ) (e : F.edgeSet) :
    Finset (W ⊕ F.edgeSet × Fin (r - 2)) :=
  e.val.toFinset.map Function.Embedding.inl ∪
    univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

private lemma graphExpansionEdge_injective [DecidableEq W] (F : SimpleGraph W) (r : ℕ) :
    Function.Injective (graphExpansionEdge F r) := by
  intro e₁ e₂ hEq
  apply Subtype.ext
  apply Sym2.ext
  intro w
  have hm := congrArg (Sum.inl w ∈ ·) hEq
  simpa [graphExpansionEdge] using hm

private lemma card_graphExpansionEdge [DecidableEq W] {F : SimpleGraph W} {r : ℕ} (hr : 2 ≤ r)
    (e : F.edgeSet) : #(graphExpansionEdge F r e) = r := by
  have hdisj : Disjoint (e.val.toFinset.map Function.Embedding.inl)
      (univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases mem_map.mp hx₂ with ⟨_, _, h⟩
    exact nomatch h
  rw [graphExpansionEdge, card_union_of_disjoint hdisj, card_map, card_map, card_univ,
    Fintype.card_fin]
  have h2 : #e.val.toFinset = 2 := by
    rcases e with ⟨s, hs⟩
    refine Sym2.ind (fun a b hs ↦ ?_) s hs
    have hab : a ≠ b := F.ne_of_adj (F.mem_edgeSet.mp hs)
    rw [Sym2.toFinset_mk_eq, card_pair hab]
  omega

/-- The `r`-uniform graph expansion `F^{(r)}` (`2 ≤ r`) of a finite simple graph `F`, obtained by
enlarging each graph edge `e ∈ F.edgeSet` with `r - 2` private fresh vertices `(e, i)`. -/
def graphExpansion [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (r : ℕ) (hr : 2 ≤ r) : UniformHypergraph r (W ⊕ F.edgeSet × Fin (r - 2)) where
  edges := univ.map ⟨graphExpansionEdge F r, graphExpansionEdge_injective F r⟩
  edge_card f hf := by
    rcases mem_map.mp hf with ⟨e, _, rfl⟩
    exact card_graphExpansionEdge hr e

/-- Explicit hyperedge characterization of `graphExpansion F r hr` (`2 ≤ r`). -/
@[simp, grind =]
theorem mem_edges_graphExpansion_iff [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {hr : 2 ≤ r} {f : Finset (W ⊕ F.edgeSet × Fin (r - 2))} :
    f ∈ (graphExpansion F r hr).edges ↔
      ∃ e : F.edgeSet,
        e.val.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩ = f := by
  change f ∈ univ.map _ ↔ _
  simp only [mem_map, mem_univ, true_and]
  rfl

/-- The `r`-uniform graph expansion `graphExpansion F r hr` has `Fintype.card F.edgeSet`
hyperedges. -/
@[simp, grind =]
theorem card_edges_graphExpansion [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (r : ℕ) (hr : 2 ≤ r) :
    #(graphExpansion F r hr).edges = Fintype.card F.edgeSet := by
  change #(univ.map _) = _
  rw [card_map, card_univ]

/-- For every finite simple graph `F` and `2 ≤ r`, `graphExpansion F r hr` is an exact Berge-`F`
`r`-uniform hypergraph. -/
theorem isExactBerge_graphExpansion [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (r : ℕ) (hr : 2 ≤ r) :
    (graphExpansion F r hr).IsExactBerge F := by
  let toEdge : F.edgeSet ↪ (graphExpansion F r hr).edges :=
    ⟨fun e ↦ ⟨graphExpansionEdge F r e, mem_map.mpr ⟨e, mem_univ e, rfl⟩⟩,
      fun _ _ h ↦ graphExpansionEdge_injective F r (congrArg Subtype.val h)⟩
  rw [isExactBerge_iff]
  refine ⟨⟨Function.Embedding.inl, toEdge, fun e w hw ↦ ?_⟩, toEdge.injective, ?_⟩
  · exact mem_union_left _ (mem_map.mpr ⟨w, Sym2.mem_toFinset.mpr hw, rfl⟩)
  · rintro ⟨f, hf⟩
    rcases mem_map.mp hf with ⟨e, _, rfl⟩
    exact ⟨e, rfl⟩

private lemma inl_mem_expansion_edge_iff [DecidableEq W] {F : SimpleGraph W}
    {e : F.edgeSet} {w : W} :
    (Sum.inl w : W ⊕ F.edgeSet × Fin (r - 2)) ∈
        (e.val.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ↔
      w ∈ e.val := by simp

private lemma inr_mem_expansion_edge_iff [DecidableEq W] {F : SimpleGraph W}
    {e e' : F.edgeSet} {i : Fin (r - 2)} :
    (Sum.inr (e', i) : W ⊕ F.edgeSet × Fin (r - 2)) ∈
        (e.val.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun j : Fin (r - 2) ↦ Sum.inr (e, j),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ↔
      e' = e := by
  rw [mem_union, mem_map, mem_map]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨i, mem_univ i, h ▸ rfl⟩⟩
  rcases h with ⟨_, _, hw⟩ | ⟨_, _, hj⟩
  · exact nomatch hw
  · exact (Prod.ext_iff.mp (Sum.inr.inj hj)).1.symm

private lemma sym2_eq_of_mem_mem_ne {u v : W} (huv : u ≠ v) {s : Sym2 W}
    (hu : u ∈ s) (hv : v ∈ s) : s = s(u, v) := by
  refine Sym2.ind (fun a b hu hv ↦ ?_) s hu hv
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (huv rfl).elim

/-- For every finite simple graph `F` and `2 ≤ r`, `graphExpansion F r hr` is linear. -/
theorem isLinear_graphExpansion [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (r : ℕ) (hr : 2 ≤ r) :
    (graphExpansion F r hr).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]; intro f₁ hf₁ f₂ hf₂ hne
  rcases mem_edges_graphExpansion_iff.mp hf₁ with ⟨e₁, rfl⟩
  rcases mem_edges_graphExpansion_iff.mp hf₂ with ⟨e₂, rfl⟩
  have hene : e₁ ≠ e₂ := fun hEq ↦ hne (hEq ▸ rfl)
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩; rcases mem_inter.mp hy with ⟨hy₁, hy₂⟩
  cases x with
  | inr p =>
      exact (hene (((inr_mem_expansion_edge_iff (r := r)).mp hx₁).symm.trans
        ((inr_mem_expansion_edge_iff (r := r)).mp hx₂))).elim
  | inl u =>
      cases y with
      | inr p =>
          exact (hene (((inr_mem_expansion_edge_iff (r := r)).mp hy₁).symm.trans
            ((inr_mem_expansion_edge_iff (r := r)).mp hy₂))).elim
      | inl v =>
          by_contra hne_inl
          have huv : u ≠ v := fun hEq ↦ hne_inl (congrArg Sum.inl hEq)
          exact hene (Subtype.ext ((sym2_eq_of_mem_mem_ne huv
            ((inl_mem_expansion_edge_iff (r := r)).mp hx₁)
            ((inl_mem_expansion_edge_iff (r := r)).mp hy₁)).trans (sym2_eq_of_mem_mem_ne huv
              ((inl_mem_expansion_edge_iff (r := r)).mp hx₂)
              ((inl_mem_expansion_edge_iff (r := r)).mp hy₂)).symm))

private lemma exists_two_edges_of_mem_closed_bergeWalk {α : Type*} {H : Hypergraph α} {u : α}
    (w : H.Walk u u) (hlen : 2 ≤ w.length) (hedges : w.edges.Nodup) {x : α}
    (hx : x ∈ w.vertices) : ∃ g₁ ∈ E(H), ∃ g₂ ∈ E(H), g₁ ≠ g₂ ∧ x ∈ g₁ ∧ x ∈ g₂ := by
  have hchain : ∀ {a c : α} (q : H.Walk a c), 1 ≤ q.length → q.edges.Nodup →
      (∃ g_last ∈ q.edges, c ∈ g_last) ∧
      ∀ y ∈ q.vertices, y = a ∨ y = c ∨
        ∃ g₁ ∈ q.edges, ∃ g₂ ∈ q.edges, g₁ ≠ g₂ ∧ y ∈ g₁ ∧ y ∈ g₂ := by
    intro a c q hq hnd
    induction q with
    | nil _ => simp at hq
    | @cons a₁ b₁ c₁ g₁ hg₁ ha₁ hb₁ _ p ih =>
      cases p with
      | nil _ =>
        refine ⟨⟨g₁, by simp, hb₁⟩, fun y hy ↦ ?_⟩
        simp only [Hypergraph.Walk.vertices_cons, Hypergraph.Walk.vertices_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy
        exact hy.elim Or.inl (Or.inr ∘ Or.inl)
      | @cons _ d₁ _ g₂ _ hb₂ _ _ p' =>
        obtain ⟨hnd_not, hnd_tail⟩ := List.nodup_cons.mp hnd
        obtain ⟨⟨gl, hgl, hcgl⟩, hmid⟩ := ih (by simp) hnd_tail
        refine ⟨⟨gl, List.mem_cons_of_mem g₁ hgl, hcgl⟩, fun y hy ↦ ?_⟩
        rw [Hypergraph.Walk.vertices_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact Or.inl rfl
        · rcases hmid y hy' with rfl | rfl | ⟨k₁, hk₁, k₂, hk₂, hkne, hyk₁, hyk₂⟩
          · exact Or.inr (Or.inr ⟨g₁, List.mem_cons_self, g₂,
              List.mem_cons_of_mem g₁ List.mem_cons_self,
              fun hEq ↦ hnd_not (hEq ▸ List.mem_cons_self), hb₁, hb₂⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨k₁, List.mem_cons_of_mem g₁ hk₁,
              k₂, List.mem_cons_of_mem g₁ hk₂, hkne, hyk₁, hyk₂⟩)
  cases w with
  | nil _ => simp at hlen
  | @cons _ b _ g₀ hg₀ hu₀ hb₀ hne₀ p =>
    let w₀ : H.Walk u u := Hypergraph.Walk.cons g₀ hg₀ hu₀ hb₀ hne₀ p
    obtain ⟨hnd_not, hnd_p⟩ := List.nodup_cons.mp hedges
    have hp_len : 1 ≤ p.length := by simp only [Hypergraph.Walk.length_cons] at hlen; omega
    obtain ⟨⟨gl, hgl, hugl⟩, _⟩ := hchain p hp_len hnd_p
    obtain ⟨_, hmid_all⟩ := hchain w₀ (by simp [w₀]) hedges
    rcases hmid_all x hx with rfl | rfl | ⟨k₁, hk₁, k₂, hk₂, hkne, hxk₁, hxk₂⟩
    · exact ⟨g₀, hg₀, gl, p.mem_edgeSet_of_mem_edges hgl, fun hEq ↦ hnd_not (hEq ▸ hgl), hu₀, hugl⟩
    · exact ⟨g₀, hg₀, gl, p.mem_edgeSet_of_mem_edges hgl, fun hEq ↦ hnd_not (hEq ▸ hgl), hu₀, hugl⟩
    · exact ⟨k₁, w₀.mem_edgeSet_of_mem_edges hk₁, k₂, w₀.mem_edgeSet_of_mem_edges hk₂,
        hkne, hxk₁, hxk₂⟩

/-- For every finite acyclic simple graph `F` and `2 ≤ r`, `graphExpansion F r hr` is a loose
forest. -/
theorem isLooseForest_graphExpansion [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {hr : 2 ≤ r} (hF : F.IsAcyclic) :
    (graphExpansion F r hr).IsLooseForest := by
  let H := graphExpansion F r hr
  rw [isLooseForest_iff_isAcyclic]; intro u w hw
  have hall_inl : ∀ x ∈ w.vertices, ∃ a : W, x = Sum.inl a := fun x hx ↦ by
    cases x with
    | inl a => exact ⟨a, rfl⟩
    | inr p =>
        obtain ⟨g₁, hg₁, g₂, hg₂, hgne, hx₁, hx₂⟩ :=
          exists_two_edges_of_mem_closed_bergeWalk w hw.1 hw.2.2 hx
        rw [toHypergraph_edgeSet] at hg₁ hg₂
        rcases hg₁ with ⟨f₁, hf₁, rfl⟩; rcases hg₂ with ⟨f₂, hf₂, rfl⟩
        rcases mem_edges_graphExpansion_iff.mp hf₁ with ⟨e₁, rfl⟩
        rcases mem_edges_graphExpansion_iff.mp hf₂ with ⟨e₂, rfl⟩
        have h1 : p.1 = e₁ := (inr_mem_expansion_edge_iff (r := r)).mp hx₁
        have h2 : p.1 = e₂ := (inr_mem_expansion_edge_iff (r := r)).mp hx₂
        exact (hgne (h1.symm.trans h2 ▸ rfl)).elim
  have hpre_inj : ∀ {g₁ g₂ : Set (W ⊕ F.edgeSet × Fin (r - 2))},
      g₁ ∈ E(H.toHypergraph) → g₂ ∈ E(H.toHypergraph) →
      Sum.inl ⁻¹' g₁ = Sum.inl ⁻¹' g₂ → g₁ = g₂ := by
    intro g₁ g₂ hg₁ hg₂ hpre; rw [toHypergraph_edgeSet] at hg₁ hg₂
    rcases hg₁ with ⟨f₁, hf₁, rfl⟩; rcases hg₂ with ⟨f₂, hf₂, rfl⟩
    rcases mem_edges_graphExpansion_iff.mp hf₁ with ⟨e₁, rfl⟩
    rcases mem_edges_graphExpansion_iff.mp hf₂ with ⟨e₂, rfl⟩
    have heq : e₁ = e₂ := Subtype.ext <| Sym2.ext fun a ↦ by
      simpa only [Set.mem_preimage, mem_coe, inl_mem_expansion_edge_iff] using
        Set.ext_iff.mp hpre a
    rw [heq]
  have hlift : ∀ {x y : W ⊕ F.edgeSet × Fin (r - 2)} (q : H.toHypergraph.Walk x y),
      (∀ z ∈ q.vertices, ∃ a : W, z = Sum.inl a) → q.edges.Nodup →
      ∃ (a c : W) (_ : Sum.inl a = x) (_ : Sum.inl c = y) (p : F.Walk a c),
        p.length = q.length ∧ p.support.map Sum.inl = q.vertices ∧ p.edges.Nodup ∧
        ∀ s ∈ p.edges, ∃ g ∈ q.edges, Sum.inl ⁻¹' g = {w : W | w ∈ s} := by
    intro x y q hverts hnd
    induction q with
    | @nil x₀ _ =>
        obtain ⟨a, rfl⟩ := hverts x₀ (by simp)
        exact ⟨a, a, rfl, rfl, .nil, rfl, rfl, List.nodup_nil, fun _ hs ↦ nomatch hs⟩
    | @cons x₀ y₀ z₀ g hg hx₀ hy₀ hxy₀ q' ih =>
        obtain ⟨a, rfl⟩ := hverts x₀ (by simp)
        obtain ⟨b, rfl⟩ := hverts y₀ (by simp [q'.start_mem_vertices])
        have hab : a ≠ b := fun hEq ↦ hxy₀ (congrArg Sum.inl hEq)
        obtain ⟨hnd_not, hnd'⟩ := List.nodup_cons.mp hnd
        obtain ⟨b', c, hb', hc, p', hlen', hsupp', hpnd', hcorr'⟩ :=
          ih (fun z hz ↦ hverts z (by simp [hz])) hnd'
        have hbb' : b' = b := Sum.inl.inj hb'; subst hbb'
        have hg' := hg; rw [toHypergraph_edgeSet] at hg'
        rcases hg' with ⟨f₀, hf₀, rfl⟩
        rcases mem_edges_graphExpansion_iff.mp hf₀ with ⟨e₀, rfl⟩
        have he₀_eq : e₀.val = s(a, b') := sym2_eq_of_mem_mem_ne hab
          ((inl_mem_expansion_edge_iff (r := r)).mp hx₀)
          ((inl_mem_expansion_edge_iff (r := r)).mp hy₀)
        have hadj : F.Adj a b' := F.mem_edgeSet.mp (he₀_eq ▸ e₀.property)
        let fExp : Finset (W ⊕ F.edgeSet × Fin (r - 2)) :=
          e₀.val.toFinset.map Function.Embedding.inl ∪
            univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e₀, i),
              fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
        have hg_pre : Sum.inl ⁻¹' (fExp : Set (W ⊕ F.edgeSet × Fin (r - 2))) =
            {w : W | w ∈ s(a, b')} := by
          ext w; simp [fExp, he₀_eq]
        have hs_not : s(a, b') ∉ p'.edges := fun hs ↦ by
          obtain ⟨g', hg'm, hg'pre⟩ := hcorr' s(a, b') hs
          exact hnd_not (hpre_inj hg (q'.mem_edgeSet_of_mem_edges hg'm)
            (hg_pre.trans hg'pre.symm) ▸ hg'm)
        refine ⟨a, c, rfl, hc, .cons hadj p', by simp [hlen'], by simp [hsupp'],
          List.nodup_cons.mpr ⟨hs_not, hpnd'⟩, fun s hs ↦ ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨_, List.mem_cons_self, hg_pre⟩
        · obtain ⟨g', hg'm, hg'pre⟩ := hcorr' s hs'
          exact ⟨g', List.mem_cons_of_mem _ hg'm, hg'pre⟩
  obtain ⟨a, c, ha, hc, p, hlen, hsupp, hp_edges, _⟩ := hlift w hall_inl hw.2.2
  have hac : a = c := Sum.inl.inj (ha.trans hc.symm); subst hac
  refine hF p ?_
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨hp_edges, fun hp_nil ↦ ?_, ?_⟩
  · subst hp_nil; have h2 := hw.1; simp at hlen; omega
  · exact List.Nodup.of_map Sum.inl
      (((List.map_tail (f := Sum.inl) (l := p.support)).trans (congrArg List.tail hsupp)).symm ▸
        hw.2.1)

/-- For every finite tree `F` and `2 ≤ r`, `graphExpansion F r hr` is a loose hypertree. -/
theorem isLooseHypertree_graphExpansion [Fintype W] [DecidableEq W] {F : SimpleGraph W}
    [DecidableRel F.Adj] {hr : 2 ≤ r} (hF : F.IsTree) :
    (graphExpansion F r hr).IsLooseHypertree := by
  let H := graphExpansion F r hr
  rw [isLooseHypertree_iff_isLooseForest_and_isConnected (by omega : 1 ≤ r)]
  refine ⟨isLooseForest_graphExpansion hF.isAcyclic, ?_⟩
  obtain ⟨w₀⟩ := hF.connected.nonempty
  have hmemV : ∀ x : W ⊕ F.edgeSet × Fin (r - 2), x ∈ H.toHypergraph.vertexSet := fun _ ↦ by simp
  have hadj_reach : ∀ {a b : W}, F.Adj a b →
      H.toHypergraph.VertReachable (Sum.inl a) (Sum.inl b) := fun {a b} hadj ↦ by
    let e : F.edgeSet := ⟨s(a, b), F.mem_edgeSet.mpr hadj⟩
    have hf : (e.val.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ∈ H.edges :=
      mem_edges_graphExpansion_iff.mpr ⟨e, rfl⟩
    exact Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr hf)
      ((inl_mem_expansion_edge_iff (r := r)).mpr (by simp [e]))
      ((inl_mem_expansion_edge_iff (r := r)).mpr (by simp [e]))
  have hwalk_reach : ∀ {a b : W} (p : F.Walk a b),
      H.toHypergraph.VertReachable (Sum.inl a) (Sum.inl b) := fun p ↦ by
    induction p with
    | nil => exact Hypergraph.VertReachable.refl (hmemV _)
    | cons hadj _ ih => exact (hadj_reach hadj).trans ih
  have hto_w₀ : ∀ x : W ⊕ F.edgeSet × Fin (r - 2),
      H.toHypergraph.VertReachable (Sum.inl w₀) x := by
    rintro (w | ⟨⟨s, hs⟩, i⟩)
    · obtain ⟨p⟩ := hF.connected w₀ w; exact hwalk_reach p
    · refine Sym2.ind (fun a b hs ↦ ?_) s hs
      let e' : F.edgeSet := ⟨s(a, b), hs⟩
      have hf : (e'.val.toFinset.map Function.Embedding.inl ∪
          univ.map ⟨fun j : Fin (r - 2) ↦ Sum.inr (e', j),
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) ∈ H.edges :=
        mem_edges_graphExpansion_iff.mpr ⟨e', rfl⟩
      obtain ⟨p⟩ := hF.connected w₀ a
      exact (hwalk_reach p).trans (Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr hf)
        ((inl_mem_expansion_edge_iff (r := r)).mpr (by simp [e']))
        ((inr_mem_expansion_edge_iff (r := r)).mpr rfl))
  exact ⟨⟨Sum.inl w₀, hmemV _⟩, fun u _ v _ ↦ (hto_w₀ u).symm.trans (hto_w₀ v)⟩

/-- **Loose hypertree disjoint-union embedding theorem**: when `1 ≤ r`, any loose hypertree `T`
embeds into `sigmaUnion H` if and only if `T` embeds into `H i` for some `i`. -/
theorem IsLooseHypertree.embeds_sigmaUnion_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (hr : 1 ≤ r)
    {T : UniformHypergraph r W} (hT : T.IsLooseHypertree)
    {H : ∀ i, UniformHypergraph r (V i)} :
    T.Embeds (sigmaUnion H) ↔ ∃ i : ι, T.Embeds (H i) := by
  have hconn := ((isLooseHypertree_iff_isLooseForest_and_isConnected hr T).mp hT).2
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    obtain ⟨w₀, hw₀⟩ := hconn.1
    let i₀ : ι := (f w₀).1
    have hconst_edge : ∀ {e : Set W}, e ∈ E(T.toHypergraph) →
        ∀ {x y : W}, x ∈ e → y ∈ e → (f x).1 = (f y).1 := by
      intro e he x y hx hy; rw [toHypergraph_edgeSet] at he; rcases he with ⟨e₀, he₀, rfl⟩
      rcases mem_edges_sigmaUnion_iff.mp ((isHom_iff.mp hfhom) e₀ he₀) with ⟨j, a, _, hmap⟩
      rcases mem_map.mp (hmap ▸ mem_image_of_mem f hx) with ⟨u₁, _, hEqx⟩
      rcases mem_map.mp (hmap ▸ mem_image_of_mem f hy) with ⟨u₂, _, hEqy⟩
      have hx1 : j = (f x).1 := congrArg Sigma.fst (show (⟨j, u₁⟩ : Σ i, V i) = f x from hEqx)
      have hy1 : j = (f y).1 := congrArg Sigma.fst (show (⟨j, u₂⟩ : Σ i, V i) = f y from hEqy)
      exact hx1.symm.trans hy1
    have hconst : ∀ w : W, (f w).1 = i₀ := fun w ↦ by
      rcases hconn.2 hw₀ (by simp : w ∈ T.toHypergraph.vertexSet) with ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | tail _ hadj ih =>
          rcases hadj with ⟨-, e, he, hx, hy⟩; exact (hconst_edge he hy hx).trans ih
    have hex_g : ∀ w : W, ∃ v : V i₀, (⟨i₀, v⟩ : Σ i, V i) = f w := fun w ↦ by
      have hw_eq := hconst w
      cases hfw : f w with
      | mk j v =>
          have hj : j = i₀ := by simpa [hfw] using hw_eq
          exact hj ▸ ⟨v, rfl⟩
    choose g hfg using hex_g
    have hginj : Function.Injective g := fun _ _ hEq ↦ hfinj (by rw [← hfg, ← hfg, hEq])
    refine ⟨i₀, embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩⟩
    have himg : e.image f = (e.image g).map ⟨Sigma.mk i₀, sigma_mk_injective⟩ := by
      ext z; simp only [mem_image, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨w, hw, hzw⟩ ↦ ⟨g w, ⟨w, hw, rfl⟩, (hfg w).trans hzw⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, hzw⟩ ↦ ⟨w, hw, (hfg w).symm.trans hzw⟩⟩
    rcases mem_edges_sigmaUnion_iff.mp ((isHom_iff.mp hfhom) e he) with ⟨j, e₀, he₀, hmap⟩
    obtain ⟨w₁, hw₁⟩ := card_pos.mp (by rw [T.edge_card e he]; omega : 0 < #e)
    have hj_mem : (⟨i₀, g w₁⟩ : Σ i, V i) ∈ e₀.map ⟨Sigma.mk j, sigma_mk_injective⟩ := by
      rw [hmap, himg]; exact mem_map.mpr ⟨g w₁, mem_image_of_mem g hw₁, rfl⟩
    rcases mem_map.mp hj_mem with ⟨u₀, _, hEqj⟩
    have hji : j = i₀ := congrArg Sigma.fst (show (⟨j, u₀⟩ : Σ i, V i) = ⟨i₀, g w₁⟩ from hEqj)
    subst hji
    exact Finset.map_injective ⟨Sigma.mk i₀, sigma_mk_injective⟩ (hmap.trans himg) ▸ he₀
  · rintro ⟨i, hemb⟩
    rcases embeds_iff.mp hemb with ⟨g, hg⟩; rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
    refine embeds_iff.mpr ⟨fun w ↦ ⟨i, g w⟩, isEmbed_iff.mpr
      ⟨fun _ _ hEq ↦ hginj (sigma_mk_injective hEq), isHom_iff.mpr fun e he ↦ ?_⟩⟩
    refine mem_edges_sigmaUnion_iff.mpr ⟨i, e.image g, (isHom_iff.mp hghom) e he, ?_⟩
    rw [map_eq_image, image_image]; rfl

/-- When `1 ≤ r` and `1 ≤ q`, any loose hypertree `T` embeds into `disjointCopies q G` if and only
if `T` embeds into `G`. -/
theorem IsLooseHypertree.embeds_disjointCopies_iff [DecidableEq V] (hr : 1 ≤ r) {q : ℕ}
    (hq : 1 ≤ q) {T : UniformHypergraph r W} (hT : T.IsLooseHypertree)
    {G : UniformHypergraph r V} :
    T.Embeds (disjointCopies q G) ↔ T.Embeds G := by
  let hiso := disjointCopiesIsoSigmaUnion q G
  have hcongr : T.Embeds (disjointCopies q G) ↔ T.Embeds (sigmaUnion (fun _ : Fin q ↦ G)) :=
    ⟨fun h ↦ let ⟨_, hf⟩ := embeds_iff.mp h; (hiso.isInducedEmbed.isEmbed.comp hf).embeds,
      fun h ↦ let ⟨_, hf⟩ := embeds_iff.mp h; (hiso.symm.isInducedEmbed.isEmbed.comp hf).embeds⟩
  rw [hcongr, hT.embeds_sigmaUnion_iff hr]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, hq⟩, h⟩⟩

/-- **Linear star expansion embedding criterion**: for `2 ≤ r`, `1 ≤ k`, and any linear
`r`-uniform hypergraph `H` on `V`, `graphExpansion (SimpleGraph.starGraph (0 : Fin (k + 1)))`
embeds into `H` if and only if `∃ v : V, k ≤ H.degree v`. -/
theorem embeds_graphExpansion_starGraph_iff [DecidableEq V] (hr : 2 ≤ r) {k : ℕ}
    (hk : 1 ≤ k) {H : UniformHypergraph r V} (hH : H.IsLinear) :
    (graphExpansion (SimpleGraph.starGraph (0 : Fin (k + 1))) r hr).Embeds H ↔
      ∃ v : V, k ≤ H.degree v := by
  let S := SimpleGraph.starGraph (0 : Fin (k + 1))
  let Sk := graphExpansion S r hr
  have hspoke_adj : ∀ j : Fin k, S.Adj 0 j.succ := fun j ↦
    SimpleGraph.starGraph_adj.mpr ⟨(Fin.succ_ne_zero j).symm, Or.inl rfl⟩
  let spokeEdge : Fin k → S.edgeSet := fun j ↦ ⟨s(0, j.succ), S.mem_edgeSet.mpr (hspoke_adj j)⟩
  have hspoke_inj : Function.Injective spokeEdge := fun j₁ j₂ hEq ↦ by
    have hm : j₁.succ ∈ (spokeEdge j₂).val := by rw [← hEq]; simp [spokeEdge]
    simpa [spokeEdge, Fin.succ_ne_zero] using hm
  let spokeExp : Fin k → Finset (Fin (k + 1) ⊕ S.edgeSet × Fin (r - 2)) := fun j ↦
    (spokeEdge j).val.toFinset.map Function.Embedding.inl ∪
      univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (spokeEdge j, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩
  have hspoke_mem : ∀ j : Fin k, spokeExp j ∈ Sk.edges := fun j ↦
    mem_edges_graphExpansion_iff.mpr ⟨spokeEdge j, rfl⟩
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine ⟨f (Sum.inl 0), ?_⟩
    have hinj_img : Function.Injective (fun j : Fin k ↦ (spokeExp j).image f) := by
      intro j₁ j₂ hEq; dsimp only at hEq
      have hmem₁ : f (Sum.inl j₁.succ) ∈ (spokeExp j₂).image f := by
        rw [← hEq]; refine mem_image_of_mem f ((inl_mem_expansion_edge_iff (r := r)).mpr ?_)
        simp [spokeEdge]
      rcases mem_image.mp hmem₁ with ⟨z, hz, hfz⟩; obtain rfl := hfinj hfz
      have hj := (inl_mem_expansion_edge_iff (r := r)).mp hz
      simpa [spokeEdge, Fin.succ_ne_zero] using hj
    have hsub : univ.map ⟨fun j : Fin k ↦ (spokeExp j).image f, hinj_img⟩ ⊆
        H.incEdges (f (Sum.inl 0)) := fun g hg ↦ by
      rcases mem_map.mp hg with ⟨j, _, rfl⟩
      refine mem_incEdges_iff.mpr ⟨(isHom_iff.mp hfhom) _ (hspoke_mem j),
        mem_image_of_mem f ((inl_mem_expansion_edge_iff (r := r)).mpr ?_)⟩
      simp [spokeEdge]
    rw [degree_def]; simpa using card_le_card hsub
  · rintro ⟨v, hv⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [degree_def] at hv
    obtain ⟨M, hM_sub, hM_card⟩ := exists_subset_card_eq hv
    let eqM : Fin (m + 1) ≃ ↥M := (M.equivFinOfCardEq hM_card).symm
    let E : Fin (m + 1) → Finset V := fun j ↦ (eqM j).val
    have hE_inc : ∀ j : Fin (m + 1), E j ∈ H.edges ∧ v ∈ E j :=
      fun j ↦ mem_incEdges_iff.mp (hM_sub (eqM j).property)
    have hE_inj : Function.Injective E := fun _ _ hEq ↦ eqM.injective (Subtype.ext hEq)
    have hE_disj : Pairwise (fun j₁ j₂ : Fin (m + 1) ↦
        Disjoint ((E j₁).erase v) ((E j₂).erase v)) := fun j₁ j₂ hj ↦ by
      dsimp only; rw [Finset.disjoint_left]; intro u hu₁ hu₂
      rcases mem_erase.mp hu₁ with ⟨huv, hue₁⟩; rcases mem_erase.mp hu₂ with ⟨_, hue₂⟩
      exact hj (hE_inj (hH.eq_of_pair_subset (hE_inc j₁).1 (hE_inc j₂).1 huv.symm
        (hE_inc j₁).2 hue₁ (hE_inc j₂).2 hue₂))
    have hcard_opt : ∀ j : Fin (m + 1),
        Fintype.card (Option (Fin (r - 2))) = Fintype.card ↥((E j).erase v) := fun j ↦ by
      rw [Fintype.card_option, Fintype.card_fin, Fintype.card_coe,
        card_erase_of_mem (hE_inc j).2, H.edge_card _ (hE_inc j).1]; omega
    let ψ : ∀ j : Fin (m + 1), Option (Fin (r - 2)) ≃ ↥((E j).erase v) :=
      fun j ↦ Fintype.equivOfCardEq (hcard_opt j)
    have hspoke_surj : Function.Surjective spokeEdge := by
      rintro ⟨s, hs⟩; refine Sym2.ind (fun a b hs ↦ ?_) s hs
      rcases SimpleGraph.starGraph_adj.mp (S.mem_edgeSet.mp hs) with ⟨hab, rfl | rfl⟩
      · exact ⟨b.pred hab.symm, Subtype.ext (by simp [spokeEdge])⟩
      · exact ⟨a.pred hab, Subtype.ext (by simp [spokeEdge, Sym2.eq_swap])⟩
    let spokeEquiv : Fin (m + 1) ≃ S.edgeSet :=
      Equiv.ofBijective spokeEdge ⟨hspoke_inj, hspoke_surj⟩
    let fInl : Fin (m + 1 + 1) → V := fun x ↦ if hx : x = 0 then v else (ψ (x.pred hx) none).val
    let f : Fin (m + 1 + 1) ⊕ S.edgeSet × Fin (r - 2) → V :=
      Sum.elim fInl (fun p ↦ (ψ (spokeEquiv.symm p.1) (some p.2)).val)
    have hf_not_v : ∀ (j : Fin (m + 1)) (opt : Option (Fin (r - 2))),
        (ψ j opt).val ≠ v := fun j opt ↦ (mem_erase.mp (ψ j opt).property).1
    have hf_psi_inj : ∀ {j₁ j₂ : Fin (m + 1)} {o₁ o₂ : Option (Fin (r - 2))},
        (ψ j₁ o₁).val = (ψ j₂ o₂).val → j₁ = j₂ ∧ o₁ = o₂ := fun {j₁ j₂ o₁ o₂} hEq ↦ by
      by_cases hj : j₁ = j₂
      · subst hj; exact ⟨rfl, (ψ j₁).injective (Subtype.ext hEq)⟩
      · exact False.elim (Finset.disjoint_left.mp (hE_disj hj) (ψ j₁ o₁).property (hEq ▸
          (ψ j₂ o₂).property))
    have hfinj : Function.Injective f := by
      rintro (x₁ | ⟨e₁, i₁⟩) (x₂ | ⟨e₂, i₂⟩) hEq
      · dsimp [f, fInl] at hEq
        by_cases hx₁ : x₁ = 0 <;> by_cases hx₂ : x₂ = 0 <;> simp only [hx₁, hx₂, ↓reduceDIte] at hEq
        · rw [hx₁, hx₂]
        · exact False.elim (hf_not_v _ _ hEq.symm)
        · exact False.elim (hf_not_v _ _ hEq)
        · exact congrArg Sum.inl (Fin.pred_inj.mp (hf_psi_inj hEq).1)
      · dsimp [f, fInl] at hEq
        by_cases hx₁ : x₁ = 0 <;> simp only [hx₁, ↓reduceDIte] at hEq
        · exact False.elim (hf_not_v _ _ hEq.symm)
        · exact nomatch (hf_psi_inj hEq).2
      · dsimp [f, fInl] at hEq
        by_cases hx₂ : x₂ = 0 <;> simp only [hx₂, ↓reduceDIte] at hEq
        · exact False.elim (hf_not_v _ _ hEq)
        · exact nomatch (hf_psi_inj hEq).2
      · dsimp [f] at hEq; obtain ⟨hj, ho⟩ := hf_psi_inj hEq
        exact congrArg Sum.inr (Prod.ext (spokeEquiv.symm.injective hj) (Option.some.inj ho))
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun g hg ↦ ?_⟩⟩
    rcases mem_edges_graphExpansion_iff.mp hg with ⟨e, rfl⟩
    let j := spokeEquiv.symm e
    have he_spoke : e = spokeEdge j := (spokeEquiv.apply_symm_apply e).symm
    suffices hEq_img : ((e.val.toFinset.map Function.Embedding.inl ∪
        univ.map ⟨fun i : Fin (r - 2) ↦ Sum.inr (e, i),
          fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩).image f) = E j by
      rw [hEq_img]; exact (hE_inc j).1
    ext u; simp only [mem_image]; constructor
    · rintro ⟨z, hz, rfl⟩
      cases z with
      | inl w =>
          have hw : w ∈ (spokeEdge j).val := he_spoke ▸ (inl_mem_expansion_edge_iff (r := r)).mp hz
          simp only [spokeEdge, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · simpa [f, fInl] using (hE_inc j).2
          · simpa [f, fInl, Fin.succ_ne_zero] using mem_of_mem_erase (ψ j none).property
      | inr p =>
          have hp : p.1 = e := (inr_mem_expansion_edge_iff (r := r)).mp hz
          rcases p with ⟨e', i⟩; dsimp at hp; subst hp
          exact mem_of_mem_erase (ψ j (some i)).property
    · intro huE
      by_cases huv : u = v
      · subst huv
        refine ⟨Sum.inl 0, (inl_mem_expansion_edge_iff (r := r)).mpr ?_, by simp [f, fInl]⟩
        rw [he_spoke]; simp [spokeEdge]
      · obtain ⟨opt, hopt⟩ := (ψ j).surjective ⟨u, mem_erase.mpr ⟨huv, huE⟩⟩
        cases opt with
        | none =>
            refine ⟨Sum.inl j.succ, (inl_mem_expansion_edge_iff (r := r)).mpr ?_,
              by simpa [f, fInl, Fin.succ_ne_zero] using congrArg Subtype.val hopt⟩
            rw [he_spoke]; simp [spokeEdge]
        | some i =>
            exact ⟨Sum.inr (e, i), (inr_mem_expansion_edge_iff (r := r)).mpr rfl,
              by simpa [f, j] using congrArg Subtype.val hopt⟩

end GraphExpansionsAndLooseTrees

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma isBIBD_fanoBlocks : SteinerTriple.fanoBlocks.IsBIBD 7 3 1 :=
  (SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD (blocks := SteinerTriple.fanoBlocks)).mp
    ⟨inferInstance, Fintype.card_fin 7⟩

/-- The `3`-uniform hypergraph on `Fin 7` realized via `ofBIBD` from `SteinerTriple.fanoBlocks`
(`S(2, 3, 7)`). -/
def fanoBIBDHypergraph : UniformHypergraph 3 (Fin 7) := ofBIBD isBIBD_fanoBlocks

@[simp, grind =]
lemma edges_fanoBIBDHypergraph : fanoBIBDHypergraph.edges = SteinerTriple.fanoBlocks := by rfl

/-- The hyperedges of `fanoBIBDHypergraph` form a `(7, 3, 1)`-BIBD (`S(2, 3, 7)`). -/
theorem isBIBD_edges_fanoBIBDHypergraph : fanoBIBDHypergraph.edges.IsBIBD 7 3 1 := by
  rw [edges_fanoBIBDHypergraph]; exact isBIBD_fanoBlocks

lemma fanoBIBDHypergraph_def : fanoBIBDHypergraph = ofBIBD isBIBD_edges_fanoBIBDHypergraph := by
  ext e; rw [edges_ofBIBD]

/-- The Fano BIBD `3`-uniform hypergraph on `Fin 7` is linear. -/
theorem isLinear_fanoBIBDHypergraph : fanoBIBDHypergraph.IsLinear := by
  rw [fanoBIBDHypergraph_def]; exact isLinear_ofBIBD isBIBD_edges_fanoBIBDHypergraph

/-- The Fano BIBD `3`-uniform hypergraph on `Fin 7` has `7` hyperedges. -/
@[grind =]
theorem card_edges_fanoBIBDHypergraph : #fanoBIBDHypergraph.edges = 7 := by
  rw [edges_fanoBIBDHypergraph, SteinerTriple.card_fanoBlocks]

/-- Every vertex of `fanoBIBDHypergraph` has degree `3`. -/
@[simp, grind =]
theorem degree_fanoBIBDHypergraph (v : Fin 7) : fanoBIBDHypergraph.degree v = 3 := by
  have hd := degree_mul_sub_one_of_isBIBD isBIBD_edges_fanoBIBDHypergraph v
  omega

private def singleTripleFin (n : ℕ) (hn : 3 ≤ n) : UniformHypergraph 3 (Fin n) where
  edges := {{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}}
  edge_card e he := by
    rw [mem_singleton] at he; subst he
    rw [card_insert_of_notMem (by simp [Fin.ext_iff]),
      card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]

private lemma isLinear_singleTripleFin {n : ℕ} (hn : 3 ≤ n) :
    (singleTripleFin n hn).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]; intro e₁ he₁ e₂ he₂ hne
  rw [singleTripleFin, mem_singleton] at he₁ he₂; exact (hne (he₁.trans he₂.symm)).elim

private lemma card_edges_singleTripleFin {n : ℕ} (hn : 3 ≤ n) :
    #(singleTripleFin n hn).edges = 1 := card_singleton _

private lemma card_pathGraph_three_edgeSet :
    Fintype.card (SimpleGraph.pathGraph 3).edgeSet = 2 := by
  refine (Fintype.card_of_bijective (f := fun i : Fin 2 ↦
    if i = 0 then ⟨s(0, 1), (SimpleGraph.pathGraph 3).mem_edgeSet.mpr (by decide)⟩
    else ⟨s(1, 2), (SimpleGraph.pathGraph 3).mem_edgeSet.mpr (by decide)⟩)
      ⟨?_, ?_⟩).symm.trans (Fintype.card_fin 2)
  · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
  · rintro ⟨s, hs⟩; refine Sym2.ind (fun a b hs ↦ ?_) s hs
    have hadj : (SimpleGraph.pathGraph 3).Adj a b := (SimpleGraph.pathGraph 3).mem_edgeSet.mp hs
    fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.pathGraph_adj, Sym2.eq_swap]

private lemma not_embeds_expansion_pathGraph_three_fin4 (H : UniformHypergraph 3 (Fin 4)) :
    ¬ (graphExpansion (SimpleGraph.pathGraph 3) 3 (by decide)).Embeds H := by
  intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hle := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, card_pathGraph_three_edgeSet] at hle; omega

/-- On `Fin 4`, the `3`-uniform loose `2`-path
`graphExpansion (SimpleGraph.pathGraph 3) 3 (by decide)` has linear Turán number `1`. -/
theorem linearExtremalNumber_expansion_pathGraph_three_four :
    linearExtremalNumber
      (graphExpansion (SimpleGraph.pathGraph 3) 3 (by decide)) 4 = 1 := by
  apply le_antisymm
  · rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber
        (not_embeds_expansion_pathGraph_three_fin4 (empty 3 (Fin 4))) with ⟨H, hlin, _, hEq⟩
    rw [← hEq]; refine card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_; by_contra hne
    have hinter := hlin.card_inter_le_one he₁ he₂ hne
    have hunion : #(e₁ ∪ e₂) ≤ 4 := (card_le_card (subset_univ (e₁ ∪ e₂))).trans_eq (by simp)
    have hadd := card_union_add_card_inter e₁ e₂
    rw [H.edge_card e₁ he₁, H.edge_card e₂ he₂] at hadd; omega
  · exact le_linearExtremalNumber_of_exists
      ⟨singleTripleFin 4 (by decide), isLinear_singleTripleFin (by decide),
        not_embeds_expansion_pathGraph_three_fin4 _, (card_edges_singleTripleFin _).ge⟩

/-- On `Fin 4`, the `3`-uniform loose `2`-path
`graphExpansion (SimpleGraph.pathGraph 3) 3 (by decide)` has unrestricted Turán number `4`,
strictly separating `linearExtremalNumber` (`= 1`) from `singleTuranNumber` (`= 4`). -/
theorem singleTuranNumber_expansion_pathGraph_three_four :
    singleTuranNumber
      (graphExpansion (SimpleGraph.pathGraph 3) 3 (by decide)) 4 = 4 := by
  apply le_antisymm
  · exact (singleTuranNumber_le_choose _ 4).trans_eq (by decide)
  · have h := card_edges_le_singleTuranNumber
      (not_embeds_expansion_pathGraph_three_fin4 (complete 3 (Fin 4)))
    rwa [card_edges_complete, Fintype.card_fin] at h

/-- On `Fin 5` (the exact vertex count of `S_2^{(3)}`), the `3`-uniform `2`-edge loose star
`graphExpansion (SimpleGraph.starGraph (0 : Fin 3)) 3 (by decide)` has linear Turán number
`1`. -/
theorem linearExtremalNumber_expansion_starGraph_two_five :
    linearExtremalNumber
      (graphExpansion (SimpleGraph.starGraph (0 : Fin 3)) 3 (by decide)) 5 = 1 := by
  let S2 := graphExpansion (SimpleGraph.starGraph (0 : Fin 3)) 3 (by decide)
  have hnot_single : ¬ S2.Embeds (singleTripleFin 5 (by decide)) := by
    rw [embeds_graphExpansion_starGraph_iff (by decide) (by decide)
      (isLinear_singleTripleFin (by decide))]
    push Not; intro v
    have hle :
        (singleTripleFin 5 (by decide)).degree v ≤ #(singleTripleFin 5 (by decide)).edges := by
      rw [degree_def, incEdges_def]; exact card_le_card (filter_subset _ _)
    rw [card_edges_singleTripleFin] at hle; omega
  apply le_antisymm
  · have hnot_empty : ¬ S2.Embeds (empty 3 (Fin 5)) := by
      rw [embeds_graphExpansion_starGraph_iff (by decide) (by decide) isLinear_empty]; simp
    rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
      ⟨H, hlin, hfree, hEq⟩
    change #H.edges = linearExtremalNumber S2 5 at hEq; rw [← hEq]
    rw [embeds_graphExpansion_starGraph_iff (by decide) (by decide) hlin] at hfree
    push Not at hfree
    have hsum := H.sum_degree_eq_mul_card_edges
    have hdeg_le : ∑ v : Fin 5, H.degree v ≤ 5 :=
      (sum_le_sum fun v _ ↦ Nat.lt_succ_iff.mp (hfree v)).trans_eq (by simp)
    omega
  · exact le_linearExtremalNumber_of_exists
      ⟨singleTripleFin 5 (by decide), isLinear_singleTripleFin (by decide),
        hnot_single, (card_edges_singleTripleFin _).ge⟩

/-- On `Fin 5`, `S_2^{(3)}` embeds into the `2`-edge linear hypergraph `{{0, 1, 2}, {0, 3, 4}}`. -/
theorem embeds_expansion_starGraph_two_twoDisjointEdgesFin5 :
    ∃ H : UniformHypergraph 3 (Fin 5), H.IsLinear ∧ #H.edges = 2 ∧
      (graphExpansion (SimpleGraph.starGraph (0 : Fin 3)) 3 (by decide)).Embeds H := by
  let H : UniformHypergraph 3 (Fin 5) := { edges := {{0, 1, 2}, {0, 3, 4}}, edge_card := by decide }
  have hlin : H.IsLinear := by rw [isLinear_iff_card_inter_le_one]; decide
  refine ⟨H, hlin, by decide, ?_⟩
  rw [embeds_graphExpansion_starGraph_iff (by decide) (by decide) hlin]
  exact ⟨0, by rw [degree_def, incEdges_def]; decide⟩

private lemma card_starGraph_three_edgeSet :
    Fintype.card (SimpleGraph.starGraph (0 : Fin 3)).edgeSet = 2 := by
  refine (Fintype.card_of_bijective (f := fun i : Fin 2 ↦
    if i = 0 then ⟨s(0, 1), (SimpleGraph.starGraph (0 : Fin 3)).mem_edgeSet.mpr (by decide)⟩
    else ⟨s(0, 2), (SimpleGraph.starGraph (0 : Fin 3)).mem_edgeSet.mpr (by decide)⟩)
      ⟨?_, ?_⟩).symm.trans (Fintype.card_fin 2)
  · intro i j hEq; fin_cases i <;> fin_cases j <;> simp at hEq ⊢
  · rintro ⟨s, hs⟩; refine Sym2.ind (fun a b hs ↦ ?_) s hs
    have hadj : (SimpleGraph.starGraph (0 : Fin 3)).Adj a b :=
      (SimpleGraph.starGraph (0 : Fin 3)).mem_edgeSet.mp hs
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- On `Fin 5`, `4 ≤ singleTuranNumber S_2^{(3)} 5`, strictly exceeding
`linearExtremalNumber S_2^{(3)} 5 = 1`. -/
theorem four_le_singleTuranNumber_expansion_starGraph_two_five :
    4 ≤ singleTuranNumber
      (graphExpansion (SimpleGraph.starGraph (0 : Fin 3)) 3 (by decide)) 5 := by
  let S2 := graphExpansion (SimpleGraph.starGraph (0 : Fin 3)) 3 (by decide)
  let H₄ : UniformHypergraph 3 (Fin 5) := (complete 3 (Fin 5)).induce {0, 1, 2, 3}
  have hnot : ¬ S2.Embeds H₄ := by
    intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    have hsub : univ.image f ⊆ ({0, 1, 2, 3} : Finset (Fin 5)) := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨z, _, rfl⟩
      have hz_edge : ∃ g ∈ S2.edges, z ∈ g := by
        cases z with
        | inl w =>
            by_cases hw0 : w = 0
            · subst hw0
              let e₀ : (SimpleGraph.starGraph (0 : Fin 3)).edgeSet :=
                ⟨s(0, 1), (SimpleGraph.starGraph (0 : Fin 3)).mem_edgeSet.mpr (by decide)⟩
              exact ⟨_, mem_edges_graphExpansion_iff.mpr ⟨e₀, rfl⟩,
                (inl_mem_expansion_edge_iff (r := 3)).mpr (by simp [e₀])⟩
            · let ew : (SimpleGraph.starGraph (0 : Fin 3)).edgeSet :=
                ⟨s(0, w), (SimpleGraph.starGraph (0 : Fin 3)).mem_edgeSet.mpr
                  (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hw0, Or.inl rfl⟩)⟩
              exact ⟨_, mem_edges_graphExpansion_iff.mpr ⟨ew, rfl⟩,
                (inl_mem_expansion_edge_iff (r := 3)).mpr (by simp [ew])⟩
        | inr p =>
            exact ⟨_, mem_edges_graphExpansion_iff.mpr ⟨p.1, rfl⟩,
              (inr_mem_expansion_edge_iff (r := 3)).mpr rfl⟩
      rcases hz_edge with ⟨g, hg, hzg⟩
      exact (mem_induce_edges_iff.mp ((isHom_iff.mp hfhom) g hg)).2 (mem_image_of_mem f hzg)
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, card_starGraph_three_edgeSet] at hle
    have h4 : #({0, 1, 2, 3} : Finset (Fin 5)) = 4 := by decide
    omega
  have hH4_edges : H₄.edges = ({0, 1, 2, 3} : Finset (Fin 5)).powersetCard 3 := by
    ext e
    simp only [H₄, mem_induce_edges_iff, mem_edges_complete, mem_powersetCard]
    exact and_comm
  have hH4_card : #H₄.edges = 4 := by rw [hH4_edges]; decide
  exact hH4_card ▸ card_edges_le_singleTuranNumber hnot

end Witnesses

/-! ### 5. Canonical Open Conjecture: Linear Four-Path Turán Bound -/

section LinearPathFourConjecture

/-- **Linear Four-Path Turán Conjecture at `(r, n)`**: for `3 ≤ r`, the `r`-uniform expansion
`P_4^{(r)} = graphExpansion (SimpleGraph.pathGraph 5) r _` of the `4`-edge path satisfies
`r * linearExtremalNumber P_4^{(r)} n ≤ (r + 1) * n`, and a linear `r`-uniform hypergraph `H` on
`Fin n` is `P_4^{(r)}`-free with `r * #H.edges = (r + 1) * n` if and only if `H` is isomorphic to a
vertex-disjoint union of affine-order Steiner `2`-designs `S(2, r, r ^ 2)`. -/
def LinearPathFourConjectureAt (r n : ℕ) : Prop :=
  ∀ hr : 3 ≤ r,
    let P4 := graphExpansion (SimpleGraph.pathGraph 5) r (by omega)
    r * linearExtremalNumber P4 n ≤ (r + 1) * n ∧
      ∀ H : UniformHypergraph r (Fin n),
        (H.IsLinear ∧ ¬ P4.Embeds H ∧ r * #H.edges = (r + 1) * n) ↔
          ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
            (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1),
            H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i))

/-- Definitional unfolding of `LinearPathFourConjectureAt`. -/
lemma linearPathFourConjectureAt_def (r n : ℕ) :
    LinearPathFourConjectureAt r n =
      ∀ hr : 3 ≤ r,
        let P4 := graphExpansion (SimpleGraph.pathGraph 5) r (by omega)
        r * linearExtremalNumber P4 n ≤ (r + 1) * n ∧
          ∀ H : UniformHypergraph r (Fin n),
            (H.IsLinear ∧ ¬ P4.Embeds H ∧ r * #H.edges = (r + 1) * n) ↔
              ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
                (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1),
                H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i)) := by rfl

/-- Logical characterization of `LinearPathFourConjectureAt`. -/
@[simp]
theorem linearPathFourConjectureAt_iff {r n : ℕ} :
    LinearPathFourConjectureAt r n ↔
      ∀ hr : 3 ≤ r,
        let P4 := graphExpansion (SimpleGraph.pathGraph 5) r (by omega)
        r * linearExtremalNumber P4 n ≤ (r + 1) * n ∧
          ∀ H : UniformHypergraph r (Fin n),
            (H.IsLinear ∧ ¬ P4.Embeds H ∧ r * #H.edges = (r + 1) * n) ↔
              ∃ (m : ℕ) (B : Fin m → Finset (Finset (Fin (r ^ 2))))
                (hB : ∀ i, (B i).IsBIBD (r ^ 2) r 1),
                H.IsIso (sigmaUnion fun i ↦ ofBIBD (hB i)) := by rfl

/-- **Linear Four-Path Turán Conjecture**: for all uniformities `r ≥ 3` and vertex counts `n`,
`LinearPathFourConjectureAt r n` holds, i.e., $\mathrm{ex}_{\mathrm{lin}}(n, P_4^{(r)}) \le
(r + 1) n / r$, with equality if and only if the extremal linear `r`-uniform hypergraph is a
vertex-disjoint union of Steiner systems $S(2, r, r^2)$. -/
def LinearPathFourConjecture : Prop :=
  ∀ r n : ℕ, 3 ≤ r → LinearPathFourConjectureAt r n

/-- Definitional unfolding of `LinearPathFourConjecture`. -/
lemma linearPathFourConjecture_def :
    LinearPathFourConjecture = ∀ r n : ℕ, 3 ≤ r → LinearPathFourConjectureAt r n := by rfl

/-- Logical characterization of `LinearPathFourConjecture`. -/
@[simp]
theorem linearPathFourConjecture_iff :
    LinearPathFourConjecture ↔ ∀ r n : ℕ, 3 ≤ r → LinearPathFourConjectureAt r n := by rfl

end LinearPathFourConjecture

end TauCeti.UniformHypergraph
