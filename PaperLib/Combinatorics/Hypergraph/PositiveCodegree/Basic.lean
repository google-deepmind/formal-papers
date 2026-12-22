module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.Hypergraph.TightTree
public import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteTripartiteHypergraph

import Mathlib.Tactic.Positivity

/-!
# Codegree Neighborhoods, Iterated Shadows, and `r`-Partite Uniform Hypergraphs

This module develops reusable shared infrastructure on `TauCeti.UniformHypergraph` for
codimension-`1` codegree neighborhoods, iterated shadows, and `r`-partite uniform hypergraphs:

1. **Codegree neighborhoods (`coNeighborhood`)**:
   - `TauCeti.UniformHypergraph.coNeighborhood` (`N_H(e)`), `coNeighborhood_def`,
     `mem_coNeighborhood_iff`, `notMem_coNeighborhood_of_card`, `card_coNeighborhood_eq_codegree`,
     `coNeighborhood_mapEquiv`, `card_coNeighborhood_mapEquiv`.
2. **Iterated shadows, `i`-set links, shadow graphs, and minimum positive `i`-degree**:
   - `TauCeti.UniformHypergraph.iterShadow` (`∂_i H`), `card_eq_of_mem_iterShadow`,
     `mem_iterShadow_iff`, `link` (`L_H(S)`), `card_link_sub_one_eq_coNeighborhood`,
     `minPosDegree` (`δ_i^+(H)`), `minPosDegree_sub_one_eq`.
   - `TauCeti.UniformHypergraph.shadowGraph_adj_iff_mem_iterShadow`,
     `not_cliqueFree_shadowGraph_iff`, and `not_cliqueFree_shadowGraph_of_embeds` for
     `TauCeti.UniformHypergraph.shadowGraph`.
3. **`r`-partite `r`-uniform hypergraphs and balanced complete `r`-partite `r`-graphs**:
   - `TauCeti.UniformHypergraph.IsRPartite`, `isRPartite_iff_exists_coloring`,
     `isRPartite_iff_exists_injOn`, `isRPartite_iff_exists_isHom_complete`,
     `isRPartite_iff_exists_partition`, `isRPartite_of_pairwise_disjoint_nonempty_inter`,
     `isRPartite_three_iff_isTripartite3`, `isRPartite_empty`, `IsRPartite.congr`,
     `IsRPartite.mono_edges`, `not_isRPartite_complete`, and
     `exists_card_coNeighborhood_le_div_of_isRPartite`.
   - `TauCeti.UniformHypergraph.completeRPartite`, `isRPartite_completeRPartite`,
     `div_le_card_coNeighborhood_completeRPartite`, and
     `exists_card_coNeighborhood_completeRPartite_eq`.

## Main declarations

- `TauCeti.UniformHypergraph.coNeighborhood`, `card_coNeighborhood_eq_codegree`,
  `card_coNeighborhood_mapEquiv`
- `TauCeti.UniformHypergraph.iterShadow`, `link`, `minPosDegree`,
  `shadowGraph_adj_iff_mem_iterShadow`
- `TauCeti.UniformHypergraph.IsRPartite`, `isRPartite_three_iff_isTripartite3`,
  `exists_card_coNeighborhood_le_div_of_isRPartite`, `completeRPartite`

## References

* Xizhi Liu, Sijie Ren, Jian Wang, *Positive codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem
  for the generalized triangle*, arXiv:2411.07090 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Codegree Neighborhoods -/

section PositiveCodegree

variable {r : ℕ} {U V : Type*}

/-- The codegree neighborhood `N_H(e) = {v ∈ V | insert v e ∈ H.edges}` of a vertex finset `e`
in an `r`-uniform hypergraph `H`. -/
def coNeighborhood [DecidableEq V] (H : UniformHypergraph r V) (e : Finset V) : Finset V :=
  (H.edges.biUnion id).filter (fun v ↦ insert v e ∈ H.edges)

/-- Definitional unfolding of `H.coNeighborhood e`. -/
lemma coNeighborhood_def [DecidableEq V] (H : UniformHypergraph r V) (e : Finset V) :
    H.coNeighborhood e = (H.edges.biUnion id).filter (fun v ↦ insert v e ∈ H.edges) := rfl

/-- Membership characterization of `H.coNeighborhood e`. -/
@[simp, grind =] lemma mem_coNeighborhood_iff [DecidableEq V] {H : UniformHypergraph r V}
    {e : Finset V} {v : V} : v ∈ H.coNeighborhood e ↔ insert v e ∈ H.edges := by
  rw [coNeighborhood_def, mem_filter, mem_biUnion]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨insert v e, h, mem_insert_self v e⟩, h⟩⟩

/-- When `#e = r - 1` (`1 ≤ r`), every vertex in `H.coNeighborhood e` lies outside `e`. -/
lemma notMem_coNeighborhood_of_card [DecidableEq V] {H : UniformHypergraph r V}
    (hr : 1 ≤ r) {e : Finset V} (he : #e = r - 1) {v : V} (hv : v ∈ H.coNeighborhood e) :
    v ∉ e := by
  intro hve
  have hcard := H.edge_card (insert v e) (mem_coNeighborhood_iff.mp hv)
  rw [insert_eq_of_mem hve, he] at hcard
  omega

/-- For `1 ≤ r` and `#e = r - 1`, `#(H.coNeighborhood e) = H.codegree e`. -/
theorem card_coNeighborhood_eq_codegree [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) {e : Finset V} (he : #e = r - 1) :
    #(H.coNeighborhood e) = H.codegree e := by
  rw [codegree_def]
  refine card_bij (fun v _ ↦ insert v e)
    (fun v hv ↦ mem_filter.mpr ⟨mem_coNeighborhood_iff.mp hv, subset_insert v e⟩)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_)
    (fun E hE ↦ ?_)
  · have hv₁e := notMem_coNeighborhood_of_card hr he hv₁
    have hmem : v₁ ∈ insert v₂ e := hEq ▸ mem_insert_self v₁ e
    exact (mem_insert.mp hmem).resolve_right hv₁e
  · rcases mem_filter.mp hE with ⟨hEH, heE⟩
    have hsub1 : #(E \ e) = 1 := by
      rw [card_sdiff_of_subset heE, H.edge_card E hEH, he]
      omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hsub1
    have hvE : v ∈ E \ e := hv.symm ▸ mem_singleton_self v
    rcases mem_sdiff.mp hvE with ⟨hvE', hve⟩
    have hins : insert v e = E := by
      refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hvE', heE⟩) ?_
      rw [card_insert_of_notMem hve, he, H.edge_card E hEH]
      omega
    exact ⟨v, mem_coNeighborhood_iff.mpr (hins ▸ hEH), hins⟩

/-- Pushing forward along a bijection `φ : U ≃ V` commutes with `coNeighborhood`. -/
theorem coNeighborhood_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (e : Finset U) :
    (H.mapEquiv φ).coNeighborhood (e.map φ.toEmbedding) =
      (H.coNeighborhood e).map φ.toEmbedding := by
  ext v
  simp only [mem_coNeighborhood_iff, mem_mapEquiv_edges_iff, mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hv
    refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
    have hmap : (insert v (e.map φ.toEmbedding)).map φ.symm.toEmbedding = insert (φ.symm v) e := by
      ext u; simp
    rwa [← hmap]
  · rintro ⟨u, hu, rfl⟩
    have hmap : (insert (φ u) (e.map φ.toEmbedding)).map φ.symm.toEmbedding = insert u e := by
      ext x; simp
    rwa [hmap]

/-- Pushing forward along a bijection preserves codegree neighborhood sizes. -/
@[simp, grind =] theorem card_coNeighborhood_mapEquiv [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph r U) (e : Finset U) :
    #((H.mapEquiv φ).coNeighborhood (e.map φ.toEmbedding)) = #(H.coNeighborhood e) := by
  rw [coNeighborhood_mapEquiv, card_map]

end PositiveCodegree

/-! ### 2. Iterated Shadows, `i`-Set Links, Shadow Graphs, and Minimum Positive `i`-Degree -/

section IteratedShadowAndLinks

variable {r : ℕ} {U V : Type*}

/-- The **`i`-th shadow** `∂_i H` of an `r`-uniform hypergraph `H`, defined by `i` applications
of `Finset.shadow`. -/
def iterShadow [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) : Finset (Finset V) :=
  Finset.shadow^[i] H.edges

/-- Definitional unfolding of `H.iterShadow i`. -/
lemma iterShadow_def [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) :
    H.iterShadow i = Finset.shadow^[i] H.edges := rfl

/-- The `0`-th shadow of `H` is `H.edges`. -/
@[simp] lemma iterShadow_zero [DecidableEq V] (H : UniformHypergraph r V) :
    H.iterShadow 0 = H.edges := rfl

/-- The `1`-st shadow of `H` is `H.shadow`. -/
@[simp] lemma iterShadow_one [DecidableEq V] (H : UniformHypergraph r V) :
    H.iterShadow 1 = H.shadow := by
  rw [iterShadow_def, Function.iterate_one, shadow_def]

/-- Iterated shadow step: `H.iterShadow (i + 1) = Finset.shadow (H.iterShadow i)`. -/
lemma iterShadow_succ [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) :
    H.iterShadow (i + 1) = Finset.shadow (H.iterShadow i) := by
  rw [iterShadow_def, iterShadow_def, Function.iterate_succ_apply']

private lemma sized_iterShadow [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) :
    (H.iterShadow i : Set (Finset V)).Sized (r - i) := by
  induction i with
  | zero => simpa [iterShadow_zero] using H.sized_edges
  | succ i ih =>
    rw [iterShadow_succ, show r - (i + 1) = (r - i) - 1 by omega]
    exact ih.shadow

/-- Every member of `H.iterShadow i` has cardinality `r - i`. -/
lemma card_eq_of_mem_iterShadow [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ}
    {e : Finset V} (he : e ∈ H.iterShadow i) : #e = r - i :=
  H.sized_iterShadow i he

private lemma subset_edge_of_mem_iterShadow [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ}
    {e : Finset V} (he : e ∈ H.iterShadow i) : ∃ E ∈ H.edges, e ⊆ E := by
  induction i generalizing e with
  | zero => exact ⟨e, he, Subset.rfl⟩
  | succ i ih =>
    rw [iterShadow_succ, Finset.mem_shadow_iff] at he
    rcases he with ⟨f, hf, x, _, rfl⟩
    obtain ⟨E, hE, hfE⟩ := ih hf
    exact ⟨E, hE, (erase_subset x f).trans hfE⟩

private lemma mem_iterShadow_of_subset [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ}
    (hi : i ≤ r) {E e : Finset V} (hE : E ∈ H.edges) (heE : e ⊆ E) (hcard : #e = r - i) :
    e ∈ H.iterShadow i := by
  induction i generalizing e with
  | zero =>
    rw [iterShadow_zero]
    have hEq : e = E := eq_of_subset_of_card_le heE (by rw [H.edge_card E hE, hcard, Nat.sub_zero])
    exact hEq ▸ hE
  | succ i ih =>
    have hpos : 0 < #(E \ e) := by
      rw [card_sdiff_of_subset heE, H.edge_card E hE, hcard]
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    rcases mem_sdiff.mp hx with ⟨hxE, hxe⟩
    have hcard' : #(insert x e) = r - i := by
      rw [card_insert_of_notMem hxe, hcard]
      omega
    have hins : insert x e ∈ H.iterShadow i :=
      ih (by omega) (insert_subset_iff.mpr ⟨hxE, heE⟩) hcard'
    rw [iterShadow_succ, ← erase_insert hxe]
    exact Finset.erase_mem_shadow hins (mem_insert_self x e)

/-- For `i ≤ r`, `e ∈ H.iterShadow i` iff `#e = r - i` and `e ⊆ E` for some `E ∈ H.edges`. -/
theorem mem_iterShadow_iff [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ} (hi : i ≤ r)
    {e : Finset V} : e ∈ H.iterShadow i ↔ #e = r - i ∧ ∃ E ∈ H.edges, e ⊆ E :=
  ⟨fun he ↦ ⟨card_eq_of_mem_iterShadow he, subset_edge_of_mem_iterShadow he⟩,
    fun ⟨hcard, _, hE, heE⟩ ↦ mem_iterShadow_of_subset hi hE heE hcard⟩

/-- The `i`-set link `L_H(S) = {e ∈ ∂_i H | S ∪ e ∈ H.edges}` of a vertex finset `S`. -/
def link [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) (S : Finset V) :
    Finset (Finset V) :=
  (H.iterShadow i).filter (fun e ↦ S ∪ e ∈ H.edges)

/-- Definitional unfolding of `H.link i S`. -/
lemma link_def [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) (S : Finset V) :
    H.link i S = (H.iterShadow i).filter (fun e ↦ S ∪ e ∈ H.edges) := rfl

/-- Membership characterization of `H.link i S`. -/
@[simp, grind =] lemma mem_link_iff [DecidableEq V] {H : UniformHypergraph r V} {i : ℕ}
    {S e : Finset V} : e ∈ H.link i S ↔ e ∈ H.iterShadow i ∧ S ∪ e ∈ H.edges := by
  rw [link_def, mem_filter]

/-- When `1 ≤ r` and `#e = r - 1`, `#(H.link (r - 1) e) = #(H.coNeighborhood e)`. -/
theorem card_link_sub_one_eq_coNeighborhood [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) {e : Finset V} :
    #(H.link (r - 1) e) = #(H.coNeighborhood e) := by
  refine (card_bij (fun v _ ↦ ({v} : Finset V)) ?_ ?_ ?_).symm
  · intro v hv
    rw [mem_coNeighborhood_iff] at hv
    have hEq : e ∪ {v} = insert v e := by ext x; simp
    have hv_sh : ({v} : Finset V) ∈ H.iterShadow (r - 1) :=
      mem_iterShadow_of_subset (by omega) hv (singleton_subset_iff.mpr (mem_insert_self v e))
        (by simp; omega)
    exact mem_link_iff.mpr ⟨hv_sh, hEq ▸ hv⟩
  · intro v₁ _ v₂ _ hEq
    exact singleton_injective hEq
  · intro f hf
    rcases mem_link_iff.mp hf with ⟨hf_sh, hf_ed⟩
    have hf1 : #f = 1 := by
      have := card_eq_of_mem_iterShadow hf_sh
      omega
    obtain ⟨v, rfl⟩ := card_eq_one.mp hf1
    have hEq : insert v e = e ∪ {v} := by ext x; simp
    exact ⟨v, mem_coNeighborhood_iff.mpr (hEq ▸ hf_ed), rfl⟩

/-- The **minimum positive `i`-degree** `δ_i^+(H) = min { |L_H(e)| | e ∈ ∂_{r-i} H }` (`0` when
`∂_{r-i} H = ∅`). -/
def minPosDegree [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) : ℕ :=
  if h : (H.iterShadow (r - i)).Nonempty then
    ((H.iterShadow (r - i)).image (fun e ↦ #(H.link i e))).min' (h.image _)
  else 0

/-- Definitional unfolding of `H.minPosDegree i`. -/
lemma minPosDegree_def [DecidableEq V] (H : UniformHypergraph r V) (i : ℕ) :
    H.minPosDegree i =
      if h : (H.iterShadow (r - i)).Nonempty then
        ((H.iterShadow (r - i)).image (fun e ↦ #(H.link i e))).min' (h.image _)
      else 0 := rfl

/-- For `1 ≤ r`, `H.minPosDegree (r - 1)` equals the minimum of `#(H.coNeighborhood e)` over
`e ∈ H.shadow` (`0` when `H.shadow = ∅`). -/
theorem minPosDegree_sub_one_eq [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) :
    H.minPosDegree (r - 1) =
      if h : H.shadow.Nonempty then
        (H.shadow.image (fun e ↦ #(H.coNeighborhood e))).min' (h.image _)
      else 0 := by
  have hsub : r - (r - 1) = 1 := by omega
  rw [minPosDegree_def, hsub]
  simp only [iterShadow_one]
  split_ifs with hne
  · congr 1
    ext k
    simp only [mem_image]
    refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
    rw [card_link_sub_one_eq_coNeighborhood H hr]
  · rfl

/-- For `2 ≤ r`, adjacency in `H.shadowGraph` is equivalent to `{u, v} ∈ H.iterShadow (r - 2)`. -/
theorem shadowGraph_adj_iff_mem_iterShadow [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 2 ≤ r) {u v : V} :
    H.shadowGraph.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ H.iterShadow (r - 2) := by
  rw [shadowGraph_adj]
  refine and_congr_right fun huv ↦ ?_
  rw [mem_iterShadow_iff (by omega), card_pair huv]
  exact ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩

/-- Decidable adjacency instance for `H.shadowGraph`. -/
instance instDecidableRelShadowGraphAdj [DecidableEq V] (H : UniformHypergraph r V) :
    DecidableRel H.shadowGraph.Adj := fun u v ↦ by
  rw [shadowGraph_adj]
  infer_instance

/-- For `2 ≤ r`, `H.shadowGraph` contains a `k`-clique iff there exists a `k`-element vertex subset
whose every pair is contained in some hyperedge of `H`. -/
theorem not_cliqueFree_shadowGraph_iff [DecidableEq V] (H : UniformHypergraph r V) (hr : 2 ≤ r)
    (k : ℕ) :
    ¬ H.shadowGraph.CliqueFree k ↔
      ∃ S : Finset V, #S = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃ E ∈ H.edges, {u, v} ⊆ E := by
  simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff, Set.Pairwise, mem_coe]
  constructor
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨S, hcard, fun u hu v hv huv ↦ ?_⟩
    have hadj := (shadowGraph_adj_iff_mem_iterShadow H hr).mp (hcl hu hv huv)
    exact (mem_iterShadow_iff (by omega)).mp hadj.2 |>.2
  · rintro ⟨S, hcard, hpair⟩
    refine ⟨S, fun u hu v hv huv ↦ (shadowGraph_adj_iff_mem_iterShadow H hr).mpr ⟨huv, ?_⟩, hcard⟩
    exact (mem_iterShadow_iff (by omega)).mpr ⟨by rw [card_pair huv]; omega, hpair u hu v hv huv⟩

/-- If `F` embeds into `H` (`2 ≤ r`) and `F.shadowGraph` contains a `k`-clique, then so does
`H.shadowGraph`. -/
theorem not_cliqueFree_shadowGraph_of_embeds [DecidableEq U] [DecidableEq V] (hr : 2 ≤ r)
    {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hemb : F.Embeds H) {k : ℕ} (hcl : ¬ F.shadowGraph.CliqueFree k) :
    ¬ H.shadowGraph.CliqueFree k := by
  rcases (not_cliqueFree_shadowGraph_iff F hr k).mp hcl with ⟨S, hcard, hpair⟩
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  rw [not_cliqueFree_shadowGraph_iff H hr k]
  refine ⟨S.image f, (card_image_of_injective S hinj).trans hcard, fun x hx y hy hxy ↦ ?_⟩
  rcases mem_image.mp hx with ⟨u, hu, rfl⟩
  rcases mem_image.mp hy with ⟨v, hv, rfl⟩
  obtain ⟨E, hEF, huvE⟩ := hpair u hu v hv (fun h ↦ hxy (congrArg f h))
  refine ⟨E.image f, (isHom_iff.mp hhom) E hEF, ?_⟩
  exact insert_subset_iff.mpr ⟨mem_image_of_mem f (huvE (mem_insert_self u {v})),
    singleton_subset_iff.mpr (mem_image_of_mem f (huvE (mem_insert_of_mem (mem_singleton_self v))))⟩

end IteratedShadowAndLinks

/-! ### 3. `r`-Partite `r`-Uniform Hypergraphs and Balanced Complete `r`-Partite `r`-Graphs -/

section RPartite

variable {r : ℕ} {U V : Type*}

/-- An `r`-uniform hypergraph `H` is **`r`-partite** (`H.IsRPartite`) if its underlying
`Hypergraph` is `r`-partite. -/
def IsRPartite (H : UniformHypergraph r V) : Prop :=
  H.toHypergraph.IsPartite r

/-- Definitional unfolding of `H.IsRPartite`. -/
lemma isRPartite_def (H : UniformHypergraph r V) :
    H.IsRPartite = H.toHypergraph.IsPartite r := rfl

/-- Characterization of `H.IsRPartite` via `Hypergraph.IsPartite`. -/
lemma isRPartite_iff_toHypergraph_isPartite (H : UniformHypergraph r V) :
    H.IsRPartite ↔ H.toHypergraph.IsPartite r := Iff.rfl

/-- Coloring characterization of `H.IsRPartite`: there exists `c : V → Fin r` such that every
edge of `H` contains a unique vertex of each color `i : Fin r`. -/
theorem isRPartite_iff_exists_coloring (H : UniformHypergraph r V) :
    H.IsRPartite ↔
      ∃ c : V → Fin r, ∀ e ∈ H.edges, ∀ i : Fin r, ∃! v ∈ e, c v = i := by
  rw [isRPartite_def, Hypergraph.isPartite_iff_exists_coloring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c ⟨v, (H.toHypergraph_vertexSet).symm ▸ Set.mem_univ v⟩, fun e he i ↦ ?_⟩
    obtain ⟨v, ⟨hve, hcv⟩, hvuniq⟩ := hc (e : Set V) (coe_mem_toHypergraph_edgeSet.mpr he) i
    exact ⟨v.val, ⟨hve, hcv⟩, fun w ⟨hwe, hcw⟩ ↦
      congrArg Subtype.val
        (hvuniq ⟨w, (H.toHypergraph_vertexSet).symm ▸ Set.mem_univ w⟩ ⟨hwe, hcw⟩)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c v.val, fun e he i ↦ ?_⟩
    rcases (toHypergraph_edgeSet H) ▸ he with ⟨f, hf, rfl⟩
    obtain ⟨v, ⟨hvf, hcv⟩, hvuniq⟩ := hc f hf i
    exact ⟨⟨v, (H.toHypergraph_vertexSet).symm ▸ Set.mem_univ v⟩, ⟨hvf, hcv⟩, fun w ⟨hwf, hcw⟩ ↦
      Subtype.ext (hvuniq w.val ⟨hwf, hcw⟩)⟩

/-- Injectivity characterization of `H.IsRPartite`: there exists `c : V → Fin r` that is
injective on every hyperedge of `H`. -/
theorem isRPartite_iff_exists_injOn (H : UniformHypergraph r V) :
    H.IsRPartite ↔ ∃ c : V → Fin r, ∀ e ∈ H.edges, Set.InjOn c (e : Set V) := by
  classical
  rw [isRPartite_iff_exists_coloring]
  refine exists_congr fun c ↦ forall₂_congr fun e he ↦ ?_
  have hbij : (∀ i : Fin r, ∃! v : e, c v.val = i) ↔ Function.Bijective (fun v : e ↦ c v.val) :=
    Function.bijective_iff_existsUnique (fun v : e ↦ c v.val) |>.symm
  have hcard : Fintype.card e = Fintype.card (Fin r) := by
    rw [Fintype.card_coe, Fintype.card_fin, H.edge_card e he]
  have hbij2 : Function.Bijective (fun v : e ↦ c v.val) ↔
      Function.Injective (fun v : e ↦ c v.val) :=
    (Fintype.bijective_iff_injective_and_card _).trans (and_iff_left hcard)
  rw [Set.injOn_iff_injective]
  refine Iff.trans ?_ (hbij.trans hbij2)
  constructor
  · intro h i
    obtain ⟨v, ⟨hve, hcv⟩, hvuniq⟩ := h i
    exact ⟨⟨v, hve⟩, hcv, fun w hcw ↦ Subtype.ext (hvuniq w.val ⟨w.property, hcw⟩)⟩
  · intro h i
    obtain ⟨⟨v, hve⟩, hcv, hvuniq⟩ := h i
    exact ⟨v, ⟨hve, hcv⟩, fun w ⟨hwe, hcw⟩ ↦ congrArg Subtype.val (hvuniq ⟨w, hwe⟩ hcw)⟩

/-- Homomorphism characterization of `H.IsRPartite`: `H` admits a homomorphism into `complete r
(Fin r)`. -/
theorem isRPartite_iff_exists_isHom_complete (H : UniformHypergraph r V) :
    H.IsRPartite ↔ ∃ c : V → Fin r, H.IsHom (complete r (Fin r)) c := by
  classical
  rw [isRPartite_iff_exists_injOn]
  refine exists_congr fun c ↦ ?_
  simp only [isHom_iff, mem_edges_complete]
  refine forall₂_congr fun e he ↦ ?_
  rw [← card_image_iff (s := e) (f := c), H.edge_card e he]

/-- Finset-partition characterization of `H.IsRPartite` on a finite vertex type `V`. -/
theorem isRPartite_iff_exists_partition [Finite V] [DecidableEq V] (H : UniformHypergraph r V) :
    H.IsRPartite ↔
      ∃ P : Fin r → Finset V,
        Pairwise (Function.onFun Disjoint P) ∧ (∀ v : V, ∃ i : Fin r, v ∈ P i) ∧
          ∀ e ∈ H.edges, ∀ i : Fin r, #(e ∩ P i) = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isRPartite_iff_exists_coloring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ univ.filter (fun v ↦ c v = i), ?_, fun v ↦ ⟨c v, by simp⟩, fun e he i ↦ ?_⟩
    · intro i j hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
      exact hij (hv₁.symm.trans hv₂)
    · obtain ⟨v, ⟨hve, hcv⟩, hvuniq⟩ := hc e he i
      refine card_eq_one.mpr ⟨v, eq_singleton_iff_unique_mem.mpr
        ⟨by simp [hve, hcv], fun w hw ↦ ?_⟩⟩
      simp only [mem_inter, mem_filter, mem_univ, true_and] at hw
      exact hvuniq w hw
  · rintro ⟨P, hdisj, hcov, hedges⟩
    choose c hc using hcov
    refine ⟨c, fun e he i ↦ ?_⟩
    obtain ⟨v, hv⟩ := card_eq_one.mp (hedges e he i)
    have hv' : v ∈ e ∩ P i := hv.symm ▸ mem_singleton_self v
    rcases mem_inter.mp hv' with ⟨hve, hvPi⟩
    have hcv : c v = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (hc v) hvPi
    refine ⟨v, ⟨hve, hcv⟩, fun w ⟨hwe, hcw⟩ ↦ ?_⟩
    have hwPi : w ∈ P i := hcw ▸ hc w
    have hw_mem : w ∈ ({v} : Finset V) := hv ▸ mem_inter.mpr ⟨hwe, hwPi⟩
    exact mem_singleton.mp hw_mem

/-- Sufficient condition for `H.IsRPartite` (`1 ≤ r`): `r` pairwise disjoint vertex sets meeting
every hyperedge of `H`. -/
theorem isRPartite_of_pairwise_disjoint_nonempty_inter [DecidableEq V] (hr : 1 ≤ r)
    {H : UniformHypergraph r V} {P : Fin r → Finset V}
    (hdisj : Pairwise (Function.onFun Disjoint P))
    (hinter : ∀ e ∈ H.edges, ∀ i : Fin r, (e ∩ P i).Nonempty) :
    H.IsRPartite := by
  classical
  let c : V → Fin r := fun v ↦
    if h : ∃ i : Fin r, v ∈ P i then Classical.choose h else ⟨0, hr⟩
  rw [isRPartite_iff_exists_injOn]
  refine ⟨c, fun e he ↦ ?_⟩
  choose f hf using hinter e he
  have hinj_f : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hfi : f i ∈ P i := (mem_inter.mp (hf i)).2
    have hfj : f i ∈ P j := hij ▸ (mem_inter.mp (hf j)).2
    exact Finset.disjoint_left.mp (hdisj hne) hfi hfj
  have hbij : Function.Bijective (fun i : Fin r ↦ (⟨f i, (mem_inter.mp (hf i)).1⟩ : e)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h ↦ hinj_f (congrArg Subtype.val h), by simp [H.edge_card e he]⟩
  intro u hu v hv huv
  obtain ⟨i, hi⟩ := hbij.2 ⟨u, hu⟩
  obtain ⟨j, hj⟩ := hbij.2 ⟨v, hv⟩
  have hui : u = f i := (congrArg Subtype.val hi).symm
  have hvj : v = f j := (congrArg Subtype.val hj).symm
  subst hui hvj
  have hcu : c (f i) = i := by
    have hex : ∃ k : Fin r, f i ∈ P k := ⟨i, (mem_inter.mp (hf i)).2⟩
    dsimp only [c]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) (mem_inter.mp (hf i)).2
  have hcv : c (f j) = j := by
    have hex : ∃ k : Fin r, f j ∈ P k := ⟨j, (mem_inter.mp (hf j)).2⟩
    dsimp only [c]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (Classical.choose_spec hex) (mem_inter.mp (hf j)).2
  rw [hcu, hcv] at huv
  subst huv
  rfl

/-- For `r = 3` and finite `V`, `H.IsRPartite` is equivalent to `H.IsTripartite3`. -/
theorem isRPartite_three_iff_isTripartite3 [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) : H.IsRPartite ↔ H.IsTripartite3 := by
  rw [isRPartite_iff_exists_partition, isTripartite3_iff]
  constructor
  · rintro ⟨P, hdisj, hcov, hedges⟩
    refine ⟨P 0, P 1, P 2, isTripartition_iff.mpr
      ⟨hdisj (by decide), hdisj (by decide), hdisj (by decide), ?_⟩, fun e he ↦ ?_⟩
    · ext v
      simp only [mem_union, mem_univ, iff_true]
      obtain ⟨i, hi⟩ := hcov v
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rw [isCrossTriple_iff]
      exact ⟨hedges e he 0, hedges e he 1, hedges e he 2⟩
  · rintro ⟨U₁, U₂, U₃, hpart, hcross⟩
    rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
    let P : Fin 3 → Finset V := ![U₁, U₂, U₃]
    refine ⟨P, fun i j hij ↦ ?_, fun v ↦ ?_, fun e he i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp [Function.onFun, P]
      · exact absurd rfl hij
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hij
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hij
    · have hv : v ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ mem_univ v
      simp only [mem_union] at hv
      rcases hv with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · have hcr := isCrossTriple_iff.mp (hcross e he)
      fin_cases i
      · exact hcr.1
      · exact hcr.2.1
      · exact hcr.2.2

/-- The empty `r`-uniform hypergraph (`1 ≤ r`) is `r`-partite. -/
theorem isRPartite_empty (r : ℕ) (hr : 1 ≤ r) (V : Type*) : (empty r V).IsRPartite := by
  rw [isRPartite_iff_exists_coloring]
  exact ⟨fun _ ↦ ⟨0, hr⟩, fun e he ↦ absurd he (by simp)⟩

/-- Isomorphic `r`-uniform hypergraphs agree on `IsRPartite`. -/
theorem IsRPartite.congr {F : UniformHypergraph r U} {H : UniformHypergraph r V}
    (hiso : F.IsIso H) : F.IsRPartite ↔ H.IsRPartite := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rw [isRPartite_iff_exists_coloring, isRPartite_iff_exists_coloring]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c (φ.toEquiv.symm v), fun e he i ↦ ?_⟩
    classical
    have hpre : e.map φ.toEquiv.symm.toEmbedding ∈ F.edges := by
      simpa using φ.symm.map_mem_edges_iff.mpr he
    obtain ⟨u, ⟨hu_pre, hcu⟩, hu_uniq⟩ := hc _ hpre i
    rw [mem_map, Equiv.coe_toEmbedding] at hu_pre
    rcases hu_pre with ⟨v, hve, rfl⟩
    refine ⟨v, ⟨hve, hcu⟩, fun w ⟨hwe, hcw⟩ ↦ ?_⟩
    have hw_pre : φ.toEquiv.symm w ∈ e.map φ.toEquiv.symm.toEmbedding :=
      mem_map.mpr ⟨w, hwe, rfl⟩
    exact φ.toEquiv.symm.injective (hu_uniq (φ.toEquiv.symm w) ⟨hw_pre, hcw⟩)
  · rintro ⟨c, hc⟩
    refine ⟨fun u ↦ c (φ u), fun e he i ↦ ?_⟩
    classical
    have himg : e.map φ.toEquiv.toEmbedding ∈ H.edges := φ.map_mem_edges_iff.mpr he
    obtain ⟨v, ⟨hv_img, hcv⟩, hv_uniq⟩ := hc _ himg i
    rw [mem_map, Equiv.coe_toEmbedding] at hv_img
    rcases hv_img with ⟨u, hue, rfl⟩
    refine ⟨u, ⟨hue, hcv⟩, fun w ⟨hwe, hcw⟩ ↦ ?_⟩
    have hw_img : φ w ∈ e.map φ.toEquiv.toEmbedding := mem_map.mpr ⟨w, hwe, rfl⟩
    exact φ.injective (hv_uniq (φ w) ⟨hw_img, hcw⟩)

/-- Passing to a subhypergraph preserves `IsRPartite`. -/
theorem IsRPartite.mono_edges {H₁ H₂ : UniformHypergraph r V} (h : H₂.IsRPartite)
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsRPartite := by
  rw [isRPartite_iff_exists_coloring] at h ⊢
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun e he i ↦ hc e (hsub he) i⟩

/-- For `2 ≤ r` and `r < |V|`, the complete `r`-graph `complete r V` is not `r`-partite. -/
theorem not_isRPartite_complete [Fintype V] (hr : 2 ≤ r) (hcard : r < Fintype.card V) :
    ¬ (complete r V).IsRPartite := by
  classical
  rw [isRPartite_iff_exists_injOn]
  rintro ⟨c, hc⟩
  obtain ⟨u, v, huv, hcu⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simpa using hcard)
  obtain ⟨S, hSuv, hScard⟩ :=
    exists_superset_card_eq (s := ({u, v} : Finset V)) (n := r)
      (by rw [card_pair huv]; omega) hcard.le
  have hS_edge : S ∈ (complete r V).edges := mem_edges_complete.mpr hScard
  exact huv (hc S hS_edge (hSuv (mem_insert_self u {v}))
    (hSuv (mem_insert_of_mem (mem_singleton_self v))) hcu)

/-- **Pigeonhole upper bound on codegree neighborhoods for `r`-partite `r`-graphs**: if `1 ≤ r`,
`H` is `r`-partite on a finite vertex type `V`, and `H.shadow.Nonempty`, then some shadow
`(r - 1)`-tuple `e ∈ H.shadow` satisfies `#(H.coNeighborhood e) ≤ Fintype.card V / r`. -/
theorem exists_card_coNeighborhood_le_div_of_isRPartite [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 1 ≤ r) (hpart : H.IsRPartite)
    (hne : H.shadow.Nonempty) :
    ∃ e ∈ H.shadow, #(H.coNeighborhood e) ≤ Fintype.card V / r := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨E, hE, _⟩ := mem_shadow_iff_exists_erase.mp he₀
  obtain ⟨P, hdisj, _, hedges⟩ := (isRPartite_iff_exists_partition H).mp hpart
  have hsub_cov : ∀ i : Fin r,
      ∃ v ∈ E, v ∈ P i ∧ H.coNeighborhood (E.erase v) ⊆ P i := fun i ↦ by
    obtain ⟨v, hv⟩ := card_eq_one.mp (hedges E hE i)
    have hv' : v ∈ E ∩ P i := hv.symm ▸ mem_singleton_self v
    rcases mem_inter.mp hv' with ⟨hvE, hvPi⟩
    refine ⟨v, hvE, hvPi, fun w hw ↦ ?_⟩
    rw [mem_coNeighborhood_iff] at hw
    obtain ⟨u, hu⟩ := card_eq_one.mp (hedges (insert w (E.erase v)) hw i)
    by_contra hwPi
    have hE_er : (E.erase v) ∩ P i = ∅ := by
      ext z
      simp only [mem_inter, mem_erase, notMem_empty, iff_false]
      rintro ⟨⟨hzv, hzE⟩, hzPi⟩
      have hz_mem : z ∈ ({v} : Finset V) := hv ▸ mem_inter.mpr ⟨hzE, hzPi⟩
      exact hzv (mem_singleton.mp hz_mem)
    have hins_empty : (insert w (E.erase v)) ∩ P i = ∅ := by
      ext z
      simp only [mem_inter, mem_insert, notMem_empty, iff_false]
      rintro ⟨rfl | hze, hzPi⟩
      · exact hwPi hzPi
      · have : z ∈ (E.erase v) ∩ P i := mem_inter.mpr ⟨hze, hzPi⟩
        rw [hE_er] at this
        exact notMem_empty z this
    have hu' : u ∈ (insert w (E.erase v)) ∩ P i := hu.symm ▸ mem_singleton_self u
    rw [hins_empty] at hu'
    exact notMem_empty u hu'
  choose f hf using hsub_cov
  have hsum_le : ∑ i : Fin r, #(H.coNeighborhood (E.erase (f i))) ≤ Fintype.card V :=
    calc ∑ i : Fin r, #(H.coNeighborhood (E.erase (f i)))
        ≤ ∑ i : Fin r, #(P i) := sum_le_sum fun i _ ↦ card_le_card (hf i).2.2
      _ = #(univ.biUnion P) := (card_biUnion fun i _ j _ hij ↦ hdisj hij).symm
      _ ≤ Fintype.card V := (card_le_card (subset_univ _)).trans_eq card_univ
  by_contra! hgt
  have hlt : Fintype.card V < r * (Fintype.card V / r + 1) := by
    have hdiv := Nat.div_add_mod (Fintype.card V) r
    have hmod := Nat.mod_lt (Fintype.card V) hr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hle : r * (Fintype.card V / r + 1) ≤ ∑ i : Fin r, #(H.coNeighborhood (E.erase (f i))) :=
    calc r * (Fintype.card V / r + 1)
        = ∑ _i : Fin r, (Fintype.card V / r + 1) := by rw [sum_const, card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin r, #(H.coNeighborhood (E.erase (f i))) := sum_le_sum fun i _ ↦
          hgt (E.erase (f i)) (erase_mem_shadow hE (hf i).1)
  omega

/-- The **balanced complete `r`-partite `r`-uniform hypergraph** on `Fin n` (`1 ≤ r`), with parts
`{v : Fin n | v.1 % r = i.1}` for `i : Fin r`. -/
def completeRPartite (r n : ℕ) : UniformHypergraph r (Fin n) where
  edges :=
    if 1 ≤ r then
      (univ.powersetCard r).filter fun e ↦
        ∀ i : Fin r, #(e.filter fun v : Fin n ↦ v.val % r = i.val) = 1
    else ∅
  edge_card e he := by
    split_ifs at he
    · exact (mem_powersetCard.mp (mem_filter.mp he).1).2
    · exact absurd he (notMem_empty e)

/-- Membership characterization for hyperedges of `completeRPartite r n`. -/
@[simp, grind =] lemma mem_edges_completeRPartite_iff {r n : ℕ} {e : Finset (Fin n)} :
    e ∈ (completeRPartite r n).edges ↔
      1 ≤ r ∧ #e = r ∧ ∀ i : Fin r, #(e.filter fun v : Fin n ↦ v.val % r = i.val) = 1 := by
  dsimp [completeRPartite]
  split_ifs with hr
  · simp [hr, mem_powersetCard]
  · simp [hr]

/-- For `1 ≤ r`, `completeRPartite r n` is `r`-partite. -/
theorem isRPartite_completeRPartite {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (completeRPartite r n).IsRPartite := by
  rw [isRPartite_iff_exists_coloring]
  refine ⟨fun v ↦ ⟨v.val % r, Nat.mod_lt v.val hr⟩, fun e he i ↦ ?_⟩
  rcases mem_edges_completeRPartite_iff.mp he with ⟨_, _, hpart⟩
  obtain ⟨v, hv⟩ := card_eq_one.mp (hpart i)
  have hv_mem := mem_filter.mp (hv.symm ▸ mem_singleton_self v)
  refine ⟨v, ⟨hv_mem.1, Fin.ext hv_mem.2⟩, fun w ⟨hwe, hcw⟩ ↦ ?_⟩
  have hw_mem : w ∈ ({v} : Finset (Fin n)) :=
    hv ▸ mem_filter.mpr ⟨hwe, Fin.ext_iff.mp hcw⟩
  exact mem_singleton.mp hw_mem

private lemma card_div_le_mod_part {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (i : Fin r) :
    n / r ≤ #(univ.filter fun v : Fin n ↦ v.val % r = i.val) :=
  (card_univ.trans (Fintype.card_fin (n / r))).symm.trans_le
    (card_le_card_of_injOn (s := (univ : Finset (Fin (n / r))))
      (t := univ.filter fun v : Fin n ↦ v.val % r = i.val)
      (fun k : Fin (n / r) ↦ (⟨k.val * r + i.val, by
        have h1 : (k.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r k.isLt
        have h2 : (n / r) * r ≤ n := Nat.div_mul_le_self n r
        have h3 : (k.val + 1) * r = k.val * r + r := by ring
        omega⟩ : Fin n))
      (fun k _ ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and, Nat.add_comm,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt])
      (fun k₁ _ k₂ _ hEq ↦ by
        have hval := Fin.ext_iff.mp hEq
        dsimp at hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr (by omega))))

private lemma coNeighborhood_completeRPartite_eq {r : ℕ} (hr : 1 ≤ r) {n : ℕ}
    {e : Finset (Fin n)} (he : e ∈ (completeRPartite r n).shadow) :
    ∃ i₀ : Fin r,
      (completeRPartite r n).coNeighborhood e = univ.filter fun v : Fin n ↦ v.val % r = i₀.val := by
  rcases mem_shadow_iff_exists_erase.mp he with ⟨E, hE, u, huE, rfl⟩
  rcases mem_edges_completeRPartite_iff.mp hE with ⟨_, hcardE, hparts⟩
  let i₀ : Fin r := ⟨u.val % r, Nat.mod_lt u.val hr⟩
  refine ⟨i₀, ?_⟩
  ext w
  rw [mem_coNeighborhood_iff, mem_edges_completeRPartite_iff]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, hcard_ins, hw_parts⟩
    by_contra hw_ne
    let iw : Fin r := ⟨w.val % r, Nat.mod_lt w.val hr⟩
    have hiw_ne : iw ≠ i₀ := fun h ↦ hw_ne (Fin.ext_iff.mp h)
    obtain ⟨z, hz⟩ := card_eq_one.mp (hparts iw)
    have hz_mem := mem_filter.mp (hz.symm ▸ mem_singleton_self z)
    have hzu : z ≠ u := fun h ↦ hiw_ne (Fin.ext (by simp [iw, i₀, ← h, hz_mem.2]))
    have hz_ins1 : z ∈ insert w (E.erase u) := mem_insert_of_mem (mem_erase.mpr ⟨hzu, hz_mem.1⟩)
    have hz_ins2 : w ∈ insert w (E.erase u) := mem_insert_self w (E.erase u)
    have hzw : z = w := by
      obtain ⟨q, hq⟩ := card_eq_one.mp (hw_parts iw)
      have h1 : z = q := mem_singleton.mp (hq ▸ mem_filter.mpr ⟨hz_ins1, hz_mem.2⟩)
      have h2 : w = q := mem_singleton.mp (hq ▸ mem_filter.mpr ⟨hz_ins2, rfl⟩)
      exact h1.trans h2.symm
    subst hzw
    have hz_er : z ∈ E.erase u := mem_erase.mpr ⟨hzu, hz_mem.1⟩
    rw [insert_eq_of_mem hz_er, card_erase_of_mem huE, hcardE] at hcard_ins
    omega
  · intro hwi₀
    have hw_not_er : w ∉ E.erase u := fun hwE ↦ by
      obtain ⟨z, hz⟩ := card_eq_one.mp (hparts i₀)
      have h1 : w = z := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨(mem_erase.mp hwE).2, hwi₀⟩)
      have h2 : u = z := mem_singleton.mp (hz ▸ mem_filter.mpr ⟨huE, rfl⟩)
      exact (mem_erase.mp hwE).1 (h1.trans h2.symm)
    have hcard_ins : #(insert w (E.erase u)) = r := by
      rw [card_insert_of_notMem hw_not_er, card_erase_of_mem huE, hcardE]
      exact Nat.sub_add_cancel hr
    refine ⟨hr, hcard_ins, fun i ↦ ?_⟩
    by_cases hii₀ : i = i₀
    · subst hii₀
      refine card_eq_one.mpr ⟨w, eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_insert_self w _, hwi₀⟩, fun z hz ↦ ?_⟩⟩
      rcases mem_filter.mp hz with ⟨hz_ins, hzi₀⟩
      rcases mem_insert.mp hz_ins with rfl | hz_er
      · rfl
      · obtain ⟨q, hq⟩ := card_eq_one.mp (hparts ⟨u.val % r, Nat.mod_lt u.val hr⟩)
        have h1 : z = q := mem_singleton.mp (hq ▸ mem_filter.mpr ⟨(mem_erase.mp hz_er).2, hzi₀⟩)
        have h2 : u = q := mem_singleton.mp (hq ▸ mem_filter.mpr ⟨huE, rfl⟩)
        exact absurd (h1.trans h2.symm) (mem_erase.mp hz_er).1
    · obtain ⟨z, hz⟩ := card_eq_one.mp (hparts i)
      have hz_mem := mem_filter.mp (hz.symm ▸ mem_singleton_self z)
      have hzu : z ≠ u := fun h ↦ hii₀ (Fin.ext (by simp [i₀, ← h, hz_mem.2]))
      refine card_eq_one.mpr ⟨z, eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzu, hz_mem.1⟩), hz_mem.2⟩,
         fun q hq ↦ ?_⟩⟩
      rcases mem_filter.mp hq with ⟨hq_ins, hqi⟩
      rcases mem_insert.mp hq_ins with rfl | hq_er
      · exact absurd (Fin.ext (hwi₀.symm.trans hqi)) (Ne.symm hii₀)
      · exact mem_singleton.mp (hz ▸ mem_filter.mpr ⟨(mem_erase.mp hq_er).2, hqi⟩)

/-- For `1 ≤ r`, every shadow `(r - 1)`-tuple of `completeRPartite r n` has codegree neighborhood
size at least `n / r`. -/
theorem div_le_card_coNeighborhood_completeRPartite {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    {e : Finset (Fin n)} (he : e ∈ (completeRPartite r n).shadow) :
    n / r ≤ #((completeRPartite r n).coNeighborhood e) := by
  obtain ⟨i₀, hi₀⟩ := coNeighborhood_completeRPartite_eq hr he
  rw [hi₀]
  exact card_div_le_mod_part hr n i₀

/-- For `1 ≤ r ≤ n`, `completeRPartite r n` has a shadow `(r - 1)`-tuple whose codegree
neighborhood has size `n / r`. -/
theorem exists_card_coNeighborhood_completeRPartite_eq {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : r ≤ n) :
    ∃ e ∈ (completeRPartite r n).shadow,
      #((completeRPartite r n).coNeighborhood e) = n / r := by
  let part (i : Fin r) : Finset (Fin n) := univ.filter fun v : Fin n ↦ v.val % r = i.val
  have hpart_le_last : #(part ⟨n % r, Nat.mod_lt n hr⟩) ≤ n / r := by
    refine (card_le_card_of_injOn (fun v : Fin n ↦ v.val / r) (fun v hv ↦ ?_)
      (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_)).trans_eq (card_range _)
    · simp only [part, mem_coe, mem_filter, mem_univ, true_and] at hv
      rw [mem_coe, mem_range]
      have hvn := v.isLt
      have hdiv := Nat.div_add_mod v.val r
      rw [hv] at hdiv
      have hdiv_n := Nat.div_add_mod n r
      by_contra hge
      rw [not_lt] at hge
      have hmul : r * (n / r) ≤ r * (v.val / r) := Nat.mul_le_mul_left r hge
      omega
    · have h1 : v₁.val % r = n % r := (mem_filter.mp (mem_coe.mp hv₁)).2
      have h2 : v₂.val % r = n % r := (mem_filter.mp (mem_coe.mp hv₂)).2
      have hd1 := Nat.div_add_mod v₁.val r
      have hd2 := Nat.div_add_mod v₂.val r
      dsimp at hEq
      rw [h1] at hd1
      rw [h2] at hd2
      rw [hEq] at hd1
      exact Fin.ext (hd1.symm.trans hd2)
  let mkEdge : Finset (Fin n) := univ.image fun i : Fin r ↦ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hmkEdge : mkEdge ∈ (completeRPartite r n).edges := by
    refine mem_edges_completeRPartite_iff.mpr ⟨hr, ?_, fun i ↦ ?_⟩
    · rw [card_image_of_injective (s := univ)
        (f := fun i : Fin r ↦ (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n))
        (fun i j h ↦ Fin.ext ((Fin.ext_iff (n := n)).mp h)), card_univ, Fintype.card_fin]
    · refine card_eq_one.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hn⟩,
        eq_singleton_iff_unique_mem.mpr ⟨?_, fun w hw ↦ ?_⟩⟩
      · simp [mkEdge, Nat.mod_eq_of_lt i.isLt]
      · simp only [mkEdge, mem_filter, mem_image, mem_univ, true_and] at hw
        rcases hw with ⟨⟨j, rfl⟩, hj⟩
        rw [Nat.mod_eq_of_lt j.isLt] at hj
        exact Fin.ext hj
  let i_last : Fin r := ⟨n % r, Nat.mod_lt n hr⟩
  let v_last : Fin n := ⟨i_last.val, lt_of_lt_of_le i_last.isLt hn⟩
  have hv_last : v_last ∈ mkEdge := mem_image_of_mem _ (mem_univ i_last)
  have he_min_sh : mkEdge.erase v_last ∈ (completeRPartite r n).shadow :=
    erase_mem_shadow hmkEdge hv_last
  obtain ⟨j₀, hj₀⟩ := coNeighborhood_completeRPartite_eq hr he_min_sh
  have hj₀_eq : j₀ = i_last := by
    by_contra hne
    have hv_mem : (⟨j₀.val, lt_of_lt_of_le j₀.isLt hn⟩ : Fin n) ∈ mkEdge.erase v_last :=
      mem_erase.mpr ⟨fun h ↦ hne (Fin.ext (by simpa [v_last] using Fin.ext_iff.mp h)),
        mem_image_of_mem _ (mem_univ j₀)⟩
    have hcon : (⟨j₀.val, lt_of_lt_of_le j₀.isLt hn⟩ : Fin n) ∈
        (completeRPartite r n).coNeighborhood (mkEdge.erase v_last) := by
      rw [hj₀]
      simp [Nat.mod_eq_of_lt j₀.isLt]
    exact notMem_coNeighborhood_of_card hr (card_eq_of_mem_shadow he_min_sh) hcon hv_mem
  refine ⟨mkEdge.erase v_last, he_min_sh, le_antisymm ?_
    (div_le_card_coNeighborhood_completeRPartite hr n he_min_sh)⟩
  rw [hj₀, hj₀_eq]
  exact hpart_le_last

end RPartite

end TauCeti.UniformHypergraph
