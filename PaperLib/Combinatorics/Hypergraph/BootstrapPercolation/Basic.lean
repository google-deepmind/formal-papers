module

public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Hypergraph Bootstrap Percolation: Core Process, Weak Saturation, and Graph Bridge

This module formalizes the `H`-bootstrap percolation process (weak saturation dynamics) on finite
`r`-uniform hypergraphs (`TauCeti.UniformHypergraph r V`):

1. **Single-edge erasure and subhypergraph copy sets**: `eraseEdge` (free of `[DecidableEq]`
   binders), `copies`, monotonicity, embedding-freeness characterization, and clique-copy
   characterization for `complete r (Fin k)` (`mem_copies_complete_iff`).
2. **Single-step and iterated bootstrap operators**: `bootstrapStep`, `bootstrapIter`,
   `IsBootstrapStable`, copy-increase characterizations
   (`mem_bootstrapStep_edges_iff_copies_ssubset`, `mem_bootstrapStep_edges_iff_card_copies_lt`),
   clique target characterizations (`mem_bootstrapStep_complete_iff`,
   `mem_bootstrapStep_complete_succ_iff`), and `Iso` transport and right-congruence in `H`.
3. **Running time, closure, percolation, and weak saturation**: `bootstrapTime` bounded by
   `(Fintype.card V).choose r`, `bootstrapClosure` as the least `H`-bootstrap stable
   superhypergraph, `Percolates`, `IsWeaklySaturated`, and equivalence with sequential
   weak-saturation edge orderings (`isWeaklySaturated_iff_exists_ordering`).
4. **Extremal running time, isolated-vertex invariance, and `r = 2` graph bridge**:
   `maxBootstrapTime` (`M_H(n)`), asymptotic `O(n^r)` bound (`isBigO_maxBootstrapTime_pow`),
   isolated-vertex invariance (`bootstrapStep_disjSum_empty`, `bootstrapIter_disjSum_empty`,
   `bootstrapTime_disjSum_empty`) and monotonicity (`maxBootstrapTime_mono_of_forall_two_le_degree`,
   `maxBootstrapTime_complete_mono`), and exact agreement with `SimpleGraph` bootstrap percolation
   under `SimpleGraph.toUniformHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.eraseEdge`, `eraseEdge_def`, `mem_eraseEdge_edges_iff`,
  `edges_eraseEdge_subset`, `card_edges_eraseEdge_of_mem`, `eraseEdge_of_notMem`
- `TauCeti.UniformHypergraph.copies`, `copies_def`, `mem_copies_iff`, `copies_mono`,
  `copies_eq_empty_iff_not_embeds`, `mem_copies_complete_iff`
- `TauCeti.UniformHypergraph.bootstrapStep`, `bootstrapStep_def`, `mem_bootstrapStep_edges_iff`,
  `mem_bootstrapStep_edges_iff_exists_mapEmb`, `mem_bootstrapStep_edges_iff_copies_ssubset`,
  `mem_bootstrapStep_edges_iff_card_copies_lt`, `mem_bootstrapStep_complete_iff`,
  `mem_bootstrapStep_complete_succ_iff`
- `TauCeti.UniformHypergraph.bootstrapIter`, `IsBootstrapStable`, `Iso.bootstrapStep`,
  `Iso.bootstrapIter`, `bootstrapStep_congr_right`, `bootstrapIter_congr_right`
- `TauCeti.UniformHypergraph.bootstrapTime`, `bootstrapClosure`, `Percolates`,
  `IsWeaklySaturated`, `isWeaklySaturated_iff_exists_ordering`
- `TauCeti.UniformHypergraph.maxBootstrapTime`, `isBigO_maxBootstrapTime_pow`,
  `bootstrapStep_disjSum_empty`, `bootstrapIter_disjSum_empty`, `bootstrapTime_disjSum_empty`,
  `maxBootstrapTime_mono_of_forall_two_le_degree`, `maxBootstrapTime_complete_mono`
- `SimpleGraph.toUniformHypergraph_bootstrapStep`,
  `SimpleGraph.toUniformHypergraph_bootstrapIter`,
  `SimpleGraph.bootstrapTime_toUniformHypergraph`,
  `SimpleGraph.maxBootstrapTime_toUniformHypergraph`

## References

* Alberto Espuny Díaz, Barnabás Janzer, Gal Kronenberg, Joanna Lada, *Long running times for
  hypergraph bootstrap percolation*, arXiv:2209.02015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Single-Edge Erasure and Subhypergraph Copy Sets -/

section EraseAndCopies

variable {r : ℕ} {V W : Type*}

/-- Erase a single hyperedge `e` from an `r`-uniform hypergraph `G` without requiring a
`[DecidableEq V]` binder. -/
noncomputable def eraseEdge (G : UniformHypergraph r V) (e : Finset V) : UniformHypergraph r V := by
  classical
  exact ⟨G.edges.erase e, fun f hf ↦ G.edge_card f (mem_of_mem_erase hf)⟩

/-- Definitional expansion of `eraseEdge`. -/
lemma eraseEdge_def (G : UniformHypergraph r V) (e : Finset V) :
    G.eraseEdge e = by
      classical
      exact ⟨G.edges.erase e, fun f hf ↦ G.edge_card f (mem_of_mem_erase hf)⟩ := rfl

/-- Membership characterization of `(G.eraseEdge e).edges`. -/
@[simp, grind =] theorem mem_eraseEdge_edges_iff {G : UniformHypergraph r V} {e f : Finset V} :
    f ∈ (G.eraseEdge e).edges ↔ f ≠ e ∧ f ∈ G.edges := by
  classical
  change f ∈ G.edges.erase e ↔ f ≠ e ∧ f ∈ G.edges
  exact mem_erase

/-- The hyperedges of `G.eraseEdge e` form a subset of `G.edges`. -/
theorem edges_eraseEdge_subset (G : UniformHypergraph r V) (e : Finset V) :
    (G.eraseEdge e).edges ⊆ G.edges :=
  fun _ hf ↦ (mem_eraseEdge_edges_iff.mp hf).2

/-- Erasing an edge `e ∈ G.edges` decreases the edge count by `1`, stated in addition form
`#(G.eraseEdge e).edges + 1 = #G.edges`. -/
theorem card_edges_eraseEdge_of_mem {G : UniformHypergraph r V} {e : Finset V}
    (he : e ∈ G.edges) : #(G.eraseEdge e).edges + 1 = #G.edges := by
  classical
  have hEq : (G.eraseEdge e).edges = G.edges.erase e := rfl
  rw [hEq, card_erase_add_one he]

/-- Erasing a finset `e ∉ G.edges` leaves `G` unchanged. -/
theorem eraseEdge_of_notMem {G : UniformHypergraph r V} {e : Finset V} (he : e ∉ G.edges) :
    G.eraseEdge e = G := by
  ext f
  rw [mem_eraseEdge_edges_iff]
  exact ⟨fun h ↦ h.2, fun hf ↦ ⟨fun hEq ↦ he (hEq ▸ hf), hf⟩⟩

/-- The finite set of spanning subhypergraphs of `G` isomorphic via a vertex embedding `W ↪ V` to
`H`. -/
noncomputable def copies (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    Finset (UniformHypergraph r V) := by
  classical
  exact (G.edges.powerset.attach.map
    ⟨fun s ↦ ⟨s.val, fun e he ↦ G.edge_card e (mem_powerset.mp s.property he)⟩,
     fun s₁ s₂ h ↦ Subtype.ext (congrArg UniformHypergraph.edges h)⟩).filter
    fun H' ↦ ∃ φ : W ↪ V, H' = H.map φ

/-- Definitional expansion of `copies`. -/
lemma copies_def (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.copies H = by
      classical
      exact (G.edges.powerset.attach.map
        ⟨fun s ↦ ⟨s.val, fun e he ↦ G.edge_card e (mem_powerset.mp s.property he)⟩,
         fun s₁ s₂ h ↦ Subtype.ext (congrArg UniformHypergraph.edges h)⟩).filter
        fun H' ↦ ∃ φ : W ↪ V, H' = H.map φ := rfl

/-- Membership characterization of `G.copies H`. -/
@[simp, grind =] theorem mem_copies_iff {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {H' : UniformHypergraph r V} :
    H' ∈ G.copies H ↔ H'.edges ⊆ G.edges ∧ ∃ φ : W ↪ V, H' = H.map φ := by
  classical
  rw [copies_def, mem_filter, mem_map]
  refine ⟨fun ⟨⟨⟨s, hs⟩, _, hEq⟩, hex⟩ ↦ ⟨by rw [← hEq]; exact mem_powerset.mp hs, hex⟩, ?_⟩
  rintro ⟨hsub, hex⟩
  exact ⟨⟨⟨H'.edges, mem_powerset.mpr hsub⟩, mem_attach _ _, UniformHypergraph.ext rfl⟩, hex⟩

/-- Monotonicity of `copies` with respect to hyperedge inclusion in the host hypergraph. -/
theorem copies_mono {G₁ G₂ : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h : G₁.edges ⊆ G₂.edges) : G₁.copies H ⊆ G₂.copies H :=
  fun _ hH' ↦ mem_copies_iff.mpr
    ⟨(mem_copies_iff.mp hH').1.trans h, (mem_copies_iff.mp hH').2⟩

/-- With `[DecidableEq V]`, `G.copies H = ∅` iff `H` does not embed into `G`. -/
theorem copies_eq_empty_iff_not_embeds [DecidableEq V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} : G.copies H = ∅ ↔ ¬ H.Embeds G := by
  rw [eq_empty_iff_forall_notMem, embeds_iff]
  push Not
  refine ⟨fun hall f hf ↦ ?_, fun hall H' hH' ↦ ?_⟩
  · rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    let φ : W ↪ V := ⟨f, hfinj⟩
    refine hall (H.map φ) (mem_copies_iff.mpr ⟨fun e he ↦ ?_, φ, rfl⟩)
    rcases mem_map_edges.mp he with ⟨a, ha, rfl⟩
    rw [map_eq_image]
    exact hfhom.image_mem ha
  · rcases mem_copies_iff.mp hH' with ⟨hsub, φ, rfl⟩
    refine hall φ (isEmbed_iff.mpr ⟨φ.injective, isHom_iff.mpr fun a ha ↦ ?_⟩)
    rw [← map_eq_image]
    exact hsub (map_mem_map_edges.mpr ha)

private lemma edges_map_complete_fin {k : ℕ} (φ : Fin k ↪ V) :
    ((complete r (Fin k)).map φ).edges = ((univ : Finset (Fin k)).map φ).powersetCard r := by
  ext e
  simp only [mem_map_edges, mem_powersetCard]
  refine ⟨?_, fun ⟨hsub, hcard⟩ ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨map_subset_map.mpr (subset_univ a), by simpa using ha⟩
  · classical
    let a : Finset (Fin k) := univ.filter fun x ↦ φ x ∈ e
    have hmap : a.map φ = e := by
      ext y; simp only [a, mem_map, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
      rcases mem_map.mp (hsub hy) with ⟨x, _, rfl⟩
      exact ⟨x, hy, rfl⟩
    exact ⟨a, by simpa [← hmap] using hcard, hmap⟩

private lemma exists_emb_fin_of_card {k : ℕ} {S : Finset V} (hS : #S = k) :
    ∃ φ : Fin k ↪ V, (univ : Finset (Fin k)).map φ = S := by
  classical
  let ev : Fin k ≃ {x : V // x ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let φ : Fin k ↪ V := ev.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨φ, ?_⟩
  ext x
  simp only [φ, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ev i).property, fun hx ↦ ⟨ev.symm ⟨x, hx⟩, by simp⟩⟩

/-- Clique characterization of `G.copies (complete r (Fin k))`: when `1 ≤ r` and `r ≤ k`, a
subhypergraph `H'` belongs to `G.copies (complete r (Fin k))` iff `H'.edges = S.powersetCard r` for
some `k`-element vertex subset `S ∈ univ.powersetCard k` satisfying `S.powersetCard r ⊆ G.edges`
(and `S` is uniquely determined by `H'` because `1 ≤ r ≤ k`). -/
theorem mem_copies_complete_iff [Fintype V] {G : UniformHypergraph r V}
    {H' : UniformHypergraph r V} {k : ℕ} :
    H' ∈ G.copies (complete r (Fin k)) ↔
      ∃ S ∈ (univ : Finset V).powersetCard k,
        S.powersetCard r ⊆ G.edges ∧ H'.edges = S.powersetCard r := by
  rw [mem_copies_iff]
  constructor
  · rintro ⟨hsub, φ, rfl⟩
    refine ⟨(univ : Finset (Fin k)).map φ, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩, ?_,
      edges_map_complete_fin φ⟩
    rwa [← edges_map_complete_fin φ]
  · rintro ⟨S, hS, hSsub, hH'⟩
    obtain ⟨φ, hφ⟩ := exists_emb_fin_of_card (mem_powersetCard.mp hS).2
    refine ⟨hH' ▸ hSsub, φ, UniformHypergraph.ext ?_⟩
    rw [hH', ← hφ, ← edges_map_complete_fin φ]

/-! ### 2. Single-Step and Iterated Bootstrap Operators -/

/-- One step of `H`-bootstrap percolation on a finite `r`-uniform hypergraph `G`: an `r`-element
vertex subset `e` is present in `G.bootstrapStep H` iff `e ∈ G.edges` or `e` completes a copy of
`H` whose remaining hyperedges all lie in `G.edges`. -/
noncomputable def bootstrapStep [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : UniformHypergraph r V := by
  classical
  exact ⟨(univ : Finset V).powersetCard r |>.filter fun e ↦
    e ∈ G.edges ∨ ∃ a ∈ H.edges, ∃ φ : W ↪ V,
      a.map φ = e ∧ ∀ b ∈ H.edges, b ≠ a → b.map φ ∈ G.edges,
    fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

/-- Definitional expansion of `bootstrapStep`. -/
lemma bootstrapStep_def [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.bootstrapStep H = by
      classical
      exact ⟨(univ : Finset V).powersetCard r |>.filter fun e ↦
        e ∈ G.edges ∨ ∃ a ∈ H.edges, ∃ φ : W ↪ V,
          a.map φ = e ∧ ∀ b ∈ H.edges, b ≠ a → b.map φ ∈ G.edges,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := rfl

/-- Membership characterization of `(G.bootstrapStep H).edges`. -/
@[simp, grind =] theorem mem_bootstrapStep_edges_iff [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {e : Finset V} :
    e ∈ (G.bootstrapStep H).edges ↔
      e ∈ G.edges ∨ ∃ a ∈ H.edges, ∃ φ : W ↪ V,
        a.map φ = e ∧ ∀ b ∈ H.edges, b ≠ a → b.map φ ∈ G.edges := by
  classical
  change e ∈ ((univ : Finset V).powersetCard r).filter _ ↔ _
  rw [mem_filter, mem_powersetCard]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨subset_univ e, ?_⟩, h⟩⟩
  rcases h with heG | ⟨a, ha, φ, rfl, _⟩
  · exact G.edge_card e heG
  · simpa using H.edge_card a ha

/-- Every hyperedge of `G` remains a hyperedge of `G.bootstrapStep H`. -/
theorem edges_subset_bootstrapStep [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : G.edges ⊆ (G.bootstrapStep H).edges :=
  fun _ he ↦ mem_bootstrapStep_edges_iff.mpr (.inl he)

/-- Monotonicity of `bootstrapStep` with respect to hyperedge inclusion in the host hypergraph. -/
theorem bootstrapStep_mono [Fintype V] {G₁ G₂ : UniformHypergraph r V}
    {H : UniformHypergraph r W} (h : G₁.edges ⊆ G₂.edges) :
    (G₁.bootstrapStep H).edges ⊆ (G₂.bootstrapStep H).edges := by
  intro e he
  rcases mem_bootstrapStep_edges_iff.mp he with he₁ | ⟨a, ha, φ, rfl, hφ⟩
  · exact mem_bootstrapStep_edges_iff.mpr (.inl (h he₁))
  · exact mem_bootstrapStep_edges_iff.mpr
      (.inr ⟨a, ha, φ, rfl, fun b hb hba ↦ h (hφ b hb hba)⟩)

/-- The complete `r`-uniform hypergraph is fixed by `bootstrapStep`. -/
@[simp] theorem bootstrapStep_complete_left [Fintype V] (H : UniformHypergraph r W) :
    (complete r V).bootstrapStep H = complete r V := by
  refine UniformHypergraph.ext (Subset.antisymm (fun e he ↦ ?_)
    (edges_subset_bootstrapStep (complete r V) H))
  exact mem_edges_complete.mpr ((complete r V |>.bootstrapStep H).edge_card e he)

/-- An edgeless target hypergraph `empty r W` adds no hyperedges in `bootstrapStep`. -/
@[simp] theorem bootstrapStep_empty_right [Fintype V] (G : UniformHypergraph r V) :
    G.bootstrapStep (empty r W) = G := by
  ext e; simp

/-- Pushforward characterization of `bootstrapStep`: `e ∈ (G.bootstrapStep H).edges` iff
`e ∈ G.edges` or there exists `φ : W ↪ V` with `e ∈ (H.map φ).edges` and
`((H.map φ).eraseEdge e).edges ⊆ G.edges`. -/
theorem mem_bootstrapStep_edges_iff_exists_mapEmb [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {e : Finset V} :
    e ∈ (G.bootstrapStep H).edges ↔
      e ∈ G.edges ∨ ∃ φ : W ↪ V,
        e ∈ (H.map φ).edges ∧ ((H.map φ).eraseEdge e).edges ⊆ G.edges := by
  rw [mem_bootstrapStep_edges_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, ha, φ, rfl, hφ⟩
    refine ⟨φ, map_mem_map_edges.mpr ha, fun f hf ↦ ?_⟩
    rcases mem_eraseEdge_edges_iff.mp hf with ⟨hne, hfmap⟩
    rcases mem_map_edges.mp hfmap with ⟨b, hb, rfl⟩
    exact hφ b hb fun hba ↦ hne (congrArg (Finset.map φ) hba)
  · rintro ⟨φ, hemap, hsub⟩
    rcases mem_map_edges.mp hemap with ⟨a, ha, rfl⟩
    refine ⟨a, ha, φ, rfl, fun b hb hba ↦ hsub (mem_eraseEdge_edges_iff.mpr ⟨?_, ?_⟩)⟩
    · exact fun hEq ↦ hba ((Finset.mapEmbedding φ).injective hEq)
    · exact map_mem_map_edges.mpr hb

/-- Strict copy-set inclusion characterization of `bootstrapStep` for an `r`-element subset
`e ∉ G.edges`. -/
theorem mem_bootstrapStep_edges_iff_copies_ssubset [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {e : Finset V} (her : #e = r) (he : e ∉ G.edges) :
    e ∈ (G.bootstrapStep H).edges ↔
      G.copies H ⊂ ((by classical exact G.insertEdge e her : UniformHypergraph r V)).copies H := by
  classical
  let G' : UniformHypergraph r V := G.insertEdge e her
  have hsubG : G.edges ⊆ G'.edges := G.edges_subset_insertEdge e her
  have hsubC : G.copies H ⊆ G'.copies H := copies_mono hsubG
  rw [mem_bootstrapStep_edges_iff_exists_mapEmb, ssubset_iff_of_subset hsubC]
  constructor
  · rintro (heG | ⟨φ, hemap, hsub⟩)
    · exact absurd heG he
    · refine ⟨H.map φ, mem_copies_iff.mpr ⟨fun f hf ↦ ?_, φ, rfl⟩, fun hmem ↦ ?_⟩
      · by_cases hfe : f = e
        · exact hfe ▸ mem_insertEdge_edges_iff.mpr (.inl rfl)
        · exact mem_insertEdge_edges_iff.mpr
            (.inr (hsub (mem_eraseEdge_edges_iff.mpr ⟨hfe, hf⟩)))
      · exact he ((mem_copies_iff.mp hmem).1 hemap)
  · rintro ⟨H', hH'G', hH'not⟩
    rcases mem_copies_iff.mp hH'G' with ⟨hH'sub, φ, rfl⟩
    refine .inr ⟨φ, ?_, fun f hf ↦ ?_⟩
    · by_contra henot
      refine hH'not (mem_copies_iff.mpr ⟨fun f hf ↦ ?_, φ, rfl⟩)
      rcases mem_insertEdge_edges_iff.mp (hH'sub hf) with rfl | hfG
      · exact absurd hf henot
      · exact hfG
    · rcases mem_eraseEdge_edges_iff.mp hf with ⟨hfe, hfmap⟩
      rcases mem_insertEdge_edges_iff.mp (hH'sub hfmap) with rfl | hfG
      · exact absurd rfl hfe
      · exact hfG

/-- Strict copy-count increase characterization of `bootstrapStep` for an `r`-element subset
`e ∉ G.edges`. -/
theorem mem_bootstrapStep_edges_iff_card_copies_lt [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {e : Finset V} (her : #e = r) (he : e ∉ G.edges) :
    e ∈ (G.bootstrapStep H).edges ↔
      #(G.copies H) <
        #(((by classical exact G.insertEdge e her : UniformHypergraph r V)).copies H) := by
  classical
  have hsubC : G.copies H ⊆ (G.insertEdge e her).copies H :=
    copies_mono (G.edges_subset_insertEdge e her)
  rw [mem_bootstrapStep_edges_iff_copies_ssubset her he]
  exact ⟨card_lt_card, fun hlt ↦ Finset.ssubset_iff_subset_ne.mpr
    ⟨hsubC, fun hEq ↦ Nat.lt_irrefl _ (hEq ▸ hlt)⟩⟩

/-- Clique target characterization of `bootstrapStep` for `complete r (Fin k)`. -/
theorem mem_bootstrapStep_complete_iff [Fintype V] {G : UniformHypergraph r V} {e : Finset V}
    {k : ℕ} :
    e ∈ (G.bootstrapStep (complete r (Fin k))).edges ↔
      e ∈ G.edges ∨ (#e = r ∧ ∃ S ∈ (univ : Finset V).powersetCard k,
        e ⊆ S ∧ ∀ f ∈ S.powersetCard r, f ≠ e → f ∈ G.edges) := by
  rw [mem_bootstrapStep_edges_iff_exists_mapEmb]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨φ, hemap, hsub⟩
    rw [edges_map_complete_fin] at hemap
    rcases mem_powersetCard.mp hemap with ⟨heS, her⟩
    refine ⟨her, (univ : Finset (Fin k)).map φ, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩,
      heS, fun f hf hfe ↦ hsub (mem_eraseEdge_edges_iff.mpr ⟨hfe, ?_⟩)⟩
    rwa [edges_map_complete_fin]
  · rintro ⟨her, S, hS, heS, hall⟩
    obtain ⟨φ, hφ⟩ := exists_emb_fin_of_card (mem_powersetCard.mp hS).2
    refine ⟨φ, ?_, fun f hf ↦ ?_⟩
    · rw [edges_map_complete_fin, hφ]
      exact mem_powersetCard.mpr ⟨heS, her⟩
    · rcases mem_eraseEdge_edges_iff.mp hf with ⟨hfe, hfmap⟩
      rw [edges_map_complete_fin, hφ] at hfmap
      exact hall f hfmap hfe

/-- Co-dimension-one clique target characterization of `bootstrapStep` for
`complete r (Fin (r + 1))`. -/
theorem mem_bootstrapStep_complete_succ_iff [Fintype V] {G : UniformHypergraph r V}
    {e : Finset V} :
    e ∈ (G.bootstrapStep (complete r (Fin (r + 1)))).edges ↔
      e ∈ G.edges ∨ (#e = r ∧ ∃ x ∉ e,
        ∀ f ∈ (by classical exact insert x e : Finset V).powersetCard r,
          f ≠ e → f ∈ G.edges) := by
  classical
  rw [mem_bootstrapStep_complete_iff]
  refine or_congr_right (and_congr_right fun her ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, hS, heS, hall⟩
    have hcardS : #S = r + 1 := (mem_powersetCard.mp hS).2
    have hsdiff : #(S \ e) = 1 := by
      rw [card_sdiff_of_subset heS, hcardS, her, Nat.add_sub_cancel_left]
    obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff
    have hxS : x ∈ S ∧ x ∉ e := mem_sdiff.mp (hx ▸ mem_singleton_self x)
    have hins : insert x e = S := by
      have : S \ e ∪ e = S := sdiff_union_of_subset heS
      simpa [hx] using this
    exact ⟨x, hxS.2, hins.symm ▸ hall⟩
  · rintro ⟨x, hxe, hall⟩
    refine ⟨insert x e, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_insert x e, hall⟩
    rw [card_insert_of_notMem hxe, her]

end EraseAndCopies

section BootstrapIterAndTransport

variable {r : ℕ} {V W V' W' : Type*}

/-- The `t`-th iterate of the `H`-bootstrap percolation process starting from `G`. -/
noncomputable def bootstrapIter [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : ℕ → UniformHypergraph r V
  | 0 => G
  | t + 1 => (G.bootstrapIter H t).bootstrapStep H

/-- At time `0`, `bootstrapIter` returns the initial hypergraph `G`. -/
@[simp] theorem bootstrapIter_zero [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : G.bootstrapIter H 0 = G := rfl

/-- At time `t + 1`, `bootstrapIter` applies one `bootstrapStep` to the iterate at time `t`. -/
@[simp] theorem bootstrapIter_succ [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) (t : ℕ) :
    G.bootstrapIter H (t + 1) = (G.bootstrapIter H t).bootstrapStep H := rfl

/-- Additivity of `bootstrapIter` in the step count. -/
theorem bootstrapIter_add [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W)
    (s t : ℕ) : G.bootstrapIter H (s + t) = (G.bootstrapIter H s).bootstrapIter H t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, bootstrapIter_succ, ih]; rfl

/-- The initial hypergraph `G` has its hyperedges contained in every iterate `G.bootstrapIter H t`.
-/
theorem edges_subset_bootstrapIter [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) (t : ℕ) : G.edges ⊆ (G.bootstrapIter H t).edges := by
  induction t with
  | zero => exact Subset.rfl
  | succ t ih => exact ih.trans (edges_subset_bootstrapStep _ _)

/-- Monotonicity of `bootstrapIter` in the step count. -/
theorem bootstrapIter_mono_nat [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) {s t : ℕ} (hst : s ≤ t) :
    (G.bootstrapIter H s).edges ⊆ (G.bootstrapIter H t).edges := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [bootstrapIter_add]
  exact edges_subset_bootstrapIter _ _ _

/-- Monotonicity of `bootstrapIter` with respect to hyperedge inclusion in the starting hypergraph.
-/
theorem bootstrapIter_mono_left [Fintype V] {G₁ G₂ : UniformHypergraph r V}
    {H : UniformHypergraph r W} (h : G₁.edges ⊆ G₂.edges) (t : ℕ) :
    (G₁.bootstrapIter H t).edges ⊆ (G₂.bootstrapIter H t).edges := by
  induction t with
  | zero => exact h
  | succ t ih => exact bootstrapStep_mono ih

/-- Iterating on `complete r V` preserves `complete r V`. -/
@[simp] theorem bootstrapIter_complete_left [Fintype V] (H : UniformHypergraph r W) (t : ℕ) :
    (complete r V).bootstrapIter H t = complete r V := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Iterating with an edgeless target `empty r W` preserves `G`. -/
@[simp] theorem bootstrapIter_empty_right [Fintype V] (G : UniformHypergraph r V) (t : ℕ) :
    G.bootstrapIter (empty r W) t = G := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- An `r`-uniform hypergraph `G` is `H`-bootstrap stable if `G.bootstrapStep H = G`. -/
def IsBootstrapStable [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : Prop :=
  G.bootstrapStep H = G

/-- Definitional expansion of `IsBootstrapStable`. -/
lemma isBootstrapStable_def [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.IsBootstrapStable H = (G.bootstrapStep H = G) := rfl

/-- Logical characterization of `IsBootstrapStable`. -/
@[simp, grind =] theorem isBootstrapStable_iff [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} : G.IsBootstrapStable H ↔ G.bootstrapStep H = G := Iff.rfl

/-- Every iterate of an `H`-bootstrap stable hypergraph equals the hypergraph itself. -/
theorem IsBootstrapStable.bootstrapIter_eq [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} (h : G.IsBootstrapStable H) (t : ℕ) :
    G.bootstrapIter H t = G := by
  induction t with
  | zero => rfl
  | succ t ih => rw [bootstrapIter_succ, ih, h]

private lemma map_map_equiv_symm {α β : Type*} (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext x
  simp only [mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ (e.symm_apply_apply a).symm.trans hx ▸ ha,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

/-- A hypergraph isomorphism `Φ : G₁.Iso G₂` induces an isomorphism between single-step
`H`-bootstrap completions. -/
noncomputable def Iso.bootstrapStep [Fintype V] [Fintype V'] {G₁ : UniformHypergraph r V}
    {G₂ : UniformHypergraph r V'} (Φ : G₁.Iso G₂) (H : UniformHypergraph r W) :
    (G₁.bootstrapStep H).Iso (G₂.bootstrapStep H) where
  toEquiv := Φ.toEquiv
  mem_edges_iff e _ := by
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · rcases mem_bootstrapStep_edges_iff.mp he with he₁ | ⟨a, ha, φ, rfl, hφ⟩
      · exact mem_bootstrapStep_edges_iff.mpr (.inl (Φ.map_mem_edges_iff.mpr he₁))
      · refine mem_bootstrapStep_edges_iff.mpr
          (.inr ⟨a, ha, φ.trans Φ.toEquiv.toEmbedding, by rw [Finset.map_map], fun b hb hba ↦ ?_⟩)
        rw [← Finset.map_map]
        exact Φ.map_mem_edges_iff.mpr (hφ b hb hba)
    · have h' : (e.map Φ.toEquiv.toEmbedding).map Φ.symm.toEquiv.toEmbedding ∈
          (G₁.bootstrapStep H).edges := by
        rcases mem_bootstrapStep_edges_iff.mp he with he₂ | ⟨a, ha, φ, hEq, hφ⟩
        · exact mem_bootstrapStep_edges_iff.mpr (.inl (Φ.symm.map_mem_edges_iff.mpr he₂))
        · rw [← hEq]
          refine mem_bootstrapStep_edges_iff.mpr
            (.inr ⟨a, ha, φ.trans Φ.symm.toEquiv.toEmbedding, by rw [Finset.map_map],
              fun b hb hba ↦ ?_⟩)
          rw [← Finset.map_map]
          exact Φ.symm.map_mem_edges_iff.mpr (hφ b hb hba)
      rw [Iso.symm_toEquiv, map_map_equiv_symm] at h'
      exact h'

/-- Underlying equivalence of `Iso.bootstrapStep`. -/
@[simp] lemma Iso.bootstrapStep_toEquiv [Fintype V] [Fintype V'] {G₁ : UniformHypergraph r V}
    {G₂ : UniformHypergraph r V'} (Φ : G₁.Iso G₂) (H : UniformHypergraph r W) :
    (Φ.bootstrapStep H).toEquiv = Φ.toEquiv := rfl

/-- A hypergraph isomorphism `Φ : G₁.Iso G₂` lifts to every iterate `bootstrapIter`. -/
noncomputable def Iso.bootstrapIter [Fintype V] [Fintype V'] {G₁ : UniformHypergraph r V}
    {G₂ : UniformHypergraph r V'} (Φ : G₁.Iso G₂) (H : UniformHypergraph r W) :
    ∀ t : ℕ, (G₁.bootstrapIter H t).Iso (G₂.bootstrapIter H t)
  | 0 => Φ
  | t + 1 => (Φ.bootstrapIter H t).bootstrapStep H

/-- Underlying equivalence of `Iso.bootstrapIter`. -/
@[simp] lemma Iso.bootstrapIter_toEquiv [Fintype V] [Fintype V'] {G₁ : UniformHypergraph r V}
    {G₂ : UniformHypergraph r V'} (Φ : G₁.Iso G₂) (H : UniformHypergraph r W) (t : ℕ) :
    (Φ.bootstrapIter H t).toEquiv = Φ.toEquiv := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private lemma bootstrapStep_subset_of_iso [Fintype V] {G : UniformHypergraph r V}
    {H₁ : UniformHypergraph r W} {H₂ : UniformHypergraph r W'} (Ψ : H₁.Iso H₂) :
    (G.bootstrapStep H₁).edges ⊆ (G.bootstrapStep H₂).edges := by
  intro e he
  rcases mem_bootstrapStep_edges_iff.mp he with heG | ⟨a, ha, φ, rfl, hφ⟩
  · exact mem_bootstrapStep_edges_iff.mpr (.inl heG)
  · refine mem_bootstrapStep_edges_iff.mpr (.inr
      ⟨a.map Ψ.toEquiv.toEmbedding, Ψ.map_mem_edges_iff.mpr ha,
       Ψ.symm.toEquiv.toEmbedding.trans φ, ?_, fun b hb hba ↦ ?_⟩)
    · rw [← Finset.map_map, Iso.symm_toEquiv, map_map_equiv_symm]
    · rw [← Finset.map_map]
      refine hφ (b.map Ψ.symm.toEquiv.toEmbedding) (Ψ.symm.map_mem_edges_iff.mpr hb)
        fun hEq ↦ hba ?_
      rw [← hEq, Iso.symm_toEquiv]
      exact (map_map_equiv_symm Ψ.toEquiv.symm b).symm

/-- Isomorphic target hypergraphs `H₁.Iso H₂` induce identical single-step bootstrap operators. -/
theorem bootstrapStep_congr_right [Fintype V] (G : UniformHypergraph r V)
    {H₁ : UniformHypergraph r W} {H₂ : UniformHypergraph r W'} (Ψ : H₁.Iso H₂) :
    G.bootstrapStep H₁ = G.bootstrapStep H₂ :=
  UniformHypergraph.ext (Subset.antisymm (bootstrapStep_subset_of_iso Ψ)
    (bootstrapStep_subset_of_iso Ψ.symm))

/-- Isomorphic target hypergraphs `H₁.Iso H₂` induce identical iterated bootstrap processes. -/
theorem bootstrapIter_congr_right [Fintype V] (G : UniformHypergraph r V)
    {H₁ : UniformHypergraph r W} {H₂ : UniformHypergraph r W'} (Ψ : H₁.Iso H₂) (t : ℕ) :
    G.bootstrapIter H₁ t = G.bootstrapIter H₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, bootstrapStep_congr_right _ Ψ]

end BootstrapIterAndTransport

/-! ### 3. Running Time, Closure, Percolation, and Weak Saturation -/

section BootstrapTimeAndWeakSaturation

variable {r : ℕ} {V W V' W' : Type*}

/-- On a finite vertex type `V`, the `H`-bootstrap process stabilizes within
`(Fintype.card V).choose r` steps. -/
theorem exists_bootstrapIter_eq_succ_le_choose [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) :
    ∃ t ≤ (Fintype.card V).choose r, G.bootstrapIter H t = G.bootstrapIter H (t + 1) := by
  classical
  by_contra! hne
  have hcard : ∀ t ≤ (Fintype.card V).choose r + 1, t ≤ #(G.bootstrapIter H t).edges := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hssub : (G.bootstrapIter H t).edges ⊂ (G.bootstrapIter H (t + 1)).edges :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨edges_subset_bootstrapStep _ _, fun hEq ↦
            hne t (Nat.lt_succ_iff.mp ht) (UniformHypergraph.ext hEq)⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le ht)) (card_lt_card hssub))
  have h1 := hcard ((Fintype.card V).choose r + 1) le_rfl
  have h2 := (G.bootstrapIter H ((Fintype.card V).choose r + 1)).card_edges_le
  omega

/-- On a finite vertex type `V`, the `H`-bootstrap process stabilizes at some step `t`. -/
theorem exists_bootstrapIter_eq_succ [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) :
    ∃ t : ℕ, G.bootstrapIter H t = G.bootstrapIter H (t + 1) :=
  let ⟨t, _, ht⟩ := G.exists_bootstrapIter_eq_succ_le_choose H; ⟨t, ht⟩

/-- The running time `G.bootstrapTime H`: the smallest step `t` satisfying
`G.bootstrapIter H t = G.bootstrapIter H (t + 1)`. -/
noncomputable def bootstrapTime [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : ℕ := by
  classical
  exact Nat.find (G.exists_bootstrapIter_eq_succ H)

/-- Definitional expansion of `bootstrapTime`. -/
lemma bootstrapTime_def [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.bootstrapTime H = by
      classical
      exact Nat.find (G.exists_bootstrapIter_eq_succ H) := rfl

private lemma bootstrapIter_bootstrapTime_add_one [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) :
    G.bootstrapIter H (G.bootstrapTime H + 1) = G.bootstrapIter H (G.bootstrapTime H) := by
  classical
  rw [bootstrapTime_def]
  exact (Nat.find_spec (G.exists_bootstrapIter_eq_succ H)).symm

private lemma bootstrapIter_eq_of_bootstrapTime_le [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {t : ℕ} (ht : G.bootstrapTime H ≤ t) :
    G.bootstrapIter H t = G.bootstrapIter H (G.bootstrapTime H) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, bootstrapIter_succ, ih (Nat.le_add_right _ _),
      ← bootstrapIter_succ, bootstrapIter_bootstrapTime_add_one]

/-- Upper-bound characterization of `bootstrapTime`: `G.bootstrapTime H ≤ t` iff the process
stabilizes by time `t`. -/
theorem bootstrapTime_le_iff [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {t : ℕ} :
    G.bootstrapTime H ≤ t ↔ G.bootstrapIter H t = G.bootstrapIter H (t + 1) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [bootstrapIter_eq_of_bootstrapTime_le h,
      bootstrapIter_eq_of_bootstrapTime_le (h.trans (Nat.le_succ _))]
  · rw [bootstrapTime_def]
    exact Nat.find_min' (G.exists_bootstrapIter_eq_succ H) h

/-- Lower-bound characterization of `bootstrapTime`: `t ≤ G.bootstrapTime H` iff every earlier step
adds at least one hyperedge. -/
theorem le_bootstrapTime_iff [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {t : ℕ} :
    t ≤ G.bootstrapTime H ↔ ∀ j < t, G.bootstrapIter H j ≠ G.bootstrapIter H (j + 1) := by
  refine ⟨fun ht j hj hEq ↦ by have := bootstrapTime_le_iff.mpr hEq; omega, fun h ↦ ?_⟩
  by_contra! hlt
  exact h _ hlt (bootstrapTime_le_iff.mp le_rfl)

/-- `G.bootstrapTime H = 0` iff `G` is `H`-bootstrap stable. -/
theorem bootstrapTime_eq_zero_iff [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} : G.bootstrapTime H = 0 ↔ G.IsBootstrapStable H := by
  rw [← Nat.le_zero, bootstrapTime_le_iff, isBootstrapStable_iff,
    bootstrapIter_zero, bootstrapIter_succ, bootstrapIter_zero, eq_comm]

/-- Polynomial upper bound `G.bootstrapTime H ≤ (Fintype.card V).choose r`. -/
theorem bootstrapTime_le_choose [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : G.bootstrapTime H ≤ (Fintype.card V).choose r :=
  let ⟨_, ht, hEq⟩ := G.exists_bootstrapIter_eq_succ_le_choose H
  (bootstrapTime_le_iff.mpr hEq).trans ht

private lemma bootstrapTime_eq_of_iter_iff [Fintype V] [Fintype V']
    {G₁ : UniformHypergraph r V} {H₁ : UniformHypergraph r W}
    {G₂ : UniformHypergraph r V'} {H₂ : UniformHypergraph r W'}
    (hiff : ∀ t : ℕ, G₁.bootstrapIter H₁ t = G₁.bootstrapIter H₁ (t + 1) ↔
      G₂.bootstrapIter H₂ t = G₂.bootstrapIter H₂ (t + 1)) :
    G₁.bootstrapTime H₁ = G₂.bootstrapTime H₂ := by
  refine le_antisymm ?_ ?_
  · rw [bootstrapTime_le_iff, hiff, ← bootstrapTime_le_iff]
  · rw [bootstrapTime_le_iff, ← hiff, ← bootstrapTime_le_iff]

/-- Hypergraph isomorphism invariance of `bootstrapTime`. -/
theorem Iso.bootstrapTime_eq [Fintype V] [Fintype V'] {G₁ : UniformHypergraph r V}
    {G₂ : UniformHypergraph r V'} (Φ : G₁.Iso G₂) (H : UniformHypergraph r W) :
    G₁.bootstrapTime H = G₂.bootstrapTime H := by
  refine bootstrapTime_eq_of_iter_iff fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext e
    rw [← (Φ.symm.bootstrapIter H t).map_mem_edges_iff,
      ← (Φ.symm.bootstrapIter H (t + 1)).map_mem_edges_iff]
    simp only [Iso.bootstrapIter_toEquiv]; rw [h]
  · ext e
    rw [← (Φ.bootstrapIter H t).map_mem_edges_iff,
      ← (Φ.bootstrapIter H (t + 1)).map_mem_edges_iff]
    simp only [Iso.bootstrapIter_toEquiv]; rw [h]

/-- Isomorphic target hypergraphs yield equal bootstrap running times. -/
theorem bootstrapTime_congr_right [Fintype V] (G : UniformHypergraph r V)
    {H₁ : UniformHypergraph r W} {H₂ : UniformHypergraph r W'} (Ψ : H₁.Iso H₂) :
    G.bootstrapTime H₁ = G.bootstrapTime H₂ :=
  bootstrapTime_eq_of_iter_iff fun t ↦ by
    rw [bootstrapIter_congr_right G Ψ, bootstrapIter_congr_right G Ψ]

/-- The complete `r`-uniform hypergraph has bootstrap running time `0`. -/
@[simp] theorem bootstrapTime_complete_left [Fintype V] (H : UniformHypergraph r W) :
    (complete r V).bootstrapTime H = 0 :=
  bootstrapTime_eq_zero_iff.mpr (bootstrapStep_complete_left H)

/-- Any hypergraph has bootstrap running time `0` for the edgeless target `empty r W`. -/
@[simp] theorem bootstrapTime_empty_right [Fintype V] (G : UniformHypergraph r V) :
    G.bootstrapTime (empty r W) = 0 :=
  bootstrapTime_eq_zero_iff.mpr (bootstrapStep_empty_right G)

/-- The `H`-bootstrap closure `G.bootstrapClosure H := G.bootstrapIter H (G.bootstrapTime H)`. -/
noncomputable def bootstrapClosure [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : UniformHypergraph r V :=
  G.bootstrapIter H (G.bootstrapTime H)

/-- Definitional expansion of `bootstrapClosure`. -/
lemma bootstrapClosure_def [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.bootstrapClosure H = G.bootstrapIter H (G.bootstrapTime H) := rfl

/-- Every hypergraph has its hyperedges contained in `G.bootstrapClosure H`. -/
theorem edges_subset_bootstrapClosure [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : G.edges ⊆ (G.bootstrapClosure H).edges :=
  G.edges_subset_bootstrapIter H (G.bootstrapTime H)

/-- The `H`-bootstrap closure `G.bootstrapClosure H` is `H`-bootstrap stable. -/
theorem isBootstrapStable_bootstrapClosure [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : (G.bootstrapClosure H).IsBootstrapStable H := by
  rw [isBootstrapStable_iff, bootstrapClosure_def, ← bootstrapIter_succ,
    bootstrapIter_bootstrapTime_add_one]

/-- Every iterate at `t ≥ G.bootstrapTime H` equals `G.bootstrapClosure H`. -/
theorem bootstrapIter_eq_bootstrapClosure_of_le [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} {t : ℕ} (ht : G.bootstrapTime H ≤ t) :
    G.bootstrapIter H t = G.bootstrapClosure H :=
  bootstrapIter_eq_of_bootstrapTime_le ht

/-- Any `H`-bootstrap stable superhypergraph of `G` contains `(G.bootstrapClosure H).edges`. -/
theorem bootstrapClosure_edges_subset_of_isBootstrapStable [Fintype V]
    {G K : UniformHypergraph r V} {H : UniformHypergraph r W}
    (hle : G.edges ⊆ K.edges) (hK : K.IsBootstrapStable H) :
    (G.bootstrapClosure H).edges ⊆ K.edges := by
  rw [bootstrapClosure_def, ← hK.bootstrapIter_eq (G.bootstrapTime H)]
  exact bootstrapIter_mono_left hle (G.bootstrapTime H)

/-- Monotonicity of `bootstrapClosure` with respect to hyperedge inclusion in the starting
hypergraph. -/
theorem bootstrapClosure_mono [Fintype V] {G₁ G₂ : UniformHypergraph r V}
    {H : UniformHypergraph r W} (h : G₁.edges ⊆ G₂.edges) :
    (G₁.bootstrapClosure H).edges ⊆ (G₂.bootstrapClosure H).edges :=
  bootstrapClosure_edges_subset_of_isBootstrapStable
    (h.trans (edges_subset_bootstrapClosure G₂ H)) (isBootstrapStable_bootstrapClosure G₂ H)

/-- An `r`-uniform hypergraph `G` percolates under `H`-bootstrap percolation if its `H`-bootstrap
closure equals `complete r V`. -/
def Percolates [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) : Prop :=
  G.bootstrapClosure H = complete r V

/-- Definitional expansion of `Percolates`. -/
lemma percolates_def [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.Percolates H = (G.bootstrapClosure H = complete r V) := rfl

/-- `G.Percolates H` iff some iterate `G.bootstrapIter H t` equals `complete r V`. -/
@[simp, grind =] theorem percolates_iff_exists_iter [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} :
    G.Percolates H ↔ ∃ t : ℕ, G.bootstrapIter H t = complete r V := by
  rw [percolates_def]
  refine ⟨fun h ↦ ⟨G.bootstrapTime H, h⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  have hsub : (complete r V).edges ⊆ (G.bootstrapClosure H).edges := by
    rw [← ht, ← bootstrapIter_eq_bootstrapClosure_of_le (le_max_right t (G.bootstrapTime H))]
    exact bootstrapIter_mono_nat G H (le_max_left t (G.bootstrapTime H))
  exact UniformHypergraph.ext (Subset.antisymm
    (fun e he ↦ mem_edges_complete.mpr ((G.bootstrapClosure H).edge_card e he)) hsub)

/-- An `r`-uniform hypergraph `G` is weakly `H`-saturated on `V` if `G` contains no copy of `H`
(`G.copies H = ∅`) and `G` percolates under `H`-bootstrap percolation. -/
def IsWeaklySaturated [Fintype V] (G : UniformHypergraph r V)
    (H : UniformHypergraph r W) : Prop :=
  G.copies H = ∅ ∧ G.Percolates H

/-- Definitional expansion of `IsWeaklySaturated`. -/
lemma isWeaklySaturated_def [Fintype V] (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.IsWeaklySaturated H = (G.copies H = ∅ ∧ G.Percolates H) := rfl

/-- Logical characterization of `IsWeaklySaturated`. -/
@[simp, grind =] theorem isWeaklySaturated_iff [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} :
    G.IsWeaklySaturated H ↔ G.copies H = ∅ ∧ G.Percolates H := Iff.rfl

private lemma exists_monotone_fin_equiv {α : Type*} (D : Finset α) (τ : α → ℕ) :
    ∃ ord : Fin #D ≃ {x : α // x ∈ D},
      ∀ ⦃j i : Fin #D⦄, j < i → τ (ord j).val ≤ τ (ord i).val := by
  classical
  suffices ∀ (m : ℕ) (S : Finset α), #S = m →
      ∃ ord : Fin m ≃ {x : α // x ∈ S},
        ∀ ⦃j i : Fin m⦄, j < i → τ (ord j).val ≤ τ (ord i).val from
    this #D D rfl
  intro m
  induction m with
  | zero =>
    intro S hS
    have hSem : S = ∅ := card_eq_zero.mp hS
    have : IsEmpty {x : α // x ∈ S} := ⟨fun ⟨x, hx⟩ ↦ notMem_empty x (hSem ▸ hx)⟩
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) _, fun j ↦ j.elim0⟩
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := card_pos.mp (by omega)
    let k₀ : ℕ := (S.image τ).min' (hSne.image τ)
    obtain ⟨a, haS, hτa⟩ : ∃ a ∈ S, τ a = k₀ := mem_image.mp (min'_mem (S.image τ) (hSne.image τ))
    have hmin : ∀ x ∈ S, τ a ≤ τ x := fun x hx ↦ hτa ▸ min'_le _ _ (mem_image_of_mem τ hx)
    have herase : #(S.erase a) = m := by rw [card_erase_of_mem haS, hS, Nat.add_sub_cancel]
    obtain ⟨ord', hord'⟩ := ih (S.erase a) herase
    let ord : Fin (m + 1) ≃ {x : α // x ∈ S} :=
      { toFun := Fin.cases ⟨a, haS⟩ fun j ↦ ⟨(ord' j).val, mem_of_mem_erase (ord' j).property⟩
        invFun := fun x ↦
          if hx : x.val = a then 0 else (ord'.symm ⟨x.val, mem_erase.mpr ⟨hx, x.property⟩⟩).succ
        left_inv := fun i ↦ by
          refine Fin.cases (by simp) (fun j ↦ ?_) i
          have hne : (ord' j).val ≠ a := (mem_erase.mp (ord' j).property).1
          simp [hne]
        right_inv := fun ⟨x, hx⟩ ↦ by
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa] }
    refine ⟨ord, fun j i hji ↦ ?_⟩
    refine Fin.cases (fun h0i ↦ ?_) (fun j' hj'i ↦ ?_) j hji
    · exact hmin (ord i).val (ord i).property
    · refine Fin.cases (fun hj'0 ↦ absurd hj'0 (Nat.not_lt_zero _)) (fun i' hj'i' ↦ ?_) i hj'i
      exact hord' (Fin.succ_lt_succ_iff.mp hj'i')

/-- **Sequential weak-saturation edge ordering equivalence**: `G` is weakly `H`-saturated on `V`
iff `G.copies H = ∅` and the missing `r`-subsets `(complete r V).edges \ G.edges` can be enumerated
as `e_0, …, e_{m-1}` so that each `e_i` completes an embedded copy `H.map φ` whose remaining
hyperedges lie in `G.edges` together with `{e_j | j < i}`. -/
theorem isWeaklySaturated_iff_exists_ordering [Fintype V] {G : UniformHypergraph r V}
    {H : UniformHypergraph r W} :
    G.IsWeaklySaturated H ↔
      G.copies H = ∅ ∧
        ∃ (m : ℕ) (e : Fin m ↪ Finset V),
          (∀ f : Finset V, (f ∈ (complete r V).edges ∧ f ∉ G.edges) ↔ ∃ i : Fin m, e i = f) ∧
          ∀ i : Fin m, ∃ φ : W ↪ V,
            e i ∈ (H.map φ).edges ∧
            ∀ g ∈ ((H.map φ).eraseEdge (e i)).edges,
              g ∈ G.edges ∨ ∃ j : Fin m, j < i ∧ e j = g := by
  classical
  rw [isWeaklySaturated_iff]
  refine and_congr_right fun _ ↦ ⟨fun hperc ↦ ?_, fun ⟨m, e, hbij, hstep⟩ ↦ ?_⟩
  · rw [percolates_def, bootstrapClosure_def] at hperc
    let D : Finset (Finset V) := (complete r V).edges \ G.edges
    have hex_t : ∀ f : Finset V, f ∈ D → ∃ t : ℕ, f ∈ (G.bootstrapIter H t).edges := fun f hf ↦
      ⟨G.bootstrapTime H, hperc.symm ▸ (mem_sdiff.mp hf).1⟩
    let τ : Finset V → ℕ := fun f ↦ if hf : f ∈ D then Nat.find (hex_t f hf) else 0
    obtain ⟨ord, hmono⟩ := exists_monotone_fin_equiv D τ
    let e : Fin #D ↪ Finset V := ord.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨#D, e, fun f ↦ ?_, fun i ↦ ?_⟩
    · rw [← mem_sdiff]
      refine ⟨fun hf ↦ ⟨ord.symm ⟨f, hf⟩, by simp [e]⟩, ?_⟩
      rintro ⟨i, rfl⟩
      exact (ord i).property
    · have hiD : e i ∈ D := (ord i).property
      have hτ_eq : τ (e i) = Nat.find (hex_t (e i) hiD) := by simp [τ, hiD]
      have hmem_τ : e i ∈ (G.bootstrapIter H (τ (e i))).edges := by
        rw [hτ_eq]; exact Nat.find_spec (hex_t (e i) hiD)
      have hnot_G : e i ∉ G.edges := (mem_sdiff.mp hiD).2
      have hpos : 0 < τ (e i) := Nat.pos_of_ne_zero fun h0 ↦ hnot_G (by simpa [h0] using hmem_τ)
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hnot_t : e i ∉ (G.bootstrapIter H t).edges := by
        have hlt : t < Nat.find (hex_t (e i) hiD) := by omega
        exact Nat.find_min (hex_t (e i) hiD) hlt
      have hmem_step : e i ∈ ((G.bootstrapIter H t).bootstrapStep H).edges := by
        simpa [ht] using hmem_τ
      rcases (mem_bootstrapStep_edges_iff_exists_mapEmb.mp hmem_step).resolve_left hnot_t with
        ⟨φ, hemap, hsub⟩
      refine ⟨φ, hemap, fun g hg ↦ ?_⟩
      have hg_t : g ∈ (G.bootstrapIter H t).edges := hsub hg
      by_cases hgG : g ∈ G.edges
      · exact .inl hgG
      · have hgD : g ∈ D := mem_sdiff.mpr
          ⟨mem_edges_complete.mpr ((G.bootstrapIter H t).edge_card g hg_t), hgG⟩
        let j : Fin #D := ord.symm ⟨g, hgD⟩
        have hej : e j = g := by simp [e, j]
        have hτj_le : τ (e j) ≤ t := by
          rw [hej]; simp only [τ, hgD, ↓reduceDIte]
          exact Nat.find_min' (hex_t g hgD) hg_t
        have hji : j < i := by
          by_contra! hij
          rcases lt_or_eq_of_le hij with hlt | rfl
          · have hle : τ (e i) ≤ τ (e j) := hmono hlt
            omega
          · omega
        exact .inr ⟨j, hji, hej⟩
  · rw [percolates_iff_exists_iter]
    have hpref : ∀ k : ℕ, ∀ i : Fin m, i.val < k → e i ∈ (G.bootstrapIter H k).edges := by
      intro k
      induction k with
      | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | succ k ih =>
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
        · exact edges_subset_bootstrapStep _ _ (ih i hlt)
        · obtain ⟨φ, hemap, hall⟩ := hstep i
          refine mem_bootstrapStep_edges_iff_exists_mapEmb.mpr
            (.inr ⟨φ, hemap, fun g hg ↦ ?_⟩)
          rcases hall g hg with hgG | ⟨j, hji, rfl⟩
          · exact edges_subset_bootstrapIter G H k hgG
          · exact ih j (by omega)
    refine ⟨m, UniformHypergraph.ext (Subset.antisymm
      (fun f hf ↦ mem_edges_complete.mpr ((G.bootstrapIter H m).edge_card f hf)) fun f hf ↦ ?_)⟩
    by_cases hfG : f ∈ G.edges
    · exact edges_subset_bootstrapIter G H m hfG
    · obtain ⟨i, rfl⟩ := (hbij f).mp ⟨hf, hfG⟩
      exact hpref m i i.isLt

end BootstrapTimeAndWeakSaturation

/-! ### 4. Extremal Running Time, Asymptotics, and Isolated-Vertex Invariance -/

section MaxBootstrapTimeAndIsolated

variable {r : ℕ} {V W W' : Type*}

/-- The extremal `H`-bootstrap running time `M_H(n)` over all `r`-uniform hypergraphs on `Fin n`.
-/
noncomputable def maxBootstrapTime (H : UniformHypergraph r W) (n : ℕ) : ℕ := by
  classical
  exact sSup { G.bootstrapTime H | G : UniformHypergraph r (Fin n) }

/-- Definitional expansion of `maxBootstrapTime`. -/
lemma maxBootstrapTime_def (H : UniformHypergraph r W) (n : ℕ) :
    maxBootstrapTime H n = by
      classical
      exact sSup { G.bootstrapTime H | G : UniformHypergraph r (Fin n) } := rfl

private lemma bddAbove_bootstrapTime_set (H : UniformHypergraph r W) (n : ℕ) :
    BddAbove { G.bootstrapTime H | G : UniformHypergraph r (Fin n) } :=
  ⟨n.choose r, by rintro k ⟨G, rfl⟩; simpa using G.bootstrapTime_le_choose H⟩

private lemma nonempty_bootstrapTime_set (H : UniformHypergraph r W) (n : ℕ) :
    ({ G.bootstrapTime H | G : UniformHypergraph r (Fin n) } : Set ℕ).Nonempty :=
  ⟨(empty r (Fin n)).bootstrapTime H, empty r (Fin n), rfl⟩

/-- Every `r`-uniform hypergraph on `Fin n` has `H`-bootstrap running time at most
`maxBootstrapTime H n`. -/
theorem bootstrapTime_le_maxBootstrapTime {n : ℕ} (G : UniformHypergraph r (Fin n))
    (H : UniformHypergraph r W) : G.bootstrapTime H ≤ maxBootstrapTime H n :=
  le_csSup (bddAbove_bootstrapTime_set H n) ⟨G, rfl⟩

/-- Every `r`-uniform hypergraph on a finite `n`-element vertex type `V` has `H`-bootstrap running
time at most `maxBootstrapTime H n`. -/
theorem bootstrapTime_le_maxBootstrapTime_of_card [Fintype V] {n : ℕ}
    (hcard : Fintype.card V = n) (G : UniformHypergraph r V) (H : UniformHypergraph r W) :
    G.bootstrapTime H ≤ maxBootstrapTime H n := by
  let ev : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  rw [(G.isoMapEquiv ev).bootstrapTime_eq H]
  exact bootstrapTime_le_maxBootstrapTime (G.mapEquiv ev) H

/-- There exists an `r`-uniform hypergraph on `Fin n` attaining `maxBootstrapTime H n`. -/
theorem exists_bootstrapTime_eq_maxBootstrapTime (H : UniformHypergraph r W) (n : ℕ) :
    ∃ G : UniformHypergraph r (Fin n), G.bootstrapTime H = maxBootstrapTime H n :=
  Nat.sSup_mem (nonempty_bootstrapTime_set H n) (bddAbove_bootstrapTime_set H n)

/-- Upper-bound characterization of `maxBootstrapTime`. -/
theorem maxBootstrapTime_le_iff {H : UniformHypergraph r W} {n k : ℕ} :
    maxBootstrapTime H n ≤ k ↔ ∀ G : UniformHypergraph r (Fin n), G.bootstrapTime H ≤ k :=
  ⟨fun h G ↦ (bootstrapTime_le_maxBootstrapTime G H).trans h,
   fun h ↦ csSup_le (nonempty_bootstrapTime_set H n) (by rintro _ ⟨G, rfl⟩; exact h G)⟩

/-- Lower-bound characterization of `maxBootstrapTime`. -/
theorem le_maxBootstrapTime_iff {H : UniformHypergraph r W} {n k : ℕ} :
    k ≤ maxBootstrapTime H n ↔ ∃ G : UniformHypergraph r (Fin n), k ≤ G.bootstrapTime H :=
  ⟨fun h ↦ let ⟨G, hG⟩ := exists_bootstrapTime_eq_maxBootstrapTime H n; ⟨G, hG ▸ h⟩,
   fun ⟨G, hG⟩ ↦ hG.trans (bootstrapTime_le_maxBootstrapTime G H)⟩

/-- Isomorphic target hypergraphs have equal extremal bootstrap running times. -/
theorem maxBootstrapTime_congr {H₁ : UniformHypergraph r W} {H₂ : UniformHypergraph r W'}
    (Ψ : H₁.Iso H₂) (n : ℕ) : maxBootstrapTime H₁ n = maxBootstrapTime H₂ n := by
  simp only [maxBootstrapTime_def, bootstrapTime_congr_right _ Ψ]

/-- Binomial upper bound `maxBootstrapTime H n ≤ n.choose r`. -/
theorem maxBootstrapTime_le_choose (H : UniformHypergraph r W) (n : ℕ) :
    maxBootstrapTime H n ≤ n.choose r :=
  maxBootstrapTime_le_iff.mpr fun G ↦ by simpa using G.bootstrapTime_le_choose H

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  have hdesc : ∀ k m : ℕ, m.descFactorial k ≤ m ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro m
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le m k) (ih m)
  calc n.choose r ≤ r.factorial * n.choose r :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    _ = n.descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose n r).symm
    _ ≤ n ^ r := hdesc r n

/-- Asymptotic polynomial upper bound `maxBootstrapTime H n = O(n^r)` as `n → ∞`. -/
theorem isBigO_maxBootstrapTime_pow (H : UniformHypergraph r W) :
    (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ r := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) r)]
  exact_mod_cast (maxBootstrapTime_le_choose H n).trans (choose_le_pow n r)

private lemma extend_inj_to_embedding [Fintype V] [Fintype W]
    (hWV : Fintype.card W ≤ Fintype.card V) (S : Finset W) (f : {w : W // w ∈ S} ↪ V) :
    ∃ ψ : W ↪ V, ∀ (w : W) (hw : w ∈ S), ψ w = f ⟨w, hw⟩ := by
  classical
  let img : Finset V := S.attach.map f
  have hcard_img : #img = #S := by rw [card_map, card_attach]
  have hrem : #(univ \ S) ≤ #(univ \ img) := by
    rw [card_sdiff_of_subset (subset_univ S), card_sdiff_of_subset (subset_univ img),
      card_univ, card_univ, hcard_img]
    exact Nat.sub_le_sub_right hWV #S
  let evS : {w : W // w ∈ univ \ S} ≃ Fin #(univ \ S) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (univ \ S))
  let evV : Fin #(univ \ img) ≃ {v : V // v ∈ univ \ img} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (univ \ img))).symm
  let castEmb : Fin #(univ \ S) ↪ Fin #(univ \ img) :=
    ⟨Fin.castLE hrem, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
  let g : {w : W // w ∈ univ \ S} ↪ V :=
    evS.toEmbedding.trans (castEmb.trans (evV.toEmbedding.trans (Function.Embedding.subtype _)))
  have hg_not_img : ∀ x : {w : W // w ∈ univ \ S}, g x ∉ img := fun x ↦ by
    change (evV (castEmb (evS x))).val ∉ img
    exact (mem_sdiff.mp (evV (castEmb (evS x))).property).2
  let ψFun : W → V := fun w ↦
    if hw : w ∈ S then f ⟨w, hw⟩ else g ⟨w, mem_sdiff.mpr ⟨mem_univ w, hw⟩⟩
  have hψ_inj : Function.Injective ψFun := by
    intro w₁ w₂ hEq
    by_cases hw₁ : w₁ ∈ S <;> by_cases hw₂ : w₂ ∈ S
    · simp only [ψFun, hw₁, hw₂, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (f.injective hEq)
    · simp only [ψFun, hw₁, hw₂, ↓reduceDIte] at hEq
      exact absurd (hEq ▸ mem_map.mpr ⟨⟨w₁, hw₁⟩, mem_attach _ _, rfl⟩)
        (hg_not_img ⟨w₂, mem_sdiff.mpr ⟨mem_univ w₂, hw₂⟩⟩)
    · simp only [ψFun, hw₁, hw₂, ↓reduceDIte] at hEq
      exact absurd (hEq.symm ▸ mem_map.mpr ⟨⟨w₂, hw₂⟩, mem_attach _ _, rfl⟩)
        (hg_not_img ⟨w₁, mem_sdiff.mpr ⟨mem_univ w₁, hw₁⟩⟩)
    · simp only [ψFun, hw₁, hw₂, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (g.injective hEq)
  exact ⟨⟨ψFun, hψ_inj⟩, fun w hw ↦ by simp [ψFun, hw]⟩

/-- Adding isolated vertices (`empty r U`) commutes with `bootstrapStep` whenever `W` is finite,
`Fintype.card W ≤ Fintype.card V`, and every edge-incident vertex of `H` lies in at least `2`
hyperedges of `H`. -/
theorem bootstrapStep_disjSum_empty [Fintype V] [DecidableEq V] [Fintype W] {U : Type*}
    [Fintype U] [DecidableEq U] {H : UniformHypergraph r W}
    (hdeg : ∀ e ∈ H.edges, ∀ w ∈ e,
      2 ≤ #((by classical exact H.edges.filter (w ∈ ·) : Finset (Finset W))))
    (hcard : Fintype.card W ≤ Fintype.card V) (G : UniformHypergraph r V) :
    (G.disjSum (empty r U)).bootstrapStep H = (G.bootstrapStep H).disjSum (empty r U) := by
  ext e
  rw [mem_bootstrapStep_edges_iff, mem_disjSum_edges_iff, mem_disjSum_edges_iff]
  constructor
  · rintro ((⟨e₁, he₁, rfl⟩ | ⟨_, hfalse, _⟩) | ⟨a, ha, φ, rfl, hφ⟩)
    · exact .inl ⟨e₁, mem_bootstrapStep_edges_iff.mpr (.inl he₁), rfl⟩
    · exact absurd hfalse (by simp)
    · classical
      let S : Finset W := H.edges.biUnion id
      have hinl : ∀ w ∈ S, ∃ v : V, φ w = Sum.inl v := by
        intro w hwS
        rcases mem_biUnion.mp hwS with ⟨e₀, he₀, hwe₀⟩
        have h2 : 2 ≤ #(H.edges.filter (w ∈ ·)) := by
          convert hdeg e₀ he₀ w hwe₀
        have h1 : 1 ≤ #((H.edges.filter (w ∈ ·)).erase a) := by
          have := pred_card_le_card_erase (s := H.edges.filter (w ∈ ·)) (a := a)
          omega
        obtain ⟨b, hb⟩ := card_pos.mp h1
        rcases mem_erase.mp hb with ⟨hba, hbfilt⟩
        rcases mem_filter.mp hbfilt with ⟨hbH, hwb⟩
        rcases mem_disjSum_edges_iff.mp (hφ b hbH hba) with ⟨e₁, _, hEq⟩ | ⟨_, hfalse, _⟩
        · have hmem : φ w ∈ e₁.map Function.Embedding.inl := hEq ▸ mem_map.mpr ⟨w, hwb, rfl⟩
          rcases mem_map.mp hmem with ⟨v, _, hv⟩
          exact ⟨v, hv.symm⟩
        · exact absurd hfalse (by simp)
      choose f hf using hinl
      let fEmb : {w : W // w ∈ S} ↪ V :=
        ⟨fun x ↦ f x.val x.property, fun x₁ x₂ hEq ↦ Subtype.ext (φ.injective
          ((hf x₁.val x₁.property).trans ((congrArg Sum.inl hEq).trans
              (hf x₂.val x₂.property).symm)))⟩
      obtain ⟨ψ, hψ⟩ := extend_inj_to_embedding hcard S fEmb
      have hmap_edge : ∀ c ∈ H.edges, (c.map ψ).map Function.Embedding.inl = c.map φ := by
        intro c hc
        ext z
        simp only [mem_map, Function.Embedding.inl_apply]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨w, hwc, rfl⟩, rfl⟩
          have hwS : w ∈ S := mem_biUnion.mpr ⟨c, hc, hwc⟩
          have hEq : φ w = Sum.inl (ψ w) := by
            rw [hψ w hwS]
            exact hf w hwS
          exact ⟨w, hwc, hEq⟩
        · rintro ⟨w, hwc, rfl⟩
          have hwS : w ∈ S := mem_biUnion.mpr ⟨c, hc, hwc⟩
          have hEq : Sum.inl (ψ w) = φ w := by
            rw [hψ w hwS]
            exact (hf w hwS).symm
          exact ⟨ψ w, ⟨w, hwc, rfl⟩, hEq⟩
      refine .inl ⟨a.map ψ, mem_bootstrapStep_edges_iff.mpr
        (.inr ⟨a, ha, ψ, rfl, fun b hb hba ↦ ?_⟩), hmap_edge a ha⟩
      rcases mem_disjSum_edges_iff.mp (hφ b hb hba) with ⟨e₁, he₁, hEq⟩ | ⟨_, hfalse, _⟩
      · have hEq' : (b.map ψ).map Function.Embedding.inl = e₁.map Function.Embedding.inl :=
          (hmap_edge b hb).trans hEq.symm
        exact (Finset.mapEmbedding Function.Embedding.inl).injective hEq' ▸ he₁
      · exact absurd hfalse (by simp)
  · rintro (⟨e₁, he₁, rfl⟩ | ⟨_, hfalse, _⟩)
    · rcases mem_bootstrapStep_edges_iff.mp he₁ with he₁G | ⟨a, ha, ψ, rfl, hψ⟩
      · exact .inl (.inl ⟨e₁, he₁G, rfl⟩)
      · refine .inr ⟨a, ha, ψ.trans Function.Embedding.inl, by rw [Finset.map_map],
          fun b hb hba ↦ ?_⟩
        exact mem_disjSum_edges_iff.mpr (.inl ⟨b.map ψ, hψ b hb hba, by rw [Finset.map_map]⟩)
    · exact absurd hfalse (by simp)

/-- Adding isolated vertices (`empty r U`) commutes with every iterate `bootstrapIter` whenever
`Fintype.card W ≤ Fintype.card V` and every edge-incident vertex of `H` lies in at least `2`
hyperedges of `H`. -/
theorem bootstrapIter_disjSum_empty [Fintype V] [DecidableEq V] [Fintype W] {U : Type*}
    [Fintype U] [DecidableEq U] {H : UniformHypergraph r W}
    (hdeg : ∀ e ∈ H.edges, ∀ w ∈ e,
      2 ≤ #((by classical exact H.edges.filter (w ∈ ·) : Finset (Finset W))))
    (hcard : Fintype.card W ≤ Fintype.card V) (G : UniformHypergraph r V) (t : ℕ) :
    (G.disjSum (empty r U)).bootstrapIter H t = (G.bootstrapIter H t).disjSum (empty r U) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, bootstrapStep_disjSum_empty hdeg hcard]

/-- Adding isolated vertices (`empty r U`) preserves `bootstrapTime` whenever
`Fintype.card W ≤ Fintype.card V` and every edge-incident vertex of `H` lies in at least `2`
hyperedges of `H`. -/
theorem bootstrapTime_disjSum_empty [Fintype V] [DecidableEq V] [Fintype W] {U : Type*}
    [Fintype U] [DecidableEq U] {H : UniformHypergraph r W}
    (hdeg : ∀ e ∈ H.edges, ∀ w ∈ e,
      2 ≤ #((by classical exact H.edges.filter (w ∈ ·) : Finset (Finset W))))
    (hcard : Fintype.card W ≤ Fintype.card V) (G : UniformHypergraph r V) :
    (G.disjSum (empty r U)).bootstrapTime H = G.bootstrapTime H := by
  refine bootstrapTime_eq_of_iter_iff fun t ↦ ?_
  rw [bootstrapIter_disjSum_empty hdeg hcard, bootstrapIter_disjSum_empty hdeg hcard]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext e
  have hmem := congrArg (fun K : UniformHypergraph r (V ⊕ U) ↦
    e.map Function.Embedding.inl ∈ K.edges) h
  simp only [mem_disjSum_edges_iff, edges_empty, notMem_empty, false_and, exists_false,
    or_false] at hmem
  have hinj := (Finset.mapEmbedding (Function.Embedding.inl : V ↪ V ⊕ U)).injective
  exact ⟨fun he ↦ let ⟨e₂, he₂, hEq⟩ := hmem.mp ⟨e, he, rfl⟩; hinj hEq ▸ he₂,
         fun he ↦ let ⟨e₁, he₁, hEq⟩ := hmem.mpr ⟨e, he, rfl⟩; hinj hEq ▸ he₁⟩

/-- Monotonicity of `maxBootstrapTime H` in `n` whenever `W` is finite and every edge-incident
vertex of `H` lies in at least `2` hyperedges of `H`. -/
theorem maxBootstrapTime_mono_of_forall_two_le_degree [Finite W] {H : UniformHypergraph r W}
    (hdeg : ∀ e ∈ H.edges, ∀ w ∈ e,
      2 ≤ #((by classical exact H.edges.filter (w ∈ ·) : Finset (Finset W))))
    {m n : ℕ} (hmn : m ≤ n) :
    maxBootstrapTime H m ≤ maxBootstrapTime H n := by
  let _ : Fintype W := Fintype.ofFinite W
  by_cases hWm : Fintype.card W ≤ m
  · obtain ⟨G, hG⟩ := exists_bootstrapTime_eq_maxBootstrapTime H m
    have hm_card : Fintype.card W ≤ Fintype.card (Fin m) := by simpa using hWm
    rw [← hG, ← bootstrapTime_disjSum_empty hdeg hm_card G (U := Fin (n - m))]
    exact bootstrapTime_le_maxBootstrapTime_of_card (by simp [Nat.add_sub_of_le hmn]) _ H
  · have hzero : maxBootstrapTime H m = 0 := by
      rw [← Nat.le_zero, maxBootstrapTime_le_iff]
      intro G
      rw [Nat.le_zero, bootstrapTime_eq_zero_iff, isBootstrapStable_iff]
      ext e
      rw [mem_bootstrapStep_edges_iff]
      refine ⟨?_, fun h ↦ .inl h⟩
      rintro (heG | ⟨_, _, φ, _, _⟩)
      · exact heG
      · exact absurd (Fintype.card_le_of_injective φ φ.injective) (by simpa using hWm)
    rw [hzero]
    exact Nat.zero_le _

/-- Monotonicity of `maxBootstrapTime (complete r (Fin k))` in `n` whenever `2 ≤ r` and
`r + 1 ≤ k`. -/
theorem maxBootstrapTime_complete_mono {r k : ℕ} (hr : 2 ≤ r) (hrk : r + 1 ≤ k)
    {m n : ℕ} (hmn : m ≤ n) :
    maxBootstrapTime (complete r (Fin k)) m ≤ maxBootstrapTime (complete r (Fin k)) n := by
  refine maxBootstrapTime_mono_of_forall_two_le_degree (fun _ _ w _ ↦ ?_) hmn
  have hle : 2 ≤ #((complete r (Fin k)).edges.filter (w ∈ ·)) := by
    have hbij : #((complete r (Fin k)).edges.filter (w ∈ ·)) =
        #((univ.erase w).powersetCard (r - 1)) := by
      refine card_bij (fun e _ ↦ e.erase w) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heC, hwe⟩
        exact mem_powersetCard.mpr ⟨erase_subset_erase w (subset_univ e),
          by rw [card_erase_of_mem hwe, mem_edges_complete.mp heC]⟩
      · intro e₁ he₁ e₂ he₂ hEq
        rw [← insert_erase (mem_filter.mp he₁).2, ← insert_erase (mem_filter.mp he₂).2, hEq]
      · intro s hs
        rcases mem_powersetCard.mp hs with ⟨hsub, hcard⟩
        have hwnot : w ∉ s := fun hw ↦ (mem_erase.mp (hsub hw)).1 rfl
        refine ⟨insert w s, mem_filter.mpr ⟨mem_edges_complete.mpr ?_, mem_insert_self w s⟩,
          erase_insert hwnot⟩
        rw [card_insert_of_notMem hwnot, hcard, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
    have hle1 : (r - 1) + 1 ≤ k - 1 := by omega
    calc 2 ≤ (r - 1) + 1 := by omega
      _ = ((r - 1) + 1).choose (r - 1) := (Nat.choose_succ_self_right (r - 1)).symm
      _ ≤ (k - 1).choose (r - 1) := Nat.choose_le_choose (r - 1) hle1
  convert hle

end MaxBootstrapTimeAndIsolated

/-! ### 5. `[Nontrivial]` Witnesses on `Fin 4` for `r = 3` -/

section Witnesses

/-- Three of the four `3`-element faces of `Fin 4` (`complete 3 (Fin 4)` minus `{1, 2, 3}`). -/
private noncomputable def k43MinusOne : UniformHypergraph 3 (Fin 4) :=
  (complete 3 (Fin 4)).eraseEdge {1, 2, 3}

private lemma notMem_k43MinusOne : ({1, 2, 3} : Finset (Fin 4)) ∉ k43MinusOne.edges := by
  simp [k43MinusOne]

private lemma bootstrapStep_k43MinusOne :
    k43MinusOne.bootstrapStep (complete 3 (Fin 4)) = complete 3 (Fin 4) := by
  refine UniformHypergraph.ext (Subset.antisymm (fun e he ↦ mem_edges_complete.mpr
    ((k43MinusOne.bootstrapStep (complete 3 (Fin 4))).edge_card e he)) fun e he ↦ ?_)
  by_cases hEq : e = {1, 2, 3}
  · subst hEq
    rw [mem_bootstrapStep_complete_succ_iff]
    refine .inr ⟨by decide, 0, by decide, fun f hf hfe ↦ ?_⟩
    rw [k43MinusOne, mem_eraseEdge_edges_iff, mem_edges_complete]
    exact ⟨hfe, (mem_powersetCard.mp hf).2⟩
  · exact edges_subset_bootstrapStep _ _
      (mem_eraseEdge_edges_iff.mpr ⟨hEq, he⟩)

private lemma bootstrapStep_empty_fin4_k43 :
    (empty 3 (Fin 4)).bootstrapStep (complete 3 (Fin 4)) = empty 3 (Fin 4) := by
  ext e
  simp only [edges_empty, notMem_empty, iff_false]
  rw [mem_bootstrapStep_complete_succ_iff]
  rintro (h | ⟨her, x, hxe, hall⟩)
  · simp at h
  · obtain ⟨y, hy⟩ : ∃ y : Fin 4, y ∈ e := card_pos.mp (by omega)
    have hf_card : #(insert x (e.erase y)) = 3 := by
      rw [card_insert_of_notMem (fun hx ↦ hxe (mem_of_mem_erase hx)),
        card_erase_of_mem hy, her]
    have hf_mem : insert x (e.erase y) ∈ (insert x e).powersetCard 3 :=
      mem_powersetCard.mpr ⟨insert_subset_insert x (erase_subset y e), hf_card⟩
    have hf_ne : insert x (e.erase y) ≠ e := fun hEq ↦ hxe (hEq ▸ mem_insert_self x _)
    have hfalse : insert x (e.erase y) ∈ (empty 3 (Fin 4)).edges :=
      hall (insert x (e.erase y)) (by convert hf_mem) hf_ne
    simp at hfalse

/-- `[Nontrivial]` separation witness on `Fin 4` for `r = 3` and target `complete 3 (Fin 4)`:
`complete 3 (Fin 4)` minus one hyperedge is weakly `complete 3 (Fin 4)`-saturated with exact
running time `1`, whereas `empty 3 (Fin 4)` is `complete 3 (Fin 4)`-bootstrap stable and does not
percolate. -/
theorem exists_nontrivial_hypergraph_bootstrap_witness_fin4 :
    Nontrivial (Fin 4) ∧
      (∃ G : UniformHypergraph 3 (Fin 4),
        G.IsWeaklySaturated (complete 3 (Fin 4)) ∧
        ¬ G.IsBootstrapStable (complete 3 (Fin 4)) ∧
        G.bootstrapTime (complete 3 (Fin 4)) = 1) ∧
      (empty 3 (Fin 4)).IsBootstrapStable (complete 3 (Fin 4)) ∧
      ¬ (empty 3 (Fin 4)).Percolates (complete 3 (Fin 4)) := by
  refine ⟨inferInstance, ⟨k43MinusOne, ⟨?_, ?_⟩, ?_, ?_⟩, bootstrapStep_empty_fin4_k43, ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    intro H' hH'
    rcases mem_copies_complete_iff.mp hH' with ⟨S, hS, hSsub, _⟩
    have hSuniv : S = univ := eq_univ_of_card S (mem_powersetCard.mp hS).2
    have hmem : ({1, 2, 3} : Finset (Fin 4)) ∈ S.powersetCard 3 := by
      rw [hSuniv]; exact mem_powersetCard.mpr ⟨subset_univ _, by decide⟩
    exact notMem_k43MinusOne (hSsub hmem)
  · rw [percolates_iff_exists_iter]
    exact ⟨1, by rw [bootstrapIter_succ, bootstrapIter_zero, bootstrapStep_k43MinusOne]⟩
  · rw [isBootstrapStable_iff, bootstrapStep_k43MinusOne]
    intro hEq
    have hmem : ({1, 2, 3} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges :=
      mem_edges_complete.mpr (by decide)
    exact notMem_k43MinusOne (hEq ▸ hmem)
  · refine le_antisymm ?_ ?_
    · rw [bootstrapTime_le_iff, bootstrapIter_succ, bootstrapIter_zero, bootstrapStep_k43MinusOne,
        bootstrapIter_succ, bootstrapIter_succ, bootstrapIter_zero, bootstrapStep_k43MinusOne,
        bootstrapStep_complete_left]
    · rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, ne_eq, bootstrapTime_eq_zero_iff,
        isBootstrapStable_iff, bootstrapStep_k43MinusOne]
      intro hEq
      have hmem : ({1, 2, 3} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges :=
        mem_edges_complete.mpr (by decide)
      exact notMem_k43MinusOne (hEq ▸ hmem)
  · rw [percolates_def, bootstrapClosure_def]
    have hst : (empty 3 (Fin 4)).IsBootstrapStable (complete 3 (Fin 4)) :=
      bootstrapStep_empty_fin4_k43
    rw [hst.bootstrapIter_eq]
    intro hEq
    have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ (complete 3 (Fin 4)).edges :=
      mem_edges_complete.mpr (by decide)
    rw [← hEq] at hmem
    simp at hmem

end Witnesses

end TauCeti.UniformHypergraph

/-! ### 6. Exact `r = 2` Bridge with `SimpleGraph` Bootstrap Percolation -/

namespace SimpleGraph

section GraphBridge

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private lemma toUniformHypergraph_congr {G : SimpleGraph V}
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @SimpleGraph.toUniformHypergraph V _ _ G inst₁ =
      @SimpleGraph.toUniformHypergraph V _ _ G inst₂ := by
  ext e
  rw [@SimpleGraph.mem_toUniformHypergraph_edges V _ _ G inst₁,
    @SimpleGraph.mem_toUniformHypergraph_edges V _ _ G inst₂]

private lemma toUniformHypergraph_injective {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.toUniformHypergraph = G₂.toUniformHypergraph) : G₁ = G₂ := by
  ext u v
  have hmem := congrArg (fun K : TauCeti.UniformHypergraph 2 V ↦ ({u, v} : Finset V) ∈ K.edges) h
  simpa only [SimpleGraph.insert_mem_toUniformHypergraph_edges, eq_iff_iff] using hmem

/-- `SimpleGraph.toUniformHypergraph` commutes with single-step bootstrap percolation. -/
theorem toUniformHypergraph_bootstrapStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableRel (G.bootstrapStep H).Adj] :
    (G.bootstrapStep H).toUniformHypergraph =
      G.toUniformHypergraph.bootstrapStep H.toUniformHypergraph := by
  ext e
  by_cases he2 : #e = 2
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges, SimpleGraph.bootstrapStep_adj,
      TauCeti.UniformHypergraph.mem_bootstrapStep_edges_iff,
      SimpleGraph.insert_mem_toUniformHypergraph_edges]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨a, b, hab, φ, rfl, rfl, hφ⟩
      refine ⟨{a, b}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hab, φ, by simp,
        fun f hf hfab ↦ ?_⟩
      obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp (H.toUniformHypergraph.edge_card f hf)
      have hxy : H.Adj x y := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hf
      have hsne : s(x, y) ≠ s(a, b) := fun hs ↦ hfab (by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact pair_comm _ _)
      simpa using SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (hφ hxy hsne)
    · rintro ⟨f, hf, φ, hmap, hφ⟩
      obtain ⟨a', b', _, rfl⟩ := card_eq_two.mp (H.toUniformHypergraph.edge_card f hf)
      have ha'b' : H.Adj a' b' := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hf
      have hpair : ({φ a', φ b'} : Finset V) = {u, v} := by simpa using hmap
      have hcases : (φ a' = u ∧ φ b' = v) ∨ (φ a' = v ∧ φ b' = u) := by
        have h1 : φ a' ∈ ({u, v} : Finset V) := hpair ▸ mem_insert_self _ _
        have h2 : φ b' ∈ ({u, v} : Finset V) := hpair ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp h1 with h1u | h1v <;> rcases mem_insert.mp h2 with h2u | h2v
        · exact absurd (φ.injective (h1u.trans h2u.symm)) ha'b'.ne
        · exact .inl ⟨h1u, mem_singleton.mp h2v⟩
        · exact .inr ⟨mem_singleton.mp h1v, h2u⟩
        · exact absurd (φ.injective ((mem_singleton.mp h1v).trans (mem_singleton.mp h2v).symm))
            ha'b'.ne
      have hall : ∀ x y : W, H.Adj x y → s(x, y) ≠ s(a', b') → G.Adj (φ x) (φ y) := by
        intro x y hxy hsne
        have hfne : ({x, y} : Finset W) ≠ {a', b'} := fun hEq ↦ hsne (by
          have hx : x ∈ ({a', b'} : Finset W) := hEq ▸ mem_insert_self _ _
          have hy : y ∈ ({a', b'} : Finset W) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hx with rfl | hxb <;> rcases mem_insert.mp hy with rfl | hyb
          · exact absurd rfl hxy.ne
          · rw [mem_singleton.mp hyb]
          · rw [mem_singleton.mp hxb, Sym2.eq_swap]
          · exact absurd ((mem_singleton.mp hxb).trans (mem_singleton.mp hyb).symm) hxy.ne)
        have hmem := hφ {x, y} (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hxy) hfne
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp (by simpa using hmem)
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨a', b', ha'b', φ, ha, hb, fun x y hxy hsne ↦ hall x y hxy hsne⟩
      · exact ⟨b', a', ha'b'.symm, φ, hb, ha, fun x y hxy hsne ↦
          hall x y hxy (by simpa [Sym2.eq_swap] using hsne)⟩
  · constructor <;> intro h
    · exact absurd (((G.bootstrapStep H).toUniformHypergraph).edge_card e h) he2
    · exact absurd ((G.toUniformHypergraph.bootstrapStep H.toUniformHypergraph).edge_card e h) he2

/-- `SimpleGraph.toUniformHypergraph` commutes with every iterate `bootstrapIter`. -/
theorem toUniformHypergraph_bootstrapIter (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    ∀ (t : ℕ) [DecidableRel (G.bootstrapIter H t).Adj],
      (G.bootstrapIter H t).toUniformHypergraph =
        G.toUniformHypergraph.bootstrapIter H.toUniformHypergraph t
  | 0, inst => by
    ext e
    rw [TauCeti.UniformHypergraph.bootstrapIter_zero,
      @SimpleGraph.mem_toUniformHypergraph_edges V _ _ (G.bootstrapIter H 0) inst,
      SimpleGraph.bootstrapIter_zero, SimpleGraph.mem_toUniformHypergraph_edges]
  | t + 1, inst => by
    classical
    let inst_t : DecidableRel (G.bootstrapIter H t).Adj := Classical.decRel _
    have ih := @toUniformHypergraph_bootstrapIter G _ H _ t inst_t
    have hstep := @toUniformHypergraph_bootstrapStep V W _ _ _ _
      (G.bootstrapIter H t) inst_t H _ inst
    rw [TauCeti.UniformHypergraph.bootstrapIter_succ, ← ih]
    exact hstep

/-- The `H`-bootstrap running time of a finite simple graph agrees with the `2`-uniform hypergraph
bootstrap running time of `G.toUniformHypergraph`. -/
theorem bootstrapTime_toUniformHypergraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    G.bootstrapTime H = G.toUniformHypergraph.bootstrapTime H.toUniformHypergraph := by
  classical
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.bootstrapTime_le_iff]
    have hEq := TauCeti.UniformHypergraph.bootstrapTime_le_iff.mp
      (le_rfl : G.toUniformHypergraph.bootstrapTime H.toUniformHypergraph ≤ _)
    let inst1 : DecidableRel (G.bootstrapIter H
      (G.toUniformHypergraph.bootstrapTime H.toUniformHypergraph)).Adj := Classical.decRel _
    let inst2 : DecidableRel (G.bootstrapIter H
      (G.toUniformHypergraph.bootstrapTime H.toUniformHypergraph + 1)).Adj := Classical.decRel _
    rw [← @toUniformHypergraph_bootstrapIter V W _ _ _ _ G _ H _ _ inst1,
        ← @toUniformHypergraph_bootstrapIter V W _ _ _ _ G _ H _ _ inst2] at hEq
    exact toUniformHypergraph_injective hEq
  · rw [TauCeti.UniformHypergraph.bootstrapTime_le_iff]
    have hEq := SimpleGraph.bootstrapTime_le_iff.mp (le_rfl : G.bootstrapTime H ≤ _)
    let inst1 : DecidableRel (G.bootstrapIter H (G.bootstrapTime H)).Adj := Classical.decRel _
    let inst2 : DecidableRel (G.bootstrapIter H (G.bootstrapTime H + 1)).Adj := Classical.decRel _
    rw [← @toUniformHypergraph_bootstrapIter V W _ _ _ _ G _ H _ _ inst1,
        ← @toUniformHypergraph_bootstrapIter V W _ _ _ _ G _ H _ _ inst2]
    exact (congrArg (fun K : SimpleGraph V ↦ @SimpleGraph.toUniformHypergraph V _ _ K
      (Classical.decRel K.Adj)) hEq).trans (toUniformHypergraph_congr _ _)

private def ofUniformHypergraphTwo {n : ℕ} (K : TauCeti.UniformHypergraph 2 (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ K.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [pair_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma toUniformHypergraph_ofUniformHypergraphTwo {n : ℕ}
    (K : TauCeti.UniformHypergraph 2 (Fin n))
    [DecidableRel (ofUniformHypergraphTwo K).Adj] :
    (ofUniformHypergraphTwo K).toUniformHypergraph = K := by
  ext e
  by_cases he2 : #e = 2
  · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨huv, h⟩⟩
  · refine ⟨fun h ↦ absurd ((ofUniformHypergraphTwo K).toUniformHypergraph.edge_card e h) he2,
      fun h ↦ absurd (K.edge_card e h) he2⟩

/-- Exact agreement of extremal `n`-vertex bootstrap running times between `SimpleGraph` and
`2`-uniform hypergraphs. -/
theorem maxBootstrapTime_toUniformHypergraph (H : SimpleGraph W) [DecidableRel H.Adj] (n : ℕ) :
    SimpleGraph.maxBootstrapTime H n =
      TauCeti.UniformHypergraph.maxBootstrapTime H.toUniformHypergraph n := by
  classical
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.maxBootstrapTime_le_iff]
    intro G
    let _ : DecidableRel G.Adj := Classical.decRel _
    rw [bootstrapTime_toUniformHypergraph G H]
    exact TauCeti.UniformHypergraph.bootstrapTime_le_maxBootstrapTime _ _
  · rw [TauCeti.UniformHypergraph.maxBootstrapTime_le_iff]
    intro K
    let G : SimpleGraph (Fin n) := ofUniformHypergraphTwo K
    let _ : DecidableRel G.Adj := Classical.decRel _
    have hGK : G.toUniformHypergraph = K := toUniformHypergraph_ofUniformHypergraphTwo K
    rw [← hGK, ← bootstrapTime_toUniformHypergraph G H]
    exact SimpleGraph.bootstrapTime_le_maxBootstrapTime G H

end GraphBridge

end SimpleGraph
