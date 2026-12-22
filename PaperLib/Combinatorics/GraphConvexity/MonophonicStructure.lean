module

public import PaperLib.Combinatorics.GraphConvexity.Separation
public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
import Mathlib.Data.Finset.Card
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Monophonic Structure: Iterative Hulls, Clique Separators, Frontiers, and Duchet's Theorem

This module develops structural theorems for monophonic (induced-path) convexity on canonical
`SimpleGraph` carriers:

1. **Iterative monophonic hull and induced-subgraph transport**:
   `SimpleGraph.monophonicHull_eq_iUnion_iterate_monophonicStep`,
   `SimpleGraph.mem_monophonicHull_iff_exists_iterate`, induced-subgraph hull equivalence for
   monophonically convex sets (`SimpleGraph.IsMonophonicConvex.monophonicHull_induce_eq`), and
   finite-subgraph realization (`SimpleGraph.exists_finset_mem_monophonicHull_induce`).
2. **Connectedness of convex sets and Gonzalez et al. separator convexity**:
   `SimpleGraph.IsMonophonicConvex.connected_induce` (in a connected graph, every nonempty
   monophonically convex set induces a connected subgraph) and
   `SimpleGraph.IsClique.isMonophonicConvex_union_of_isAntiCompleteBetween` (for any clique `K` and
   union of components `X` of `G - K`, `X ∪ K` is monophonically convex).
3. **Dourado–Protti–Szwarcfiter clique-frontier characterization**:
   `SimpleGraph.isMonophonicConvex_iff_forall_component_isClique_innerFrontier` (a set `C` is
   monophonically convex iff for every connected component `S` of `G - C`, the inner frontier
   `G.innerFrontier C S` is a clique).
4. **Duchet's Carathéodory theorem**:
   `SimpleGraph.hasCaratheodoryBound_monophonicConvexity_two` (on arbitrary, possibly infinite or
   disconnected graphs, `G.monophonicConvexity` has Carathéodory bound `2`) and
   `SimpleGraph.Connected.caratheodoryNumber_monophonicConvexity` (on any connected graph `G`, the
   Carathéodory number of `G.monophonicConvexity` is `1` if `G` is a clique and `2` otherwise).

## Main declarations

- `SimpleGraph.monophonicHull_eq_iUnion_iterate_monophonicStep`
- `SimpleGraph.IsMonophonicConvex.monophonicHull_induce_eq`
- `SimpleGraph.IsMonophonicConvex.connected_induce`
- `SimpleGraph.IsClique.isMonophonicConvex_union_of_isAntiCompleteBetween`
- `SimpleGraph.IsMonophonicConvex.isClique_innerFrontier_of_connected`
- `SimpleGraph.isMonophonicConvex_iff_forall_component_isClique_innerFrontier`
- `SimpleGraph.isMonophonicConvex_compl_of_isClique_innerFrontier`
- `SimpleGraph.Adj.isMonophonicConvex_monophonicHull_pair_union`
- `SimpleGraph.monophonicHull_insert_of_isClique`
- `SimpleGraph.mem_monophonicHull_triple_iff`
- `SimpleGraph.hasCaratheodoryBound_monophonicConvexity_two`
- `SimpleGraph.Connected.isCaratheodoryNumber_monophonicConvexity`
- `SimpleGraph.Connected.caratheodoryNumber_monophonicConvexity`
- `SimpleGraph.Connected.caratheodoryNumber_monophonicConvexity_of_isClique`
- `SimpleGraph.Connected.caratheodoryNumber_monophonicConvexity_of_not_isClique`

## References

* Mohammed Elaroussi, Lhouari Nourine, Simon Vilmin, *Half-space separation in monophonic
  convexity*, arXiv:2404.17564 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Iterative Monophonic Hull and Induced-Subgraph Transport -/

section IterativeHullAndTransport

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma monophonicStep_iterate_mono {k : ℕ} {S T : Set V} (hST : S ⊆ T) :
    (G.monophonicStep^[k]) S ⊆ (G.monophonicStep^[k]) T := by
  induction k generalizing S T with
  | zero => exact hST
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact G.monophonicStep_mono (ih hST)

private lemma subset_monophonicStep_iterate (G : SimpleGraph V) (W : Set V) :
    ∀ k : ℕ, W ⊆ (G.monophonicStep^[k]) W
  | 0 => Set.Subset.rfl
  | k + 1 => by
    simp only [Function.iterate_succ_apply']
    exact (subset_monophonicStep_iterate G W k).trans (G.subset_monophonicStep _)

private lemma monophonicStep_iterate_le {W : Set V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (G.monophonicStep^[k₁]) W ⊆ (G.monophonicStep^[k₂]) W := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact subset_monophonicStep_iterate G ((G.monophonicStep^[k₁]) W) d

/-- The monophonic convex hull `G.monophonicHull W` equals the countable union of iterates
`⋃ k : ℕ, (G.monophonicStep^[k]) W`. -/
theorem monophonicHull_eq_iUnion_iterate_monophonicStep (G : SimpleGraph V) (W : Set V) :
    G.monophonicHull W = ⋃ k : ℕ, (G.monophonicStep^[k]) W := by
  apply Set.Subset.antisymm
  · refine G.monophonicHull_min ?_ ?_
    · exact Set.subset_iUnion (fun k ↦ (G.monophonicStep^[k]) W) 0
    · intro u v hu hv z hz
      obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hu
      obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hv
      let k := max k₁ k₂
      have hu' : u ∈ (G.monophonicStep^[k]) W := monophonicStep_iterate_le (le_max_left k₁ k₂) hk₁
      have hv' : v ∈ (G.monophonicStep^[k]) W := monophonicStep_iterate_le (le_max_right k₁ k₂) hk₂
      refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact mem_monophonicStep_iff.mpr ⟨u, hu', v, hv', hz⟩
  · refine Set.iUnion_subset fun k ↦ ?_
    induction k with
    | zero => exact G.subset_monophonicHull W
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hconv := (G.isMonophonicConvex_monophonicHull W)
      rw [isMonophonicConvex_iff_monophonicStep_eq] at hconv
      calc G.monophonicStep ((G.monophonicStep^[k]) W)
          ⊆ G.monophonicStep (G.monophonicHull W) := G.monophonicStep_mono ih
        _ = G.monophonicHull W := hconv

/-- Membership characterization: `x ∈ G.monophonicHull W` iff `x ∈ (G.monophonicStep^[k]) W` for
some `k : ℕ`. -/
theorem mem_monophonicHull_iff_exists_iterate {W : Set V} {x : V} :
    x ∈ G.monophonicHull W ↔ ∃ k : ℕ, x ∈ (G.monophonicStep^[k]) W := by
  rw [monophonicHull_eq_iUnion_iterate_monophonicStep, Set.mem_iUnion]

/-- An induced graph embedding `f : G ↪g H` pushes forward one-step monophonic closure. -/
theorem image_monophonicStep_subset (f : G ↪g H) (S : Set V) :
    f '' G.monophonicStep S ⊆ H.monophonicStep (f '' S) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨u, hu, v, hv, p, hp, hzp⟩ := mem_monophonicStep_iff.mp hz
  refine mem_monophonicStep_iff.mpr ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩,
    p.map f.toHom, hp.map_embedding f, ?_⟩
  rw [Walk.support_map, List.mem_map]
  exact ⟨z, hzp, rfl⟩

/-- An induced graph embedding `f : G ↪g H` pushes forward `k`-step monophonic closure. -/
theorem image_iterate_monophonicStep_subset (f : G ↪g H) (k : ℕ) (S : Set V) :
    f '' (G.monophonicStep^[k]) S ⊆ (H.monophonicStep^[k]) (f '' S) := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (image_monophonicStep_subset f _).trans (H.monophonicStep_mono ih)

/-- An induced graph embedding `f : G ↪g H` pushes forward monophonic hulls. -/
theorem image_monophonicHull_subset (f : G ↪g H) (S : Set V) :
    f '' G.monophonicHull S ⊆ H.monophonicHull (f '' S) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨k, hk⟩ := mem_monophonicHull_iff_exists_iterate.mp hz
  exact mem_monophonicHull_iff_exists_iterate.mpr
    ⟨k, image_iterate_monophonicStep_subset f k S ⟨z, hk, rfl⟩⟩

/-- Every monophonic interval in `G.induce D` embeds into the monophonic interval of `G`. -/
theorem monophonicInterval_induce_subset (G : SimpleGraph V) (D : Set V) (u v : D) :
    Subtype.val '' (G.induce D).monophonicInterval u v ⊆ G.monophonicInterval u.val v.val := by
  rintro _ ⟨z, ⟨p, hp, hzp⟩, rfl⟩
  let q := p.map (Embedding.induce (G := G) D).toHom
  have hq : q.IsInducedPath := hp.map_embedding (Embedding.induce (G := G) D)
  have hmem : z.val ∈ q.support := by
    change (Embedding.induce (G := G) D).toHom z ∈ q.support
    rw [Walk.support_map, List.mem_map]
    exact ⟨z, hzp, rfl⟩
  exact ⟨q, hq, hmem⟩

/-- Preimage of a monophonically convex set under `Subtype.val : D → V` is monophonically convex
in `G.induce D`. -/
theorem IsMonophonicConvex.induce_preimage {S : Set V} (hS : G.IsMonophonicConvex S) (D : Set V) :
    (G.induce D).IsMonophonicConvex (Subtype.val ⁻¹' S) := by
  intro u v hu hv z hz
  have hz' := monophonicInterval_induce_subset G D u v ⟨z, hz, rfl⟩
  exact hS hu hv hz'

/-- For any `D Y : Set V`, `(G.induce D).monophonicHull (Subtype.val ⁻¹' Y)` projects into
`G.monophonicHull Y`. -/
theorem monophonicHull_induce_subset (G : SimpleGraph V) (D Y : Set V) :
    Subtype.val '' (G.induce D).monophonicHull (Subtype.val ⁻¹' Y) ⊆ G.monophonicHull Y := by
  rintro _ ⟨z, hz, rfl⟩
  exact (G.induce D).monophonicHull_min (fun _ h ↦ G.subset_monophonicHull Y h)
    ((G.isMonophonicConvex_monophonicHull Y).induce_preimage D) hz

private lemma mem_support_induce_of_mem_support {X : Set V} {u v : X} {p : G.Walk u.val v.val}
    (hp : ∀ w ∈ p.support, w ∈ X) {w : V} (hw : w ∈ p.support) :
    (⟨w, hp w hw⟩ : X) ∈ (p.induce X hp).support := by
  have h1 : w ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
    rwa [Walk.map_induce p hp]
  rw [Walk.support_map, List.mem_map] at h1
  obtain ⟨z, hz, hzw⟩ := h1
  exact (Subtype.ext hzw : z = ⟨w, hp w hw⟩) ▸ hz

/-- If `D` is monophonically convex in `G` and `Y ⊆ D`, then the monophonic hull of `Y` in `G`
coincides with the image of its monophonic hull in `G.induce D`. -/
theorem IsMonophonicConvex.monophonicHull_induce_eq {D Y : Set V} (hD : G.IsMonophonicConvex D)
    (hYD : Y ⊆ D) :
    Subtype.val '' (G.induce D).monophonicHull (Subtype.val ⁻¹' Y) = G.monophonicHull Y := by
  apply Set.Subset.antisymm (G.monophonicHull_induce_subset D Y)
  refine G.monophonicHull_min ?_ ?_
  · intro y hy
    exact ⟨⟨y, hYD hy⟩, (G.induce D).subset_monophonicHull _ hy, rfl⟩
  · rintro u v ⟨u', hu', rfl⟩ ⟨v', hv', rfl⟩ z ⟨p, hp, hzp⟩
    have hpD : ∀ w ∈ p.support, w ∈ D := fun w hw ↦
      hD u'.property v'.property (mem_monophonicInterval_iff.mpr ⟨p, hp, hw⟩)
    have hzin : z ∈ D := hpD z hzp
    refine ⟨⟨z, hzin⟩, ((G.induce D).isMonophonicConvex_monophonicHull _) hu' hv' ?_, rfl⟩
    exact ⟨p.induce D hpD, hp.induce hpD, mem_support_induce_of_mem_support hpD hzp⟩

/-- Membership equivalence for hulls in a monophonically convex induced subgraph. -/
theorem IsMonophonicConvex.mem_monophonicHull_induce_iff {D Y : Set V} (hD : G.IsMonophonicConvex D)
    (hYD : Y ⊆ D) {z : V} (hz : z ∈ D) :
    ⟨z, hz⟩ ∈ (G.induce D).monophonicHull (Subtype.val ⁻¹' Y) ↔ z ∈ G.monophonicHull Y := by
  rw [← hD.monophonicHull_induce_eq hYD]
  exact ⟨fun h ↦ ⟨⟨z, hz⟩, h, rfl⟩, fun ⟨w, hw, hwz⟩ ↦ (Subtype.ext hwz : w = ⟨z, hz⟩) ▸ hw⟩

private lemma exists_finset_mem_iterate_monophonicStep_induce (G : SimpleGraph V) (k : ℕ) :
    ∀ {W : Set V} {z : V}, z ∈ (G.monophonicStep^[k]) W →
      ∃ F : Finset V, ∃ hz : z ∈ (F : Set V),
        ⟨z, hz⟩ ∈ ((G.induce (F : Set V)).monophonicStep^[k]) (Subtype.val ⁻¹' (W ∩ F)) := by
  classical
  induction k with
  | zero =>
    intro W z hz
    exact ⟨{z}, Finset.mem_singleton_self z, hz, Finset.mem_singleton_self z⟩
  | succ k ih =>
    intro W z hz
    rw [Function.iterate_succ_apply'] at hz
    obtain ⟨u, hu, v, hv, p, hp, hzp⟩ := mem_monophonicStep_iff.mp hz
    obtain ⟨F₁, huF₁, hu_step⟩ := ih hu
    obtain ⟨F₂, hvF₂, hv_step⟩ := ih hv
    let F : Finset V := F₁ ∪ F₂ ∪ p.support.toFinset
    have hpF : ∀ w ∈ p.support, w ∈ (F : Set V) := fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hw))
    have hF₁ : (F₁ : Set V) ⊆ (F : Set V) := fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hw))
    have hF₂ : (F₂ : Set V) ⊆ (F : Set V) := fun w hw ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hw))
    let f₁ : G.induce (F₁ : Set V) ↪g G.induce (F : Set V) :=
      { toFun := fun x ↦ ⟨x.val, hF₁ x.property⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := Iff.rfl }
    let f₂ : G.induce (F₂ : Set V) ↪g G.induce (F : Set V) :=
      { toFun := fun x ↦ ⟨x.val, hF₂ x.property⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := Iff.rfl }
    have huF : ⟨u, hF₁ huF₁⟩ ∈ ((G.induce (F : Set V)).monophonicStep^[k])
        (Subtype.val ⁻¹' (W ∩ F)) := by
      refine monophonicStep_iterate_mono ?_
        (image_iterate_monophonicStep_subset f₁ k _ ⟨⟨u, huF₁⟩, hu_step, rfl⟩)
      rintro _ ⟨x, ⟨hxW, hxF₁⟩, rfl⟩
      exact ⟨hxW, hF₁ hxF₁⟩
    have hvF : ⟨v, hF₂ hvF₂⟩ ∈ ((G.induce (F : Set V)).monophonicStep^[k])
        (Subtype.val ⁻¹' (W ∩ F)) := by
      refine monophonicStep_iterate_mono ?_
        (image_iterate_monophonicStep_subset f₂ k _ ⟨⟨v, hvF₂⟩, hv_step, rfl⟩)
      rintro _ ⟨x, ⟨hxW, hxF₂⟩, rfl⟩
      exact ⟨hxW, hF₂ hxF₂⟩
    have hzF : z ∈ (F : Set V) := hpF z hzp
    refine ⟨F, hzF, ?_⟩
    rw [Function.iterate_succ_apply']
    refine mem_monophonicStep_iff.mpr ⟨⟨u, hF₁ huF₁⟩, huF, ⟨v, hF₂ hvF₂⟩, hvF,
      p.induce (F : Set V) hpF, hp.induce hpF,
      mem_support_induce_of_mem_support (u := ⟨u, hF₁ huF₁⟩) (v := ⟨v, hF₂ hvF₂⟩) hpF hzp⟩

/-- Any element `z ∈ G.monophonicHull W` is already captured by the monophonic hull of `W ∩ F`
inside `G.induce (F : Set V)` for some finite vertex subset `F : Finset V`. -/
theorem exists_finset_mem_monophonicHull_induce {W : Set V} {z : V}
    (hz : z ∈ G.monophonicHull W) :
    ∃ F : Finset V, ∃ hzF : z ∈ (F : Set V),
      ⟨z, hzF⟩ ∈ (G.induce (F : Set V)).monophonicHull (Subtype.val ⁻¹' (W ∩ F)) := by
  obtain ⟨k, hk⟩ := mem_monophonicHull_iff_exists_iterate.mp hz
  obtain ⟨F, hzF, hstep⟩ := exists_finset_mem_iterate_monophonicStep_induce G k hk
  exact ⟨F, hzF, mem_monophonicHull_iff_exists_iterate.mpr ⟨k, hstep⟩⟩

end IterativeHullAndTransport

/-! ### 2. Connectedness of Convex Sets and Gonzalez–Separator Convexity -/

section ConnectedAndGonzalez

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected simple graph `G`, every nonempty monophonically convex subset `C : Set V`
induces a connected subgraph `G.induce C`. -/
theorem IsMonophonicConvex.connected_induce (hG : G.Connected) {C : Set V}
    (hC : G.IsMonophonicConvex C) (hne : C.Nonempty) : (G.induce C).Connected := by
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, hne.to_subtype⟩
  obtain ⟨p, hp, -⟩ := (hG u.val v.val).exists_isInducedPath_length_eq_dist
  exact reachable_induce_iff.mpr
    ⟨p, fun w hw ↦ hC u.property v.property (mem_monophonicInterval_iff.mpr ⟨p, hp, hw⟩)⟩

/-- **Gonzalez et al. Separator Convexity Lemma** (general component-union form): if `K : Set V`
is a clique in `G` and `X` is anti-complete to `Kᶜ \ X` (in particular, when `X ⊆ Kᶜ` is a
union of connected components of `G - K`), then `X ∪ K` is monophonically convex in `G`. -/
theorem IsClique.isMonophonicConvex_union_of_isAntiCompleteBetween {K X : Set V}
    (hK : G.IsClique K) (hanti : G.IsAntiCompleteBetween X (Kᶜ \ X)) :
    G.IsMonophonicConvex (X ∪ K) := by
  classical
  intro u v hu hv z hz
  by_contra hznot
  obtain ⟨p, hp, hzp⟩ := mem_monophonicInterval_iff.mp hz
  let S : Finset (Fin (p.length + 1)) :=
    Finset.univ.filter fun i ↦ p.getVert i.val ∉ X ∪ K
  obtain ⟨kz, hkz_eq, hkz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
  have hSne : S.Nonempty := ⟨⟨kz, Nat.lt_succ_of_le hkz_le⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hkz_eq, hznot]⟩⟩
  let i₀ := S.min' hSne
  let j₀ := S.max' hSne
  have hi₀_mem : p.getVert i₀.val ∉ X ∪ K := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hj₀_mem : p.getVert j₀.val ∉ X ∪ K := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have hi₀_pos : 0 < i₀.val := by
    by_contra! hle
    have h0 : i₀.val = 0 := by omega
    rw [h0, Walk.getVert_zero] at hi₀_mem
    exact hi₀_mem hu
  have hj₀_lt : j₀.val < p.length := by
    by_contra! hge
    have hl : j₀.val = p.length := by have := j₀.isLt; omega
    rw [hl, Walk.getVert_length] at hj₀_mem
    exact hj₀_mem hv
  have hij : i₀ ≤ j₀ := S.min'_le j₀ (S.max'_mem hSne)
  have ha_mem : p.getVert (i₀.val - 1) ∈ X ∪ K := by
    by_contra hanot
    have hlt := S.min'_le ⟨i₀.val - 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanot⟩)
    have : i₀.val ≤ i₀.val - 1 := hlt
    omega
  have hb_mem : p.getVert (j₀.val + 1) ∈ X ∪ K := by
    by_contra hbnot
    have hle := S.le_max' ⟨j₀.val + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbnot⟩)
    have : j₀.val + 1 ≤ j₀.val := hle
    omega
  have hadj_a : G.Adj (p.getVert (i₀.val - 1)) (p.getVert i₀.val) := by
    have h := p.adj_getVert_succ (i := i₀.val - 1) (by have := i₀.isLt; omega)
    rwa [show i₀.val - 1 + 1 = i₀.val by omega] at h
  have hadj_b : G.Adj (p.getVert j₀.val) (p.getVert (j₀.val + 1)) :=
    p.adj_getVert_succ (i := j₀.val) hj₀_lt
  have haK : p.getVert (i₀.val - 1) ∈ K := ha_mem.elim
    (fun haX ↦ (hanti haX ⟨fun h ↦ hi₀_mem (Or.inr h), fun h ↦ hi₀_mem (Or.inl h)⟩ hadj_a).elim)
    id
  have hbK : p.getVert (j₀.val + 1) ∈ K := hb_mem.elim
    (fun hbX ↦ (hanti hbX ⟨fun h ↦ hj₀_mem (Or.inr h), fun h ↦ hj₀_mem (Or.inl h)⟩
      hadj_b.symm).elim)
    id
  have hab_ne : p.getVert (i₀.val - 1) ≠ p.getVert (j₀.val + 1) := fun heq ↦ by
    have hinj := hp.isPath.getVert_injOn
      (by rw [Set.mem_Iic]; have := i₀.isLt; omega)
      (by rw [Set.mem_Iic]; omega) heq
    have : i₀.val ≤ j₀.val := hij
    omega
  have hadj_ab := hK haK hbK hab_ne
  have hcons := (hp.adj_getVert_iff (by have := i₀.isLt; omega) (by omega)).mp hadj_ab
  have : i₀.val ≤ j₀.val := hij
  omega

/-- **Gonzalez et al. Separator Convexity Lemma** (connected-component union form): for any
clique `K : Set V` and any collection `ℱ` of connected components of `G.induce Kᶜ`, the union
`K ∪ {v | ∃ hv : v ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨v, hv⟩ ∈ ℱ}` is monophonically
convex in `G`. -/
theorem IsClique.isMonophonicConvex_biUnion_components {K : Set V} (hK : G.IsClique K)
    (ℱ : Set (G.induce Kᶜ).ConnectedComponent) :
    G.IsMonophonicConvex
      ({v : V | ∃ hv : v ∉ K, (G.induce Kᶜ).connectedComponentMk ⟨v, hv⟩ ∈ ℱ} ∪ K) := by
  refine hK.isMonophonicConvex_union_of_isAntiCompleteBetween ?_
  rintro a ⟨haK, haF⟩ b ⟨hbK, hbnot⟩ hadj
  have hreach : (G.induce Kᶜ).Reachable ⟨a, haK⟩ ⟨b, hbK⟩ := Adj.reachable (G := G.induce Kᶜ) hadj
  have heq : (G.induce Kᶜ).connectedComponentMk ⟨a, haK⟩ =
      (G.induce Kᶜ).connectedComponentMk ⟨b, hbK⟩ := ConnectedComponent.eq.mpr hreach
  exact hbnot ⟨hbK, heq ▸ haF⟩

/-- For any clique `K` and `K`-full component `C` of `G - K`, `C ∪ K` is monophonically convex. -/
theorem IsFullComponentOf.isMonophonicConvex_union_sep {K C : Set V}
    (hK : G.IsClique K) (hC : G.IsFullComponentOf K C) : G.IsMonophonicConvex (C ∪ K) :=
  hK.isMonophonicConvex_union_of_isAntiCompleteBetween hC.2.2.1

end ConnectedAndGonzalez

/-! ### 3. Dourado–Protti–Szwarcfiter Clique-Frontier Theorem -/

section DouradoFrontier

variable {V : Type*} {G : SimpleGraph V}

private lemma walk_bypass_cycle_lt {x y : V} (p : G.Walk x y) {i j : ℕ}
    (hij : i < j) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    ∃ q : G.Walk x y, q.length < p.length ∧ ∀ w ∈ q.support, w ∈ p.support := by
  let q : G.Walk x y := (p.take i).append ((p.drop j).copy heq.symm rfl)
  refine ⟨q, ?_, fun w hw ↦ ?_⟩
  · simp only [q, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  · rw [Walk.mem_support_append_iff, Walk.support_copy] at hw
    rcases hw with h1 | h2
    · exact (p.isSubwalk_take i).support_subset h1
    · exact (p.isSubwalk_drop j).support_subset h2

private lemma walk_shortcut_edge_lt {x y : V} (p : G.Walk x y) {i j : ℕ}
    (hij : i + 1 < j) (hj : j ≤ p.length)
    (hadj : G.Adj (p.getVert i) (p.getVert j)) :
    ∃ q : G.Walk x y, q.length < p.length ∧ ∀ w ∈ q.support, w ∈ p.support := by
  let q : G.Walk x y := (p.take i).append (Walk.cons hadj (p.drop j))
  refine ⟨q, ?_, fun w hw ↦ ?_⟩
  · simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
    omega
  · rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
    rcases hw with h1 | rfl | h2
    · exact (p.isSubwalk_take i).support_subset h1
    · exact p.getVert_mem_support i
    · exact (p.isSubwalk_drop j).support_subset h2

private lemma isInducedPath_of_min_length_internal {x y : V} {S : Set V}
    (hEx : ∃ n : ℕ, ∃ p : G.Walk x y, p.length = n ∧ ∀ w ∈ p.support, w = x ∨ w = y ∨ w ∈ S) :
    ∃ p : G.Walk x y, p.IsInducedPath ∧ ∀ w ∈ p.support, w = x ∨ w = y ∨ w ∈ S := by
  classical
  obtain ⟨p, hplen, hp_supp⟩ := Nat.find_spec hEx
  refine ⟨p, ?_, hp_supp⟩
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ Fin.ext ?_, fun i j hi hj hadj ↦ ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hqlen, hq_supp⟩ :=
        walk_bypass_cycle_lt p hlt (Nat.le_of_lt_succ j.isLt) hij
      exact Nat.find_min hEx (hplen ▸ hqlen) ⟨q, rfl, fun w hw ↦ hp_supp w (hq_supp w hw)⟩
    · obtain ⟨q, hqlen, hq_supp⟩ :=
        walk_bypass_cycle_lt p hgt (Nat.le_of_lt_succ i.isLt) hij.symm
      exact Nat.find_min hEx (hplen ▸ hqlen) ⟨q, rfl, fun w hw ↦ hp_supp w (hq_supp w hw)⟩
  · by_contra hnot
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hij' : i + 1 < j := by omega
      obtain ⟨q, hqlen, hq_supp⟩ := walk_shortcut_edge_lt p hij' hj hadj
      exact Nat.find_min hEx (hplen ▸ hqlen) ⟨q, rfl, fun w hw ↦ hp_supp w (hq_supp w hw)⟩
    · exact hadj.ne rfl
    · have hji' : j + 1 < i := by omega
      obtain ⟨q, hqlen, hq_supp⟩ := walk_shortcut_edge_lt p hji' hi hadj.symm
      exact Nat.find_min hEx (hplen ▸ hqlen) ⟨q, rfl, fun w hw ↦ hp_supp w (hq_supp w hw)⟩

/-- Forward direction of Dourado–Protti–Szwarcfiter: if `C` is monophonically convex in `G`,
`Disjoint C S`, and `G.induce S` is connected, then the inner frontier `G.innerFrontier C S` is a
clique in `G`. -/
theorem IsMonophonicConvex.isClique_innerFrontier_of_connected {C S : Set V}
    (hC : G.IsMonophonicConvex C) (hdisj : Disjoint C S) (hS : (G.induce S).Connected) :
    G.IsClique (G.innerFrontier C S) := by
  intro x hx y hy hxy
  rw [innerFrontier_eq_inter_externalNeighborSet hdisj] at hx hy
  obtain ⟨hxC, -, s₁, hs₁S, hs₁x⟩ := hx
  obtain ⟨hyC, -, s₂, hs₂S, hs₂y⟩ := hy
  by_contra hnadj
  obtain ⟨q, hq_supp⟩ := reachable_induce_iff.mp (hS.preconnected ⟨s₁, hs₁S⟩ ⟨s₂, hs₂S⟩)
  let r : G.Walk x y := Walk.cons hs₁x.symm ((q.concat hs₂y))
  have hr_supp : ∀ w ∈ r.support, w = x ∨ w = y ∨ w ∈ S := by
    intro w hw
    simp only [r, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hqw | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hq_supp w hqw))
    · exact Or.inr (Or.inl rfl)
  obtain ⟨p, hp, hp_supp⟩ := isInducedPath_of_min_length_internal ⟨r.length, r, rfl, hr_supp⟩
  have hplen : 2 ≤ p.length := by
    by_contra! hlt
    have hp01 : p.length = 0 ∨ p.length = 1 := by omega
    rcases hp01 with h0 | h1
    · exact hxy (Walk.eq_of_length_eq_zero h0)
    · exact hnadj (p.adj_of_length_eq_one h1)
  have hz_supp : p.getVert 1 ∈ p.support := p.getVert_mem_support 1
  have hzC : p.getVert 1 ∈ C := hC hxC hyC (mem_monophonicInterval_iff.mpr ⟨p, hp, hz_supp⟩)
  have hzx : p.getVert 1 ≠ x := fun h ↦ by
    have := (hp.isPath.getVert_eq_start_iff (by omega)).mp h
    omega
  have hzy : p.getVert 1 ≠ y := fun h ↦ by
    have := (hp.isPath.getVert_eq_end_iff (by omega)).mp h
    omega
  rcases hp_supp (p.getVert 1) hz_supp with h | h | hzS
  · exact hzx h
  · exact hzy h
  · exact Set.disjoint_left.mp hdisj hzC hzS

/-- **Dourado–Protti–Szwarcfiter Theorem**: a subset `C : Set V` is monophonically convex in `G` if
and only if for every connected component `c` of `G - C`, the inner frontier
`G.innerFrontier C {v | ∃ hv : v ∉ C, (G.induce Cᶜ).connectedComponentMk ⟨v, hv⟩ = c}` is a clique
in `G`. -/
theorem isMonophonicConvex_iff_forall_component_isClique_innerFrontier (G : SimpleGraph V)
    (C : Set V) :
    G.IsMonophonicConvex C ↔
      ∀ c : (G.induce Cᶜ).ConnectedComponent,
        G.IsClique (G.innerFrontier C
          {v : V | ∃ hv : v ∉ C, (G.induce Cᶜ).connectedComponentMk ⟨v, hv⟩ = c}) := by
  classical
  constructor
  · intro hC c
    let S : Set V := {v : V | ∃ hv : v ∉ C, (G.induce Cᶜ).connectedComponentMk ⟨v, hv⟩ = c}
    have hdisj : Disjoint C S := Set.disjoint_left.mpr fun _ hvC ⟨hvnotC, _⟩ ↦ hvnotC hvC
    have hSconn : (G.induce S).Connected := by
      rw [connected_iff]
      obtain ⟨⟨v, hvC⟩, rfl⟩ := Quot.exists_rep c
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v, hvC, rfl⟩⟩⟩
      have hreach : (G.induce Cᶜ).Reachable ⟨a, ha.1⟩ ⟨b, hb.1⟩ :=
        ConnectedComponent.eq.mp (ha.2.trans hb.2.symm)
      obtain ⟨q⟩ := hreach
      have hwalk : ∀ {x y : (Cᶜ : Set V)} (r : (G.induce Cᶜ).Walk x y),
          (G.induce Cᶜ).connectedComponentMk x =
            (G.induce Cᶜ).connectedComponentMk ⟨v, hvC⟩ →
            ∃ hx : x.val ∈ S, ∃ hy : y.val ∈ S, (G.induce S).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
        intro x y r
        induction r with
        | @nil x =>
          intro hx
          have hx' : x.val ∈ S := ⟨x.property, hx⟩
          exact ⟨hx', hx', Reachable.refl _⟩
        | @cons x y z hxy r ih =>
          intro hx
          have hy : (G.induce Cᶜ).connectedComponentMk y =
              (G.induce Cᶜ).connectedComponentMk ⟨v, hvC⟩ :=
            (ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx
          obtain ⟨hyS, hzS, hrz⟩ := ih hy
          have hx' : x.val ∈ S := ⟨x.property, hx⟩
          have hxyS : (G.induce S).Adj ⟨x.val, hx'⟩ ⟨y.val, hyS⟩ := hxy
          exact ⟨hx', hzS, hxyS.reachable.trans hrz⟩
      obtain ⟨haS, hbS, hqS⟩ := hwalk q ha.2
      exact hqS
    exact hC.isClique_innerFrontier_of_connected hdisj hSconn
  · intro hcli u v hu hv z hz
    by_contra hznot
    obtain ⟨p, hp, hzp⟩ := mem_monophonicInterval_iff.mp hz
    let S₁ : Finset (Fin (p.length + 1)) :=
      Finset.univ.filter fun i ↦ p.getVert i.val ∉ C
    obtain ⟨kz, hkz_eq, hkz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
    have hS₁ne : S₁.Nonempty := ⟨⟨kz, Nat.lt_succ_of_le hkz_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hkz_eq, hznot]⟩⟩
    let i₀ := S₁.min' hS₁ne
    have hi₀_mem : p.getVert i₀.val ∉ C := (Finset.mem_filter.mp (S₁.min'_mem hS₁ne)).2
    have hi₀_pos : 0 < i₀.val := by
      by_contra! hle
      have h0 : i₀.val = 0 := by omega
      rw [h0, Walk.getVert_zero] at hi₀_mem
      exact hi₀_mem hu
    let S₂ : Finset (Fin (p.length + 1)) :=
      Finset.univ.filter fun j ↦ i₀.val < j.val ∧ p.getVert j.val ∈ C
    have hS₂ne : S₂.Nonempty := ⟨Fin.last p.length, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by have := i₀.isLt; simp only [Fin.val_last]; exact ⟨by
        by_contra! hge
        have hl : i₀.val = p.length := by have := i₀.isLt; omega
        rw [hl, Walk.getVert_length] at hi₀_mem
        exact hi₀_mem hv, by simpa using hv⟩⟩⟩
    let j₀ := S₂.min' hS₂ne
    have hj₀_spec := (Finset.mem_filter.mp (S₂.min'_mem hS₂ne)).2
    have hj₀_gt : i₀.val < j₀.val := hj₀_spec.1
    have hj₀_mem : p.getVert j₀.val ∈ C := hj₀_spec.2
    have ha_mem : p.getVert (i₀.val - 1) ∈ C := by
      by_contra hanot
      have hle := S₁.min'_le ⟨i₀.val - 1, by have := i₀.isLt; omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanot⟩)
      have : i₀.val ≤ i₀.val - 1 := hle
      omega
    have hmid_notC : ∀ t, i₀.val ≤ t → t < j₀.val → p.getVert t ∉ C := by
      intro t hti htj htC
      rcases eq_or_lt_of_le hti with rfl | hlt
      · exact hi₀_mem htC
      · have hle := S₂.min'_le ⟨t, by have := j₀.isLt; omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, htC⟩)
        have : j₀.val ≤ t := hle
        omega
    have hreach_step : ∀ t (hti : i₀.val ≤ t) (htj : t < j₀.val),
        (G.induce Cᶜ).Reachable ⟨p.getVert i₀.val, hi₀_mem⟩
          ⟨p.getVert t, hmid_notC t hti htj⟩ := by
      intro t hti htj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hti
      induction d with
      | zero => exact Reachable.refl _
      | succ d ih =>
        have hprev := ih (by omega) (by omega)
        have hadj : (G.induce Cᶜ).Adj
            ⟨p.getVert (i₀.val + d), hmid_notC (i₀.val + d) (by omega) (by omega)⟩
            ⟨p.getVert (i₀.val + d + 1), hmid_notC (i₀.val + d + 1) (by omega) htj⟩ :=
          p.adj_getVert_succ (by have := j₀.isLt; omega)
        exact hprev.trans hadj.reachable
    let c := (G.induce Cᶜ).connectedComponentMk ⟨p.getVert i₀.val, hi₀_mem⟩
    let S : Set V := {w : V | ∃ hw : w ∉ C, (G.induce Cᶜ).connectedComponentMk ⟨w, hw⟩ = c}
    have hi₀S : p.getVert i₀.val ∈ S := ⟨hi₀_mem, rfl⟩
    have hj₁S : p.getVert (j₀.val - 1) ∈ S := by
      refine ⟨hmid_notC (j₀.val - 1) (by omega) (by omega), ?_⟩
      exact (ConnectedComponent.eq.mpr (hreach_step (j₀.val - 1) (by omega) (by omega))).symm
    have hadj_a : G.Adj (p.getVert i₀.val) (p.getVert (i₀.val - 1)) := by
      have h := p.adj_getVert_succ (i := i₀.val - 1) (by have := i₀.isLt; omega)
      rw [show i₀.val - 1 + 1 = i₀.val by omega] at h
      exact h.symm
    have hadj_b : G.Adj (p.getVert (j₀.val - 1)) (p.getVert j₀.val) := by
      have h := p.adj_getVert_succ (i := j₀.val - 1) (by have := j₀.isLt; omega)
      rwa [show j₀.val - 1 + 1 = j₀.val by omega] at h
    have haF : p.getVert (i₀.val - 1) ∈ G.innerFrontier C S :=
      mem_innerFrontier_iff.mpr ⟨ha_mem, Or.inr ⟨p.getVert i₀.val, hi₀S, hadj_a⟩⟩
    have hbF : p.getVert j₀.val ∈ G.innerFrontier C S :=
      mem_innerFrontier_iff.mpr ⟨hj₀_mem, Or.inr ⟨p.getVert (j₀.val - 1), hj₁S, hadj_b⟩⟩
    have hab_ne : p.getVert (i₀.val - 1) ≠ p.getVert j₀.val := fun heq ↦ by
      have hinj := hp.isPath.getVert_injOn
        (by rw [Set.mem_Iic]; have := i₀.isLt; omega)
        (by rw [Set.mem_Iic]; have := j₀.isLt; omega) heq
      omega
    have hadj_ab := hcli c haF hbF hab_ne
    have hcons := (hp.adj_getVert_iff (by have := i₀.isLt; omega)
      (by have := j₀.isLt; omega)).mp hadj_ab
    omega

end DouradoFrontier

/-! ### 4. Duchet's Carathéodory Theorem for Monophonic Convexity -/

section DuchetCaratheodory

variable {V : Type*} {G : SimpleGraph V}

/-- Complement convexity from a clique inner frontier: if `S ⊆ Cᶜ` is anti-complete to
`Cᶜ \ S` and `G.innerFrontier C S` is a clique, then `Sᶜ` is monophonically convex in `G`. -/
theorem isMonophonicConvex_compl_of_isClique_innerFrontier {C S : Set V}
    (hS_sub : S ⊆ Cᶜ) (hS_anti : G.IsAntiCompleteBetween S (Cᶜ \ S))
    (hK : G.IsClique (G.innerFrontier C S)) :
    G.IsMonophonicConvex Sᶜ := by
  let K : Set V := G.innerFrontier C S
  have hS_antiK : G.IsAntiCompleteBetween S (Kᶜ \ S) := by
    intro a haS b ⟨hbK, hbS⟩ hadj
    by_cases hbC : b ∈ C
    · exact hbK (mem_innerFrontier_iff.mpr ⟨hbC, Or.inr ⟨a, haS, hadj⟩⟩)
    · exact hS_anti haS ⟨hbC, hbS⟩ hadj
  have hEq : (Kᶜ \ S) ∪ K = Sᶜ := by
    ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) fun hwK hwS ↦ ?_,
      fun hwS ↦ (em (w ∈ K)).elim Or.inr fun hwK ↦ Or.inl ⟨hwK, hwS⟩⟩
    exact hS_sub hwS (innerFrontier_subset_left G C S hwK)
  rw [← hEq]
  exact hK.isMonophonicConvex_union_of_isAntiCompleteBetween fun a ha b hb hadj ↦ by
    have hbS : b ∈ S := by
      by_contra hbn
      exact hb.2 ⟨hb.1, hbn⟩
    exact hS_antiK hbS ha hadj.symm

private lemma exists_compl_component_data {C : Set V} (hC : G.IsMonophonicConvex C)
    {u : V} (hu : u ∉ C) :
    ∃ S : Set V, u ∈ S ∧ S ⊆ Cᶜ ∧ G.IsAntiCompleteBetween S (Cᶜ \ S) ∧
      G.IsClique (G.innerFrontier C S) := by
  let c := (G.induce Cᶜ).connectedComponentMk ⟨u, hu⟩
  let S : Set V := {w : V | ∃ hw : w ∉ C, (G.induce Cᶜ).connectedComponentMk ⟨w, hw⟩ = c}
  refine ⟨S, ⟨hu, rfl⟩, fun _ h ↦ h.1, ?_, ?_⟩
  · intro a ⟨haC, haEq⟩ b ⟨hbC, hbNeq⟩ hadj
    have hreach : (G.induce Cᶜ).Reachable ⟨a, haC⟩ ⟨b, hbC⟩ := Adj.reachable (G := G.induce Cᶜ) hadj
    exact hbNeq ⟨hbC, (ConnectedComponent.eq.mpr hreach).symm.trans haEq⟩
  · exact (isMonophonicConvex_iff_forall_component_isClique_innerFrontier G C).mp hC c

private lemma monophonicHull_union_compl_component_mem {C S : Set V}
    (hS_sub : S ⊆ Cᶜ) (hS_anti : G.IsAntiCompleteBetween S (Cᶜ \ S))
    (hK : G.IsClique (G.innerFrontier C S)) {X : Set V} {x z : V}
    (hXsub : X ⊆ insert x C) (hzS : z ∈ S) (hz : z ∈ G.monophonicHull X) :
    z ∈ G.monophonicHull (insert x (G.innerFrontier C S)) := by
  let K : Set V := G.innerFrontier C S
  have hS_antiK : G.IsAntiCompleteBetween S (Kᶜ \ S) := by
    intro a haS b ⟨hbK, hbS⟩ hadj
    by_cases hbC : b ∈ C
    · exact hbK (mem_innerFrontier_iff.mpr ⟨hbC, Or.inr ⟨a, haS, hadj⟩⟩)
    · exact hS_anti haS ⟨hbC, hbS⟩ hadj
  have hSc_conv : G.IsMonophonicConvex Sᶜ :=
    isMonophonicConvex_compl_of_isClique_innerFrontier hS_sub hS_anti hK
  let U : Set V := G.monophonicHull (insert x K) ∪ Sᶜ
  have hXK_conv : G.IsMonophonicConvex (G.monophonicHull (insert x K)) :=
    G.isMonophonicConvex_monophonicHull _
  have hXU : X ⊆ U := by
    intro w hw
    rcases hXsub hw with rfl | hwC
    · exact Or.inl (G.subset_monophonicHull _ (Set.mem_insert _ _))
    · exact Or.inr fun hwS ↦ hS_sub hwS hwC
  have hU_conv : G.IsMonophonicConvex U := by
    classical
    intro a b ha hb w hw
    obtain ⟨p, hp, hwp⟩ := mem_monophonicInterval_iff.mp hw
    have hsub : ∀ {u v : V} (q : G.Walk u v), q.IsInducedPath →
        u ∈ Sᶜ → v ∈ G.monophonicHull (insert x K) → ∀ t ∈ q.support, t ∈ U := by
      intro u v q hq huS hvH t ht
      by_cases hvS : v ∈ Sᶜ
      · exact Or.inr (hSc_conv huS hvS (mem_monophonicInterval_iff.mpr ⟨q, hq, ht⟩))
      · let T : Finset (Fin (q.length + 1)) :=
          Finset.univ.filter fun i ↦ q.getVert i.val ∈ Sᶜ
        have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using huS⟩⟩
        let i₀ := T.max' hTne
        have hi₀_mem : q.getVert i₀.val ∈ Sᶜ := (Finset.mem_filter.mp (T.max'_mem hTne)).2
        have hi₀_lt : i₀.val < q.length := by
          by_contra! hge
          have hl : i₀.val = q.length := by have := i₀.isLt; omega
          rw [hl, Walk.getVert_length] at hi₀_mem
          exact hvS hi₀_mem
        have hi₁_mem : q.getVert (i₀.val + 1) ∈ S := by
          by_contra hnot
          have hle := T.le_max' ⟨i₀.val + 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          have : i₀.val + 1 ≤ i₀.val := hle
          omega
        have hadj : G.Adj (q.getVert i₀.val) (q.getVert (i₀.val + 1)) :=
          q.adj_getVert_succ hi₀_lt
        have hi₀K : q.getVert i₀.val ∈ K := by
          by_contra hnotK
          exact hS_antiK hi₁_mem ⟨hnotK, hi₀_mem⟩ hadj.symm
        obtain ⟨kt, hkt_eq, hkt_le⟩ := Walk.mem_support_iff_exists_getVert.mp ht
        rcases le_or_gt kt i₀.val with hle | hgt
        · have hkt_mem : t ∈ (q.take i₀.val).support := by
            have hm := (q.take i₀.val).getVert_mem_support kt
            rwa [q.take_getVert, Nat.min_eq_right hle, hkt_eq] at hm
          exact Or.inr (hSc_conv huS hi₀_mem
            (mem_monophonicInterval_iff.mpr ⟨q.take i₀.val, hq.take i₀.val, hkt_mem⟩))
        · have hd_mem : t ∈ (q.drop i₀.val).support := by
            have hm := (q.drop i₀.val).getVert_mem_support (kt - i₀.val)
            rwa [Walk.drop_getVert, show i₀.val + (kt - i₀.val) = kt by omega, hkt_eq] at hm
          exact Or.inl (hXK_conv (G.subset_monophonicHull _ (Set.mem_insert_of_mem _ hi₀K)) hvH
            (mem_monophonicInterval_iff.mpr ⟨q.drop i₀.val, hq.drop i₀.val, hd_mem⟩))
    rcases ha with haH | haS <;> rcases hb with hbH | hbS
    · exact Or.inl (hXK_conv haH hbH hw)
    · exact hsub p.reverse hp.reverse hbS haH w (by simpa using hwp)
    · exact hsub p hp haS hbH w hwp
    · exact Or.inr (hSc_conv haS hbS hw)
  have hzU : z ∈ U := G.monophonicHull_min hXU hU_conv hz
  exact hzU.elim id fun hzSc ↦ (hzSc hzS).elim

private lemma concat_isInducedPath {u y z : V} {p : G.Walk u y} (hp : p.IsInducedPath)
    (hyz : G.Adj y z) (hz : z ∉ p.support)
    (hno : ∀ j < p.length, ¬ G.Adj (p.getVert j) z) :
    (p.concat hyz).IsInducedPath := by
  rw [Walk.isInducedPath_iff]
  refine ⟨(Walk.isPath_concat hyz).mpr ⟨hp.isPath, hz⟩, fun a ha b hb hadj ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · rw [Walk.edges_concat, List.concat_eq_append]
    exact List.mem_append_left _ (hp.mem_edges_of_adj ha hb hadj)
  · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (hno j hlt hadj).elim
    · rw [Walk.getVert_length, Walk.edges_concat, List.concat_eq_append]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (hno j hlt hadj.symm).elim
    · rw [Walk.getVert_length, Walk.edges_concat, List.concat_eq_append, Sym2.eq_swap]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · exact (hadj.ne rfl).elim

private lemma isMonophonicConvex_inter_union_singleton_of_adj {x y z : V} (hyz : G.Adj y z)
    (hy_not : y ∉ G.monophonicHull {x, z}) (hz_not : z ∉ G.monophonicHull {x, y}) :
    G.IsMonophonicConvex ((G.monophonicHull {x, y} ∩ G.monophonicHull {x, z}) ∪ {y}) := by
  let Hy := G.monophonicHull {x, y}
  let Hz := G.monophonicHull {x, z}
  have hyHy : y ∈ Hy := G.subset_monophonicHull _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hzHz : z ∈ Hz := G.subset_monophonicHull _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hHy_conv : G.IsMonophonicConvex Hy := G.isMonophonicConvex_monophonicHull _
  have hHz_conv : G.IsMonophonicConvex Hz := G.isMonophonicConvex_monophonicHull _
  have hwalk : ∀ {u₀ : V}, u₀ ∈ Hy ∩ Hz → ∀ (q : G.Walk u₀ y), q.IsInducedPath →
      ∀ t ∈ q.support, t ∈ (Hy ∩ Hz) ∪ {y} := by
    intro u₀ ⟨huHy, huHz⟩ q hq t ht
    have hqHy : ∀ w ∈ q.support, w ∈ Hy := fun w hw ↦
      hHy_conv huHy hyHy (mem_monophonicInterval_iff.mpr ⟨q, hq, hw⟩)
    by_cases hlen0 : q.length = 0
    · obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp ht
      have hk0 : k = 0 := by omega
      subst hk0
      rw [← hlen0, Walk.getVert_length]
      exact Or.inr rfl
    · have hlen_pos : 0 < q.length := Nat.pos_of_ne_zero hlen0
      have hno_early : ∀ j, j + 1 < q.length → ¬ G.Adj (q.getVert j) z := by
        intro j hj hadj_jz
        have hjy_ne : q.getVert j ≠ y := fun heq ↦ by
          have := (hq.isPath.getVert_eq_end_iff (by omega)).mp heq
          omega
        have hjy_nadj : ¬ G.Adj (q.getVert j) y := by
          intro hadj
          have hadj' : G.Adj (q.getVert j) (q.getVert q.length) := by
            simpa [q.getVert_length] using hadj
          have := (hq.adj_getVert_iff (i := j) (j := q.length) (by omega) le_rfl).mp hadj'
          omega
        let r : G.Walk (q.getVert j) y := Walk.cons hadj_jz (Walk.cons hyz.symm .nil)
        have hr : r.IsInducedPath :=
          (Walk.isInducedPath_cons_cons_nil_iff hadj_jz hyz.symm).mpr ⟨hjy_ne, hjy_nadj⟩
        exact hz_not (hHy_conv (hqHy _ (q.getVert_mem_support j)) hyHy
          (mem_monophonicInterval_iff.mpr ⟨r, hr, by simp [r]⟩))
      have hz_not_q : z ∉ q.support := fun hm ↦ hz_not (hqHy z hm)
      have hlast : G.Adj (q.getVert (q.length - 1)) z := by
        by_contra hno_last
        have hno_all : ∀ j < q.length, ¬ G.Adj (q.getVert j) z := fun j hj ↦ by
          by_cases hlt : j + 1 < q.length
          · exact hno_early j hlt
          · obtain rfl : j = q.length - 1 := by omega
            exact hno_last
        have hr : (q.concat hyz).IsInducedPath := concat_isInducedPath hq hyz hz_not_q hno_all
        exact hy_not (hHz_conv huHz hzHz
          (mem_monophonicInterval_iff.mpr ⟨q.concat hyz, hr, by simp [Walk.support_concat]⟩))
      let q' := q.take (q.length - 1)
      have hq' : q'.IsInducedPath := hq.take (q.length - 1)
      have hq'_len : q'.length = q.length - 1 := by simp [q']
      have hz_not_q' : z ∉ q'.support := fun hm ↦ hz_not_q ((q.isSubwalk_take _).support_subset hm)
      have hno_q' : ∀ j < q'.length, ¬ G.Adj (q'.getVert j) z := fun j hj ↦ by
        rw [hq'_len] at hj
        rw [q.take_getVert, Nat.min_eq_right (by omega)]
        exact hno_early j (by omega)
      have hr' : (q'.concat hlast).IsInducedPath :=
        concat_isInducedPath hq' hlast hz_not_q' hno_q'
      have hq'_Hz : ∀ w ∈ q'.support, w ∈ Hz := fun w hw ↦
        hHz_conv huHz hzHz (mem_monophonicInterval_iff.mpr
          ⟨q'.concat hlast, hr', by rw [Walk.support_concat]; exact List.mem_append_left _ hw⟩)
      obtain ⟨kt, rfl, hkt⟩ := Walk.mem_support_iff_exists_getVert.mp ht
      rcases eq_or_lt_of_le hkt with rfl | hkt_lt
      · rw [Walk.getVert_length]; exact Or.inr rfl
      · have hkt_mem : q.getVert kt ∈ q'.support := by
          have hm := q'.getVert_mem_support kt
          rwa [q.take_getVert, Nat.min_eq_right (by omega)] at hm
        exact Or.inl ⟨hqHy _ (q.getVert_mem_support kt), hq'_Hz _ hkt_mem⟩
  intro u v hu hv w hw
  obtain ⟨p, hp, hwp⟩ := mem_monophonicInterval_iff.mp hw
  rcases hu with huI | rfl <;> rcases hv with hvI | rfl
  · exact Or.inl ⟨hHy_conv huI.1 hvI.1 hw, hHz_conv huI.2 hvI.2 hw⟩
  · exact hwalk huI p hp w hwp
  · exact hwalk hvI p.reverse hp.reverse w (by simpa using hwp)
  · rw [monophonicInterval_self] at hw
    exact Or.inr hw

/-- For any vertex `x` and adjacent vertices `G.Adj a b`, the union
`G.monophonicHull {x, a} ∪ G.monophonicHull {x, b}` is monophonically convex in `G`. -/
theorem Adj.isMonophonicConvex_monophonicHull_pair_union {x a b : V} (hab : G.Adj a b) :
    G.IsMonophonicConvex (G.monophonicHull {x, a} ∪ G.monophonicHull {x, b}) := by
  let Ha := G.monophonicHull {x, a}
  let Hb := G.monophonicHull {x, b}
  have hHa : G.IsMonophonicConvex Ha := G.isMonophonicConvex_monophonicHull _
  have hHb : G.IsMonophonicConvex Hb := G.isMonophonicConvex_monophonicHull _
  by_cases hbHa : b ∈ Ha
  · have hsub : Hb ⊆ Ha := G.monophonicHull_min
      (Set.insert_subset_iff.mpr ⟨G.subset_monophonicHull _ (Set.mem_insert _ _),
        Set.singleton_subset_iff.mpr hbHa⟩) hHa
    rwa [Set.union_eq_self_of_subset_right hsub]
  · by_cases haHb : a ∈ Hb
    · have hsub : Ha ⊆ Hb := G.monophonicHull_min
        (Set.insert_subset_iff.mpr ⟨G.subset_monophonicHull _ (Set.mem_insert _ _),
          Set.singleton_subset_iff.mpr haHb⟩) hHb
      rwa [Set.union_eq_self_of_subset_left hsub]
    · have hA_conv := isMonophonicConvex_inter_union_singleton_of_adj hab haHb hbHa
      have hB_conv := isMonophonicConvex_inter_union_singleton_of_adj hab.symm hbHa haHb
      have hxa : {x, a} ⊆ (Ha ∩ Hb) ∪ {a} := Set.insert_subset_iff.mpr
        ⟨Or.inl ⟨G.subset_monophonicHull _ (Set.mem_insert _ _),
          G.subset_monophonicHull _ (Set.mem_insert _ _)⟩,
          Set.singleton_subset_iff.mpr (Or.inr rfl)⟩
      have hxb : {x, b} ⊆ (Hb ∩ Ha) ∪ {b} := Set.insert_subset_iff.mpr
        ⟨Or.inl ⟨G.subset_monophonicHull _ (Set.mem_insert _ _),
          G.subset_monophonicHull _ (Set.mem_insert _ _)⟩,
          Set.singleton_subset_iff.mpr (Or.inr rfl)⟩
      have hHa_sub := G.monophonicHull_min hxa hA_conv
      have hHb_sub := G.monophonicHull_min hxb hB_conv
      intro u v hu hv z hz
      rcases hu with huA | huB <;> rcases hv with hvA | hvB
      · exact Or.inl (hHa huA hvA hz)
      · by_cases hvA' : v ∈ Ha
        · exact Or.inl (hHa huA hvA' hz)
        · by_cases huB' : u ∈ Hb
          · exact Or.inr (hHb huB' hvB hz)
          · obtain rfl : u = a := (hHa_sub huA).elim (fun h ↦ (huB' h.2).elim) id
            obtain rfl : v = b := (hHb_sub hvB).elim (fun h ↦ (hvA' h.2).elim) id
            rw [hab.monophonicInterval_eq] at hz
            rcases hz with rfl | rfl
            · exact Or.inl (G.subset_monophonicHull _ (by simp))
            · exact Or.inr (G.subset_monophonicHull _ (by simp))
      · by_cases huA' : u ∈ Ha
        · exact Or.inl (hHa huA' hvA hz)
        · by_cases hvB' : v ∈ Hb
          · exact Or.inr (hHb huB hvB' hz)
          · obtain rfl : u = b := (hHb_sub huB).elim (fun h ↦ (huA' h.2).elim) id
            obtain rfl : v = a := (hHa_sub hvA).elim (fun h ↦ (hvB' h.2).elim) id
            rw [hab.symm.monophonicInterval_eq] at hz
            rcases hz with rfl | rfl
            · exact Or.inr (G.subset_monophonicHull _ (by simp))
            · exact Or.inl (G.subset_monophonicHull _ (by simp))
      · exact Or.inr (hHb huB hvB hz)

/-- For any clique `K : Set V` and vertex `x : V`, the monophonic hull of `insert x K` equals
`insert x (⋃ k ∈ K, G.monophonicHull {x, k})`. -/
theorem monophonicHull_insert_of_isClique {K : Set V} (hK : G.IsClique K) (x : V) :
    G.monophonicHull (insert x K) = insert x (⋃ k ∈ K, G.monophonicHull {x, k}) := by
  apply Set.Subset.antisymm
  · let U : Set V := insert x (⋃ k ∈ K, G.monophonicHull {x, k})
    refine G.monophonicHull_min ?_ ?_
    · rintro y (rfl | hyK)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_biUnion hyK (G.subset_monophonicHull _ (by simp)))
    · change G.IsMonophonicConvex U
      by_cases hKne : K.Nonempty
      · have hU_eq : U = ⋃ k ∈ K, G.monophonicHull {x, k} := by
          obtain ⟨k₀, hk₀⟩ := hKne
          exact Set.insert_eq_of_mem
            (Set.mem_biUnion hk₀ (G.subset_monophonicHull _ (Set.mem_insert _ _)))
        rw [hU_eq]
        intro u v hu hv z hz
        obtain ⟨k₁, hk₁, hu₁⟩ := Set.mem_iUnion₂.mp hu
        obtain ⟨k₂, hk₂, hv₂⟩ := Set.mem_iUnion₂.mp hv
        by_cases h12 : k₁ = k₂
        · subst h12
          exact Set.mem_biUnion hk₁ (G.isMonophonicConvex_monophonicHull _ hu₁ hv₂ hz)
        · have hadj : G.Adj k₁ k₂ := hK hk₁ hk₂ h12
          rcases hadj.isMonophonicConvex_monophonicHull_pair_union (x := x)
              (Or.inl hu₁) (Or.inr hv₂) hz with hz1 | hz2
          · exact Set.mem_biUnion hk₁ hz1
          · exact Set.mem_biUnion hk₂ hz2
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        have hU_eq : U = {x} := by simp [U, hKne]
        rw [hU_eq]
        exact G.isMonophonicConvex_singleton x
  · refine Set.insert_subset_iff.mpr
      ⟨G.subset_monophonicHull _ (Set.mem_insert _ _), Set.iUnion₂_subset fun k hk ↦ ?_⟩
    exact G.monophonicHull_mono (Set.insert_subset_iff.mpr
      ⟨Set.mem_insert _ _, Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ hk)⟩)

private lemma hull_union_pair_clique_convex (G : SimpleGraph V) (a k₁ k₂ : V)
    (h12 : k₁ = k₂ ∨ G.Adj k₁ k₂) :
    G.IsMonophonicConvex (G.monophonicHull {a, k₁} ∪ G.monophonicHull {a, k₂}) := by
  rcases h12 with rfl | hadj
  · simp [G.isMonophonicConvex_monophonicHull]
  · exact hadj.isMonophonicConvex_monophonicHull_pair_union

private lemma extract_frontier_pair_in_convex {C₁ C₂ S₁ : Set V}
    (hC₂ : G.IsMonophonicConvex C₂) (hS₁_sub : S₁ ⊆ C₁ᶜ)
    (hS₁_anti : G.IsAntiCompleteBetween S₁ (C₁ᶜ \ S₁))
    (hK₁ : G.IsClique (G.innerFrontier C₁ S₁))
    {a b u : V} (haC₂ : a ∈ C₂) (hbC₂ : b ∈ C₂) (hbC₁ : b ∈ C₁)
    (hu : u ∈ G.monophonicHull {a, b}) (huS₁ : u ∈ S₁) (hua : u ≠ a) :
    ∃ k ∈ G.innerFrontier C₁ S₁ ∩ C₂, u ∈ G.monophonicHull {a, k} := by
  have hSc : G.IsMonophonicConvex S₁ᶜ :=
    isMonophonicConvex_compl_of_isClique_innerFrontier hS₁_sub hS₁_anti hK₁
  have haS₁ : a ∈ S₁ := by
    by_contra haSc
    have hbSc : b ∈ S₁ᶜ := fun hbS ↦ hS₁_sub hbS hbC₁
    exact (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨haSc,
      Set.singleton_subset_iff.mpr hbSc⟩) hSc hu) huS₁
  have huC₂ : u ∈ C₂ := G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨haC₂,
    Set.singleton_subset_iff.mpr hbC₂⟩) hC₂ hu
  let H := G.induce C₂
  let C₁' : Set C₂ := Subtype.val ⁻¹' C₁
  let S₁' : Set C₂ := Subtype.val ⁻¹' S₁
  have hS₁'_sub : S₁' ⊆ C₁'ᶜ := fun _ hx ↦ hS₁_sub hx
  have hS₁'_anti : H.IsAntiCompleteBetween S₁' (C₁'ᶜ \ S₁') :=
    fun _ hx _ hy hadj ↦ hS₁_anti hx hy hadj
  have hK₁'_sub : ∀ k' : C₂, k' ∈ H.innerFrontier C₁' S₁' → k'.val ∈ G.innerFrontier C₁ S₁ := by
    intro k' hk'
    rw [mem_innerFrontier_iff] at hk' ⊢
    refine ⟨hk'.1, hk'.2.elim (fun h ↦ Or.inl h) fun ⟨s, hs, hadj⟩ ↦ Or.inr ⟨s.val, hs, hadj⟩⟩
  have hK₁' : H.IsClique (H.innerFrontier C₁' S₁') := fun x hx y hy hxy ↦
    hK₁ (hK₁'_sub x hx) (hK₁'_sub y hy) (Subtype.coe_ne_coe.mpr hxy)
  have huH : (⟨u, huC₂⟩ : C₂) ∈ H.monophonicHull (Subtype.val ⁻¹' {a, b}) :=
    (hC₂.mem_monophonicHull_induce_iff (Set.insert_subset_iff.mpr ⟨haC₂,
      Set.singleton_subset_iff.mpr hbC₂⟩) huC₂).mpr hu
  have hXsub : Subtype.val ⁻¹' {a, b} ⊆ insert (⟨a, haC₂⟩ : C₂) C₁' := by
    rintro ⟨w, hwC₂⟩ (rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hbC₁
  have huHK : (⟨u, huC₂⟩ : C₂) ∈
      H.monophonicHull (insert (⟨a, haC₂⟩ : C₂) (H.innerFrontier C₁' S₁')) :=
    monophonicHull_union_compl_component_mem hS₁'_sub hS₁'_anti hK₁' hXsub huS₁ huH
  rw [monophonicHull_insert_of_isClique hK₁' ⟨a, haC₂⟩] at huHK
  rcases huHK with heq | hmem
  · exact (hua (congrArg Subtype.val heq)).elim
  · obtain ⟨k', hk', huk'⟩ := Set.mem_iUnion₂.mp hmem
    refine ⟨k'.val, ⟨hK₁'_sub k' hk', k'.property⟩, ?_⟩
    refine G.monophonicHull_induce_subset C₂ {a, k'.val} ⟨⟨u, huC₂⟩, ?_, rfl⟩
    refine H.monophonicHull_mono ?_ huk'
    rintro w (rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl

private lemma triple_contradiction_ordered {a b c u v w : V}
    (hw_not : w ∉ G.monophonicHull {a, b} ∪ G.monophonicHull {a, c} ∪ G.monophonicHull {b, c})
    (hu : u ∈ G.monophonicHull {a, b}) (hv : v ∈ G.monophonicHull {a, c})
    (huCa : u ∉ G.monophonicHull {b, c})
    (hw_uv : w ∈ G.monophonicInterval u v) : False := by
  classical
  let Ca := G.monophonicHull {b, c}
  let Cb := G.monophonicHull {a, c}
  let Cc := G.monophonicHull {a, b}
  have hCa : G.IsMonophonicConvex Ca := G.isMonophonicConvex_monophonicHull _
  have hCb : G.IsMonophonicConvex Cb := G.isMonophonicConvex_monophonicHull _
  have hCc : G.IsMonophonicConvex Cc := G.isMonophonicConvex_monophonicHull _
  have hwCc : w ∉ Cc := fun h ↦ hw_not (Or.inl (Or.inl h))
  have hwCb : w ∉ Cb := fun h ↦ hw_not (Or.inl (Or.inr h))
  have hwCa : w ∉ Ca := fun h ↦ hw_not (Or.inr h)
  have huCb : u ∉ Cb := fun hu_in ↦ hwCb (hCb hu_in hv hw_uv)
  have hvCc : v ∉ Cc := fun hv_in ↦ hwCc (hCc hu hv_in hw_uv)
  have haCc : a ∈ Cc := G.subset_monophonicHull _ (by simp)
  have hbCc : b ∈ Cc := G.subset_monophonicHull _ (by simp)
  have haCb : a ∈ Cb := G.subset_monophonicHull _ (by simp)
  have hcCb : c ∈ Cb := G.subset_monophonicHull _ (by simp)
  have hbCa : b ∈ Ca := G.subset_monophonicHull _ (by simp)
  have hcCa : c ∈ Ca := G.subset_monophonicHull _ (by simp)
  have hua : u ≠ a := fun h ↦ huCb (h ▸ haCb)
  have hub : u ≠ b := fun h ↦ huCa (by rw [h]; exact hbCa)
  have hva : v ≠ a := fun h ↦ hvCc (h ▸ haCc)
  obtain ⟨Sa, huSa, hSa_sub, hSa_anti, hKa⟩ := exists_compl_component_data hCa huCa
  obtain ⟨Sb, huSb, hSb_sub, hSb_anti, hKb⟩ := exists_compl_component_data hCb huCb
  have hSac : G.IsMonophonicConvex Saᶜ :=
    isMonophonicConvex_compl_of_isClique_innerFrontier hSa_sub hSa_anti hKa
  have hSbc : G.IsMonophonicConvex Sbᶜ :=
    isMonophonicConvex_compl_of_isClique_innerFrontier hSb_sub hSb_anti hKb
  obtain ⟨k₁, ⟨hk₁Ka, hk₁Cc⟩, huk₁⟩ :=
    extract_frontier_pair_in_convex hCc hSa_sub hSa_anti hKa haCc hbCc hbCa hu huSa hua
  obtain ⟨r₁, ⟨hr₁Kb, hr₁Cc⟩, hur₁⟩ :=
    extract_frontier_pair_in_convex hCc hSb_sub hSb_anti hKb hbCc haCc haCb
      (by rwa [Set.pair_comm] at hu) huSb hub
  by_cases hvSa : v ∈ Sa
  · obtain ⟨k₂, ⟨hk₂Ka, hk₂Cb⟩, hvk₂⟩ :=
      extract_frontier_pair_in_convex hCb hSa_sub hSa_anti hKa haCb hcCb hcCa hv hvSa hva
    have h12 : k₁ = k₂ ∨ G.Adj k₁ k₂ := or_iff_not_imp_left.mpr (hKa hk₁Ka hk₂Ka)
    have hconv := hull_union_pair_clique_convex G a k₁ k₂ h12
    rcases hconv (Or.inl huk₁) (Or.inr hvk₂) hw_uv with hw1 | hw2
    · exact hwCc (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨haCc,
        Set.singleton_subset_iff.mpr hk₁Cc⟩) hCc hw1)
    · exact hwCb (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨haCb,
        Set.singleton_subset_iff.mpr hk₂Cb⟩) hCb hw2)
  · have hvSb : v ∉ Sb := fun h ↦ hSb_sub h hv
    obtain ⟨p, hp, hwp⟩ := mem_monophonicInterval_iff.mp hw_uv
    obtain ⟨kz, hkz_eq, hkz_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
    let Ta : Finset (Fin (p.length + 1)) := Finset.univ.filter fun i ↦ p.getVert i.val ∉ Sa
    have hTa_ne : Ta.Nonempty := ⟨Fin.last p.length, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using hvSa⟩⟩
    let ja := Ta.min' hTa_ne
    have hja_mem : p.getVert ja.val ∉ Sa := (Finset.mem_filter.mp (Ta.min'_mem hTa_ne)).2
    have hja_pos : 0 < ja.val := by
      by_contra! hle
      have h0 : ja.val = 0 := by omega
      rw [h0, Walk.getVert_zero] at hja_mem
      exact hja_mem huSa
    have hja1_mem : p.getVert (ja.val - 1) ∈ Sa := by
      by_contra hnot
      have hle := Ta.min'_le ⟨ja.val - 1, by have := ja.isLt; omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      have : ja.val ≤ ja.val - 1 := hle
      omega
    have hja_adj : G.Adj (p.getVert (ja.val - 1)) (p.getVert ja.val) := by
      have h := p.adj_getVert_succ (i := ja.val - 1) (by have := ja.isLt; omega)
      rwa [show ja.val - 1 + 1 = ja.val by omega] at h
    have hka_mem : p.getVert ja.val ∈ G.innerFrontier Ca Sa := by
      by_cases hC : p.getVert ja.val ∈ Ca
      · exact mem_innerFrontier_iff.mpr ⟨hC, Or.inr ⟨p.getVert (ja.val - 1), hja1_mem, hja_adj⟩⟩
      · exact (hSa_anti hja1_mem ⟨hC, hja_mem⟩ hja_adj).elim
    have hdrop_Sa : ∀ t, ja.val ≤ t → t ≤ p.length → p.getVert t ∉ Sa := by
      intro t hjt htl
      have hm : p.getVert t ∈ (p.drop ja.val).support := by
        have hg := (p.drop ja.val).getVert_mem_support (t - ja.val)
        rwa [Walk.drop_getVert, show ja.val + (t - ja.val) = t by omega] at hg
      have he1 : p.getVert ja.val ∈ Saᶜ := hja_mem
      exact hSac he1 hvSa (mem_monophonicInterval_iff.mpr ⟨p.drop ja.val, hp.drop ja.val, hm⟩)
    let Tb : Finset (Fin (p.length + 1)) := Finset.univ.filter fun i ↦ p.getVert i.val ∉ Sb
    have hTb_ne : Tb.Nonempty := ⟨Fin.last p.length, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using hvSb⟩⟩
    let jb := Tb.min' hTb_ne
    have hjb_mem : p.getVert jb.val ∉ Sb := (Finset.mem_filter.mp (Tb.min'_mem hTb_ne)).2
    have hjb_pos : 0 < jb.val := by
      by_contra! hle
      have h0 : jb.val = 0 := by omega
      rw [h0, Walk.getVert_zero] at hjb_mem
      exact hjb_mem huSb
    have hjb1_mem : p.getVert (jb.val - 1) ∈ Sb := by
      by_contra hnot
      have hle := Tb.min'_le ⟨jb.val - 1, by have := jb.isLt; omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      have : jb.val ≤ jb.val - 1 := hle
      omega
    have hjb_adj : G.Adj (p.getVert (jb.val - 1)) (p.getVert jb.val) := by
      have h := p.adj_getVert_succ (i := jb.val - 1) (by have := jb.isLt; omega)
      rwa [show jb.val - 1 + 1 = jb.val by omega] at h
    have hlb_mem : p.getVert jb.val ∈ G.innerFrontier Cb Sb := by
      by_cases hC : p.getVert jb.val ∈ Cb
      · exact mem_innerFrontier_iff.mpr ⟨hC, Or.inr ⟨p.getVert (jb.val - 1), hjb1_mem, hjb_adj⟩⟩
      · exact (hSb_anti hjb1_mem ⟨hC, hjb_mem⟩ hjb_adj).elim
    have hdrop_Sb : ∀ t, jb.val ≤ t → t ≤ p.length → p.getVert t ∉ Sb := by
      intro t hjt htl
      have hm : p.getVert t ∈ (p.drop jb.val).support := by
        have hg := (p.drop jb.val).getVert_mem_support (t - jb.val)
        rwa [Walk.drop_getVert, show jb.val + (t - jb.val) = t by omega] at hg
      have he1 : p.getVert jb.val ∈ Sbᶜ := hjb_mem
      exact hSbc he1 hvSb (mem_monophonicInterval_iff.mpr ⟨p.drop jb.val, hp.drop jb.val, hm⟩)
    have hkz_lt_jb : kz < jb.val := by
      by_contra! hge
      have hm : w ∈ (p.drop jb.val).support := by
        have hg := (p.drop jb.val).getVert_mem_support (kz - jb.val)
        rwa [Walk.drop_getVert, show jb.val + (kz - jb.val) = kz by omega, hkz_eq] at hg
      have hlbCb : p.getVert jb.val ∈ Cb := innerFrontier_subset_left G Cb Sb hlb_mem
      exact hwCb (hCb hlbCb hv (mem_monophonicInterval_iff.mpr ⟨p.drop jb.val, hp.drop jb.val, hm⟩))
    rcases le_or_gt ja.val jb.val with hjab | hjba
    · have hl_notSa : p.getVert jb.val ∉ Sa := hdrop_Sa jb.val hjab (Nat.le_of_lt_succ jb.isLt)
      have hr₁Sa : r₁ ∈ Sa := by
        by_contra hr₁not
        have hbnot : b ∉ Sa := fun h ↦ hSa_sub h hbCa
        exact (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨hbnot,
          Set.singleton_subset_iff.mpr hr₁not⟩) hSac hur₁) huSa
      have hne_rl : r₁ ≠ p.getVert jb.val := fun h ↦ hl_notSa (h ▸ hr₁Sa)
      have hadj_rl : G.Adj r₁ (p.getVert jb.val) := hKb hr₁Kb hlb_mem hne_rl
      have hl_Ka : p.getVert jb.val ∈ G.innerFrontier Ca Sa := by
        by_cases hC : p.getVert jb.val ∈ Ca
        · exact mem_innerFrontier_iff.mpr ⟨hC, Or.inr ⟨r₁, hr₁Sa, hadj_rl⟩⟩
        · exact (hSa_anti hr₁Sa ⟨hC, hl_notSa⟩ hadj_rl).elim
      have hw_ul : w ∈ G.monophonicInterval u (p.getVert jb.val) := by
        have hm : w ∈ (p.take jb.val).support := by
          have hg := (p.take jb.val).getVert_mem_support kz
          rwa [p.take_getVert, Nat.min_eq_right (le_of_lt hkz_lt_jb), hkz_eq] at hg
        exact mem_monophonicInterval_iff.mpr ⟨p.take jb.val, hp.take jb.val, hm⟩
      have hconv := hull_union_pair_clique_convex G b r₁ (p.getVert jb.val) (Or.inr hadj_rl)
      rcases hconv (Or.inl hur₁) (Or.inr (G.subset_monophonicHull _ (by simp))) hw_ul with
        hw1 | hw2
      · exact hwCc (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨hbCc,
          Set.singleton_subset_iff.mpr hr₁Cc⟩) hCc hw1)
      · exact hwCa (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨hbCa,
          Set.singleton_subset_iff.mpr (innerFrontier_subset_left G Ca Sa hl_Ka)⟩) hCa hw2)
    · have hk_notSb : p.getVert ja.val ∉ Sb :=
        hdrop_Sb ja.val (le_of_lt hjba) (Nat.le_of_lt_succ ja.isLt)
      have hk₁Sb : k₁ ∈ Sb := by
        by_contra hk₁not
        have hanot : a ∉ Sb := fun h ↦ hSb_sub h haCb
        exact (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨hanot,
          Set.singleton_subset_iff.mpr hk₁not⟩) hSbc huk₁) huSb
      have hne_kk : k₁ ≠ p.getVert ja.val := fun h ↦ hk_notSb (h ▸ hk₁Sb)
      have hadj_kk : G.Adj k₁ (p.getVert ja.val) := hKa hk₁Ka hka_mem hne_kk
      have hk_Kb : p.getVert ja.val ∈ G.innerFrontier Cb Sb := by
        by_cases hC : p.getVert ja.val ∈ Cb
        · exact mem_innerFrontier_iff.mpr ⟨hC, Or.inr ⟨k₁, hk₁Sb, hadj_kk⟩⟩
        · exact (hSb_anti hk₁Sb ⟨hC, hk_notSb⟩ hadj_kk).elim
      have hw_uk : w ∈ G.monophonicInterval u (p.getVert ja.val) := by
        have hm : w ∈ (p.take ja.val).support := by
          have hg := (p.take ja.val).getVert_mem_support kz
          rwa [p.take_getVert, Nat.min_eq_right (le_of_lt (hkz_lt_jb.trans hjba)), hkz_eq] at hg
        exact mem_monophonicInterval_iff.mpr ⟨p.take ja.val, hp.take ja.val, hm⟩
      have hconv := hull_union_pair_clique_convex G a k₁ (p.getVert ja.val) (Or.inr hadj_kk)
      rcases hconv (Or.inl huk₁) (Or.inr (G.subset_monophonicHull _ (by simp))) hw_uk with
        hw1 | hw2
      · exact hwCc (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨haCc,
          Set.singleton_subset_iff.mpr hk₁Cc⟩) hCc hw1)
      · exact hwCb (G.monophonicHull_min (Set.insert_subset_iff.mpr ⟨haCb,
          Set.singleton_subset_iff.mpr (innerFrontier_subset_left G Cb Sb hk_Kb)⟩) hCb hw2)

/-- Any element in the monophonic hull of a triple `{a, b, c}` already belongs to the
monophonic hull of one of its three pairs `{a, b}`, `{a, c}`, or `{b, c}`. -/
theorem mem_monophonicHull_triple_iff (G : SimpleGraph V) (a b c z : V) :
    z ∈ G.monophonicHull {a, b, c} ↔
      z ∈ G.monophonicHull {a, b} ∨ z ∈ G.monophonicHull {a, c} ∨ z ∈ G.monophonicHull {b, c} := by
  classical
  constructor
  · intro hz
    by_contra hznot
    let U : Set V := G.monophonicHull {a, b} ∪ G.monophonicHull {a, c} ∪ G.monophonicHull {b, c}
    have hzU : z ∉ U := fun h ↦ hznot (by simpa [U, or_assoc] using h)
    have hEx : ∃ n : ℕ, ∃ w ∈ (G.monophonicStep^[n]) {a, b, c}, w ∉ U := by
      obtain ⟨n, hn⟩ := mem_monophonicHull_iff_exists_iterate.mp hz
      exact ⟨n, z, hn, hzU⟩
    obtain ⟨w, hw_step, hwU⟩ := Nat.find_spec hEx
    rcases hn : Nat.find hEx with _ | m
    · rw [hn, Function.iterate_zero_apply] at hw_step
      refine hwU ?_
      rcases hw_step with rfl | rfl | rfl
      · exact Or.inl (Or.inl (G.subset_monophonicHull _ (by simp)))
      · exact Or.inl (Or.inl (G.subset_monophonicHull _ (by simp)))
      · exact Or.inr (G.subset_monophonicHull _ (by simp))
    · rw [hn, Function.iterate_succ_apply'] at hw_step
      obtain ⟨u, hu_m, v, hv_m, hw_uv⟩ := mem_monophonicStep_iff.mp hw_step
      have huU : u ∈ U := by
        by_contra hu_not
        exact Nat.find_min hEx (hn ▸ Nat.lt_succ_self m) ⟨u, hu_m, hu_not⟩
      have hvU : v ∈ U := by
        by_contra hv_not
        exact Nat.find_min hEx (hn ▸ Nat.lt_succ_self m) ⟨v, hv_m, hv_not⟩
      have run_pair : ∀ {x y t u₀ v₀ : V},
          w ∉ G.monophonicHull {x, y} ∪ G.monophonicHull {x, t} ∪ G.monophonicHull {y, t} →
          u₀ ∈ G.monophonicHull {x, y} → v₀ ∈ G.monophonicHull {x, t} →
          w ∈ G.monophonicInterval u₀ v₀ → False := by
        intro x y t u₀ v₀ hw' hu' hv' huv'
        by_cases hu_yt : u₀ ∈ G.monophonicHull {y, t}
        · have hv_yt : v₀ ∉ G.monophonicHull {y, t} := fun h ↦
            hw' (Or.inr ((G.isMonophonicConvex_monophonicHull {y, t}) hu_yt h huv'))
          exact triple_contradiction_ordered (a := x) (b := t) (c := y)
            (fun h ↦ hw' <| by
              rcases h with (h | h) | h
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Set.pair_comm t y ▸ h))
            hv' hu' (fun h ↦ hv_yt (Set.pair_comm t y ▸ h)) (monophonicInterval_comm G u₀ v₀ ▸ huv')
        · exact triple_contradiction_ordered hw' hu' hv' hu_yt huv'
      rcases huU with (huab | huac) | hubc <;> rcases hvU with (hvab | hvac) | hvbc
      · exact hwU (Or.inl (Or.inl ((G.isMonophonicConvex_monophonicHull {a, b}) huab hvab hw_uv)))
      · exact run_pair (x := a) (y := b) (t := c) hwU huab hvac hw_uv
      · exact run_pair (x := b) (y := a) (t := c)
          (by simpa [U, Set.pair_comm, or_comm, or_left_comm, or_assoc] using hwU)
          (Set.pair_comm a b ▸ huab) hvbc hw_uv
      · exact run_pair (x := a) (y := c) (t := b)
          (by simpa [U, Set.pair_comm, or_comm, or_left_comm, or_assoc] using hwU)
          huac hvab hw_uv
      · exact hwU (Or.inl (Or.inr ((G.isMonophonicConvex_monophonicHull {a, c}) huac hvac hw_uv)))
      · exact run_pair (x := c) (y := a) (t := b)
          (by simpa [U, Set.pair_comm, or_comm, or_left_comm, or_assoc] using hwU)
          (Set.pair_comm a c ▸ huac) (Set.pair_comm b c ▸ hvbc) hw_uv
      · exact run_pair (x := b) (y := c) (t := a)
          (by simpa [U, Set.pair_comm, or_comm, or_left_comm, or_assoc] using hwU)
          hubc (Set.pair_comm a b ▸ hvab) hw_uv
      · exact run_pair (x := c) (y := b) (t := a)
          (by simpa [U, Set.pair_comm, or_comm, or_left_comm, or_assoc] using hwU)
          (Set.pair_comm b c ▸ hubc) (Set.pair_comm a c ▸ hvac) hw_uv
      · exact hwU (Or.inr ((G.isMonophonicConvex_monophonicHull {b, c}) hubc hvbc hw_uv))
  · rintro (h | h | h)
    · exact G.monophonicHull_mono (by rintro _ (rfl | rfl) <;> simp) h
    · exact G.monophonicHull_mono (by rintro _ (rfl | rfl) <;> simp) h
    · exact G.monophonicHull_mono (by rintro _ (rfl | rfl) <;> simp) h

/-- Finite Carathéodory theorem for monophonic convexity: if `z ∈ G.monophonicHull (F : Set V)`
for a `Finset V`, then `z ∈ G.monophonicHull (s : Set V)` for some `s ⊆ F` with `s.card ≤ 2`. -/
theorem caratheodory_monophonicHull_finset (G : SimpleGraph V) (F : Finset V) {z : V}
    (hz : z ∈ G.monophonicHull (F : Set V)) :
    ∃ s ⊆ F, s.card ≤ 2 ∧ z ∈ G.monophonicHull (s : Set V) := by
  classical
  induction hcard : F.card using Nat.strong_induction_on generalizing F z with
  | ind n ih =>
    by_cases hle2 : F.card ≤ 2
    · exact ⟨F, Finset.Subset.rfl, hle2, hz⟩
    · have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxF⟩ := hFne
      let F' := F.erase x
      have hcard' : F'.card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hxF
      let C : Set V := G.monophonicHull (F' : Set V)
      by_cases hzC : z ∈ C
      · obtain ⟨s, hsF', hscard, hzs⟩ := ih F'.card hcard' F' hzC rfl
        exact ⟨s, hsF'.trans (Finset.erase_subset x F), hscard, hzs⟩
      · obtain ⟨S, hzS, hS_sub, hS_anti, hK⟩ :=
          exists_compl_component_data (G.isMonophonicConvex_monophonicHull _) hzC
        have hXsub : (F : Set V) ⊆ insert x C := by
          intro w hw
          by_cases hwx : w = x
          · exact hwx ▸ Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (G.subset_monophonicHull _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwx, hw⟩)))
        have hzHK : z ∈ G.monophonicHull (insert x (G.innerFrontier C S)) :=
          monophonicHull_union_compl_component_mem hS_sub hS_anti hK hXsub hzS hz
        rw [monophonicHull_insert_of_isClique hK x] at hzHK
        rcases hzHK with rfl | hmem
        · exact ⟨{z}, Finset.singleton_subset_iff.mpr hxF, by simp,
            G.subset_monophonicHull _ (by simp)⟩
        · obtain ⟨k, hkK, hzk⟩ := Set.mem_iUnion₂.mp hmem
          have hkC : k ∈ C := innerFrontier_subset_left G C S hkK
          obtain ⟨s', hs'F', hs'card, hks'⟩ := ih F'.card hcard' F' hkC rfl
          have hsub_hull : G.monophonicHull {x, k} ⊆
              G.monophonicHull (insert x (s' : Set V)) := by
            refine G.monophonicHull_min ?_ (G.isMonophonicConvex_monophonicHull _)
            refine Set.insert_subset_iff.mpr ⟨G.subset_monophonicHull _ (Set.mem_insert _ _), ?_⟩
            exact Set.singleton_subset_iff.mpr
              (G.monophonicHull_mono (Set.subset_insert x _) hks')
          have hz_ins := hsub_hull hzk
          by_cases h1 : s'.card ≤ 1
          · refine ⟨insert x s', Finset.insert_subset_iff.mpr
              ⟨hxF, hs'F'.trans (Finset.erase_subset x F)⟩, ?_, ?_⟩
            · exact (Finset.card_insert_le x s').trans (by omega)
            · simpa only [Finset.coe_insert] using hz_ins
          · have hs'2 : s'.card = 2 := by omega
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs'2
            have haF : a ∈ F := (Finset.erase_subset x F) (hs'F' (by simp))
            have hbF : b ∈ F := (Finset.erase_subset x F) (hs'F' (by simp))
            have hzeq : ({x, a, b} : Set V) = insert x (({a, b} : Finset V) : Set V) := by simp
            rw [← hzeq, mem_monophonicHull_triple_iff] at hz_ins
            rcases hz_ins with hxa | hxb | hab_mem
            · refine ⟨{x, a}, ?_, Finset.card_le_two, by simpa using hxa⟩
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            · refine ⟨{x, b}, ?_, Finset.card_le_two, by simpa using hxb⟩
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            · refine ⟨{a, b}, ?_, Finset.card_le_two, by simpa using hab_mem⟩
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption

/-- **Duchet's Carathéodory Theorem** (bound `2` on arbitrary simple graphs): for every simple
graph `G : SimpleGraph V` (possibly infinite or disconnected), `G.monophonicConvexity` satisfies
`Set.HasCaratheodoryBound G.monophonicConvexity 2`. -/
theorem hasCaratheodoryBound_monophonicConvexity_two (G : SimpleGraph V) :
    Set.HasCaratheodoryBound G.monophonicConvexity 2 := by
  classical
  rw [Set.hasCaratheodoryBound_iff_finset]
  intro X z hz
  change z ∈ G.monophonicHull X at hz
  obtain ⟨F, hzF, hz_ind⟩ := exists_finset_mem_monophonicHull_induce hz
  let H := G.induce (F : Set V)
  let FW : Finset (F : Set V) := Finset.univ.filter fun v ↦ v.val ∈ X
  have hFW : (FW : Set (F : Set V)) = Subtype.val ⁻¹' (X ∩ (F : Set V)) := by
    ext v; simp [FW]
  rw [← hFW] at hz_ind
  obtain ⟨s', hs'FW, hs'card, hzs'⟩ := caratheodory_monophonicHull_finset H FW hz_ind
  refine ⟨s'.image Subtype.val, ?_, (Finset.card_image_le).trans hs'card, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have hvFW := Finset.mem_coe.mp (hs'FW hv)
    simpa [FW] using hvFW
  · change z ∈ G.monophonicHull ((s'.image Subtype.val : Finset V) : Set V)
    rw [Finset.coe_image]
    have hsub :=
      image_monophonicHull_subset (Embedding.induce (G := G) (F : Set V)) (s' : Set (F : Set V))
    exact hsub ⟨⟨z, hzF⟩, hzs', rfl⟩

/-- **Duchet's Carathéodory Theorem** (exact characterization): for any connected simple graph
`G : SimpleGraph V`, the exact Carathéodory number of `G.monophonicConvexity` is `1` if `G` is a
clique (`G.IsClique Set.univ`) and `2` otherwise. -/
theorem Connected.isCaratheodoryNumber_monophonicConvexity (hG : G.Connected)
    [Decidable (G.IsClique Set.univ)] :
    Set.IsCaratheodoryNumber G.monophonicConvexity (if G.IsClique Set.univ then 1 else 2) := by
  have hneV : Nonempty V := hG.nonempty
  have hno0 : ¬ Set.HasCaratheodoryBound G.monophonicConvexity 0 := by
    intro h0
    obtain ⟨v₀⟩ := hneV
    obtain ⟨Y, -, hYfin, hYcard, hvY⟩ :=
      h0 {v₀} v₀ (G.subset_monophonicHull _ (Set.mem_singleton v₀))
    have hY0 : Y = ∅ := (Set.ncard_eq_zero hYfin).mp (Nat.eq_zero_of_le_zero hYcard)
    subst hY0
    change v₀ ∈ G.monophonicHull ∅ at hvY
    simp at hvY
  by_cases hcli : G.IsClique Set.univ
  · simp only [hcli, ↓reduceIte, Set.isCaratheodoryNumber_iff]
    refine ⟨fun X v hv ↦ ⟨{v}, ?_, Set.finite_singleton v, by simp, ?_⟩, fun d' hd' ↦ ?_⟩
    · have hXconv : G.IsMonophonicConvex X := by
        intro a b ha hb w hw
        by_cases hab : a = b
        · subst hab; rw [monophonicInterval_self, Set.mem_singleton_iff] at hw; exact hw ▸ ha
        · rw [(hcli (Set.mem_univ a) (Set.mem_univ b) hab).monophonicInterval_eq] at hw
          rcases hw with rfl | rfl <;> assumption
      change v ∈ G.monophonicHull X at hv
      rw [G.monophonicHull_eq_self hXconv] at hv
      exact Set.singleton_subset_iff.mpr hv
    · exact G.subset_monophonicHull {v} (Set.mem_singleton v)
    · obtain rfl : d' = 0 := by omega
      exact hno0
  · simp only [hcli, ↓reduceIte, Set.isCaratheodoryNumber_iff]
    refine ⟨G.hasCaratheodoryBound_monophonicConvexity_two, fun d' hd' hb ↦ ?_⟩
    have h1 : Set.HasCaratheodoryBound G.monophonicConvexity 1 :=
      hb.mono (Nat.le_of_lt_succ hd')
    have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra! hall
      exact hcli fun u _ v _ huv ↦ hall u v huv
    obtain ⟨u, v, huv, hnadj⟩ := hex
    obtain ⟨p, hp, hplen⟩ := (hG u v).exists_isInducedPath_length_eq_dist
    have hlen2 : 2 ≤ p.length := by
      by_contra! hlt
      rcases (show p.length = 0 ∨ p.length = 1 by omega) with h0 | h1p
      · exact huv (Walk.eq_of_length_eq_zero h0)
      · exact hnadj (p.adj_of_length_eq_one h1p)
    let z := p.getVert 1
    have hzu : z ≠ u := fun h ↦ by
      have := (hp.isPath.getVert_eq_start_iff (by omega)).mp h
      omega
    have hzv : z ≠ v := fun h ↦ by
      have := (hp.isPath.getVert_eq_end_iff (by omega)).mp h
      omega
    have hz_hull : z ∈ G.monophonicHull {u, v} :=
      G.monophonicStep_subset_monophonicHull {u, v}
        (mem_monophonicStep_iff.mpr ⟨u, by simp, v, by simp,
          ⟨p, hp, p.getVert_mem_support 1⟩⟩)
    obtain ⟨Y, hYsub, hYfin, hYcard, hzY⟩ := h1 {u, v} z hz_hull
    change z ∈ G.monophonicHull Y at hzY
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hYcard with h0 | h1card
    · rw [Set.ncard_eq_zero hYfin] at h0
      subst h0
      simp at hzY
    · obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp h1card
      rw [G.monophonicHull_eq_self (G.isMonophonicConvex_singleton y), Set.mem_singleton_iff] at hzY
      rcases hYsub (Set.mem_singleton y) with rfl | rfl
      · exact hzu hzY
      · exact hzv hzY

/-- Exact formula for `Set.caratheodoryNumber G.monophonicConvexity` on connected graphs. -/
theorem Connected.caratheodoryNumber_monophonicConvexity (hG : G.Connected)
    [Decidable (G.IsClique Set.univ)] :
    Set.caratheodoryNumber G.monophonicConvexity = if G.IsClique Set.univ then 1 else 2 :=
  (hG.isCaratheodoryNumber_monophonicConvexity).eq_caratheodoryNumber

/-- Exact Carathéodory number `1` for connected complete graphs. -/
theorem Connected.caratheodoryNumber_monophonicConvexity_of_isClique (hG : G.Connected)
    (hcli : G.IsClique Set.univ) :
    Set.caratheodoryNumber G.monophonicConvexity = 1 := by
  classical
  rw [hG.caratheodoryNumber_monophonicConvexity]
  simp [hcli]

/-- Exact Carathéodory number `2` for connected non-complete graphs. -/
theorem Connected.caratheodoryNumber_monophonicConvexity_of_not_isClique (hG : G.Connected)
    (hncli : ¬ G.IsClique Set.univ) :
    Set.caratheodoryNumber G.monophonicConvexity = 2 := by
  classical
  rw [hG.caratheodoryNumber_monophonicConvexity]
  simp [hncli]

/-! ### 5. Base-Case and Sharpness Witnesses -/

/-- Base case witness: for every nonempty complete graph `completeGraph (Fin n)` (`[NeZero n]`),
its monophonic Carathéodory number equals `1`. -/
theorem caratheodoryNumber_monophonicConvexity_completeGraph (n : ℕ) [NeZero n] :
    Set.caratheodoryNumber (completeGraph (Fin n)).monophonicConvexity = 1 := by
  have hconn : (completeGraph (Fin n)).Connected := SimpleGraph.connected_top
  have hcli : (completeGraph (Fin n)).IsClique Set.univ := fun u _ v _ huv ↦ huv
  exact hconn.caratheodoryNumber_monophonicConvexity_of_isClique hcli

/-- Sharpness witness (`P₃`): on `pathGraph 3`, vertex `1` lies in the monophonic hull of
`{0, 2}` (`1 ∉ {0}`, `1 ∉ {2}`), and the monophonic Carathéodory number equals `2`. -/
theorem caratheodoryNumber_monophonicConvexity_pathGraph_three :
    Set.caratheodoryNumber (pathGraph 3).monophonicConvexity = 2 ∧
      (1 : Fin 3) ∈ (pathGraph 3).monophonicHull {0, 2} := by
  have hconn : (pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hncli : ¬ (pathGraph 3).IsClique Set.univ := fun h ↦ by
    have hadj : (pathGraph 3).Adj 0 2 := h (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
    simp [pathGraph_adj] at hadj
  refine ⟨hconn.caratheodoryNumber_monophonicConvexity_of_not_isClique hncli, ?_⟩
  have h01 : (pathGraph 3).Adj 0 1 := pathGraph_adj.mpr (by decide)
  have h12 : (pathGraph 3).Adj 1 2 := pathGraph_adj.mpr (by decide)
  have hn02 : ¬ (pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  let p : (pathGraph 3).Walk 0 2 := Walk.cons h01 (Walk.cons h12 .nil)
  have hp : p.IsInducedPath :=
    (Walk.isInducedPath_cons_cons_nil_iff h01 h12).mpr ⟨by decide, hn02⟩
  exact (pathGraph 3).monophonicStep_subset_monophonicHull {0, 2}
    (mem_monophonicStep_iff.mpr ⟨0, by simp, 2, by simp, ⟨p, hp, by simp [p]⟩⟩)

/-- Sharpness witness (`C₄`): on `cycleGraph 4`, the monophonic Carathéodory number equals `2`. -/
theorem caratheodoryNumber_monophonicConvexity_cycleGraph_four :
    Set.caratheodoryNumber (cycleGraph 4).monophonicConvexity = 2 := by
  have hconn : (cycleGraph 4).Connected := by
    rw [connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
    have h01 : (cycleGraph 4).Adj 0 1 := by simp [cycleGraph_adj]
    have h12 : (cycleGraph 4).Adj 1 2 := by simp [cycleGraph_adj]
    have h23 : (cycleGraph 4).Adj 2 3 := by simp [cycleGraph_adj]
    have hreach0 : ∀ x : Fin 4, (cycleGraph 4).Reachable 0 x := by
      intro x; fin_cases x
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  have hncli : ¬ (cycleGraph 4).IsClique Set.univ := fun h ↦ by
    have hadj : (cycleGraph 4).Adj 0 2 := h (Set.mem_univ 0) (Set.mem_univ 2) (by decide)
    rw [cycleGraph_adj] at hadj
    revert hadj; decide
  exact hconn.caratheodoryNumber_monophonicConvexity_of_not_isClique hncli

end DuchetCaratheodory

end SimpleGraph
