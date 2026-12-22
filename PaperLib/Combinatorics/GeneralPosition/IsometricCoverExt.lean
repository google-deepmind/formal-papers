module

public import PaperLib.Combinatorics.GeneralPosition.IsometricCover
public import PaperLib.Combinatorics.GeneralPosition.ComponentPartition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Metric Characterizations, Isometric Covers, Partitions, and Bipartite General Position

This module develops structural and metric characterizations of general position sets in simple
graphs, the isometric-cover upper bound, component-partition characterizations, bipartite
independence, and isometric embeddings into Cartesian products and cycles:

1. **Metric characterizations (`SimpleGraph.isPositionable_iff_edist_ne`,
   `SimpleGraph.Preconnected.isGeneralPositionSet_iff_dist_lt`)**:
   equivalence between `IsPositionable` / `IsGeneralPositionSet` and avoidance of triangle
   equality in `edist` (and `dist` on reachable/preconnected graphs).
2. **Isometric maps and covers (`SimpleGraph.generalPositionNumber_le_of_forall_edist_eq`,
   `SimpleGraph.generalPositionNumber_le_sum_of_isometricCover`)**:
   preservation of general position sets along distance-preserving maps and isometric subgraphs,
   and the isometric-cover inequality $\mathrm{gp}(G) \le \sum_i \mathrm{gp}(H_i)$.
3. **Component-partition characterization and bipartite graphs
   (`SimpleGraph.IsDistanceConstantPartition`, `SimpleGraph.IsIntransitiveDistancePartition`,
   `SimpleGraph.Connected.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition`,
   `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_ncard`)**:
   characterization of general position sets in connected graphs via clique components forming an
   intransitive distance-constant partition, independence of general position sets of size at least
   `3` in connected bipartite graphs, and a disconnected sharpness counterexample $K_2 \sqcup K_1$.
4. **Product-layer and cycle-arc isometries
   (`SimpleGraph.edist_boxProdLeft`, `SimpleGraph.edist_prod_map_of_edist_eq`,
   `SimpleGraph.edist_induce_prod_of_edist_eq`, `SimpleGraph.isConvexSet_Icc_pathGraph`,
   `SimpleGraph.edist_pathGraph_cycleGraph_add`)**:
   isometricity of layers and Cartesian products of isometric maps/subsets, convexity of intervals
   in `pathGraph n`, and isometric embeddings of paths of order $m \le \lfloor s/2 \rfloor + 1$ into
   `cycleGraph s`.

## Main declarations

- **Metric characterizations**: `SimpleGraph.isPositionable_of_not_reachable`,
  `SimpleGraph.isPositionable_iff_edist_ne`, `SimpleGraph.isPositionable_iff_dist_ne`,
  `SimpleGraph.Preconnected.isPositionable_iff_dist_ne`,
  `SimpleGraph.Preconnected.isPositionable_iff_dist_lt`,
  `SimpleGraph.isGeneralPositionSet_iff_edist_ne`,
  `SimpleGraph.Preconnected.isGeneralPositionSet_iff_dist_ne`,
  `SimpleGraph.Preconnected.isGeneralPositionSet_iff_dist_lt`,
  `SimpleGraph.Preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt`.
- **Isometric embeddings & covers**: `SimpleGraph.isPositionable_preimage_of_forall_edist_eq`,
  `SimpleGraph.isGeneralPositionSet_image_iff_of_forall_edist_eq`,
  `SimpleGraph.isGeneralPositionSet_preimage_of_forall_edist_eq`,
  `SimpleGraph.generalPositionNumber_le_of_forall_edist_eq`,
  `SimpleGraph.Subgraph.ncard_inter_le_generalPositionNumber_of_edist_eq`,
  `SimpleGraph.ncard_inter_le_generalPositionNumber_of_edist_eq`,
  `SimpleGraph.generalPositionNumber_le_sum_of_isometricCover`,
  `SimpleGraph.generalPositionNumber_le_sum_of_isometricSet_cover`.
- **Partitions & bipartite graphs**: `SimpleGraph.inducedComponentPartition`,
  `SimpleGraph.inducedComponentPartition_def`, `SimpleGraph.mem_inducedComponentPartition_iff`,
  `SimpleGraph.IsDistanceConstantPartition`, `SimpleGraph.isDistanceConstantPartition_def`,
  `SimpleGraph.isDistanceConstantPartition_iff`, `SimpleGraph.IsIntransitiveDistancePartition`,
  `SimpleGraph.isIntransitiveDistancePartition_def`,
  `SimpleGraph.isIntransitiveDistancePartition_iff`,
  `SimpleGraph.Connected.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition`,
  `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_ncard`,
  `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_generalPositionNumber`,
  `SimpleGraph.exists_isBipartite_disconnected_three_le_not_isIndepSet`.
- **Product & cycle isometries**: `SimpleGraph.Reachable.dist_boxProd_eq`,
  `SimpleGraph.Connected.dist_boxProd_eq`, `SimpleGraph.edist_boxProdLeft`,
  `SimpleGraph.edist_boxProdRight`, `SimpleGraph.edist_prod_map_of_edist_eq`,
  `SimpleGraph.induceProdIsoBoxProd`, `SimpleGraph.induceProdIsoBoxProd_apply`,
  `SimpleGraph.induceProdIsoBoxProd_symm_apply`, `SimpleGraph.edist_induce_prod_of_edist_eq`,
  `SimpleGraph.isConvexSet_Icc_pathGraph`, `SimpleGraph.edist_induce_Icc_pathGraph`,
  `SimpleGraph.edist_pathGraph_cycleGraph_add`.

## References

* Sandi Klavžar, Balázs Patkós, Gregor Rus, Ismael G. Yero, *On general position sets in
  Cartesian products*, arXiv:1907.04535 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Metric Characterizations of General Position -/

section MetricChar

variable {V : Type*} {G : SimpleGraph V}

/-- Unreachable pairs are vacuously `X`-positionable for every subset `X`. -/
theorem isPositionable_of_not_reachable {X : Set V} {u v : V} (h : ¬ G.Reachable u v) :
    G.IsPositionable X u v :=
  fun p ↦ (h ⟨p⟩).elim

/-- For reachable vertices `u` and `v`, `u` and `v` are `X`-positionable iff no vertex
`x ∈ X \ {u, v}` satisfies `G.edist u v = G.edist u x + G.edist x v`. -/
theorem isPositionable_iff_edist_ne {X : Set V} {u v : V} (hr : G.Reachable u v) :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.edist u v ≠ G.edist u x + G.edist x v := by
  rw [isPositionable_iff_walk]
  refine ⟨fun h x hxX hxu hxv hsum ↦ ?_, fun h p hlen x hxsupp hxX ↦ ?_⟩
  · have hne_uv : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr hr
    have hne_ux : G.edist u x ≠ ⊤ := fun ht ↦ hne_uv (by simp [hsum, ht])
    have hne_xv : G.edist x v ≠ ⊤ := fun ht ↦ hne_uv (by simp [hsum, ht])
    obtain ⟨p₁, hp₁⟩ := exists_walk_of_edist_ne_top hne_ux
    obtain ⟨p₂, hp₂⟩ := exists_walk_of_edist_ne_top hne_xv
    have hlen : ((p₁.append p₂).length : ℕ∞) = G.edist u v := by
      rw [Walk.length_append, Nat.cast_add, hp₁, hp₂, ← hsum]
    have hmem : x ∈ (p₁.append p₂).support :=
      (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)
    rcases h (p₁.append p₂) hlen x hmem hxX with rfl | rfl
    · exact hxu rfl
    · exact hxv rfl
  · by_contra hne
    push Not at hne
    obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hxsupp
    have hsum : G.edist u v = G.edist u x + G.edist x v := by
      refine le_antisymm G.edist_triangle ?_
      calc G.edist u x + G.edist x v
          ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) := add_le_add (edist_le p₁) (edist_le p₂)
        _ = ((p₁.append p₂).length : ℕ∞) := by rw [Walk.length_append, Nat.cast_add]
        _ = G.edist u v := hlen
    exact h x hxX hne.1 hne.2 hsum

/-- Integer-distance characterization of `X`-positionability for reachable pairs, guarding
reachability through intermediate vertices. -/
theorem isPositionable_iff_dist_ne {X : Set V} {u v : V} (hr : G.Reachable u v) :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.Reachable u x → G.Reachable x v →
        G.dist u v ≠ G.dist u x + G.dist x v := by
  rw [isPositionable_iff_edist_ne hr]
  refine ⟨fun h x hxX hxu hxv hux hxvR heq ↦ ?_, fun h x hxX hxu hxv heq ↦ ?_⟩
  · apply h x hxX hxu hxv
    rw [← hr.coe_dist_eq_edist, ← hux.coe_dist_eq_edist, ← hxvR.coe_dist_eq_edist,
      ← Nat.cast_add, heq]
  · have hne_uv : G.edist u v ≠ ⊤ := edist_ne_top_iff_reachable.mpr hr
    have hux : G.Reachable u x :=
      reachable_of_edist_ne_top (fun ht ↦ hne_uv (by simp [heq, ht]))
    have hxvR : G.Reachable x v :=
      reachable_of_edist_ne_top (fun ht ↦ hne_uv (by simp [heq, ht]))
    apply h x hxX hxu hxv hux hxvR
    rw [← hr.coe_dist_eq_edist, ← hux.coe_dist_eq_edist, ← hxvR.coe_dist_eq_edist,
      ← Nat.cast_add] at heq
    exact Nat.cast_injective heq

/-- In a preconnected graph, `u` and `v` are `X`-positionable iff no vertex `x ∈ X \ {u, v}`
satisfies `G.dist u v = G.dist u x + G.dist x v`. -/
theorem Preconnected.isPositionable_iff_dist_ne (hG : G.Preconnected) {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.dist u v ≠ G.dist u x + G.dist x v := by
  rw [SimpleGraph.isPositionable_iff_dist_ne (hG u v)]
  refine ⟨fun h x hx hxu hxv ↦ h x hx hxu hxv (hG u x) (hG x v),
    fun h x hx hxu hxv _ _ ↦ h x hx hxu hxv⟩

/-- In a preconnected graph, `u` and `v` are `X`-positionable iff `G.dist u v < G.dist u x +
G.dist x v` for every `x ∈ X \ {u, v}`. -/
theorem Preconnected.isPositionable_iff_dist_lt (hG : G.Preconnected) {X : Set V} {u v : V} :
    G.IsPositionable X u v ↔
      ∀ x ∈ X, x ≠ u → x ≠ v → G.dist u v < G.dist u x + G.dist x v := by
  rw [hG.isPositionable_iff_dist_ne]
  refine ⟨fun h x hx hxu hxv ↦ lt_of_le_of_ne ((hG u x).dist_triangle_left v) (h x hx hxu hxv),
    fun h x hx hxu hxv ↦ Nat.ne_of_lt (h x hx hxu hxv)⟩

/-- Extended-distance characterization of `SimpleGraph.IsGeneralPositionSet`. -/
theorem isGeneralPositionSet_iff_edist_ne {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → G.Reachable u v → x ≠ u → x ≠ v →
        G.edist u v ≠ G.edist u x + G.edist x v := by
  refine ⟨fun h u v x hu hv hx hr hxu hxv ↦ ?_, fun h u v hu hv ↦ ?_⟩
  · exact (isPositionable_iff_edist_ne hr).mp (h hu hv) x hx hxu hxv
  · by_cases hr : G.Reachable u v
    · exact (isPositionable_iff_edist_ne hr).mpr fun x hx hxu hxv ↦ h hu hv hx hr hxu hxv
    · exact isPositionable_of_not_reachable hr

/-- In a preconnected graph, `X` is a general position set iff `G.dist u v ≠ G.dist u x +
G.dist x v` for all `u, v, x ∈ X` with `x ≠ u` and `x ≠ v`. -/
theorem Preconnected.isGeneralPositionSet_iff_dist_ne (hG : G.Preconnected) {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → x ≠ u → x ≠ v →
        G.dist u v ≠ G.dist u x + G.dist x v := by
  refine ⟨fun h u v x hu hv hx ↦ (hG.isPositionable_iff_dist_ne).mp (h hu hv) x hx, ?_⟩
  exact fun h u v hu hv ↦ hG.isPositionable_iff_dist_ne.mpr fun x hx ↦ h hu hv hx

/-- In a preconnected graph, `X` is a general position set iff `G.dist u v < G.dist u x +
G.dist x v` for all `u, v, x ∈ X` with `x ≠ u` and `x ≠ v`. -/
theorem Preconnected.isGeneralPositionSet_iff_dist_lt (hG : G.Preconnected) {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → x ≠ u → x ≠ v →
        G.dist u v < G.dist u x + G.dist x v := by
  rw [hG.isGeneralPositionSet_iff_dist_ne]
  refine ⟨fun h u v x hu hv hx hxu hxv ↦ ?_, fun h u v x hu hv hx hxu hxv ↦ ?_⟩
  · exact lt_of_le_of_ne ((hG u x).dist_triangle_left v) (h hu hv hx hxu hxv)
  · exact Nat.ne_of_lt (h hu hv hx hxu hxv)

/-- In a preconnected graph, `X` is a general position set iff `G.dist u v < G.dist u x +
G.dist x v` for all pairwise distinct `u, v, x ∈ X`. -/
theorem Preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt (hG : G.Preconnected)
    {X : Set V} :
    G.IsGeneralPositionSet X ↔
      ∀ ⦃u v x : V⦄, u ∈ X → v ∈ X → x ∈ X → u ≠ v → u ≠ x → v ≠ x →
        G.dist u v < G.dist u x + G.dist x v := by
  rw [hG.isGeneralPositionSet_iff_dist_lt]
  refine ⟨fun h u v x hu hv hx _ hux hvx ↦ h hu hv hx hux.symm hvx.symm, ?_⟩
  intro h u v x hu hv hx hxu hxv
  rcases eq_or_ne u v with rfl | huv
  · rw [dist_self]
    have hpos : 0 < G.dist u x := (hG u x).pos_dist_of_ne hxu.symm
    omega
  · exact h hu hv hx huv hxu.symm hxv.symm

end MetricChar

/-! ### 2. Isometric Embeddings and Isometric Cover Bound -/

section IsometricCover

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma injective_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) :
    Function.Injective f := fun u v huv ↦ by
  rw [← G.edist_eq_zero_iff, hf u v, huv, H.edist_self]

private lemma reachable_iff_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) {u v : V} :
    G.Reachable u v ↔ H.Reachable (f u) (f v) := by
  rw [← edist_ne_top_iff_reachable, ← edist_ne_top_iff_reachable, hf u v]

/-- Pulling back `X : Set W` along an isometric map `f : V → W` preserves positionability. -/
theorem isPositionable_preimage_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v))
    {X : Set W} {u v : V} (h : H.IsPositionable X (f u) (f v)) :
    G.IsPositionable (f ⁻¹' X) u v := by
  by_cases hr : G.Reachable u v
  · rw [isPositionable_iff_edist_ne hr]
    have hrH : H.Reachable (f u) (f v) := (reachable_iff_of_forall_edist_eq hf).mp hr
    have hH := (isPositionable_iff_edist_ne hrH).mp h
    have hinj := injective_of_forall_edist_eq hf
    intro x hx hxu hxv
    rw [hf u v, hf u x, hf x v]
    exact hH (f x) hx (fun heq ↦ hxu (hinj heq)) (fun heq ↦ hxv (hinj heq))
  · exact isPositionable_of_not_reachable hr

/-- Isometric maps preserve and reflect general position sets under direct image. -/
theorem isGeneralPositionSet_image_iff_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) {Y : Set V} :
    H.IsGeneralPositionSet (f '' Y) ↔ G.IsGeneralPositionSet Y := by
  rw [isGeneralPositionSet_iff_edist_ne, isGeneralPositionSet_iff_edist_ne]
  have hinj := injective_of_forall_edist_eq hf
  refine ⟨fun h u v x hu hv hx hr hxu hxv ↦ ?_, fun h a b c ha hb hc hr hca hcb ↦ ?_⟩
  · rw [hf u v, hf u x, hf x v]
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨x, hx, rfl⟩
      ((reachable_iff_of_forall_edist_eq hf).mp hr)
      (fun heq ↦ hxu (hinj heq)) (fun heq ↦ hxv (hinj heq))
  · rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    rcases hc with ⟨x, hx, rfl⟩
    rw [← hf u v, ← hf u x, ← hf x v]
    exact h hu hv hx ((reachable_iff_of_forall_edist_eq hf).mpr hr)
      (fun heq ↦ hca (congrArg f heq)) (fun heq ↦ hcb (congrArg f heq))

/-- Preimages of general position sets under isometric graph maps are general position sets. -/
theorem isGeneralPositionSet_preimage_of_forall_edist_eq {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v))
    {X : Set W} (hX : H.IsGeneralPositionSet X) :
    G.IsGeneralPositionSet (f ⁻¹' X) :=
  (isGeneralPositionSet_image_iff_of_forall_edist_eq hf).mp
    (hX.subset (Set.image_preimage_subset f X))

/-- If `G` admits an isometric map into a finite graph `H`, then
`G.generalPositionNumber ≤ H.generalPositionNumber`. -/
theorem generalPositionNumber_le_of_forall_edist_eq [Finite W] {f : V → W}
    (hf : ∀ u v : V, G.edist u v = H.edist (f u) (f v)) :
    G.generalPositionNumber ≤ H.generalPositionNumber := by
  have hinj := injective_of_forall_edist_eq hf
  have _ : Finite V := Finite.of_injective f hinj
  obtain ⟨S, hS, hcard⟩ := G.exists_isGeneralPositionSet_ncard_eq
  rw [← hcard, ← Set.ncard_image_of_injective S hinj]
  have himg := (isGeneralPositionSet_image_iff_of_forall_edist_eq hf).mpr hS
  exact himg.ncard_le_generalPositionNumber

/-- Any general position set `X` intersects an isometric subgraph `K` in at most
`K.coe.generalPositionNumber` vertices. -/
theorem Subgraph.ncard_inter_le_generalPositionNumber_of_edist_eq [Finite V] {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.val v.val)
    {X : Set V} (hX : G.IsGeneralPositionSet X) :
    (X ∩ K.verts).ncard ≤ K.coe.generalPositionNumber := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' X : Set K.verts) : Set V) = X ∩ K.verts := by
    ext v
    simp [and_comm]
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (K.isGeneralPositionSet_preimage_of_edist_eq hK hX).ncard_le_generalPositionNumber

/-- Any general position set `X` intersects an isometric subset `S` in at most
`(G.induce S).generalPositionNumber` vertices. -/
theorem ncard_inter_le_generalPositionNumber_of_edist_eq [Finite V] {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val)
    {X : Set V} (hX : G.IsGeneralPositionSet X) :
    (X ∩ S).ncard ≤ (G.induce S).generalPositionNumber := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' X : Set S) : Set V) = X ∩ S := by
    ext v
    simp [and_comm]
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (isGeneralPositionSet_preimage_of_forall_edist_eq hS hX).ncard_le_generalPositionNumber

/-- **Isometric Cover Bound**: if a finite graph `G` is covered by isometric subgraphs
`H i` (`i : ι`), then `G.generalPositionNumber ≤ ∑ i, (H i).coe.generalPositionNumber`. -/
theorem generalPositionNumber_le_sum_of_isometricCover [Finite V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] (H : ι → G.Subgraph)
    (hiso : ∀ i, ∀ u v : (H i).verts, (H i).coe.edist u v = G.edist u.val v.val)
    (hcov : (⋃ i : ι, (H i).verts) = Set.univ) :
    G.generalPositionNumber ≤ ∑ i : ι, (H i).coe.generalPositionNumber :=
  Subgraph.IsIsometricCover.generalPositionNumber_le_sum ⟨hiso, hcov⟩

private def induceTopIsoInduce (G : SimpleGraph V) (S : Set V) :
    ((⊤ : G.Subgraph).induce S).coe ≃g G.induce S where
  toFun p := ⟨p.val, p.property⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := ⟨fun h ↦ ⟨a.property, b.property, h⟩, fun h ↦ h.2.2⟩

/-- Isometric-cover bound formulated for an indexed cover by isometric vertex subsets. -/
theorem generalPositionNumber_le_sum_of_isometricSet_cover [Finite V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] (S : ι → Set V)
    (hiso : ∀ i, ∀ u v : S i, (G.induce (S i)).edist u v = G.edist u.val v.val)
    (hcov : (⋃ i : ι, S i) = Set.univ) :
    G.generalPositionNumber ≤ ∑ i : ι, (G.induce (S i)).generalPositionNumber := by
  let H : ι → G.Subgraph := fun i ↦ (⊤ : G.Subgraph).induce (S i)
  have hHis : ∀ i, ∀ u v : (H i).verts, (H i).coe.edist u v = G.edist u.val v.val := by
    intro i u v
    let e : (H i).coe ≃g G.induce (S i) := induceTopIsoInduce G (S i)
    calc (H i).coe.edist u v
        = (G.induce (S i)).edist (e u) (e v) := (e.edist_eq u v).symm
      _ = G.edist (e u).val (e v).val := hiso i (e u) (e v)
      _ = G.edist u.val v.val := rfl
  have hHcov : (⋃ i : ι, (H i).verts) = Set.univ := by simpa [H] using hcov
  refine (G.generalPositionNumber_le_sum_of_isometricCover H hHis hHcov).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (induceTopIsoInduce G (S i)).generalPositionNumber_eq

end IsometricCover

/-! ### 3. Component-Partition Characterization and Bipartite Independence -/

section PartitionAndBipartite

variable {V : Type*} {G : SimpleGraph V}

/-- The partition of `S : Set V` into the vertex sets of the connected components of
`G.induce S`. -/
@[expose] def inducedComponentPartition (G : SimpleGraph V) (S : Set V) : Set (Set V) :=
  G.induceComponentSets S

/-- Definitional expansion of `SimpleGraph.inducedComponentPartition`. -/
lemma inducedComponentPartition_def (G : SimpleGraph V) (S : Set V) :
    G.inducedComponentPartition S =
      Set.range fun c : (G.induce S).ConnectedComponent ↦ (Subtype.val '' c.supp : Set V) :=
  G.induceComponentSets_def S

/-- Membership characterization for `SimpleGraph.inducedComponentPartition`. -/
@[simp, grind =]
theorem mem_inducedComponentPartition_iff {S A : Set V} :
    A ∈ G.inducedComponentPartition S ↔
      ∃ c : (G.induce S).ConnectedComponent, Subtype.val '' c.supp = A :=
  mem_induceComponentSets

/-- A family `P : Set (Set V)` is a *distance-constant partition* of `S : Set V` in `G` if `P`
partitions `S` into nonempty pairwise disjoint parts such that `G.edist u v` depends only on the
parts containing `u` and `v` for distinct parts. -/
@[expose] def IsDistanceConstantPartition (G : SimpleGraph V) (S : Set V)
    (P : Set (Set V)) : Prop :=
  ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S) ∧ G.IsDistanceConstant P

/-- Definitional expansion of `SimpleGraph.IsDistanceConstantPartition`. -/
lemma isDistanceConstantPartition_def (G : SimpleGraph V) (S : Set V) (P : Set (Set V)) :
    G.IsDistanceConstantPartition S P ↔
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S) ∧
        ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
          ∀ ⦃u₁ u₂ v₁ v₂ : V⦄, u₁ ∈ A → u₂ ∈ A → v₁ ∈ B → v₂ ∈ B →
            G.edist u₁ v₁ = G.edist u₂ v₂ := by
  simp only [IsDistanceConstantPartition, isDistanceConstant_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h _ _ hA hB hne _ _ _ _ hu₁ hu₂ hv₁ hv₂ ↦ h hA hB hne hu₁ hu₂ hv₁ hv₂,
     fun h _ _ hA hB hne _ _ hu₁ hu₂ _ _ hv₁ hv₂ ↦ h hA hB hne hu₁ hu₂ hv₁ hv₂⟩

/-- Logical characterization of `SimpleGraph.IsDistanceConstantPartition`. -/
@[simp, grind =]
theorem isDistanceConstantPartition_iff {S : Set V} {P : Set (Set V)} :
    G.IsDistanceConstantPartition S P ↔
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = S) ∧
        ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
          ∀ ⦃u₁ u₂ v₁ v₂ : V⦄, u₁ ∈ A → u₂ ∈ A → v₁ ∈ B → v₂ ∈ B →
            G.edist u₁ v₁ = G.edist u₂ v₂ :=
  isDistanceConstantPartition_def G S P

/-- A distance-constant partition `P` of `S` in `G` is *intransitive* if no three distinct parts
`A, B, C ∈ P` satisfy `G.edist a c = G.edist a b + G.edist b c` for representatives
`a ∈ A`, `b ∈ B`, `c ∈ C`. -/
@[expose] def IsIntransitiveDistancePartition (G : SimpleGraph V) (S : Set V)
    (P : Set (Set V)) : Prop :=
  G.IsDistanceConstantPartition S P ∧
    ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
      ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
        G.edist a c ≠ G.edist a b + G.edist b c

/-- Definitional expansion of `SimpleGraph.IsIntransitiveDistancePartition`. -/
lemma isIntransitiveDistancePartition_def (G : SimpleGraph V) (S : Set V) (P : Set (Set V)) :
    G.IsIntransitiveDistancePartition S P ↔
      G.IsDistanceConstantPartition S P ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            G.edist a c ≠ G.edist a b + G.edist b c :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsIntransitiveDistancePartition`. -/
@[simp, grind =]
theorem isIntransitiveDistancePartition_iff {S : Set V} {P : Set (Set V)} :
    G.IsIntransitiveDistancePartition S P ↔
      G.IsDistanceConstantPartition S P ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            G.edist a c ≠ G.edist a b + G.edist b c :=
  Iff.rfl

/-- **Anand–Chandran–Changat–Klavžar–Thomas Characterization**: in a connected graph `G`,
`S : Set V` is a general position set if and only if every connected component of `G.induce S` is a
clique in `G` and the component vertex sets form an intransitive distance-constant partition of
`S`. -/
theorem Connected.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition
    (hG : G.Connected) {S : Set V} :
    G.IsGeneralPositionSet S ↔
      (∀ A ∈ G.inducedComponentPartition S, G.IsClique A) ∧
        G.IsIntransitiveDistancePartition S (G.inducedComponentPartition S) := by
  change G.IsGeneralPositionSet S ↔
    (∀ A ∈ G.induceComponentSets S, G.IsClique A) ∧
      G.IsIntransitiveDistancePartition S (G.induceComponentSets S)
  rw [G.isGeneralPositionSet_iff_induceComponentSets S]
  refine and_congr_right fun _ ↦ ?_
  simp only [isIntransitiveDistancePartition_iff, isDistanceConstantPartition_iff,
    isIntransitivePartition_iff, sUnion_induceComponentSets, and_true]
  refine ⟨fun ⟨hconst, hne, hdisj, hint⟩ ↦
      ⟨⟨⟨hne, hdisj⟩, fun _ _ hA hB hne' _ _ _ _ hu₁ hu₂ hv₁ hv₂ ↦
          hconst hA hB hne' hu₁ hu₂ hv₁ hv₂⟩,
        fun A B C hA hB hC hAB hBC hAC a b c ha hb hc heq ↦
          hint hA hB hC hAB hBC hAC ha hb hc ⟨hG a c, heq.symm⟩⟩,
    fun ⟨⟨⟨hne, hdisj⟩, hconst⟩, hint⟩ ↦
      ⟨fun _ _ hA hB hne' _ _ hu₁ hu₂ _ _ hv₁ hv₂ ↦ hconst hA hB hne' hu₁ hu₂ hv₁ hv₂,
        hne, hdisj, fun A B C hA hB hC hAB hBC hAC a b c ha hb hc ⟨_, heq⟩ ↦
          hint hA hB hC hAB hBC hAC ha hb hc heq.symm⟩⟩

private lemma coloring_fin_two_even_length_iff (c : G.Coloring (Fin 2)) {x y : V}
    (p : G.Walk x y) : Even p.length ↔ c x = c y := by
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    have hne : c a ≠ c b := c.valid hab
    rw [Walk.length_cons, Nat.even_add_one, ih]
    simp only [Fin.ext_iff, ne_eq] at hne ⊢
    have ha := (c a).isLt
    have hb := (c b).isLt
    have hd := (c d).isLt
    omega

private lemma exists_mem_ne_two_of_three_le_ncard {S : Set V} (h3 : 3 ≤ S.ncard) (u v : V) :
    ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
  classical
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  let Sf : Finset V := hfin.toFinset
  have hcard : 3 ≤ Sf.card := by simpa [Sf, Set.ncard_eq_toFinset_card S hfin] using h3
  have hsdiff : 0 < (Sf \ ({u, v} : Finset V)).card := by
    have hle : Sf.card ≤ (Sf \ ({u, v} : Finset V)).card + ({u, v} : Finset V).card :=
      Finset.card_le_card_sdiff_add_card
    have hpair : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
  exact ⟨w, hfin.mem_toFinset.mp hw.1, fun h ↦ hw.2 (Or.inl h), fun h ↦ hw.2 (Or.inr h)⟩

/-- In a connected bipartite graph, any general position set of cardinality at least `3` is an
independent set. -/
theorem Connected.isIndepSet_of_isBipartite_of_three_le_ncard (hG : G.Connected)
    (hB : G.IsBipartite) {S : Set V} (hS : G.IsGeneralPositionSet S) (h3 : 3 ≤ S.ncard) :
    G.IsIndepSet S := by
  obtain ⟨c⟩ := hB
  obtain ⟨hcl, hidp⟩ :=
    (hG.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition).mp hS
  intro u hu v hv _ hadj
  obtain ⟨w, hw, hwu, hwv⟩ := exists_mem_ne_two_of_three_le_ncard h3 u v
  let cu := (G.induce S).connectedComponentMk ⟨u, hu⟩
  let cw := (G.induce S).connectedComponentMk ⟨w, hw⟩
  have hAu : Subtype.val '' cu.supp ∈ G.inducedComponentPartition S := ⟨cu, rfl⟩
  have huA : u ∈ Subtype.val '' cu.supp := ⟨⟨u, hu⟩, rfl, rfl⟩
  have hvA : v ∈ Subtype.val '' cu.supp := by
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    have hadjS : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact (ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm
  by_cases hcw : cw = cu
  · have hwA : w ∈ Subtype.val '' cu.supp := ⟨⟨w, hw⟩, by simp [cw, ← hcw], rfl⟩
    have huw : G.Adj u w := hcl _ hAu huA hwA hwu.symm
    have hvw : G.Adj v w := hcl _ hAu hvA hwA hwv.symm
    have h1 := c.valid hadj
    have h2 := c.valid huw
    have h3' := c.valid hvw
    simp only [Fin.ext_iff, ne_eq] at h1 h2 h3'
    have cu_lt := (c u).isLt
    have cv_lt := (c v).isLt
    have cw_lt := (c w).isLt
    omega
  · have hne : Subtype.val '' cu.supp ≠ Subtype.val '' cw.supp := fun h ↦ by
      rcases (h ▸ huA : u ∈ Subtype.val '' cw.supp) with ⟨u', hu', heq⟩
      have hueq : (⟨u, hu⟩ : S) = u' := Subtype.ext heq.symm
      exact hcw (ConnectedComponent.eq_of_common_vertex rfl (hueq ▸ hu')).symm
    have hAw : Subtype.val '' cw.supp ∈ G.inducedComponentPartition S := ⟨cw, rfl⟩
    have hwA : w ∈ Subtype.val '' cw.supp := ⟨⟨w, hw⟩, rfl, rfl⟩
    have hed : G.edist u w = G.edist v w := hidp.1.2 hAu hAw hne huA hvA hwA hwA
    have hdist : G.dist u w = G.dist v w := congrArg ENat.toNat hed
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v w
    have hev : Even p.length ↔ Even q.length := by rw [hp, hq, hdist]
    rw [coloring_fin_two_even_length_iff c p, coloring_fin_two_even_length_iff c q] at hev
    have hcu_eq_cv : c u = c v := by
      have hu_lt := (c u).isLt
      have hv_lt := (c v).isLt
      have hw_lt := (c w).isLt
      simp only [Fin.ext_iff] at hev ⊢
      omega
    exact c.valid hadj hcu_eq_cv

/-- In a connected bipartite graph with `3 ≤ G.generalPositionNumber`, every general position set
of cardinality `G.generalPositionNumber` is an independent set. -/
theorem Connected.isIndepSet_of_isBipartite_of_three_le_generalPositionNumber
    (hG : G.Connected) (hB : G.IsBipartite) (hgp : 3 ≤ G.generalPositionNumber)
    {S : Set V} (hS : G.IsGeneralPositionSet S) (hcard : S.ncard = G.generalPositionNumber) :
    G.IsIndepSet S :=
  hG.isIndepSet_of_isBipartite_of_three_le_ncard hB hS (hcard ▸ hgp)

private lemma not_mem_support_two_of_fromEdgeSet_zero_one {u v : Fin 3}
    (p : (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).Walk u v)
    (hu : u ≠ 2) : ∀ x ∈ p.support, x ≠ 2 := by
  induction p with
  | nil => simpa using hu
  | @cons a b c hab q ih =>
    have hadj : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
      have h' : ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ a ≠ b := by
        simpa [fromEdgeSet, Sym2.eq_iff] using hab
      exact h'.1
    have hb2 : b ≠ 2 := by rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hu
    · exact ih hb2 x hx

private lemma eq_two_of_walk_fromEdgeSet_zero_one {v : Fin 3}
    (p : (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).Walk 2 v) :
    v = 2 := by
  cases p with
  | nil => rfl
  | @cons _ b _ hab _ =>
    simp [fromEdgeSet] at hab

/-- Sharpness witness for `SimpleGraph.Connected.isIndepSet_of_isBipartite_of_three_le_ncard`:
the disconnected bipartite graph $K_2 \sqcup K_1$ on `Fin 3` satisfies
`G.IsBipartite` and `3 ≤ G.generalPositionNumber`, yet its `gp`-set `Set.univ` is not an
independent set. -/
theorem exists_isBipartite_disconnected_three_le_not_isIndepSet :
    ∃ G : SimpleGraph (Fin 3),
      G.IsBipartite ∧ ¬ G.Connected ∧ 3 ≤ G.generalPositionNumber ∧
        ∃ S : Set (Fin 3), G.IsGeneralPositionSet S ∧ S.ncard = G.generalPositionNumber ∧
          ¬ G.IsIndepSet S := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}
  have h01_adj : G.Adj 0 1 := by simp [G, fromEdgeSet]
  have hB : G.IsBipartite := by
    refine ⟨Coloring.mk (fun i ↦ if i = 0 then 0 else 1) ?_⟩
    intro u v huv
    have h01 : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
      have h' : ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧ u ≠ v := by
        simpa [G, fromEdgeSet, Sym2.eq_iff] using huv
      exact h'.1
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hnotConn : ¬ G.Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn 0 2
    exact not_mem_support_two_of_fromEdgeSet_zero_one p (by decide) 2 p.end_mem_support rfl
  have hS : G.IsGeneralPositionSet Set.univ := by
    rw [isGeneralPositionSet_iff_edist_ne]
    intro u v x _ _ _ hr hxu hxv heq
    obtain ⟨p⟩ := hr
    by_cases hx2 : x = 2
    · subst hx2
      by_cases hu2 : u = 2
      · exact hxu hu2.symm
      · have hnr : ¬ G.Reachable u 2 := fun ⟨q⟩ ↦
          not_mem_support_two_of_fromEdgeSet_zero_one q hu2 2 q.end_mem_support rfl
        have htop : G.edist u 2 = ⊤ := edist_eq_top_of_not_reachable hnr
        rw [htop, top_add] at heq
        exact edist_ne_top_iff_reachable.mpr ⟨p⟩ heq
    · have hu2 : u ≠ 2 := by
        rintro rfl
        obtain rfl : v = 2 := eq_two_of_walk_fromEdgeSet_zero_one p
        have hnr : ¬ G.Reachable 2 x := fun ⟨q⟩ ↦
          hx2 (eq_two_of_walk_fromEdgeSet_zero_one q)
        rw [edist_self, edist_eq_top_of_not_reachable hnr, top_add] at heq
        exact (by decide : (0 : ℕ∞) ≠ ⊤) heq
      have hv2 : v ≠ 2 := by
        rintro rfl
        exact not_mem_support_two_of_fromEdgeSet_zero_one p hu2 2 p.end_mem_support rfl
      have huv : u = v := Fin.ext (by omega)
      subst huv
      rw [G.edist_self] at heq
      have hpos : 1 ≤ G.edist u x := Order.one_le_iff_pos.mpr (edist_pos_of_ne hxu.symm)
      have hge : 1 ≤ G.edist u x + G.edist x u := le_trans hpos le_self_add
      rw [← heq] at hge
      exact absurd hge (by decide)
  have hcard : (Set.univ : Set (Fin 3)).ncard = G.generalPositionNumber := by
    refine le_antisymm hS.ncard_le_generalPositionNumber ?_
    simpa [Set.ncard_univ] using G.generalPositionNumber_le_card
  have h3 : 3 ≤ G.generalPositionNumber := by
    simp [← hcard, Set.ncard_univ]
  have hnotIndep : ¬ G.IsIndepSet Set.univ := fun hind ↦
    hind trivial trivial (by decide) h01_adj
  exact ⟨G, hB, hnotConn, h3, Set.univ, hS, hcard, hnotIndep⟩

end PartitionAndBipartite

/-! ### 4. Product-Layer and Cycle-Arc Isometries -/

section ProductAndCycleIsometry

/-- Integer distance on a Cartesian box product `G □ H` splits additively on reachable pairs. -/
theorem Reachable.dist_boxProd_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (h₁ : G.Reachable x.1 y.1) (h₂ : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hr : (G □ H).Reachable x y := reachable_boxProd.mpr ⟨h₁, h₂⟩
  have hcast : (((G □ H).dist x y : ℕ) : ℕ∞) = ((G.dist x.1 y.1 + H.dist x.2 y.2 : ℕ) : ℕ∞) := by
    rw [hr.coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
      ← h₁.coe_dist_eq_edist, ← h₂.coe_dist_eq_edist]
  exact Nat.cast_injective hcast

/-- Integer distance on a Cartesian box product of connected graphs splits additively. -/
theorem Connected.dist_boxProd_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (x y : V × W) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  Reachable.dist_boxProd_eq (hG x.1 y.1) (hH x.2 y.2)

/-- Every `G`-layer `G.boxProdLeft H w` preserves extended shortest-path distances into `G □ H`. -/
theorem edist_boxProdLeft {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W)
    (u v : V) : G.edist u v = (G □ H).edist (G.boxProdLeft H w u) (G.boxProdLeft H w v) := by
  simp [edist_boxProd]

/-- Every `H`-layer `G.boxProdRight H v` preserves extended shortest-path distances into
`G □ H`. -/
theorem edist_boxProdRight {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V)
    (u w : W) : H.edist u w = (G □ H).edist (G.boxProdRight H v u) (G.boxProdRight H v w) := by
  simp [edist_boxProd]

/-- The Cartesian product `Prod.map f g` of two extended-distance-preserving maps is
extended-distance-preserving on the box product. -/
theorem edist_prod_map_of_edist_eq {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {f : V₁ → W₁}
    {g : V₂ → W₂} (hf : ∀ u v : V₁, G₁.edist u v = H₁.edist (f u) (f v))
    (hg : ∀ u v : V₂, G₂.edist u v = H₂.edist (g u) (g v)) (x y : V₁ × V₂) :
    (G₁ □ G₂).edist x y = (H₁ □ H₂).edist (Prod.map f g x) (Prod.map f g y) := by
  rw [edist_boxProd, edist_boxProd, Prod.map_apply, Prod.map_apply, hf x.1 y.1, hg x.2 y.2]

/-- Canonical graph isomorphism `(G □ H).induce (S ×ˢ T) ≃g G.induce S □ H.induce T`. -/
@[expose] def induceProdIsoBoxProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) (T : Set W) :
    (G □ H).induce (S ×ˢ T) ≃g (G.induce S) □ (H.induce T) where
  toFun p := (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩)
  invFun q := ⟨(q.1.val, q.2.val), q.1.property, q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    simp [boxProd_adj, Subtype.ext_iff]

@[simp, grind =]
theorem induceProdIsoBoxProd_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) (T : Set W) (p : (S ×ˢ T : Set (V × W))) :
    induceProdIsoBoxProd G H S T p = (⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩) :=
  rfl

@[simp, grind =]
theorem induceProdIsoBoxProd_symm_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set V) (T : Set W) (q : S × T) :
    ((induceProdIsoBoxProd G H S T).symm q : V × W) = (q.1.val, q.2.val) :=
  rfl

/-- The Cartesian product `S ×ˢ T` of two isometric subsets is an isometric subset of `G □ H`. -/
theorem edist_induce_prod_of_edist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.val v.val)
    (hT : ∀ u v : T, (H.induce T).edist u v = H.edist u.val v.val) (u v : (S ×ˢ T : Set (V × W))) :
    ((G □ H).induce (S ×ˢ T)).edist u v = (G □ H).edist u.val v.val := by
  rw [← (induceProdIsoBoxProd G H S T).edist_eq u v, edist_boxProd, edist_boxProd,
    induceProdIsoBoxProd_apply, induceProdIsoBoxProd_apply, hS _ _, hT _ _]

/-- Every closed order interval `Set.Icc a b` in `pathGraph n` is geodesically convex. -/
theorem isConvexSet_Icc_pathGraph (n : ℕ) (a b : Fin n) :
    IsConvexSet (pathGraph n) (Set.Icc a b) := by
  rw [isConvexSet_iff_edist_add_edist]
  intro u v hu hv _ z hsum
  simp only [edist_pathGraph] at hsum
  have hnat : ((z : ℕ) - u + (u - z)) + ((v : ℕ) - z + (z - v)) = (v : ℕ) - u + (u - v) := by
    exact_mod_cast hsum
  rcases hu with ⟨hau, hub⟩
  rcases hv with ⟨hav, hbv⟩
  change a.val ≤ u.val at hau
  change u.val ≤ b.val at hub
  change a.val ≤ v.val at hav
  change v.val ≤ b.val at hbv
  refine ⟨?_, ?_⟩ <;> omega

/-- Every closed order interval `Set.Icc a b` in `pathGraph n` preserves `edist`. -/
theorem edist_induce_Icc_pathGraph (n : ℕ) (a b : Fin n) (u v : Set.Icc a b) :
    ((pathGraph n).induce (Set.Icc a b)).edist u v = (pathGraph n).edist u.val v.val :=
  (isConvexSet_Icc_pathGraph n a b).edist_induce u v

/-- Any path `pathGraph m` of order `m ≤ s / 2 + 1` embeds isometrically into `cycleGraph s`
(`0 < s`) via cyclic translation `i ↦ off + i`. -/
theorem edist_pathGraph_cycleGraph_add {m s : ℕ} (hs : 0 < s) (hm : m ≤ s / 2 + 1)
    (off : Fin s) (u v : Fin m) :
    (pathGraph m).edist u v =
      (cycleGraph s).edist (off + Fin.castLE (hm.trans (by omega)) u)
        (off + Fin.castLE (hm.trans (by omega)) v) := by
  rw [edist_pathGraph, edist_cycleGraph_eq_min]
  congr 1
  have : NeZero s := ⟨hs.ne'⟩
  let u' : Fin s := Fin.castLE (hm.trans (by omega)) u
  let v' : Fin s := Fin.castLE (hm.trans (by omega)) v
  have hsub1 : (off + u') - (off + v') = u' - v' := add_sub_add_left_eq_sub u' v' off
  have hsub2 : (off + v') - (off + u') = v' - u' := add_sub_add_left_eq_sub v' u' off
  change (v : ℕ) - u + (u - v) =
      min ((off + u') - (off + v')).val ((off + v') - (off + u')).val
  rw [hsub1, hsub2]
  have hu_val : u'.val = u.val := rfl
  have hv_val : v'.val = v.val := rfl
  have hu_lt : u'.val < s / 2 + 1 := u.isLt.trans_le hm
  have hv_lt : v'.val < s / 2 + 1 := v.isLt.trans_le hm
  rcases le_total u'.val v'.val with huv | hvu
  · have h1 : (v' - u').val = v'.val - u'.val := Fin.coe_sub_iff_le.mpr huv
    have h2 : v'.val - u'.val ≤ (u' - v').val := by
      rcases eq_or_ne u' v' with heq | hne
      · simp [heq]
      · have hlt : u' < v' := lt_of_le_of_ne (show u' ≤ v' from huv) hne
        rw [Fin.coe_sub_iff_lt.mpr hlt]
        omega
    rw [min_eq_right (h1 ▸ h2), h1, hu_val, hv_val]
    have huv' : u.val ≤ v.val := huv
    omega
  · have h1 : (u' - v').val = u'.val - v'.val := Fin.coe_sub_iff_le.mpr hvu
    have h2 : u'.val - v'.val ≤ (v' - u').val := by
      rcases eq_or_ne v' u' with heq | hne
      · simp [heq]
      · have hlt : v' < u' := lt_of_le_of_ne (show v' ≤ u' from hvu) hne
        rw [Fin.coe_sub_iff_lt.mpr hlt]
        omega
    rw [min_eq_left (h1 ▸ h2), h1, hu_val, hv_val]
    have hvu' : v.val ≤ u.val := hvu
    omega

end ProductAndCycleIsometry

end SimpleGraph
