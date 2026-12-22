/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PumpkinVertexPacking

/-!
# Edge Pumpkin Packings, Hitting Sets, Duality, and Max-Degree Transfer

This module develops edge-disjoint packings and edge-hitting sets for subgraph models of the
$r$-edge pumpkin multigraph $\theta_r$, weak edge duality, vertex-to-edge packing and cover
transfer via `PaperLib.SimpleGraph.incidentEdges` and `SimpleGraph.maxDegree`, and the
edge-Erdős–Pósa gap predicate on canonical `SimpleGraph` carriers (building on vertex packings
and covers from `PaperLib.Combinatorics.GraphMinor.PumpkinVertexPacking`), all proved under
standard Lean axioms:

1. **Isomorphism transfer of edge pumpkin models
   (`PaperLib.SimpleGraph.Iso.isEdgePumpkinModel_map_iff`)**:
   pushforward of `SimpleGraph.IsEdgePumpkinModel` along `G ≃g H`.
2. **Edge pumpkin packings (`PaperLib.SimpleGraph.IsEdgePumpkinPacking`,
   `PaperLib.SimpleGraph.pumpkinEdgePack`)**:
   pairwise edge-disjoint subgraph $\theta_r$-models, `BddAbove`/`Nonempty`-guarded supremum for
   `1 ≤ r`, vertex-to-edge packing bound `pumpkinVertexPack G r ≤ pumpkinEdgePack G r`, isomorphism
   invariance, and induced-subgraph monotonicity.
3. **Edge hitting sets and covers (`PaperLib.SimpleGraph.IsPumpkinEdgeHittingSet`,
   `PaperLib.SimpleGraph.pumpkinEdgeCover`)**: finite-set guarded infimum for `1 ≤ r`, weak edge
   duality `pumpkinEdgePack G r ≤ pumpkinEdgeCover G r`, and zero-pack iff zero-cover equivalence.
4. **Incident edges and max-degree cover transfer (`PaperLib.SimpleGraph.incidentEdges`,
   `PaperLib.SimpleGraph.pumpkinEdgeCover_le_maxDegree_mul_pumpkinVertexCover`)**: replacing each
   vertex in a hitting set by its incident edges gives `cover^e ≤ maxDegree * cover^v` for `1 ≤ r`.
5. **Edge-Erdős–Pósa gap (`PaperLib.SimpleGraph.IsEdgeErdosPosaGapForPumpkin`)**:
   universe-polymorphic application via `Finite.equivFin` and packing-or-covering dichotomy.

## Main declarations

* `PaperLib.SimpleGraph.Iso.isEdgePumpkinModel_map_iff`.
* `PaperLib.SimpleGraph.IsEdgePumpkinPacking`, `PaperLib.SimpleGraph.isEdgePumpkinPacking_def`,
  `PaperLib.SimpleGraph.isEdgePumpkinPacking_iff`, `PaperLib.SimpleGraph.pumpkinEdgePack`,
  `PaperLib.SimpleGraph.pumpkinEdgePack_def`, `PaperLib.SimpleGraph.le_pumpkinEdgePack_iff`,
  `PaperLib.SimpleGraph.pumpkinVertexPack_le_pumpkinEdgePack`,
  `PaperLib.SimpleGraph.pumpkinEdgePack_induce_le`,
  `PaperLib.SimpleGraph.pumpkinEdgePack_induce_mono`.
* `PaperLib.SimpleGraph.IsPumpkinEdgeHittingSet`,
  `PaperLib.SimpleGraph.isPumpkinEdgeHittingSet_def`,
  `PaperLib.SimpleGraph.isPumpkinEdgeHittingSet_iff`,
  `PaperLib.SimpleGraph.isPumpkinEdgeHittingSet_edgeSet`,
  `PaperLib.SimpleGraph.pumpkinEdgeCover`, `PaperLib.SimpleGraph.pumpkinEdgeCover_def`,
  `PaperLib.SimpleGraph.pumpkinEdgePack_le_pumpkinEdgeCover`.
* `PaperLib.SimpleGraph.incidentEdges`, `PaperLib.SimpleGraph.incidentEdges_def`,
  `PaperLib.SimpleGraph.mem_incidentEdges_iff`, `PaperLib.SimpleGraph.incidentEdges_mono`,
  `PaperLib.SimpleGraph.incidentEdges_empty`, `PaperLib.SimpleGraph.incidentEdges_union`,
  `PaperLib.SimpleGraph.isPumpkinEdgeHittingSet_incidentEdges`,
  `PaperLib.SimpleGraph.ncard_incidentEdges_le_maxDegree_mul`,
  `PaperLib.SimpleGraph.pumpkinEdgeCover_le_maxDegree_mul_pumpkinVertexCover`.
* `PaperLib.SimpleGraph.IsEdgeErdosPosaGapForPumpkin`,
  `PaperLib.SimpleGraph.isEdgeErdosPosaGapForPumpkin_def`,
  `PaperLib.SimpleGraph.isEdgeErdosPosaGapForPumpkin_iff`,
  `PaperLib.SimpleGraph.IsEdgeErdosPosaGapForPumpkin.apply`,
  `PaperLib.SimpleGraph.IsEdgeErdosPosaGapForPumpkin.pack_or_cover`.

## References

* N. Robertson, P. Seymour, and R. Thomas, *Quickly excluding a planar graph*,
  *J. Combin. Theory Ser. B* **62** (1994), no. 2, 323–348,
  `doi:10.1006/jctb.1994.1073`.
* B. A. Reed and D. R. Wood, *Polynomial treewidth forces a large grid-like-minor*,
  *European J. Combin.* **33** (2012), no. 3, 374–379,
  `doi:10.1016/j.ejc.2011.09.004`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Edge pumpkin packings, covers, and incident-edge transfer -/

section EdgePackingAndCover

variable {V W : Type*}

private lemma isEdgePumpkinModel_map_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (φ : G₁ ≃g G₂) {r : ℕ} {K : G₁.Subgraph}
    (h : G₁.IsEdgePumpkinModel r K) : G₂.IsEdgePumpkinModel r (K.map φ.toHom) := by
  obtain ⟨A, B, hv, hA, hB, hdisj, hcA, hcB, hcross⟩ := h
  have liftC : ∀ C : Set U₁, (K.induce C).Connected →
      ((K.map φ.toHom).induce (φ '' C)).Connected := fun C hC ↦ by
    let ψ : (K.induce C).coe →g ((K.map φ.toHom).induce (φ '' C)).coe :=
      { toFun := fun x ↦ ⟨φ x.val, x.val, x.property, rfl⟩
        map_rel' := @fun x y hadj ↦
          ⟨⟨x.val, x.property, rfl⟩, ⟨y.val, y.property, rfl⟩, x.val, y.val, hadj.2.2, rfl, rfl⟩ }
    have hsurj : Function.Surjective ψ := fun ⟨_, u, huC, rfl⟩ ↦ ⟨⟨u, huC⟩, rfl⟩
    obtain ⟨x₀⟩ := hC.coe.nonempty
    exact Subgraph.connected_iff'.mpr <| (connected_iff _).mpr ⟨fun a b ↦ by
      obtain ⟨a', rfl⟩ := hsurj a; obtain ⟨b', rfl⟩ := hsurj b
      exact (hC.coe.preconnected a' b').map ψ, ⟨ψ x₀⟩⟩
  refine ⟨φ '' A, φ '' B, by rw [Subgraph.map_verts, ← hv, Set.image_union]; rfl,
    hA.image _, hB.image _, Set.disjoint_image_of_injective φ.injective hdisj,
    liftC A hcA, liftC B hcB, ?_⟩
  have hinj := Sym2.map.injective φ.injective
  have heq : Sym2.map φ '' (K.edgeSet ∩ G₁.crossEdges A B) =
      (K.map φ.toHom).edgeSet ∩ G₂.crossEdges (φ '' A) (φ '' B) := by
    rw [Set.image_inter hinj, Subgraph.edgeSet_map, φ.image_crossEdges]; rfl
  rw [← heq, hinj.injOn.encard_image]
  exact hcross

/-- Pushing an edge $\theta_r$-model forward along a graph isomorphism `e : G ≃g H`. -/
theorem Iso.isEdgePumpkinModel_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r : ℕ} {M : G.Subgraph} :
    H.IsEdgePumpkinModel r (M.map e.toHom) ↔ G.IsEdgePumpkinModel r M := by
  refine ⟨fun h ↦ ?_, isEdgePumpkinModel_map_iso e⟩
  have hcomp : (M.map e.toHom).map e.symm.toHom = M := by
    ext x y
    · simp [Subgraph.map_verts]
    · simp only [Subgraph.map_adj]
      constructor
      · rintro ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, hx, hy⟩
        change e.symm (e u) = x at hx; change e.symm (e v) = y at hy
        rw [e.symm_apply_apply] at hx hy; rwa [← hx, ← hy]
      · intro hxy
        exact ⟨e x, e y, ⟨x, y, hxy, rfl, rfl⟩, e.symm_apply_apply x, e.symm_apply_apply y⟩
  exact hcomp ▸ isEdgePumpkinModel_map_iso e.symm h

/-- `G` has an *edge $\theta_r$-packing of size `k`* (`IsEdgePumpkinPacking G r k`) if
there exist `k` subgraph $\theta_r$-models `M i` whose edge sets are pairwise disjoint. -/
@[expose] def IsEdgePumpkinPacking (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ M : Fin k → G.Subgraph, (∀ i, G.IsEdgePumpkinModel r (M i)) ∧
    Pairwise fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgePumpkinPacking`. -/
lemma isEdgePumpkinPacking_def (G : SimpleGraph V) (r k : ℕ) :
    IsEdgePumpkinPacking G r k =
      ∃ M : Fin k → G.Subgraph, (∀ i, G.IsEdgePumpkinModel r (M i)) ∧
        Pairwise fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet := rfl

/-- Equivalence expanding `PaperLib.SimpleGraph.IsEdgePumpkinPacking`. -/
@[grind =]
lemma isEdgePumpkinPacking_iff {G : SimpleGraph V} {r k : ℕ} :
    IsEdgePumpkinPacking G r k ↔
      ∃ M : Fin k → G.Subgraph, (∀ i, G.IsEdgePumpkinModel r (M i)) ∧
        Pairwise fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet := Iff.rfl

/-- Every graph has an edge $\theta_r$-packing of size `0`. -/
theorem isEdgePumpkinPacking_zero (G : SimpleGraph V) (r : ℕ) :
    IsEdgePumpkinPacking G r 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A graph has an edge $\theta_r$-packing of size `1` iff it has a $\theta_r$-minor. -/
theorem isEdgePumpkinPacking_one_iff {G : SimpleGraph V} {r : ℕ} :
    IsEdgePumpkinPacking G r 1 ↔ G.HasPumpkinMinor r := by
  rw [hasPumpkinMinor_iff_exists_isEdgePumpkinModel]
  exact ⟨fun ⟨M, hM, _⟩ ↦ ⟨M 0, hM 0⟩,
    fun ⟨M, hM⟩ ↦ ⟨fun _ ↦ M, fun _ ↦ hM, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩

/-- Downward monotonicity of `IsEdgePumpkinPacking` in the packing size. -/
theorem IsEdgePumpkinPacking.anti_count {G : SimpleGraph V} {r k₁ k₂ : ℕ}
    (h : IsEdgePumpkinPacking G r k₂) (hk : k₁ ≤ k₂) : IsEdgePumpkinPacking G r k₁ :=
  let ⟨M, hM, hD⟩ := h
  ⟨fun i ↦ M (Fin.castLE hk i), fun _ ↦ hM _,
    fun _ _ hij ↦ hD fun heq ↦ hij (Fin.castLE_injective hk heq)⟩

/-- Downward monotonicity of `IsEdgePumpkinPacking` in the multiplicity `r`. -/
theorem IsEdgePumpkinPacking.of_le_radius {G : SimpleGraph V} {r₁ r₂ k : ℕ}
    (h : IsEdgePumpkinPacking G r₂ k) (hr : r₁ ≤ r₂) : IsEdgePumpkinPacking G r₁ k :=
  let ⟨M, hM, hD⟩ := h; ⟨M, fun i ↦ (hM i).of_le hr, hD⟩

/-- For `1 ≤ r`, any edge $\theta_r$-packing on a finite graph has size at most `G.edgeSet.ncard`.
(Note: for `r = 0`, empty-edge models make the packing size unbounded on nontrivial graphs.) -/
theorem IsEdgePumpkinPacking.le_ncard_edgeSet [Finite V] {G : SimpleGraph V} {r k : ℕ}
    (hr : 1 ≤ r) (h : IsEdgePumpkinPacking G r k) : k ≤ G.edgeSet.ncard := by
  obtain ⟨M, hM, hD⟩ := h
  let f : Fin k → Sym2 V := fun i ↦ ((hM i).nonempty_edgeSet hr).some
  have hmaps : Set.MapsTo f Set.univ G.edgeSet :=
    fun i _ ↦ (M i).edgeSet_subset ((hM i).nonempty_edgeSet hr).some_mem
  have hinj : Set.InjOn f Set.univ := fun i _ j _ heq ↦ by
    by_contra hij
    have hi : f i ∈ (M i).edgeSet := ((hM i).nonempty_edgeSet hr).some_mem
    have hj : f j ∈ (M j).edgeSet := ((hM j).nonempty_edgeSet hr).some_mem
    exact Set.disjoint_left.mp (hD hij) hi (heq ▸ hj)
  simpa using Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite G.edgeSet)

private lemma isEdgePumpkinPacking_map_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (φ : G₁ ≃g G₂) {r k : ℕ}
    (h : IsEdgePumpkinPacking G₁ r k) : IsEdgePumpkinPacking G₂ r k := by
  obtain ⟨M, hM, hD⟩ := h
  refine ⟨fun i ↦ (M i).map φ.toHom,
    fun i ↦ (Iso.isEdgePumpkinModel_map_iff φ).mpr (hM i), fun i j hij ↦ ?_⟩
  dsimp only
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
  exact Set.disjoint_image_of_injective (Sym2.map.injective φ.injective) (hD hij)

/-- Graph isomorphisms preserve edge $\theta_r$-packings. -/
theorem Iso.isEdgePumpkinPacking_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r k : ℕ} : IsEdgePumpkinPacking H r k ↔ IsEdgePumpkinPacking G r k :=
  ⟨isEdgePumpkinPacking_map_iso e.symm, isEdgePumpkinPacking_map_iso e⟩

/-- Lifting an edge $\theta_r$-packing in `G.induce S` to edge-disjoint subgraph models in `G`
supported inside `S`. -/
theorem IsEdgePumpkinPacking.map_induce {G : SimpleGraph V} {S : Set V} {r k : ℕ}
    (h : IsEdgePumpkinPacking (G.induce S) r k) :
    ∃ M : Fin k → G.Subgraph, (∀ i, G.IsEdgePumpkinModel r (M i)) ∧
      (∀ i, (M i).verts ⊆ S) ∧ Pairwise fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet := by
  obtain ⟨M, hM, hD⟩ := h
  let f : G.induce S →g G := (Embedding.induce S).toHom
  refine ⟨fun i ↦ (M i).map f, fun i ↦ (hM i).map_induce,
    fun i _ ⟨⟨_, hy⟩, _, rfl⟩ ↦ hy, fun i j hij ↦ ?_⟩
  dsimp only
  rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
  exact Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective) (hD hij)

/-- An edge $\theta_r$-packing in `G.induce S` induces one in `G`. -/
theorem IsEdgePumpkinPacking.of_induce {G : SimpleGraph V} {S : Set V} {r k : ℕ}
    (h : IsEdgePumpkinPacking (G.induce S) r k) : IsEdgePumpkinPacking G r k :=
  let ⟨M, hM, _, hD⟩ := h.map_induce; ⟨M, hM, hD⟩

/-- For `1 ≤ r`, `{k | IsEdgePumpkinPacking G r k}` is bounded above by `G.edgeSet.ncard`. -/
theorem bddAbove_isEdgePumpkinPacking [Finite V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    BddAbove {k : ℕ | IsEdgePumpkinPacking G r k} :=
  ⟨G.edgeSet.ncard, fun _ hk ↦ hk.le_ncard_edgeSet hr⟩

/-- `{k | IsEdgePumpkinPacking G r k}` is always nonempty (contains `0`). -/
theorem nonempty_isEdgePumpkinPacking (G : SimpleGraph V) (r : ℕ) :
    {k : ℕ | IsEdgePumpkinPacking G r k}.Nonempty :=
  ⟨0, isEdgePumpkinPacking_zero G r⟩

/-- Maximum number of pairwise edge-disjoint $\theta_r$-models in a simple graph `G`. -/
@[expose] noncomputable def pumpkinEdgePack (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sSup {k : ℕ | IsEdgePumpkinPacking G r k}

/-- Definitional expansion of `PaperLib.SimpleGraph.pumpkinEdgePack`. -/
lemma pumpkinEdgePack_def (G : SimpleGraph V) (r : ℕ) :
    pumpkinEdgePack G r = sSup {k : ℕ | IsEdgePumpkinPacking G r k} := rfl

/-- For `1 ≤ r` on a finite graph, `pumpkinEdgePack G r` is attained by an edge packing. -/
theorem isEdgePumpkinPacking_pumpkinEdgePack [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) : IsEdgePumpkinPacking G r (pumpkinEdgePack G r) :=
  Nat.sSup_mem (nonempty_isEdgePumpkinPacking G r) (bddAbove_isEdgePumpkinPacking G hr)

/-- Characterization of `k ≤ pumpkinEdgePack G r` for `1 ≤ r` on finite graphs. -/
theorem le_pumpkinEdgePack_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} (hr : 1 ≤ r) :
    k ≤ pumpkinEdgePack G r ↔ IsEdgePumpkinPacking G r k :=
  ⟨fun hk ↦ (isEdgePumpkinPacking_pumpkinEdgePack G hr).anti_count hk,
   fun hk ↦ le_csSup (bddAbove_isEdgePumpkinPacking G hr) hk⟩

/-- For `1 ≤ r`, `pumpkinEdgePack G r` is at most the number of edges of `G`. -/
theorem pumpkinEdgePack_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    pumpkinEdgePack G r ≤ G.edgeSet.ncard :=
  (isEdgePumpkinPacking_pumpkinEdgePack G hr).le_ncard_edgeSet hr

/-- For `1 ≤ r`, `1 ≤ pumpkinEdgePack G r` iff `G` has a $\theta_r$-minor. -/
theorem one_le_pumpkinEdgePack_iff_hasPumpkinMinor [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) : 1 ≤ pumpkinEdgePack G r ↔ G.HasPumpkinMinor r := by
  rw [le_pumpkinEdgePack_iff hr, isEdgePumpkinPacking_one_iff]

/-- For `1 ≤ r`, `pumpkinEdgePack G r = 0` iff `G` has no $\theta_r$-minor. -/
theorem pumpkinEdgePack_eq_zero_iff [Finite V] (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    pumpkinEdgePack G r = 0 ↔ ¬ G.HasPumpkinMinor r := by
  rw [← one_le_pumpkinEdgePack_iff_hasPumpkinMinor G hr]; omega

/-- Graph isomorphisms preserve `pumpkinEdgePack`. -/
theorem Iso.pumpkinEdgePack_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : pumpkinEdgePack H r = pumpkinEdgePack G r := by
  rw [pumpkinEdgePack_def, pumpkinEdgePack_def]
  congr 1; ext k; exact Iso.isEdgePumpkinPacking_iff e

/-- Vertex-disjoint $\theta_r$-models are also edge-disjoint:
`G.pumpkinVertexPack r ≤ pumpkinEdgePack G r` for `1 ≤ r`. -/
theorem pumpkinVertexPack_le_pumpkinEdgePack [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) : G.pumpkinVertexPack r ≤ pumpkinEdgePack G r := by
  rw [le_pumpkinEdgePack_iff hr]
  obtain ⟨A, B, hM, hD⟩ := G.isVertexPumpkinPacking_pumpkinVertexPack r
  refine ⟨fun i ↦ (⊤ : G.Subgraph).induce (A i ∪ B i),
    fun i ↦ (hM i).isEdgePumpkinModel_induce_union, fun i j hij ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ u v => exact Set.disjoint_left.mp (hD hij) he₁.1 he₂.1

/-- `pumpkinEdgePack` on an induced subgraph is at most `pumpkinEdgePack` on `G`. -/
theorem pumpkinEdgePack_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) {r : ℕ}
    (hr : 1 ≤ r) : pumpkinEdgePack (G.induce S) r ≤ pumpkinEdgePack G r :=
  (le_pumpkinEdgePack_iff hr).mpr (isEdgePumpkinPacking_pumpkinEdgePack (G.induce S) hr).of_induce

/-- Monotonicity of `pumpkinEdgePack` on induced subgraphs for `1 ≤ r`. -/
theorem pumpkinEdgePack_induce_mono [Finite V] (G : SimpleGraph V) {S₁ S₂ : Set V}
    (hS : S₁ ⊆ S₂) {r : ℕ} (hr : 1 ≤ r) :
    pumpkinEdgePack (G.induce S₁) r ≤ pumpkinEdgePack (G.induce S₂) r := by
  rw [le_pumpkinEdgePack_iff hr]
  obtain ⟨M, hM, hsub, hD⟩ := (isEdgePumpkinPacking_pumpkinEdgePack (G.induce S₁) hr).map_induce
  let f : G.induce S₂ →g G := (Embedding.induce S₂).toHom
  refine ⟨fun i ↦ (M i).comap f, fun i ↦ (hM i).comap_induce ((hsub i).trans hS),
    fun i j hij ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ x y =>
    exact Set.disjoint_left.mp (hD hij) (Subgraph.mem_edgeSet.mpr he₁.2)
      (Subgraph.mem_edgeSet.mpr he₂.2)

/-- Inducing on `Set.univ` preserves `pumpkinEdgePack`. -/
@[simp]
theorem pumpkinEdgePack_induce_univ (G : SimpleGraph V) (r : ℕ) :
    pumpkinEdgePack (G.induce (Set.univ : Set V)) r = pumpkinEdgePack G r := by
  let e : G.induce (Set.univ : Set V) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, trivial⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact (Iso.pumpkinEdgePack_eq e r).symm

/-- An edge subset `F ⊆ G.edgeSet` is a *$\theta_r$-edge-hitting set* of `G` if it meets
`M.edgeSet` for every subgraph $\theta_r$-model `M` in `G`. -/
@[expose] def IsPumpkinEdgeHittingSet (G : SimpleGraph V) (r : ℕ) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ M : G.Subgraph, G.IsEdgePumpkinModel r M → (F ∩ M.edgeSet).Nonempty

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPumpkinEdgeHittingSet`. -/
lemma isPumpkinEdgeHittingSet_def (G : SimpleGraph V) (r : ℕ) (F : Set (Sym2 V)) :
    IsPumpkinEdgeHittingSet G r F =
      (F ⊆ G.edgeSet ∧ ∀ M : G.Subgraph, G.IsEdgePumpkinModel r M → (F ∩ M.edgeSet).Nonempty) :=
  rfl

/-- Equivalence expanding `PaperLib.SimpleGraph.IsPumpkinEdgeHittingSet`. -/
@[grind =]
lemma isPumpkinEdgeHittingSet_iff {G : SimpleGraph V} {r : ℕ} {F : Set (Sym2 V)} :
    IsPumpkinEdgeHittingSet G r F ↔
      F ⊆ G.edgeSet ∧ ∀ M : G.Subgraph, G.IsEdgePumpkinModel r M → (F ∩ M.edgeSet).Nonempty :=
  Iff.rfl

/-- For `1 ≤ r`, `G.edgeSet` is a $\theta_r$-edge-hitting set of `G`. -/
theorem isPumpkinEdgeHittingSet_edgeSet (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    IsPumpkinEdgeHittingSet G r G.edgeSet :=
  ⟨Set.Subset.rfl, fun M hM ↦ let ⟨e, he⟩ := hM.nonempty_edgeSet hr; ⟨e, M.edgeSet_subset he, he⟩⟩

/-- `∅` is a $\theta_r$-edge-hitting set of `G` iff `G` has no $\theta_r$-minor. -/
theorem isPumpkinEdgeHittingSet_empty_iff {G : SimpleGraph V} {r : ℕ} :
    IsPumpkinEdgeHittingSet G r ∅ ↔ ¬ G.HasPumpkinMinor r := by
  rw [hasPumpkinMinor_iff_exists_isEdgePumpkinModel]
  exact ⟨fun ⟨_, h⟩ ⟨M, hM⟩ ↦ let ⟨_, he, _⟩ := h M hM; he,
    fun hno ↦ ⟨Set.empty_subset _, fun M hM ↦ (hno ⟨M, hM⟩).elim⟩⟩

private lemma sym2_map_iso_symm_cancel {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (e : G₁ ≃g G₂) (g : Sym2 U₂) :
    Sym2.map e (Sym2.map e.symm g) = g := by
  induction g using Sym2.ind with | _ a b => simp

/-- Graph isomorphisms preserve $\theta_r$-edge-hitting sets. -/
theorem Iso.isPumpkinEdgeHittingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} {F : Set (Sym2 V)} :
    IsPumpkinEdgeHittingSet H r (Sym2.map e '' F) ↔ IsPumpkinEdgeHittingSet G r F := by
  have himgE : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext f; induction f using Sym2.ind with
    | _ u v =>
      constructor
      · rintro ⟨g, hg, heq⟩; induction g using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [H.mem_edgeSet.mpr (e.map_rel_iff.mpr (G.mem_edgeSet.mp hg)),
            H.mem_edgeSet.mpr (e.map_rel_iff.mpr (G.mem_edgeSet.mp hg).symm)]
      · intro h; refine ⟨s(e.symm u, e.symm v),
          G.mem_edgeSet.mpr (e.symm.map_rel_iff.mpr (H.mem_edgeSet.mp h)), ?_⟩
        simp [Sym2.map_mk]
  have hsub_iff : Sym2.map e '' F ⊆ H.edgeSet ↔ F ⊆ G.edgeSet := by
    rw [← himgE, Set.image_subset_image_iff (Sym2.map.injective e.injective)]
  constructor
  · intro ⟨hsub, h⟩
    refine ⟨hsub_iff.mp hsub, fun M hM ↦ ?_⟩
    obtain ⟨_, ⟨f, hfF, rfl⟩, hfM⟩ :=
      h (M.map e.toHom) ((Iso.isEdgePumpkinModel_map_iff e).mpr hM)
    rw [Subgraph.edgeSet_map] at hfM
    obtain ⟨g, hgM, hgf⟩ := hfM
    exact ⟨f, hfF, (Sym2.map.injective e.injective hgf) ▸ hgM⟩
  · intro ⟨hsub, h⟩
    refine ⟨hsub_iff.mpr hsub, fun M hM ↦ ?_⟩
    obtain ⟨f, hfF, hfM⟩ :=
      h (M.map e.symm.toHom) ((Iso.isEdgePumpkinModel_map_iff e.symm).mpr hM)
    rw [Subgraph.edgeSet_map] at hfM
    obtain ⟨g, hgM, rfl⟩ := hfM
    exact ⟨g, ⟨Sym2.map e.symm g, hfF, sym2_map_iso_symm_cancel e g⟩, hgM⟩

/-- Minimum cardinality of a finite $\theta_r$-edge-hitting set of a simple graph `G`. -/
@[expose] noncomputable def pumpkinEdgeCover (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ IsPumpkinEdgeHittingSet G r F ∧ F.ncard = k}

/-- Definitional expansion of `PaperLib.SimpleGraph.pumpkinEdgeCover`. -/
lemma pumpkinEdgeCover_def (G : SimpleGraph V) (r : ℕ) :
    pumpkinEdgeCover G r =
      sInf {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ IsPumpkinEdgeHittingSet G r F ∧ F.ncard = k} :=
  rfl

/-- For `1 ≤ r` on a finite graph, `pumpkinEdgeCover G r` is attained by a $\theta_r$-edge-hitting
set. -/
theorem exists_isPumpkinEdgeHittingSet_ncard_eq [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ F : Set (Sym2 V), IsPumpkinEdgeHittingSet G r F ∧ F.ncard = pumpkinEdgeCover G r := by
  obtain ⟨F, _, hF, hcard⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ F : Set (Sym2 V), F.Finite ∧ IsPumpkinEdgeHittingSet G r F ∧ F.ncard = k})
    ⟨G.edgeSet.ncard, G.edgeSet, Set.toFinite G.edgeSet, isPumpkinEdgeHittingSet_edgeSet G hr, rfl⟩
  exact ⟨F, hF, hcard⟩

/-- Any $\theta_r$-edge-hitting set on a finite graph bounds `pumpkinEdgeCover G r` from above. -/
theorem IsPumpkinEdgeHittingSet.pumpkinEdgeCover_le [Finite V] {G : SimpleGraph V} {r : ℕ}
    {F : Set (Sym2 V)} (hF : IsPumpkinEdgeHittingSet G r F) : pumpkinEdgeCover G r ≤ F.ncard :=
  Nat.sInf_le ⟨F, Set.toFinite F, hF, rfl⟩

/-- Characterization of `pumpkinEdgeCover G r ≤ k` for `1 ≤ r` on finite graphs. -/
theorem pumpkinEdgeCover_le_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} (hr : 1 ≤ r) :
    pumpkinEdgeCover G r ≤ k ↔
      ∃ F : Set (Sym2 V), IsPumpkinEdgeHittingSet G r F ∧ F.ncard ≤ k :=
  ⟨fun hle ↦ let ⟨F, hF, hc⟩ := exists_isPumpkinEdgeHittingSet_ncard_eq G hr; ⟨F, hF, hc ▸ hle⟩,
   fun ⟨_, hF, hc⟩ ↦ hF.pumpkinEdgeCover_le.trans hc⟩

/-- Graph isomorphisms preserve `pumpkinEdgeCover`. -/
theorem Iso.pumpkinEdgeCover_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : pumpkinEdgeCover H r = pumpkinEdgeCover G r := by
  rw [pumpkinEdgeCover_def, pumpkinEdgeCover_def]
  congr 1; ext k; constructor
  · rintro ⟨T, hTfin, hT, rfl⟩
    have himg : Sym2.map e '' (Sym2.map e.symm '' T) = T := by
      ext f; constructor
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; rwa [sym2_map_iso_symm_cancel e g]
      · intro hf; exact ⟨Sym2.map e.symm f, ⟨f, hf, rfl⟩, sym2_map_iso_symm_cancel e f⟩
    exact ⟨Sym2.map e.symm '' T, hTfin.image _,
      (Iso.isPumpkinEdgeHittingSet_image_iff e).mp (himg.symm ▸ hT),
      Set.ncard_image_of_injective T (Sym2.map.injective e.symm.injective)⟩
  · rintro ⟨S, hSfin, hS, rfl⟩
    exact ⟨Sym2.map e '' S, hSfin.image _, (Iso.isPumpkinEdgeHittingSet_image_iff e).mpr hS,
      Set.ncard_image_of_injective S (Sym2.map.injective e.injective)⟩

/-- **Weak edge duality**: for `1 ≤ r`, `pumpkinEdgePack G r ≤ pumpkinEdgeCover G r`. -/
theorem pumpkinEdgePack_le_pumpkinEdgeCover [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) : pumpkinEdgePack G r ≤ pumpkinEdgeCover G r := by
  obtain ⟨M, hM, hD⟩ := isEdgePumpkinPacking_pumpkinEdgePack G hr
  obtain ⟨F, hF, hcard⟩ := exists_isPumpkinEdgeHittingSet_ncard_eq G hr
  let f : Fin (pumpkinEdgePack G r) → Sym2 V := fun i ↦ (hF.2 (M i) (hM i)).some
  have hmaps : Set.MapsTo f Set.univ F := fun i _ ↦ (hF.2 (M i) (hM i)).some_mem.1
  have hinj : Set.InjOn f Set.univ := fun i _ j _ heq ↦ by
    by_contra hij
    have hi : f i ∈ (M i).edgeSet := (hF.2 (M i) (hM i)).some_mem.2
    have hj : f j ∈ (M j).edgeSet := (hF.2 (M j) (hM j)).some_mem.2
    exact Set.disjoint_left.mp (hD hij) hi (heq ▸ hj)
  simpa [hcard] using Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite F)

/-- For `1 ≤ r`, `pumpkinEdgeCover G r = 0` iff `pumpkinEdgePack G r = 0`. -/
theorem pumpkinEdgeCover_eq_zero_iff_pumpkinEdgePack_eq_zero [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) : pumpkinEdgeCover G r = 0 ↔ pumpkinEdgePack G r = 0 := by
  refine ⟨fun hcov ↦ by have := pumpkinEdgePack_le_pumpkinEdgeCover G hr; omega, fun hpack ↦ ?_⟩
  have hno : ¬ G.HasPumpkinMinor r := (pumpkinEdgePack_eq_zero_iff G hr).mp hpack
  simpa using (isPumpkinEdgeHittingSet_empty_iff.mpr hno).pumpkinEdgeCover_le

/-- The set of edges of `G` incident to at least one vertex in `S : Set V`. -/
@[expose] def incidentEdges (G : SimpleGraph V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ v ∈ S, v ∈ e}

/-- Definitional expansion of `PaperLib.SimpleGraph.incidentEdges`. -/
lemma incidentEdges_def (G : SimpleGraph V) (S : Set V) :
    incidentEdges G S = {e ∈ G.edgeSet | ∃ v ∈ S, v ∈ e} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.incidentEdges`. -/
@[grind =]
lemma mem_incidentEdges_iff {G : SimpleGraph V} {S : Set V} {e : Sym2 V} :
    e ∈ incidentEdges G S ↔ e ∈ G.edgeSet ∧ ∃ v ∈ S, v ∈ e := Iff.rfl

/-- `incidentEdges G S` is a subset of `G.edgeSet`. -/
theorem incidentEdges_subset_edgeSet (G : SimpleGraph V) (S : Set V) :
    incidentEdges G S ⊆ G.edgeSet := fun _ h ↦ h.1

/-- Monotonicity of `incidentEdges` in the vertex set. -/
theorem incidentEdges_mono {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) :
    incidentEdges G S ⊆ incidentEdges G T :=
  fun _ ⟨he, v, hv, hve⟩ ↦ ⟨he, v, h hv, hve⟩

/-- No edges are incident to the empty vertex set. -/
@[simp]
lemma incidentEdges_empty (G : SimpleGraph V) : incidentEdges G ∅ = ∅ := by
  ext e; simp [mem_incidentEdges_iff]

/-- `incidentEdges` distributes over union. -/
theorem incidentEdges_union (G : SimpleGraph V) (S T : Set V) :
    incidentEdges G (S ∪ T) = incidentEdges G S ∪ incidentEdges G T := by
  ext e
  simp only [mem_incidentEdges_iff, Set.mem_union]
  constructor
  · rintro ⟨he, v, hv | hv, hve⟩
    · exact Or.inl ⟨he, v, hv, hve⟩
    · exact Or.inr ⟨he, v, hv, hve⟩
  · rintro (⟨he, v, hv, hve⟩ | ⟨he, v, hv, hve⟩)
    · exact ⟨he, v, Or.inl hv, hve⟩
    · exact ⟨he, v, Or.inr hv, hve⟩

/-- `incidentEdges G S` is the union of vertex incidence sets over `v ∈ S`. -/
theorem incidentEdges_eq_biUnion (G : SimpleGraph V) (S : Set V) :
    incidentEdges G S = ⋃ v ∈ S, G.incidenceSet v := by
  ext e
  simp only [mem_incidentEdges_iff, Set.mem_iUnion]
  exact ⟨fun ⟨he, v, hvS, hve⟩ ↦ ⟨v, hvS, he, hve⟩, fun ⟨v, hvS, he, hve⟩ ↦ ⟨he, v, hvS, hve⟩⟩

/-- For `1 ≤ r`, the edges incident to any $\theta_r$-vertex-hitting set `S` form a
$\theta_r$-edge-hitting set. -/
theorem isPumpkinEdgeHittingSet_incidentEdges {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    {S : Set V} (hS : G.IsPumpkinVertexHittingSet r S) :
    IsPumpkinEdgeHittingSet G r (incidentEdges G S) := by
  refine ⟨incidentEdges_subset_edgeSet G S, fun M hM ↦ ?_⟩
  obtain ⟨A, B, hverts, hAB⟩ := hM.exists_isVertexPumpkinModel
  obtain ⟨v, hvS, hvAB⟩ := hS A B hAB
  obtain ⟨e, heM, hve⟩ := hM.exists_mem_edgeSet_incident hr (hverts ▸ hvAB)
  exact ⟨e, ⟨M.edgeSet_subset heM, v, hvS, hve⟩, heM⟩

/-- On a finite graph, `(incidentEdges G S).ncard ≤ G.maxDegree * S.ncard`. -/
theorem ncard_incidentEdges_le_maxDegree_mul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : (incidentEdges G S).ncard ≤ G.maxDegree * S.ncard := by
  classical
  let s : Finset V := (Set.toFinite S).toFinset
  have hS : (s : Set V) = S := Set.Finite.coe_toFinset _
  have hcoe : ((s.biUnion fun v ↦ G.incidenceFinset v : Finset (Sym2 V)) : Set (Sym2 V)) =
      incidentEdges G S := by
    rw [Finset.coe_biUnion, hS, incidentEdges_eq_biUnion]
    exact Set.iUnion₂_congr fun v _ ↦ G.coe_incidenceFinset v
  calc (incidentEdges G S).ncard
      = (s.biUnion fun v ↦ G.incidenceFinset v).card := by rw [← hcoe, Set.ncard_coe_finset]
    _ ≤ ∑ v ∈ s, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ s, G.degree v := Finset.sum_congr rfl fun v _ ↦ G.card_incidenceFinset_eq_degree v
    _ ≤ ∑ _v ∈ s, G.maxDegree := Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = s.card * G.maxDegree := by simp
    _ = G.maxDegree * S.ncard := by rw [Nat.mul_comm, ← Set.ncard_coe_finset, hS]

/-- **Maximum-degree cover transfer**: for `1 ≤ r`,
`pumpkinEdgeCover G r ≤ G.maxDegree * G.pumpkinVertexCover r`. -/
theorem pumpkinEdgeCover_le_maxDegree_mul_pumpkinVertexCover [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    pumpkinEdgeCover G r ≤ G.maxDegree * G.pumpkinVertexCover r := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isPumpkinVertexHittingSet_ncard_eq r
  calc pumpkinEdgeCover G r
      ≤ (incidentEdges G S).ncard :=
        (isPumpkinEdgeHittingSet_incidentEdges hr hS).pumpkinEdgeCover_le
    _ ≤ G.maxDegree * S.ncard := ncard_incidentEdges_le_maxDegree_mul G S
    _ = G.maxDegree * G.pumpkinVertexCover r := by rw [hcard]

end EdgePackingAndCover

/-! ### Edge-Erdős–Pósa gap predicate -/

section EdgeErdosPosaGap

/-- A function `h : ℕ → ℕ` is an *edge-Erdős–Pósa gap for $\theta_r$* if every finite simple graph
`G` on `V : Type` satisfies `pumpkinEdgeCover G r ≤ h (pumpkinEdgePack G r)`. -/
@[expose] def IsEdgeErdosPosaGapForPumpkin (r : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), pumpkinEdgeCover G r ≤ h (pumpkinEdgePack G r)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEdgeErdosPosaGapForPumpkin`. -/
lemma isEdgeErdosPosaGapForPumpkin_def (r : ℕ) (h : ℕ → ℕ) :
    IsEdgeErdosPosaGapForPumpkin r h =
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        pumpkinEdgeCover G r ≤ h (pumpkinEdgePack G r) := rfl

/-- Equivalence expanding `PaperLib.SimpleGraph.IsEdgeErdosPosaGapForPumpkin`. -/
@[grind =]
lemma isEdgeErdosPosaGapForPumpkin_iff {r : ℕ} {h : ℕ → ℕ} :
    IsEdgeErdosPosaGapForPumpkin r h ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        pumpkinEdgeCover G r ≤ h (pumpkinEdgePack G r) := Iff.rfl

/-- Universe-polymorphic application of `IsEdgeErdosPosaGapForPumpkin` via `Finite.equivFin`. -/
theorem IsEdgeErdosPosaGapForPumpkin.apply.{u} {r : ℕ} {h : ℕ → ℕ}
    (hh : IsEdgeErdosPosaGapForPumpkin r h) {V : Type u} [Finite V] (G : SimpleGraph V) :
    pumpkinEdgeCover G r ≤ h (pumpkinEdgePack G r) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let φ : G ≃g G.map e := Iso.map e G
  have hle := hh (Fin (Nat.card V)) (G.map e)
  rwa [Iso.pumpkinEdgeCover_eq φ r, Iso.pumpkinEdgePack_eq φ r] at hle

/-- Dichotomy form of a monotone edge-Erdős–Pósa gap function. -/
theorem IsEdgeErdosPosaGapForPumpkin.pack_or_cover.{u} {r : ℕ} {h : ℕ → ℕ}
    (hh : IsEdgeErdosPosaGapForPumpkin r h) (hmono : Monotone h) {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    k + 1 ≤ pumpkinEdgePack G r ∨ pumpkinEdgeCover G r ≤ h k := by
  by_cases hp : k + 1 ≤ pumpkinEdgePack G r
  · exact Or.inl hp
  · exact Or.inr ((hh.apply G).trans (hmono (by omega)))

end EdgeErdosPosaGap

end PaperLib.SimpleGraph
