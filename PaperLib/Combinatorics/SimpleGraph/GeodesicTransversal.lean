module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Geodesics, Geodesic Transversals, and Geodesic Packings of Simple Graphs

This module develops shortest paths (geodesics, building on `SimpleGraph.Walk.IsGeodesic` from
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic`), maximal
geodesics, geodesic transversals and the geodesic transversal number $\mathrm{gt}(G)$, geodesic
packings and the geodesic packing number $\mathrm{gpack}(G)$, weak duality
$\mathrm{gpack}(G) \le \mathrm{gt}(G)$, exact star-graph evaluations, and maximal geodesics and
packing bounds on Hamming graphs and hypercubes:

1. **Geodesics, subwalks, and maximal geodesics**: `SimpleGraph.Walk.isGeodesic_iff_edist`,
   `SimpleGraph.Walk.IsGeodesic.of_isSubwalk`,
   `SimpleGraph.Walk.IsMaximalGeodesic`, `SimpleGraph.Walk.isMaximalGeodesic_iff_undirected`,
   `SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj`,
   `SimpleGraph.Walk.IsGeodesic.exists_isMaximalGeodesic_isSubwalk`, and
   `SimpleGraph.exists_isMaximalGeodesic_of_nonempty`.
2. **Geodesic transversals and star graphs**: `SimpleGraph.IsGeodesicTransversal`,
   `SimpleGraph.geodesicTransversalNum`, `SimpleGraph.exists_finset_card_eq_geodesicTransversalNum`,
   `SimpleGraph.geodesicTransversalNum_le_card`, `SimpleGraph.one_le_geodesicTransversalNum`,
   `SimpleGraph.Iso.geodesicTransversalNum_eq`,
   `SimpleGraph.isGeodesicTransversal_starGraph_singleton`, and
   `SimpleGraph.geodesicTransversalNum_starGraph`.
3. **Geodesic packings, weak duality, and uniform-length packing bounds**:
   `SimpleGraph.IsGeodesicPacking`, `SimpleGraph.geodesicPackingNum`,
   `SimpleGraph.card_le_card_of_isGeodesicPacking_isGeodesicTransversal`,
   `SimpleGraph.geodesicPackingNum_le_geodesicTransversalNum`,
   `SimpleGraph.one_le_geodesicPackingNum`, `SimpleGraph.exists_finset_card_eq_geodesicPackingNum`,
   `SimpleGraph.card_le_geodesicPackingNum`, `SimpleGraph.Iso.geodesicPackingNum_eq`, and
   `SimpleGraph.mul_geodesicPackingNum_le_card_of_forall_length_eq`.
4. **Maximal geodesics and geodesic packing in Hamming graphs and hypercubes**:
   `SimpleGraph.isMaximalGeodesic_uniformHammingGraph_iff`,
   `SimpleGraph.length_eq_of_isMaximalGeodesic_uniformHammingGraph`,
   `SimpleGraph.isMaximalGeodesic_hypercubeGraph_iff`,
   `SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph`, `SimpleGraph.walkOfStepSeq`,
   `SimpleGraph.coordFlipSeq`, `SimpleGraph.uniformHammingPermWalk`,
   `SimpleGraph.getVert_uniformHammingPermWalk`,
   `SimpleGraph.isMaximalGeodesic_uniformHammingPermWalk`, `SimpleGraph.hypercubeFlipSeq`,
   `SimpleGraph.hypercubePermWalk`, `SimpleGraph.getVert_hypercubePermWalk`,
   `SimpleGraph.isMaximalGeodesic_hypercubePermWalk`,
   `SimpleGraph.mul_geodesicPackingNum_uniformHammingGraph_le`, and
   `SimpleGraph.geodesicPackingNum_uniformHammingGraph_le`.
5. **Non-vacuity `[Nontrivial]` witnesses**: positive and negative witnesses for
   `IsGeodesicTransversal` and `IsGeodesicPacking` on `starGraph (0 : Fin 3)` and
   `hypercubeGraph 2`.

## Main declarations

* `Walk.isGeodesic_iff_edist`, `Walk.isGeodesic_nil`, `Walk.isGeodesic_cons_nil`,
  `Walk.isGeodesic_reverse_iff`, `Walk.IsGeodesic.of_append_left`,
  `Walk.IsGeodesic.of_append_right`, `Walk.IsGeodesic.map_iso`, `Walk.IsGeodesic.of_isSubwalk`.
* `Walk.IsMaximalGeodesic`, `Walk.isMaximalGeodesic_def`, `Walk.IsMaximalGeodesic.isGeodesic`,
  `Walk.IsMaximalGeodesic.isPath`, `Walk.IsMaximalGeodesic.reverse`,
  `Walk.isMaximalGeodesic_reverse_iff`, `Walk.isMaximalGeodesic_iff_undirected`,
  `Walk.IsMaximalGeodesic.map_iso`, `Walk.isMaximalGeodesic_iff_forall_adj`,
  `Walk.IsGeodesic.exists_isMaximalGeodesic_isSubwalk`, `exists_isMaximalGeodesic_of_nonempty`.
* `IsGeodesicTransversal`, `isGeodesicTransversal_def`, `IsGeodesicTransversal.mono`,
  `isGeodesicTransversal_univ`, `geodesicTransversalNum`, `geodesicTransversalNum_def`,
  `exists_finset_card_eq_geodesicTransversalNum`, `geodesicTransversalNum_le_card`,
  `geodesicTransversalNum_le_of_isGeodesicTransversal`, `one_le_geodesicTransversalNum`,
  `Iso.isGeodesicTransversal_iff`, `Iso.geodesicTransversalNum_eq`,
  `isGeodesicTransversal_starGraph_singleton`, `geodesicTransversalNum_starGraph`.
* `IsGeodesicPacking`, `isGeodesicPacking_def`, `isGeodesicPacking_empty`,
  `isGeodesicPacking_singleton`, `geodesicPackingNum`, `geodesicPackingNum_def`,
  `card_le_card_of_isGeodesicPacking_isGeodesicTransversal`,
  `geodesicPackingNum_le_geodesicTransversalNum`, `one_le_geodesicPackingNum`,
  `exists_finset_card_eq_geodesicPackingNum`, `card_le_geodesicPackingNum`,
  `Iso.geodesicPackingNum_eq`, `mul_geodesicPackingNum_le_card_of_forall_length_eq`.
* `isMaximalGeodesic_uniformHammingGraph_iff`, `length_eq_of_isMaximalGeodesic_uniformHammingGraph`,
  `isMaximalGeodesic_hypercubeGraph_iff`, `length_eq_of_isMaximalGeodesic_hypercubeGraph`,
  `walkOfStepSeq`, `length_walkOfStepSeq`, `getVert_walkOfStepSeq`, `coordFlipSeq`,
  `uniformHammingPermWalk`, `getVert_uniformHammingPermWalk`,
  `length_uniformHammingPermWalk`, `isMaximalGeodesic_uniformHammingPermWalk`,
  `hypercubeFlipSeq`, `hypercubePermWalk`, `getVert_hypercubePermWalk`,
  `length_hypercubePermWalk`, `isMaximalGeodesic_hypercubePermWalk`,
  `mul_geodesicPackingNum_uniformHammingGraph_le`, `geodesicPackingNum_uniformHammingGraph_le`.
* `not_isGeodesic_starGraph_fin_three_backtrack`,
  `isGeodesic_not_isMaximalGeodesic_starGraph_fin_three_edge`,
  `isGeodesicTransversal_starGraph_fin_three_witness`,
  `not_isGeodesicTransversal_starGraph_fin_three_empty`,
  `isGeodesicPacking_hypercubeGraph_two_witness`, `not_isGeodesicPacking_hypercubeGraph_two_pair`.

## References

* Vesna Iršič, Sandi Klavžar, Gregor Rus, James Tuite, *General position polynomials*,
  arXiv:2401.05696 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Geodesics, Subwalks, and Maximal Geodesics -/

namespace Walk

section Geodesics
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A walk is a geodesic if and only if its cast length equals `G.edist u v`. -/
theorem isGeodesic_iff_edist {u v : V} (p : G.Walk u v) :
    p.IsGeodesic ↔ (p.length : ℕ∞) = G.edist u v := by
  have hr : G.Reachable u v := ⟨p⟩
  rw [isGeodesic_iff, ← hr.coe_dist_eq_edist, Nat.cast_inj]

/-- The trivial walk `Walk.nil` is a geodesic. -/
theorem isGeodesic_nil {u : V} : (nil : G.Walk u u).IsGeodesic := by simp

/-- A single-edge walk `cons h nil` is a geodesic. -/
theorem isGeodesic_cons_nil {u v : V} (h : G.Adj u v) :
    (cons h nil : G.Walk u v).IsGeodesic := by simp [dist_eq_one_iff_adj.mpr h]

/-- A walk is a geodesic if and only if its reversal is a geodesic. -/
theorem isGeodesic_reverse_iff {u v : V} (p : G.Walk u v) :
    p.reverse.IsGeodesic ↔ p.IsGeodesic :=
  ⟨fun h ↦ p.reverse_reverse ▸ h.reverse, IsGeodesic.reverse⟩

/-- The left factor of a geodesic concatenation is a geodesic. -/
theorem IsGeodesic.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hpq : (p.append q).IsGeodesic) : p.IsGeodesic :=
  length_eq_dist_of_subwalk hpq (isSubwalk_of_append_left rfl)

/-- The right factor of a geodesic concatenation is a geodesic. -/
theorem IsGeodesic.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hpq : (p.append q).IsGeodesic) : q.IsGeodesic :=
  length_eq_dist_of_subwalk hpq (isSubwalk_of_append_right rfl)

/-- Graph isomorphisms preserve geodesics. -/
theorem IsGeodesic.map_iso {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic) (e : G ≃g H) :
    (p.map e.toHom).IsGeodesic := by
  rw [isGeodesic_iff, length_map]; exact hp.trans (e.dist_eq u v).symm

/-- Any contiguous subwalk of a geodesic walk is itself a geodesic. -/
theorem IsGeodesic.of_isSubwalk {u v x y : V} {p : G.Walk u v} {q : G.Walk x y}
    (hq : q.IsGeodesic) (hpq : p.IsSubwalk q) : p.IsGeodesic :=
  hq.subwalk hpq
end Geodesics

section MaximalGeodesics
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A walk `p : G.Walk u v` is a **maximal geodesic** if it is a geodesic and no geodesic walk
containing `p` as a subwalk is strictly longer than `p`. -/
def IsMaximalGeodesic {u v : V} (p : G.Walk u v) : Prop :=
  p.IsGeodesic ∧
    ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsGeodesic → p.IsSubwalk q → q.length ≤ p.length

/-- Definitional expansion of `SimpleGraph.Walk.IsMaximalGeodesic`. -/
theorem isMaximalGeodesic_def {u v : V} (p : G.Walk u v) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧
        ∀ ⦃x y : V⦄ (q : G.Walk x y),
          q.IsGeodesic → p.IsSubwalk q → q.length ≤ p.length :=
  Iff.rfl

/-- Every maximal geodesic is a geodesic. -/
theorem IsMaximalGeodesic.isGeodesic {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic) :
    p.IsGeodesic := hp.1

/-- Every maximal geodesic is a simple path. -/
theorem IsMaximalGeodesic.isPath {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic) :
    p.IsPath := hp.isGeodesic.isPath

/-- The reversal of a maximal geodesic is a maximal geodesic. -/
theorem IsMaximalGeodesic.reverse {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic) :
    p.reverse.IsMaximalGeodesic := by
  refine ⟨hp.isGeodesic.reverse, fun x y q hq hsub ↦ ?_⟩
  rw [← isSubwalk_reverse_iff, p.reverse_reverse] at hsub
  simpa using hp.2 q.reverse hq.reverse hsub

/-- A walk is a maximal geodesic if and only if its reversal is a maximal geodesic. -/
@[simp] theorem isMaximalGeodesic_reverse_iff {u v : V} (p : G.Walk u v) :
    p.reverse.IsMaximalGeodesic ↔ p.IsMaximalGeodesic :=
  ⟨fun h ↦ p.reverse_reverse ▸ h.reverse, IsMaximalGeodesic.reverse⟩

/-- Undirected characterization of maximal geodesics: a geodesic `p` is maximal if and only if no
geodesic containing either `p` or `p.reverse` as a subwalk is strictly longer than `p`. -/
theorem isMaximalGeodesic_iff_undirected {u v : V} (p : G.Walk u v) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧ ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsGeodesic →
        (p.IsSubwalk q ∨ p.reverse.IsSubwalk q) → q.length ≤ p.length := by
  refine ⟨fun hp ↦ ⟨hp.isGeodesic, fun x y q hq hsub ↦ ?_⟩,
    fun ⟨hp, hmax⟩ ↦ ⟨hp, fun x y q hq hsub ↦ hmax q hq (Or.inl hsub)⟩⟩
  rcases hsub with hsub | hsub
  · exact hp.2 q hq hsub
  · exact (hp.reverse.2 q hq hsub).trans_eq p.length_reverse

/-- Graph isomorphisms preserve maximal geodesics. -/
theorem IsMaximalGeodesic.map_iso {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic)
    (e : G ≃g H) : (p.map e.toHom).IsMaximalGeodesic := by
  refine ⟨hp.isGeodesic.map_iso e, fun x y q hq hsub ↦ ?_⟩
  have hq' : (q.map e.symm.toHom).IsGeodesic := hq.map_iso e.symm
  have hsub' : p.IsSubwalk (q.map e.symm.toHom) := by
    rw [isSubwalk_iff_support_isInfix] at hsub ⊢
    simp only [support_map] at hsub ⊢
    have hmap : List.map (fun z ↦ e.symm (e z)) p.support = p.support := by simp
    simpa [hmap] using hsub.map e.symm
  simpa using hp.2 (q.map e.symm.toHom) hq' hsub'

private lemma eq_nil_of_append_geodesic_left {u v x : V} {q₁ : G.Walk x u} {p : G.Walk u v}
    (hgeo : (q₁.append p).IsGeodesic)
    (hleft : ∀ u', G.Adj u' u → G.dist u' v ≤ G.dist u v) :
    q₁.length = 0 := by
  cases q₁ using concatRec with
  | Hnil => rfl
  | Hconcat r hadj =>
    have hlast_geo : (cons hadj p).IsGeodesic :=
      hgeo.of_isSubwalk (by rw [concat_append]; exact isSubwalk_of_append_right rfl)
    have hp_geo : p.IsGeodesic := hlast_geo.of_isSubwalk (isSubwalk_cons p hadj)
    have hle := hleft _ hadj
    rw [isGeodesic_iff, length_cons] at hlast_geo
    rw [isGeodesic_iff] at hp_geo
    omega

private lemma eq_nil_of_append_geodesic_right {u v y : V} {p : G.Walk u v} {q₂ : G.Walk v y}
    (hgeo : (p.append q₂).IsGeodesic)
    (hright : ∀ v', G.Adj v v' → G.dist u v' ≤ G.dist u v) :
    q₂.length = 0 := by
  cases q₂ with
  | nil => rfl
  | cons hadj r =>
    have hfirst_geo : (p.concat hadj).IsGeodesic := by
      refine hgeo.of_isSubwalk ⟨nil, r, ?_⟩; rw [nil_append, concat_append]
    have hp_geo : p.IsGeodesic := hfirst_geo.of_isSubwalk (isSubwalk_concat p hadj)
    have hle := hright _ hadj
    rw [isGeodesic_iff, length_concat] at hfirst_geo
    rw [isGeodesic_iff] at hp_geo
    omega

/-- **Endpoint characterization of maximal geodesics**: a geodesic walk `p : G.Walk u v` is maximal
if and only if neither endpoint admits an adjacent vertex strictly farther from the opposite
endpoint. -/
theorem isMaximalGeodesic_iff_forall_adj {u v : V} (p : G.Walk u v) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧
        (∀ u', G.Adj u' u → G.dist u' v ≤ G.dist u v) ∧
        (∀ v', G.Adj v v' → G.dist u v' ≤ G.dist u v) := by
  refine ⟨fun ⟨hp, hmax⟩ ↦ ⟨hp, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩,
    fun ⟨hp, hleft, hright⟩ ↦ ⟨hp, fun x y q hq hsub ↦ ?_⟩⟩
  · by_contra! hlt
    have hdist : G.dist u' v ≤ (cons hu' p).length := dist_le (cons hu' p)
    have hcons_geo : (cons hu' p).IsGeodesic := by
      rw [isGeodesic_iff]
      have hlen : (cons hu' p).length = G.dist u v + 1 := by
        rw [length_cons, isGeodesic_iff.mp hp]
      omega
    have hle := hmax (cons hu' p) hcons_geo (isSubwalk_cons p hu')
    simp at hle
  · by_contra! hlt
    have hdist : G.dist u v' ≤ (p.concat hv').length := dist_le (p.concat hv')
    have hconcat_geo : (p.concat hv').IsGeodesic := by
      rw [isGeodesic_iff]
      have hlen : (p.concat hv').length = G.dist u v + 1 := by
        rw [length_concat, isGeodesic_iff.mp hp]
      omega
    have hle := hmax (p.concat hv') hconcat_geo (isSubwalk_concat p hv')
    simp at hle
  · obtain ⟨q₁, q₂, rfl⟩ := hsub
    have hpq₂ : (p.append q₂).IsGeodesic :=
      hq.of_isSubwalk (isSubwalk_of_append_right (append_assoc q₁ p q₂).symm)
    have hq₂ : q₂.length = 0 := eq_nil_of_append_geodesic_right hpq₂ hright
    have hp_left : (q₁.append p).IsGeodesic := hq.of_isSubwalk (isSubwalk_of_append_left rfl)
    have hq₁ : q₁.length = 0 := eq_nil_of_append_geodesic_left hp_left hleft
    simp [hq₁, hq₂]

/-- On a finite graph, every geodesic walk extends to a maximal geodesic walk containing it as a
contiguous subwalk. -/
theorem IsGeodesic.exists_isMaximalGeodesic_isSubwalk [Finite V] {u v : V} {p : G.Walk u v}
    (hp : p.IsGeodesic) :
    ∃ (x y : V) (q : G.Walk x y), q.IsMaximalGeodesic ∧ p.IsSubwalk q := by
  classical
  let _ := Fintype.ofFinite V
  let S : Set ℕ :=
    {k : ℕ | ∃ (x y : V) (q : G.Walk x y), q.IsGeodesic ∧ p.IsSubwalk q ∧ q.length = k}
  have hne : S.Nonempty := ⟨p.length, u, v, p, hp, p.isSubwalk_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨x, y, q, hq, -, rfl⟩
    have hcard : q.support.length ≤ Fintype.card V := by
      simpa using List.Nodup.length_le_card hq.isPath.support_nodup
    have hlen := q.length_support
    omega
  obtain ⟨x, y, q, hq, hsub, hqlen⟩ := Nat.sSup_mem hne hbdd
  refine ⟨x, y, q, ⟨hq, fun x' y' q' hq' hsub' ↦ ?_⟩, hsub⟩
  exact hqlen ▸ le_csSup hbdd ⟨x', y', q', hq', hsub.trans hsub', rfl⟩
end MaximalGeodesics

end Walk

/-- On a finite nonempty graph, there exists at least one maximal geodesic walk. -/
theorem exists_isMaximalGeodesic_of_nonempty {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : ∃ (u v : V) (p : G.Walk u v), p.IsMaximalGeodesic := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x, y, q, hq, -⟩ :=
    (Walk.isGeodesic_nil (G := G) (u := v)).exists_isMaximalGeodesic_isSubwalk
  exact ⟨x, y, q, hq⟩

/-! ### 2. Geodesic Transversals and Star Graphs -/

section GeodesicTransversal
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex set `S : Set V` is a **geodesic transversal** of `G` if every maximal geodesic of `G`
intersects `S`. -/
def IsGeodesicTransversal (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ∃ w ∈ p.support, w ∈ S

/-- Definitional expansion of `SimpleGraph.IsGeodesicTransversal`. -/
theorem isGeodesicTransversal_def (G : SimpleGraph V) (S : Set V) :
    G.IsGeodesicTransversal S ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ∃ w ∈ p.support, w ∈ S :=
  Iff.rfl

/-- Superset monotonicity for geodesic transversals. -/
theorem IsGeodesicTransversal.mono {S T : Set V} (hS : G.IsGeodesicTransversal S) (hST : S ⊆ T) :
    G.IsGeodesicTransversal T := fun _ _ p hp ↦
  let ⟨w, hwp, hwS⟩ := hS p hp; ⟨w, hwp, hST hwS⟩

/-- The full vertex set `Set.univ` is always a geodesic transversal. -/
theorem isGeodesicTransversal_univ (G : SimpleGraph V) :
    G.IsGeodesicTransversal Set.univ := fun u _ p _ ↦ ⟨u, p.start_mem_support, Set.mem_univ u⟩

/-- The **geodesic transversal number** $\mathrm{gt}(G)$ of a simple graph `G`, defined as the
minimum cardinality of a finite geodesic transversal of `G`. -/
noncomputable def geodesicTransversalNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsGeodesicTransversal (S : Set V)}

/-- Definitional expansion of `SimpleGraph.geodesicTransversalNum`. -/
theorem geodesicTransversalNum_def (G : SimpleGraph V) :
    G.geodesicTransversalNum =
      sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsGeodesicTransversal (S : Set V)} := rfl

/-- On a finite graph, there exists a finite geodesic transversal achieving cardinality
`G.geodesicTransversalNum`. -/
theorem exists_finset_card_eq_geodesicTransversalNum [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V,
      S.card = G.geodesicTransversalNum ∧ G.IsGeodesicTransversal (S : Set V) := by
  classical
  let _ := Fintype.ofFinite V
  have hne :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsGeodesicTransversal (S : Set V)}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isGeodesicTransversal_univ⟩
  exact Nat.sInf_mem hne

/-- The geodesic transversal number of a finite graph is at most the number of vertices. -/
theorem geodesicTransversalNum_le_card [Fintype V] (G : SimpleGraph V) :
    G.geodesicTransversalNum ≤ Fintype.card V :=
  Nat.sInf_le ⟨Finset.univ, Finset.card_univ, by simpa using G.isGeodesicTransversal_univ⟩

/-- Any finite geodesic transversal of `G` has cardinality at least `G.geodesicTransversalNum`. -/
theorem geodesicTransversalNum_le_of_isGeodesicTransversal {S : Finset V}
    (hS : G.IsGeodesicTransversal (S : Set V)) : G.geodesicTransversalNum ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Every finite nonempty simple graph has geodesic transversal number at least `1`. -/
theorem one_le_geodesicTransversalNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.geodesicTransversalNum := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_geodesicTransversalNum
  obtain ⟨u, v, p, hp⟩ := G.exists_isMaximalGeodesic_of_nonempty
  obtain ⟨w, -, hwS⟩ := hS p hp
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w, hwS⟩
  omega

/-- Graph isomorphisms preserve and reflect geodesic transversals. -/
theorem Iso.isGeodesicTransversal_iff (e : G ≃g H) {S : Set V} :
    H.IsGeodesicTransversal (e '' S) ↔ G.IsGeodesicTransversal S := by
  refine ⟨fun h u v p hp ↦ ?_, fun h u v q hq ↦ ?_⟩
  · obtain ⟨w, hwq, x, hxS, rfl⟩ := h (p.map e.toHom) (hp.map_iso e)
    rw [Walk.support_map, List.mem_map] at hwq
    obtain ⟨y, hyp, hy⟩ := hwq
    exact ⟨y, hyp, e.injective hy ▸ hxS⟩
  · obtain ⟨y, hyq, hyS⟩ := h (q.map e.symm.toHom) (hq.map_iso e.symm)
    rw [Walk.support_map, List.mem_map] at hyq
    obtain ⟨w, hwq, rfl⟩ := hyq
    exact ⟨w, hwq, e.symm w, hyS, by simp⟩

/-- Graph isomorphisms preserve the geodesic transversal number. -/
theorem Iso.geodesicTransversalNum_eq (e : G ≃g H) :
    G.geodesicTransversalNum = H.geodesicTransversalNum := by
  classical
  have heq :
      {k : ℕ | ∃ S : Finset V, S.card = k ∧ G.IsGeodesicTransversal (S : Set V)} =
        {k : ℕ | ∃ T : Finset W, T.card = k ∧ H.IsGeodesicTransversal (T : Set W)} := by
    ext k; constructor
    · rintro ⟨S, rfl, hS⟩
      refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
      have himg : (S.map e.toEquiv.toEmbedding : Set W) = e '' (S : Set V) := by ext w; simp
      rw [himg]; exact (e.isGeodesicTransversal_iff).mpr hS
    · rintro ⟨T, rfl, hT⟩
      refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
      have himg : (T.map e.symm.toEquiv.toEmbedding : Set V) = e.symm '' (T : Set W) := by
        ext v; simp
      rw [himg]; exact (e.symm.isGeodesicTransversal_iff).mpr hT
  simp only [geodesicTransversalNum, heq]

/-- In any star graph `starGraph r`, the singleton `{r}` of the center vertex is a geodesic
transversal. -/
theorem isGeodesicTransversal_starGraph_singleton {V : Type*} (r : V) :
    (starGraph r).IsGeodesicTransversal {r} := by
  intro u v p hp
  by_cases hur : u = r
  · exact ⟨u, p.start_mem_support, hur⟩
  · by_cases hvr : v = r
    · exact ⟨v, p.end_mem_support, hvr⟩
    · cases p with
      | nil =>
        have hleft :=
          ((Walk.isMaximalGeodesic_iff_forall_adj (Walk.nil : (starGraph r).Walk u u)).mp
            hp).2.1 r (starGraph_center_adj (Ne.symm hur))
        have hdist : (starGraph r).dist r u = 1 :=
          dist_eq_one_iff_adj.mpr (starGraph_center_adj (Ne.symm hur))
        rw [hdist, dist_self] at hleft; omega
      | cons hadj p' =>
        rename_i x
        exact ⟨x, by simp, ((starGraph_adj.mp hadj).2).resolve_left hur⟩

/-- Every finite star graph `starGraph r` has geodesic transversal number `1`. -/
theorem geodesicTransversalNum_starGraph {V : Type*} [Finite V] (r : V) :
    (starGraph r).geodesicTransversalNum = 1 := by
  have _ : Nonempty V := ⟨r⟩
  refine le_antisymm ?_ (one_le_geodesicTransversalNum (starGraph r))
  simpa using geodesicTransversalNum_le_of_isGeodesicTransversal
    (S := {r}) (by simpa using isGeodesicTransversal_starGraph_singleton r)
end GeodesicTransversal

/-! ### 3. Geodesic Packings, Weak Duality, and Uniform-Length Bounds -/

section GeodesicPacking
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A family `ℱ` of walks in `G` (represented in `Σ u v : V, G.Walk u v`) is a
**geodesic packing** if every member is a maximal geodesic and distinct members have vertex-disjoint
supports. -/
def IsGeodesicPacking (G : SimpleGraph V) (ℱ : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic) ∧
    ℱ.Pairwise fun p q ↦ ∀ w, w ∈ p.2.2.support → w ∉ q.2.2.support

/-- Definitional expansion of `SimpleGraph.IsGeodesicPacking`. -/
theorem isGeodesicPacking_def (G : SimpleGraph V) (ℱ : Set (Σ u v : V, G.Walk u v)) :
    G.IsGeodesicPacking ℱ ↔
      (∀ p ∈ ℱ, p.2.2.IsMaximalGeodesic) ∧
        ℱ.Pairwise fun p q ↦ ∀ w, w ∈ p.2.2.support → w ∉ q.2.2.support := Iff.rfl

/-- The empty family is a geodesic packing. -/
@[simp] theorem isGeodesicPacking_empty (G : SimpleGraph V) : G.IsGeodesicPacking ∅ :=
  ⟨fun _ h ↦ (Set.notMem_empty _ h).elim, Set.pairwise_empty _⟩

/-- Any maximal geodesic forms a singleton geodesic packing. -/
theorem isGeodesicPacking_singleton {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic) :
    G.IsGeodesicPacking {⟨u, v, p⟩} :=
  ⟨fun q hq ↦ by rcases Set.mem_singleton_iff.mp hq with rfl; exact hp,
    Set.pairwise_singleton _ _⟩

/-- The **geodesic packing number** $\mathrm{gpack}(G)$ of a simple graph `G`, defined as the
maximum cardinality of a finite geodesic packing of `G`. -/
noncomputable def geodesicPackingNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
    ℱ.card = k ∧ G.IsGeodesicPacking (ℱ : Set _)}

/-- Definitional expansion of `SimpleGraph.geodesicPackingNum`. -/
theorem geodesicPackingNum_def (G : SimpleGraph V) :
    G.geodesicPackingNum =
      sSup {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
        ℱ.card = k ∧ G.IsGeodesicPacking (ℱ : Set _)} := rfl

/-- **Finite weak duality inequality**: the cardinality of any finite geodesic packing is at most
the cardinality of any finite geodesic transversal. -/
theorem card_le_card_of_isGeodesicPacking_isGeodesicTransversal
    {ℱ : Finset (Σ u v : V, G.Walk u v)} {S : Finset V}
    (hℱ : G.IsGeodesicPacking (ℱ : Set _)) (hS : G.IsGeodesicTransversal (S : Set V)) :
    ℱ.card ≤ S.card := by
  classical
  have hchoice :
      ∀ p : Σ u v : V, G.Walk u v, p ∈ ℱ → ∃ w ∈ S, w ∈ p.2.2.support := by
    intro p hp; obtain ⟨w, hwp, hwS⟩ := hS p.2.2 (hℱ.1 p hp); exact ⟨w, hwS, hwp⟩
  choose f hfS hfp using hchoice
  refine Finset.card_le_card_of_injOn (fun p ↦ if hp : p ∈ ℱ then f p hp else p.1) ?_ ?_
  · intro p hp; have hp' : p ∈ ℱ := hp; simpa [hp'] using hfS p hp'
  · intro p hp q hq heq
    have hp' : p ∈ ℱ := hp; have hq' : q ∈ ℱ := hq
    have hfeq : f p hp' = f q hq' := by simpa [hp', hq'] using heq
    by_contra hpq
    exact hℱ.2 hp hq hpq (f p hp') (hfp p hp') (hfeq ▸ hfp q hq')

private lemma card_le_card_of_isGeodesicPacking [Fintype V]
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsGeodesicPacking (ℱ : Set _)) :
    ℱ.card ≤ Fintype.card V := by
  simpa using card_le_card_of_isGeodesicPacking_isGeodesicTransversal hℱ
    (S := Finset.univ) (by simpa using G.isGeodesicTransversal_univ)

/-- On a finite graph, there exists a finite geodesic packing achieving cardinality
`G.geodesicPackingNum`. -/
theorem exists_finset_card_eq_geodesicPackingNum [Finite V] (G : SimpleGraph V) :
    ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = G.geodesicPackingNum ∧ G.IsGeodesicPacking (ℱ : Set _) := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = k ∧ G.IsGeodesicPacking (ℱ : Set _)}.Nonempty :=
    ⟨0, ∅, Finset.card_empty, by simp⟩
  refine Nat.sSup_mem hne ⟨Fintype.card V, ?_⟩
  rintro k ⟨ℱ, rfl, hℱ⟩; exact card_le_card_of_isGeodesicPacking hℱ

/-- Any finite geodesic packing of a finite graph has cardinality at most `G.geodesicPackingNum`. -/
theorem card_le_geodesicPackingNum [Finite V] {ℱ : Finset (Σ u v : V, G.Walk u v)}
    (hℱ : G.IsGeodesicPacking (ℱ : Set _)) : ℱ.card ≤ G.geodesicPackingNum := by
  classical
  let _ := Fintype.ofFinite V
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨ℱ, rfl, hℱ⟩
  rintro k ⟨ℱ', rfl, hℱ'⟩; exact card_le_card_of_isGeodesicPacking hℱ'

/-- **Weak duality**: for every finite graph `G`,
`G.geodesicPackingNum ≤ G.geodesicTransversalNum`. -/
theorem geodesicPackingNum_le_geodesicTransversalNum [Finite V] (G : SimpleGraph V) :
    G.geodesicPackingNum ≤ G.geodesicTransversalNum := by
  obtain ⟨ℱ, hℱcard, hℱ⟩ := G.exists_finset_card_eq_geodesicPackingNum
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_geodesicTransversalNum
  rw [← hℱcard, ← hScard]
  exact card_le_card_of_isGeodesicPacking_isGeodesicTransversal hℱ hS

/-- Every finite nonempty simple graph has geodesic packing number at least `1`. -/
theorem one_le_geodesicPackingNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.geodesicPackingNum := by
  obtain ⟨u, v, p, hp⟩ := G.exists_isMaximalGeodesic_of_nonempty
  simpa using G.card_le_geodesicPackingNum (ℱ := {⟨u, v, p⟩})
    (by simpa using isGeodesicPacking_singleton hp)

private def sigmaWalkMap (e : G ≃g H) :
    (Σ u v : V, G.Walk u v) ↪ (Σ x y : W, H.Walk x y) where
  toFun p := ⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩
  inj' := by
    rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ heq
    have hu : u₁ = u₂ := e.injective (congrArg Sigma.fst heq); subst hu
    have h2 :
        (⟨e v₁, p₁.map e.toHom⟩ : Σ y : W, H.Walk (e u₁) y) =
          ⟨e v₂, p₂.map e.toHom⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have hv : v₁ = v₂ := e.injective (congrArg Sigma.fst h2); subst hv
    have hp : p₁.map e.toHom = p₂.map e.toHom := eq_of_heq (Sigma.ext_iff.mp h2).2
    have hpeq := Walk.map_injective_of_injective (f := e.toHom) e.injective u₁ v₁ hp
    subst hpeq; rfl

private lemma isGeodesicPacking_map_iso (e : G ≃g H)
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsGeodesicPacking (ℱ : Set _)) :
    H.IsGeodesicPacking ((ℱ.map (sigmaWalkMap e) : Finset _) : Set _) := by
  refine ⟨?_, ?_⟩
  · intro q hq; rw [Finset.mem_coe, Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq; exact (hℱ.1 p hp).map_iso e
  · intro q₁ hq₁ q₂ hq₂ hne w hw₁ hw₂
    rw [Finset.mem_coe, Finset.mem_map] at hq₁ hq₂
    obtain ⟨p₁, hp₁, rfl⟩ := hq₁; obtain ⟨p₂, hp₂, rfl⟩ := hq₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (sigmaWalkMap e) h)
    change w ∈ (p₁.2.2.map e.toHom).support at hw₁
    change w ∈ (p₂.2.2.map e.toHom).support at hw₂
    rw [Walk.support_map, List.mem_map] at hw₁ hw₂
    obtain ⟨v₁, hv₁, rfl⟩ := hw₁; obtain ⟨v₂, hv₂, hveq⟩ := hw₂
    exact hℱ.2 hp₁ hp₂ hpne v₁ hv₁ (e.injective hveq ▸ hv₂)

/-- Graph isomorphisms preserve the geodesic packing number. -/
theorem Iso.geodesicPackingNum_eq (e : G ≃g H) :
    G.geodesicPackingNum = H.geodesicPackingNum := by
  have heq :
      {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
        ℱ.card = k ∧ G.IsGeodesicPacking (ℱ : Set _)} =
      {k : ℕ | ∃ 𝒢 : Finset (Σ x y : W, H.Walk x y),
        𝒢.card = k ∧ H.IsGeodesicPacking (𝒢 : Set _)} := by
    ext k; constructor
    · rintro ⟨ℱ, rfl, hℱ⟩
      exact ⟨ℱ.map (sigmaWalkMap e), Finset.card_map _, isGeodesicPacking_map_iso e hℱ⟩
    · rintro ⟨𝒢, rfl, h𝒢⟩
      exact ⟨𝒢.map (sigmaWalkMap e.symm), Finset.card_map _,
        isGeodesicPacking_map_iso e.symm h𝒢⟩
  simp only [geodesicPackingNum, heq]

/-- **Uniform-length geodesic packing upper bound**: on a finite graph `G` in which every maximal
geodesic has length `k`, `(k + 1) * G.geodesicPackingNum ≤ Fintype.card V`. -/
theorem mul_geodesicPackingNum_le_card_of_forall_length_eq [Fintype V] {k : ℕ}
    (hlen : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → p.length = k) :
    (k + 1) * G.geodesicPackingNum ≤ Fintype.card V := by
  classical
  obtain ⟨ℱ, hℱcard, hℱ⟩ := G.exists_finset_card_eq_geodesicPackingNum
  have hdisj : (ℱ : Set _).PairwiseDisjoint
      (fun p : Σ u v : V, G.Walk u v ↦ p.2.2.support.toFinset) :=
    fun p hp q hq hpq ↦ Finset.disjoint_left.mpr fun w hwp hwq ↦
      hℱ.2 hp hq hpq w (List.mem_toFinset.mp hwp) (List.mem_toFinset.mp hwq)
  have hcard_each : ∀ p ∈ ℱ, p.2.2.support.toFinset.card = k + 1 := fun p hp ↦ by
    have hmax := hℱ.1 p hp
    rw [List.toFinset_card_of_nodup hmax.isPath.support_nodup, Walk.length_support, hlen p.2.2 hmax]
  calc
    (k + 1) * G.geodesicPackingNum = ℱ.card * (k + 1) := by rw [← hℱcard, mul_comm]
    _ = ∑ p ∈ ℱ, p.2.2.support.toFinset.card := by
      rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
    _ = (ℱ.biUnion fun p ↦ p.2.2.support.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _
end GeodesicPacking

/-! ### 4. Maximal Geodesics and Packing Bounds in Hamming Graphs and Hypercubes -/

section HammingAndHypercube

private lemma hammingDist_eq_card_of_forall_ne {k : ℕ} {α : Type*} [DecidableEq α]
    {x y : Fin k → α} (hdiff : ∀ i, x i ≠ y i) : hammingDist x y = k := by
  have hf : (Finset.univ.filter fun i : Fin k ↦ x i ≠ y i) = Finset.univ := by
    ext i; simp [hdiff i]
  rw [hammingDist, hf, Finset.card_univ, Fintype.card_fin]

private lemma hammingDist_update_ne_eq_add_one {k : ℕ} {α : Type*} [DecidableEq α]
    {x y : Fin k → α} {i : Fin k} {a : α} (heq : x i = y i) (ha : a ≠ x i) :
    hammingDist (Function.update x i a) y = hammingDist x y + 1 := by
  have hfilter : (Finset.univ.filter fun j ↦ Function.update x i a j ≠ y j) =
      insert i (Finset.univ.filter fun j ↦ x j ≠ y j) := by
    ext j
    by_cases hji : j = i
    · subst hji; simpa [← heq] using ha
    · simp [hji]
  have hnotmem : i ∉ Finset.univ.filter fun j ↦ x j ≠ y j := by simp [heq]
  rw [hammingDist, hammingDist, hfilter, Finset.card_insert_of_notMem hnotmem]

/-- In the uniform Hamming graph `uniformHammingGraph k q` with `2 ≤ q`, a walk `p` from `x` to
`y` is a maximal geodesic iff it is a geodesic and `x` and `y` differ in every coordinate. -/
theorem isMaximalGeodesic_uniformHammingGraph_iff {k q : ℕ} (hq : 2 ≤ q)
    {x y : Fin k → Fin q} (p : (uniformHammingGraph k q).Walk x y) :
    p.IsMaximalGeodesic ↔ p.IsGeodesic ∧ ∀ i, x i ≠ y i := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, _⟩ ↦ ⟨hp, fun i heq ↦ ?_⟩,
    fun ⟨hp, hdiff⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · have hne_exists : ∃ a : Fin q, a ≠ x i := by
      by_cases h0 : x i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨a, ha⟩ := hne_exists
    have hle := hleft (Function.update x i a) (adj_uniformHammingGraph_update x i ha).symm
    rw [dist_uniformHammingGraph, dist_uniformHammingGraph,
      hammingDist_update_ne_eq_add_one heq ha] at hle
    omega
  · intro x' _
    rw [dist_uniformHammingGraph, dist_uniformHammingGraph, hammingDist_eq_card_of_forall_ne hdiff]
    simpa using hammingDist_le_card_fintype (x := x') (y := y)
  · intro y' _
    rw [dist_uniformHammingGraph, dist_uniformHammingGraph, hammingDist_eq_card_of_forall_ne hdiff]
    simpa using hammingDist_le_card_fintype (x := x) (y := y')

/-- Every maximal geodesic in `uniformHammingGraph k q` (with `2 ≤ q`) has exact length `k`. -/
theorem length_eq_of_isMaximalGeodesic_uniformHammingGraph {k q : ℕ} (hq : 2 ≤ q)
    {x y : Fin k → Fin q} {p : (uniformHammingGraph k q).Walk x y} (hp : p.IsMaximalGeodesic) :
    p.length = k := by
  obtain ⟨hgeo, hdiff⟩ := (isMaximalGeodesic_uniformHammingGraph_iff hq p).mp hp
  rw [Walk.isGeodesic_iff.mp hgeo, dist_uniformHammingGraph,
    hammingDist_eq_card_of_forall_ne hdiff]

/-- In the $n$-dimensional hypercube graph `hypercubeGraph n`, a walk `p` from `x` to `y` is a
maximal geodesic iff it is a geodesic and `y` is the antipode `fun i ↦ !(x i)` of `x`. -/
theorem isMaximalGeodesic_hypercubeGraph_iff {n : ℕ} {x y : Fin n → Bool}
    (p : (hypercubeGraph n).Walk x y) :
    p.IsMaximalGeodesic ↔ p.IsGeodesic ∧ y = fun i ↦ !(x i) := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, _⟩ ↦ ⟨hp, funext fun i ↦ ?_⟩,
    fun ⟨hp, hy⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · by_contra hne
    have heq : x i = y i := by cases hxi : x i <;> cases hyi : y i <;> simp_all
    have hle := hleft (Function.update x i (!x i))
      (adj_hypercubeGraph_update x i (Bool.not_ne_self (x i))).symm
    rw [dist_hypercubeGraph, dist_hypercubeGraph,
      hammingDist_update_ne_eq_add_one heq (Bool.not_ne_self (x i))] at hle
    omega
  · intro x' _
    rw [dist_hypercubeGraph, dist_hypercubeGraph, hy,
      hammingDist_eq_card_of_forall_ne fun i ↦ (Bool.not_ne_self (x i)).symm]
    simpa using hammingDist_le_card_fintype (x := x') (y := fun i ↦ !(x i))
  · intro y' _
    rw [dist_hypercubeGraph, dist_hypercubeGraph, hy,
      hammingDist_eq_card_of_forall_ne fun i ↦ (Bool.not_ne_self (x i)).symm]
    simpa using hammingDist_le_card_fintype (x := x) (y := y')

/-- Every maximal geodesic in `hypercubeGraph n` has exact length `n`. -/
theorem length_eq_of_isMaximalGeodesic_hypercubeGraph {n : ℕ} {x y : Fin n → Bool}
    {p : (hypercubeGraph n).Walk x y} (hp : p.IsMaximalGeodesic) :
    p.length = n := by
  obtain ⟨hgeo, hy⟩ := (isMaximalGeodesic_hypercubeGraph_iff p).mp hp
  rw [Walk.isGeodesic_iff.mp hgeo, dist_hypercubeGraph, hy,
    hammingDist_eq_card_of_forall_ne fun i ↦ (Bool.not_ne_self (x i)).symm]

/-! #### Explicit permutation-ordered maximal geodesics -/

/-- The step-by-step vertex sequence from `x` to `y` updating coordinates in the order prescribed
by a permutation `π : Equiv.Perm (Fin k)`: at step `r`, coordinates `j` with `(π.symm j).val < r`
take value `y j` and all remaining coordinates retain value `x j`. -/
def coordFlipSeq {k q : ℕ} (x y : Fin k → Fin q) (π : Equiv.Perm (Fin k))
    (r : Fin (k + 1)) (j : Fin k) : Fin q :=
  if (π.symm j).val < r.val then y j else x j

/-- Definitional expansion of `SimpleGraph.coordFlipSeq`. -/
theorem coordFlipSeq_def {k q : ℕ} (x y : Fin k → Fin q) (π : Equiv.Perm (Fin k))
    (r : Fin (k + 1)) (j : Fin k) :
    coordFlipSeq x y π r j = if (π.symm j).val < r.val then y j else x j := rfl

/-- At step `0`, `coordFlipSeq x y π` equals `x`. -/
@[simp] theorem coordFlipSeq_zero {k q : ℕ} (x y : Fin k → Fin q) (π : Equiv.Perm (Fin k)) :
    coordFlipSeq x y π 0 = x := by
  funext j; simp [coordFlipSeq]

/-- At step `k`, `coordFlipSeq x y π` equals `y`. -/
@[simp] theorem coordFlipSeq_last {k q : ℕ} (x y : Fin k → Fin q) (π : Equiv.Perm (Fin k)) :
    coordFlipSeq x y π (Fin.last k) = y := by
  funext j; simp [coordFlipSeq, (π.symm j).isLt]

/-- One step of `coordFlipSeq` updates only coordinate `π r` to `y (π r)`. -/
theorem coordFlipSeq_succ {k q : ℕ} (x y : Fin k → Fin q) (π : Equiv.Perm (Fin k))
    (r : Fin k) :
    coordFlipSeq x y π r.succ =
      Function.update (coordFlipSeq x y π r.castSucc) (π r) (y (π r)) := by
  funext j
  by_cases hj : j = π r
  · subst hj; simp [coordFlipSeq]
  · have hne : (π.symm j).val ≠ r.val := fun heq ↦
      hj (by have : π.symm j = r := Fin.ext heq; simp [← this])
    simp only [Function.update_of_ne hj, coordFlipSeq, Fin.val_succ, Fin.val_castSucc]
    have hiff : (π.symm j).val < r.val + 1 ↔ (π.symm j).val < r.val := by omega
    simp [hiff]

/-- Consecutive vertices of `coordFlipSeq x y π` are adjacent in `uniformHammingGraph k q`. -/
theorem adj_coordFlipSeq_succ {k q : ℕ} {x y : Fin k → Fin q}
    (hxy : ∀ i, x i ≠ y i) (π : Equiv.Perm (Fin k)) (r : Fin k) :
    (uniformHammingGraph k q).Adj (coordFlipSeq x y π r.castSucc)
      (coordFlipSeq x y π r.succ) := by
  rw [coordFlipSeq_succ]
  refine adj_uniformHammingGraph_update _ (π r) ?_
  have hcur : coordFlipSeq x y π r.castSucc (π r) = x (π r) := by simp [coordFlipSeq]
  rw [hcur]
  exact (hxy (π r)).symm

/-- Construct a graph walk of length `m` from an adjacency-preserving step sequence
`f : Fin (m + 1) → V`. -/
def walkOfStepSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) → V),
      (∀ r : Fin m, G.Adj (f r.castSucc) (f r.succ)) →
      G.Walk (f 0) (f (Fin.last m))
  | 0, _, _ => Walk.nil
  | _ + 1, f, hf =>
    Walk.cons (Fin.castSucc_zero (n := _ + 1) ▸ hf 0)
      (walkOfStepSeq (fun r ↦ f r.succ) (fun r ↦ hf r.succ))

/-- `walkOfStepSeq f hf` has exact length `m`. -/
@[simp] theorem length_walkOfStepSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) → V)
      (hf : ∀ r : Fin m, G.Adj (f r.castSucc) (f r.succ)),
      (walkOfStepSeq f hf).length = m
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
    rw [walkOfStepSeq, Walk.length_cons, length_walkOfStepSeq]

/-- The `i`-th vertex of `walkOfStepSeq f hf` (for `i ≤ m`) equals `f ⟨i, _⟩`. -/
theorem getVert_walkOfStepSeq {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) → V)
      (hf : ∀ r : Fin m, G.Adj (f r.castSucc) (f r.succ)) (i : ℕ) (hi : i ≤ m),
      (walkOfStepSeq f hf).getVert i = f ⟨i, Nat.lt_succ_of_le hi⟩
  | 0, _, _, 0, _ => rfl
  | _ + 1, _, _, 0, _ => rfl
  | _ + 1, f, hf, i + 1, hi => by
    have hi' : i ≤ _ := Nat.le_of_succ_le_succ hi
    rw [walkOfStepSeq, Walk.getVert_cons_succ,
      getVert_walkOfStepSeq (fun r ↦ f r.succ) (fun r ↦ hf r.succ) i hi']
    rfl

/-- The explicit permutation-ordered walk from `x` to `y` in `uniformHammingGraph k q` updating
coordinates in the order `π 0, π 1, ..., π (k - 1)`. -/
def uniformHammingPermWalk {k q : ℕ} (x y : Fin k → Fin q) (hxy : ∀ i, x i ≠ y i)
    (π : Equiv.Perm (Fin k)) : (uniformHammingGraph k q).Walk x y :=
  (walkOfStepSeq (coordFlipSeq x y π) (adj_coordFlipSeq_succ hxy π)).copy
    (coordFlipSeq_zero x y π) (coordFlipSeq_last x y π)

/-- The length of `uniformHammingPermWalk x y hxy π` is `k`. -/
@[simp] theorem length_uniformHammingPermWalk {k q : ℕ} (x y : Fin k → Fin q)
    (hxy : ∀ i, x i ≠ y i) (π : Equiv.Perm (Fin k)) :
    (uniformHammingPermWalk x y hxy π).length = k := by
  simp [uniformHammingPermWalk]

/-- The `i`-th vertex along `uniformHammingPermWalk x y hxy π` (for `i ≤ k`) equals
`coordFlipSeq x y π ⟨i, _⟩`. -/
theorem getVert_uniformHammingPermWalk {k q : ℕ} (x y : Fin k → Fin q)
    (hxy : ∀ i, x i ≠ y i) (π : Equiv.Perm (Fin k)) {i : ℕ} (hi : i ≤ k) :
    (uniformHammingPermWalk x y hxy π).getVert i =
      coordFlipSeq x y π ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [uniformHammingPermWalk, getVert_walkOfStepSeq _ _ i hi]

/-- For `2 ≤ q`, every permutation-ordered walk `uniformHammingPermWalk x y hxy π` between
vertices differing in all coordinates is a maximal geodesic. -/
theorem isMaximalGeodesic_uniformHammingPermWalk {k q : ℕ} (hq : 2 ≤ q)
    (x y : Fin k → Fin q) (hxy : ∀ i, x i ≠ y i) (π : Equiv.Perm (Fin k)) :
    (uniformHammingPermWalk x y hxy π).IsMaximalGeodesic := by
  rw [isMaximalGeodesic_uniformHammingGraph_iff hq]
  refine ⟨?_, hxy⟩
  rw [Walk.isGeodesic_iff, length_uniformHammingPermWalk, dist_uniformHammingGraph,
    hammingDist_eq_card_of_forall_ne hxy]

/-- The step-by-step vertex sequence in `hypercubeGraph n` from `x` to its antipode
`fun i ↦ !(x i)` flipping coordinates in the order prescribed by `π : Equiv.Perm (Fin n)`. -/
def hypercubeFlipSeq {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (r : Fin (n + 1)) (j : Fin n) : Bool :=
  if (π.symm j).val < r.val then !(x j) else x j

/-- Definitional expansion of `SimpleGraph.hypercubeFlipSeq`. -/
theorem hypercubeFlipSeq_def {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (r : Fin (n + 1)) (j : Fin n) :
    hypercubeFlipSeq x π r j = if (π.symm j).val < r.val then !(x j) else x j := rfl

/-- At step `0`, `hypercubeFlipSeq x π` equals `x`. -/
@[simp] theorem hypercubeFlipSeq_zero {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    hypercubeFlipSeq x π 0 = x := by
  funext j; simp [hypercubeFlipSeq]

/-- At step `n`, `hypercubeFlipSeq x π` equals the antipode `fun j ↦ !(x j)`. -/
@[simp] theorem hypercubeFlipSeq_last {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    hypercubeFlipSeq x π (Fin.last n) = fun j ↦ !(x j) := by
  funext j; simp [hypercubeFlipSeq, (π.symm j).isLt]

/-- One step of `hypercubeFlipSeq` flips only coordinate `π r`. -/
theorem hypercubeFlipSeq_succ {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) (r : Fin n) :
    hypercubeFlipSeq x π r.succ =
      Function.update (hypercubeFlipSeq x π r.castSucc) (π r) (!(x (π r))) := by
  funext j
  by_cases hj : j = π r
  · subst hj; simp [hypercubeFlipSeq]
  · have hne : (π.symm j).val ≠ r.val := fun heq ↦
      hj (by have : π.symm j = r := Fin.ext heq; simp [← this])
    simp only [Function.update_of_ne hj, hypercubeFlipSeq, Fin.val_succ, Fin.val_castSucc]
    have hiff : (π.symm j).val < r.val + 1 ↔ (π.symm j).val < r.val := by omega
    simp [hiff]

/-- Consecutive vertices of `hypercubeFlipSeq x π` are adjacent in `hypercubeGraph n`. -/
theorem adj_hypercubeFlipSeq_succ {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n))
    (r : Fin n) :
    (hypercubeGraph n).Adj (hypercubeFlipSeq x π r.castSucc) (hypercubeFlipSeq x π r.succ) := by
  rw [hypercubeFlipSeq_succ]
  refine adj_hypercubeGraph_update _ (π r) ?_
  have hcur : hypercubeFlipSeq x π r.castSucc (π r) = x (π r) := by simp [hypercubeFlipSeq]
  rw [hcur]
  exact Bool.not_ne_self _

/-- The explicit permutation-ordered walk in `hypercubeGraph n` from `x` to its antipode
`fun i ↦ !(x i)` flipping coordinates in the order `π 0, π 1, ..., π (n - 1)`. -/
def hypercubePermWalk {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    (hypercubeGraph n).Walk x (fun i ↦ !(x i)) :=
  (walkOfStepSeq (hypercubeFlipSeq x π) (adj_hypercubeFlipSeq_succ x π)).copy
    (hypercubeFlipSeq_zero x π) (hypercubeFlipSeq_last x π)

/-- The length of `hypercubePermWalk x π` is `n`. -/
@[simp] theorem length_hypercubePermWalk {n : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    (hypercubePermWalk x π).length = n := by
  simp [hypercubePermWalk]

/-- The `i`-th vertex along `hypercubePermWalk x π` (for `i ≤ n`) equals
`hypercubeFlipSeq x π ⟨i, _⟩`. -/
theorem getVert_hypercubePermWalk {n : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin n))
    {i : ℕ} (hi : i ≤ n) :
    (hypercubePermWalk x π).getVert i =
      hypercubeFlipSeq x π ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [hypercubePermWalk, getVert_walkOfStepSeq _ _ i hi]

/-- Every permutation-ordered walk `hypercubePermWalk x π` in `hypercubeGraph n` is a maximal
geodesic. -/
theorem isMaximalGeodesic_hypercubePermWalk {n : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    (hypercubePermWalk x π).IsMaximalGeodesic := by
  rw [isMaximalGeodesic_hypercubeGraph_iff]
  refine ⟨?_, rfl⟩
  rw [Walk.isGeodesic_iff, length_hypercubePermWalk, dist_hypercubeGraph,
    hammingDist_eq_card_of_forall_ne fun i ↦ (Bool.not_ne_self (x i)).symm]

/-! #### Hamming graph geodesic packing upper bounds -/

/-- Multiplicative geodesic packing upper bound for `uniformHammingGraph k q` (with `2 ≤ q`):
`(k + 1) * (uniformHammingGraph k q).geodesicPackingNum ≤ q ^ k`. -/
theorem mul_geodesicPackingNum_uniformHammingGraph_le {k q : ℕ} (hq : 2 ≤ q) :
    (k + 1) * (uniformHammingGraph k q).geodesicPackingNum ≤ q ^ k := by
  have h := mul_geodesicPackingNum_le_card_of_forall_length_eq (G := uniformHammingGraph k q)
    (k := k) (fun _ _ p hp ↦ length_eq_of_isMaximalGeodesic_uniformHammingGraph hq hp)
  simpa [Fintype.card_pi] using h

/-- Floor-division geodesic packing upper bound for `uniformHammingGraph k q` (with `2 ≤ q`):
`(uniformHammingGraph k q).geodesicPackingNum ≤ q ^ k / (k + 1)`. -/
theorem geodesicPackingNum_uniformHammingGraph_le {k q : ℕ} (hq : 2 ≤ q) :
    (uniformHammingGraph k q).geodesicPackingNum ≤ q ^ k / (k + 1) :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    (by rw [mul_comm]; exact mul_geodesicPackingNum_uniformHammingGraph_le hq)

end HammingAndHypercube

/-! ### 5. Non-Vacuity `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Negative `[Nontrivial]` geodesic witness**: the backtracking walk `0 → 1 → 0`
in `starGraph (0 : Fin 3)` is not a geodesic. -/
theorem not_isGeodesic_starGraph_fin_three_backtrack :
    Nontrivial (Fin 3) ∧
      ¬ (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1))
          (Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 3) ≠ 1)) Walk.nil)).IsGeodesic :=
  ⟨inferInstance, fun h ↦ by simp [Walk.isGeodesic_iff] at h⟩

/-- **Negative `[Nontrivial]` maximal-geodesic witness**: the single-edge walk `0 → 1` in
`starGraph (0 : Fin 3)` is a geodesic that is not maximal (it extends to `2 → 0 → 1`). -/
theorem isGeodesic_not_isMaximalGeodesic_starGraph_fin_three_edge :
    Nontrivial (Fin 3) ∧
      (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1)) Walk.nil).IsGeodesic ∧
      ¬ (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 3) ≠ 1))
          Walk.nil).IsMaximalGeodesic := by
  have h01 : (starGraph (0 : Fin 3)).Adj 0 1 := starGraph_center_adj (by decide)
  have h20 : (starGraph (0 : Fin 3)).Adj 2 0 := starGraph_center_adj' (by decide)
  refine ⟨inferInstance, Walk.isGeodesic_cons_nil h01, fun hmax ↦ ?_⟩
  have hle := ((Walk.isMaximalGeodesic_iff_forall_adj _).mp hmax).2.1 2 h20
  have hpos : 0 < (starGraph (0 : Fin 3)).dist 2 1 :=
    ((connected_starGraph (0 : Fin 3)) 2 1).pos_dist_of_ne (by decide)
  have hne1 : (starGraph (0 : Fin 3)).dist 2 1 ≠ 1 := fun h1 ↦
    (by simp [starGraph_adj] : ¬ (starGraph (0 : Fin 3)).Adj 2 1) (dist_eq_one_iff_adj.mp h1)
  have hd01 : (starGraph (0 : Fin 3)).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr h01
  omega

/-- **Positive `[Nontrivial]` geodesic transversal witness**: `{0}` is a geodesic transversal of
`starGraph (0 : Fin 3)` and `(starGraph (0 : Fin 3)).geodesicTransversalNum = 1`. -/
theorem isGeodesicTransversal_starGraph_fin_three_witness :
    Nontrivial (Fin 3) ∧
      (starGraph (0 : Fin 3)).IsGeodesicTransversal {(0 : Fin 3)} ∧
      (starGraph (0 : Fin 3)).geodesicTransversalNum = 1 :=
  ⟨inferInstance, isGeodesicTransversal_starGraph_singleton (0 : Fin 3),
    geodesicTransversalNum_starGraph (0 : Fin 3)⟩

/-- **Negative `[Nontrivial]` geodesic transversal witness**: the empty set is not a geodesic
transversal of `starGraph (0 : Fin 3)`. -/
theorem not_isGeodesicTransversal_starGraph_fin_three_empty :
    Nontrivial (Fin 3) ∧
      ¬ (starGraph (0 : Fin 3)).IsGeodesicTransversal (∅ : Set (Fin 3)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨u, v, p, hp⟩ := (starGraph (0 : Fin 3)).exists_isMaximalGeodesic_of_nonempty
  obtain ⟨w, -, hw⟩ := h p hp
  exact hw

/-- **Positive `[Nontrivial]` geodesic packing witness** on `hypercubeGraph 2`: the single
permutation-ordered maximal geodesic from `(false, false)` to `(true, true)` forms a nonempty
geodesic packing. -/
theorem isGeodesicPacking_hypercubeGraph_two_witness :
    Nontrivial (Fin 2 → Bool) ∧
      (hypercubeGraph 2).IsGeodesicPacking
        {⟨fun _ ↦ false, fun i ↦ !((fun _ : Fin 2 ↦ false) i),
          hypercubePermWalk (fun _ ↦ false) (Equiv.refl (Fin 2))⟩} :=
  ⟨inferInstance,
    isGeodesicPacking_singleton
      (isMaximalGeodesic_hypercubePermWalk (fun _ ↦ false) (Equiv.refl (Fin 2)))⟩

/-- **Negative `[Nontrivial]` geodesic packing witness** on `hypercubeGraph 2`: two distinct maximal
geodesics sharing endpoint `(false, false)` do not form a geodesic packing. -/
theorem not_isGeodesicPacking_hypercubeGraph_two_pair :
    Nontrivial (Fin 2 → Bool) ∧
      ¬ (hypercubeGraph 2).IsGeodesicPacking
        {⟨fun _ ↦ false, fun i ↦ !((fun _ : Fin 2 ↦ false) i),
            hypercubePermWalk (fun _ ↦ false) (Equiv.refl (Fin 2))⟩,
          ⟨fun _ ↦ false, fun i ↦ !((fun _ : Fin 2 ↦ false) i),
            hypercubePermWalk (fun _ ↦ false) (Equiv.swap 0 1)⟩} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let x : Fin 2 → Bool := fun _ ↦ false
  let y : Fin 2 → Bool := fun i ↦ !(x i)
  let p₁ : Σ u v : Fin 2 → Bool, (hypercubeGraph 2).Walk u v :=
    ⟨x, y, hypercubePermWalk x (Equiv.refl (Fin 2))⟩
  let p₂ : Σ u v : Fin 2 → Bool, (hypercubeGraph 2).Walk u v :=
    ⟨x, y, hypercubePermWalk x (Equiv.swap 0 1)⟩
  have hne : p₁ ≠ p₂ := by
    intro heq
    have hw : p₁.2.2 = p₂.2.2 :=
      eq_of_heq (Sigma.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp heq).2)).2
    have hv := congrArg (fun w : (hypercubeGraph 2).Walk x y ↦ w.getVert 1 0) hw
    change (hypercubePermWalk x (Equiv.refl (Fin 2))).getVert 1 0 =
      (hypercubePermWalk x (Equiv.swap 0 1)).getVert 1 0 at hv
    rw [getVert_hypercubePermWalk x (Equiv.refl (Fin 2)) (by decide),
      getVert_hypercubePermWalk x (Equiv.swap 0 1) (by decide)] at hv
    simp [hypercubeFlipSeq, x] at hv
  exact h.2 (Set.mem_insert p₁ _) (Set.mem_insert_of_mem _ (Set.mem_singleton p₂)) hne
    x p₁.2.2.start_mem_support p₂.2.2.start_mem_support

end Witnesses

end SimpleGraph
