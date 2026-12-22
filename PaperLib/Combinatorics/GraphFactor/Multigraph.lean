module

public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.GraphFactor.ParityFactor

import Mathlib.Combinatorics.Hall.Basic
import TauCeti.Combinatorics.Graph.Orientation.Hakimi
import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Multigraph $(g, f)$-Factors, Petersen's $2$-Factorability Theorem, and Cross-Set Edge Calculus

This module develops degree-bounded spanning subgraphs directly on Mathlib's multigraph carrier
`Graph α β`: $(g, f)$-factors (`Graph.IsGFFactor`, `Graph.HasGFFactor`), $f$-factors
(`Graph.IsFFactor`, `Graph.HasFFactor`), $k$-factors (`Graph.IsKFactor`), and $(m, k)$-factorability
(`Graph.IsKFactorable`), proves Petersen's $2$-factorability theorem decomposing every finite
$(2k)$-regular multigraph (loops and parallel edges permitted) into $k$ pairwise edge-disjoint
$2$-factors via Hakimi's balanced-orientation theorem and König's bipartite perfect-matching
decomposition, and establishes cross-set edge sets (`Graph.betweenEdgeSet`) and edge counts
(`Graph.betweenEdgeCount`) together with their `Finset` sum decompositions and bipartite
vertex-deletion degree identities.

## Main declarations

* `Graph.IsGFFactor`, `Graph.HasGFFactor`, `Graph.IsFFactor`, `Graph.HasFFactor`,
  `Graph.IsKFactor`, `Graph.IsKFactorable`, `Graph.IsTwoFactor`, `Graph.IsTwoFactorization`:
  guarded `ℕ∞`-degree spanning factor predicates on `Graph α β`, finite-edge `Graph.degree`
  and loopless `Graph.incidenceCount` characterizations, edge-restriction normal form
  (`Graph.hasGFFactor_iff_exists_restrict`), capacity and spanning-supergraph monotonicity
  (`Graph.IsGFFactor.of_isSpanningSubgraph`, `Graph.HasGFFactor.of_isSpanningSubgraph`), multigraph
  isomorphism invariance (`Graph.Iso.isGFFactor_restrict_image_iff`,
  `Graph.Iso.isFFactor_restrict_image_iff`, `Graph.Iso.isKFactor_restrict_image_iff`,
  `Graph.Iso.hasGFFactor_iff`, `Graph.Iso.hasFFactor_iff`, `Graph.Iso.exists_isKFactor_iff`,
  `Graph.Iso.isKFactorable_iff`), loopless `2`-factor bridges
  (`Graph.isKFactor_two_iff_isTwoFactor`, `Graph.isKFactorable_two_iff_exists_isTwoFactorization`),
  and bridges to `SimpleGraph.HasGFFactor` (`SimpleGraph.hasGFFactor_iff_ofSimpleGraph`,
  `SimpleGraph.hasGFFactor_iff_ofSimpleGraph_of_locallyFinite`).
* `Graph.isKFactorable_two_of_degree_eq_two_mul`,
  `Graph.isKFactorable_two_iff_degree_eq_two_mul`,
  `Graph.exists_isKFactor_two_of_degree_eq_two_mul`: Petersen's $2$-factorability theorem for
  finite $(2k)$-regular multigraphs, its degree characterization, $2$-factor existence for
  $k \ge 1$, and concrete benchmarks (`Graph.loopedBananaFour`,
  `Graph.isKFactorable_loopedBananaFour`,
  `Graph.exists_hamiltonian_five_cycle_two_factorization_complete_fin5`,
  `Graph.exists_isKFactor_banana_bool_three`) alongside $3$-regular negative witnesses.
* `Graph.betweenEdgeSet`, `Graph.betweenEdgeCount`: the set and `Set.ncard` count of edges joining
  a vertex in `S` to a vertex in `T`, with symmetry, monotonicity, singleton-sum and disjoint
  double-sum multiplicity expansions
  (`Graph.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity`,
  `Graph.betweenEdgeCount_eq_sum_left`, `Graph.betweenEdgeCount_eq_sum_sum_edgeMultiplicity`), and
  bipartite subgraph, vertex-deletion, and handshaking degree formulas
  (`Graph.IsBipartition.degree_of_le_left_eq_betweenEdgeCount`,
  `Graph.IsBipartition.degree_of_le_left_eq_add_betweenEdgeCount`,
  `Graph.IsBipartition.degree_deleteVerts_left_eq_betweenEdgeCount`,
  `Graph.IsBipartition.sum_degree_of_le_left_eq_ncard_edgeSet`,
  `Graph.IsBipartition.sum_degree_of_le_right_eq_ncard_edgeSet`,
  `Graph.IsBipartition.sum_degree_of_le_left_eq_sum_degree_right`).

## References

* Amin Bahmanian, *On Factors with Prescribed Degrees in Bipartite Graphs*, arXiv:2203.12470
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Graph

/-! ### Private Combinatorial Helpers -/

section Helpers

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private theorem eq_restrict_edgeSet_of_isSpanningSubgraph {α : Type u} {β : Type v}
    {G F : Graph α β} (h : F ≤s G) : G.restrict E(F) = F :=
  (Compatible.of_le_le restrict_le h.le).ext h.vertexSet_eq.symm
    (by rw [edgeSet_restrict, inter_eq_right.mpr h.le.edgeSet_mono])

end Helpers

/-! ### Guarded Multigraph Factor Predicates and Isomorphism Invariance -/

section Factors

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}

/-- A spanning subgraph `F ≤s G` is a **`(g, f)`-factor** of a multigraph `G` if every actual
vertex `v : V(G)` satisfies `(g v : ℕ∞) ≤ F.eDegree v.1 ∧ F.eDegree v.1 ≤ (f v : ℕ∞)` (counting
nonloop incident edges once and loops twice, and guarding infinite vertex valencies via `ℕ∞`). -/
def IsGFFactor (G : Graph α β) (g f : V(G) → ℕ) (F : Graph α β) : Prop :=
  F ≤s G ∧ ∀ v : V(G), (g v : ℕ∞) ≤ F.eDegree v.val ∧ F.eDegree v.val ≤ (f v : ℕ∞)

/-- Unfolding characterization of `Graph.IsGFFactor`. -/
theorem isGFFactor_def (G : Graph α β) (g f : V(G) → ℕ) (F : Graph α β) :
    G.IsGFFactor g f F =
      (F ≤s G ∧ ∀ v : V(G), (g v : ℕ∞) ≤ F.eDegree v.val ∧ F.eDegree v.val ≤ (f v : ℕ∞)) := (rfl)

/-- Logical characterization of `Graph.IsGFFactor`. -/
@[simp, grind =]
theorem isGFFactor_iff {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β} :
    G.IsGFFactor g f F ↔
      F ≤s G ∧ ∀ v : V(G), (g v : ℕ∞) ≤ F.eDegree v.val ∧ F.eDegree v.val ≤ (f v : ℕ∞) := Iff.rfl

/-- Natural-number `Graph.degree` characterization of `Graph.IsGFFactor` when `E(G)` is finite. -/
theorem isGFFactor_iff_degree {G : Graph α β} [Finite E(G)] {g f : V(G) → ℕ} {F : Graph α β} :
    G.IsGFFactor g f F ↔ F ≤s G ∧ ∀ v : V(G), g v ≤ F.degree v.val ∧ F.degree v.val ≤ f v := by
  rw [isGFFactor_iff]
  refine and_congr_right fun hFG ↦ forall_congr' fun v ↦ ?_
  have hfin : (F.incidenceSet v.val).Finite :=
    (Set.toFinite E(G)).subset ((F.incidenceSet_subset_edgeSet v.val).trans hFG.le.edgeSet_mono)
  rw [← F.cast_degree_eq hfin, Nat.cast_le, Nat.cast_le]

/-- Loopless `Graph.incidenceCount` characterization of `Graph.IsGFFactor` when `G` is loopless and
`E(G)` is finite. -/
theorem isGFFactor_iff_incidenceCount {G : Graph α β} [G.Loopless] [Finite E(G)]
    {g f : V(G) → ℕ} {F : Graph α β} :
    G.IsGFFactor g f F ↔
      F ≤s G ∧ ∀ v : V(G), g v ≤ F.incidenceCount v.val ∧ F.incidenceCount v.val ≤ f v := by
  rw [isGFFactor_iff_degree]
  refine and_congr_right fun hFG ↦ forall_congr' fun v ↦ ?_
  have : F.Loopless := Loopless.anti hFG.le
  rw [F.degree_eq_incidenceCount]

/-- Every `(g, f)`-factor of `G` is a spanning subgraph of `G`. -/
theorem IsGFFactor.isSpanningSubgraph {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFFactor g f F) : F ≤s G := h.1

/-- Every `(g, f)`-factor of `G` is a subgraph of `G`. -/
theorem IsGFFactor.le {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFFactor g f F) : F ≤ G := h.1.le

/-- Lower `Graph.degree` bound for a `(g, f)`-factor when `E(G)` is finite. -/
theorem IsGFFactor.degree_ge {G : Graph α β} [Finite E(G)] {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFFactor g f F) (v : V(G)) : g v ≤ F.degree v.val :=
  ((isGFFactor_iff_degree.mp h).2 v).1

/-- Upper `Graph.degree` bound for a `(g, f)`-factor when `E(G)` is finite. -/
theorem IsGFFactor.degree_le {G : Graph α β} [Finite E(G)] {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFFactor g f F) (v : V(G)) : F.degree v.val ≤ f v :=
  ((isGFFactor_iff_degree.mp h).2 v).2

/-- Existence of a `(g, f)`-factor forces `g v ≤ f v` at every actual vertex `v : V(G)`. -/
theorem IsGFFactor.le_bounds {G : Graph α β} {g f : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFFactor g f F) (v : V(G)) : g v ≤ f v :=
  Nat.cast_le.mp ((h.2 v).1.trans (h.2 v).2)

/-- Widening the vertex capacity interval `[g, f]` to `[g', f']` preserves `Graph.IsGFFactor`. -/
theorem IsGFFactor.mono_bounds {G : Graph α β} {g f g' f' : V(G) → ℕ} {F : Graph α β}
    (h : G.IsGFFactor g f F) (hg : ∀ v, g' v ≤ g v) (hf : ∀ v, f v ≤ f' v) :
    G.IsGFFactor g' f' F :=
  ⟨h.1, fun v ↦ ⟨(Nat.cast_le.mpr (hg v)).trans (h.2 v).1,
    (h.2 v).2.trans (Nat.cast_le.mpr (hf v))⟩⟩

/-- Every `(g, f)`-factor of a spanning subgraph `G ≤s G'` is also a `(g', f')`-factor of the
spanning supergraph `G'` for the same vertex capacities. -/
theorem IsGFFactor.of_isSpanningSubgraph {G G' F : Graph α β} {g' f' : V(G') → ℕ}
    (hGG' : G ≤s G')
    (hF : G.IsGFFactor (fun v ↦ g' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)
      (fun v ↦ f' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩) F) :
    G'.IsGFFactor g' f' F :=
  ⟨⟨hF.1.le.trans hGG'.le, hF.1.vertexSet_eq.trans hGG'.vertexSet_eq⟩, fun w ↦ by
    simpa only [Subtype.coe_eta] using hF.2 ⟨w.val, hGG'.vertexSet_eq.symm ▸ w.property⟩⟩

/-- The edgeless spanning subgraph `Graph.noEdge V(G) β` is a `(0, 0)`-factor of `G`. -/
theorem isGFFactor_noEdge_zero (G : Graph α β) :
    G.IsGFFactor (fun _ ↦ 0) (fun _ ↦ 0) (Graph.noEdge V(G) β) :=
  ⟨⟨noEdge_le_iff.mpr Subset.rfl, rfl⟩, fun v ↦ by rw [eDegree_noEdge]; exact ⟨le_rfl, le_rfl⟩⟩

/-- A multigraph `G` **has a `(g, f)`-factor** if there exists a spanning subgraph `F` satisfying
`G.IsGFFactor g f F`. -/
def HasGFFactor (G : Graph α β) (g f : V(G) → ℕ) : Prop :=
  ∃ F : Graph α β, G.IsGFFactor g f F

/-- Unfolding characterization of `Graph.HasGFFactor`. -/
theorem hasGFFactor_def (G : Graph α β) (g f : V(G) → ℕ) :
    G.HasGFFactor g f = ∃ F : Graph α β, G.IsGFFactor g f F := (rfl)

/-- Logical characterization of `Graph.HasGFFactor`. -/
@[simp, grind =]
theorem hasGFFactor_iff {G : Graph α β} {g f : V(G) → ℕ} :
    G.HasGFFactor g f ↔ ∃ F : Graph α β, G.IsGFFactor g f F := Iff.rfl

/-- `G.HasGFFactor g f` is equivalent to the existence of an edge subset `E₀ ⊆ E(G)` whose edge
restriction `G.restrict E₀` is a `(g, f)`-factor of `G`. -/
theorem hasGFFactor_iff_exists_restrict {G : Graph α β} {g f : V(G) → ℕ} :
    G.HasGFFactor g f ↔ ∃ E₀ ⊆ E(G), G.IsGFFactor g f (G.restrict E₀) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨E(F), hF.le.edgeSet_mono, ?_⟩
    rwa [eq_restrict_edgeSet_of_isSpanningSubgraph hF.isSpanningSubgraph]
  · rintro ⟨E₀, -, hE₀⟩
    exact ⟨G.restrict E₀, hE₀⟩

/-- Widening the vertex capacity interval `[g, f]` to `[g', f']` preserves `Graph.HasGFFactor`. -/
theorem HasGFFactor.mono_bounds {G : Graph α β} {g f g' f' : V(G) → ℕ}
    (h : G.HasGFFactor g f) (hg : ∀ v, g' v ≤ g v) (hf : ∀ v, f v ≤ f' v) :
    G.HasGFFactor g' f' :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono_bounds hg hf⟩

/-- Existence of a `(g, f)`-factor is monotone along a spanning-subgraph inclusion `G ≤s G'`. -/
theorem HasGFFactor.of_isSpanningSubgraph {G G' : Graph α β} {g' f' : V(G') → ℕ}
    (hGG' : G ≤s G')
    (hG : G.HasGFFactor (fun v ↦ g' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)
      (fun v ↦ f' ⟨v.val, hGG'.vertexSet_eq ▸ v.property⟩)) :
    G'.HasGFFactor g' f' :=
  let ⟨F, hF⟩ := hG; ⟨F, hF.of_isSpanningSubgraph hGG'⟩

/-- Every multigraph admits a `(0, f)`-factor for any upper capacity `f : V(G) → ℕ` (witnessed by
the edgeless spanning subgraph `Graph.noEdge V(G) β`). -/
theorem hasGFFactor_zero_left (G : Graph α β) (f : V(G) → ℕ) :
    G.HasGFFactor (fun _ ↦ 0) f :=
  ⟨Graph.noEdge V(G) β, G.isGFFactor_noEdge_zero.mono_bounds (fun _ ↦ le_rfl)
    (fun _ ↦ Nat.zero_le _)⟩

private def Iso.restrictIso {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (E₀ : Set β) :
    (G.restrict E₀).Iso (H.restrict (Φ.mapEdgeSet E₀)) where
  vertexEquiv := Φ.vertexEquiv
  edgeEquiv :=
    { toFun e :=
        ⟨Φ.edgeEquiv ⟨e.val, e.property.1⟩, (Φ.edgeEquiv ⟨e.val, e.property.1⟩).property, by
          rw [Φ.mem_mapEdgeSet_iff]
          simpa only [Equiv.symm_apply_apply] using e.property.2⟩
      invFun e' :=
        ⟨Φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩,
            (Φ.edgeEquiv.symm ⟨e'.val, e'.property.1⟩).property,
          (Φ.mem_mapEdgeSet_iff E₀ ⟨e'.val, e'.property.1⟩).mp e'.property.2⟩
      left_inv e := by ext; simp
      right_inv e' := by ext; simp }
  map_isLink_iff e x y := by
    simp only [restrict_isLink]
    refine ⟨fun hl ↦ ⟨e.property.2, (Φ.map_isLink_iff ⟨e.val, e.property.1⟩ x y).mp hl.2⟩,
      fun hl ↦ ⟨(Φ.mem_mapEdgeSet_iff E₀ (Φ.edgeEquiv ⟨e.val, e.property.1⟩)).mpr
        (by simpa only [Equiv.symm_apply_apply] using hl.1),
        (Φ.map_isLink_iff ⟨e.val, e.property.1⟩ x y).mpr hl.2⟩⟩

/-- Transporting an ambient edge subset `E₀ : Set β` along `Φ : G.Iso H` via `Φ.mapEdgeSet E₀`
equals the image of `{e : E(G) | e.1 ∈ E₀}` under `Subtype.val ∘ Φ.edgeEquiv`. -/
theorem Iso.mapEdgeSet_eq_image {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) (E₀ : Set β) :
    Φ.mapEdgeSet E₀ = Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.val ∈ E₀}) := by
  ext e'
  constructor
  · intro he'
    let d : E(H) := ⟨e', Φ.mapEdgeSet_subset_edgeSet E₀ he'⟩
    exact ⟨Φ.edgeEquiv (Φ.edgeEquiv.symm d),
      ⟨Φ.edgeEquiv.symm d, (Φ.mem_mapEdgeSet_iff E₀ d).mp he', rfl⟩,
      congrArg Subtype.val (Equiv.apply_symm_apply Φ.edgeEquiv d)⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    have he₀ : e.val ∈ E₀ := he
    exact (Φ.mem_mapEdgeSet_iff E₀ (Φ.edgeEquiv e)).mpr
      (by simpa only [Equiv.symm_apply_apply] using he₀)

private theorem Iso.isGFFactor_restrict_mapEdgeSet_imp {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) {g f : V(G) → ℕ} {E₀ : Set β} (hF : G.IsGFFactor g f (G.restrict E₀)) :
    H.IsGFFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv)
      (H.restrict (Φ.mapEdgeSet E₀)) := by
  refine ⟨⟨restrict_le, rfl⟩, fun w ↦ ?_⟩
  let Φ₀ := Φ.restrictIso E₀
  have hw : (w : α') = (Φ₀.vertexEquiv (Φ.symm.vertexEquiv w) : α') :=
    congrArg Subtype.val (Φ.vertexEquiv_apply_symm_vertexEquiv w).symm
  rw [hw, Φ₀.eDegree_eq (Φ.symm.vertexEquiv w)]
  exact hF.2 (Φ.symm.vertexEquiv w)

/-- Multigraph isomorphisms preserve and reflect `(g, f)`-factors on edge restrictions via the
edge-set image `Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.1 ∈ E₀})`. -/
theorem Iso.isGFFactor_restrict_image_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {g f : V(G) → ℕ} {E₀ : Set β} :
    G.IsGFFactor g f (G.restrict E₀) ↔
      H.IsGFFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv)
        (H.restrict (Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.val ∈ E₀}))) := by
  rw [← Φ.mapEdgeSet_eq_image]
  refine ⟨Φ.isGFFactor_restrict_mapEdgeSet_imp, fun h ↦ ?_⟩
  have h' := Φ.symm.isGFFactor_restrict_mapEdgeSet_imp h
  rw [Iso.symm_symm, ← Iso.mapEdgeSet_trans, Iso.self_trans_symm, Iso.mapEdgeSet_refl] at h'
  have hrest : G.restrict (E₀ ∩ E(G)) = G.restrict E₀ :=
    (Compatible.of_le_le restrict_le restrict_le).ext rfl
      (by rw [edgeSet_restrict, edgeSet_restrict, inter_comm E₀ E(G), ← inter_assoc, inter_self])
  have hg : (g ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = g :=
    funext fun v ↦ congrArg g (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  have hf : (f ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = f :=
    funext fun v ↦ congrArg f (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  rwa [hrest, hg, hf] at h'

private theorem Iso.hasGFFactor_imp {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {g f : V(G) → ℕ} (h : G.HasGFFactor g f) :
    H.HasGFFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv) := by
  obtain ⟨E₀, -, hF⟩ := hasGFFactor_iff_exists_restrict.mp h
  exact hasGFFactor_iff_exists_restrict.mpr
    ⟨Φ.mapEdgeSet E₀, Φ.mapEdgeSet_subset_edgeSet E₀, Φ.isGFFactor_restrict_mapEdgeSet_imp hF⟩

/-- Multigraph isomorphisms preserve and reflect `Graph.HasGFFactor`. -/
theorem Iso.hasGFFactor_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {g f : V(G) → ℕ} :
    G.HasGFFactor g f ↔ H.HasGFFactor (g ∘ Φ.symm.vertexEquiv) (f ∘ Φ.symm.vertexEquiv) := by
  refine ⟨Φ.hasGFFactor_imp, fun h ↦ ?_⟩
  have h' := Φ.symm.hasGFFactor_imp h
  rw [Iso.symm_symm] at h'
  have hg : (g ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = g :=
    funext fun v ↦ congrArg g (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  have hf : (f ∘ Φ.symm.vertexEquiv) ∘ Φ.vertexEquiv = f :=
    funext fun v ↦ congrArg f (Φ.symm_vertexEquiv_apply_vertexEquiv v)
  rwa [hg, hf] at h'

/-- A spanning subgraph `F ≤s G` is an **`f`-factor** of `G` if `G.IsGFFactor f f F`, i.e.,
`F.eDegree v.1 = (f v : ℕ∞)` for every actual vertex `v : V(G)`. -/
def IsFFactor (G : Graph α β) (f : V(G) → ℕ) (F : Graph α β) : Prop :=
  G.IsGFFactor f f F

/-- Unfolding characterization of `Graph.IsFFactor`. -/
theorem isFFactor_def (G : Graph α β) (f : V(G) → ℕ) (F : Graph α β) :
    G.IsFFactor f F = G.IsGFFactor f f F := (rfl)

/-- Logical characterization of `Graph.IsFFactor` via extended vertex valency. -/
@[simp, grind =]
theorem isFFactor_iff {G : Graph α β} {f : V(G) → ℕ} {F : Graph α β} :
    G.IsFFactor f F ↔ F ≤s G ∧ ∀ v : V(G), F.eDegree v.val = (f v : ℕ∞) := by
  rw [isFFactor_def, isGFFactor_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Natural-number `Graph.degree` characterization of `Graph.IsFFactor` when `E(G)` is finite. -/
theorem isFFactor_iff_degree {G : Graph α β} [Finite E(G)] {f : V(G) → ℕ} {F : Graph α β} :
    G.IsFFactor f F ↔ F ≤s G ∧ ∀ v : V(G), F.degree v.val = f v := by
  rw [isFFactor_def, isGFFactor_iff_degree]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Multigraph isomorphisms preserve and reflect `f`-factors on edge restrictions via the edge-set
image `Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.1 ∈ E₀})`. -/
theorem Iso.isFFactor_restrict_image_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {f : V(G) → ℕ} {E₀ : Set β} :
    G.IsFFactor f (G.restrict E₀) ↔
      H.IsFFactor (f ∘ Φ.symm.vertexEquiv)
        (H.restrict (Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.val ∈ E₀}))) :=
  Φ.isGFFactor_restrict_image_iff

/-- A multigraph `G` **has an `f`-factor** if `G.HasGFFactor f f`. -/
def HasFFactor (G : Graph α β) (f : V(G) → ℕ) : Prop :=
  G.HasGFFactor f f

/-- Unfolding characterization of `Graph.HasFFactor`. -/
theorem hasFFactor_def (G : Graph α β) (f : V(G) → ℕ) :
    G.HasFFactor f = G.HasGFFactor f f := (rfl)

/-- Logical characterization of `Graph.HasFFactor` via `Graph.IsFFactor`. -/
@[simp, grind =]
theorem hasFFactor_iff {G : Graph α β} {f : V(G) → ℕ} :
    G.HasFFactor f ↔ ∃ F : Graph α β, G.IsFFactor f F := Iff.rfl

/-- Multigraph isomorphisms preserve and reflect `Graph.HasFFactor`. -/
theorem Iso.hasFFactor_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {f : V(G) → ℕ} :
    G.HasFFactor f ↔ H.HasFFactor (f ∘ Φ.symm.vertexEquiv) :=
  Φ.hasGFFactor_iff

/-- A spanning subgraph `F ≤s G` is a **`k`-factor** of `G` if `G.IsFFactor (fun _ ↦ k) F`. -/
def IsKFactor (G : Graph α β) (k : ℕ) (F : Graph α β) : Prop :=
  G.IsFFactor (fun _ ↦ k) F

/-- Unfolding characterization of `Graph.IsKFactor`. -/
theorem isKFactor_def (G : Graph α β) (k : ℕ) (F : Graph α β) :
    G.IsKFactor k F = G.IsFFactor (fun _ ↦ k) F := (rfl)

/-- Logical characterization of `Graph.IsKFactor` via extended vertex valency. -/
@[simp, grind =]
theorem isKFactor_iff {G : Graph α β} {k : ℕ} {F : Graph α β} :
    G.IsKFactor k F ↔ F ≤s G ∧ ∀ v : V(G), F.eDegree v.val = (k : ℕ∞) := by
  rw [isKFactor_def, isFFactor_iff]

/-- Natural-number `Graph.degree` characterization of `Graph.IsKFactor` when `E(G)` is finite. -/
theorem isKFactor_iff_degree {G : Graph α β} [Finite E(G)] {k : ℕ} {F : Graph α β} :
    G.IsKFactor k F ↔ F ≤s G ∧ ∀ v : V(G), F.degree v.val = k := by
  rw [isKFactor_def, isFFactor_iff_degree]

/-- Multigraph isomorphisms preserve and reflect `k`-factors on edge restrictions via the edge-set
image `Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.1 ∈ E₀})`. -/
theorem Iso.isKFactor_restrict_image_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H)
    {k : ℕ} {E₀ : Set β} :
    G.IsKFactor k (G.restrict E₀) ↔
      H.IsKFactor k (H.restrict (Subtype.val '' (Φ.edgeEquiv '' {e : E(G) | e.val ∈ E₀}))) :=
  Φ.isFFactor_restrict_image_iff (f := fun _ ↦ k)

/-- Multigraph isomorphisms preserve and reflect existence of a `k`-factor. -/
theorem Iso.exists_isKFactor_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {k : ℕ} :
    (∃ F, G.IsKFactor k F) ↔ ∃ F', H.IsKFactor k F' :=
  Φ.hasFFactor_iff (f := fun _ ↦ k)

/-- A multigraph `G` is **`(m, k)`-factorable** if its edge set `E(G)` partitions into `m`
pairwise-disjoint edge subsets `E : Fin m → Set β` whose spanning restrictions `G.restrict (E i)`
are `k`-factors of `G`. -/
def IsKFactorable (G : Graph α β) (m k : ℕ) : Prop :=
  ∃ E : Fin m → Set β,
    (∀ i, E i ⊆ E(G)) ∧ Pairwise (Disjoint on E) ∧ (⋃ i, E i = E(G)) ∧
      ∀ i, G.IsKFactor k (G.restrict (E i))

/-- Unfolding characterization of `Graph.IsKFactorable`. -/
theorem isKFactorable_def (G : Graph α β) (m k : ℕ) :
    G.IsKFactorable m k =
      (∃ E : Fin m → Set β,
        (∀ i, E i ⊆ E(G)) ∧ Pairwise (Disjoint on E) ∧ (⋃ i, E i = E(G)) ∧
          ∀ i, G.IsKFactor k (G.restrict (E i))) := (rfl)

/-- Logical characterization of `Graph.IsKFactorable`. -/
@[simp, grind =]
theorem isKFactorable_iff {G : Graph α β} {m k : ℕ} :
    G.IsKFactorable m k ↔
      ∃ E : Fin m → Set β,
        (∀ i, E i ⊆ E(G)) ∧ Pairwise (Disjoint on E) ∧ (⋃ i, E i = E(G)) ∧
          ∀ i, G.IsKFactor k (G.restrict (E i)) := Iff.rfl

private theorem Iso.isKFactorable_imp {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {m k : ℕ}
    (h : G.IsKFactorable m k) : H.IsKFactorable m k := by
  obtain ⟨E, _, hdisj, hunion, hfac⟩ := h
  refine ⟨fun i ↦ Φ.mapEdgeSet (E i), fun i ↦ Φ.mapEdgeSet_subset_edgeSet (E i),
    fun i j hij ↦ Set.disjoint_left.mpr fun e' hi hj ↦ ?_, ?_, fun i ↦ ?_⟩
  · let d : E(H) := ⟨e', Φ.mapEdgeSet_subset_edgeSet (E i) hi⟩
    exact Set.disjoint_left.mp (hdisj hij)
      ((Φ.mem_mapEdgeSet_iff (E i) d).mp hi) ((Φ.mem_mapEdgeSet_iff (E j) d).mp hj)
  · ext e'
    rw [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ Φ.mapEdgeSet_subset_edgeSet (E i) hi, fun he' ↦ ?_⟩
    have hmem : (Φ.edgeEquiv.symm ⟨e', he'⟩ : β) ∈ ⋃ i, E i := by
      rw [hunion]; exact (Φ.edgeEquiv.symm ⟨e', he'⟩).property
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact ⟨i, (Φ.mem_mapEdgeSet_iff (E i) ⟨e', he'⟩).mpr hi⟩
  · dsimp only
    rw [Φ.mapEdgeSet_eq_image]
    exact Φ.isKFactor_restrict_image_iff.mp (hfac i)

/-- Multigraph isomorphisms preserve and reflect `(m, k)`-factorability. -/
theorem Iso.isKFactorable_iff {G : Graph α β} {H : Graph α' β'} (Φ : G.Iso H) {m k : ℕ} :
    G.IsKFactorable m k ↔ H.IsKFactorable m k :=
  ⟨Φ.isKFactorable_imp, Φ.symm.isKFactorable_imp⟩

/-- A spanning subgraph `H` of a multigraph `G` is a **`2`-factor** of `G` when `H ≤s G` and
every actual vertex has degree `2` in `H` (measured by `Graph.IsRegularOfDegree`). -/
def IsTwoFactor (G H : Graph α β) : Prop :=
  H ≤s G ∧ H.IsRegularOfDegree 2

/-- Definitional expansion of `Graph.IsTwoFactor`. -/
theorem isTwoFactor_def (G H : Graph α β) :
    G.IsTwoFactor H = (H ≤s G ∧ H.IsRegularOfDegree 2) := (rfl)

/-- Characterization of `Graph.IsTwoFactor`. -/
@[simp, grind =]
theorem isTwoFactor_iff {G H : Graph α β} :
    G.IsTwoFactor H ↔ H ≤s G ∧ H.IsRegularOfDegree 2 := Iff.rfl

/-- On a loopless multigraph `G`, `G.IsKFactor 2 H` coincides with `G.IsTwoFactor H`. -/
theorem isKFactor_two_iff_isTwoFactor {G H : Graph α β} [G.Loopless] :
    G.IsKFactor 2 H ↔ G.IsTwoFactor H := by
  rw [isKFactor_iff, isTwoFactor_iff]
  refine and_congr_right fun hspan ↦ ?_
  have : H.Loopless := Loopless.anti hspan.le
  rw [isRegularOfDegree_def, hspan.vertexSet_eq, Subtype.forall]
  simp only [Nat.cast_ofNat, H.eDegree_eq_encard_incidenceSet]

/-- A family `F : ι → Graph α β` is a **`2`-factorization** of `G` when each `F i` is a
`2`-factor of `G`, distinct members have disjoint edge sets, and their edge sets cover `E(G)`. -/
def IsTwoFactorization (G : Graph α β) {ι : Type*} (F : ι → Graph α β) : Prop :=
  (∀ i, G.IsTwoFactor (F i)) ∧ Pairwise (Disjoint on (fun i ↦ E(F i))) ∧
    ⋃ i, E(F i) = E(G)

/-- Definitional expansion of `Graph.IsTwoFactorization`. -/
theorem isTwoFactorization_def (G : Graph α β) {ι : Type*} (F : ι → Graph α β) :
    G.IsTwoFactorization F =
      ((∀ i, G.IsTwoFactor (F i)) ∧ Pairwise (Disjoint on (fun i ↦ E(F i))) ∧
        ⋃ i, E(F i) = E(G)) := (rfl)

/-- Characterization of `Graph.IsTwoFactorization`. -/
@[grind =]
theorem isTwoFactorization_iff {G : Graph α β} {ι : Type*} {F : ι → Graph α β} :
    G.IsTwoFactorization F ↔
      (∀ i, G.IsTwoFactor (F i)) ∧ Pairwise (Disjoint on (fun i ↦ E(F i))) ∧
        ⋃ i, E(F i) = E(G) := Iff.rfl

end Factors

/-! ### Petersen's $2$-Factorability Theorem on Finite Multigraphs -/

section Petersen

variable {α : Type u} {β : Type v}

/-- Every actual vertex of a finite-edge `(m, k)`-factorable multigraph has degree `m * k`. -/
theorem IsKFactorable.degree_eq {G : Graph α β} [Finite E(G)] {m k : ℕ}
    (h : G.IsKFactorable m k) (v : V(G)) : G.degree v.val = m * k := by
  obtain ⟨E, _, hdisj, hunion, hfac⟩ := h
  have hinc : G.incidenceSet v.val =
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), (G.restrict (E i)).incidenceSet v.val := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion.symm ▸ he.edge_mem)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, restrict_inc.mpr ⟨he, hi⟩⟩
    · intro he
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp he
      exact (restrict_inc.mp hi).1
  have hloop : G.loopSet v.val =
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), (G.restrict (E i)).loopSet v.val := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hunion.symm ▸ he.edge_mem)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, restrict_isLoopAt.mpr ⟨he, hi⟩⟩
    · intro he
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp he
      exact (restrict_isLoopAt.mp hi).1
  have hd_inc : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun i ↦ (G.restrict (E i)).incidenceSet v.val :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun e hi hj ↦
      Set.disjoint_left.mp (hdisj hij) ((restrict_inc.mp hi).2) ((restrict_inc.mp hj).2)
  have hd_loop : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun i ↦ (G.restrict (E i)).loopSet v.val :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun e hi hj ↦
      Set.disjoint_left.mp (hdisj hij) ((restrict_isLoopAt.mp hi).2) ((restrict_isLoopAt.mp hj).2)
  have hfin_i (i : Fin m) : ((G.restrict (E i)).incidenceSet v.val).Finite :=
    (G.finite_incidenceSet v.val).subset fun _ he ↦ (restrict_inc.mp he).1
  have hloop_i (i : Fin m) : ((G.restrict (E i)).loopSet v.val).Finite :=
    (hfin_i i).subset ((G.restrict (E i)).loopSet_subset_incidenceSet v.val)
  rw [G.degree_eq_ncard_add_ncard_of_finite v.val, hinc, hloop,
    ncard_biUnion_finset _ _ hd_inc (fun i _ ↦ hfin_i i),
    ncard_biUnion_finset _ _ hd_loop (fun i _ ↦ hloop_i i), ← Finset.sum_add_distrib]
  have hsum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ((G.restrict (E i)).incidenceSet v.val).ncard +
        ((G.restrict (E i)).loopSet v.val).ncard = k := by
    intro i _
    rw [← (G.restrict (E i)).degree_eq_ncard_add_ncard (hfin_i i)]
    exact (isKFactor_iff_degree.mp (hfac i)).2 v
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem exists_balanced_partition {V E : Type*} [Finite V] [DecidableEq V]
    [DecidableEq E] (tail head : E → V) :
    ∀ {k : ℕ} (S : Finset E),
      (∀ v, (S.filter fun e ↦ tail e = v).card = k) →
      (∀ v, (S.filter fun e ↦ head e = v).card = k) →
      ∃ M : Fin k → Finset E,
        (∀ i, M i ⊆ S) ∧ Pairwise (Disjoint on M) ∧ (Finset.univ.biUnion M = S) ∧
          (∀ i v, ((M i).filter fun e ↦ tail e = v).card = 1) ∧
          (∀ i v, ((M i).filter fun e ↦ head e = v).card = 1)
  | 0, S, htail, _ => by
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
      (Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp (htail (tail e)))) e
        (Finset.mem_filter.mpr ⟨he, rfl⟩)
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hS],
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, S, htail, hhead => by
    have : Fintype V := Fintype.ofFinite V
    let t : V → Finset V := fun u ↦ (S.filter fun e ↦ tail e = u).image head
    have hhall : ∀ A : Finset V, A.card ≤ (A.biUnion t).card := fun A ↦ by
      have hfib (g : E → V) (hg : ∀ v, (S.filter fun e ↦ g e = v).card = k + 1) (B : Finset V) :
          (S.filter fun e ↦ g e ∈ B).card = B.card * (k + 1) := by
        have hEq : S.filter (fun e ↦ g e ∈ B) = B.biUnion fun v ↦ S.filter fun e ↦ g e = v := by
          ext e; simp [and_comm]
        rw [hEq, Finset.card_biUnion fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun e hu hv ↦
          huv ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)]
        simp [hg]
      have hsub : S.filter (fun e ↦ tail e ∈ A) ⊆ S.filter (fun e ↦ head e ∈ A.biUnion t) :=
        fun e he ↦ let ⟨heS, hte⟩ := Finset.mem_filter.mp he; Finset.mem_filter.mpr ⟨heS,
          Finset.mem_biUnion.mpr ⟨tail e, hte,
            Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, rfl⟩, rfl⟩⟩⟩
      have hle := Finset.card_le_card hsub
      rw [hfib tail htail A, hfib head hhead (A.biUnion t)] at hle
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
    have hpick : ∀ u, ∃ e ∈ S, tail e = u ∧ head e = f u := fun u ↦ by
      obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp (hf_mem u)
      exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2, hfe⟩
    choose ε hεS hεt hεh using hpick
    let M₀ : Finset E := Finset.univ.image ε
    have hM₀_sub : M₀ ⊆ S := fun e he ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he; exact hεS u
    have hM₀_tail (v : V) : (M₀.filter fun e ↦ tail e = v).card = 1 := by
      have hEq : M₀.filter (fun e ↦ tail e = v) = {ε v} := by
        ext e; simp only [M₀, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨⟨u, hu⟩, htu⟩ ↦ by rw [← hu, hεt u] at htu; rw [← hu, htu],
          fun h ↦ ⟨⟨v, h.symm⟩, h ▸ hεt v⟩⟩
      rw [hEq, Finset.card_singleton]
    have hM₀_head (v : V) : (M₀.filter fun e ↦ head e = v).card = 1 := by
      obtain ⟨u, rfl⟩ := hf_bij.2 v
      have hEq : M₀.filter (fun e ↦ head e = f u) = {ε u} := by
        ext e; simp only [M₀, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨⟨u', hu'⟩, hhu⟩ ↦ by rw [← hu', hεh u'] at hhu; rw [← hu', hf_inj hhu],
          fun h ↦ ⟨⟨u, h.symm⟩, h ▸ hεh u⟩⟩
      rw [hEq, Finset.card_singleton]
    have hrem (g : E → V) (hgS : ∀ v, (S.filter fun e ↦ g e = v).card = k + 1)
        (hgM : ∀ v, (M₀.filter fun e ↦ g e = v).card = 1) (v : V) :
        ((S \ M₀).filter fun e ↦ g e = v).card = k := by
      have hEq : (S \ M₀).filter (fun e ↦ g e = v) =
          (S.filter fun e ↦ g e = v) \ (M₀.filter fun e ↦ g e = v) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hEq, Finset.card_sdiff,
        Finset.inter_eq_left.mpr (Finset.filter_subset_filter _ hM₀_sub), hgS v, hgM v]; omega
    obtain ⟨M', hM'_sub, hM'_disj, hM'_union, hM'_tail, hM'_head⟩ :=
      exists_balanced_partition tail head (S \ M₀) (hrem tail htail hM₀_tail)
        (hrem head hhead hM₀_head)
    refine ⟨Fin.cons M₀ M', Fin.cases hM₀_sub fun j ↦ (hM'_sub j).trans Finset.sdiff_subset,
      fun i j hij ↦ ?_, ?_, Fin.cases hM₀_tail hM'_tail, Fin.cases hM₀_head hM'_head⟩
    · refine Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦
        disjoint_sdiff_self_right.mono_right (hM'_sub j')) j) (fun i' ↦ Fin.cases
        (fun _ ↦ (disjoint_sdiff_self_right.mono_right (hM'_sub i')).symm)
        (fun j' h ↦ hM'_disj ((Fin.succ_injective _).ne_iff.mp h)) j) i hij
    · rw [← Finset.union_sdiff_of_subset hM₀_sub, ← hM'_union]
      ext e; simp [Fin.exists_fin_succ]

private theorem exists_balanced_orientation {G : Graph α β} [Finite V(G)] [Fintype E(G)] {k : ℕ}
    (hdeg : ∀ v : V(G), G.degree v.val = 2 * k) :
    ∃ o : G.Orientation, (∀ v : V(G), o.indegree v = k) ∧ (∀ v : V(G), o.outdegree v = k) := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have hsum : ∑ _ : V(G), k = Fintype.card E(G) := by
    have heuler := G.sum_degree_eq_two_mul_card_edgeSet
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, ← Finset.mul_sum] at heuler
    omega
  have hint : ∀ S : Finset V(G), (G.internalEdges S).card ≤ ∑ _ ∈ S, k := by
    intro S
    let S₀ : Finset α := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS₀ : (S₀ : Set α) ⊆ V(G) := by
      rintro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact v.property
    have hsub : S₀.subtype (· ∈ V(G)) = S := by
      ext v
      simp only [Finset.mem_subtype, S₀, Finset.mem_map, Function.Embedding.coeFn_mk,
        Subtype.coe_inj, exists_eq_right]
    have hcard : (G.internalEdges S).card = E(G.induce (S₀ : Set α)).ncard := by
      rw [← hsub, G.card_internalEdges_subtype_eq_ncard_induce S₀]
    have hcut := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut hS₀
    have hsumS : ∑ x ∈ S₀, G.degree x = 2 * ∑ _ ∈ S, k := by
      rw [Finset.sum_map]
      dsimp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, ← Finset.mul_sum]
    omega
  obtain ⟨o, hindeg⟩ := (G.exists_orientation_indegree_eq_iff (fun _ ↦ k)).2 ⟨hsum, hint⟩
  refine ⟨o, hindeg, fun v ↦ ?_⟩
  have hio := o.indegree_add_outdegree_eq_degree v
  have hv := hdeg v
  have hi := hindeg v
  omega

/-- **Petersen's $2$-Factorability Theorem**: every finite multigraph (allowing loops and parallel
edges) in which every actual vertex has degree `2 * k` is `(k, 2)`-factorable into `k` pairwise
edge-disjoint `2`-factors. -/
theorem isKFactorable_two_of_degree_eq_two_mul {G : Graph α β} [Finite V(G)] [Finite E(G)] {k : ℕ}
    (hdeg : ∀ v : V(G), G.degree v.val = 2 * k) : G.IsKFactorable k 2 := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have : Fintype E(G) := Fintype.ofFinite E(G)
  obtain ⟨o, hindeg, houtdeg⟩ := exists_balanced_orientation hdeg
  obtain ⟨M, -, hMdisj, hMunion, hMtail, hMhead⟩ :=
    exists_balanced_partition o.tail o.head (Finset.univ : Finset E(G))
      (fun v ↦ by rw [← o.outdegree_def v]; exact houtdeg v)
      (fun v ↦ by rw [← o.indegree_def v]; exact hindeg v)
  refine ⟨fun i ↦ Subtype.val '' (M i : Set E(G)), fun i _ ⟨e, _, he⟩ ↦ he ▸ e.property,
    fun i j hij ↦ (Set.disjoint_image_iff Subtype.val_injective).mpr
      (Finset.disjoint_coe.mpr (hMdisj hij)), ?_, fun i ↦ ?_⟩
  · ext b
    simp only [mem_iUnion, mem_image, Finset.mem_coe]
    refine ⟨fun ⟨_, e, _, he⟩ ↦ he ▸ e.property, fun hb ↦ ?_⟩
    have hmem : (⟨b, hb⟩ : E(G)) ∈ Finset.univ.biUnion M := by rw [hMunion]; exact Finset.mem_univ _
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨i, ⟨b, hb⟩, hi, rfl⟩
  · rw [isKFactor_iff_degree]
    refine ⟨⟨restrict_le, rfl⟩, fun v ↦ ?_⟩
    let F_i := G.restrict (Subtype.val '' (M i : Set E(G)))
    have hfinFi : E(F_i).Finite := (Set.toFinite E(G)).subset restrict_le.edgeSet_mono
    have : Fintype E(F_i) := hfinFi.fintype
    let v' : V(F_i) := ⟨v.val, v.property⟩
    let o_i : F_i.Orientation := o.restrict restrict_le
    have hdeg_split : o_i.indegree v' + o_i.outdegree v' = F_i.degree v.val :=
      o_i.indegree_add_outdegree_eq_degree v'
    have hmem_iff (e : E(G)) : e.val ∈ E(F_i) ↔ e ∈ M i := by
      change e.val ∈ E(G.restrict (Subtype.val '' (M i : Set E(G)))) ↔ _
      rw [edgeSet_restrict, mem_inter_iff]
      exact ⟨fun ⟨_, e', he', hval⟩ ↦ (Subtype.ext hval) ▸ he',
        fun he ↦ ⟨e.property, e, he, rfl⟩⟩
    have hin_one : o_i.indegree v' = 1 := by
      rw [o.indegree_restrict restrict_le v']
      have hfilt : (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(F_i) ∧ o.head e = v) =
          (M i).filter fun e ↦ o.head e = v := by ext e; simp [hmem_iff]
      rw [hfilt, hMhead i v]
    have hout_one : o_i.outdegree v' = 1 := by
      rw [← o_i.indegree_reverse, Orientation.reverse_restrict,
        o.reverse.indegree_restrict restrict_le v']
      have hfilt : (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(F_i) ∧ o.reverse.head e = v) =
          (M i).filter fun e ↦ o.tail e = v := by ext e; simp [hmem_iff]
      rw [hfilt, hMtail i v]
    change F_i.degree v.val = 2
    omega

/-- A finite multigraph is `(k, 2)`-factorable if and only if every actual vertex has degree
`2 * k`. -/
theorem isKFactorable_two_iff_degree_eq_two_mul {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {k : ℕ} :
    G.IsKFactorable k 2 ↔ ∀ v : V(G), G.degree v.val = 2 * k :=
  ⟨fun h v ↦ by rw [h.degree_eq v, mul_comm], isKFactorable_two_of_degree_eq_two_mul⟩

/-- Every finite `(2 * k)`-regular multigraph with `1 ≤ k` admits a `2`-factor. -/
theorem exists_isKFactor_two_of_degree_eq_two_mul {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V(G), G.degree v.val = 2 * k) :
    ∃ F : Graph α β, G.IsKFactor 2 F := by
  obtain ⟨E, -, -, -, hF⟩ := isKFactorable_two_of_degree_eq_two_mul hdeg
  exact ⟨G.restrict (E ⟨0, hk⟩), hF ⟨0, hk⟩⟩

/-- On a loopless multigraph `G`, `(m, 2)`-factorability coincides with admitting a
`Fin m`-indexed `2`-factorization. -/
theorem isKFactorable_two_iff_exists_isTwoFactorization {G : Graph α β} [G.Loopless] {m : ℕ} :
    G.IsKFactorable m 2 ↔ ∃ F : Fin m → Graph α β, G.IsTwoFactorization F := by
  constructor
  · rintro ⟨E, hsub, hdisj, hunion, hfac⟩
    refine ⟨fun i ↦ G.restrict (E i), isTwoFactorization_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · exact fun i ↦ isKFactor_two_iff_isTwoFactor.mp (hfac i)
    · intro i j hij
      dsimp only [Function.onFun]
      rw [edgeSet_restrict, inter_eq_right.mpr (hsub i),
        edgeSet_restrict, inter_eq_right.mpr (hsub j)]
      exact hdisj hij
    · simp_rw [edgeSet_restrict, fun i ↦ inter_eq_right.mpr (hsub i)]
      exact hunion
  · rintro ⟨F, hF⟩
    rw [isTwoFactorization_iff] at hF
    refine ⟨fun i ↦ E(F i), fun i ↦ (hF.1 i).1.le.edgeSet_mono,
      hF.2.1, hF.2.2, fun i ↦ ?_⟩
    rw [eq_restrict_edgeSet_of_isSpanningSubgraph (hF.1 i).1]
    exact isKFactor_two_iff_isTwoFactor.mpr (hF.1 i)

end Petersen

/-! ### Cross-Set Edge Sets, Counts, and Bipartite Calculus -/

section BetweenEdges

variable {α : Type u} {β : Type v}

/-- The set of edges of `G` linking some vertex in `S` to some vertex in `T`. -/
def betweenEdgeSet (G : Graph α β) (S T : Set α) : Set β :=
  {e | ∃ x ∈ S, ∃ y ∈ T, G.IsLink e x y}

/-- Unfolding characterization of `Graph.betweenEdgeSet`. -/
theorem betweenEdgeSet_def (G : Graph α β) (S T : Set α) :
    G.betweenEdgeSet S T = {e | ∃ x ∈ S, ∃ y ∈ T, G.IsLink e x y} := (rfl)

/-- Membership in `G.betweenEdgeSet S T` holds iff `e` links some `x ∈ S` to some `y ∈ T`. -/
@[simp, grind =]
theorem mem_betweenEdgeSet_iff (G : Graph α β) (S T : Set α) (e : β) :
    e ∈ G.betweenEdgeSet S T ↔ ∃ x ∈ S, ∃ y ∈ T, G.IsLink e x y := Iff.rfl

/-- `Graph.betweenEdgeSet` is symmetric in its two endpoint sets. -/
theorem betweenEdgeSet_symm (G : Graph α β) (S T : Set α) :
    G.betweenEdgeSet S T = G.betweenEdgeSet T S := by
  ext e
  simp only [mem_betweenEdgeSet_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h.symm⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h.symm⟩⟩

/-- Every edge in `G.betweenEdgeSet S T` belongs to `E(G)`. -/
theorem betweenEdgeSet_subset_edgeSet (G : Graph α β) (S T : Set α) :
    G.betweenEdgeSet S T ⊆ E(G) :=
  fun _ ⟨_, _, _, _, h⟩ ↦ h.edge_mem

/-- When `E(G)` is finite, `G.betweenEdgeSet S T` is finite for any `S, T : Set α`. -/
theorem finite_betweenEdgeSet (G : Graph α β) [Finite E(G)] (S T : Set α) :
    (G.betweenEdgeSet S T).Finite :=
  (Set.toFinite E(G)).subset (G.betweenEdgeSet_subset_edgeSet S T)

/-- `Graph.betweenEdgeSet` is monotone in the multigraph and in both vertex subsets. -/
@[gcongr]
theorem betweenEdgeSet_mono {G H : Graph α β} (hHG : H ≤ G) {S₁ S₂ T₁ T₂ : Set α}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    H.betweenEdgeSet S₁ T₁ ⊆ G.betweenEdgeSet S₂ T₂ :=
  fun _ ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hS hx, y, hT hy, h.mono hHG⟩

/-- No edges of `G` join the empty set to `T`. -/
@[simp]
theorem betweenEdgeSet_empty_left (G : Graph α β) (T : Set α) :
    G.betweenEdgeSet ∅ T = ∅ := by
  ext e; simp

/-- No edges of `G` join `S` to the empty set. -/
@[simp]
theorem betweenEdgeSet_empty_right (G : Graph α β) (S : Set α) :
    G.betweenEdgeSet S ∅ = ∅ := by
  ext e; simp

/-- Between two singleton sets `{x}` and `{y}`, `G.betweenEdgeSet` coincides with
`G.linkEdgeSet x y`. -/
@[simp]
theorem betweenEdgeSet_singleton_singleton (G : Graph α β) (x y : α) :
    G.betweenEdgeSet {x} {y} = G.linkEdgeSet x y := by
  ext e; simp

/-- The number of edges of `G` between `S` and `T`, defined as `(G.betweenEdgeSet S T).ncard`
(returning `0` if `G.betweenEdgeSet S T` is infinite). -/
noncomputable def betweenEdgeCount (G : Graph α β) (S T : Set α) : ℕ :=
  (G.betweenEdgeSet S T).ncard

/-- Unfolding characterization of `Graph.betweenEdgeCount`. -/
theorem betweenEdgeCount_def (G : Graph α β) (S T : Set α) :
    G.betweenEdgeCount S T = (G.betweenEdgeSet S T).ncard := (rfl)

/-- `Graph.betweenEdgeCount` is symmetric in its two endpoint sets. -/
theorem betweenEdgeCount_symm (G : Graph α β) (S T : Set α) :
    G.betweenEdgeCount S T = G.betweenEdgeCount T S := by
  rw [betweenEdgeCount_def, betweenEdgeCount_def, G.betweenEdgeSet_symm]

/-- `Graph.betweenEdgeCount` is monotone in the multigraph and in both vertex subsets when `E(G)`
is finite. -/
@[gcongr]
theorem betweenEdgeCount_mono {G H : Graph α β} [Finite E(G)] (hHG : H ≤ G)
    {S₁ S₂ T₁ T₂ : Set α} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    H.betweenEdgeCount S₁ T₁ ≤ G.betweenEdgeCount S₂ T₂ :=
  Set.ncard_le_ncard (betweenEdgeSet_mono hHG hS hT) (G.finite_betweenEdgeSet S₂ T₂)

/-- The edge count between `∅` and `T` is `0`. -/
@[simp]
theorem betweenEdgeCount_empty_left (G : Graph α β) (T : Set α) :
    G.betweenEdgeCount ∅ T = 0 := by
  rw [betweenEdgeCount_def, G.betweenEdgeSet_empty_left, Set.ncard_empty]

/-- The edge count between `S` and `∅` is `0`. -/
@[simp]
theorem betweenEdgeCount_empty_right (G : Graph α β) (S : Set α) :
    G.betweenEdgeCount S ∅ = 0 := by
  rw [betweenEdgeCount_def, G.betweenEdgeSet_empty_right, Set.ncard_empty]

/-- Between two singleton sets `{x}` and `{y}`, `G.betweenEdgeCount` coincides with
`G.edgeMultiplicity x y`. -/
@[simp]
theorem betweenEdgeCount_singleton_singleton (G : Graph α β) (x y : α) :
    G.betweenEdgeCount {x} {y} = G.edgeMultiplicity x y := by
  rw [betweenEdgeCount_def, G.betweenEdgeSet_singleton_singleton, edgeMultiplicity_def]

private theorem betweenEdgeCount_coe_eq_sum_right {G : Graph α β} [Finite E(G)] {S : Set α}
    {T : Finset α} (hST : ∀ t ∈ T, ∀ s ∈ S, s ≠ t) :
    G.betweenEdgeCount S (T : Set α) = ∑ t ∈ T, G.betweenEdgeCount S {t} := by
  have hset : G.betweenEdgeSet S (T : Set α) = ⋃ t ∈ T, G.betweenEdgeSet S {t} := by
    ext e
    simp only [mem_betweenEdgeSet_iff, Finset.mem_coe, mem_iUnion, mem_singleton_iff,
      exists_eq_left]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h⟩, fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩
  have hdisj : (T : Set α).PairwiseDisjoint fun t ↦ G.betweenEdgeSet S {t} := by
    intro t₁ ht₁ t₂ ht₂ hne
    refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨s₁, hs₁, y₁, hy₁, hl₁⟩ := (G.mem_betweenEdgeSet_iff S {t₁} e).mp he₁
    obtain ⟨s₂, _, y₂, hy₂, hl₂⟩ := (G.mem_betweenEdgeSet_iff S {t₂} e).mp he₂
    rw [mem_singleton_iff.mp hy₁] at hl₁
    rw [mem_singleton_iff.mp hy₂] at hl₂
    rcases hl₁.eq_and_eq_or_eq_and_eq hl₂ with ⟨_, h⟩ | ⟨h, _⟩
    · exact hne h
    · exact hST t₂ (Finset.mem_coe.mp ht₂) s₁ hs₁ h
  rw [betweenEdgeCount_def, hset,
    ncard_biUnion_finset T _ hdisj (fun t _ ↦ G.finite_betweenEdgeSet S {t})]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem betweenEdgeCount_coe_eq_sum_left {G : Graph α β} [Finite E(G)] {S : Finset α}
    {T : Set α} (hST : ∀ s ∈ S, ∀ t ∈ T, s ≠ t) :
    G.betweenEdgeCount (S : Set α) T = ∑ s ∈ S, G.betweenEdgeCount {s} T := by
  rw [G.betweenEdgeCount_symm,
    betweenEdgeCount_coe_eq_sum_right (fun s hs t ht ↦ (hST s hs t ht).symm)]
  exact Finset.sum_congr rfl fun s _ ↦ G.betweenEdgeCount_symm T {s}

/-- For `[Finite E(G)]`, a vertex `u : α`, and a finite actual vertex set `B : Finset V(G)` not
containing `u`, `G.betweenEdgeCount {u} (Subtype.val '' B)` sums the edge multiplicities
`G.edgeMultiplicity u b.1` over `b ∈ B`. -/
theorem betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity {G : Graph α β} [Finite E(G)]
    {u : α} {B : Finset V(G)} (hu : ∀ b ∈ B, u ≠ b.val) :
    G.betweenEdgeCount {u} (Subtype.val '' (B : Set V(G))) =
      ∑ b ∈ B, G.edgeMultiplicity u b.val := by
  let T : Finset α := B.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcoe : (T : Set α) = Subtype.val '' (B : Set V(G)) := Finset.coe_map _ B
  rw [← hcoe, betweenEdgeCount_coe_eq_sum_right]
  · simp only [T, Finset.sum_map, Embedding.coeFn_mk, betweenEdgeCount_singleton_singleton]
  · intro t ht s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ht
    rw [mem_singleton_iff.mp hs]
    exact hu b hb

/-- For `[Finite E(G)]`, a finite actual vertex set `A : Finset V(G)`, and a vertex `v : α` outside
`A`, `G.betweenEdgeCount (Subtype.val '' A) {v}` sums `G.edgeMultiplicity a.1 v` over `a ∈ A`. -/
theorem betweenEdgeCount_singleton_right_eq_sum_edgeMultiplicity {G : Graph α β} [Finite E(G)]
    {A : Finset V(G)} {v : α} (hv : ∀ a ∈ A, a.val ≠ v) :
    G.betweenEdgeCount (Subtype.val '' (A : Set V(G))) {v} =
      ∑ a ∈ A, G.edgeMultiplicity a.val v := by
  rw [G.betweenEdgeCount_symm,
    G.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity fun a ha ↦ (hv a ha).symm]
  exact Finset.sum_congr rfl fun a _ ↦ G.edgeMultiplicity_symm v a.val

/-- For disjoint finite actual vertex sets `A, B : Finset V(G)` in a finite-edge multigraph `G`,
the cross-set edge count splits additively over `a ∈ A`. -/
theorem betweenEdgeCount_eq_sum_left {G : Graph α β} [Finite E(G)] {A B : Finset V(G)}
    (hdisj : Disjoint A B) :
    G.betweenEdgeCount (Subtype.val '' (A : Set V(G))) (Subtype.val '' (B : Set V(G))) =
      ∑ a ∈ A, G.betweenEdgeCount {a.val} (Subtype.val '' (B : Set V(G))) := by
  let S : Finset α := A.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcoe : (S : Set α) = Subtype.val '' (A : Set V(G)) := Finset.coe_map _ A
  rw [← hcoe, betweenEdgeCount_coe_eq_sum_left]
  · simp only [S, Finset.sum_map, Embedding.coeFn_mk]
  · intro s hs t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨b, hb, rfl⟩ := ht
    exact fun h ↦ Finset.disjoint_left.mp hdisj ha (Subtype.ext h ▸ hb)

/-- For disjoint finite actual vertex sets `A, B : Finset V(G)` in a finite-edge multigraph `G`,
the cross-set edge count splits additively over `b ∈ B`. -/
theorem betweenEdgeCount_eq_sum_right {G : Graph α β} [Finite E(G)] {A B : Finset V(G)}
    (hdisj : Disjoint A B) :
    G.betweenEdgeCount (Subtype.val '' (A : Set V(G))) (Subtype.val '' (B : Set V(G))) =
      ∑ b ∈ B, G.betweenEdgeCount (Subtype.val '' (A : Set V(G))) {b.val} := by
  rw [G.betweenEdgeCount_symm, G.betweenEdgeCount_eq_sum_left hdisj.symm]
  exact Finset.sum_congr rfl fun b _ ↦ G.betweenEdgeCount_symm {b.val} _

/-- For disjoint finite actual vertex sets `A, B : Finset V(G)` in a finite-edge multigraph `G`,
the cross-set edge count equals the double sum of edge multiplicities across `A × B`. -/
theorem betweenEdgeCount_eq_sum_sum_edgeMultiplicity {G : Graph α β} [Finite E(G)]
    {A B : Finset V(G)} (hdisj : Disjoint A B) :
    G.betweenEdgeCount (Subtype.val '' (A : Set V(G))) (Subtype.val '' (B : Set V(G))) =
      ∑ a ∈ A, ∑ b ∈ B, G.edgeMultiplicity a.val b.val := by
  rw [G.betweenEdgeCount_eq_sum_left hdisj]
  refine Finset.sum_congr rfl fun a ha ↦
    G.betweenEdgeCount_singleton_left_eq_sum_edgeMultiplicity fun b hb h ↦
      Finset.disjoint_left.mp hdisj ha (Subtype.ext h ▸ hb)

namespace IsBipartition

/-- In any subgraph `H ≤ G` of a finite-edge multigraph `G` with bipartition `(X, Y)`, the degree
of a left vertex `x ∈ X` equals `H.betweenEdgeCount {x.1} (Subtype.val '' Y)`. -/
theorem degree_of_le_left_eq_betweenEdgeCount {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) {x : V(G)} (hx : x ∈ X) :
    H.degree x.val = H.betweenEdgeCount {x.val} (Subtype.val '' (Y : Set V(G))) := by
  have : G.Loopless := hXY.loopless
  have : H.Loopless := Loopless.anti hHG
  have hfinH : (H.incidenceSet x.val).Finite :=
    (G.finite_incidenceSet x.val).subset fun _ he ↦ he.mono hHG
  rw [H.degree_eq_ncard_add_ncard hfinH, H.loopSet_eq_empty, ncard_empty, add_zero,
    betweenEdgeCount_def]
  refine congrArg Set.ncard ?_
  ext e
  simp only [mem_incidenceSet, Inc, mem_betweenEdgeSet_iff, mem_singleton_iff, exists_eq_left,
    mem_image, Finset.mem_coe]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩
  have hwG : G.IsLink e x.val w := hw.mono hHG
  exact ⟨w, ⟨⟨w, hwG.right_mem⟩, hXY.mem_right_of_isLink hwG hx, rfl⟩, hw⟩

/-- In any subgraph `H ≤ G` of a finite-edge multigraph `G` with bipartition `(X, Y)`, the degree
of a right vertex `y ∈ Y` equals `H.betweenEdgeCount (Subtype.val '' X) {y.1}`. -/
theorem degree_of_le_right_eq_betweenEdgeCount {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) {y : V(G)} (hy : y ∈ Y) :
    H.degree y.val = H.betweenEdgeCount (Subtype.val '' (X : Set V(G))) {y.val} := by
  rw [hXY.symm.degree_of_le_left_eq_betweenEdgeCount hHG hy, H.betweenEdgeCount_symm]

/-- Splitting `Y` into `B ⊆ Y` and `Y \ B` decomposes `H.degree x.1` for `x ∈ X` and `H ≤ G` into
the sum of cross-set edge counts to `B` and to `Y \ B`. -/
theorem degree_of_le_left_eq_add_betweenEdgeCount {G : Graph α β} [Finite E(G)] [DecidableEq V(G)]
    {X Y B : Finset V(G)} (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) (hB : B ⊆ Y)
    {x : V(G)} (hx : x ∈ X) :
    H.degree x.val =
      H.betweenEdgeCount {x.val} (Subtype.val '' (B : Set V(G))) +
        H.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) := by
  have : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
  have hne : ∀ y ∈ Y, x.val ≠ y.val :=
    fun y hy h ↦ Finset.disjoint_left.mp hXY.disjoint hx (Subtype.ext h ▸ hy)
  let TB : Finset α := B.map ⟨Subtype.val, Subtype.val_injective⟩
  let TD : Finset α := (Y \ B).map ⟨Subtype.val, Subtype.val_injective⟩
  let TY : Finset α := Y.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcB : (TB : Set α) = Subtype.val '' (B : Set V(G)) := Finset.coe_map _ B
  have hcD : (TD : Set α) = Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G)) :=
    Finset.coe_map _ (Y \ B)
  have hcY : (TY : Set α) = Subtype.val '' (Y : Set V(G)) := Finset.coe_map _ Y
  rw [hXY.degree_of_le_left_eq_betweenEdgeCount hHG hx, ← hcY, ← hcB, ← hcD,
    betweenEdgeCount_coe_eq_sum_right (fun t ht s hs ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ht
      exact mem_singleton_iff.mp hs ▸ hne y hy),
    betweenEdgeCount_coe_eq_sum_right (fun t ht s hs ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ht
      exact mem_singleton_iff.mp hs ▸ hne y (hB hy)),
    betweenEdgeCount_coe_eq_sum_right (fun t ht s hs ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ht
      exact mem_singleton_iff.mp hs ▸ hne y (Finset.sdiff_subset hy))]
  simp only [TY, TB, TD, Finset.sum_map, Embedding.coeFn_mk]
  rw [add_comm, Finset.sum_sdiff hB]

/-- Splitting `X` into `A ⊆ X` and `X \ A` decomposes `H.degree y.1` for `y ∈ Y` and `H ≤ G` into
the sum of cross-set edge counts from `A` and from `X \ A`. -/
theorem degree_of_le_right_eq_add_betweenEdgeCount {G : Graph α β} [Finite E(G)] [DecidableEq V(G)]
    {X Y A : Finset V(G)} (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) (hA : A ⊆ X)
    {y : V(G)} (hy : y ∈ Y) :
    H.degree y.val =
      H.betweenEdgeCount (Subtype.val '' (A : Set V(G))) {y.val} +
        H.betweenEdgeCount (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G))) {y.val} := by
  rw [hXY.symm.degree_of_le_left_eq_add_betweenEdgeCount hHG hA hy, H.betweenEdgeCount_symm {y.val},
    H.betweenEdgeCount_symm {y.val}]

/-- Deleting `B ⊆ Y` from a finite-edge multigraph `G` with bipartition `(X, Y)` leaves every left
vertex `x ∈ X` with degree `G.betweenEdgeCount {x.1} (Subtype.val '' (Y \ B))`. -/
theorem degree_deleteVerts_left_eq_betweenEdgeCount {G : Graph α β} [Finite E(G)]
    [DecidableEq V(G)] {X Y B : Finset V(G)} (hXY : G.IsBipartition X Y) (hB : B ⊆ Y)
    {x : V(G)} (hx : x ∈ X) :
    (G.deleteVerts (Subtype.val '' (B : Set V(G)))).degree x.val =
      G.betweenEdgeCount {x.val} (Subtype.val '' ((Y \ B : Finset V(G)) : Set V(G))) := by
  rw [hXY.degree_of_le_left_eq_betweenEdgeCount deleteVerts_le hx, betweenEdgeCount_def,
    betweenEdgeCount_def]
  have hxB : x.val ∉ Subtype.val '' (B : Set V(G)) := by
    rintro ⟨b, hb, hbx⟩
    exact Finset.disjoint_left.mp hXY.disjoint hx (Subtype.ext hbx.symm ▸ hB hb)
  refine congrArg Set.ncard ?_
  ext e
  simp only [mem_betweenEdgeSet_iff, mem_singleton_iff, exists_eq_left, deleteVerts_isLink,
    mem_image, Finset.mem_coe, Finset.mem_sdiff]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, hl, -, hyB⟩
    exact ⟨y.val, ⟨y, ⟨hy, fun hb ↦ hyB ⟨y, hb, rfl⟩⟩, rfl⟩, hl⟩
  · rintro ⟨w, ⟨y, ⟨hyY, hyB⟩, rfl⟩, hl⟩
    refine ⟨y.val, ⟨y, hyY, rfl⟩, hl, hxB, ?_⟩
    rintro ⟨b, hb, hby⟩
    exact hyB (Subtype.ext hby ▸ hb)

/-- Deleting `A ⊆ X` from a finite-edge multigraph `G` with bipartition `(X, Y)` leaves every right
vertex `y ∈ Y` with degree `G.betweenEdgeCount (Subtype.val '' (X \ A)) {y.1}`. -/
theorem degree_deleteVerts_right_eq_betweenEdgeCount {G : Graph α β} [Finite E(G)]
    [DecidableEq V(G)] {X Y A : Finset V(G)} (hXY : G.IsBipartition X Y) (hA : A ⊆ X)
    {y : V(G)} (hy : y ∈ Y) :
    (G.deleteVerts (Subtype.val '' (A : Set V(G)))).degree y.val =
      G.betweenEdgeCount (Subtype.val '' ((X \ A : Finset V(G)) : Set V(G))) {y.val} := by
  rw [hXY.symm.degree_deleteVerts_left_eq_betweenEdgeCount hA hy, G.betweenEdgeCount_symm]

/-- In any subgraph `H ≤ G` of a finite-edge multigraph `G` with bipartition `(X, Y)`, the sum of
degrees over the left part `X` equals `E(H).ncard`. -/
theorem sum_degree_of_le_left_eq_ncard_edgeSet {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) :
    ∑ x ∈ X, H.degree x.val = E(H).ncard := by
  have : Finite E(H) := ((Set.toFinite E(G)).subset hHG.edgeSet_mono).to_subtype
  let SX : Finset α := X.map ⟨Subtype.val, Subtype.val_injective⟩
  let SY : Finset α := Y.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcX : (SX : Set α) = Subtype.val '' (X : Set V(G)) := Finset.coe_map _ X
  have hcY : (SY : Set α) = Subtype.val '' (Y : Set V(G)) := Finset.coe_map _ Y
  have hne : ∀ s ∈ SX, ∀ t ∈ SY, s ≠ t := by
    intro s hs t ht h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.disjoint_left.mp hXY.disjoint hx (Subtype.ext h ▸ hy)
  have hbet : H.betweenEdgeSet (SX : Set α) (SY : Set α) = E(H) := by
    refine Subset.antisymm (H.betweenEdgeSet_subset_edgeSet _ _) fun e he ↦ ?_
    obtain ⟨u, w, huw⟩ := H.exists_isLink_of_mem_edgeSet he
    have huwG : G.IsLink e u w := huw.mono hHG
    rcases hXY.isLink (x := ⟨u, huwG.left_mem⟩) (y := ⟨w, huwG.right_mem⟩) huwG with
      ⟨huX, hwY⟩ | ⟨huY, hwX⟩
    · exact ⟨u, hcX.symm ▸ ⟨⟨u, huwG.left_mem⟩, huX, rfl⟩,
        w, hcY.symm ▸ ⟨⟨w, huwG.right_mem⟩, hwY, rfl⟩, huw⟩
    · exact ⟨w, hcX.symm ▸ ⟨⟨w, huwG.right_mem⟩, hwX, rfl⟩,
        u, hcY.symm ▸ ⟨⟨u, huwG.left_mem⟩, huY, rfl⟩, huw.symm⟩
  calc
    ∑ x ∈ X, H.degree x.val = ∑ x ∈ X, H.betweenEdgeCount {x.val} (SY : Set α) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hcY, hXY.degree_of_le_left_eq_betweenEdgeCount hHG hx]
    _ = ∑ s ∈ SX, H.betweenEdgeCount {s} (SY : Set α) :=
      (Finset.sum_map X ⟨Subtype.val, Subtype.val_injective⟩
        fun s ↦ H.betweenEdgeCount {s} (SY : Set α)).symm
    _ = H.betweenEdgeCount (SX : Set α) (SY : Set α) :=
      (betweenEdgeCount_coe_eq_sum_left hne).symm
    _ = E(H).ncard := by rw [betweenEdgeCount_def, hbet]

/-- In any subgraph `H ≤ G` of a finite-edge multigraph `G` with bipartition `(X, Y)`, the sum of
degrees over the right part `Y` equals `E(H).ncard`. -/
theorem sum_degree_of_le_right_eq_ncard_edgeSet {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) :
    ∑ y ∈ Y, H.degree y.val = E(H).ncard :=
  hXY.symm.sum_degree_of_le_left_eq_ncard_edgeSet hHG

/-- In any subgraph `H ≤ G` of a finite-edge multigraph `G` with bipartition `(X, Y)`, the sum of
degrees over `X` equals the sum of degrees over `Y`. -/
theorem sum_degree_of_le_left_eq_sum_degree_right {G : Graph α β} [Finite E(G)] {X Y : Finset V(G)}
    (hXY : G.IsBipartition X Y) {H : Graph α β} (hHG : H ≤ G) :
    ∑ x ∈ X, H.degree x.val = ∑ y ∈ Y, H.degree y.val :=
  (hXY.sum_degree_of_le_left_eq_ncard_edgeSet hHG).trans
    (hXY.sum_degree_of_le_right_eq_ncard_edgeSet hHG).symm

end IsBipartition

end BetweenEdges

/-! ### Non-Vacuity Witnesses and Concrete Benchmarks for Petersen's Theorem -/

section Witnesses

/-- The `4`-regular looped multigraph on `Fin 2` (`V = {0, 1}`) with `4` edges (`Fin 4`), where
edges `0, 1` link `0` and `1`, edge `2` is a loop at `0`, and edge `3` is a loop at `1`. -/
def loopedBananaFour : Graph (Fin 2) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w :=
    match e with
    | 0 => (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
    | 1 => (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
    | 2 => u = 0 ∧ w = 0
    | 3 => u = 1 ∧ w = 1
  isLink_symm e _ := ⟨fun u w h ↦ by fin_cases e <;> simp only at h ⊢ <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by fin_cases e <;> simp only at h₁ h₂ <;> omega
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    fin_cases e
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 0, rfl, rfl⟩
    · exact ⟨1, 1, rfl, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `Graph.loopedBananaFour` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_loopedBananaFour : V(loopedBananaFour) = Set.univ := (rfl)

/-- The edge set of `Graph.loopedBananaFour` is `Set.univ`. -/
@[simp, grind =]
theorem edgeSet_loopedBananaFour : E(loopedBananaFour) = Set.univ := (rfl)

/-- Explicit link characterization of `Graph.loopedBananaFour`. -/
theorem isLink_loopedBananaFour_iff (e : Fin 4) (u w : Fin 2) :
    loopedBananaFour.IsLink e u w ↔
      match e with
      | 0 => (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
      | 1 => (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
      | 2 => u = 0 ∧ w = 0
      | 3 => u = 1 ∧ w = 1 := Iff.rfl

private instance (e : Fin 4) (u w : Fin 2) : Decidable (loopedBananaFour.IsLink e u w) :=
  match e with
  | 0 | 1 => decidable_of_iff ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)) Iff.rfl
  | 2 => decidable_of_iff (u = 0 ∧ w = 0) Iff.rfl
  | 3 => decidable_of_iff (u = 1 ∧ w = 1) Iff.rfl

private theorem degree_eq_card_filter {m n : ℕ} (G : Graph (Fin m) (Fin n))
    [∀ e u w, Decidable (G.IsLink e u w)] (v : Fin m) :
    G.degree v =
      (Finset.univ.filter fun e : Fin n ↦ ∃ w, G.IsLink e v w).card +
        (Finset.univ.filter fun e : Fin n ↦ G.IsLink e v v).card := by
  rw [G.degree_eq_ncard_add_ncard_of_finite v, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  congr 2
  · ext e; simp [mem_incidenceSet, Inc]
  · ext e
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_loopSet]
    rfl

/-- Concrete looped `4`-regular benchmark: `Graph.loopedBananaFour` is `4`-regular, is not
loopless, and decomposes into the parallel-edge `2`-factor `restrict {0, 1}` and the double-loop
`2`-factor `restrict {2, 3}`. -/
theorem isKFactorable_loopedBananaFour :
    (∀ v : V(loopedBananaFour), loopedBananaFour.degree v.val = 4) ∧
      ¬ loopedBananaFour.Loopless ∧
      loopedBananaFour.IsKFactor 2 (loopedBananaFour.restrict {0, 1}) ∧
      loopedBananaFour.IsKFactor 2 (loopedBananaFour.restrict {2, 3}) ∧
      loopedBananaFour.IsKFactorable 2 2 := by
  have hdeg : ∀ v : V(loopedBananaFour), loopedBananaFour.degree v.val = 4 := by
    rintro ⟨v, hv⟩; dsimp only; clear hv
    rw [degree_eq_card_filter loopedBananaFour v]; revert v; decide
  have hF₁ : loopedBananaFour.IsKFactor 2 (loopedBananaFour.restrict {0, 1}) := by
    let dec : ∀ e u w, Decidable ((loopedBananaFour.restrict {0, 1}).IsLink e u w) := fun e u w ↦
      decidable_of_iff (e ∈ ({0, 1} : Finset (Fin 4)) ∧ loopedBananaFour.IsLink e u w)
        (by simp [restrict_isLink])
    refine isKFactor_iff_degree.mpr ⟨⟨restrict_le, rfl⟩, ?_⟩
    rintro ⟨v, hv⟩; dsimp only; rw [@degree_eq_card_filter _ _ _ dec v]
    simp only [restrict_isLink, mem_insert_iff, mem_singleton_iff]
    clear hv hdeg dec; revert v; decide
  have hF₂ : loopedBananaFour.IsKFactor 2 (loopedBananaFour.restrict {2, 3}) := by
    let dec : ∀ e u w, Decidable ((loopedBananaFour.restrict {2, 3}).IsLink e u w) := fun e u w ↦
      decidable_of_iff (e ∈ ({2, 3} : Finset (Fin 4)) ∧ loopedBananaFour.IsLink e u w)
        (by simp [restrict_isLink])
    refine isKFactor_iff_degree.mpr ⟨⟨restrict_le, rfl⟩, ?_⟩
    rintro ⟨v, hv⟩; dsimp only; rw [@degree_eq_card_filter _ _ _ dec v]
    simp only [restrict_isLink, mem_insert_iff, mem_singleton_iff]
    clear hv hdeg hF₁ dec; revert v; decide
  exact ⟨hdeg, fun h ↦ h.not_isLoopAt 2 0 ⟨rfl, rfl⟩, hF₁, hF₂,
    isKFactorable_two_of_degree_eq_two_mul hdeg⟩

/-- Concrete simple `4`-regular benchmark: the complete graph `K₅` on `Fin 5` decomposes into the
step-`1` and step-`2` `2`-factors `E₁` and `E₂`, each realized by an explicit Hamiltonian `5`-cycle,
witnessing `K₅.IsKFactorable 2 2`. -/
theorem exists_hamiltonian_five_cycle_two_factorization_complete_fin5 :
    let K5 := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))
    let E₁ : Set (Sym2 (Fin 5)) := {e | ∃ i : Fin 5, e = s(i, i + 1)}
    let E₂ : Set (Sym2 (Fin 5)) := {e | ∃ i : Fin 5, e = s(i, i + 2)}
    Disjoint E₁ E₂ ∧ E₁ ∪ E₂ = E(K5) ∧
      K5.IsKFactor 2 (K5.restrict E₁) ∧ K5.IsKFactor 2 (K5.restrict E₂) ∧
      (∃ p₁ : (K5.restrict E₁).Walk 0 0,
        p₁.IsCycle ∧ p₁.length = 5 ∧ ∀ v : Fin 5, v ∈ p₁.support) ∧
      (∃ p₂ : (K5.restrict E₂).Walk 0 0,
        p₂.IsCycle ∧ p₂.length = 5 ∧ ∀ v : Fin 5, v ∈ p₂.support) ∧
      K5.IsKFactorable 2 2 := by
  let K5 := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 5))
  let E₁ : Set (Sym2 (Fin 5)) := {e | ∃ i : Fin 5, e = s(i, i + 1)}
  let E₂ : Set (Sym2 (Fin 5)) := {e | ∃ i : Fin 5, e = s(i, i + 2)}
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦
      (by decide : ∀ a b : Fin 5, s(a, a + 1) ≠ s(b, b + 2)) i j (hi.symm.trans hj)
  have hunion : E₁ ∪ E₂ = E(K5) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [E₁, E₂, K5, mem_union, mem_ofPred, edgeSet_ofSimpleGraph,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    exact (by decide : ∀ x y : Fin 5,
      ((∃ i : Fin 5, s(x, y) = s(i, i + 1)) ∨ (∃ i : Fin 5, s(x, y) = s(i, i + 2))) ↔ x ≠ y) a b
  have hkFactor (d : Fin 5) (hd : d = 1 ∨ d = 2) :
      K5.IsKFactor 2 (K5.restrict {e | ∃ i : Fin 5, e = s(i, i + d)}) := by
    let Ed : Set (Sym2 (Fin 5)) := {e | ∃ i : Fin 5, e = s(i, i + d)}
    have hloop : (K5.restrict Ed).Loopless := Loopless.anti restrict_le
    rw [isKFactor_iff_degree]
    refine ⟨⟨restrict_le, rfl⟩, ?_⟩
    rintro ⟨v, -⟩
    dsimp only
    rw [(K5.restrict Ed).degree_eq_incidenceCount, incidenceCount_def]
    have hset : (K5.restrict Ed).incidenceSet v =
        (({s(v, v + d), s(v - d, v)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Ed, K5, mem_incidenceSet, Inc, restrict_isLink, ofSimpleGraph_isLink,
        SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, mem_ofPred, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      exact (by decide : ∀ d₀ : Fin 5, d₀ = 1 ∨ d₀ = 2 → ∀ v₀ a₀ b₀ : Fin 5,
        (∃ y, (∃ i, s(a₀, b₀) = s(i, i + d₀)) ∧ s(a₀, b₀) = s(v₀, y) ∧ a₀ ≠ b₀) ↔
          s(a₀, b₀) = s(v₀, v₀ + d₀) ∨ s(a₀, b₀) = s(v₀ - d₀, v₀)) d hd v a b
    have hcard : ({s(v, v + d), s(v - d, v)} : Finset (Sym2 (Fin 5))).card = 2 :=
      (by decide : ∀ d₀ : Fin 5, d₀ = 1 ∨ d₀ = 2 → ∀ v₀ : Fin 5,
        ({s(v₀, v₀ + d₀), s(v₀ - d₀, v₀)} : Finset (Sym2 (Fin 5))).card = 2) d hd v
    rw [hset, Set.ncard_coe_finset, hcard]
  have hF₁ : K5.IsKFactor 2 (K5.restrict E₁) := hkFactor 1 (.inl rfl)
  have hF₂ : K5.IsKFactor 2 (K5.restrict E₂) := hkFactor 2 (.inr rfl)
  have hl₁ (i : Fin 5) : (K5.restrict E₁).IsLink s(i, i + 1) i (i + 1) := by
    simp only [K5, E₁, restrict_isLink, mem_ofPred, ofSimpleGraph_isLink,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, true_and]
    exact ⟨⟨i, rfl⟩, (by decide : ∀ j : Fin 5, j ≠ j + 1) i⟩
  have hl₂ (i : Fin 5) : (K5.restrict E₂).IsLink s(i, i + 2) i (i + 2) := by
    simp only [K5, E₂, restrict_isLink, mem_ofPred, ofSimpleGraph_isLink,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, true_and]
    exact ⟨⟨i, rfl⟩, (by decide : ∀ j : Fin 5, j ≠ j + 2) i⟩
  let p₁ : (K5.restrict E₁).Walk 0 0 :=
    .cons _ (hl₁ 0) (.cons _ (hl₁ 1) (.cons _ (hl₁ 2) (.cons _ (hl₁ 3) (.cons _ (hl₁ 4) .nil))))
  let p₂ : (K5.restrict E₂).Walk 0 0 :=
    .cons _ (hl₂ 0) (.cons _ (hl₂ 2) (.cons _ (hl₂ 4) (.cons _ (hl₂ 1) (.cons _ (hl₂ 3) .nil))))
  have hp₁ : p₁.IsCycle ∧ p₁.length = 5 ∧ ∀ v : Fin 5, v ∈ p₁.support :=
    ⟨(Walk.isCycle_def _).mpr ⟨fun h ↦ Walk.not_nil_cons (h ▸ Walk.nil_nil),
      by simp only [p₁, Walk.edges_cons, Walk.edges_nil]; decide,
      by simp only [p₁, Walk.support_cons, Walk.support_nil, List.tail_cons]; decide⟩,
      by simp [p₁], by simp only [p₁, Walk.support_cons, Walk.support_nil]; decide⟩
  have hp₂ : p₂.IsCycle ∧ p₂.length = 5 ∧ ∀ v : Fin 5, v ∈ p₂.support :=
    ⟨(Walk.isCycle_def _).mpr ⟨fun h ↦ Walk.not_nil_cons (h ▸ Walk.nil_nil),
      by simp only [p₂, Walk.edges_cons, Walk.edges_nil]; decide,
      by simp only [p₂, Walk.support_cons, Walk.support_nil, List.tail_cons]; decide⟩,
      by simp [p₂], by simp only [p₂, Walk.support_cons, Walk.support_nil]; decide⟩
  have hfac : K5.IsKFactorable 2 2 := by
    refine ⟨fun k ↦ if k = 0 then E₁ else E₂, fun k ↦ ?_, fun i j hij ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases k
      exacts [hunion ▸ subset_union_left, hunion ▸ subset_union_right]
    · fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hdisj, hdisj.symm, absurd rfl hij]
    · rw [← hunion]; ext e; simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp_all,
        fun h ↦ h.elim (fun h₁ ↦ ⟨0, h₁⟩) (fun h₂ ↦ ⟨1, h₂⟩)⟩
    · fin_cases k
      exacts [hF₁, hF₂]
  exact ⟨hdisj, hunion, hF₁, hF₂, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hfac⟩

/-- Positive non-vacuity witness: the `4`-regular parallel-edge multigraph
`Graph.banana false true (Set.univ : Set (Fin 4))` is `(2, 2)`-factorable into two `2`-factors. -/
theorem isKFactorable_banana_bool_four :
    (Graph.banana false true (Set.univ : Set (Fin 4))).IsKFactorable 2 2 := by
  refine isKFactorable_two_of_degree_eq_two_mul fun v ↦ ?_
  have hv := v.property
  simp only [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with hv | hv <;> rw [hv]
  · rw [degree_banana_left Bool.false_ne_true Set.finite_univ]; simp
  · rw [degree_banana_right Bool.false_ne_true Set.finite_univ]; simp

/-- Negative non-vacuity witness: the `3`-regular parallel-edge multigraph
`Graph.banana false true (Set.univ : Set (Fin 3))` is not `(m, 2)`-factorable for any `m : ℕ`. -/
theorem not_isKFactorable_banana_bool_three (m : ℕ) :
    ¬ (Graph.banana false true (Set.univ : Set (Fin 3))).IsKFactorable m 2 := by
  intro h
  have hv : false ∈ V(Graph.banana false true (Set.univ : Set (Fin 3))) := by simp
  have hdeg : (Graph.banana false true (Set.univ : Set (Fin 3))).degree false = m * 2 :=
    h.degree_eq ⟨false, hv⟩
  have h3 : (Graph.banana false true (Set.univ : Set (Fin 3))).degree false = 3 := by
    rw [degree_banana_left Bool.false_ne_true Set.finite_univ]; simp
  omega

/-- Positive `2`-factor witness on the `3`-regular theta multigraph: although
`Graph.banana false true (Set.univ : Set (Fin 3))` is not `2`-factorable, restricting to two
parallel edges `{0, 1}` yields a `2`-factor. -/
theorem exists_isKFactor_banana_bool_three :
    ∃ F, (Graph.banana false true (Set.univ : Set (Fin 3))).IsKFactor 2 F := by
  let G := Graph.banana false true (Set.univ : Set (Fin 3))
  refine ⟨G.restrict ({0, 1} : Set (Fin 3)), isKFactor_iff_degree.mpr ⟨⟨restrict_le, rfl⟩, ?_⟩⟩
  have hrest : G.restrict ({0, 1} : Set (Fin 3)) =
      Graph.banana false true ({0, 1} : Set (Fin 3)) := by
    refine (Compatible.of_le_le restrict_le
      (IsSpanningSubgraph.banana_mono (subset_univ ({0, 1} : Set (Fin 3)))).le).ext
      (by simp [G]) ?_
    rw [edgeSet_restrict, edgeSet_banana, edgeSet_banana, univ_inter]
  rintro ⟨v, hv⟩
  simp only [vertexSet_banana, mem_insert_iff, mem_singleton_iff] at hv
  rw [hrest]
  rcases hv with rfl | rfl
  · rw [degree_banana_left Bool.false_ne_true (toFinite _), Set.ncard_pair (by decide)]
  · rw [degree_banana_right Bool.false_ne_true (toFinite _), Set.ncard_pair (by decide)]

/-- The `4`-vertex `3`-regular claw-with-loops multigraph on `Fin 4` with `6` edges (`3` bridges
from `0` to `1, 2, 3` and `1` loop at each of `1, 2, 3`). -/
private def clawWithLoops : Graph (Fin 4) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w :=
    match e with
    | 0 => (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)
    | 1 => (u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 0)
    | 2 => (u = 0 ∧ w = 3) ∨ (u = 3 ∧ w = 0)
    | 3 => u = 1 ∧ w = 1
    | 4 => u = 2 ∧ w = 2
    | 5 => u = 3 ∧ w = 3
  isLink_symm e _ := ⟨fun u w h ↦ by fin_cases e <;> simp only at h ⊢ <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by fin_cases e <;> simp only at h₁ h₂ <;> omega
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    fin_cases e
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 3, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 1, rfl, rfl⟩
    · exact ⟨2, 2, rfl, rfl⟩
    · exact ⟨3, 3, rfl, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private instance (e : Fin 6) (u w : Fin 4) : Decidable (clawWithLoops.IsLink e u w) :=
  match e with
  | 0 => decidable_of_iff ((u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 0)) Iff.rfl
  | 1 => decidable_of_iff ((u = 0 ∧ w = 2) ∨ (u = 2 ∧ w = 0)) Iff.rfl
  | 2 => decidable_of_iff ((u = 0 ∧ w = 3) ∨ (u = 3 ∧ w = 0)) Iff.rfl
  | 3 => decidable_of_iff (u = 1 ∧ w = 1) Iff.rfl
  | 4 => decidable_of_iff (u = 2 ∧ w = 2) Iff.rfl
  | 5 => decidable_of_iff (u = 3 ∧ w = 3) Iff.rfl

/-- Sharpness witness for Petersen's theorem: there exists a finite `3`-regular multigraph (`4`
vertices, `6` edges) that admits **no** `2`-factor at all. -/
theorem exists_three_regular_not_exists_isKFactor_two :
    ∃ G : Graph (Fin 4) (Fin 6),
      V(G) = Set.univ ∧ E(G) = Set.univ ∧
        (∀ v : V(G), G.degree v.val = 3) ∧ ¬ ∃ F : Graph (Fin 4) (Fin 6), G.IsKFactor 2 F := by
  refine ⟨clawWithLoops, rfl, rfl, ?_, ?_⟩
  · rintro ⟨v, hv⟩; dsimp only; clear hv
    rw [degree_eq_card_filter clawWithLoops v]; revert v; decide
  · rintro ⟨F, hF⟩
    have hno : ∀ T : Finset (Fin 6), ¬ ∀ v : Fin 4,
        (Finset.univ.filter fun e : Fin 6 ↦ e ∈ T ∧ ∃ w, clawWithLoops.IsLink e v w).card +
          (Finset.univ.filter fun e : Fin 6 ↦ e ∈ T ∧ clawWithLoops.IsLink e v v).card = 2 := by
      decide
    classical
    obtain ⟨hFG, hdegF⟩ := isKFactor_iff_degree.mp hF
    let S : Finset (Fin 6) := Finset.univ.filter (· ∈ E(F))
    have hSF : clawWithLoops.restrict (S : Set (Fin 6)) = F := by
      have hcoe : (S : Set (Fin 6)) = E(F) := by ext e; simp [S]
      rw [hcoe, eq_restrict_edgeSet_of_isSpanningSubgraph hFG]
    let dec : ∀ e u w, Decidable ((clawWithLoops.restrict (S : Set (Fin 6))).IsLink e u w) :=
      fun e u w ↦ decidable_of_iff (e ∈ S ∧ clawWithLoops.IsLink e u w) (by simp [restrict_isLink])
    refine hno S fun v ↦ ?_
    have hv := hdegF ⟨v, Set.mem_univ v⟩
    rw [← hSF] at hv
    dsimp only at hv
    rw [@degree_eq_card_filter _ _ _ dec v] at hv
    simpa only [restrict_isLink, Finset.mem_coe, exists_and_left] using hv

end Witnesses

end Graph

/-! ### Bridge to `SimpleGraph.IsGFFactor` and `SimpleGraph.HasGFFactor` -/

namespace SimpleGraph

variable {V : Type*}

private theorem eDegree_ofSimpleGraph_of_le (H : SimpleGraph V) [H.LocallyFinite]
    {F : SimpleGraph V} (hFH : F ≤ H) (v : V) :
    (Graph.ofSimpleGraph F).eDegree v = ((F.neighborSet v).ncard : ℕ∞) := by
  classical
  have hfin : (F.neighborSet v).Finite :=
    (Set.toFinite (H.neighborSet v)).subset (neighborSet_mono hFH v)
  rw [Graph.eDegree_eq_encard_incidenceSet, Graph.incidenceSet_ofSimpleGraph,
    Set.encard_congr (F.incidenceSetEquivNeighborSet v), ← hfin.cast_ncard_eq]

private theorem ofSimpleGraph_isSpanningSubgraph_iff {F H : SimpleGraph V} :
    Graph.ofSimpleGraph F ≤s Graph.ofSimpleGraph H ↔ F ≤ H := by
  constructor
  · intro h u w huw
    exact (Graph.ofSimpleGraph_adj_iff u w).mp
      (((Graph.ofSimpleGraph_adj_iff u w).mpr huw).mono h.le)
  · intro h
    refine ⟨⟨Subset.rfl, fun e x y he ↦ ?_⟩, rfl⟩
    rw [Graph.ofSimpleGraph_isLink] at he ⊢
    exact ⟨he.1, SimpleGraph.edgeSet_mono h he.2⟩

/-- For a locally finite simple graph `H`, a simple graph `F` is a `(g, f)`-factor of `H` if and
only if `Graph.ofSimpleGraph F` is a multigraph `(g, f)`-factor of `Graph.ofSimpleGraph H`. -/
theorem isGFFactor_iff_ofSimpleGraph_of_locallyFinite (H : SimpleGraph V) [H.LocallyFinite]
    (g f : V → ℕ) (F : SimpleGraph V) :
    F.IsGFFactor g f H ↔
      (Graph.ofSimpleGraph H).IsGFFactor (fun v ↦ g v.val) (fun v ↦ f v.val)
        (Graph.ofSimpleGraph F) := by
  rw [SimpleGraph.isGFFactor_iff, Graph.isGFFactor_iff, ofSimpleGraph_isSpanningSubgraph_iff]
  refine and_congr_right fun hFH ↦ ?_
  constructor
  · intro h v
    rw [eDegree_ofSimpleGraph_of_le H hFH v.val, Nat.cast_le, Nat.cast_le]
    exact h v.val
  · intro h v
    have hv := h ⟨v, Set.mem_univ v⟩
    rwa [eDegree_ofSimpleGraph_of_le H hFH v, Nat.cast_le, Nat.cast_le] at hv

/-- On a finite vertex type `V`, a simple graph `F` is a `(g, f)`-factor of `H` if and only if
`Graph.ofSimpleGraph F` is a multigraph `(g, f)`-factor of `Graph.ofSimpleGraph H`. -/
theorem isGFFactor_iff_ofSimpleGraph [Finite V] (H : SimpleGraph V) (g f : V → ℕ)
    (F : SimpleGraph V) :
    F.IsGFFactor g f H ↔
      (Graph.ofSimpleGraph H).IsGFFactor (fun v ↦ g v.val) (fun v ↦ f v.val)
        (Graph.ofSimpleGraph F) := by
  classical
  have : H.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  exact H.isGFFactor_iff_ofSimpleGraph_of_locallyFinite g f F

/-- For a locally finite simple graph `H`, `H.HasGFFactor g f` holds if and only if
`Graph.ofSimpleGraph H` has a multigraph `(g, f)`-factor. -/
theorem hasGFFactor_iff_ofSimpleGraph_of_locallyFinite (H : SimpleGraph V) [H.LocallyFinite]
    (g f : V → ℕ) :
    H.HasGFFactor g f ↔
        (Graph.ofSimpleGraph H).HasGFFactor (fun v ↦ g v.val) (fun v ↦ f v.val) := by
  rw [SimpleGraph.hasGFFactor_iff, Graph.hasGFFactor_iff]
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨Graph.ofSimpleGraph F,
      (H.isGFFactor_iff_ofSimpleGraph_of_locallyFinite g f F).mp hF⟩
  · rintro ⟨F', hF'⟩
    let D : Set (Sym2 V) := E(Graph.ofSimpleGraph H) \ E(F')
    have hF'_eq : F' = Graph.ofSimpleGraph (H.deleteEdges D) := by
      have hspan := hF'.isSpanningSubgraph
      have hrest : (Graph.ofSimpleGraph H).restrict E(F') = F' :=
        (Graph.Compatible.of_le_le Graph.restrict_le hspan.le).ext hspan.vertexSet_eq.symm
          (by rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr hspan.le.edgeSet_mono])
      rw [← hrest, Graph.restrict_eq_deleteEdges, Graph.ofSimpleGraph_deleteEdges]
    rw [hF'_eq] at hF'
    exact ⟨H.deleteEdges D,
      (H.isGFFactor_iff_ofSimpleGraph_of_locallyFinite g f (H.deleteEdges D)).mpr hF'⟩

/-- On a finite vertex type `V`, `H.HasGFFactor g f` holds if and only if `Graph.ofSimpleGraph H`
has a multigraph `(g, f)`-factor. -/
theorem hasGFFactor_iff_ofSimpleGraph [Finite V] (H : SimpleGraph V) (g f : V → ℕ) :
    H.HasGFFactor g f ↔
        (Graph.ofSimpleGraph H).HasGFFactor (fun v ↦ g v.val) (fun v ↦ f v.val) := by
  classical
  have : H.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  exact H.hasGFFactor_iff_ofSimpleGraph_of_locallyFinite g f

end SimpleGraph
