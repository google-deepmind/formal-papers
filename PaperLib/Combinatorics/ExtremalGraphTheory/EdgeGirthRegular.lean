/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Edge-Girth-Regular Graphs

This module develops the theory of **edge-girth-regular graphs** `egr(v, k, g, λ)`: finite
`k`-regular simple graphs of order `v` and extended girth `g` in which every edge belongs to the
exact same number `λ` of unoriented simple `g`-cycles (`SimpleGraph.SimpleCycle`).

## Main declarations

* `SimpleGraph.edgeCyclesOfLength`, `SimpleGraph.edgeCycleCountOfLength`,
  `SimpleGraph.IsEdgeGirthRegular`: unoriented simple `g`-cycles containing an unordered pair `e`,
  their cardinality `edgeCycleCountOfLength`, and the `(v, k, g, λ)` edge-girth-regularity
  predicate, with `_def`, `@[simp, grind =]`, `SimpleGraph.Iso.edgeCycleCountOfLength_eq`,
  `SimpleGraph.Iso.isEdgeGirthRegular_iff`, `SimpleGraph.IsEdgeGirthRegular.three_le_girth`, and
  `SimpleGraph.IsEdgeGirthRegular.two_le_degree`.
* `SimpleGraph.edgeCycleCountOfLength_three_eq_card_commonNeighbors`,
  `SimpleGraph.IsEdgeGirthRegular.boxProd`: in any finite simple graph, the `3`-cycle count through
  an edge equals the number of common neighbors of its endpoints; consequently, the Cartesian box
  product `G₁ □ G₂` of `egr(v₁, k₁, 3, λ)` and `egr(v₂, k₂, 3, λ)` graphs is
  `egr(v₁ * v₂, k₁ + k₂, 3, λ)`.
* Concrete witnesses: `SimpleGraph.isEdgeGirthRegular_completeGraph_fin_four`,
  `SimpleGraph.isEdgeGirthRegular_completeEquipartiteGraph_three_two`,
  `SimpleGraph.isEdgeGirthRegular_turanGraph_six_three`,
  `SimpleGraph.not_isEdgeGirthRegular_bot`, and
  `SimpleGraph.not_isEdgeGirthRegular_starGraph_fin_three`.

## References

* R. Jajcay, G. Kiss, and Š. Miklavič, *Edge-girth-regular graphs*,
  European J. Combin. **72** (2018), 70–82.
* Robert Jajcay, Jorik Jooken, István Porupsánszki, *On vertex-girth-regular graphs:
  (Non-)existence, bounds and enumeration*, arXiv:2408.14557 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Edge Cycle Counts and Edge-Girth-Regularity -/

section Definitions

variable {V : Type*} [Fintype V]

/-- The finite set of unoriented simple `g`-cycles of `G` containing the unordered vertex pair
`e`. -/
noncomputable def edgeCyclesOfLength (G : SimpleGraph V) (g : ℕ) (e : Sym2 V) :
    Finset (SimpleCycle G) := by
  classical exact G.allSimpleCycles.filter fun γ ↦ γ.length = g ∧ e ∈ γ.edges

@[simp, grind =]
lemma mem_edgeCyclesOfLength (G : SimpleGraph V) (g : ℕ) (e : Sym2 V) (γ : SimpleCycle G) :
    γ ∈ G.edgeCyclesOfLength g e ↔ γ.length = g ∧ e ∈ γ.edges := by
  classical simp [edgeCyclesOfLength]

/-- Definitional expansion of `SimpleGraph.edgeCyclesOfLength`. -/
lemma edgeCyclesOfLength_def (G : SimpleGraph V) (g : ℕ) (e : Sym2 V)
    [DecidablePred fun γ : SimpleCycle G ↦ γ.length = g ∧ e ∈ γ.edges] :
    G.edgeCyclesOfLength g e = G.allSimpleCycles.filter fun γ ↦ γ.length = g ∧ e ∈ γ.edges := by
  ext γ; simp

/-- No edge belongs to any simple cycle of length strictly less than `3`. -/
lemma edgeCyclesOfLength_eq_empty_of_lt_three (G : SimpleGraph V) {g : ℕ} (hg : g < 3)
    (e : Sym2 V) : G.edgeCyclesOfLength g e = ∅ := by
  ext γ; simp only [mem_edgeCyclesOfLength, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, _⟩; have h3 := γ.three_le_length; omega

/-- An unordered pair outside `G.edgeSet` belongs to no simple cycles of `G`. -/
lemma edgeCyclesOfLength_eq_empty_of_notMem_edgeSet {G : SimpleGraph V} {g : ℕ} {e : Sym2 V}
    (he : e ∉ G.edgeSet) : G.edgeCyclesOfLength g e = ∅ := by
  ext γ; simp only [mem_edgeCyclesOfLength, Finset.notMem_empty, iff_false]
  rintro ⟨_, hmem⟩; exact he (γ.edges_subset_edgeSet hmem)

@[simp, grind =]
lemma edgeCyclesOfLength_bot (g : ℕ) (e : Sym2 V) :
    (⊥ : SimpleGraph V).edgeCyclesOfLength g e = ∅ :=
  edgeCyclesOfLength_eq_empty_of_notMem_edgeSet (by simp)

@[simp, grind =]
lemma edgeCyclesOfLength_diag (G : SimpleGraph V) (g : ℕ) (v : V) :
    G.edgeCyclesOfLength g s(v, v) = ∅ :=
  edgeCyclesOfLength_eq_empty_of_notMem_edgeSet (by simp)

/-- The number of unoriented simple `g`-cycles of `G` containing the unordered pair `e`. -/
noncomputable def edgeCycleCountOfLength (G : SimpleGraph V) (g : ℕ) (e : Sym2 V) : ℕ :=
  (G.edgeCyclesOfLength g e).card

/-- Definitional expansion of `SimpleGraph.edgeCycleCountOfLength`. -/
lemma edgeCycleCountOfLength_def (G : SimpleGraph V) (g : ℕ) (e : Sym2 V) :
    G.edgeCycleCountOfLength g e = (G.edgeCyclesOfLength g e).card := by
  rw [edgeCycleCountOfLength]

lemma edgeCycleCountOfLength_eq_zero_of_lt_three (G : SimpleGraph V) {g : ℕ} (hg : g < 3)
    (e : Sym2 V) :
    G.edgeCycleCountOfLength g e = 0 := by
  rw [edgeCycleCountOfLength_def, edgeCyclesOfLength_eq_empty_of_lt_three G hg e, Finset.card_empty]

lemma edgeCycleCountOfLength_eq_zero_of_notMem_edgeSet {G : SimpleGraph V} {g : ℕ} {e : Sym2 V}
    (he : e ∉ G.edgeSet) : G.edgeCycleCountOfLength g e = 0 := by
  rw [edgeCycleCountOfLength_def, edgeCyclesOfLength_eq_empty_of_notMem_edgeSet he,
    Finset.card_empty]

lemma edgeCycleCountOfLength_eq_zero_of_lt_egirth {G : SimpleGraph V} {g : ℕ}
    (hg : (g : ℕ∞) < G.egirth) (e : Sym2 V) : G.edgeCycleCountOfLength g e = 0 := by
  rw [edgeCycleCountOfLength_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro γ hγ; rw [mem_edgeCyclesOfLength] at hγ
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hγ
  exact not_lt_of_ge (hγ.1 ▸ hc.egirth_le_length) hg

@[simp, grind =] lemma edgeCycleCountOfLength_bot (g : ℕ) (e : Sym2 V) :
    (⊥ : SimpleGraph V).edgeCycleCountOfLength g e = 0 := by simp [edgeCycleCountOfLength_def]

@[simp, grind =] lemma edgeCycleCountOfLength_diag (G : SimpleGraph V) (g : ℕ) (v : V) :
    G.edgeCycleCountOfLength g s(v, v) = 0 := by simp [edgeCycleCountOfLength_def]

omit [Fintype V] in
private lemma isSimpleCycleEdgeSet_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {s : Finset (Sym2 V)} (hs : G.IsSimpleCycleEdgeSet s) :
    H.IsSimpleCycleEdgeSet (s.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩) := by
  obtain ⟨u, c, hc, hmem⟩ := hs
  refine ⟨φ u, c.map φ.toHom, hc.map φ.injective, fun x ↦ ?_⟩
  rw [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ ⟨y, (hmem y).mp hy, heq⟩,
    fun ⟨y, hy, heq⟩ ↦ ⟨y, (hmem y).mpr hy, heq⟩⟩

/-- Graph isomorphisms preserve the number of `g`-cycles containing an edge. -/
theorem Iso.edgeCycleCountOfLength_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W}
    (φ : G ≃g H) (g : ℕ) (e : Sym2 V) :
    H.edgeCycleCountOfLength g (e.map φ) = G.edgeCycleCountOfLength g e := by
  classical
  let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩
  let gEmb : Sym2 W ↪ Sym2 V := ⟨Sym2.map φ.symm, Sym2.map.injective φ.symm.injective⟩
  have hfg : ∀ s : Finset (Sym2 V), (s.map f).map gEmb = s := fun s ↦ by
    ext x; simp only [Finset.mem_map, f, gEmb, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ ↦ ?_,
      fun hx ↦ ⟨Sym2.map φ x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩
    have hzx : Sym2.map φ.symm (Sym2.map φ z) = z := by simp [Sym2.map_map]
    rwa [← heq, hzx]
  let mapCyc : SimpleCycle G → SimpleCycle H :=
    fun γ ↦ ⟨γ.edges.map f, isSimpleCycleEdgeSet_map_iso φ γ.isSimpleCycleEdgeSet⟩
  rw [edgeCycleCountOfLength_def, edgeCycleCountOfLength_def, eq_comm]
  refine Finset.card_bij (fun γ _ ↦ mapCyc γ) ?_ ?_ ?_
  · intro γ hγ; rw [mem_edgeCyclesOfLength] at hγ ⊢
    exact ⟨by rw [SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def, hγ.1],
      Finset.mem_map.mpr ⟨e, hγ.2, rfl⟩⟩
  · intro γ₁ _ γ₂ _ heq; apply SimpleCycle.ext
    have h1 := congrArg (Finset.map gEmb) (congrArg SimpleCycle.edges heq)
    simpa [mapCyc, hfg] using h1
  · intro γ' hγ'; rw [mem_edgeCyclesOfLength] at hγ'
    let γ : SimpleCycle G :=
      ⟨γ'.edges.map gEmb, isSimpleCycleEdgeSet_map_iso φ.symm γ'.isSimpleCycleEdgeSet⟩
    refine ⟨γ, ?_, ?_⟩
    · rw [mem_edgeCyclesOfLength, SimpleCycle.length_mk, Finset.card_map, ← SimpleCycle.length_def]
      exact ⟨hγ'.1, Finset.mem_map.mpr ⟨e.map φ, hγ'.2, by simp [gEmb, Sym2.map_map]⟩⟩
    · apply SimpleCycle.ext; ext x
      simp only [mapCyc, γ, SimpleCycle.edges_mk, Finset.mem_map, f, gEmb,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, heq⟩ ↦ ?_,
        fun hx ↦ ⟨Sym2.map φ.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩
      have hzx : Sym2.map φ (Sym2.map φ.symm z) = z := by simp [Sym2.map_map]
      rwa [← heq, hzx]

private lemma isRegularOfDegree_congr {W : Type*} {G : SimpleGraph W}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @IsRegularOfDegree W G l₁ d ↔ @IsRegularOfDegree W G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _; subst hl; rfl

/-- A finite simple graph `G` is **edge-girth-regular** with parameters `(v, k, g, l)`
(`egr(v, k, g, l)`) if it has `v` vertices, is `k`-regular, has extended girth `g`, and every edge
of `G` lies on exactly `l` unoriented simple cycles of length `g`. -/
def IsEdgeGirthRegular (G : SimpleGraph V) (v k g l : ℕ) : Prop := by
  classical
  exact Fintype.card V = v ∧ G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧
    ∀ e ∈ G.edgeSet, G.edgeCycleCountOfLength g e = l

/-- Definitional expansion of `SimpleGraph.IsEdgeGirthRegular`. -/
theorem isEdgeGirthRegular_def (G : SimpleGraph V) [G.LocallyFinite] (v k g l : ℕ) :
    G.IsEdgeGirthRegular v k g l =
      (Fintype.card V = v ∧ G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧
        ∀ e ∈ G.edgeSet, G.edgeCycleCountOfLength g e = l) := by
  classical
  exact propext <| and_congr_right fun _ ↦
    and_congr_left fun _ ↦ isRegularOfDegree_congr _ inferInstance k

/-- Characterization of `SimpleGraph.IsEdgeGirthRegular`. -/
@[simp, grind =]
theorem isEdgeGirthRegular_iff (G : SimpleGraph V) [G.LocallyFinite] (v k g l : ℕ) :
    G.IsEdgeGirthRegular v k g l ↔
      Fintype.card V = v ∧ G.IsRegularOfDegree k ∧ G.egirth = (g : ℕ∞) ∧
        ∀ e ∈ G.edgeSet, G.edgeCycleCountOfLength g e = l := by
  rw [isEdgeGirthRegular_def]

section Projections

variable {G : SimpleGraph V} {v k g l : ℕ}

/-- Vertex count projection from `SimpleGraph.IsEdgeGirthRegular`. -/
theorem IsEdgeGirthRegular.card_eq (h : G.IsEdgeGirthRegular v k g l) : Fintype.card V = v := by
  classical exact (isEdgeGirthRegular_iff G v k g l).mp h |>.1

/-- Regularity projection from `SimpleGraph.IsEdgeGirthRegular`. -/
theorem IsEdgeGirthRegular.isRegularOfDegree [G.LocallyFinite]
    (h : G.IsEdgeGirthRegular v k g l) : G.IsRegularOfDegree k :=
  (isEdgeGirthRegular_iff G v k g l).mp h |>.2.1

/-- Degree projection from `SimpleGraph.IsEdgeGirthRegular`. -/
theorem IsEdgeGirthRegular.degree_eq [G.LocallyFinite]
    (h : G.IsEdgeGirthRegular v k g l) (x : V) : G.degree x = k :=
  h.isRegularOfDegree x

/-- Extended girth projection from `SimpleGraph.IsEdgeGirthRegular`. -/
theorem IsEdgeGirthRegular.egirth_eq (h : G.IsEdgeGirthRegular v k g l) : G.egirth = (g : ℕ∞) := by
  classical exact (isEdgeGirthRegular_iff G v k g l).mp h |>.2.2.1

/-- Edge `g`-cycle count projection from `SimpleGraph.IsEdgeGirthRegular`. -/
theorem IsEdgeGirthRegular.edgeCycleCountOfLength_eq (h : G.IsEdgeGirthRegular v k g l)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : G.edgeCycleCountOfLength g e = l := by
  classical exact ((isEdgeGirthRegular_iff G v k g l).mp h).2.2.2 e he

/-- Every edge-girth-regular graph has girth at least `3`. -/
theorem IsEdgeGirthRegular.three_le_girth (h : G.IsEdgeGirthRegular v k g l) : 3 ≤ g :=
  ENat.natCast_le_natCast.mp (h.egirth_eq ▸ three_le_egirth)

/-- Every edge-girth-regular graph has degree at least `2` (since its girth is finite, so it
contains a simple cycle). -/
theorem IsEdgeGirthRegular.two_le_degree (h : G.IsEdgeGirthRegular v k g l) : 2 ≤ k := by
  classical
  have hna : ¬ G.IsAcyclic := egirth_eq_top.not.mp (h.egirth_eq ▸ ENat.natCast_ne_top g)
  obtain ⟨u, c, hc, _⟩ := exists_egirth_eq_length.mpr hna
  let γ := SimpleCycle.ofWalk c hc
  have hinc : ∃ e ∈ γ.edges, u ∈ e := by
    cases hceq : c with
    | nil => exact (hc.ne_nil hceq).elim
    | @cons _ w _ _ _ =>
      refine ⟨s(u, w), ?_, Sym2.mem_mk_left u w⟩
      rw [SimpleCycle.mem_edges_ofWalk_iff, hceq, Walk.edges_cons]; exact List.mem_cons_self
  have hsub : γ.edges.filter (fun e ↦ u ∈ e) ⊆ G.incidenceFinset u := fun e he ↦ by
    rw [Finset.mem_filter] at he; rw [mem_incidenceFinset]
    exact ⟨γ.edges_subset_edgeSet he.1, he.2⟩
  have hle : 2 ≤ (G.incidenceFinset u).card :=
    (γ.card_edges_incident_of_mem hinc) ▸ Finset.card_le_card hsub
  rwa [card_incidenceFinset_eq_degree, h.degree_eq u] at hle

/-- Every edge-girth-regular graph has a nonempty vertex set. -/
theorem IsEdgeGirthRegular.nonempty (h : G.IsEdgeGirthRegular v k g l) : Nonempty V := by
  obtain ⟨u, _⟩ := exists_egirth_eq_length.mpr
    (egirth_eq_top.not.mp (h.egirth_eq ▸ ENat.natCast_ne_top g))
  exact ⟨u⟩

end Projections

private lemma iso_isEdgeGirthRegular_mp {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {v k g l : ℕ} (h : G.IsEdgeGirthRegular v k g l) :
    H.IsEdgeGirthRegular v k g l := by
  classical
  refine (isEdgeGirthRegular_iff H v k g l).mpr ⟨?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_congr φ.toEquiv).symm.trans h.card_eq
  · intro y; obtain ⟨x, rfl⟩ := φ.surjective y; rw [φ.degree_eq x, h.degree_eq x]
  · exact φ.egirth_eq.symm.trans h.egirth_eq
  · intro e' he'
    have he : e'.map φ.symm ∈ G.edgeSet := φ.symm.map_mem_edgeSet_iff.mpr he'
    have hmap : (e'.map φ.symm).map φ = e' := by simp [Sym2.map_map]
    rw [← hmap, φ.edgeCycleCountOfLength_eq g (e'.map φ.symm), h.edgeCycleCountOfLength_eq he]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsEdgeGirthRegular`. -/
theorem Iso.isEdgeGirthRegular_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (v k g l : ℕ) :
    G.IsEdgeGirthRegular v k g l ↔ H.IsEdgeGirthRegular v k g l :=
  ⟨iso_isEdgeGirthRegular_mp φ, iso_isEdgeGirthRegular_mp φ.symm⟩

end Definitions

/-! ### 2. Triangle Counts and Box Products at Girth 3 -/

section BoxProduct

private def triWalk {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hz : z ∈ G.commonNeighbors x y) : G.Walk x x :=
  Walk.cons hxy (Walk.cons hz.2 (Walk.cons hz.1.symm Walk.nil))

private lemma edges_triWalk {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hz : z ∈ G.commonNeighbors x y) :
    (triWalk hxy hz).edges = [s(x, y), s(y, z), s(z, x)] := rfl

private lemma isCycle_triWalk {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hz : z ∈ G.commonNeighbors x y) :
    (triWalk hxy hz).IsCycle := by
  have hxz : x ≠ z := hz.1.ne
  have hyz : y ≠ z := hz.2.ne
  have hne : x ≠ y := hxy.ne
  refine
    { edges_nodup := by
        rw [edges_triWalk]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          Sym2.eq_iff, not_or, not_and]
        exact ⟨⟨⟨fun h _ ↦ hne h, fun h _ ↦ hxz h⟩, ⟨fun h _ ↦ hxz h, fun _ h ↦ hyz h⟩⟩,
          ⟨⟨fun h _ ↦ hyz h, fun h _ ↦ hne.symm h⟩, not_false, trivial⟩⟩
      ne_nil := by simp [triWalk]
      support_nodup := by
        have hs : (triWalk hxy hz).support = [x, y, z, x] := rfl
        rw [hs]; simp [hyz, hxz.symm, hne.symm] }

/-- In any finite simple graph, the number of simple `3`-cycles containing an edge `s(x, y)`
equals the number of common neighbors of `x` and `y`. -/
theorem edgeCycleCountOfLength_three_eq_card_commonNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    G.edgeCycleCountOfLength 3 s(x, y) = Fintype.card (G.commonNeighbors x y) := by
  classical
  let cnFin : Finset V := Finset.univ.filter fun z ↦ z ∈ G.commonNeighbors x y
  have hcnCard : cnFin.card = Fintype.card (G.commonNeighbors x y) := by
    rw [← Set.toFinset_card]; congr 1; ext z; simp [cnFin]
  rw [edgeCycleCountOfLength_def, ← hcnCard, eq_comm]
  refine Finset.card_bij
    (fun z hz ↦ SimpleCycle.ofWalk (triWalk hxy (Finset.mem_filter.mp hz).2)
      (isCycle_triWalk hxy (Finset.mem_filter.mp hz).2))
    ?_ ?_ ?_
  · intro z _; rw [mem_edgeCyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff, edges_triWalk]
    exact ⟨rfl, List.mem_cons_self⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hmem₁ := (Finset.mem_filter.mp hz₁).2
    have hed := congrArg (fun γ : SimpleCycle G ↦ s(x, z₁) ∈ γ.edges) heq
    simp only [SimpleCycle.mem_edges_ofWalk_iff, edges_triWalk, List.mem_cons, List.not_mem_nil,
      or_false] at hed
    rcases hed.mp (Or.inr (Or.inr (by simp [Sym2.eq_swap]))) with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨_, hzy⟩ | ⟨hxy', _⟩
      · exact (hmem₁.2.ne hzy.symm).elim
      · exact (hxy.ne hxy').elim
    · rcases Sym2.eq_iff.mp h2 with ⟨hxy', _⟩ | ⟨_, hzy⟩
      · exact (hxy.ne hxy').elim
      · exact (hmem₁.2.ne hzy.symm).elim
    · rcases Sym2.eq_iff.mp h3 with ⟨_, hzx⟩ | ⟨_, hzz⟩
      · exact (hmem₁.1.ne hzx.symm).elim
      · exact hzz
  · intro γ hγ; rw [mem_edgeCyclesOfLength] at hγ
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk, SimpleCycle.mem_edges_ofWalk_iff] at hγ
    have hx_supp : x ∈ c.support := c.fst_mem_support_of_mem_edges hγ.2
    generalize hc'_def : c.rotate x hx_supp = c'
    have hc' : c'.IsCycle := hc'_def ▸ hc.rotate hx_supp
    have hlen' : c'.length = 3 := by simpa [← hc'_def] using hγ.1
    have hmem' : s(x, y) ∈ c'.edges :=
      hc'_def ▸ (c.rotate_edges x hx_supp).mem_iff.mpr hγ.2
    have hc_eq : SimpleCycle.ofWalk c' hc' = SimpleCycle.ofWalk c hc := by
      subst hc'_def; exact SimpleCycle.ofWalk_rotate c hc hx_supp
    rcases c' with _ | ⟨h₁, w₁⟩; · simp at hlen'
    rcases w₁ with _ | ⟨h₂, w₂⟩; · simp at hlen'
    rcases w₂ with _ | ⟨h₃, w₃⟩; · simp at hlen'
    rcases w₃ with _ | ⟨_, _⟩
    · rename_i a b
      have hx_ne_a : x ≠ a := h₁.ne
      have hx_ne_b : x ≠ b := h₃.ne.symm
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem'
      rcases hmem' with h_xa | h_ab | h_bx
      · have hya : y = a := (Sym2.eq_iff.mp h_xa).elim (fun ⟨_, h⟩ ↦ h)
          fun ⟨h, _⟩ ↦ (hx_ne_a h).elim
        subst hya
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨h₃.symm, h₂⟩⟩, ?_⟩
        rw [← hc_eq]; apply SimpleCycle.ext; ext e
        simp only [SimpleCycle.mem_edges_ofWalk_iff, edges_triWalk, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      · have hxm : x ∈ s(a, b) := h_ab ▸ Sym2.mem_mk_left x y
        rcases Sym2.mem_iff.mp hxm with rfl | rfl <;> contradiction
      · have hyb : y = b := (Sym2.eq_iff.mp h_bx).elim (fun ⟨h, _⟩ ↦ (hx_ne_b h).elim)
          fun ⟨_, h⟩ ↦ h
        subst hyb
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨h₁, h₂.symm⟩⟩, ?_⟩
        rw [← hc_eq]; apply SimpleCycle.ext; ext e
        simp only [SimpleCycle.mem_edges_ofWalk_iff, edges_triWalk, Walk.edges_cons,
          Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
        simp only [Sym2.eq_swap (a := y) (b := a), Sym2.eq_swap (a := x) (b := y),
          Sym2.eq_swap (a := x) (b := a)]
        tauto
    · simp at hlen'

private def equiv_commonNeighbors_boxProd_left {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {a₁ a₂ : V₁} (b : V₂) (hadj : G₁.Adj a₁ a₂) :
    ((G₁ □ G₂).commonNeighbors (a₁, b) (a₂, b)) ≃ (G₁.commonNeighbors a₁ a₂) where
  toFun z := by
    refine ⟨z.val.1, ?_, ?_⟩
    · rcases boxProd_adj.mp z.property.1 with ⟨h1, _⟩ | ⟨h2, ha1⟩
      · exact h1
      · rcases boxProd_adj.mp z.property.2 with ⟨_, hb2⟩ | ⟨_, ha2⟩
        · exact (G₂.ne_of_adj h2 hb2).elim
        · exact (hadj.ne (ha1.trans ha2.symm)).elim
    · rcases boxProd_adj.mp z.property.2 with ⟨h1, _⟩ | ⟨h2, ha2⟩
      · exact h1
      · rcases boxProd_adj.mp z.property.1 with ⟨_, hb1⟩ | ⟨_, ha1⟩
        · exact (G₂.ne_of_adj h2 hb1).elim
        · exact (hadj.ne (ha1.trans ha2.symm)).elim
  invFun c := ⟨(c.val, b), boxProd_adj.mpr (.inl ⟨c.property.1, rfl⟩),
    boxProd_adj.mpr (.inl ⟨c.property.2, rfl⟩)⟩
  left_inv z := by
    rcases z with ⟨⟨c, d⟩, hz1, hz2⟩
    apply Subtype.ext; dsimp; refine Prod.ext rfl ?_
    rcases boxProd_adj.mp hz1 with ⟨_, hbd⟩ | ⟨hd, hca1⟩
    · exact hbd
    · rcases boxProd_adj.mp hz2 with ⟨_, hbd⟩ | ⟨_, hca2⟩
      · exact (G₂.ne_of_adj hd hbd).elim
      · exact (hadj.ne (hca1.trans hca2.symm)).elim
  right_inv _ := rfl

private def equiv_commonNeighbors_boxProd_right {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (a : V₁) {b₁ b₂ : V₂} (hadj : G₂.Adj b₁ b₂) :
    ((G₁ □ G₂).commonNeighbors (a, b₁) (a, b₂)) ≃ (G₂.commonNeighbors b₁ b₂) :=
  let hiso : G₁ □ G₂ ≃g G₂ □ G₁ := G₁.boxProdComm G₂
  let e1 : ((G₁ □ G₂).commonNeighbors (a, b₁) (a, b₂)) ≃
      ((G₂ □ G₁).commonNeighbors (hiso (a, b₁)) (hiso (a, b₂))) :=
    { toFun := fun z ↦ ⟨hiso z.val, hiso.map_adj_iff.mpr z.property.1, hiso.map_adj_iff.mpr
        z.property.2⟩
      invFun := fun z ↦
        ⟨hiso.symm z.val, hiso.symm.map_adj_iff.mpr z.property.1, hiso.symm.map_adj_iff.mpr
            z.property.2⟩
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  e1.trans (equiv_commonNeighbors_boxProd_left (G₁ := G₂) (G₂ := G₁) a hadj)

/-- The Cartesian box product of an `egr(v₁, k₁, 3, l)` graph and an `egr(v₂, k₂, 3, l)` graph
is `egr(v₁ * v₂, k₁ + k₂, 3, l)`. -/
theorem IsEdgeGirthRegular.boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {v₁ v₂ k₁ k₂ l : ℕ}
    (h₁ : G₁.IsEdgeGirthRegular v₁ k₁ 3 l) (h₂ : G₂.IsEdgeGirthRegular v₂ k₂ 3 l) :
    (G₁ □ G₂).IsEdgeGirthRegular (v₁ * v₂) (k₁ + k₂) 3 l := by
  classical
  refine (isEdgeGirthRegular_iff (G₁ □ G₂) (v₁ * v₂) (k₁ + k₂) 3 l).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, h₁.card_eq, h₂.card_eq]
  · intro x; rw [degree_boxProd, h₁.degree_eq x.1, h₂.degree_eq x.2]
  · refine le_antisymm ?_ three_le_egirth
    have hna : ¬ G₁.IsAcyclic := egirth_eq_top.not.mp (h₁.egirth_eq ▸ ENat.natCast_ne_top 3)
    obtain ⟨u₁, c, hc, hlen⟩ := exists_egirth_eq_length.mpr hna
    rw [h₁.egirth_eq] at hlen
    have hc3 : c.length = 3 := Nat.cast_injective hlen.symm
    obtain ⟨u₂⟩ := h₂.nonempty
    let f : G₁ ↪g G₁ □ G₂ := G₁.boxProdLeft G₂ u₂
    have hcyc : (c.map f.toHom).IsCycle := hc.map f.injective
    simpa [Walk.length_map, hc3] using hcyc.egirth_le_length
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he; rw [edgeCycleCountOfLength_three_eq_card_commonNeighbors (G₁ □ G₂) he]
    rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
    rcases boxProd_adj.mp he with ⟨hadj, rfl⟩ | ⟨hadj, rfl⟩
    · rw [Fintype.card_congr (equiv_commonNeighbors_boxProd_left b₁ hadj),
        ← edgeCycleCountOfLength_three_eq_card_commonNeighbors G₁ hadj]
      exact h₁.edgeCycleCountOfLength_eq hadj
    · rw [Fintype.card_congr (equiv_commonNeighbors_boxProd_right a₁ hadj),
        ← edgeCycleCountOfLength_three_eq_card_commonNeighbors G₂ hadj]
      exact h₂.edgeCycleCountOfLength_eq hadj

end BoxProduct

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The complete graph `K₄` (`completeGraph (Fin 4)`) is `egr(4, 3, 3, 2)`. -/
theorem isEdgeGirthRegular_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsEdgeGirthRegular 4 3 3 2 := by
  refine (isEdgeGirthRegular_iff (completeGraph (Fin 4)) 4 3 3 2).mpr ⟨by simp, ?_, ?_, ?_⟩
  · simpa using IsRegularOfDegree.top (V := Fin 4)
  · exact egirth_top (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide)
  · intro e he; induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    rw [edgeCycleCountOfLength_three_eq_card_commonNeighbors _ he, card_commonNeighbors_top he.ne]
    simp

/-- The octahedron graph `K_{2,2,2}` (`completeEquipartiteGraph 3 2`) is `egr(6, 4, 3, 2)`. -/
theorem isEdgeGirthRegular_completeEquipartiteGraph_three_two :
    (completeEquipartiteGraph 3 2).IsEdgeGirthRegular 6 4 3 2 := by
  let G := completeEquipartiteGraph 3 2
  refine (isEdgeGirthRegular_iff G 6 4 3 2).mpr ⟨by decide, fun v ↦
    degree_completeEquipartiteGraph v, le_antisymm ?_ three_le_egirth, ?_⟩
  · let c : G.Walk (0, 0) (0, 0) :=
      .cons (by decide : G.Adj (0, 0) (1, 0))
        (.cons (by decide : G.Adj (1, 0) (2, 0)) (.cons (by decide : G.Adj (2, 0) (0, 0)) .nil))
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]; exact ⟨Walk.IsPath.mk' (by decide), by decide⟩
    simpa [c] using hc.egirth_le_length
  · intro e he; induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he; rw [edgeCycleCountOfLength_three_eq_card_commonNeighbors G he]
    have heq : Fintype.card (G.commonNeighbors x y) =
        Fintype.card ({i : Fin 3 // i ≠ x.1 ∧ i ≠ y.1} × Fin 2) :=
      Fintype.card_congr
        { toFun := fun ⟨z, hz1, hz2⟩ ↦ (⟨z.1, (completeEquipartiteGraph_adj.mp hz1).symm,
            (completeEquipartiteGraph_adj.mp hz2).symm⟩, z.2)
          invFun := fun ⟨⟨i, hi1, hi2⟩, j⟩ ↦ ⟨(i, j), hi1.symm, hi2.symm⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hcard1 : Fintype.card {i : Fin 3 // i ≠ x.1 ∧ i ≠ y.1} = 1 := by
      have hne : x.1 ≠ y.1 := he
      generalize x.1 = a at hne ⊢; generalize y.1 = b at hne ⊢
      revert a b hne; decide
    rw [heq, Fintype.card_prod, hcard1, Fintype.card_fin, one_mul]

/-- The Turán graph `T(6, 3)` (`turanGraph 6 3`), isomorphic to the octahedron `K_{2,2,2}`, is
`egr(6, 4, 3, 2)`. -/
theorem isEdgeGirthRegular_turanGraph_six_three :
    (turanGraph 6 3).IsEdgeGirthRegular 6 4 3 2 :=
  ((completeEquipartiteGraph.turanGraph (r := 3) (t := 2)).isEdgeGirthRegular_iff 6 4 3 2).mp
    isEdgeGirthRegular_completeEquipartiteGraph_three_two

/-- Negative non-vacuity witness: the edgeless graph `⊥` is never edge-girth-regular for any
parameters `(v, k, g, l)`. -/
theorem not_isEdgeGirthRegular_bot {V : Type*} [Fintype V] (v k g l : ℕ) :
    ¬ (⊥ : SimpleGraph V).IsEdgeGirthRegular v k g l := fun h ↦
  ENat.natCast_ne_top g (egirth_bot ▸ h.egirth_eq).symm

/-- Negative non-vacuity witness: the `3`-vertex star `starGraph (0 : Fin 3)` is never
edge-girth-regular for any parameters `(v, k, g, l)`. -/
theorem not_isEdgeGirthRegular_starGraph_fin_three (v k g l : ℕ) :
    ¬ (starGraph (0 : Fin 3)).IsEdgeGirthRegular v k g l := fun h ↦ by
  have h0 := h.degree_eq 0; have h1 := h.degree_eq 1
  rw [degree_starGraph_center, Fintype.card_fin] at h0
  rw [degree_starGraph_of_ne_center (by decide)] at h1
  omega

end Witnesses

end SimpleGraph
