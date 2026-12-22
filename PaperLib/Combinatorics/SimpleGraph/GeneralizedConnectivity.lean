module

public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Optimization.Combinatorial.SteinerTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases

/-!
# Generalized Connectivity and Component Connectivity of Simple Graphs

Reusable graph theory for Chartrand--Kapoor--Lesniak--Lick generalized `k`-connectivity
and `r`-component connectivity of simple graphs:

1. **Internally disjoint Steiner tree families**: `SimpleGraph.IsInternallyDisjointSteinerFamily`,
   component/projection APIs, reindexing, graph monotonicity, isomorphism invariance
   (`SimpleGraph.Iso.isInternallyDisjointSteinerFamily_iff`), injectivity, and finite degree /
   edge-count bounds when `2 ≤ S.ncard`.
2. **Local and global generalized connectivity**: `SimpleGraph.localGeneralizedConnectivity` and
   `SimpleGraph.generalizedConnectivity`, attainment and bounding-above lemmas on finite graphs,
   minimum-degree upper bound, connectedness lower bound, and isomorphism invariance.
3. **Component cuts and component connectivity**: `SimpleGraph.IsComponentCut` and
   `SimpleGraph.componentConnectivity`, monotonicity in the threshold `r` and the graph `G`,
   values at `0`, `1`, and on complete graphs, agreement with `vertexConnectivity` for `r = 2` on
   non-complete finite graphs, independent-set bounds, and isomorphism invariance.
4. **Structural theorems**: agreement with classical vertex connectivity for `k = 2`
   (`SimpleGraph.generalizedConnectivity_two_eq_vertexConnectivity`), adjacent-degree upper bound
   (`SimpleGraph.generalizedConnectivity_le_degree_sub_one`), and regular downward monotonicity at
   `r - 1` (`SimpleGraph.generalizedConnectivity_sub_one_eq_of_isRegularOfDegree`).
5. **Non-vacuity and sharpness witnesses**: exact values on `K_3`, `K_4`, and `C_4`.

## Main declarations

- `SimpleGraph.IsInternallyDisjointSteinerFamily`,
  `SimpleGraph.isInternallyDisjointSteinerFamily_def`,
  `SimpleGraph.isInternallyDisjointSteinerFamily_iff`,
  `SimpleGraph.IsInternallyDisjointSteinerFamily.card_le_degree`,
  `SimpleGraph.IsInternallyDisjointSteinerFamily.card_le_ncard_edgeSet`,
  `SimpleGraph.Iso.isSteinerTree_iff`,
  `SimpleGraph.Iso.isInternallyDisjointSteinerFamily_iff`.
- `SimpleGraph.localGeneralizedConnectivity`, `SimpleGraph.localGeneralizedConnectivity_def`,
  `SimpleGraph.le_localGeneralizedConnectivity_iff`,
  `SimpleGraph.localGeneralizedConnectivity_le_degree`,
  `SimpleGraph.Iso.localGeneralizedConnectivity_eq`.
- `SimpleGraph.generalizedConnectivity`, `SimpleGraph.generalizedConnectivity_def`,
  `SimpleGraph.le_generalizedConnectivity_iff`,
  `SimpleGraph.generalizedConnectivity_le_minDegree`,
  `SimpleGraph.Connected.one_le_generalizedConnectivity`,
  `SimpleGraph.Iso.generalizedConnectivity_eq`.
- `SimpleGraph.IsComponentCut`, `SimpleGraph.isComponentCut_def`,
  `SimpleGraph.isComponentCut_iff`, `SimpleGraph.isComponentCut_two_iff_not_preconnected`,
  `SimpleGraph.componentConnectivity`, `SimpleGraph.componentConnectivity_def`,
  `SimpleGraph.componentConnectivity_mono_left`, `SimpleGraph.componentConnectivity_mono`,
  `SimpleGraph.componentConnectivity_top`,
  `SimpleGraph.componentConnectivity_two_eq_vertexConnectivity_of_ne_top`,
  `SimpleGraph.componentConnectivity_le_of_isIndepSet`,
  `SimpleGraph.Iso.componentConnectivity_eq`.
- `SimpleGraph.Walk.IsPath.isTree_toSubgraph`,
  `SimpleGraph.generalizedConnectivity_two_eq_vertexConnectivity`,
  `SimpleGraph.generalizedConnectivity_le_degree_sub_one`,
  `SimpleGraph.generalizedConnectivity_le_minDegree_sub_one`,
  `SimpleGraph.generalizedConnectivity_sub_one_eq_of_isRegularOfDegree`.
- `SimpleGraph.generalizedConnectivity_top_fin_three_two`,
  `SimpleGraph.generalizedConnectivity_top_fin_three_three`,
  `SimpleGraph.generalizedConnectivity_top_fin_four_two`,
  `SimpleGraph.generalizedConnectivity_top_fin_four_four`,
  `SimpleGraph.generalizedConnectivity_top_fin_four_three`,
  `SimpleGraph.generalizedConnectivity_cycleGraph_four_two`,
  `SimpleGraph.generalizedConnectivity_cycleGraph_four_four`,
  `SimpleGraph.generalizedConnectivity_cycleGraph_four_three`,
  `SimpleGraph.componentConnectivity_cycleGraph_four_two`,
  `SimpleGraph.componentConnectivity_cycleGraph_four_three`.

## References

* Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng, *Two kinds of generalized connectivity of dual cubes*,
  arXiv:1803.10414 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Private Helpers -/

section Helpers

private lemma nontrivial_of_two_le_ncard {V : Type*} {S : Set V} (hS : 2 ≤ S.ncard) :
    S.Nontrivial := by
  by_contra h
  rw [Set.not_nontrivial_iff] at h
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp at hS
  · have hle : S.ncard ≤ ({x} : Set V).ncard :=
      Set.ncard_le_ncard (fun _ hy ↦ h hy hx) (Set.finite_singleton x)
    simp at hle
    omega

private lemma exists_subset_ncard_eq_of_subset {V : Type*} [Finite V] {A : Set V} {k : ℕ}
    (hA : A.ncard ≤ k) (hk : k ≤ Nat.card V) : ∃ S : Set V, A ⊆ S ∧ S.ncard = k := by
  classical
  have := Fintype.ofFinite V
  let Af : Finset V := (Set.toFinite A).toFinset
  have hAf : #Af ≤ k := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hA
  have hcompl : k - #Af ≤ #Afᶜ := by
    have := Af.card_add_card_compl
    rw [Fintype.card_eq_nat_card] at this
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨A ∪ (B : Set V), Set.subset_union_left, ?_⟩
  have hdisj : Disjoint Af B := Finset.disjoint_left.2 fun x hxA hxB ↦
    (Finset.mem_compl.1 (hBsub hxB)) hxA
  have hset : A ∪ (B : Set V) = ↑(Af ∪ B) := by ext x; simp [Af]
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hBcard]
  omega

private lemma exists_ncard_eq {V : Type*} [Finite V] {k : ℕ} (hk : k ≤ Nat.card V) :
    ∃ S : Set V, S.ncard = k := by
  obtain ⟨S, -, hS⟩ := exists_subset_ncard_eq_of_subset (A := (∅ : Set V)) (by simp) hk
  exact ⟨S, hS⟩

private lemma exists_boundary_mem_edgeFinset_of_isTree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : G.Subgraph} (hT : T.coe.IsTree) {u w : V}
    (hu : u ∈ T.verts) (hw : w ∈ T.verts) (Q : Set V) (huQ : u ∈ Q) (hwQ : w ∉ Q) :
    ∃ e ∈ T.edgeFinset', ∃ x ∈ e, ∃ y ∈ e, x ∈ Q ∧ y ∉ Q := by
  obtain ⟨p⟩ := hT.connected ⟨u, hu⟩ ⟨w, hw⟩
  obtain ⟨d, -, hfst, hsnd⟩ := p.exists_boundary_dart {z : T.verts | z.val ∈ Q} huQ hwQ
  exact ⟨s(d.fst.val, d.snd.val), Subgraph.mem_edgeFinset'.2 d.adj, d.fst.val,
    Sym2.mem_mk_left _ _, d.snd.val, Sym2.mem_mk_right _ _, hfst, hsnd⟩

private noncomputable def subgraphMapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (T : G.Subgraph) :
    T.coe ≃g (T.map f).coe where
  toFun v := ⟨f v.val, ⟨v.val, v.property, rfl⟩⟩
  invFun w := ⟨Classical.choose w.property, (Classical.choose_spec w.property).1⟩
  left_inv v := Subtype.ext (hf (Classical.choose_spec
      (⟨v.val, v.property, rfl⟩ : f v.val ∈ f '' T.verts)).2)
  right_inv w := Subtype.ext (Classical.choose_spec w.property).2
  map_rel_iff' {u v} := by
    change (T.map f).Adj (f u.val) (f v.val) ↔ T.Adj u.val v.val
    refine ⟨?_, fun huv ↦ ⟨u.val, v.val, huv, rfl, rfl⟩⟩
    rintro ⟨a, b, hab, ha, hb⟩
    rw [← hf ha, ← hf hb]
    exact hab

private lemma isTree_coe_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (T : G.Subgraph) :
    (T.map f).coe.IsTree ↔ T.coe.IsTree :=
  (subgraphMapIso f hf T).isTree_iff.symm

private def isoInduceCompl' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    G.induce Sᶜ ≃g H.induce (e '' S)ᶜ where
  toFun x := ⟨e x.val, fun ⟨_, hu, hux⟩ ↦ x.property (e.injective hux ▸ hu)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ⟨e.symm y.val, h, e.apply_symm_apply y.val⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_adj_iff

private lemma enatCard_connectedComponent_le_enatCard {V : Type*} (G : SimpleGraph V) :
    ENat.card G.ConnectedComponent ≤ ENat.card V := by
  have hsurj : Function.Surjective G.connectedComponentMk := Quot.mk_surjective
  obtain ⟨f, hf⟩ := hsurj.hasRightInverse
  exact ENat.card_le_card_of_injective hf.injective

private lemma ncard_incidenceSet_inter_subgraph_eq_degree {V : Type*} {G : SimpleGraph V}
    {T : G.Subgraph} (z : V) [Fintype (T.neighborSet z)] :
    (T.edgeSet ∩ G.incidenceSet z).ncard = T.degree z := by
  have himg : T.edgeSet ∩ G.incidenceSet z = Set.range (fun w : T.neighborSet z ↦ s(z, w.val)) := by
    refine Set.ext fun e ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    refine ⟨fun ⟨hab, hinc⟩ ↦ ?_, ?_⟩
    · have hzab : z = a ∨ z = b := Sym2.mem_iff.1 hinc.2
      rcases hzab with rfl | rfl
      · exact ⟨⟨b, hab⟩, rfl⟩
      · exact ⟨⟨a, hab.symm⟩, Sym2.eq_swap⟩
    · rintro ⟨⟨w, hzw⟩, heq⟩
      have h : s(z, w) = s(a, b) := heq
      rw [← h]
      exact ⟨hzw, ⟨T.adj_sub hzw, Sym2.mem_mk_left _ _⟩⟩
  have hinj : Function.Injective (fun w : T.neighborSet z ↦ s(z, w.val)) := by
    intro w₁ w₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨hz, _⟩
    · exact Subtype.ext h
    · exact absurd hz w₂.property.ne
  rw [himg, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Subgraph.degree]

end Helpers

/-! ### 1. Internally Disjoint Steiner Tree Families -/

section InternallyDisjointSteinerFamily

variable {V W : Type*}

/-- Graph isomorphisms transfer Steiner trees. -/
theorem Iso.isSteinerTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (T : G.Subgraph) :
    H.IsSteinerTree (e '' S) (T.map e.toHom) ↔ G.IsSteinerTree S T := by
  have hcoe : (e.toHom : V → W) = e := rfl
  rw [SimpleGraph.isSteinerTree_iff, SimpleGraph.isSteinerTree_iff,
    isTree_coe_map_iff e.toHom e.injective, Subgraph.map_verts, hcoe,
    Set.image_subset_image_iff e.injective]

/-- An indexed family `T : ι → G.Subgraph` is an *internally disjoint Steiner tree family* for
terminal set `S : Set V` if each `T i` is a Steiner tree for `S`, and any two distinct members
intersect on exactly `S` in vertices and are edge-disjoint. -/
def IsInternallyDisjointSteinerFamily {ι : Type*} (G : SimpleGraph V) (S : Set V)
    (T : ι → G.Subgraph) : Prop :=
  (∀ i, G.IsSteinerTree S (T i)) ∧
    Pairwise fun i j ↦ (T i).verts ∩ (T j).verts = S ∧ Disjoint (T i).edgeSet (T j).edgeSet

/-- Definitional equality for `SimpleGraph.IsInternallyDisjointSteinerFamily`. -/
lemma isInternallyDisjointSteinerFamily_def {ι : Type*} (G : SimpleGraph V) (S : Set V)
    (T : ι → G.Subgraph) :
    G.IsInternallyDisjointSteinerFamily S T =
      ((∀ i, G.IsSteinerTree S (T i)) ∧
        Pairwise fun i j ↦
          (T i).verts ∩ (T j).verts = S ∧ Disjoint (T i).edgeSet (T j).edgeSet) := rfl

/-- Characterization of `SimpleGraph.IsInternallyDisjointSteinerFamily`. -/
@[simp, grind =]
lemma isInternallyDisjointSteinerFamily_iff {ι : Type*} {G : SimpleGraph V} {S : Set V}
    {T : ι → G.Subgraph} :
    G.IsInternallyDisjointSteinerFamily S T ↔
      (∀ i, G.IsSteinerTree S (T i)) ∧
        Pairwise fun i j ↦
          (T i).verts ∩ (T j).verts = S ∧ Disjoint (T i).edgeSet (T j).edgeSet := Iff.rfl

namespace IsInternallyDisjointSteinerFamily

variable {ι ι' : Type*} {G H : SimpleGraph V} {S : Set V} {T : ι → G.Subgraph}

/-- Every member of an internally disjoint Steiner family is a Steiner tree for `S`. -/
theorem isSteinerTree (h : G.IsInternallyDisjointSteinerFamily S T) (i : ι) :
    G.IsSteinerTree S (T i) := h.1 i

/-- Distinct members of an internally disjoint Steiner family intersect in `S` on vertices. -/
theorem inter_verts_eq (h : G.IsInternallyDisjointSteinerFamily S T) {i j : ι} (hij : i ≠ j) :
    (T i).verts ∩ (T j).verts = S := (h.2 hij).1

/-- Distinct members of an internally disjoint Steiner family are edge-disjoint. -/
theorem disjoint_edgeSet (h : G.IsInternallyDisjointSteinerFamily S T) {i j : ι} (hij : i ≠ j) :
    Disjoint (T i).edgeSet (T j).edgeSet := (h.2 hij).2

/-- Every member of a Steiner family for `S₂` is a Steiner tree for any subset `S₁ ⊆ S₂`. -/
theorem isSteinerTree_of_subset {S₁ S₂ : Set V}
    (h : G.IsInternallyDisjointSteinerFamily S₂ T) (hS : S₁ ⊆ S₂) (i : ι) :
    G.IsSteinerTree S₁ (T i) := (h.isSteinerTree i).mono_terminals hS

/-- Precomposing an internally disjoint Steiner family by an injection preserves the property. -/
theorem comp (h : G.IsInternallyDisjointSteinerFamily S T) {f : ι' → ι}
    (hf : Function.Injective f) : G.IsInternallyDisjointSteinerFamily S (T ∘ f) :=
  ⟨fun i ↦ h.1 (f i), fun _ _ hij ↦ h.2 (hf.ne hij)⟩

/-- Truncating an internally disjoint Steiner family from `Fin n` to `Fin m` for `m ≤ n`. -/
theorem castLE {m n : ℕ} (hmn : m ≤ n) {T : Fin n → G.Subgraph}
    (h : G.IsInternallyDisjointSteinerFamily S T) :
    G.IsInternallyDisjointSteinerFamily S (T ∘ Fin.castLE hmn) :=
  h.comp (Fin.castLE_injective hmn)

/-- An internally disjoint Steiner family in `G` remains one in any supergraph `H ≥ G`. -/
theorem mono (hGH : G ≤ H) (h : G.IsInternallyDisjointSteinerFamily S T) :
    H.IsInternallyDisjointSteinerFamily S fun i ↦ (T i).map (Hom.ofLE hGH) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · refine ⟨(isTree_coe_map_iff (Hom.ofLE hGH) Function.injective_id (T i)).2 (h.1 i).1, ?_⟩
    simpa [Subgraph.map_verts] using (h.1 i).2
  · simpa [Subgraph.map_verts] using h.inter_verts_eq hij
  · simpa [Subgraph.edgeSet_map, Sym2.map_id'] using h.disjoint_edgeSet hij

/-- When `S` has at least two vertices, every Steiner tree for `S` contains an edge incident to
any given vertex `u ∈ S`. -/
private theorem exists_mem_edgeSet_mem_of_nontrivial (hS : S.Nontrivial) {T₀ : G.Subgraph}
    (hT₀ : G.IsSteinerTree S T₀) {u : V} (hu : u ∈ S) :
    ∃ e ∈ T₀.edgeSet, u ∈ e := by
  obtain ⟨v, hv, huv⟩ := hS.exists_ne u
  obtain ⟨p⟩ := hT₀.connected ⟨u, hT₀.subset_verts hu⟩ ⟨v, hT₀.subset_verts hv⟩
  have hnp : ¬ p.Nil := fun h ↦ huv (congrArg Subtype.val h.eq).symm
  exact ⟨s(u, p.snd.val), p.adj_snd hnp, Sym2.mem_mk_left u _⟩

/-- When `S` has at least two vertices, `i ↦ (T i).edgeSet` is injective on an internally disjoint
Steiner family. -/
theorem injective_edgeSet (h : G.IsInternallyDisjointSteinerFamily S T) (hS : S.Nontrivial) :
    Function.Injective fun i ↦ (T i).edgeSet := by
  intro i j heq
  by_contra hij
  obtain ⟨u, hu⟩ := hS.nonempty
  obtain ⟨e, he, -⟩ := exists_mem_edgeSet_mem_of_nontrivial hS (h.isSteinerTree i) hu
  have he' : e ∈ (T j).edgeSet := by simpa [← heq] using he
  exact Set.disjoint_left.1 (h.disjoint_edgeSet hij) he he'

/-- When `S` has at least two vertices, `T` is injective on an internally disjoint Steiner
family. -/
theorem injective (h : G.IsInternallyDisjointSteinerFamily S T) (hS : S.Nontrivial) :
    Function.Injective T := fun _ _ heq ↦
  h.injective_edgeSet hS (congrArg Subgraph.edgeSet heq)

/-- When `S` has at least two vertices and `u ∈ S`, the size of a finite internally disjoint
Steiner family is at most `G.degree u`. -/
theorem card_le_degree [Fintype ι] (h : G.IsInternallyDisjointSteinerFamily S T)
    (hS : S.Nontrivial) {u : V} (hu : u ∈ S) [Fintype (G.neighborSet u)] :
    Fintype.card ι ≤ G.degree u := by
  classical
  let pick : ι → Sym2 V := fun i ↦ (exists_mem_edgeSet_mem_of_nontrivial hS (h.1 i) hu).choose
  have hpick (i : ι) : pick i ∈ (T i).edgeSet ∧ u ∈ pick i :=
    (exists_mem_edgeSet_mem_of_nontrivial hS (h.1 i) hu).choose_spec
  rw [← card_incidenceFinset_eq_degree]
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro i _
    exact Finset.mem_coe.2 (mem_incidenceFinset.2 ⟨(T i).edgeSet_subset (hpick i).1, (hpick i).2⟩)
  · intro i _ j _ heq
    by_contra hij
    exact Set.disjoint_left.1 (h.disjoint_edgeSet hij) (hpick i).1 (heq ▸ (hpick j).1)

/-- On a finite graph with `S.Nontrivial`, the size of a finite internally disjoint Steiner family
is at most `G.edgeSet.ncard`. -/
theorem card_le_ncard_edgeSet [Fintype ι] [Finite V]
    (h : G.IsInternallyDisjointSteinerFamily S T) (hS : S.Nontrivial) :
    Fintype.card ι ≤ G.edgeSet.ncard := by
  classical
  have _ := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := hS.nonempty
  have hdeg := h.card_le_degree hS hu
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hdeg.trans (by convert G.degree_le_card_edgeFinset u)

end IsInternallyDisjointSteinerFamily

/-- Graph isomorphisms transfer internally disjoint Steiner tree families. -/
theorem Iso.isInternallyDisjointSteinerFamily_iff {ι : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Set V) (T : ι → G.Subgraph) :
    H.IsInternallyDisjointSteinerFamily (e '' S) (fun i ↦ (T i).map e.toHom) ↔
      G.IsInternallyDisjointSteinerFamily S T := by
  have hcoe : (e.toHom : V → W) = e := rfl
  rw [SimpleGraph.isInternallyDisjointSteinerFamily_iff,
    SimpleGraph.isInternallyDisjointSteinerFamily_iff]
  refine and_congr (forall_congr' fun i ↦ e.isSteinerTree_iff S (T i)) ?_
  refine forall₃_congr fun i j _ ↦ and_congr ?_ ?_
  · rw [Subgraph.map_verts, Subgraph.map_verts, hcoe, ← Set.image_inter e.injective,
      (Set.image_injective.2 e.injective).eq_iff]
  · rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, hcoe,
      Set.disjoint_image_iff (Sym2.map.injective e.injective)]

end InternallyDisjointSteinerFamily

/-! ### 2. Local and Global Generalized Connectivity -/

section GeneralizedConnectivityDefs

variable {V W : Type*} {G H : SimpleGraph V}

/-- The *local generalized connectivity* `G.localGeneralizedConnectivity S` of a vertex subset `S`
is the supremum of cardinalities `k : ℕ` of internally disjoint Steiner tree families for `S`. -/
noncomputable def localGeneralizedConnectivity (G : SimpleGraph V) (S : Set V) : ℕ :=
  sSup {k : ℕ | ∃ T : Fin k → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T}

/-- Definitional formula for `SimpleGraph.localGeneralizedConnectivity`. -/
lemma localGeneralizedConnectivity_def (G : SimpleGraph V) (S : Set V) :
    G.localGeneralizedConnectivity S =
      sSup {k : ℕ | ∃ T : Fin k → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T} := rfl

private lemma zero_mem_steinerSizes (G : SimpleGraph V) (S : Set V) :
    0 ∈ {k : ℕ | ∃ T : Fin k → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T} :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- On a finite vertex type, when `2 ≤ S.ncard`, the set of sizes of internally disjoint Steiner
families for `S` is bounded above by `G.edgeSet.ncard`. -/
theorem bddAbove_isInternallyDisjointSteinerFamily [Finite V] {S : Set V} (hS : 2 ≤ S.ncard) :
    BddAbove {k : ℕ | ∃ T : Fin k → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T} :=
  ⟨G.edgeSet.ncard, fun k ⟨_, hT⟩ ↦ by
    simpa using hT.card_le_ncard_edgeSet (nontrivial_of_two_le_ncard hS)⟩

/-- For `2 ≤ S.ncard`, `G.localGeneralizedConnectivity S` is at most `G.degree u` for any
`u ∈ S`. -/
theorem localGeneralizedConnectivity_le_degree {S : Set V} (hS : 2 ≤ S.ncard)
    {u : V} (hu : u ∈ S) [Fintype (G.neighborSet u)] :
    G.localGeneralizedConnectivity S ≤ G.degree u :=
  csSup_le (Set.nonempty_of_mem (zero_mem_steinerSizes G S)) fun k ⟨_, hT⟩ ↦ by
    simpa using hT.card_le_degree (nontrivial_of_two_le_ncard hS) hu

/-- For `2 ≤ S.ncard` on a finite vertex type, `G.localGeneralizedConnectivity S` is at most
`G.edgeSet.ncard`. -/
theorem localGeneralizedConnectivity_le_ncard_edgeSet [Finite V] {S : Set V} (hS : 2 ≤ S.ncard) :
    G.localGeneralizedConnectivity S ≤ G.edgeSet.ncard :=
  csSup_le (Set.nonempty_of_mem (zero_mem_steinerSizes G S)) fun k ⟨_, hT⟩ ↦ by
    simpa using hT.card_le_ncard_edgeSet (nontrivial_of_two_le_ncard hS)

/-- On a finite vertex type with `2 ≤ S.ncard`, any `k ≤ G.localGeneralizedConnectivity S` is
witnessed by an internally disjoint Steiner tree family of size `k`. -/
theorem exists_isInternallyDisjointSteinerFamily_of_le [Finite V] {S : Set V} (hS : 2 ≤ S.ncard)
    {k : ℕ} (hk : k ≤ G.localGeneralizedConnectivity S) :
    ∃ T : Fin k → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T := by
  obtain ⟨T, hT⟩ := Nat.sSup_mem (Set.nonempty_of_mem (zero_mem_steinerSizes G S))
    (bddAbove_isInternallyDisjointSteinerFamily hS)
  exact ⟨T ∘ Fin.castLE hk, hT.castLE hk⟩

/-- On a finite vertex type with `2 ≤ S.ncard`, `k ≤ G.localGeneralizedConnectivity S` iff there
exists an internally disjoint Steiner tree family for `S` of size `k`. -/
theorem le_localGeneralizedConnectivity_iff [Finite V] {S : Set V} (hS : 2 ≤ S.ncard) {k : ℕ} :
    k ≤ G.localGeneralizedConnectivity S ↔
      ∃ T : Fin k → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T :=
  ⟨exists_isInternallyDisjointSteinerFamily_of_le hS,
    fun h ↦ le_csSup (bddAbove_isInternallyDisjointSteinerFamily hS) h⟩

/-- Any internally disjoint Steiner family of size `k` witnesses
`k ≤ G.localGeneralizedConnectivity S`. -/
theorem le_localGeneralizedConnectivity [Finite V] {S : Set V} (hS : 2 ≤ S.ncard) {k : ℕ}
    {T : Fin k → G.Subgraph} (hT : G.IsInternallyDisjointSteinerFamily S T) :
    k ≤ G.localGeneralizedConnectivity S :=
  (le_localGeneralizedConnectivity_iff hS).2 ⟨T, hT⟩

/-- Upper-bound introduction for `G.localGeneralizedConnectivity S`. -/
theorem localGeneralizedConnectivity_le {S : Set V} {m : ℕ}
    (hm : ∀ k (T : Fin k → G.Subgraph), G.IsInternallyDisjointSteinerFamily S T → k ≤ m) :
    G.localGeneralizedConnectivity S ≤ m :=
  csSup_le (Set.nonempty_of_mem (zero_mem_steinerSizes G S)) fun k ⟨T, hT⟩ ↦ hm k T hT

/-- `localGeneralizedConnectivity` is monotone in the graph when `V` is finite and `2 ≤ S.ncard`. -/
@[gcongr]
theorem localGeneralizedConnectivity_mono [Finite V] (hGH : G ≤ H) {S : Set V}
    (hS : 2 ≤ S.ncard) :
    G.localGeneralizedConnectivity S ≤ H.localGeneralizedConnectivity S := by
  refine localGeneralizedConnectivity_le fun k T hT ↦ ?_
  exact le_localGeneralizedConnectivity hS (hT.mono hGH)

/-- Local generalized connectivity is invariant under graph isomorphism. -/
theorem Iso.localGeneralizedConnectivity_eq {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    H.localGeneralizedConnectivity (e '' S) = G.localGeneralizedConnectivity S := by
  simp only [localGeneralizedConnectivity_def]
  congr 1
  ext k
  constructor
  · rintro ⟨U, hU⟩
    refine ⟨fun i ↦ (U i).map e.symm.toHom, ?_⟩
    have himg : e.symm '' (e '' S) = S := by simp [Set.image_image]
    simpa [himg] using (e.symm.isInternallyDisjointSteinerFamily_iff (e '' S) U).2 hU
  · rintro ⟨T, hT⟩
    exact ⟨fun i ↦ (T i).map e.toHom, (e.isInternallyDisjointSteinerFamily_iff S T).2 hT⟩

/-- The *generalized `r`-connectivity* `G.generalizedConnectivity r` is the minimum of
`G.localGeneralizedConnectivity S` over all `r`-element terminal subsets `S : Set V`. -/
noncomputable def generalizedConnectivity (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Set V, S.ncard = r ∧ m = G.localGeneralizedConnectivity S}

/-- Definitional formula for `SimpleGraph.generalizedConnectivity`. -/
lemma generalizedConnectivity_def (G : SimpleGraph V) (r : ℕ) :
    G.generalizedConnectivity r =
      sInf {m : ℕ | ∃ S : Set V, S.ncard = r ∧ m = G.localGeneralizedConnectivity S} := rfl

/-- Generalized `r`-connectivity is bounded above by the local generalized connectivity of any
`r`-element vertex subset. -/
theorem generalizedConnectivity_le_localGeneralizedConnectivity (G : SimpleGraph V) {S : Set V}
    {r : ℕ} (hS : S.ncard = r) :
    G.generalizedConnectivity r ≤ G.localGeneralizedConnectivity S :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- When `V` is finite and `r ≤ Nat.card V`, `m ≤ G.generalizedConnectivity r` iff every
`r`-element vertex subset `S` satisfies `m ≤ G.localGeneralizedConnectivity S`. -/
theorem le_generalizedConnectivity_iff [Finite V] {r : ℕ} (hr : r ≤ Nat.card V) {m : ℕ} :
    m ≤ G.generalizedConnectivity r ↔
      ∀ S : Set V, S.ncard = r → m ≤ G.localGeneralizedConnectivity S := by
  obtain ⟨S₀, hS₀⟩ := exists_ncard_eq hr
  have hne : {n : ℕ | ∃ S : Set V, S.ncard = r ∧ n = G.localGeneralizedConnectivity S}.Nonempty :=
    ⟨G.localGeneralizedConnectivity S₀, S₀, hS₀, rfl⟩
  refine ⟨fun hm S hS ↦ hm.trans (G.generalizedConnectivity_le_localGeneralizedConnectivity hS),
    fun h ↦ le_csInf hne ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact h S hS

/-- On a finite vertex type with `r ≤ Nat.card V`, `G.generalizedConnectivity r` is attained at
some `r`-element vertex subset. -/
theorem exists_ncard_eq_localGeneralizedConnectivity_eq [Finite V] {r : ℕ}
    (hr : r ≤ Nat.card V) :
    ∃ S : Set V, S.ncard = r ∧ G.localGeneralizedConnectivity S = G.generalizedConnectivity r := by
  obtain ⟨S₀, hS₀⟩ := exists_ncard_eq hr
  have hne : {n : ℕ | ∃ S : Set V, S.ncard = r ∧ n = G.localGeneralizedConnectivity S}.Nonempty :=
    ⟨G.localGeneralizedConnectivity S₀, S₀, hS₀, rfl⟩
  obtain ⟨S, hS, hEq⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hEq.symm⟩

/-- For `2 ≤ r ≤ |V|`, the generalized `r`-connectivity is at most the minimum degree. -/
theorem generalizedConnectivity_le_minDegree [Fintype V] [DecidableRel G.Adj] {r : ℕ}
    (hr2 : 2 ≤ r) (hrV : r ≤ Fintype.card V) :
    G.generalizedConnectivity r ≤ G.minDegree := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hk : r ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using hrV
  obtain ⟨S, huS, hScard⟩ := exists_subset_ncard_eq_of_subset (A := ({u} : Set V))
    (by simpa using by omega) hk
  refine (G.generalizedConnectivity_le_localGeneralizedConnectivity hScard).trans ?_
  exact hu ▸ localGeneralizedConnectivity_le_degree (hScard.symm ▸ hr2)
    (huS (Set.mem_singleton u))

/-- For `2 ≤ r ≤ |V|` in a connected finite graph, `1 ≤ G.generalizedConnectivity r`. -/
theorem Connected.one_le_generalizedConnectivity [Finite V] (hG : G.Connected) {r : ℕ}
    (hr2 : 2 ≤ r) (hrV : r ≤ Nat.card V) :
    1 ≤ G.generalizedConnectivity r := by
  refine (le_generalizedConnectivity_iff hrV).2 fun S hS ↦ ?_
  refine le_localGeneralizedConnectivity (hS.symm ▸ hr2)
    (T := fun _ ↦ (hG.exists_isSteinerTree S).choose) ?_
  exact ⟨fun _ ↦ (hG.exists_isSteinerTree S).choose_spec,
    fun _ _ hij ↦ absurd (Subsingleton.elim _ _) hij⟩

/-- Generalized connectivity is monotone in the graph when `V` is finite and `r ≤ Nat.card V`. -/
@[gcongr]
theorem generalizedConnectivity_mono [Finite V] (hGH : G ≤ H) {r : ℕ} (hr : r ≤ Nat.card V)
    (hr2 : 2 ≤ r) :
    G.generalizedConnectivity r ≤ H.generalizedConnectivity r := by
  refine (le_generalizedConnectivity_iff hr).2 fun S hS ↦ ?_
  exact (G.generalizedConnectivity_le_localGeneralizedConnectivity hS).trans
    (localGeneralizedConnectivity_mono hGH (hS.symm ▸ hr2))

/-- Generalized connectivity is invariant under graph isomorphism. -/
theorem Iso.generalizedConnectivity_eq {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    H.generalizedConnectivity r = G.generalizedConnectivity r := by
  simp only [generalizedConnectivity_def]
  congr 1
  ext m
  constructor
  · rintro ⟨S', hS', rfl⟩
    refine ⟨e.symm '' S', ?_, ?_⟩
    · simpa [Set.ncard_image_of_injective _ e.symm.injective] using hS'
    · have himg : e '' (e.symm '' S') = S' := by simp [Set.image_image]
      rw [← e.localGeneralizedConnectivity_eq (e.symm '' S'), himg]
  · rintro ⟨S, hS, rfl⟩
    exact ⟨e '' S, by simpa [Set.ncard_image_of_injective _ e.injective] using hS,
      (e.localGeneralizedConnectivity_eq S).symm⟩

end GeneralizedConnectivityDefs

/-! ### 3. Component Cuts and Component Connectivity -/

section ComponentConnectivity

variable {V W : Type*} {G H : SimpleGraph V}

/-- A vertex subset `S` is an *`r`-component cut* of `G` if `G.induce Sᶜ` has at least `r`
connected components (measured in `ℕ∞`). -/
def IsComponentCut (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  (r : ℕ∞) ≤ ENat.card (G.induce Sᶜ).ConnectedComponent

/-- Definitional formula for `SimpleGraph.IsComponentCut`. -/
lemma isComponentCut_def (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    G.IsComponentCut r S = ((r : ℕ∞) ≤ ENat.card (G.induce Sᶜ).ConnectedComponent) := rfl

/-- Characterization of `SimpleGraph.IsComponentCut`. -/
@[simp, grind =]
lemma isComponentCut_iff {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    G.IsComponentCut r S ↔ (r : ℕ∞) ≤ ENat.card (G.induce Sᶜ).ConnectedComponent := Iff.rfl

/-- An `r₂`-component cut is also an `r₁`-component cut whenever `r₁ ≤ r₂`. -/
theorem IsComponentCut.of_le {r₁ r₂ : ℕ} {S : Set V} (hr : r₁ ≤ r₂)
    (hS : G.IsComponentCut r₂ S) : G.IsComponentCut r₁ S :=
  (Nat.cast_le.2 hr).trans hS

/-- An `r`-component cut of `H` is also an `r`-component cut of any subgraph `G ≤ H`. -/
theorem IsComponentCut.anti_graph {r : ℕ} {S : Set V} (hGH : G ≤ H)
    (hS : H.IsComponentCut r S) : G.IsComponentCut r S := by
  have hle : G.induce Sᶜ ≤ H.induce Sᶜ := comap_monotone _ hGH
  obtain ⟨f, hf⟩ := (ConnectedComponent.surjective_map_ofLE hle).hasRightInverse
  exact hS.trans (ENat.card_le_card_of_injective hf.injective)

/-- A subset `S` is a `2`-component cut iff `G.induce Sᶜ` is not preconnected. -/
theorem isComponentCut_two_iff_not_preconnected (G : SimpleGraph V) (S : Set V) :
    G.IsComponentCut 2 S ↔ ¬ (G.induce Sᶜ).Preconnected := by
  rw [isComponentCut_iff, ← subsingleton_connectedComponent_iff, not_subsingleton_iff_nontrivial,
    ← ENat.one_lt_card_iff_nontrivial]
  constructor
  · intro h
    exact lt_of_lt_of_le (by norm_num) h
  · intro h
    exact Order.add_one_le_of_lt h

/-- Every `r`-component cut with `2 ≤ r` is a vertex cutset. -/
theorem IsComponentCut.isVertexCut {r : ℕ} {S : Set V} (hr : 2 ≤ r)
    (hS : G.IsComponentCut r S) : G.IsVertexCut S :=
  (isVertexCut_iff_not_preconnected_or_subsingleton G S).2
    (Or.inl ((isComponentCut_two_iff_not_preconnected G S).1 (hS.of_le hr)))

/-- No complete graph admits an `r`-component cut for `2 ≤ r`. -/
theorem not_isComponentCut_top {r : ℕ} (hr : 2 ≤ r) (S : Set V) :
    ¬ (⊤ : SimpleGraph V).IsComponentCut r S := by
  intro hS
  have hnp := (isComponentCut_two_iff_not_preconnected (⊤ : SimpleGraph V) S).1 (hS.of_le hr)
  exact hnp fun a b ↦ by
    obtain rfl | hab := eq_or_ne a b
    · exact .rfl
    · exact Adj.reachable (by simpa [induce_adj, top_adj] using hab)

/-- Graph isomorphisms transfer `r`-component cuts. -/
theorem Iso.isComponentCut_iff {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) (S : Set V) :
    H.IsComponentCut r (e '' S) ↔ G.IsComponentCut r S := by
  have heq := ENat.card_congr (isoInduceCompl' e S).connectedComponentEquiv
  simpa [isComponentCut_iff] using congrArg ((r : ℕ∞) ≤ ·) heq.symm

/-- The *`r`-component connectivity* `G.componentConnectivity r` is the infimum in `ℕ∞` of
`S.encard` over all `r`-component cuts `S : Set V` of `G` (equal to `⊤` if none exists). -/
noncomputable def componentConnectivity (G : SimpleGraph V) (r : ℕ) : ℕ∞ :=
  ⨅ (S : Set V) (_ : G.IsComponentCut r S), S.encard

/-- Definitional formula for `SimpleGraph.componentConnectivity`. -/
lemma componentConnectivity_def (G : SimpleGraph V) (r : ℕ) :
    G.componentConnectivity r = ⨅ (S : Set V) (_ : G.IsComponentCut r S), S.encard := rfl

/-- Every `r`-component cut bounds `componentConnectivity` from above. -/
theorem componentConnectivity_le_of_isComponentCut {r : ℕ} {S : Set V}
    (hS : G.IsComponentCut r S) : G.componentConnectivity r ≤ S.encard :=
  iInf₂_le S hS

/-- Characterization of lower bounds on `G.componentConnectivity r`. -/
theorem le_componentConnectivity_iff {r : ℕ} {k : ℕ∞} :
    k ≤ G.componentConnectivity r ↔ ∀ S : Set V, G.IsComponentCut r S → k ≤ S.encard :=
  le_iInf₂_iff

/-- Component connectivity is monotone in the component threshold `r`. -/
@[gcongr]
theorem componentConnectivity_mono_left (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.componentConnectivity r₁ ≤ G.componentConnectivity r₂ :=
  le_componentConnectivity_iff.2 fun _ hS ↦ componentConnectivity_le_of_isComponentCut (hS.of_le hr)

/-- Component connectivity is monotone in the graph `G`. -/
@[gcongr]
theorem componentConnectivity_mono (hGH : G ≤ H) (r : ℕ) :
    G.componentConnectivity r ≤ H.componentConnectivity r :=
  le_componentConnectivity_iff.2 fun _ hS ↦
    componentConnectivity_le_of_isComponentCut (hS.anti_graph hGH)

/-- `0`-component connectivity is always `0`. -/
@[simp]
theorem componentConnectivity_zero (G : SimpleGraph V) : G.componentConnectivity 0 = 0 :=
  le_antisymm ((componentConnectivity_le_of_isComponentCut (S := ∅)
    (by simp [isComponentCut_iff])).trans_eq Set.encard_empty) bot_le

/-- `1`-component connectivity is `0` on any nonempty graph. -/
theorem componentConnectivity_one_of_nonempty [Nonempty V] (G : SimpleGraph V) :
    G.componentConnectivity 1 = 0 := by
  have hne : Nonempty (G.induce (∅ : Set V)ᶜ).ConnectedComponent :=
    nonempty_connectedComponent_iff.2 ⟨⟨Classical.arbitrary V, Set.mem_compl (Set.notMem_empty _)⟩⟩
  have hcut : G.IsComponentCut 1 ∅ := by
    rw [isComponentCut_iff, Nat.cast_one]
    exact (ENat.one_le_card_iff_nonempty _).2 hne
  exact le_antisymm ((componentConnectivity_le_of_isComponentCut hcut).trans_eq Set.encard_empty)
    bot_le

/-- Complete graphs have `r`-component connectivity `⊤` for all `r ≥ 2`. -/
@[simp]
theorem componentConnectivity_top {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph V).componentConnectivity r = ⊤ :=
  top_le_iff.1 (le_componentConnectivity_iff.2 fun S hS ↦ absurd hS (not_isComponentCut_top hr S))

/-- Vertex connectivity is always at most `2`-component connectivity. -/
theorem vertexConnectivity_le_componentConnectivity_two (G : SimpleGraph V) :
    G.vertexConnectivity ≤ G.componentConnectivity 2 :=
  le_componentConnectivity_iff.2 fun _ hS ↦ (hS.isVertexCut le_rfl).vertexConnectivity_le

/-- On a non-complete finite graph, `2`-component connectivity equals vertex connectivity. -/
theorem componentConnectivity_two_eq_vertexConnectivity_of_ne_top [Finite V] (hne : G ≠ ⊤) :
    G.componentConnectivity 2 = G.vertexConnectivity := by
  obtain ⟨S, hScard, hnp⟩ := exists_isVertexCut_encard_eq_vertexConnectivity hne
  have hcut : G.IsComponentCut 2 S := (isComponentCut_two_iff_not_preconnected G S).2 hnp
  exact le_antisymm ((componentConnectivity_le_of_isComponentCut hcut).trans_eq hScard)
    G.vertexConnectivity_le_componentConnectivity_two

/-- Any independent set `I` with `(r : ℕ∞) ≤ I.encard` yields an `r`-component cut `Iᶜ`, hence
`G.componentConnectivity r ≤ (Iᶜ).encard`. -/
theorem componentConnectivity_le_of_isIndepSet {I : Set V} (hI : G.IsIndepSet I) {r : ℕ}
    (hr : (r : ℕ∞) ≤ I.encard) :
    G.componentConnectivity r ≤ (Iᶜ : Set V).encard := by
  refine componentConnectivity_le_of_isComponentCut ?_
  rw [isComponentCut_iff, compl_compl]
  have hbot : G.induce I = (⊥ : SimpleGraph I) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun hadj ↦ hI hu hv (Subtype.coe_ne_coe.2 hadj.ne) hadj, fun h ↦ False.elim h⟩
  rw [hbot]
  have hinj : Function.Injective fun x : I ↦ (⊥ : SimpleGraph I).connectedComponentMk x :=
    fun a b hab ↦ reachable_bot.1 (ConnectedComponent.exact hab)
  have hcard : ENat.card I ≤ ENat.card (⊥ : SimpleGraph I).ConnectedComponent :=
    ENat.card_le_card_of_injective hinj
  rw [ENat.card_coe_set_eq] at hcard
  exact hr.trans hcard

/-- Component connectivity is invariant under graph isomorphism. -/
theorem Iso.componentConnectivity_eq {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    H.componentConnectivity r = G.componentConnectivity r := by
  refine le_antisymm ?_ ?_
  · refine le_componentConnectivity_iff.2 fun S hS ↦ ?_
    simpa [e.injective.encard_image] using
      componentConnectivity_le_of_isComponentCut ((e.isComponentCut_iff r S).2 hS)
  · refine le_componentConnectivity_iff.2 fun S' hS' ↦ ?_
    have himg : e '' (e.symm '' S') = S' := by simp [Set.image_image]
    have hS : G.IsComponentCut r (e.symm '' S') := by
      rwa [← e.isComponentCut_iff r (e.symm '' S'), himg]
    simpa [e.symm.injective.encard_image] using componentConnectivity_le_of_isComponentCut hS

end ComponentConnectivity

/-! ### 4. Main Theorems: `k = 2` Equivalence, Degree Bound, and Regular Pred -/

section MainTheorems

variable {V : Type*} {G : SimpleGraph V}

/-- Every path subgraph `p.toSubgraph` is a tree. -/
theorem Walk.IsPath.isTree_toSubgraph {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.coe.IsTree := by
  classical
  have _ : Fintype p.toSubgraph.verts :=
    (List.finite_toSet p.support).subset (fun _ hv ↦ p.mem_verts_toSubgraph.1 hv) |>.fintype
  rw [isTree_iff_connected_and_card]
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  have hverts : Nat.card p.toSubgraph.verts = p.length + 1 := by
    have heq : (p.support.toFinset : Set V) = p.toSubgraph.verts := by
      ext x; simp
    rw [Nat.card_coe_set_eq, ← heq, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
  have hedges : Nat.card p.toSubgraph.coe.edgeSet = p.length := by
    have hinj : Function.Injective (Sym2.map (Subtype.val : p.toSubgraph.verts → V)) :=
      Sym2.map.injective Subtype.val_injective
    have himg : Sym2.map (Subtype.val : p.toSubgraph.verts → V) '' p.toSubgraph.coe.edgeSet =
        p.toSubgraph.edgeSet := p.toSubgraph.image_coe_edgeSet_coe
    have hsub : p.toSubgraph.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
      ext e; simp
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj, himg, hsub,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
  rw [hedges, hverts]

/-- On a finite graph with at least two vertices, `generalizedConnectivity G 2` equals the
classical vertex connectivity `G.vertexConnectivity`. -/
theorem generalizedConnectivity_two_eq_vertexConnectivity [Finite V] (hV : 2 ≤ Nat.card V) :
    (G.generalizedConnectivity 2 : ℕ∞) = G.vertexConnectivity := by
  have _ : Nonempty V := Nat.card_pos_iff.1 (by omega) |>.1
  have hle_vc : G.vertexConnectivity ≤ (G.generalizedConnectivity 2 : ℕ∞) := by
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 G.vertexConnectivity_ne_top
    rw [← hc, Nat.cast_le, le_generalizedConnectivity_iff hV]
    intro S hS
    obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.1 hS
    have hconn : G.IsVertexConnected c := (isVertexConnected_iff_le_vertexConnectivity c).2 hc.le
    have hc_lt : c < Nat.card V := Nat.lt_of_succ_le hconn.add_one_le_natCard
    obtain ⟨P, hinj, hP, hdisj⟩ := (isVertexConnected_iff_forall_exists_paths hc_lt).1 hconn u v huv
    have hdisj' : ∀ ⦃i j⦄, i ≠ j → ∀ w, w ∈ (P i).support → w ∈ (P j).support → w = u ∨ w = v :=
      fun i j hij ↦ Walk.internallyDisjoint_def.1 (hdisj hij)
    refine le_localGeneralizedConnectivity (Set.ncard_pair huv).symm.le
      (T := fun i ↦ (P i).toSubgraph) ⟨fun i ↦ ?_, ?_⟩
    · refine ⟨(hP i).isTree_toSubgraph, ?_⟩
      rintro w (rfl | rfl) <;> simp
    · intro i j hij
      refine ⟨?_, ?_⟩
      · ext w
        simp only [Set.mem_inter_iff, Walk.verts_toSubgraph, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hi, hj⟩ ↦ hdisj' hij w hi hj, fun hw ↦ ?_⟩
        rcases hw with rfl | rfl
        · exact ⟨(P i).start_mem_support, (P j).start_mem_support⟩
        · exact ⟨(P i).end_mem_support, (P j).end_mem_support⟩
      · rw [Set.disjoint_left]
        intro e hei hej
        induction e using Sym2.ind with | _ x y =>
        rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at hei hej
        have hx : x = u ∨ x = v :=
          hdisj' hij x ((P i).fst_mem_support_of_mem_edges hei)
            ((P j).fst_mem_support_of_mem_edges hej)
        have hy : y = u ∨ y = v :=
          hdisj' hij y ((P i).snd_mem_support_of_mem_edges hei)
            ((P j).snd_mem_support_of_mem_edges hej)
        have hxy : x ≠ y := ((P i).adj_of_mem_edges hei).ne
        have heuv : s(x, y) = s(u, v) := by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
        have hi_eq := (hP i).eq_adj_toWalk_of_mem_edges (heuv ▸ hei)
        have hj_eq := (hP j).eq_adj_toWalk_of_mem_edges (heuv ▸ hej)
        exact hij (hinj (hi_eq.trans hj_eq.symm))
  have hge_vc : (G.generalizedConnectivity 2 : ℕ∞) ≤ G.vertexConnectivity := by
    rw [← isVertexConnected_iff_le_vertexConnectivity, isVertexConnected_def]
    refine ⟨?_, fun u v ↦ ?_⟩
    · obtain ⟨S₀, hS₀⟩ := exists_ncard_eq hV
      obtain ⟨u₀, v₀, -, rfl⟩ := Set.ncard_eq_two.1 hS₀
      classical
      have _ := Fintype.ofFinite V
      have hdeg := G.localGeneralizedConnectivity_le_degree hS₀.symm.le
        (Set.mem_insert u₀ _)
      have hle := (G.generalizedConnectivity_le_localGeneralizedConnectivity hS₀).trans hdeg
      have hlt : G.generalizedConnectivity 2 < Nat.card V := by
        rw [Nat.card_eq_fintype_card]
        exact hle.trans_lt (G.degree_lt_card_verts u₀)
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast Nat.succ_le_of_lt hlt
    · obtain rfl | huv := eq_or_ne u v
      · exact .rfl
      · have hS2 : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
        have hle := (G.generalizedConnectivity_le_localGeneralizedConnectivity hS2)
        obtain ⟨T, hT⟩ := exists_isInternallyDisjointSteinerFamily_of_le (hS2.symm ▸ le_rfl) hle
        let q : ∀ i : Fin (G.generalizedConnectivity 2),
            (T i).coe.Walk ⟨u, (hT.isSteinerTree i).subset_verts (by simp)⟩
              ⟨v, (hT.isSteinerTree i).subset_verts (by simp)⟩ := fun i ↦
          ((hT.isSteinerTree i).connected ⟨u, (hT.isSteinerTree i).subset_verts (by simp)⟩
            ⟨v, (hT.isSteinerTree i).subset_verts (by simp)⟩).some
        let P : Fin (G.generalizedConnectivity 2) → G.Walk u v := fun i ↦ (q i).map (T i).hom
        have mem_verts_map : ∀ {H : G.Subgraph} {a b : H.verts} (w0 : H.coe.Walk a b) {x : V},
            x ∈ (w0.map H.hom).support → x ∈ H.verts := by
          intro H a b w0 x hx
          induction w0 with
          | @nil u =>
            simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hx
            exact hx ▸ u.property
          | @cons a y b _ w0 ih =>
            simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact a.property
            · exact ih hx
        refine isVertexReachable_of_pairwise_internallyDisjoint (P := P) fun i j hij ↦ ?_
        dsimp only
        rw [Walk.internallyDisjoint_def]
        intro w hwi hwj
        have hw_inter : w ∈ (T i).verts ∩ (T j).verts :=
          ⟨mem_verts_map (q i) hwi, mem_verts_map (q j) hwj⟩
        rw [hT.inter_verts_eq hij] at hw_inter
        simpa using hw_inter
  exact le_antisymm hge_vc hle_vc

/-- **Adjacent-degree upper bound**: if `u` and `v` are adjacent vertices both of degree
`d`, then `G.generalizedConnectivity k ≤ d - 1` for every `3 ≤ k ≤ Nat.card V`. -/
theorem generalizedConnectivity_le_degree_sub_one [Finite V] {u v : V}
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)] (hadj : G.Adj u v) {d : ℕ}
    (hu : G.degree u = d) (hv : G.degree v = d) {k : ℕ} (hk3 : 3 ≤ k) (hkV : k ≤ Nat.card V) :
    G.generalizedConnectivity k ≤ d - 1 := by
  classical
  have _ := Fintype.ofFinite V
  have hd_pos : 1 ≤ d := hu ▸ hadj.degree_pos_left
  have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair hadj.ne
  obtain ⟨S, hsub, hScard⟩ := exists_subset_ncard_eq_of_subset (A := ({u, v} : Set V))
    (by omega) hkV
  refine (G.generalizedConnectivity_le_localGeneralizedConnectivity hScard).trans ?_
  refine localGeneralizedConnectivity_le fun m T hT ↦ ?_
  let Euv : Finset (Sym2 V) := G.incidenceFinset u ∪ G.incidenceFinset v
  have huv_mem : s(u, v) ∈ G.incidenceFinset u ∩ G.incidenceFinset v :=
    Finset.mem_inter.2 ⟨mem_incidenceFinset.2 ⟨hadj, Sym2.mem_mk_left _ _⟩,
      mem_incidenceFinset.2 ⟨hadj, Sym2.mem_mk_right _ _⟩⟩
  have hEuv_card : #Euv ≤ 2 * d - 1 := by
    have h1 : #Euv + #(G.incidenceFinset u ∩ G.incidenceFinset v) =
        #(G.incidenceFinset u) + #(G.incidenceFinset v) :=
      Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    have h2 : 1 ≤ #(G.incidenceFinset u ∩ G.incidenceFinset v) := Finset.card_pos.2 ⟨_, huv_mem⟩
    have hdu : #(G.incidenceFinset u) = d := by rw [card_incidenceFinset_eq_degree]; convert hu
    have hdv : #(G.incidenceFinset v) = d := by rw [card_incidenceFinset_eq_degree]; convert hv
    rw [hdu, hdv] at h1
    omega
  let Ei : Fin m → Finset (Sym2 V) := fun i ↦ (T i).edgeFinset' ∩ Euv
  have hEi_sub (i : Fin m) : Ei i ⊆ Euv := Finset.inter_subset_right
  have hEi_disj : Pairwise fun i j ↦ Disjoint (Ei i) (Ei j) := fun i j hij ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    intro e hei hej
    exact Set.disjoint_left.1 (hT.disjoint_edgeSet hij)
      (Subgraph.mem_edgeFinset'.1 (Finset.mem_inter.1 hei).1)
      (Subgraph.mem_edgeFinset'.1 (Finset.mem_inter.1 hej).1)
  have htwo_le (i : Fin m) : 2 ≤ #(Ei i) := by
    have hTi := hT.isSteinerTree i
    have huT : u ∈ (T i).verts := hTi.subset_verts (hsub (Set.mem_insert u _))
    have hvT : v ∈ (T i).verts := hTi.subset_verts (hsub (Set.mem_insert_of_mem u rfl))
    have hw_ex : ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
      by_contra! hall
      have hSsub : S ⊆ {u, v} := fun w hw ↦ by
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr (hall w hw hwu)
      have := (Set.ncard_le_ncard hSsub (Set.toFinite _)).trans_eq hpair
      omega
    obtain ⟨w, hwS, hwu, hwv⟩ := hw_ex
    have hwT : w ∈ (T i).verts := hTi.subset_verts hwS
    by_cases huv_edge : s(u, v) ∈ (T i).edgeSet
    · obtain ⟨e', he'T, x, hxe', y, hye', hxQ, hyQ⟩ :=
        exists_boundary_mem_edgeFinset_of_isTree hTi.isTree huT hwT ({u, v} : Set V)
          (Set.mem_insert u _) (by simp [hwu, hwv])
      have he'Euv : e' ∈ Euv := by
        have he'G : e' ∈ G.edgeSet := (T i).edgeSet_subset (Subgraph.mem_edgeFinset'.1 he'T)
        rcases hxQ with rfl | rfl
        · exact Finset.mem_union_left _ (mem_incidenceFinset.2 ⟨he'G, hxe'⟩)
        · exact Finset.mem_union_right _ (mem_incidenceFinset.2 ⟨he'G, hxe'⟩)
      have hne : s(u, v) ≠ e' := by
        intro heq
        subst heq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_iff, not_or] at hyQ hye'
        exact hye'.elim hyQ.1 hyQ.2
      have hsuv_mem : s(u, v) ∈ Ei i :=
        Finset.mem_inter.2 ⟨Subgraph.mem_edgeFinset'.2 huv_edge, Finset.mem_union_left _
          (mem_incidenceFinset.2 ⟨hadj, Sym2.mem_mk_left _ _⟩)⟩
      have he'_mem : e' ∈ Ei i := Finset.mem_inter.2 ⟨he'T, he'Euv⟩
      exact (Finset.card_pair hne).symm.trans_le
        (Finset.card_le_card (Finset.insert_subset_iff.2 ⟨hsuv_mem,
          Finset.singleton_subset_iff.2 he'_mem⟩))
    · obtain ⟨e₁, he₁, hu_e₁⟩ :=
        IsInternallyDisjointSteinerFamily.exists_mem_edgeSet_mem_of_nontrivial
          (nontrivial_of_two_le_ncard (by omega : 2 ≤ S.ncard)) hTi (hsub (Set.mem_insert u _))
      obtain ⟨e₂, he₂, hv_e₂⟩ :=
        IsInternallyDisjointSteinerFamily.exists_mem_edgeSet_mem_of_nontrivial
          (nontrivial_of_two_le_ncard (by omega : 2 ≤ S.ncard)) hTi
          (hsub (Set.mem_insert_of_mem u rfl))
      have hne : e₁ ≠ e₂ := by
        intro heq
        subst heq
        induction e₁ using Sym2.ind with | _ a b =>
        have he_uv : s(a, b) = s(u, v) := by
          rcases Sym2.mem_iff.1 hu_e₁ with hua | hub <;>
            rcases Sym2.mem_iff.1 hv_e₂ with hva | hvb
          · exact (hadj.ne (hua.trans hva.symm)).elim
          · subst hua hvb; rfl
          · subst hub hva; exact Sym2.eq_swap
          · exact (hadj.ne (hub.trans hvb.symm)).elim
        exact huv_edge (he_uv ▸ he₁)
      have he₁_mem : e₁ ∈ Ei i := Finset.mem_inter.2 ⟨Subgraph.mem_edgeFinset'.2 he₁,
        Finset.mem_union_left _ (mem_incidenceFinset.2 ⟨(T i).edgeSet_subset he₁, hu_e₁⟩)⟩
      have he₂_mem : e₂ ∈ Ei i := Finset.mem_inter.2 ⟨Subgraph.mem_edgeFinset'.2 he₂,
        Finset.mem_union_right _ (mem_incidenceFinset.2 ⟨(T i).edgeSet_subset he₂, hv_e₂⟩)⟩
      exact (Finset.card_pair hne).symm.trans_le
        (Finset.card_le_card (Finset.insert_subset_iff.2 ⟨he₁_mem,
          Finset.singleton_subset_iff.2 he₂_mem⟩))
  have hsum : 2 * m ≤ #Euv := by
    calc 2 * m = ∑ _i : Fin m, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin m, #(Ei i) := Finset.sum_le_sum fun i _ ↦ htwo_le i
      _ = #(Finset.univ.biUnion Ei) :=
        (Finset.card_biUnion (fun i _ j _ hij ↦ hEi_disj hij)).symm
      _ ≤ #Euv := Finset.card_le_card (Finset.biUnion_subset.2 fun i _ ↦ hEi_sub i)
  omega

/-- Minimum-degree specialization of `SimpleGraph.generalizedConnectivity_le_degree_sub_one`:
adjacent vertices of degree `G.minDegree` imply
`G.generalizedConnectivity k ≤ G.minDegree - 1` for `3 ≤ k ≤ Fintype.card V`. -/
theorem generalizedConnectivity_le_minDegree_sub_one [Fintype V] [DecidableRel G.Adj] {u v : V}
    (hadj : G.Adj u v) (hu : G.degree u = G.minDegree) (hv : G.degree v = G.minDegree)
    {k : ℕ} (hk3 : 3 ≤ k) (hkV : k ≤ Fintype.card V) :
    G.generalizedConnectivity k ≤ G.minDegree - 1 :=
  generalizedConnectivity_le_degree_sub_one hadj hu hv hk3
    (by simpa [Nat.card_eq_fintype_card] using hkV)

/-- Pruning a degree-`1` non-terminal vertex `z ∉ S` from a Steiner tree for `insert z S` yields
a Steiner tree for `S`. -/
theorem IsSteinerTree.deleteVerts_singleton_of_degree_eq_one {S : Set V} {z : V} (hzS : z ∉ S)
    {T : G.Subgraph} (hT : G.IsSteinerTree (insert z S) T) [Fintype (T.neighborSet z)]
    (hdeg : T.degree z = 1) :
    G.IsSteinerTree S (T.deleteVerts {z}) := by
  have hzT : z ∈ T.verts := hT.subset_verts (Set.mem_insert z S)
  refine ⟨?_, fun x hx ↦ ⟨hT.subset_verts (Set.mem_insert_of_mem z hx), fun hxz ↦ hzS (hxz ▸ hx)⟩⟩
  have hconn : (T.coe.induce ({(⟨z, hzT⟩ : T.verts)} : Set T.verts)ᶜ).Connected := by
    refine hT.isTree.connected.induce_compl_singleton_of_degree_eq_one (v := ⟨z, hzT⟩) ?_
    simpa using hdeg
  have hacyc : (T.coe.induce ({(⟨z, hzT⟩ : T.verts)} : Set T.verts)ᶜ).IsAcyclic :=
    hT.isTree.isAcyclic.induce _
  have htree : (T.coe.induce ({(⟨z, hzT⟩ : T.verts)} : Set T.verts)ᶜ).IsTree := ⟨hconn, hacyc⟩
  have heq : {v : T.verts | v.val ∉ ({z} : Set V)} = ({(⟨z, hzT⟩ : T.verts)} : Set T.verts)ᶜ := by
    ext v; simp [Subtype.ext_iff]
  exact (Iso.isTree_iff ((T.coeDeleteVertsIso {z}).trans (induceEqIso T.coe heq))).2 htree

/-- **Regular downward monotonicity**: if `G` is a finite `r`-regular simple graph — i.e.
`G.IsRegularOfDegree r` — with `4 ≤ k ≤ Nat.card V` and `G.generalizedConnectivity k = r - 1`,
then `G.generalizedConnectivity (k - 1) = r - 1`. -/
theorem generalizedConnectivity_sub_one_eq_of_isRegularOfDegree [Finite V] [G.LocallyFinite]
    {r k : ℕ} (hreg : G.IsRegularOfDegree r) (hk4 : 4 ≤ k) (hkV : k ≤ Nat.card V)
    (hκ : G.generalizedConnectivity k = r - 1) :
    G.generalizedConnectivity (k - 1) = r - 1 := by
  classical
  have _ := Fintype.ofFinite V
  have hposV : 0 < Nat.card V := by omega
  have _ : Nonempty V := Nat.card_pos_iff.1 hposV |>.1
  obtain rfl | hr_pos := Nat.eq_zero_or_pos r
  · obtain ⟨S, hScard⟩ := exists_ncard_eq (by omega : k - 1 ≤ Nat.card V)
    obtain ⟨u, hu⟩ := Set.ncard_pos (Set.toFinite S) |>.1 (by omega)
    have hle : G.generalizedConnectivity (k - 1) ≤ G.degree u :=
      (G.generalizedConnectivity_le_localGeneralizedConnectivity hScard).trans
        (localGeneralizedConnectivity_le_degree (by omega) hu)
    rw [hreg.degree_eq u] at hle
    simpa using hle
  · have hle_pred : G.generalizedConnectivity (k - 1) ≤ r - 1 := by
      obtain ⟨u⟩ := ‹Nonempty V›
      obtain ⟨v, hadj⟩ := G.degree_pos_iff_exists_adj u |>.1 (hreg.degree_eq u ▸ hr_pos)
      exact generalizedConnectivity_le_degree_sub_one hadj (hreg.degree_eq u) (hreg.degree_eq v)
        (by omega) (by omega)
    have hge_pred : r - 1 ≤ G.generalizedConnectivity (k - 1) := by
      rw [le_generalizedConnectivity_iff (by omega : k - 1 ≤ Nat.card V)]
      intro S hScard
      have hne_univ : S ≠ Set.univ := by
        intro heq
        rw [heq, Set.ncard_univ] at hScard
        omega
      obtain ⟨z, hzS⟩ := Set.ne_univ_iff_exists_notMem S |>.1 hne_univ
      let S' : Set V := insert z S
      have hS'card : S'.ncard = k := by
        rw [Set.ncard_insert_of_notMem hzS (Set.toFinite S), hScard]
        omega
      have hkS' : r - 1 ≤ G.localGeneralizedConnectivity S' :=
        hκ ▸ G.generalizedConnectivity_le_localGeneralizedConnectivity hS'card
      obtain ⟨T, hT⟩ :=
        exists_isInternallyDisjointSteinerFamily_of_le (by omega : 2 ≤ S'.ncard) hkS'
      let m := r - 1
      have hdeg_ge_one (i : Fin m) : 1 ≤ (T i).degree z := by
        have hTi := hT.isSteinerTree i
        have hzT : z ∈ (T i).verts := hTi.subset_verts (Set.mem_insert z S)
        have hnt : (T i).verts.Nontrivial :=
          (nontrivial_of_two_le_ncard (by omega : 2 ≤ S'.ncard)).mono hTi.subset_verts
        by_contra! hlt
        have h0 : (T i).degree z = 0 := by omega
        exact hnt.not_subsingleton ((hTi.connected.preconnected.degree_zero_iff ⟨z, hzT⟩).1 h0)
      have hdeg_sum : ∑ i : Fin m, (T i).degree z ≤ r := by
        let Ezi : Fin m → Set (Sym2 V) := fun i ↦ (T i).edgeSet ∩ G.incidenceSet z
        have hEzi_card (i : Fin m) : (Ezi i).ncard = (T i).degree z :=
          ncard_incidenceSet_inter_subgraph_eq_degree z
        let Fzi : Fin m → Finset (Sym2 V) := fun i ↦ (Set.toFinite (Ezi i)).toFinset
        have hFzi_card (i : Fin m) : #(Fzi i) = (T i).degree z := by
          rw [← Set.ncard_coe_finset (s := Fzi i), Set.Finite.coe_toFinset]
          exact hEzi_card i
        have hFzi_disj : Pairwise fun i j ↦ Disjoint (Fzi i) (Fzi j) := fun i j hij ↦ by
          dsimp only
          rw [Finset.disjoint_left]
          intro e hei hej
          rw [Set.Finite.mem_toFinset] at hei hej
          exact Set.disjoint_left.1 (hT.disjoint_edgeSet hij) hei.1 hej.1
        have hFzi_sub (i : Fin m) : Fzi i ⊆ G.incidenceFinset z := fun e he ↦ by
          rw [Set.Finite.mem_toFinset] at he
          exact mem_incidenceFinset.2 he.2
        have hdeg_z : #(G.incidenceFinset z) = r := by
          rw [G.card_incidenceFinset_eq_degree z]
          convert hreg.degree_eq z
        calc ∑ i : Fin m, (T i).degree z
            = ∑ i : Fin m, #(Fzi i) := Finset.sum_congr rfl fun i _ ↦ (hFzi_card i).symm
          _ = #(Finset.univ.biUnion Fzi) :=
            (Finset.card_biUnion (fun i _ j _ hij ↦ hFzi_disj hij)).symm
          _ ≤ #(G.incidenceFinset z) :=
            Finset.card_le_card (Finset.biUnion_subset.2 fun i _ ↦ hFzi_sub i)
          _ = r := hdeg_z
      rw [le_localGeneralizedConnectivity_iff (by omega : 2 ≤ S.ncard)]
      by_cases hex : ∃ i₀ : Fin m, 2 ≤ (T i₀).degree z
      · obtain ⟨i₀, hi₀⟩ := hex
        have hdeg_other : ∀ j : Fin m, j ≠ i₀ → (T j).degree z = 1 := by
          intro j hji
          have hsub_sum : ∑ i : Fin m, ((T i).degree z - 1) ≤ 1 := by
            have h1 : ∑ i : Fin m, 1 = m := by simp
            have h2 : ∑ i : Fin m, ((T i).degree z - 1) + ∑ i : Fin m, 1 =
                ∑ i : Fin m, (T i).degree z := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hdeg_ge_one i)
            omega
          have hpair_le : ((T i₀).degree z - 1) + ((T j).degree z - 1) ≤
              ∑ i : Fin m, ((T i).degree z - 1) :=
            Finset.add_le_sum (f := fun i ↦ (T i).degree z - 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀) (Finset.mem_univ j) hji.symm
          have := hdeg_ge_one j
          omega
        let T' : Fin m → G.Subgraph := fun j ↦ if j = i₀ then T i₀ else (T j).deleteVerts {z}
        refine ⟨T', fun j ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩
        · by_cases hj : j = i₀
          · simp only [T', hj, ↓reduceIte]
            exact (hT.isSteinerTree i₀).mono_terminals (Set.subset_insert z S)
          · simp only [T', hj, ↓reduceIte]
            exact (hT.isSteinerTree j).deleteVerts_singleton_of_degree_eq_one hzS (hdeg_other j hj)
        · have hTij : (T i).verts ∩ (T j).verts = insert z S := hT.inter_verts_eq hij
          ext x
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀
          · exact absurd (hi.trans hj.symm) hij
          · subst hi
            simp only [T', ↓reduceIte, hj, Subgraph.deleteVerts_verts, Set.mem_inter_iff,
              Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨fun ⟨h1, h2, hne⟩ ↦ ?_, fun hx ↦ ?_⟩
            · exact (Set.mem_insert_iff.1 (hTij ▸ ⟨h1, h2⟩)).resolve_left hne
            · have h := hTij ▸ Set.mem_insert_of_mem z hx
              exact ⟨h.1, h.2, fun heq ↦ hzS (heq ▸ hx)⟩
          · subst hj
            simp only [T', hi, ↓reduceIte, Subgraph.deleteVerts_verts, Set.mem_inter_iff,
              Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨fun ⟨⟨h1, hne⟩, h2⟩ ↦ ?_, fun hx ↦ ?_⟩
            · exact (Set.mem_insert_iff.1 (hTij ▸ ⟨h1, h2⟩)).resolve_left hne
            · have h := hTij ▸ Set.mem_insert_of_mem z hx
              exact ⟨⟨h.1, fun heq ↦ hzS (heq ▸ hx)⟩, h.2⟩
          · simp only [T', hi, hj, ↓reduceIte, Subgraph.deleteVerts_verts, Set.mem_inter_iff,
              Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨fun ⟨⟨h1, hne⟩, h2, _⟩ ↦ ?_, fun hx ↦ ?_⟩
            · exact (Set.mem_insert_iff.1 (hTij ▸ ⟨h1, h2⟩)).resolve_left hne
            · have h := hTij ▸ Set.mem_insert_of_mem z hx
              exact ⟨⟨h.1, fun heq ↦ hzS (heq ▸ hx)⟩, h.2, fun heq ↦ hzS (heq ▸ hx)⟩
        · have hsub_i : (T' i).edgeSet ⊆ (T i).edgeSet := by
            by_cases hi : i = i₀
            · subst hi; simp [T']
            · simp only [T', hi, ↓reduceIte]
              exact Subgraph.edgeSet_mono (Subgraph.deleteVerts_le)
          have hsub_j : (T' j).edgeSet ⊆ (T j).edgeSet := by
            by_cases hj : j = i₀
            · subst hj; simp [T']
            · simp only [T', hj, ↓reduceIte]
              exact Subgraph.edgeSet_mono (Subgraph.deleteVerts_le)
          exact (hT.disjoint_edgeSet hij).mono hsub_i hsub_j
      · push Not at hex
        have hdeg_all (j : Fin m) : (T j).degree z = 1 := by
          have := hdeg_ge_one j
          have := hex j
          omega
        let T' : Fin m → G.Subgraph := fun j ↦ (T j).deleteVerts {z}
        refine ⟨T', fun j ↦ (hT.isSteinerTree j).deleteVerts_singleton_of_degree_eq_one hzS
            (hdeg_all j),
          fun i j hij ↦ ⟨?_, ?_⟩⟩
        · have hTij : (T i).verts ∩ (T j).verts = insert z S := hT.inter_verts_eq hij
          ext x
          simp only [T', Subgraph.deleteVerts_verts, Set.mem_inter_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          refine ⟨fun ⟨⟨h1, hne⟩, h2, _⟩ ↦ ?_, fun hx ↦ ?_⟩
          · exact (Set.mem_insert_iff.1 (hTij ▸ ⟨h1, h2⟩)).resolve_left hne
          · have h := hTij ▸ Set.mem_insert_of_mem z hx
            exact ⟨⟨h.1, fun heq ↦ hzS (heq ▸ hx)⟩, h.2, fun heq ↦ hzS (heq ▸ hx)⟩
        · exact (hT.disjoint_edgeSet hij).mono (Subgraph.edgeSet_mono Subgraph.deleteVerts_le)
            (Subgraph.edgeSet_mono Subgraph.deleteVerts_le)
    exact le_antisymm hle_pred hge_pred

end MainTheorems

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses on `K_3`, `K_4`, and `C_4` -/

section Witnesses

/-- On `K_3`, `generalizedConnectivity (⊤ : SimpleGraph (Fin 3)) 2 = 2`. -/
theorem generalizedConnectivity_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).generalizedConnectivity 2 = 2 := by
  have h := generalizedConnectivity_two_eq_vertexConnectivity (G := (⊤ : SimpleGraph (Fin 3)))
    (by simp)
  rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  norm_cast at h

/-- On `K_3`, `generalizedConnectivity (⊤ : SimpleGraph (Fin 3)) 3 = 1` (strict drop from `2`). -/
theorem generalizedConnectivity_top_fin_three_three :
    (⊤ : SimpleGraph (Fin 3)).generalizedConnectivity 3 = 1 := by
  have hle : (⊤ : SimpleGraph (Fin 3)).generalizedConnectivity 3 ≤ 1 := by
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have hdeg0 : (⊤ : SimpleGraph (Fin 3)).degree 0 = 2 := by simp
    have hdeg1 : (⊤ : SimpleGraph (Fin 3)).degree 1 = 2 := by simp
    exact generalizedConnectivity_le_degree_sub_one hadj hdeg0 hdeg1 le_rfl (by simp)
  have hge : 1 ≤ (⊤ : SimpleGraph (Fin 3)).generalizedConnectivity 3 :=
    connected_top.one_le_generalizedConnectivity (by norm_num) (by simp)
  omega

/-- On `K_4`, `generalizedConnectivity (⊤ : SimpleGraph (Fin 4)) 2 = 3`. -/
theorem generalizedConnectivity_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).generalizedConnectivity 2 = 3 := by
  have h := generalizedConnectivity_two_eq_vertexConnectivity (G := (⊤ : SimpleGraph (Fin 4)))
    (by simp)
  rw [vertexConnectivity_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  norm_cast at h

/-- On `K_4`, `generalizedConnectivity (⊤ : SimpleGraph (Fin 4)) 4 = 2`, realized by two
edge-disjoint spanning paths `0-1-2-3` and `1-3-0-2`. -/
theorem generalizedConnectivity_top_fin_four_four :
    (⊤ : SimpleGraph (Fin 4)).generalizedConnectivity 4 = 2 := by
  have hle : (⊤ : SimpleGraph (Fin 4)).generalizedConnectivity 4 ≤ 2 := by
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
    have hdeg0 : (⊤ : SimpleGraph (Fin 4)).degree 0 = 3 := by simp
    have hdeg1 : (⊤ : SimpleGraph (Fin 4)).degree 1 = 3 := by simp
    exact generalizedConnectivity_le_degree_sub_one hadj hdeg0 hdeg1 (by norm_num) (by simp)
  have hge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).generalizedConnectivity 4 := by
    rw [le_generalizedConnectivity_iff (by simp)]
    intro S hS
    have hSuniv : S = Set.univ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.ne_univ_iff_exists_notMem S |>.1 hne
      have hle' := Set.ncard_le_ncard (Set.subset_compl_singleton_iff.2 hx) (Set.toFinite _)
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at hle'
      omega
    subst hSuniv
    let p₀ : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
      Walk.cons (v := 1) (by decide) (Walk.cons (v := 2) (by decide)
        (Walk.cons (v := 3) (by decide) .nil))
    let p₁ : (⊤ : SimpleGraph (Fin 4)).Walk 1 2 :=
      Walk.cons (v := 3) (by decide) (Walk.cons (v := 0) (by decide)
        (Walk.cons (v := 2) (by decide) .nil))
    have hp₀ : p₀.IsPath := by
      rw [Walk.isPath_def]; decide
    have hp₁ : p₁.IsPath := by
      rw [Walk.isPath_def]; decide
    have hv₀ : p₀.toSubgraph.verts = Set.univ := by
      ext x; rw [Walk.mem_verts_toSubgraph]; fin_cases x <;> decide
    have hv₁ : p₁.toSubgraph.verts = Set.univ := by
      ext x; rw [Walk.mem_verts_toSubgraph]; fin_cases x <;> decide
    have hdisj_e : Disjoint p₀.toSubgraph.edgeSet p₁.toSubgraph.edgeSet := by
      rw [Set.disjoint_left]
      intro e he₀ he₁
      rw [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet] at he₀ he₁
      induction e using Sym2.ind with | _ a b =>
      fin_cases a <;> fin_cases b <;> revert he₀ he₁ <;> decide
    let T : Fin 2 → (⊤ : SimpleGraph (Fin 4)).Subgraph := ![p₀.toSubgraph, p₁.toSubgraph]
    have hinter : p₀.toSubgraph.verts ∩ p₁.toSubgraph.verts = Set.univ := by
      rw [hv₀, hv₁, Set.inter_univ]
    refine le_localGeneralizedConnectivity (by simp) (T := T) ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨hp₀.isTree_toSubgraph, hv₀.symm.subset⟩
      · exact ⟨hp₁.isTree_toSubgraph, hv₁.symm.subset⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨hinter, hdisj_e⟩
      · exact ⟨(Set.inter_comm _ _).trans hinter, hdisj_e.symm⟩
      · exact absurd rfl hij
  omega

/-- On `K_4`, `generalizedConnectivity (⊤ : SimpleGraph (Fin 4)) 3 = 2`, deduced from
`κ₄(K_4) = 2` via regular downward monotonicity. -/
theorem generalizedConnectivity_top_fin_four_three :
    (⊤ : SimpleGraph (Fin 4)).generalizedConnectivity 3 = 2 :=
  generalizedConnectivity_sub_one_eq_of_isRegularOfDegree (r := 3) (k := 4)
    (by simpa using IsRegularOfDegree.top (V := Fin 4)) (by norm_num) (by simp)
    generalizedConnectivity_top_fin_four_four

/-- On `C_4`, `generalizedConnectivity (cycleGraph 4) 2 = 2`. -/
theorem generalizedConnectivity_cycleGraph_four_two :
    (cycleGraph 4).generalizedConnectivity 2 = 2 := by
  have h := generalizedConnectivity_two_eq_vertexConnectivity (G := cycleGraph 4) (by simp)
  rw [isEnd_cycleGraph_four.1] at h
  norm_cast at h

/-- On `C_4`, `generalizedConnectivity (cycleGraph 4) 4 = 1`. -/
theorem generalizedConnectivity_cycleGraph_four_four :
    (cycleGraph 4).generalizedConnectivity 4 = 1 := by
  have hle : (cycleGraph 4).generalizedConnectivity 4 ≤ 1 := by
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    have hdeg0 : (cycleGraph 4).degree 0 = 2 := cycleGraph_degree_three_le
    have hdeg1 : (cycleGraph 4).degree 1 = 2 := cycleGraph_degree_three_le
    exact generalizedConnectivity_le_degree_sub_one hadj hdeg0 hdeg1 (by norm_num) (by simp)
  have hge : 1 ≤ (cycleGraph 4).generalizedConnectivity 4 :=
    (connected_cycleGraph_add_one (n := 3)).one_le_generalizedConnectivity (by norm_num) (by simp)
  omega

/-- On `C_4`, `generalizedConnectivity (cycleGraph 4) 3 = 1`, deduced from `κ₄(C_4) = 1` via
regular downward monotonicity. -/
theorem generalizedConnectivity_cycleGraph_four_three :
    (cycleGraph 4).generalizedConnectivity 3 = 1 :=
  generalizedConnectivity_sub_one_eq_of_isRegularOfDegree (r := 2) (k := 4)
    (fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)) (by norm_num) (by simp)
    generalizedConnectivity_cycleGraph_four_four

/-- On `C_4`, `componentConnectivity (cycleGraph 4) 2 = 2`. -/
theorem componentConnectivity_cycleGraph_four_two :
    (cycleGraph 4).componentConnectivity 2 = 2 := by
  have hne : cycleGraph 4 ≠ ⊤ := by simp [cycleGraph_eq_top_iff]
  rw [componentConnectivity_two_eq_vertexConnectivity_of_ne_top hne, isEnd_cycleGraph_four.1]

/-- On `C_4`, `componentConnectivity (cycleGraph 4) 3 = ⊤`. -/
theorem componentConnectivity_cycleGraph_four_three :
    (cycleGraph 4).componentConnectivity 3 = ⊤ := by
  rw [← top_le_iff, le_componentConnectivity_iff]
  intro S hS
  exfalso
  by_cases hlt : S.encard < 2
  · have hconn2 : (cycleGraph 4).IsVertexConnected 2 :=
      (isVertexConnected_iff_le_vertexConnectivity 2).2 isEnd_cycleGraph_four.1.symm.le
    have hpre : ((cycleGraph 4).induce Sᶜ).Preconnected := (isVertexConnected_iff.1 hconn2).2 hlt
    have hsub : Subsingleton ((cycleGraph 4).induce Sᶜ).ConnectedComponent :=
      hpre.subsingleton_connectedComponent
    have hcard : ENat.card ((cycleGraph 4).induce Sᶜ).ConnectedComponent ≤ 1 := ENat.card_le_one
    have := hS.trans hcard
    norm_num at this
  · push Not at hlt
    have hsum : S.encard + Sᶜ.encard = 4 := by
      rw [Set.encard_add_encard_compl, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      norm_cast
    have hcompl : Sᶜ.encard ≤ 2 := by
      cases hSc : S.encard with
      | top => rw [hSc, top_add] at hsum; cases hsum
      | coe a =>
        rw [hSc] at hlt hsum
        cases hCc : Sᶜ.encard with
        | top => rw [hCc, add_top] at hsum; cases hsum
        | coe b =>
          rw [hCc] at hsum
          norm_cast at hlt hsum
          exact_mod_cast (by omega : b ≤ 2)
    have hle := (enatCard_connectedComponent_le_enatCard ((cycleGraph 4).induce Sᶜ)).trans
      ((ENat.card_coe_set_eq Sᶜ).le.trans hcompl)
    have := hS.trans hle
    norm_num at this

end Witnesses

end SimpleGraph
