/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Even Multigraphs, Veblen's Cycle Decomposition, and Euler's Trail Theorems

This module develops even multigraphs (`Graph.IsEven`), active-connectivity
(`Graph.IsActiveConnected`), and Eulerian trails (`Graph.Walk.IsEulerianTrail`,
`Graph.HasEulerianCircuit`), establishes the equivalence of evenness, even edge cuts, and even
bonds together with Veblen's cycle-decomposition theorem and the Euler--Hierholzer closed and open
trail theorems, and resolves the Seven Bridges of Königsberg (`Graph.koenigsbergGraph`).

## Main declarations

* `Graph.IsEven`, `Graph.activeVertexSet`, `Graph.IsActiveConnected`: evenness and active
  connectivity of multigraphs.
* `Graph.Walk.IsEulerianTrail`, `Graph.Walk.IsEulerianCircuit`, `Graph.HasEulerianCircuit`:
  Eulerian trails and Eulerian circuits.
* `Graph.isEven_iff_forall_even_ncard_edgeCut`, `Graph.isEven_iff_forall_isBond_even_ncard`,
  `Graph.tfae_isEven_edgeCut_isBond`, `Graph.IsEven.deleteEdges_edges_of_isTrail`: cut/bond parity
  and closed-trail deletion permanence.
* `Graph.isEven_iff_exists_cycle_decomposition`, `Graph.tfae_isEven_veblen`: Veblen's cycle
  decomposition theorem.
* `Graph.hasEulerianCircuit_iff`, `Graph.Connected.exists_isEulerianTrail_self_iff`,
  `Graph.exists_isEulerianTrail_iff_of_ne`: Euler--Hierholzer trail theorems.
* `Graph.koenigsbergGraph`, `Graph.not_isEulerianTrail_koenigsbergGraph`: Seven Bridges of
  Königsberg and Eulerian trail impossibility.

## References

* Mateja Šajna, Andrew Wagner, *Covering hypergraphs are eulerian*, arXiv:2101.04561 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Set Function symmDiff
open scoped Graph Sym2

universe u v u' v'

namespace Graph

/-! ### Even Multigraphs, Active Connectivity, and Eulerian Trails -/

section Definitions

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- `G` is even if every `x ∈ V(G)` has finite incidence set and even degree `G.degree x`. -/
def IsEven (G : Graph α β) : Prop := ∀ x ∈ V(G), (G.incidenceSet x).Finite ∧ Even (G.degree x)

/-- Unfolding characterization of `Graph.IsEven`. -/
theorem isEven_def (G : Graph α β) :
    G.IsEven ↔ ∀ x ∈ V(G), (G.incidenceSet x).Finite ∧ Even (G.degree x) := Iff.rfl

/-- For `[Finite E(G)]`, `G.IsEven` holds iff every actual vertex has even degree. -/
theorem isEven_iff_forall_even_degree [Finite E(G)] :
    G.IsEven ↔ ∀ x ∈ V(G), Even (G.degree x) :=
  ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨G.finite_incidenceSet x, h x hx⟩⟩

/-- Every edgeless multigraph `Graph.noEdge X β` is even. -/
@[simp] theorem isEven_noEdge (X : Set α) : (Graph.noEdge X β).IsEven :=
  fun _ _ ↦ ⟨by simp, by rw [degree_noEdge]; exact Even.zero⟩

/-- The empty multigraph `⊥` is even. -/
theorem isEven_bot : (⊥ : Graph α β).IsEven :=
  noEdge_empty (α := α) (β := β) ▸ isEven_noEdge ∅

private theorem Iso.isEven_of_symm {α₁ : Type*} {β₁ : Type*} {α₂ : Type*} {β₂ : Type*}
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (Φ : G₁.Iso G₂) (h₂ : G₂.IsEven) : G₁.IsEven :=
  fun x hx ↦ let ⟨hf, he⟩ := h₂ (Φ.vertexEquiv ⟨x, hx⟩) (Φ.vertexEquiv ⟨x, hx⟩).property
    ⟨(Φ.incidenceSetEquiv ⟨x, hx⟩).finite_iff.mpr hf, Φ.degree_eq ⟨x, hx⟩ ▸ he⟩

/-- Multigraph isomorphism invariance of `Graph.IsEven`. -/
theorem Iso.isEven_iff (Φ : G.Iso H) : H.IsEven ↔ G.IsEven :=
  ⟨Φ.isEven_of_symm, Φ.symm.isEven_of_symm⟩

/-- The active vertex set `{x ∈ V(G) | (G.incidenceSet x).Nonempty}` of non-isolated vertices. -/
def activeVertexSet (G : Graph α β) : Set α := {x ∈ V(G) | (G.incidenceSet x).Nonempty}

/-- Unfolding characterization of `Graph.activeVertexSet`. -/
theorem activeVertexSet_def (G : Graph α β) :
    G.activeVertexSet = {x ∈ V(G) | (G.incidenceSet x).Nonempty} := (rfl)

/-- A vertex `x` belongs to `G.activeVertexSet` if and only if its incidence set is nonempty. -/
@[simp, grind =] theorem mem_activeVertexSet_iff {x : α} :
    x ∈ G.activeVertexSet ↔ (G.incidenceSet x).Nonempty :=
  ⟨And.right, fun ⟨e, he⟩ ↦ ⟨he.vertex_mem, e, he⟩⟩

/-- Every active vertex of `G` is an actual vertex of `G`. -/
theorem activeVertexSet_subset_vertexSet (G : Graph α β) : G.activeVertexSet ⊆ V(G) :=
  fun _ hx ↦ hx.1

/-- An edgeless multigraph `Graph.noEdge X β` has no active vertices. -/
@[simp] theorem activeVertexSet_noEdge (X : Set α) : (Graph.noEdge X β).activeVertexSet = ∅ :=
  eq_empty_of_forall_notMem fun _ ↦ by simp

/-- Active-vertex set is monotone under subgraph inclusion. -/
theorem activeVertexSet_mono {G₁ G₂ : Graph α β} (hle : G₁ ≤ G₂) :
    G₁.activeVertexSet ⊆ G₂.activeVertexSet :=
  fun _ hx ↦ let ⟨e, he⟩ := mem_activeVertexSet_iff.mp hx
    mem_activeVertexSet_iff.mpr ⟨e, he.mono hle⟩

/-- `G` is active-connected if any two active vertices are mutually reachable in `G`. -/
def IsActiveConnected (G : Graph α β) : Prop :=
  ∀ ⦃x⦄, x ∈ G.activeVertexSet → ∀ ⦃y⦄, y ∈ G.activeVertexSet → G.Reachable x y

/-- Unfolding characterization of `Graph.IsActiveConnected`. -/
theorem isActiveConnected_def (G : Graph α β) :
    G.IsActiveConnected ↔
      ∀ ⦃x⦄, x ∈ G.activeVertexSet → ∀ ⦃y⦄, y ∈ G.activeVertexSet → G.Reachable x y := Iff.rfl

/-- Every connected multigraph is active-connected. -/
theorem Connected.isActiveConnected (hG : G.Connected) : G.IsActiveConnected :=
  fun _ hx _ hy ↦ hG.reachable (G.activeVertexSet_subset_vertexSet hx)
    (G.activeVertexSet_subset_vertexSet hy)

/-- Every edgeless multigraph `Graph.noEdge X β` is vacuously active-connected. -/
@[simp] theorem isActiveConnected_noEdge (X : Set α) : (Graph.noEdge X β).IsActiveConnected :=
  fun _ hx ↦ by simp at hx

/-- `p` is an Eulerian trail of `G` if `p` is a trail and every `e ∈ E(G)` lies in `p.edges`. -/
def Walk.IsEulerianTrail {u v : α} (p : G.Walk u v) : Prop :=
  p.IsTrail ∧ ∀ ⦃e : β⦄, e ∈ E(G) → e ∈ p.edges

/-- Unfolding characterization of `Graph.Walk.IsEulerianTrail`. -/
theorem Walk.isEulerianTrail_def {u v : α} (p : G.Walk u v) :
    p.IsEulerianTrail ↔ p.IsTrail ∧ ∀ ⦃e : β⦄, e ∈ E(G) → e ∈ p.edges := Iff.rfl

/-- `p` is an Eulerian trail of `G` iff `p` is a trail and `{e | e ∈ p.edges} = E(G)`. -/
theorem Walk.isEulerianTrail_iff_setOf_mem_edges_eq {u v : α} (p : G.Walk u v) :
    p.IsEulerianTrail ↔ p.IsTrail ∧ {e | e ∈ p.edges} = E(G) := by
  rw [Walk.isEulerianTrail_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ Subset.antisymm (fun _ he ↦ p.edges_subset_edgeSet he) h,
    fun h _ he ↦ by rwa [← h] at he⟩

/-- Reversing an Eulerian trail from `u` to `v` yields an Eulerian trail from `v` to `u`. -/
theorem Walk.IsEulerianTrail.reverse {u v : α} {p : G.Walk u v} (hp : p.IsEulerianTrail) :
    p.reverse.IsEulerianTrail :=
  ⟨(Walk.isTrail_reverse p).mpr hp.1, fun _ he ↦ by simpa [Walk.edges_reverse] using hp.2 he⟩

/-- Copying a walk along endpoint equalities preserves the Eulerian-trail property. -/
@[simp] theorem Walk.isEulerianTrail_copy {u v u' v' : α} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsEulerianTrail ↔ p.IsEulerianTrail := by subst hu; subst hv; simp

/-- `p : G.Walk u u` is an Eulerian circuit of `G` if `u ∈ V(G)` and `p.IsEulerianTrail`. -/
def Walk.IsEulerianCircuit {u : α} (p : G.Walk u u) : Prop := u ∈ V(G) ∧ p.IsEulerianTrail

/-- Unfolding characterization of `Graph.Walk.IsEulerianCircuit`. -/
theorem Walk.isEulerianCircuit_def {u : α} (p : G.Walk u u) :
    p.IsEulerianCircuit ↔ u ∈ V(G) ∧ p.IsEulerianTrail := Iff.rfl

/-- `G` admits an Eulerian circuit if some `u ∈ V(G)` has a closed Eulerian trail in `G`. -/
def HasEulerianCircuit (G : Graph α β) : Prop := ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail

/-- Unfolding characterization of `Graph.HasEulerianCircuit`. -/
theorem hasEulerianCircuit_def (G : Graph α β) :
    G.HasEulerianCircuit ↔ ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsEulerianTrail := Iff.rfl

/-- Equivalence between `G.HasEulerianCircuit` and existence of `Walk.IsEulerianCircuit`. -/
theorem hasEulerianCircuit_iff_exists_isEulerianCircuit (G : Graph α β) :
    G.HasEulerianCircuit ↔ ∃ (u : α) (p : G.Walk u u), p.IsEulerianCircuit := by
  simp only [HasEulerianCircuit, Walk.IsEulerianCircuit, exists_and_left]

end Definitions

/-! ### Cut-Parity, Bond-Parity, and Cycle-Deletion Permanence of Even Multigraphs -/

section CutBondParity

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem exists_isBond_subset_of_isEdgeCut [Finite E(G)] {F : Set β}
    (hF : G.IsEdgeCut F) (hne : F.Nonempty) : ∃ B ⊆ F, G.IsBond B := by
  generalize hn : F.ncard = n
  induction n using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hbond : G.IsBond F
    · exact ⟨F, Subset.rfl, hbond⟩
    · obtain ⟨C, hCF, hCcut, hCne⟩ := (not_minimal_iff_exists_lt ⟨hF, hne⟩).mp hbond
      have hlt := hn ▸ Set.ncard_lt_ncard hCF ((Set.toFinite E(G)).subset hF.subset_edgeSet)
      obtain ⟨B, hBC, hB⟩ := ih C.ncard hlt hCcut hCne rfl
      exact ⟨B, hBC.trans hCF.subset, hB⟩

/-- **Even Multigraphs vs. Even Edge Cuts**: `G.IsEven` iff every `G.edgeCut S` is even. -/
theorem isEven_iff_forall_even_ncard_edgeCut [Finite V(G)] [Finite E(G)] :
    G.IsEven ↔ ∀ S : Set α, Even (G.edgeCut S).ncard := by
  rw [G.isEven_iff_forall_even_degree]
  refine ⟨fun h S ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmod := G.ncard_inter_vertexSet_odd_degree_modEq_ncard_edgeCut S
    have hemp : {x ∈ S ∩ V(G) | Odd (G.degree x)} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨⟨_, hxV⟩, hodd⟩ ↦ (Nat.not_odd_iff_even.mpr (h x hxV)) hodd
    rw [hemp, ncard_empty] at hmod
    exact Nat.even_iff.mpr hmod.symm
  · have hdeg := G.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut (S := {x})
      (by simpa using hx)
    rw [Finset.sum_singleton, Finset.coe_singleton] at hdeg
    exact hdeg ▸ (even_two_mul _).add (h {x})

/-- **Even Multigraphs vs. Even Bonds**: `G.IsEven` iff every bond `B` has even cardinality. -/
theorem isEven_iff_forall_isBond_even_ncard [Finite V(G)] [Finite E(G)] :
    G.IsEven ↔ ∀ ⦃B : Set β⦄, G.IsBond B → Even B.ncard := by
  rw [G.isEven_iff_forall_even_ncard_edgeCut]
  refine ⟨fun h B hB ↦ let ⟨S, hS⟩ := isEdgeCut_iff.mp hB.isEdgeCut; hS ▸ h S, fun h S ↦ ?_⟩
  have hfinE : ∀ ⦃F : Set β⦄, G.IsEdgeCut F → F.Finite :=
    fun _ hF ↦ (Set.toFinite E(G)).subset hF.subset_edgeSet
  suffices ∀ (n : ℕ) (F : Set β), G.IsEdgeCut F → F.ncard = n → Even n from
    this (G.edgeCut S).ncard (G.edgeCut S) (G.isEdgeCut_edgeCut S) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF hn
    rcases F.eq_empty_or_nonempty with rfl | hne
    · subst hn; simp
    · obtain ⟨B, hBF, hB⟩ := exists_isBond_subset_of_isEdgeCut hF hne
      have hFfin : F.Finite := hfinE hF
      have hpos : 0 < B.ncard := (Set.ncard_pos (hFfin.subset hBF)).mpr hB.nonempty
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hBF hFfin
      have hcut_sdiff : G.IsEdgeCut (F \ B) :=
        (symmDiff_of_ge hBF).symm ▸ hF.symmDiff hB.isEdgeCut
      have heven_sdiff : Even (F \ B).ncard := ih (F \ B).ncard (by omega) (F \ B) hcut_sdiff rfl
      exact (show n = (F \ B).ncard + B.ncard by omega) ▸ heven_sdiff.add (h hB)

/-- **Cut-Parity and Bond-Parity Characterization (`TFAE`)**: for finite `V(G)` and `E(G)`,
`G.IsEven`, evenness of all edge cuts, and evenness of all bonds are equivalent. -/
theorem tfae_isEven_edgeCut_isBond [Finite V(G)] [Finite E(G)] :
    List.TFAE [G.IsEven, ∀ S : Set α, Even (G.edgeCut S).ncard,
      ∀ ⦃B : Set β⦄, G.IsBond B → Even B.ncard] := by
  tfae_have 1 ↔ 2 := G.isEven_iff_forall_even_ncard_edgeCut
  tfae_have 1 ↔ 3 := G.isEven_iff_forall_isBond_even_ncard
  tfae_finish

/-- A finite even multigraph has no bridges. -/
theorem IsEven.not_isBridge [Finite V(G)] [Finite E(G)] (hG : G.IsEven) (e : β) :
    ¬ G.IsBridge e := fun hb ↦ Nat.not_even_one <| ncard_singleton e ▸
  G.isEven_iff_forall_isBond_even_ncard.mp hG hb.isBond_singleton

/-- Every finite even multigraph with at least one edge contains a cycle. -/
theorem IsEven.exists_isCycle_of_nonempty [Finite V(G)] [Finite E(G)] (hG : G.IsEven)
    (hne : E(G).Nonempty) : ∃ u ∈ V(G), ∃ c : G.Walk u u, c.IsCycle := by
  obtain ⟨e, he⟩ := hne
  have hnb := (isBridge_iff_forall_cycle_notMem he).not.mp (hG.not_isBridge e); push Not at hnb
  obtain ⟨u, c, hc, _⟩ := hnb
  exact ⟨u, c.support_subset_vertexSet_of_pos
    (Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Walk.length_eq_zero_iff.mp h0)) u c.start_mem_support,
    c, hc⟩

/-- Deleting the edges of any closed trail in a finite even multigraph preserves `IsEven`. -/
theorem IsEven.deleteEdges_edges_of_isTrail [Finite V(G)] [Finite E(G)] (hG : G.IsEven)
    {u : α} {q : G.Walk u u} (hq : q.IsTrail) :
    (G.deleteEdges {e | e ∈ q.edges}).IsEven := by
  have _ : Finite V(G.deleteEdges {e | e ∈ q.edges}) := by
    rw [vertexSet_deleteEdges]; infer_instance
  have _ : Finite E(G.deleteEdges {e | e ∈ q.edges}) :=
    (Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono
  rw [isEven_iff_forall_even_ncard_edgeCut]
  intro S
  rw [G.edgeCut_deleteEdges]
  have hfinCut : (G.edgeCut S).Finite := (Set.toFinite E(G)).subset G.edgeCut_subset_edgeSet
  have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.edgeCut S) {e | e ∈ q.edges} hfinCut
  obtain ⟨k, hk⟩ := G.isEven_iff_forall_even_ncard_edgeCut.mp hG S
  obtain ⟨m, hm⟩ := inter_comm (G.edgeCut S) {e | e ∈ q.edges} ▸
    hq.even_ncard_setOf_mem_edges_inter_edgeCut S
  exact ⟨k - m, by omega⟩

/-- Deleting the edges of any cycle in a finite even multigraph preserves `IsEven`. -/
theorem IsEven.deleteEdges_edges_of_isCycle [Finite V(G)] [Finite E(G)] (hG : G.IsEven)
    {u : α} {c : G.Walk u u} (hc : c.IsCycle) :
    (G.deleteEdges {e | e ∈ c.edges}).IsEven :=
  hG.deleteEdges_edges_of_isTrail hc.isTrail

end CutBondParity

/-! ### Veblen's Cycle-Decomposition Theorem -/

section Veblen

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Veblen's Cycle-Decomposition Theorem**: a finite multigraph `G` is even if and only if its
edge set `E(G)` admits a partition into pairwise disjoint edge sets of cycles in `G`. -/
theorem isEven_iff_exists_cycle_decomposition [Finite V(G)] [Finite E(G)] :
    G.IsEven ↔
      ∃ (k : ℕ) (C : Fin k → Set β),
        Pairwise (Disjoint on C) ∧ (⋃ i, C i) = E(G) ∧
          ∀ i, ∃ u ∈ V(G), ∃ c : G.Walk u u, c.IsCycle ∧ {e | e ∈ c.edges} = C i := by
  refine ⟨fun hG ↦ ?_, fun ⟨k, C, hdisj, hcov, hcyc⟩ ↦ ?_⟩
  · suffices ∀ (n : ℕ) (H : Graph α β), H ≤s G → H.IsEven → E(H).ncard = n →
        ∃ (k : ℕ) (C : Fin k → Set β),
          Pairwise (Disjoint on C) ∧ (⋃ i, C i) = E(H) ∧
            ∀ i, ∃ u ∈ V(H), ∃ c : H.Walk u u, c.IsCycle ∧ {e | e ∈ c.edges} = C i from
      this E(G).ncard G IsSpanningSubgraph.rfl hG rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hHG hHeven hn
      have _ : Finite V(H) := hHG.vertexSet_eq.symm ▸ inferInstance
      have _ : Finite E(H) := (Set.toFinite E(G)).subset hHG.le.edgeSet_mono
      rcases E(H).eq_empty_or_nonempty with hemp | hne
      · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp [hemp], fun i ↦ Fin.elim0 i⟩
      · obtain ⟨u, hu, c, hc⟩ := hHeven.exists_isCycle_of_nonempty hne
        let C₀ : Set β := {e | e ∈ c.edges}
        have hC₀_sub : C₀ ⊆ E(H) := fun _ he ↦ c.edges_subset_edgeSet he
        have hc_pos := Nat.pos_of_ne_zero fun h0 ↦ hc.not_nil (Walk.length_eq_zero_iff.mp h0)
        obtain ⟨e₀, he₀⟩ := List.exists_mem_of_length_pos (c.length_edges.symm ▸ hc_pos)
        have hEH_fin : E(H).Finite := Set.toFinite E(H)
        have hC₀_pos : 0 < C₀.ncard := (Set.ncard_pos (hEH_fin.subset hC₀_sub)).mpr ⟨e₀, he₀⟩
        let H' := H.deleteEdges C₀
        have hadd : E(H').ncard + C₀.ncard = E(H).ncard :=
          edgeSet_deleteEdges H C₀ ▸ Set.ncard_sdiff_add_ncard_of_subset hC₀_sub hEH_fin
        obtain ⟨k, C', hdisj', hcov', hcyc'⟩ := ih E(H').ncard (by omega) H'
          ((H.deleteEdges_isSpanningSubgraph C₀).trans hHG)
          (hHeven.deleteEdges_edges_of_isCycle hc) rfl
        let C : Fin (k + 1) → Set β := @Fin.cons k (fun _ ↦ Set β) C₀ C'
        refine ⟨k + 1, C, ?_, ?_, ?_⟩
        · have hdisj₀ : ∀ j', Disjoint C₀ (C' j') := fun j' ↦ disjoint_left.mpr fun e he₀' hej ↦
            (edgeSet_deleteEdges H C₀ ▸ (hcov' ▸ mem_iUnion.mpr ⟨j', hej⟩ : e ∈ E(H'))).2 he₀'
          intro i j hij
          refine Fin.cases (motive := fun i ↦ ∀ j, i ≠ j → Disjoint (C i) (C j))
            (fun j hj ↦ Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ hdisj₀ j') j hj)
            (fun i' j hj ↦ Fin.cases (fun _ ↦ (hdisj₀ i').symm)
              (fun j' hij' ↦ hdisj' fun h ↦ hij' (congrArg Fin.succ h)) j hj) i j hij
        · have hiU : (⋃ i, C i) = C₀ ∪ ⋃ j, C' j := by
            ext x; simp only [C, mem_iUnion, mem_union]
            exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases .inl (fun j hj ↦ .inr ⟨j, hj⟩) i hi,
              fun hx ↦ hx.elim (fun hx₀ ↦ ⟨0, hx₀⟩) (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩)⟩
          rw [hiU, hcov']
          ext e; simp only [H', edgeSet_deleteEdges, mem_union, mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun he ↦ hC₀_sub he) And.left,
            fun he ↦ by by_cases h : e ∈ C₀ <;> [exact .inl h; exact .inr ⟨he, h⟩]⟩
        · intro i
          refine Fin.cases ⟨u, hu, c, hc, rfl⟩ (fun j ↦ ?_) i
          obtain ⟨w, hw, c', hc', heq'⟩ := hcyc' j
          have hle : H' ≤ H := deleteEdges_le
          exact ⟨w, hle.vertexSet_mono hw, c'.mapLe hle, (Walk.isCycle_mapLe hle c').mpr hc',
            by simpa only [C, Fin.cons_succ, Walk.edges_mapLe_eq_edges] using heq'⟩
  · rw [G.isEven_iff_forall_even_ncard_edgeCut]
    classical
    cases nonempty_fintype E(G)
    intro S
    let A : Fin k → Finset E(G) := fun i ↦
      Finset.univ.filter fun e : E(G) ↦ e.val ∈ C i ∩ G.edgeCut S
    have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) A := fun _ _ _ _ hij ↦
      Finset.disjoint_left.mpr fun _ hei hej ↦
        (disjoint_left.mp (hdisj hij)) (Finset.mem_filter.mp hei).2.1
          (Finset.mem_filter.mp hej).2.1
    have hnc (T : Set β) (hT : T ⊆ E(G)) : {e : E(G) | e.val ∈ T}.ncard = T.ncard :=
      (Set.ncard_subtype (fun x ↦ x ∈ E(G)) T).trans (congrArg Set.ncard (inter_eq_left.mpr hT))
    have hcut_eq : (G.edgeCut S).ncard = (Finset.univ.biUnion A).card := by
      rw [← hnc _ G.edgeCut_subset_edgeSet, ← Set.ncard_coe_finset]
      refine congrArg Set.ncard (Set.ext fun e ↦ ?_)
      simp only [Finset.coe_biUnion, Finset.coe_univ, mem_iUnion, mem_univ, exists_true_left,
        Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff,
        mem_ofPred_eq]
      exact ⟨fun heS ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ e.property); ⟨i, hi, heS⟩,
        fun ⟨_, _, heS⟩ ↦ heS⟩
    rw [hcut_eq, Finset.card_biUnion hA_disj]
    have heven_term : ∀ i : Fin k, Even (A i).card := fun i ↦ by
      obtain ⟨_, _, c, hc, hCi⟩ := hcyc i
      have hAi : (A i).card = (C i ∩ G.edgeCut S).ncard := by
        rw [← hnc _ (inter_subset_right.trans G.edgeCut_subset_edgeSet), ← Set.ncard_coe_finset]
        exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [A])
      rw [hAi, ← hCi]; exact hc.even_ncard_setOf_mem_edges_inter_edgeCut S
    clear hA_disj hcut_eq
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => exact Even.zero
    | insert i s hi ihs => rw [Finset.sum_insert hi]; exact (heven_term i).add ihs

/-- **Veblen's Cycle-Decomposition Theorem (`TFAE`)**: for finite `V(G)` and `E(G)`, `G.IsEven`,
evenness of all edge cuts, and cycle partitionability of `E(G)` are equivalent. -/
theorem tfae_isEven_veblen [Finite V(G)] [Finite E(G)] :
    List.TFAE [G.IsEven, ∀ S : Set α, Even (G.edgeCut S).ncard,
      ∃ (k : ℕ) (C : Fin k → Set β), Pairwise (Disjoint on C) ∧ (⋃ i, C i) = E(G) ∧
        ∀ i, ∃ u ∈ V(G), ∃ c : G.Walk u u, c.IsCycle ∧ {e | e ∈ c.edges} = C i] := by
  tfae_have 1 ↔ 2 := G.isEven_iff_forall_even_ncard_edgeCut
  tfae_have 1 ↔ 3 := G.isEven_iff_exists_cycle_decomposition
  tfae_finish

end Veblen

/-! ### Euler--Hierholzer Closed and Open Trail Theorems -/

section EulerHierholzer

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem rotate_closed_isTrail [DecidableEq α] {u y : α} {p : G.Walk u u}
    (hp : p.IsTrail) (hy : y ∈ p.support) :
    let p' := (p.dropUntil y hy).append (p.takeUntil y hy)
    p'.IsTrail ∧ p'.edges.Perm p.edges ∧ p'.length = p.length := by
  have he := congrArg Walk.edges (p.takeUntil_append_dropUntil hy).symm
  rw [Walk.edges_append] at he
  have hp' : ((p.dropUntil y hy).append (p.takeUntil y hy)).edges.Perm p.edges := by
    rw [Walk.edges_append]; exact List.perm_append_comm.trans (he ▸ List.Perm.refl _)
  exact ⟨(Walk.isTrail_def _).mpr (hp'.nodup_iff.mpr ((Walk.isTrail_def p).mp hp)), hp',
    by rw [← Walk.length_edges, ← Walk.length_edges, hp'.length_eq]⟩

private theorem isTrail_append_of_disjoint {x y z : α} {p₁ : G.Walk x y} {p₂ : G.Walk y z}
    (h₁ : p₁.IsTrail) (h₂ : p₂.IsTrail) (hd : List.Disjoint p₁.edges p₂.edges) :
    (p₁.append p₂).IsTrail :=
  (Walk.isTrail_def _).mpr <| Walk.edges_append p₁ p₂ ▸
    List.Nodup.append ((Walk.isTrail_def p₁).mp h₁) ((Walk.isTrail_def p₂).mp h₂) hd

private theorem length_le_ncard_edgeSet_of_isTrail [Finite E(G)] {u v : α} {p : G.Walk u v}
    (hp : p.IsTrail) : p.length ≤ E(G).ncard := by
  have hsub : {e | e ∈ p.edges} ⊆ E(G) := fun _ he ↦ p.edges_subset_edgeSet he
  have hle := Set.ncard_le_ncard hsub (Set.toFinite E(G))
  have hcard : {e | e ∈ p.edges}.ncard = p.length := by
    classical
    have heq : (p.edges.toFinset : Set β) = {e | e ∈ p.edges} := by ext; simp
    rw [← heq, Set.ncard_coe_finset, List.card_toFinset,
      List.dedup_eq_self.mpr ((Walk.isTrail_def p).mp hp), p.length_edges]
  omega

private def adjoinEdge (G : Graph α β) (u v : α) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    Graph α (Option β) where
  vertexSet := V(G)
  edgeSet := (some '' E(G)) ∪ {none}
  IsLink o x y := o.casesOn ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) fun e ↦ G.IsLink e x y
  isLink_symm o _ := o.casesOn
    { symm _ _ h := h.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩) }
    fun _ ↦ { symm _ _ h := h.symm }
  eq_or_eq_of_isLink_of_isLink o := o.casesOn
    (by rintro _ _ _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp)
    fun _ _ _ _ _ h1 h2 ↦ h1.left_eq_or_eq h2
  edge_mem_iff_exists_isLink o := o.casesOn
    (by simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false,
          mem_singleton_iff, or_true, true_iff]; exact ⟨u, v, .inl ⟨rfl, rfl⟩⟩)
    fun e ↦ by simp [G.edge_mem_iff_exists_isLink e]
  left_mem_of_isLink o := o.casesOn
    (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption)
    fun _ _ _ h ↦ h.left_mem

private theorem adjoinEdge_isLink_some {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G))
    (e : β) (x y : α) : (adjoinEdge G u v hu hv).IsLink (some e) x y ↔ G.IsLink e x y := Iff.rfl

private theorem adjoinEdge_inc_none {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) (x : α) :
    (adjoinEdge G u v hu hv).Inc none x ↔ x = u ∨ x = v := by
  simp only [Inc, adjoinEdge]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun hx ↦ .inl hx.1) (fun hx ↦ .inr hx.1), ?_⟩
  rintro (rfl | rfl); exacts [⟨v, .inl ⟨rfl, rfl⟩⟩, ⟨u, .inr ⟨rfl, rfl⟩⟩]

private theorem adjoinEdge_not_isLoopAt_none {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G))
    (huv : u ≠ v) (x : α) : ¬ (adjoinEdge G u v hu hv).IsLoopAt none x := by
  simp only [IsLoopAt, adjoinEdge]; rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> [exact huv h; exact huv h.symm]

private theorem adjoinEdge_degree [Finite E(G)] [DecidableEq α] {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) (huv : u ≠ v) (x : α) :
    (adjoinEdge G u v hu hv).degree x =
      G.degree x + if x = u ∨ x = v then 1 else 0 := by
  let G' := adjoinEdge G u v hu hv
  let _ : Finite E(G') :=
    ((Set.toFinite E(G) |>.image some).union (finite_singleton none)).to_subtype
  have hloop : G'.loopSet x = some '' G.loopSet x := by
    ext (_ | e)
    · simp [G', adjoinEdge_not_isLoopAt_none hu hv huv]
    · exact ⟨fun h ↦ ⟨e, h, rfl⟩, fun ⟨_, hf, heq⟩ ↦ Option.some.inj heq ▸ hf⟩
  have hsome_inc (e : β) : G'.Inc (some e) x ↔ G.Inc e x := Iff.rfl
  rw [G'.degree_eq_ncard_add_ncard (G'.finite_incidenceSet x),
    G.degree_eq_ncard_add_ncard (G.finite_incidenceSet x), hloop,
    Set.ncard_image_of_injective _ (Option.some_injective β)]
  split_ifs with hxuv
  · have hinc : G'.incidenceSet x = insert none (some '' G.incidenceSet x) := by
      ext (_ | e) <;> simp [G', adjoinEdge_inc_none, hsome_inc, hxuv]
    rw [hinc, Set.ncard_insert_of_notMem (by simp) ((G.finite_incidenceSet x).image some),
      Set.ncard_image_of_injective _ (Option.some_injective β)]; omega
  · have hinc : G'.incidenceSet x = some '' G.incidenceSet x := by
      ext (_ | e) <;> simp [G', adjoinEdge_inc_none, hsome_inc, hxuv]
    rw [hinc, Set.ncard_image_of_injective _ (Option.some_injective β), add_zero]

private def liftWalkAdjoinEdge {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    {x y : α} → G.Walk x y → (adjoinEdge G u v hu hv).Walk x y
  | _, _, .nil => .nil
  | _, _, .cons e h p =>
      .cons (some e) ((adjoinEdge_isLink_some hu hv e _ _).mpr h) (liftWalkAdjoinEdge hu hv p)

private theorem edges_liftWalkAdjoinEdge {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G))
    {x y : α} (p : G.Walk x y) : (liftWalkAdjoinEdge hu hv p).edges = p.edges.map some := by
  induction p with
  | nil => simp [liftWalkAdjoinEdge]
  | cons _ _ _ ih => rw [liftWalkAdjoinEdge, Walk.edges_cons, Walk.edges_cons, List.map_cons, ih]

private def unliftWalkAdjoinEdge {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    {x y : α} → (q : (adjoinEdge G u v hu hv).Walk x y) → (none ∉ q.edges) → G.Walk x y
  | _, _, .nil, _ => .nil
  | _, _, .cons (some e) h q, hnone =>
      .cons e ((adjoinEdge_isLink_some hu hv e _ _).mp h) (unliftWalkAdjoinEdge hu hv q
        (fun hm ↦ hnone ((Walk.edges_cons _ h q).symm ▸ List.mem_cons_of_mem _ hm)))
  | _, _, .cons none h q, hnone =>
      absurd ((Walk.edges_cons _ h q).symm ▸ List.mem_cons_self) hnone

private theorem edges_unliftWalkAdjoinEdge {u v : α} (hu : u ∈ V(G)) (hv : v ∈ V(G))
    {x y : α} (q : (adjoinEdge G u v hu hv).Walk x y) (hnone : none ∉ q.edges) :
    (unliftWalkAdjoinEdge hu hv q hnone).edges.map some = q.edges := by
  induction q with
  | nil => simp [unliftWalkAdjoinEdge]
  | @cons _ _ _ o h q ih =>
    cases o with
    | none => exact absurd ((Walk.edges_cons _ h q).symm ▸ List.mem_cons_self) hnone
    | some _ =>
      rw [unliftWalkAdjoinEdge, Walk.edges_cons, Walk.edges_cons, List.map_cons,
        ih (fun hm ↦ hnone ((Walk.edges_cons _ h q).symm ▸ List.mem_cons_of_mem _ hm))]

private theorem isActiveConnected_of_isEulerianTrail {u v : α} {p : G.Walk u v}
    (hu : u ∈ V(G)) (hp : p.IsEulerianTrail) : G.IsActiveConnected := by
  classical
  have hr : ∀ ⦃x⦄, x ∈ G.activeVertexSet → G.Reachable u x := fun x hx ↦
    let ⟨_, _, hxy⟩ := mem_activeVertexSet_iff.mp hx
    (p.takeUntil x (p.mem_support_of_isLink_of_mem_edges hxy (hp.2 hxy.edge_mem))).reachable hu
  exact fun _ hx _ hy ↦ (hr hx).symm.trans (hr hy)

/-- **Euler--Hierholzer Closed Trail Theorem (General Form Allowing Isolated Vertices)**: a finite
multigraph `G` admits an Eulerian circuit if and only if `V(G)` is nonempty, `G` is
active-connected, and `G` is even. -/
theorem hasEulerianCircuit_iff [Finite V(G)] [Finite E(G)] :
    G.HasEulerianCircuit ↔ V(G).Nonempty ∧ G.IsActiveConnected ∧ G.IsEven := by
  classical
  refine ⟨fun ⟨u, hu, p, hp⟩ ↦ ?_, fun ⟨hneV, hact, heven⟩ ↦ ?_⟩
  · refine ⟨⟨u, hu⟩, ?_, ?_⟩
    · exact isActiveConnected_of_isEulerianTrail hu hp
    · rw [G.isEven_iff_forall_even_ncard_edgeCut]
      intro S
      have hpE := ((Walk.isEulerianTrail_iff_setOf_mem_edges_eq p).mp hp).2
      have hcut : {e | e ∈ p.edges} ∩ G.edgeCut S = G.edgeCut S := by
        rw [hpE, inter_eq_right.mpr G.edgeCut_subset_edgeSet]
      exact hcut ▸ hp.1.even_ncard_setOf_mem_edges_inter_edgeCut S
  · rcases E(G).eq_empty_or_nonempty with hemp | hneE
    · obtain ⟨u, hu⟩ := hneV
      exact ⟨u, hu, .nil, Walk.isTrail_nil, fun e he ↦ absurd (hemp ▸ he) (notMem_empty e)⟩
    · let P : ℕ → Prop := fun k ↦ ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsTrail ∧ p.length = k
      have hbdd : ∀ k, P k → k ≤ E(G).ncard :=
        fun k ⟨_, _, q, hq, hk⟩ ↦ hk ▸ length_le_ncard_edgeSet_of_isTrail hq
      obtain ⟨u₀, hu₀, c₀, hc₀⟩ := heven.exists_isCycle_of_nonempty hneE
      let kmax := Nat.findGreatest P E(G).ncard
      obtain ⟨u, hu, p, hp_trail, hp_len⟩ :=
        Nat.findGreatest_spec (P := P) (length_le_ncard_edgeSet_of_isTrail hc₀.isTrail)
          ⟨u₀, hu₀, c₀, hc₀.isTrail, rfl⟩
      have hmax : ∀ m, P m → m ≤ kmax := fun m hm ↦ Nat.le_findGreatest (hbdd m hm) hm
      refine ⟨u, hu, p, hp_trail, ?_⟩
      by_contra hnotAll
      push Not at hnotAll
      obtain ⟨f, hfE, hfp⟩ := hnotAll
      have hp_pos : 0 < p.length := by
        have hc₀_pos := Nat.pos_of_ne_zero fun h0 ↦ hc₀.not_nil (Walk.length_eq_zero_iff.mp h0)
        have hle_max := hmax c₀.length ⟨u₀, hu₀, c₀, hc₀.isTrail, rfl⟩
        omega
      have hu_act : u ∈ G.activeVertexSet := by
        cases p with
        | nil => simp at hp_pos
        | cons e₀ he₀ _ => exact mem_activeVertexSet_iff.mpr ⟨e₀, he₀.inc_left⟩
      let H := G.deleteEdges {e | e ∈ p.edges}
      have _ : Finite V(H) := by rw [vertexSet_deleteEdges]; infer_instance
      have _ : Finite E(H) := (Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono
      have hHeven : H.IsEven := heven.deleteEdges_edges_of_isTrail hp_trail
      obtain ⟨z₁, z₂, hfz⟩ := G.exists_isLink_of_mem_edgeSet hfE
      have hfH : H.IsLink f z₁ z₂ := (deleteEdges_isLink ..).mpr ⟨hfz, hfp⟩
      obtain ⟨_, ⟨w⟩⟩ := reachable_def.mp
        (hact hu_act (mem_activeVertexSet_iff.mpr ⟨f, hfz.inc_left⟩))
      have hy_exists : ∃ y ∈ p.support, (H.incidenceSet y).Nonempty := by
        by_cases hz₁_supp : z₁ ∈ p.support
        · exact ⟨z₁, hz₁_supp, f, hfH.inc_left⟩
        · obtain ⟨e₁, _, he₁cut⟩ := w.exists_mem_edges_mem_edgeCut
            (S := {z | z ∈ p.support}) p.start_mem_support hz₁_supp
          obtain ⟨x, y, hxy, hx_supp, hy_not⟩ := mem_edgeCut_iff.mp he₁cut
          exact ⟨x, hx_supp, e₁, ((deleteEdges_isLink ..).mpr ⟨hxy,
            fun he₁p ↦ hy_not (p.mem_support_of_isLink_of_mem_edges hxy.symm he₁p)⟩).inc_left⟩
      obtain ⟨y, hy_supp, eH, heH_inc⟩ := hy_exists
      have hnbH := (isBridge_iff_forall_cycle_notMem heH_inc.edge_mem).not.mp
        (hHeven.not_isBridge eH)
      push Not at hnbH
      obtain ⟨_, c, hc_cyc, heH_c⟩ := hnbH
      obtain ⟨_, hyz'⟩ := heH_inc
      have hy_c : y ∈ c.support := c.mem_support_of_isLink_of_mem_edges hyz' heH_c
      let qH : H.Walk y y := (c.dropUntil y hy_c).append (c.takeUntil y hy_c)
      obtain ⟨hqH_trail, _, hqH_len⟩ := rotate_closed_isTrail hc_cyc.isTrail hy_c
      have hqH_pos : 0 < qH.length := by
        have hc_pos := Nat.pos_of_ne_zero fun h0 ↦ hc_cyc.not_nil (Walk.length_eq_zero_iff.mp h0)
        change 0 < ((c.dropUntil y hy_c).append (c.takeUntil y hy_c)).length; omega
      let qG : G.Walk y y := qH.mapLe deleteEdges_le
      let pRot : G.Walk y y := (p.dropUntil y hy_supp).append (p.takeUntil y hy_supp)
      obtain ⟨hpRot_trail, hpRot_perm, hpRot_len⟩ := rotate_closed_isTrail hp_trail hy_supp
      have hdisj : List.Disjoint pRot.edges qG.edges := fun e hep heq ↦ by
        rw [Walk.edges_mapLe_eq_edges] at heq
        exact (edgeSet_deleteEdges G _ ▸ qH.edges_subset_edgeSet heq).2 (hpRot_perm.subset hep)
      let pNew : G.Walk y y := pRot.append qG
      have hqG_t := (Walk.isTrail_mapLe deleteEdges_le qH).mpr hqH_trail
      have hle_max := hmax pNew.length ⟨y, p.support_subset_vertexSet hu y hy_supp, pNew,
        isTrail_append_of_disjoint hpRot_trail hqG_t hdisj, rfl⟩
      have hlen_new : pNew.length = p.length + qH.length := by simp [pNew, qG, pRot, hpRot_len]
      omega

/-- **Euler--Hierholzer Closed Trail Theorem on Connected Multigraphs**: on a finite connected
multigraph `G`, for every `u ∈ V(G)`, an Eulerian trail from `u` to `u` exists iff `G.IsEven`. -/
theorem Connected.exists_isEulerianTrail_self_iff [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {u : α} (hu : u ∈ V(G)) :
    (∃ p : G.Walk u u, p.IsEulerianTrail) ↔ G.IsEven := by
  classical
  refine ⟨fun ⟨p, hp⟩ ↦ (G.hasEulerianCircuit_iff.mp ⟨u, hu, p, hp⟩).2.2, fun heven ↦ ?_⟩
  rcases E(G).eq_empty_or_nonempty with hemp | _
  · exact ⟨.nil, Walk.isTrail_nil, fun e he ↦ absurd (hemp ▸ he) (notMem_empty e)⟩
  · obtain ⟨w, hw, p, hp⟩ := G.hasEulerianCircuit_iff.mpr ⟨⟨u, hu⟩, hG.isActiveConnected, heven⟩
    by_cases huw : u = w
    · exact huw ▸ ⟨p, hp⟩
    · obtain ⟨q₀⟩ := (reachable_def.mp (hG.reachable hu hw)).2
      cases q₀ with
      | nil => exact absurd rfl huw
      | cons e₀ he₀ _ =>
        have hu_supp := p.mem_support_of_isLink_of_mem_edges he₀ (hp.2 he₀.edge_mem)
        obtain ⟨hp_rot, hperm, _⟩ := rotate_closed_isTrail hp.1 hu_supp
        exact ⟨(p.dropUntil u hu_supp).append (p.takeUntil u hu_supp), hp_rot,
          fun _ he ↦ hperm.mem_iff.mpr (hp.2 he)⟩

/-- **Euler--Hierholzer Open Trail Theorem**: for distinct ambient vertices `u ≠ v` in a finite
multigraph `G`, there exists an Eulerian trail of `G` from `u` to `v` if and only if `G` is
active-connected and `{x ∈ V(G) | Odd (G.degree x)} = {u, v}`. -/
theorem exists_isEulerianTrail_iff_of_ne [Finite V(G)] [Finite E(G)] {u v : α} (huv : u ≠ v) :
    (∃ p : G.Walk u v, p.IsEulerianTrail) ↔
      G.IsActiveConnected ∧ {x ∈ V(G) | Odd (G.degree x)} = {u, v} := by
  classical
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨hact, hodd⟩ ↦ ?_⟩
  · have hp_pos : 0 < p.length :=
      Nat.pos_of_ne_zero fun h0 ↦ huv (Walk.eq_of_length_eq_zero h0)
    have hu : u ∈ V(G) := p.support_subset_vertexSet_of_pos hp_pos u p.start_mem_support
    have hv : v ∈ V(G) := p.end_mem_vertexSet hu
    have hact : G.IsActiveConnected := isActiveConnected_of_isEulerianTrail hu hp
    let G' := adjoinEdge G u v hu hv
    have _ : Finite V(G') := inferInstanceAs (Finite V(G))
    let _ : Finite E(G') :=
      ((Set.toFinite E(G) |>.image some).union (finite_singleton none)).to_subtype
    have hlink_none : G'.IsLink none v u := .inr ⟨rfl, rfl⟩
    let q : G'.Walk u u := (liftWalkAdjoinEdge hu hv p).append hlink_none.toWalk
    have hq_trail : q.IsEulerianTrail := by
      refine ⟨?_, ?_⟩
      · rw [Walk.isTrail_def, Walk.edges_append, edges_liftWalkAdjoinEdge, IsLink.edges_toWalk,
          List.nodup_append]
        refine ⟨((Walk.isTrail_def p).mp hp.1).map (Option.some_injective β),
          List.nodup_singleton _, fun o ho1 o' ho2 heq ↦ ?_⟩
        rw [List.mem_singleton] at ho2; rw [heq, ho2] at ho1
        rcases List.mem_map.mp ho1 with ⟨_, _, hsome⟩; exact absurd hsome (by simp)
      · rintro (_ | e) ho
        · simp [q, Walk.edges_append, IsLink.edges_toWalk]
        · have he : e ∈ E(G) := by simpa [G', adjoinEdge] using ho
          simp only [q, Walk.edges_append, edges_liftWalkAdjoinEdge, List.mem_append, List.mem_map]
          exact .inl ⟨e, hp.2 he, rfl⟩
    have hG'_even : G'.IsEven := (G'.hasEulerianCircuit_iff.mp ⟨u, hu, q, hq_trail⟩).2.2
    refine ⟨hact, Set.ext fun x ↦ ?_⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hxV, hxOdd⟩ ↦ ?_, fun hxuv ↦ ?_⟩
    · have hx_even' := (G'.isEven_iff_forall_even_degree.mp hG'_even) x hxV
      rw [adjoinEdge_degree hu hv huv x] at hx_even'
      by_contra hx_not; simp only [hx_not, ite_false, add_zero] at hx_even'
      exact (Nat.not_even_iff_odd.mpr hxOdd) hx_even'
    · have hxV : x ∈ V(G) := hxuv.elim (fun hxu ↦ hxu ▸ hu) (fun hxv ↦ hxv ▸ hv)
      have hx_even' := (G'.isEven_iff_forall_even_degree.mp hG'_even) x hxV
      rw [adjoinEdge_degree hu hv huv x] at hx_even'
      simp only [hxuv, ite_true, Nat.even_add_one, Nat.not_even_iff_odd] at hx_even'
      exact ⟨hxV, hx_even'⟩
  · obtain ⟨hu, hu_odd⟩ : u ∈ {x ∈ V(G) | Odd (G.degree x)} := hodd.symm ▸ mem_insert u {v}
    obtain ⟨hv, hv_odd⟩ : v ∈ {x ∈ V(G) | Odd (G.degree x)} :=
      hodd.symm ▸ mem_insert_of_mem u (mem_singleton v)
    have hact_of_odd : ∀ {z : α}, Odd (G.degree z) → z ∈ G.activeVertexSet := fun {z} hz ↦ by
      rw [mem_activeVertexSet_iff, ← ne_empty_iff_nonempty]
      intro hemp
      exact Nat.not_odd_zero ((G.degree_eq_zero_iff (G.finite_incidenceSet z)).mpr hemp ▸ hz)
    let G' := adjoinEdge G u v hu hv
    have _ : Finite V(G') := inferInstanceAs (Finite V(G))
    let _ : Finite E(G') :=
      ((Set.toFinite E(G) |>.image some).union (finite_singleton none)).to_subtype
    have hG'_even : G'.IsEven := G'.isEven_iff_forall_even_degree.mpr fun x hxV ↦ by
      rw [adjoinEdge_degree hu hv huv x]
      split_ifs with hxuv
      · have hx_odd : Odd (G.degree x) :=
          (hodd.symm ▸ (mem_insert_iff.mpr hxuv) : x ∈ {x ∈ V(G) | Odd (G.degree x)}).2
        rwa [Nat.even_add_one, Nat.not_even_iff_odd]
      · by_contra hx_not_even
        have hx_odd := Nat.not_even_iff_odd.mp (by simpa using hx_not_even)
        have hx_in : x ∈ ({u, v} : Set α) := hodd ▸ ⟨hxV, hx_odd⟩
        exact hxuv hx_in
    have hG'_act : G'.IsActiveConnected := by
      have hact_eq : G'.activeVertexSet = G.activeVertexSet := by
        ext x; simp only [mem_activeVertexSet_iff, G']
        refine ⟨fun ⟨o, ho⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨some e, he⟩⟩
        cases o with
        | some e => exact ⟨e, ho⟩
        | none =>
          rcases (adjoinEdge_inc_none hu hv x).mp ho with rfl | rfl
          exacts [mem_activeVertexSet_iff.mp (hact_of_odd hu_odd),
            mem_activeVertexSet_iff.mp (hact_of_odd hv_odd)]
      intro x hx y hy; rw [hact_eq] at hx hy
      obtain ⟨hxV, ⟨w⟩⟩ := reachable_def.mp (hact hx hy)
      exact (liftWalkAdjoinEdge hu hv w).reachable hxV
    obtain ⟨_, _, q, hq⟩ := G'.hasEulerianCircuit_iff.mpr ⟨⟨u, hu⟩, hG'_act, hG'_even⟩
    have hnone_mem : none ∈ q.edges := hq.2 (by simp [G', adjoinEdge])
    obtain ⟨x₁, y₁, hlink₁, q₁, q₂, rfl⟩ := Walk.mem_edges_iff_exists_append.mp hnone_mem
    let r : G'.Walk y₁ x₁ := q₂.append q₁
    have hperm_edges : (q₁.append (.cons none hlink₁ q₂)).edges.Perm (none :: r.edges) := by
      simp only [r, Walk.edges_append, Walk.edges_cons]; exact List.perm_append_comm.trans (by simp)
    obtain ⟨hnone_not_r, hr_nodup⟩ :=
      List.nodup_cons.mp (hperm_edges.nodup_iff.mp ((Walk.isTrail_def _).mp hq.1))
    let p₀ : G.Walk y₁ x₁ := unliftWalkAdjoinEdge hu hv r hnone_not_r
    have hp₀_map := edges_unliftWalkAdjoinEdge hu hv r hnone_not_r
    have hp₀_eul : p₀.IsEulerianTrail := by
      refine ⟨(Walk.isTrail_def p₀).mpr (List.Nodup.of_map some (hp₀_map ▸ hr_nodup)),
        fun e he ↦ ?_⟩
      have hsome : some e ∈ none :: r.edges :=
        hperm_edges.subset (hq.2 (by simp [G', adjoinEdge, he]))
      simpa only [List.mem_cons, reduceCtorEq, false_or, ← hp₀_map, List.mem_map,
        Option.some.injEq, exists_eq_right] using hsome
    rcases (show (x₁ = u ∧ y₁ = v) ∨ (x₁ = v ∧ y₁ = u) from hlink₁) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨p₀.reverse, hp₀_eul.reverse⟩, ⟨p₀, hp₀_eul⟩]

end EulerHierholzer

/-! ### The Seven Bridges of Königsberg and Non-Vacuity Witnesses -/

section Koenigsberg

/-- Endpoint pairs in `Sym2 (Fin 4)` for the seven bridges of Königsberg (`(0,1)` twice, `(0,2)`
twice, and single bridges `(0,3)`, `(1,3)`, `(2,3)`). -/
def koenigsbergEnds : Fin 7 → Sym2 (Fin 4)
  | 0 | 1 => s(0, 1) | 2 | 3 => s(0, 2) | 4 => s(0, 3) | 5 => s(1, 3) | 6 => s(2, 3)

/-- The Seven Bridges of Königsberg multigraph on four vertices `Fin 4` and seven edges `Fin 7`. -/
def koenigsbergGraph : Graph (Fin 4) (Fin 7) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = koenigsbergEnds e
  isLink_symm _ _ := { symm _ _ h := by rwa [Sym2.eq_swap] }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
      obtain ⟨x, y⟩ := koenigsbergEnds e
      exact ⟨x, y, rfl⟩,
    fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The vertex set of `koenigsbergGraph` is `Set.univ : Set (Fin 4)`. -/
@[simp] theorem vertexSet_koenigsbergGraph : V(koenigsbergGraph) = Set.univ := (rfl)

/-- The edge set of `koenigsbergGraph` is `Set.univ : Set (Fin 7)`. -/
@[simp] theorem edgeSet_koenigsbergGraph : E(koenigsbergGraph) = Set.univ := (rfl)

/-- The Königsberg multigraph is loopless. -/
instance instLooplessKoenigsbergGraph : koenigsbergGraph.Loopless where
  not_isLoopAt := by change ∀ (e : Fin 7) (x : Fin 4), s(x, x) ≠ koenigsbergEnds e; decide

private theorem koenigsbergGraph_inc_iff (e : Fin 7) (x : Fin 4) :
    koenigsbergGraph.Inc e x ↔ x ∈ koenigsbergEnds e :=
  ⟨fun ⟨y, h⟩ ↦ h ▸ Sym2.mem_mk_left x y,
    fun hx ↦ let ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx; ⟨y, hy.symm⟩⟩

private theorem koenigsbergGraph_degree_eq (x : Fin 4) :
    koenigsbergGraph.degree x =
      (Finset.univ.filter fun e : Fin 7 ↦ x ∈ koenigsbergEnds e).card := by
  rw [degree_eq_incidenceCount, incidenceCount_def, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [koenigsbergGraph_inc_iff])

/-- Vertex `0` of `koenigsbergGraph` has degree `5`. -/
theorem koenigsbergGraph_degree_zero : koenigsbergGraph.degree 0 = 5 := by
  rw [koenigsbergGraph_degree_eq]; decide

/-- Vertex `1` of `koenigsbergGraph` has degree `3`. -/
theorem koenigsbergGraph_degree_one : koenigsbergGraph.degree 1 = 3 := by
  rw [koenigsbergGraph_degree_eq]; decide

/-- Vertex `2` of `koenigsbergGraph` has degree `3`. -/
theorem koenigsbergGraph_degree_two : koenigsbergGraph.degree 2 = 3 := by
  rw [koenigsbergGraph_degree_eq]; decide

/-- Vertex `3` of `koenigsbergGraph` has degree `3`. -/
theorem koenigsbergGraph_degree_three : koenigsbergGraph.degree 3 = 3 := by
  rw [koenigsbergGraph_degree_eq]; decide

/-- The four vertex degrees of `koenigsbergGraph` are `(5, 3, 3, 3)`. -/
theorem koenigsbergGraph_degrees :
    koenigsbergGraph.degree 0 = 5 ∧ koenigsbergGraph.degree 1 = 3 ∧
      koenigsbergGraph.degree 2 = 3 ∧ koenigsbergGraph.degree 3 = 3 :=
  ⟨koenigsbergGraph_degree_zero, koenigsbergGraph_degree_one, koenigsbergGraph_degree_two,
    koenigsbergGraph_degree_three⟩

/-- Every vertex of `koenigsbergGraph` has odd degree. -/
theorem koenigsbergGraph_odd_degree (x : Fin 4) : Odd (koenigsbergGraph.degree x) := by
  rw [koenigsbergGraph_degree_eq]; revert x; decide

/-- The Königsberg multigraph is connected. -/
theorem koenigsbergGraph_connected : koenigsbergGraph.Connected := by
  rw [connected_iff_forall_reachable]
  have hreach0 : ∀ z : Fin 4, koenigsbergGraph.Reachable 0 z := fun z ↦
    match z with
    | ⟨0, _⟩ => Reachable.refl trivial
    | ⟨1, _⟩ => IsLink.reachable (e := 0) (show s((0 : Fin 4), 1) = koenigsbergEnds 0 from rfl)
    | ⟨2, _⟩ => IsLink.reachable (e := 2) (show s((0 : Fin 4), 2) = koenigsbergEnds 2 from rfl)
    | ⟨3, _⟩ => IsLink.reachable (e := 4) (show s((0 : Fin 4), 3) = koenigsbergEnds 4 from rfl)
  exact ⟨⟨0, trivial⟩, fun x y _ _ ↦ (hreach0 x).symm.trans (hreach0 y)⟩

/-- Negative witness for `Graph.IsEven` on `Fin 4`: `koenigsbergGraph` is not even (while being
connected and hence active-connected). -/
theorem not_isEven_koenigsbergGraph : ¬ koenigsbergGraph.IsEven := fun h ↦
  (Nat.not_even_iff_odd.mpr (koenigsbergGraph_odd_degree 0)) (h 0 trivial).2

/-- The Königsberg multigraph admits no Eulerian circuit. -/
theorem not_hasEulerianCircuit_koenigsbergGraph : ¬ koenigsbergGraph.HasEulerianCircuit := by
  have _ : Finite V(koenigsbergGraph) := Set.toFinite _
  have _ : Finite E(koenigsbergGraph) := Set.toFinite _
  exact fun h ↦ not_isEven_koenigsbergGraph (koenigsbergGraph.hasEulerianCircuit_iff.mp h).2.2

/-- **Impossibility of the Seven Bridges of Königsberg**: `koenigsbergGraph` admits neither a
closed nor an open Eulerian trail between any pair of vertices `u, v : Fin 4`. -/
theorem not_isEulerianTrail_koenigsbergGraph (u v : Fin 4) (p : koenigsbergGraph.Walk u v) :
    ¬ p.IsEulerianTrail := by
  have _ : Finite V(koenigsbergGraph) := Set.toFinite _
  have _ : Finite E(koenigsbergGraph) := Set.toFinite _
  intro hp
  by_cases huv : u = v
  · subst huv; exact not_hasEulerianCircuit_koenigsbergGraph ⟨u, trivial, p, hp⟩
  · have hodd := (koenigsbergGraph.exists_isEulerianTrail_iff_of_ne huv).mp ⟨p, hp⟩ |>.2
    have hall : {x ∈ V(koenigsbergGraph) | Odd (koenigsbergGraph.degree x)} = Set.univ :=
      Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, koenigsbergGraph_odd_degree x⟩⟩
    rw [hall] at hodd
    have hcard := congrArg Set.ncard hodd
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_pair huv] at hcard
    omega

/-- Positive witness on `Bool`: `Graph.banana false true (Set.univ : Set Bool)` has an Eulerian
circuit. -/
theorem hasEulerianCircuit_banana_bool_two :
    (Graph.banana false true (Set.univ : Set Bool)).HasEulerianCircuit := by
  let G := Graph.banana false true (Set.univ : Set Bool)
  have _ : Finite V(G) := Set.toFinite _; have _ : Finite E(G) := Set.toFinite _
  have hft : (false : Bool) ≠ true := by decide
  have hcard : (Set.univ : Set Bool).ncard = 2 := by simp
  refine G.hasEulerianCircuit_iff.mpr ⟨⟨false, by simp [G]⟩,
    (componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)).isActiveConnected,
    G.isEven_iff_forall_even_degree.mpr ?_⟩
  rintro (_ | _) _
  exacts [by rw [degree_banana_left hft Set.finite_univ, hcard]; decide,
    by rw [degree_banana_right hft Set.finite_univ, hcard]; decide]

/-- Positive witness on `Bool`: `Graph.banana false true (Set.univ : Set (Fin 3))` has an open
Eulerian trail and no Eulerian circuit. -/
theorem exists_open_isEulerianTrail_banana_bool_three :
    let G := Graph.banana false true (Set.univ : Set (Fin 3))
    (∃ p : G.Walk false true, p.IsEulerianTrail) ∧ ¬ G.HasEulerianCircuit := by
  let G := Graph.banana false true (Set.univ : Set (Fin 3))
  have _ : Finite V(G) := Set.toFinite _; have _ : Finite E(G) := Set.toFinite _
  have hft : (false : Bool) ≠ true := by decide
  have hcard : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  have hdeg_f : G.degree false = 3 := by rw [degree_banana_left hft Set.finite_univ, hcard]
  have hdeg_t : G.degree true = 3 := by rw [degree_banana_right hft Set.finite_univ, hcard]
  refine ⟨(G.exists_isEulerianTrail_iff_of_ne hft).mpr
    ⟨(componentCount_eq_one_iff.mp (componentCount_banana Set.univ_nonempty)).isActiveConnected,
      ?_⟩, ?_⟩
  · have hodd3 : Odd 3 := by decide
    exact Set.ext fun x ↦ by cases x <;> simp [G, hdeg_f, hdeg_t, hodd3]
  · rw [G.hasEulerianCircuit_iff]; rintro ⟨-, -, heven⟩
    exact absurd (hdeg_f ▸ (heven false (by simp [G])).2) (by decide)

/-- Separation witness on `Bool`: two disjoint single-loop vertices form a nontrivial even
multigraph that is not active-connected. -/
theorem exists_isEven_and_not_isActiveConnected_bool :
    ∃ G : Graph Bool Bool, G.IsEven ∧ ¬ G.IsActiveConnected := by
  let G : Graph Bool Bool :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun e x y ↦ x = e ∧ y = e
      isLink_symm := fun _ _ ↦ { symm := fun _ _ ⟨hx, hy⟩ ↦ ⟨hy, hx⟩ }
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨hx, _⟩ ⟨hz, _⟩ ↦ Or.inl (hx.trans hz.symm)
      edge_mem_iff_exists_isLink := fun e ↦ ⟨fun _ ↦ ⟨e, e, rfl, rfl⟩, fun _ ↦ trivial⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial }
  have hinc : ∀ x : Bool, G.incidenceSet x = {x} := fun x ↦
    Set.ext fun e ↦ ⟨fun ⟨_, hx, _⟩ ↦ hx.symm, fun he ↦ ⟨x, he.symm, he.symm⟩⟩
  have hloop : ∀ x : Bool, G.loopSet x = {x} := fun x ↦
    Set.ext fun e ↦ ⟨fun ⟨hx, _⟩ ↦ hx.symm, fun he ↦ ⟨he.symm, he.symm⟩⟩
  have hreach_eq : ∀ {x y : Bool}, G.Reachable x y → x = y := by
    intro x y hxy
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hxy
    clear hxy
    induction p with
    | nil => rfl
    | cons _ h _ ih => exact (h.1.trans h.2.symm).trans ih
  refine ⟨G, fun x _ ↦ ⟨Set.toFinite _, ?_⟩, fun hconn ↦ ?_⟩
  · rw [G.degree_eq_ncard_add_ncard (Set.toFinite _), hinc x, hloop x, Set.ncard_singleton]
    exact ⟨1, rfl⟩
  · have hf : false ∈ G.activeVertexSet :=
      mem_activeVertexSet_iff.mpr ⟨false, false, rfl, rfl⟩
    have ht : true ∈ G.activeVertexSet :=
      mem_activeVertexSet_iff.mpr ⟨true, true, rfl, rfl⟩
    exact Bool.false_ne_true (hreach_eq (hconn hf ht))

end Koenigsberg

end Graph
