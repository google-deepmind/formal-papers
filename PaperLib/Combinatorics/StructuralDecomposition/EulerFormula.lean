module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Topology.ConnectedComponents

/-!
# Euler's Polyhedral Formula and Edge Bounds for Topologically Planar Graphs

Building on the bridge-edge and cycle-edge face theorems in
`PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces`, this module establishes Euler's
polyhedral formula `|V| + F = |E| + 1 + c(G)` for any topological planar drawing of a finite simple
graph `G` in `ℂ` and proves the sharp Euler planar edge bounds `|E| + 6 ≤ 3 |V|` and (for
triangle-free graphs) `|E| + 4 ≤ 2 |V|` whenever `3 ≤ |V|`.

## Main declarations

* `SimpleGraph.IsPlanarDrawing.finite_connectedComponents_compl`: the complement of a finite
  planar drawing has finitely many connected components (faces).
* `SimpleGraph.IsPlanarDrawing.euler_formula`: Euler's formula
  `Nat.card V + F = G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent` for any finite planar
  drawing.
* `SimpleGraph.IsTopologicallyPlanar.euler_edge_bounds`: the sharp Euler edge bounds
  `(3 ≤ Nat.card V → G.edgeSet.ncard + 6 ≤ 3 * Nat.card V)` and
  `(3 ≤ Nat.card V → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V)`.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology

/-! ### 1. Euler's formula `|V| + F = |E| + 1 + c(G)` -/

section EulerFormulaProof

variable {V : Type*}

private lemma card_connectedComponent_deleteEdges_of_not_isBridge {G : SimpleGraph V}
    {u v : V} (hcyc : ¬ G.IsBridge s(u, v)) :
    Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent = Nat.card G.ConnectedComponent := by
  let H := G.deleteEdges {s(u, v)}
  have hreach_iff : ∀ x y : V, H.Reachable x y ↔ G.Reachable x y := fun x y ↦
    ⟨fun hr ↦ hr.mono (deleteEdges_le _), fun hr ↦ hr.reachable_deleteEdges_of_not_isBridge hcyc⟩
  let f : H.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift G.connectedComponentMk fun _ _ hr ↦
      ConnectedComponent.eq.mpr ((hreach_iff _ _).mp hr)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ hEq ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
      exact ConnectedComponent.eq.mpr ((hreach_iff x y).mpr (ConnectedComponent.eq.mp hEq))
    · obtain ⟨x, rfl⟩ := Quot.exists_rep c
      exact ⟨H.connectedComponentMk x, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

private lemma card_connectedComponent_deleteEdges_of_isBridge [Finite V] {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) (hbr : G.IsBridge s(u, v)) :
    Nat.card (G.deleteEdges {s(u, v)}).ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
  classical
  let H := G.deleteEdges {s(u, v)}
  have hnot_reach : ¬ H.Reachable u v := (isBridge_iff (G := G)).mp hbr
  let cu : H.ConnectedComponent := H.connectedComponentMk u
  let cv : H.ConnectedComponent := H.connectedComponentMk v
  have hcu_ne_cv : cu ≠ cv := fun hEq ↦ hnot_reach (ConnectedComponent.eq.mp hEq)
  let R : V → V → Prop := fun x y ↦
    H.connectedComponentMk x = H.connectedComponentMk y ∨
      ((H.connectedComponentMk x = cu ∨ H.connectedComponentMk x = cv) ∧
        (H.connectedComponentMk y = cu ∨ H.connectedComponentMk y = cv))
  have hG_iff_R : ∀ x y : V, G.Reachable x y ↔ R x y := by
    intro x y
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Or.inl rfl
      | @cons a b c hab p ih =>
        have hstep : R a b := by
          by_cases heq : s(a, b) = s(u, v)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
            · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
          · exact Or.inl (ConnectedComponent.eq.mpr
              (deleteEdges_adj.mpr ⟨hab, heq⟩).reachable)
        rcases hstep with h1 | ⟨ha, hb⟩
        · rcases ih with h2 | ⟨hb', hc'⟩
          · exact Or.inl (h1.trans h2)
          · exact Or.inr ⟨h1.symm ▸ hb', hc'⟩
        · rcases ih with h2 | ⟨_, hc'⟩
          · exact Or.inr ⟨ha, h2 ▸ hb⟩
          · exact Or.inr ⟨ha, hc'⟩
    · rintro (hEq | ⟨ha, hb⟩)
      · exact (ConnectedComponent.eq.mp hEq).mono (deleteEdges_le _)
      · have hxa : G.Reachable x u := by
          rcases ha with h1 | h1
          · exact (ConnectedComponent.eq.mp h1).mono (deleteEdges_le _)
          · exact ((ConnectedComponent.eq.mp h1).mono (deleteEdges_le _)).trans h.symm.reachable
        have hyb : G.Reachable y u := by
          rcases hb with h1 | h1
          · exact (ConnectedComponent.eq.mp h1).mono (deleteEdges_le _)
          · exact ((ConnectedComponent.eq.mp h1).mono (deleteEdges_le _)).trans h.symm.reachable
        exact hxa.trans hyb.symm
  let f : H.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift G.connectedComponentMk fun _ _ hr ↦
      ConnectedComponent.eq.mpr (hr.mono (deleteEdges_le _))
  let g : {c : H.ConnectedComponent // c ≠ cv} → G.ConnectedComponent := fun c ↦ f c.val
  have hg_bij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      obtain ⟨x, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨y, rfl⟩ := Quot.exists_rep c₂
      have hR := (hG_iff_R x y).mp (ConnectedComponent.eq.mp hEq)
      apply Subtype.ext
      rcases hR with h1 | ⟨hx, hy⟩
      · exact h1
      · exact (hx.resolve_right hc₁).trans (hy.resolve_right hc₂).symm
    · intro c
      obtain ⟨x, rfl⟩ := Quot.exists_rep c
      by_cases hx : H.connectedComponentMk x = cv
      · refine ⟨⟨cu, hcu_ne_cv⟩, ?_⟩
        change G.connectedComponentMk u = G.connectedComponentMk x
        exact ConnectedComponent.eq.mpr
          (h.reachable.trans ((ConnectedComponent.eq.mp hx.symm).mono (deleteEdges_le _)))
      · exact ⟨⟨H.connectedComponentMk x, hx⟩, rfl⟩
  have hcard_eq : Nat.card {c : H.ConnectedComponent // c ≠ cv} = Nat.card G.ConnectedComponent :=
    Nat.card_congr (Equiv.ofBijective g hg_bij)
  have hopt :
      Nat.card H.ConnectedComponent = Nat.card {c : H.ConnectedComponent // c ≠ cv} + 1 := by
    rw [← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe cv).symm
  change Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent + 1
  omega

private lemma finite_and_euler_formula_aux [Finite V] :
    ∀ (m : ℕ) (G : SimpleGraph V) (ν : V → ℂ)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsPlanarDrawing ν γ → G.edgeSet.ncard = m →
      Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) ∧
        Nat.card V + Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) =
          G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent := by
  classical
  intro m
  induction m with
  | zero =>
    intro G ν γ hD hm
    have hedge_empty : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite G.edgeSet)).mp hm
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v hadj ↦ by
      have : s(u, v) ∈ G.edgeSet := hadj
      rw [hedge_empty] at this
      exact this
    have hD_eq : planarDrawingSet G ν γ = range ν := by
      ext z
      simp only [mem_planarDrawingSet_iff, mem_range]
      exact ⟨fun h ↦ h.elim id fun ⟨u, v, hab, _⟩ ↦ (hno_adj u v hab).elim, Or.inl⟩
    have hconn : IsConnected (planarDrawingSet G ν γ)ᶜ := by
      rw [hD_eq]
      exact Set.Countable.isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
        (Set.finite_range ν).countable
    obtain ⟨z₀, hz₀⟩ := hconn.nonempty
    have hsubsing : Subsingleton (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) := by
      refine ⟨fun c₁ c₂ ↦ ?_⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := ConnectedComponents.surjective_coe c₁
      obtain ⟨⟨b, hb⟩, rfl⟩ := ConnectedComponents.surjective_coe c₂
      have hba : b ∈ connectedComponentIn (planarDrawingSet G ν γ)ᶜ a :=
        hconn.isPreconnected.subset_connectedComponentIn ha Subset.rfl hb
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq ha hb).mpr
        (connectedComponentIn_eq hba)
    have hne : Nonempty (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
      ⟨ConnectedComponents.mk ⟨z₀, hz₀⟩⟩
    have hF_fin : Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) := Finite.of_subsingleton
    have hF_one : Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨hsubsing, hne⟩
    have hc_eq : Nat.card G.ConnectedComponent = Nat.card V := by
      refine (Nat.card_congr (Equiv.ofBijective G.connectedComponentMk ⟨?_, ?_⟩)).symm
      · intro u v hEq
        obtain ⟨w⟩ := ConnectedComponent.eq.mp hEq
        cases w with
        | nil => rfl
        | cons hadj _ => exact (hno_adj _ _ hadj).elim
      · intro c
        obtain ⟨u, rfl⟩ := Quot.exists_rep c
        exact ⟨u, rfl⟩
    refine ⟨hF_fin, ?_⟩
    rw [hF_one, hm, hc_eq]
    omega
  | succ m ih =>
    intro G ν γ hD hm
    have hne_edges : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := hne_edges
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    let H := G.deleteEdges {s(u, v)}
    let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) :=
      fun _ _ h' ↦ γ (deleteEdges_le _ h')
    have hDH : H.IsPlanarDrawing ν γH := hD.mono (deleteEdges_le _)
    have hH_edges : H.edgeSet.ncard = m := by
      have h1 : H.edgeSet = G.edgeSet \ {s(u, v)} := edgeSet_deleteEdges {s(u, v)}
      have h2 := Set.ncard_sdiff_singleton_add_one he (Set.toFinite G.edgeSet)
      rw [← h1] at h2
      omega
    obtain ⟨hFH_fin, hH_euler⟩ := ih H ν γH hDH hH_edges
    by_cases hbr : G.IsBridge s(u, v)
    · obtain ⟨eqv⟩ := hD.bridge_face_equiv huv hbr
      have hFG_fin : Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
        Equiv.finite_iff eqv |>.mpr hFH_fin
      have hF_eq : Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) =
          Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
        Nat.card_congr eqv
      have hc_eq : Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent + 1 :=
        card_connectedComponent_deleteEdges_of_isBridge huv hbr
      refine ⟨hFG_fin, ?_⟩
      omega
    · obtain ⟨_, f₂, _, ⟨eqv⟩, _⟩ := hD.cycle_edge_faces huv hbr
      have hsub_fin : Finite {f : ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ // f ≠ f₂} :=
        Equiv.finite_iff eqv |>.mpr hFH_fin
      have hFG_fin : Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
        Equiv.finite_iff (Equiv.optionSubtypeNe f₂) |>.mp inferInstance
      have hF_eq : Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) =
          Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) + 1 := by
        rw [← Nat.card_congr eqv, ← Finite.card_option]
        exact Nat.card_congr (Equiv.optionSubtypeNe f₂).symm
      have hc_eq : Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent :=
        card_connectedComponent_deleteEdges_of_not_isBridge hbr
      refine ⟨hFG_fin, ?_⟩
      omega

/-- The complement of the trace of any topological planar drawing of a finite simple graph in `ℂ`
has finitely many connected components (faces). -/
theorem IsPlanarDrawing.finite_connectedComponents_compl [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) :
    Finite (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) :=
  (finite_and_euler_formula_aux G.edgeSet.ncard G ν γ hD rfl).1

/-- **Euler's Polyhedral Formula**: for any topological planar drawing `(ν, γ)` of a finite simple
graph `G` in `ℂ`, the number of vertices `|V|`, edges `|E|`, faces `F` (connected components of the
complement of the drawing trace), and graph connected components `c(G)` satisfy
`|V| + F = |E| + 1 + c(G)`. -/
theorem IsPlanarDrawing.euler_formula [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    Nat.card V + Nat.card (ConnectedComponents ↥(planarDrawingSet G ν γ)ᶜ) =
      G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent :=
  (finite_and_euler_formula_aux G.edgeSet.ncard G ν γ hD rfl).2

end EulerFormulaProof

/-! ### 2. Face-edge double counting on connected bridgeless planar graphs -/

section BridgelessBound

variable {V : Type*}

private lemma four_le_length_of_isCycle_of_cliqueFree {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    4 ≤ c.length := by
  classical
  have h3 := hc.three_le_length
  by_contra hlt
  have hlen : c.length = 3 := by omega
  cases c with
  | nil => simp at hlen
  | @cons _ a _ h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | @cons _ b _ h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | @cons _ d _ h3' c3 =>
        cases c3 with
        | cons _ _ => simp at hlen
        | nil =>
          have hclique : G.IsNClique 3 ({v, a, b} : Finset V) := by
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
              simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact (hxy rfl).elim
              · exact h1
              · exact h3'.symm
              · exact h1.symm
              · exact (hxy rfl).elim
              · exact h2
              · exact h3'
              · exact h2.symm
              · exact (hxy rfl).elim
            · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [h2.ne]
              · simp [h1.ne, h3'.ne.symm]
          exact hcf {v, a, b} hclique

private lemma bridgeless_euler_bounds [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hconn : G.Connected) (hnot_acyc : ¬ G.IsAcyclic)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    (G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) ∧
      (G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V) := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  let D := planarDrawingSet G ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hF_fin : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
  have hEuler : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) = G.edgeSet.ncard + 2 := by
    have h1 : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) =
        G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent := hD.euler_formula
    have hc : Nat.card G.ConnectedComponent = 1 :=
      SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
    omega
  have hV_le_E : Nat.card V ≤ G.edgeSet.ncard := by
    have h1 := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at h1
    by_contra hlt
    have hEq : Nat.card G.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_coe_set_eq]; omega
    exact hnot_acyc ((SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hEq⟩).isAcyclic)
  have hF_ge_two : 2 ≤ Nat.card (ConnectedComponents ↥Dᶜ) := by omega
  let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let Inc : ConnectedComponents ↥Dᶜ → G.edgeSet → Prop :=
    fun f e ↦ (edgeInterior γ e.val ∩ frontier (faceSet D f)).Nonempty
  have hedge_deg : ∀ e : G.edgeSet, (Finset.univ.filter fun f ↦ Inc f e).card = 2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨f₁, f₂, hne, _, hinc⟩ := hD.cycle_edge_faces he (hbr s(u, v) he)
    have hset : (Finset.univ.filter fun f ↦ Inc f ⟨s(u, v), he⟩) = {f₁, f₂} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Inc]
      exact hinc f
    rw [hset, Finset.card_pair hne]
  have hface_cycle : ∀ f : ConnectedComponents ↥Dᶜ,
      ∃ (H : SimpleGraph V) (_ : H ≤ G) (v : V) (c : H.Walk v v),
        c.IsCycle ∧ c.length ≤ (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card := by
    intro f
    let Ef : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, Inc f ⟨e, he⟩}
    let H : SimpleGraph V := G.deleteEdges (G.edgeSet \ Ef)
    have hH_le : H ≤ G := deleteEdges_le _
    have hH_edges : H.edgeSet = Ef := by
      rw [edgeSet_deleteEdges]
      refine sdiff_sdiff_eq_self fun e ⟨he, _⟩ ↦ he
    let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (hH_le h')
    have hDH : H.IsPlanarDrawing ν γH := hD.mono hH_le
    have hfr_sub : frontier (faceSet D f) ⊆ planarDrawingSet H ν γH := by
      intro z hz
      have hzD : z ∈ D := frontier_faceSet_subset hD_closed f hz
      rw [mem_planarDrawingSet_iff] at hzD ⊢
      rcases hzD with hv | ⟨a, b, hab, hz_ab⟩
      · exact Or.inl hv
      · by_cases hza : z = ν a
        · exact Or.inl ⟨a, hza.symm⟩
        · by_cases hzb : z = ν b
          · exact Or.inl ⟨b, hzb.symm⟩
          · have hzioo : z ∈ γ hab '' Ioo (0 : unitInterval) 1 := by
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc hab)]
              exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
            have hinc_ab : Inc f ⟨s(a, b), hab⟩ :=
              ⟨z, (hD.edgeInterior_mk hab).symm ▸ hzioo, hz⟩
            have hH_adj : H.Adj a b := by
              change s(a, b) ∈ H.edgeSet
              rw [hH_edges]
              exact ⟨hab, hinc_ab⟩
            exact Or.inr ⟨a, b, hH_adj, hz_ab⟩
    have hH_not_acyc : ¬ H.IsAcyclic := by
      intro hacyc
      have hH_euler := hDH.euler_formula
      have hH_forest := hacyc.ncard_edgeSet_add_card_connectedComponent
      have hFH_one : Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) = 1 := by omega
      have hFH_sub : Subsingleton (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
        (Nat.card_eq_one_iff_unique.mp hFH_one).1
      obtain ⟨f', hf'⟩ : ∃ f' : ConnectedComponents ↥Dᶜ, f' ≠ f := by
        have hnt : Nontrivial (ConnectedComponents ↥Dᶜ) := by
          rw [← Fintype.one_lt_card_iff_nontrivial]
          rw [← Nat.card_eq_fintype_card]; omega
        exact exists_ne f
      obtain ⟨x, hx⟩ := nonempty_faceSet f
      obtain ⟨y, hy⟩ := nonempty_faceSet f'
      have hcompl_sub : Dᶜ ⊆ (planarDrawingSet H ν γH)ᶜ :=
        compl_subset_compl.mpr (planarDrawingSet_mono hH_le)
      have hxH : x ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f hx)
      have hyH : y ∈ (planarDrawingSet H ν γH)ᶜ := hcompl_sub (faceSet_subset_compl f' hy)
      have hcomp_eq : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x =
          connectedComponentIn (planarDrawingSet H ν γH)ᶜ y :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxH hyH).mp
          (Subsingleton.elim _ _)
      have hy_in_comp : y ∈ connectedComponentIn (planarDrawingSet H ν γH)ᶜ x :=
        hcomp_eq ▸ mem_connectedComponentIn hyH
      have hcomp_sub_f : connectedComponentIn (planarDrawingSet H ν γH)ᶜ x ⊆ faceSet D f := by
        refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (isOpen_faceSet hD_closed f) ⟨x, mem_connectedComponentIn hxH, hx⟩ ?_
        intro z ⟨hzcl, hzcomp⟩
        rw [closure_eq_self_union_frontier] at hzcl
        rcases hzcl with hzf | hzfr
        · exact hzf
        · exact (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim
      have hy_in_f : y ∈ faceSet D f := hcomp_sub_f hy_in_comp
      obtain ⟨xf, hxf, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
      obtain ⟨xf', hxf', rfl, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn f'
      rw [hfeq] at hy_in_f
      rw [hf'eq] at hy
      exact hf' (faceSet_injective (by
        rw [hfeq, hf'eq]
        exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy_in_f).symm))
    obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
    refine ⟨H, hH_le, v, c, hc, ?_⟩
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    rw [← hcard_c]
    have hsub_fin : c.edges.toFinset ⊆
        (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).image Subtype.val := by
      intro e he
      rw [List.mem_toFinset] at he
      have heH : e ∈ H.edgeSet := c.edges_subset_edgeSet he
      rw [hH_edges] at heH
      obtain ⟨heG, hinc⟩ := heH
      exact Finset.mem_image.mpr ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
    exact (Finset.card_le_card hsub_fin).trans Finset.card_image_le
  have hdouble :
      ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
        2 * G.edgeSet.ncard := by
    have hcomm :
        ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
          ∑ e : G.edgeSet, (Finset.univ.filter fun f : ConnectedComponents ↥Dᶜ ↦ Inc f e).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    simp only [hedge_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  constructor
  · have hsum : ∑ _f : ConnectedComponents ↥Dᶜ, 3 ≤
        ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card :=
      Finset.sum_le_sum fun f _ ↦ by
        obtain ⟨_, _, _, c, hc, hle⟩ := hface_cycle f
        exact hc.three_le_length.trans hle
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      hdouble] at hsum
    omega
  · intro hcf
    have hsum : ∑ _f : ConnectedComponents ↥Dᶜ, 4 ≤
        ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card :=
      Finset.sum_le_sum fun f _ ↦ by
        obtain ⟨H, hH_le, _, c, hc, hle⟩ := hface_cycle f
        have hcfH : H.CliqueFree 3 := fun s hs ↦ hcf s ⟨hs.isClique.mono hH_le, hs.card_eq⟩
        exact (four_le_length_of_isCycle_of_cliqueFree hcfH hc).trans hle
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      hdouble] at hsum
    omega

end BridgelessBound

/-! ### 3. Combinatorial reduction and sharp Euler planar edge bounds -/

section PlanarEdgeBounds

variable {V : Type*}

private lemma ncard_edgeSet_eq_zero_of_card_le_one [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V ≤ 1) : G.edgeSet.ncard = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have hsub : Subsingleton V :=
    Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])
  have hempty : G.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, mem_empty_iff_false, iff_false]
    intro hadj
    exact hadj.ne (Subsingleton.elim u v)
  simp [hempty]

private lemma ncard_edgeSet_le_one_of_card_eq_two [Finite V] {G : SimpleGraph V}
    (hV : Nat.card V = 2) : G.edgeSet.ncard ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : (Finset.univ : Finset V).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hV
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcard
  have hsub : G.edgeSet ⊆ ({s(u, v)} : Set (Sym2 V)) := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have ha : a = u ∨ a = v := by
      have : a ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ a
      simpa using this
    have hb : b = u ∨ b = v := by
      have : b ∈ ({u, v} : Finset V) := hpair ▸ Finset.mem_univ b
      simpa using this
    have hab : a ≠ b := (G.mem_edgeSet.mp he).ne
    simp only [mem_singleton_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

private lemma ncard_edgeSet_partition [Finite V] {H : SimpleGraph V} {S : Set V}
    (hS : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S)) :
    H.edgeSet.ncard = (H.induce S).edgeSet.ncard + (H.induce Sᶜ).edgeSet.ncard := by
  let ES : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ S}
  let ESc : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ Sᶜ}
  have hunion : ES ∪ ESc = H.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_union, mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, mem_compl_iff, ES, ESc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hab
      by_cases ha : a ∈ S
      · left; exact ⟨hab, fun x hx ↦ hx.elim (fun h ↦ h ▸ ha) fun h ↦ h ▸ (hS hab).mp ha⟩
      · right; exact ⟨hab, fun x hx ↦
          hx.elim (fun h ↦ h ▸ ha) fun h hb ↦ ha ((hS hab).mpr (h ▸ hb))⟩
  have hdisj : Disjoint ES ESc := by
    refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    exact h2.2 a (Sym2.mem_mk_left a b) (h1.2 a (Sym2.mem_mk_left a b))
  have hcard_eq : ∀ (T : Set V), (H.induce T).edgeSet.ncard =
      ({e ∈ H.edgeSet | ∀ x ∈ e, x ∈ T} : Set (Sym2 V)).ncard := by
    intro T
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    let f : (H.induce T).edgeSet → {e ∈ H.edgeSet | ∀ x ∈ e, x ∈ T} := fun ⟨e, he⟩ ↦
      ⟨Sym2.map Subtype.val e, by
        induction e using Sym2.ind with | _ a b =>
        refine ⟨he, fun x hx ↦ ?_⟩
        obtain ⟨y, _, rfl⟩ := Sym2.mem_map.mp hx
        exact y.property⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hEq ↦ Subtype.ext ?_, fun ⟨e, heH, heT⟩ ↦ ?_⟩
      · exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)
      · induction e using Sym2.ind with | _ a b =>
        have ha : a ∈ T := heT a (Sym2.mem_mk_left a b)
        have hb : b ∈ T := heT b (Sym2.mem_mk_right a b)
        exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), heH⟩, rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite ES) (Set.toFinite ESc),
    hcard_eq S, hcard_eq Sᶜ]

private lemma induce_cliqueFree {G : SimpleGraph V} {S : Set V} {k : ℕ} (hcf : G.CliqueFree k) :
    (G.induce S).CliqueFree k :=
  hcf.comap ⟨(SimpleGraph.Embedding.induce S).toCopy⟩

private lemma euler_edge_bounds_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsTopologicallyPlanar →
      (3 ≤ n → G.edgeSet.ncard + 6 ≤ 3 * n) ∧
        (3 ≤ n → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG
    by_cases hn3 : 3 ≤ n
    · have hneV : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
      by_cases hacyc : G.IsAcyclic
      · have hforest : G.edgeSet.ncard + 1 ≤ n := hcard ▸ hacyc.ncard_edgeSet_add_one_le_card
        exact ⟨fun _ ↦ by omega, fun _ _ ↦ by omega⟩
      · have hsplit : ∀ (S : Set V) (k : ℕ), S.Nonempty → Sᶜ.Nonempty → k ≤ 1 →
            G.edgeSet.ncard = (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + k →
            (G.edgeSet.ncard + 6 ≤ 3 * n) ∧
              (G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * n) := by
          intro S k hSne hScne hk hedge
          have hsumV : Nat.card S + Nat.card (Sᶜ : Set V) = n := by
            rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hcard]
            exact Set.ncard_add_ncard_compl S
          have hS_pos : 0 < Nat.card S := by
            rw [Nat.card_coe_set_eq]
            exact (Set.ncard_pos (Set.toFinite S)).mpr hSne
          have hSc_pos : 0 < Nat.card (Sᶜ : Set V) := by
            rw [Nat.card_coe_set_eq]
            exact (Set.ncard_pos (Set.toFinite Sᶜ)).mpr hScne
          have hS_lt : Nat.card S < n := by omega
          have hSc_lt : Nat.card (Sᶜ : Set V) < n := by omega
          have ihS := ih (Nat.card S) hS_lt rfl (hG.induce S)
          have ihSc := ih (Nat.card (Sᶜ : Set V)) hSc_lt rfl (hG.induce Sᶜ)
          have hS_small : Nat.card S < 3 → (G.induce S).edgeSet.ncard + 1 ≤ Nat.card S := by
            intro hlt
            rcases (by omega : Nat.card S = 1 ∨ Nat.card S = 2) with h1 | h2
            · have := ncard_edgeSet_eq_zero_of_card_le_one (G := G.induce S) (by omega); omega
            · have := ncard_edgeSet_le_one_of_card_eq_two (G := G.induce S) h2; omega
          have hSc_small : Nat.card (Sᶜ : Set V) < 3 →
              (G.induce Sᶜ).edgeSet.ncard + 1 ≤ Nat.card (Sᶜ : Set V) := by
            intro hlt
            rcases (by omega : Nat.card (Sᶜ : Set V) = 1 ∨ Nat.card (Sᶜ : Set V) = 2) with h1 | h2
            · have := ncard_edgeSet_eq_zero_of_card_le_one (G := G.induce Sᶜ) (by omega); omega
            · have := ncard_edgeSet_le_one_of_card_eq_two (G := G.induce Sᶜ) h2; omega
          constructor
          · by_cases hS3 : 3 ≤ Nat.card S <;> by_cases hSc3 : 3 ≤ Nat.card (Sᶜ : Set V)
            · have := ihS.1 hS3; have := ihSc.1 hSc3; omega
            · have := ihS.1 hS3; have := hSc_small (by omega); omega
            · have := ihSc.1 hSc3; have := hS_small (by omega); omega
            · have := hS_small (by omega); have := hSc_small (by omega); omega
          · intro hcf
            by_cases hS3 : 3 ≤ Nat.card S <;> by_cases hSc3 : 3 ≤ Nat.card (Sᶜ : Set V)
            · have := ihS.2 hS3 (induce_cliqueFree hcf)
              have := ihSc.2 hSc3 (induce_cliqueFree hcf)
              omega
            · have := ihS.2 hS3 (induce_cliqueFree hcf); have := hSc_small (by omega); omega
            · have := ihSc.2 hSc3 (induce_cliqueFree hcf); have := hS_small (by omega); omega
            · have := hS_small (by omega); have := hSc_small (by omega); omega
        by_cases hconn : G.Connected
        · by_cases hbr : ∃ e ∈ G.edgeSet, G.IsBridge e
          · obtain ⟨e, he, hbe⟩ := hbr
            induction e using Sym2.ind with | _ u v =>
            let H := G.deleteEdges {s(u, v)}
            let S : Set V := {w : V | H.Reachable u w}
            have hnot_reach : ¬ H.Reachable u v := (isBridge_iff (G := G)).mp hbe
            have hS_closed : ∀ ⦃a b : V⦄, H.Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦
              ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
            have hHS : H.induce S = G.induce S := by
              ext ⟨a, ha⟩ ⟨b, hb⟩
              simp only [induce_adj, H, deleteEdges_adj, mem_singleton_iff, and_iff_left_iff_imp]
              intro _ heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnot_reach hb
              · exact hnot_reach ha
            have hHSc : H.induce Sᶜ = G.induce Sᶜ := by
              ext ⟨a, ha⟩ ⟨b, hb⟩
              simp only [induce_adj, H, deleteEdges_adj, mem_singleton_iff, and_iff_left_iff_imp]
              intro _ heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ha (SimpleGraph.Reachable.refl _)
              · exact hb (SimpleGraph.Reachable.refl _)
            have hedge : G.edgeSet.ncard =
                (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + 1 := by
              have h1 : H.edgeSet = G.edgeSet \ {s(u, v)} := edgeSet_deleteEdges {s(u, v)}
              have h2 := Set.ncard_sdiff_singleton_add_one he (Set.toFinite G.edgeSet)
              rw [← h1, ncard_edgeSet_partition hS_closed, hHS, hHSc] at h2
              exact h2.symm
            have hres := hsplit S 1 ⟨u, SimpleGraph.Reachable.refl u⟩ ⟨v, hnot_reach⟩ le_rfl hedge
            exact ⟨fun _ ↦ hres.1, fun _ ↦ hres.2⟩
          · push Not at hbr
            have hres := bridgeless_euler_bounds hG hconn hacyc hbr
            rw [hcard] at hres
            exact ⟨fun _ ↦ hres.1, fun _ ↦ hres.2⟩
        · obtain ⟨v₀⟩ := hneV
          let S : Set V := {w : V | G.Reachable v₀ w}
          have hScne : Sᶜ.Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
            refine hconn (@SimpleGraph.Connected.mk _ G (fun a b ↦ ?_) ⟨v₀⟩)
            have ha : G.Reachable v₀ a := by
              change a ∈ S; rw [hempty]; trivial
            have hb : G.Reachable v₀ b := by
              change b ∈ S; rw [hempty]; trivial
            exact ha.symm.trans hb
          have hS_closed : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S ↔ b ∈ S) := fun a b hab ↦
            ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
          have hedge : G.edgeSet.ncard =
              (G.induce S).edgeSet.ncard + (G.induce Sᶜ).edgeSet.ncard + 0 := by
            rw [add_zero]
            exact ncard_edgeSet_partition hS_closed
          have hres := hsplit S 0 ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ hScne (Nat.zero_le 1) hedge
          exact ⟨fun _ ↦ hres.1, fun _ ↦ hres.2⟩
    · exact ⟨fun h ↦ (hn3 h).elim, fun h _ ↦ (hn3 h).elim⟩

/-- **Euler's Planar Edge Bounds**: every finite topologically planar simple graph `G` with
`3 ≤ Nat.card V` satisfies `|E(G)| + 6 ≤ 3 |V|`, and if `G` is triangle-free (`G.CliqueFree 3`),
then `|E(G)| + 4 ≤ 2 |V|`. -/
theorem IsTopologicallyPlanar.euler_edge_bounds [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    (3 ≤ Nat.card V → G.edgeSet.ncard + 6 ≤ 3 * Nat.card V) ∧
      (3 ≤ Nat.card V → G.CliqueFree 3 → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V) :=
  euler_edge_bounds_aux (Nat.card V) rfl hG

end PlanarEdgeBounds

end SimpleGraph
