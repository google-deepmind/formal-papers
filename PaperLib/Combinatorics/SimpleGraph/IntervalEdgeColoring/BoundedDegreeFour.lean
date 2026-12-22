/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.IntervalEdgeColoring.Impropriety

import PaperLib.Combinatorics.GraphFactor.Multigraph
import TauCeti.Combinatorics.Graph.Simple

/-!
# Improper Interval Edge Colorings of Graphs with Maximum Degree at Most 4

Every finite loopless multigraph (`Graph α β`) in which every vertex has degree at most `4` admits
an edge `2`-coloring in which each color appears on at most `2` edges incident to every vertex.
Applying this to `Graph.ofSimpleGraph G` yields a `2`-improper interval edge coloring for every
finite simple graph with maximum degree at most `4`, establishing
`G.intervalColoringImpropriety ≤ 2`.

The multigraph proof reduces directly to Petersen's `2`-factorability theorem
(`Graph.isKFactorable_two_of_degree_eq_two_mul` in
`PaperLib.Combinatorics.GraphFactor.Multigraph`) by doubling the multigraph and joining the two
copies of each vertex `v` with `4 - G.degree v` bridge edges to obtain a loopless `4`-regular
multigraph.

## Main results

- `PaperLib.Graph.exists_edgeColor_bool_ncard_le_two_of_degree_le_four`
- `PaperLib.SimpleGraph.exists_edgeLabeling_bool_ncard_le_two_of_forall_ncard_neighborSet_le_four`
- `PaperLib.SimpleGraph.intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_four`
- `PaperLib.SimpleGraph.intervalColoringImpropriety_le_two_of_maxDegree_le_four`
- `PaperLib.SimpleGraph.exists_isImproperIntervalColoring_two_of_maxDegree_le_four`

## References

* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. 15 (1891), 193–220.
* C. J. Casselgren and P. A. Petrosyan, *Improper interval edge colorings of graphs*,
  Discrete Applied Mathematics 305 (2021), 164–178.
* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe u v

namespace PaperLib

open scoped _root_.Graph

namespace Graph

/-! ### Doubling reduction and `2`-factor coloring for loopless multigraphs of degree `≤ 4` -/

private noncomputable def doubledFourReg {α : Type u} {β : Type v} (G : _root_.Graph α β) :
    _root_.Graph (V(G) × Bool)
      (E(G) ⊕ E(G) ⊕ Σ v : V(G), Fin (4 - G.degree v.val)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u w := match e with
    | .inl e₀ => u.2 = false ∧ w.2 = false ∧ G.IsLink e₀.val u.1.val w.1.val
    | .inr (.inl e₀) => u.2 = true ∧ w.2 = true ∧ G.IsLink e₀.val u.1.val w.1.val
    | .inr (.inr ⟨v, _⟩) => (u = (v, false) ∧ w = (v, true)) ∨ (u = (v, true) ∧ w = (v, false))
  isLink_symm e _ := ⟨fun u w h ↦ by
    rcases e with e₀ | e₀ | ⟨v, i⟩
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink e u w p q h₁ h₂ := by
    rcases e with e₀ | e₀ | ⟨v, i⟩
    · rcases G.eq_or_eq_of_isLink_of_isLink h₁.2.2 h₂.2.2 with hup | huq
      · exact Or.inl (Prod.ext (Subtype.ext hup) (h₁.1.trans h₂.1.symm))
      · exact Or.inr (Prod.ext (Subtype.ext huq) (h₁.1.trans h₂.2.1.symm))
    · rcases G.eq_or_eq_of_isLink_of_isLink h₁.2.2 h₂.2.2 with hup | huq
      · exact Or.inl (Prod.ext (Subtype.ext hup) (h₁.1.trans h₂.1.symm))
      · exact Or.inr (Prod.ext (Subtype.ext huq) (h₁.1.trans h₂.2.1.symm))
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ e⟩
    rcases e with e₀ | e₀ | ⟨v, i⟩
    · obtain ⟨x, y, hxy⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet e₀.property
      exact ⟨(⟨x, hxy.left_mem⟩, false), (⟨y, hxy.right_mem⟩, false), rfl, rfl, hxy⟩
    · obtain ⟨x, y, hxy⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet e₀.property
      exact ⟨(⟨x, hxy.left_mem⟩, true), (⟨y, hxy.right_mem⟩, true), rfl, rfl, hxy⟩
    · exact ⟨(v, false), (v, true), Or.inl ⟨rfl, rfl⟩⟩

private lemma doubledFourReg_loopless {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [G.Loopless] : (doubledFourReg G).Loopless where
  not_isLoopAt e u h := by
    rcases e with e₀ | e₀ | ⟨v, i⟩
    · exact G.not_isLoopAt e₀.val u.1.val h.2.2
    · exact G.not_isLoopAt e₀.val u.1.val h.2.2
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := congrArg Prod.snd (h1.symm.trans h2); cases this
      · have := congrArg Prod.snd (h1.symm.trans h2); cases this

private lemma doubledFourReg_inc_inl_iff {α : Type u} {β : Type v} (G : _root_.Graph α β)
    (e₀ : E(G)) (v : V(G)) (b : Bool) :
    (doubledFourReg G).Inc (Sum.inl e₀) (v, b) ↔ b = false ∧ G.Inc e₀.val v.val := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨hw.1, ⟨w.1.val, hw.2.2⟩⟩, fun ⟨hb, ⟨y, hy⟩⟩ ↦ ?_⟩
  subst hb
  exact ⟨(⟨y, hy.right_mem⟩, false), rfl, rfl, hy⟩

private lemma doubledFourReg_inc_inr_inl_iff {α : Type u} {β : Type v} (G : _root_.Graph α β)
    (e₀ : E(G)) (v : V(G)) (b : Bool) :
    (doubledFourReg G).Inc (Sum.inr (Sum.inl e₀)) (v, b) ↔ b = true ∧ G.Inc e₀.val v.val := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨hw.1, ⟨w.1.val, hw.2.2⟩⟩, fun ⟨hb, ⟨y, hy⟩⟩ ↦ ?_⟩
  subst hb
  exact ⟨(⟨y, hy.right_mem⟩, true), rfl, rfl, hy⟩

private lemma doubledFourReg_inc_bridge_iff {α : Type u} {β : Type v} (G : _root_.Graph α β)
    (p : Σ w : V(G), Fin (4 - G.degree w.val)) (v : V(G)) (b : Bool) :
    (doubledFourReg G).Inc (Sum.inr (Sum.inr p)) (v, b) ↔ p.1 = v := by
  rcases p with ⟨w, i⟩
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (congrArg Prod.fst h1).symm
  · subst hw
    cases b
    · exact ⟨(w, true), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(w, false), Or.inr ⟨rfl, rfl⟩⟩

private lemma doubledFourReg_degree_eq_four {α : Type u} {β : Type v} (G : _root_.Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (hΔ : ∀ v ∈ V(G), G.degree v ≤ 4)
    (u : V(doubledFourReg G)) : (doubledFourReg G).degree u.val = 4 := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  have : Fintype E(G) := Fintype.ofFinite E(G)
  let _ := doubledFourReg_loopless G
  let E' := E(G) ⊕ E(G) ⊕ Σ w : V(G), Fin (4 - G.degree w.val)
  rcases u with ⟨⟨v, b⟩, _⟩
  rw [_root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def]
  have hcard_inc : ((doubledFourReg G).incidenceSet (v, b)).ncard =
      (Finset.univ.filter fun e : E' ↦ (doubledFourReg G).Inc e (v, b)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    rw [_root_.Graph.mem_incidenceSet, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h⟩, And.right⟩
  have hcard_G :
      (Finset.univ.filter fun e₀ : E(G) ↦ G.Inc e₀.val v.val).card = G.degree v.val := by
    rw [_root_.Graph.degree_eq_incidenceCount, _root_.Graph.incidenceCount_def]
    have hfinG : (G.incidenceSet v.val).Finite := (Set.toFinite E(G)).subset
      (G.incidenceSet_subset_edgeSet v.val)
    rw [← hfinG.coe_toFinset, Set.ncard_coe_finset]
    refine Finset.card_bij (fun e₀ _ ↦ e₀.val)
      (fun e₀ he₀ ↦ hfinG.mem_toFinset.mpr ((Finset.mem_filter.mp he₀).2))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, G.incidenceSet_subset_edgeSet v.val (hfinG.mem_toFinset.mp he)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfinG.mem_toFinset.mp he⟩, rfl⟩)
  have hcard_bridge :
      (Finset.univ.filter fun p : Σ w : V(G), Fin (4 - G.degree w.val) ↦ p.1 = v).card =
        4 - G.degree v.val := by
    rw [← Fintype.card_fin (4 - G.degree v.val), ← Finset.card_univ]
    refine Finset.card_bij (fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ p.2)
      (fun _ _ ↦ Finset.mem_univ _)
      (by
        rintro ⟨w₁, i₁⟩ h₁ ⟨w₂, i₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        subst h₁; subst h₂
        simpa using heq)
      (fun i _ ↦ ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hsplit :
      (Finset.univ.filter fun e : E' ↦ (doubledFourReg G).Inc e (v, b)).card =
        (Finset.univ.filter fun e₀ : E(G) ↦ b = false ∧ G.Inc e₀.val v.val).card +
        ((Finset.univ.filter fun e₀ : E(G) ↦ b = true ∧ G.Inc e₀.val v.val).card +
          (Finset.univ.filter fun p : Σ w : V(G), Fin (4 - G.degree w.val) ↦ p.1 = v).card) := by
    rw [Finset.card_filter]
    dsimp only [E']
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
    congr 1
    · congr 1; ext e₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact doubledFourReg_inc_inl_iff G e₀ v b
    · congr 1
      · congr 1; ext e₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact doubledFourReg_inc_inr_inl_iff G e₀ v b
      · congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact doubledFourReg_inc_bridge_iff G p v b
  have hle4 : G.degree v.val ≤ 4 := hΔ v.val v.property
  rw [hcard_inc, hsplit, hcard_bridge]
  cases b
  · have h0 : (Finset.univ.filter fun e₀ : E(G) ↦
        (false : Bool) = true ∧ G.Inc e₀.val v.val).card = 0 := by simp
    have h1 : (Finset.univ.filter fun e₀ : E(G) ↦
        (false : Bool) = false ∧ G.Inc e₀.val v.val).card = G.degree v.val := by
      simpa using hcard_G
    rw [h0, h1]
    omega
  · have h0 : (Finset.univ.filter fun e₀ : E(G) ↦
        (true : Bool) = false ∧ G.Inc e₀.val v.val).card = 0 := by simp
    have h1 : (Finset.univ.filter fun e₀ : E(G) ↦
        (true : Bool) = true ∧ G.Inc e₀.val v.val).card = G.degree v.val := by
      simpa using hcard_G
    rw [h0, h1]
    omega

/-- Every finite loopless multigraph in which every vertex has degree at most `4` admits an edge
`2`-coloring in which every color appears on at most `2` edges incident to each vertex. -/
theorem exists_edgeColor_bool_ncard_le_two_of_degree_le_four
    {α : Type u} {β : Type v} (G : _root_.Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hΔ : ∀ v ∈ V(G), G.degree v ≤ 4) :
    ∃ c : β → Bool, ∀ v ∈ V(G), ∀ b : Bool, (G.incidenceSet v ∩ {e | c e = b}).ncard ≤ 2 := by
  classical
  let G' := doubledFourReg G
  let _ := doubledFourReg_loopless G
  have : Finite V(G') := inferInstanceAs (Finite (Set.univ : Set (V(G) × Bool)))
  have : Finite E(G') := inferInstanceAs
    (Finite (Set.univ : Set (E(G) ⊕ E(G) ⊕ Σ w : V(G), Fin (4 - G.degree w.val))))
  obtain ⟨E, _, _, hE_union, hE_fac⟩ := _root_.Graph.isKFactorable_iff.mp
    (G'.isKFactorable_two_of_degree_eq_two_mul (k := 2) (doubledFourReg_degree_eq_four G hΔ))
  let c : β → Bool := fun e ↦ if he : e ∈ E(G) then decide (Sum.inl ⟨e, he⟩ ∈ E 1) else false
  refine ⟨c, fun v hv b ↦ ?_⟩
  let i : Fin 2 := if b then 1 else 0
  let v' : V(G') := ⟨(⟨v, hv⟩, false), Set.mem_univ _⟩
  have hfac_deg : (G'.restrict (E i)).degree v'.val = 2 :=
    (_root_.Graph.isKFactor_iff_degree.mp (hE_fac i)).2 v'
  have hloop_empty : ((G'.restrict (E i)).loopSet v'.val) = ∅ := by
    ext e
    simp only [_root_.Graph.mem_loopSet, Set.mem_empty_iff_false, iff_false]
    intro hl
    exact G'.not_isLoopAt e v'.val (hl.mono _root_.Graph.restrict_le)
  have hfin_res : ((G'.restrict (E i)).incidenceSet v'.val).Finite := Set.toFinite _
  have hncard_res : ((G'.restrict (E i)).incidenceSet v'.val).ncard = 2 := by
    have hd := (G'.restrict (E i)).degree_eq_ncard_add_ncard hfin_res
    rw [hloop_empty, Set.ncard_empty, add_zero] at hd
    exact hd.symm.trans hfac_deg
  by_cases hne : (G.incidenceSet v ∩ {e | c e = b}).Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    let d₀ : E(G) := ⟨e₀, G.incidenceSet_subset_edgeSet v he₀.1⟩
    let f : β → E(G) ⊕ E(G) ⊕ Σ w : V(G), Fin (4 - G.degree w.val) := fun e ↦
      if he : e ∈ E(G) then Sum.inl ⟨e, he⟩ else Sum.inl d₀
    have hinj : Set.InjOn f (G.incidenceSet v ∩ {e | c e = b}) := by
      intro e₁ he₁ e₂ he₂ heq
      have h₁ : e₁ ∈ E(G) := G.incidenceSet_subset_edgeSet v he₁.1
      have h₂ : e₂ ∈ E(G) := G.incidenceSet_subset_edgeSet v he₂.1
      simp only [f, h₁, h₂, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff] at heq
      exact heq
    have hmaps : Set.MapsTo f (G.incidenceSet v ∩ {e | c e = b})
        ((G'.restrict (E i)).incidenceSet v'.val) := by
      intro e ⟨he_inc, he_col⟩
      have heE : e ∈ E(G) := G.incidenceSet_subset_edgeSet v he_inc
      simp only [f, heE, ↓reduceDIte, _root_.Graph.mem_incidenceSet, _root_.Graph.restrict_inc]
      refine ⟨(doubledFourReg_inc_inl_iff G ⟨e, heE⟩ ⟨v, hv⟩ false).mpr ⟨rfl, he_inc⟩, ?_⟩
      have hmem_union : Sum.inl ⟨e, heE⟩ ∈ ⋃ j : Fin 2, E j := by
        rw [hE_union]
        exact Set.mem_univ _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem_union
      have hcol : decide (Sum.inl ⟨e, heE⟩ ∈ E 1) = b := by simpa [c, heE] using he_col
      cases b
      · have hnot1 : Sum.inl ⟨e, heE⟩ ∉ E 1 := by simpa using hcol
        fin_cases j
        · exact hj
        · exact (hnot1 hj).elim
      · have hmem1 : Sum.inl ⟨e, heE⟩ ∈ E 1 := by simpa using hcol
        exact hmem1
    exact (Set.ncard_le_ncard_of_injOn f hmaps hinj hfin_res).trans_eq hncard_res
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le 2

end Graph

/-! ### `2`-improper interval edge colorings of simple graphs with `Δ(G) ≤ 4` -/

namespace SimpleGraph

open _root_.SimpleGraph

private lemma graphOfSimpleGraph_loopless {V : Type u} (G : _root_.SimpleGraph V) :
    (_root_.Graph.ofSimpleGraph G).Loopless :=
  _root_.Graph.loopless_iff_forall_ne_of_adj.mpr fun _ _ h ↦
    ((_root_.Graph.ofSimpleGraph_adj_iff _ _).mp h).ne

/-- Every finite simple graph with maximum degree at most `4` admits an edge `2`-coloring in which
every color appears on at most `2` edges incident to each vertex. -/
theorem exists_edgeLabeling_bool_ncard_le_two_of_forall_ncard_neighborSet_le_four
    {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 4) :
    ∃ C : G.EdgeLabeling Bool,
      ∀ (v : V) (b : Bool), (C.incidentColorNeighbors v b).ncard ≤ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Gg := _root_.Graph.ofSimpleGraph G
  let _ := graphOfSimpleGraph_loopless G
  have hΔg : ∀ v ∈ V(Gg), Gg.degree v ≤ 4 := fun v _ ↦ by
    have hdeg : Gg.degree v = G.degree v := _root_.Graph.degree_ofSimpleGraph G v
    have hnb : (G.neighborSet v).ncard = G.degree v := G.ncard_neighborSet v
    have := hΔ v
    omega
  obtain ⟨c, hc⟩ :=
    PaperLib.Graph.exists_edgeColor_bool_ncard_le_two_of_degree_le_four Gg hΔg
  let C : G.EdgeLabeling Bool :=
    EdgeLabeling.mk (fun u v _ ↦ c s(u, v)) (fun _ _ _ ↦ congrArg c Sym2.eq_swap)
  refine ⟨C, fun v b ↦ ?_⟩
  have hfin : (Gg.incidenceSet v ∩ {e | c e = b}).Finite := Set.toFinite _
  have hmaps : Set.MapsTo (fun u : V ↦ s(v, u)) (C.incidentColorNeighbors v b)
      (Gg.incidenceSet v ∩ {e | c e = b}) := by
    intro u hu
    obtain ⟨hadj, hcol⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu
    refine ⟨?_, ?_⟩
    · rw [_root_.Graph.mem_incidenceSet]
      exact ⟨u, rfl, G.mem_edgeSet.mpr hadj⟩
    · rw [← hcol, EdgeLabeling.get_eq]
      rfl
  have hinj : Set.InjOn (fun u : V ↦ s(v, u)) (C.incidentColorNeighbors v b) := by
    intro u₁ _ u₂ hu₂ heq
    obtain ⟨h₂, _⟩ := EdgeLabeling.mem_incidentColorNeighbors_iff.mp hu₂
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨hv, _⟩
    · exact h
    · exact (h₂.ne hv).elim
  exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin).trans (hc v (Set.mem_univ v) b)

/-- Every finite simple graph in which every vertex has at most `4` neighbors has interval coloring
impropriety at most `2`. -/
theorem intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_four
    {V : Type u} [Finite V] {G : _root_.SimpleGraph V}
    (hΔ : ∀ v : V, (G.neighborSet v).ncard ≤ 4) :
    G.intervalColoringImpropriety ≤ 2 := by
  obtain ⟨C, hC⟩ := exists_edgeLabeling_bool_ncard_le_two_of_forall_ncard_neighborSet_le_four hΔ
  let g : Bool → ℕ := fun b ↦ if b then 2 else 1
  have hg : Function.Injective g := by rintro (_ | _) (_ | _) h <;> simp [g] at h ⊢
  let C' : G.EdgeLabeling ℕ := C.compRight g
  refine intervalColoringImpropriety_le (C := C')
    ⟨fun v ↦ ?_, fun v c ↦ ⟨C'.finite_incidentColorNeighbors_of_finite v c, ?_⟩⟩
  · rw [EdgeLabeling.incidentColorSet_compRight, Set.ordConnected_def]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z ⟨hza, hzb⟩
    cases a <;> cases b <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at hza hzb
    · exact ⟨false, ha, by simp [g]; omega⟩
    · rcases (by omega : z = 1 ∨ z = 2) with rfl | rfl
      exacts [⟨false, ha, rfl⟩, ⟨true, hb, rfl⟩]
    · omega
    · exact ⟨true, ha, by simp [g]; omega⟩
  · by_cases hc : c ∈ Set.range g
    · obtain ⟨b, rfl⟩ := hc
      rw [C.incidentColorNeighbors_compRight_of_injective hg v b]
      exact hC v b
    · rw [C.incidentColorNeighbors_compRight_eq_empty g v hc, Set.ncard_empty]
      exact Nat.zero_le 2

/-- Every finite simple graph with `G.maxDegree ≤ 4` has impropriety at most `2`. -/
theorem intervalColoringImpropriety_le_two_of_maxDegree_le_four
    {V : Type u} [Fintype V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 4) :
    G.intervalColoringImpropriety ≤ 2 :=
  intervalColoringImpropriety_le_two_of_forall_ncard_neighborSet_le_four fun v ↦
    (by rw [G.coe_neighborFinset] : (G.neighborSet v).ncard = (G.neighborFinset v : Set V).ncard)
      |>.trans ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))
      |>.trans_le ((G.degree_le_maxDegree v).trans hΔ)

/-- Every finite simple graph with `G.maxDegree ≤ 4` admits a `2`-improper interval coloring. -/
theorem exists_isImproperIntervalColoring_two_of_maxDegree_le_four
    {V : Type u} [Fintype V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 4) :
    ∃ C : G.EdgeLabeling ℕ, G.IsImproperIntervalColoring 2 C :=
  (G.intervalColoringImpropriety_le_iff 2).mp
    (intervalColoringImpropriety_le_two_of_maxDegree_le_four hΔ)

end SimpleGraph

end PaperLib
