/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Absorption

/-!
# Erdős--Grünwald--Vázsonyi Characterization of Infinite Eulerian Multigraphs

This module proves the Erdős--Grünwald--Vázsonyi characterization of one-way (`ℕ`-indexed) and
two-way (`ℤ`-indexed) infinite Eulerian trails on universe-polymorphic multigraphs `Graph α β`,
together with locally finite and one-ended specializations and the planar integer lattice witness
`Graph.ofSimpleGraph (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ)`.

## Main declarations

* `Graph.SatisfiesEulerOne.exists_isOneWayEulerianTrail_of_odd_degree`,
  `Graph.SatisfiesEulerOne.exists_isOneWayEulerianTrail_of_infinite_incidenceSet`,
  `Graph.SatisfiesEulerOne.hasOneWayEulerianTrail`: sufficiency with prescribed initial vertex.
* `Graph.hasOneWayEulerianTrail_iff_satisfiesEulerOne`,
  `Graph.hasOneWayEulerianTrail_iff_of_locallyFinite`: one-way characterization and locally finite
  form.
* `Graph.SatisfiesEulerTwo.hasTwoWayEulerianTrail`,
  `Graph.hasTwoWayEulerianTrail_iff_satisfiesEulerTwo`,
  `Graph.hasTwoWayEulerianTrail_iff_of_locallyFinite`,
  `Graph.hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one`: two-way characterization and locally
  finite / one-ended forms.
* `Graph.hasTwoWayEulerianTrail_ofSimpleGraph_boxProd_hasse_int`: planar integer grid witness.

## References

* Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas, *Paths, Ends and The
  Separation Problem for Infinite Graphs*, arXiv:2409.03113 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Function
open scoped Graph SimpleGraph Sym2

universe u v

namespace Graph

private theorem even_of_add_eq_even {a b c : ℕ} (h : a + b = c) (hc : Even c) (hb : Even b) :
    Even a := by rcases hc with ⟨k₁, _⟩; rcases hb with ⟨k₂, _⟩; exact ⟨k₁ - k₂, by omega⟩

private theorem odd_of_add_eq_even {a b c : ℕ} (h : a + b = c) (hc : Even c) (hb : Odd b) :
    Odd a := by rcases hc with ⟨k₁, _⟩; rcases hb with ⟨k₂, _⟩; exact ⟨k₁ - k₂ - 1, by omega⟩

private theorem Connected.edgeCompl_empty {α : Type u} {β : Type v} {U : Graph α β}
    (hU : U.Connected) (hne : E(U).Nonempty) : U.edgeCompl ∅ = U := by
  refine (Compatible.of_le_le (U.edgeCompl_le ∅) le_rfl).ext ?_ (by simp)
  rw [vertexSet_edgeCompl_eq_activeVertexSet, deleteEdges_empty,
    hU.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hne]

/-! ### 1. Erdős--Grünwald--Vázsonyi Characterization of One-Way Infinite Trails -/

variable {α : Type u} {β : Type v}

private def IsOneWayState (C : Graph α β) (y : α) : Prop :=
  C.Connected ∧ E(C).Infinite ∧ C.edgeEndCount = 1 ∧ y ∈ V(C) ∧
    (((C.incidenceSet y).Finite ∧ Odd (C.degree y) ∧
        ∀ x ∈ V(C), x ≠ y → (C.incidenceSet x).Finite → Even (C.degree x)) ∨
      ((C.incidenceSet y).Infinite ∧
        ∀ x ∈ V(C), (C.incidenceSet x).Finite → Even (C.degree x)))

private theorem oneWay_step {C : Graph α β} {y : α} (hs : IsOneWayState C y) {e₀ : β}
    (he₀ : e₀ ∈ E(C)) :
    ∃ (F : Set β) (y' : α) (p : C.Walk y y'),
      e₀ ∈ F ∧ F ⊆ E(C) ∧ F.Finite ∧ 0 < p.length ∧ p.IsTrail ∧ {e | e ∈ p.edges} = F ∧
      IsOneWayState (C.edgeCompl F) y' := by
  classical
  obtain ⟨hC, hEinf, hend, hyV, hdegCase⟩ := hs
  rcases hdegCase with ⟨hyFin, hyOdd, hEvenNe⟩ | ⟨hyInf, hEvenAll⟩
  · obtain ⟨F, hSeedF, hFE, hFfin, hConnF, hC'conn, hC'inf, hC'end, hle1⟩ :=
      prepare_oneEnded_cut hC hEinf hend (insert_subset he₀ (C.incidenceSet_subset_edgeSet y))
        (hyFin.insert e₀) ⟨e₀, mem_insert _ _⟩
    have hySubF : C.incidenceSet y ⊆ F := (subset_insert e₀ _).trans hSeedF
    have hyNotC' : y ∉ V(C.edgeCompl F) := fun hyC' ↦ by
      obtain ⟨_, e, hinc, heNotF⟩ := (C.vertexSet_edgeCompl F) ▸ hyC'
      exact heNotF (hySubF ((C.mem_incidenceSet y e).mpr hinc))
    let H := C.edgeInduce F
    let _ : Finite V(H) := (C.finite_vertexSet_edgeInduce hFfin).to_subtype
    let _ : Finite E(H) := (C.finite_edgeSet_edgeInduce hFfin).to_subtype
    have hyOddH : Odd (H.degree y) :=
      (degree_edgeInduce_eq_of_notMem_edgeCompl (C := C) hFfin hyNotC').2 ▸ hyOdd
    let OddC' := {z ∈ V(C.edgeCompl F) | Odd (H.degree z)}
    have hOddEq : {x ∈ V(H) | Odd (H.degree x)} = insert y OddC' := by
      ext x; simp only [mem_ofPred_eq, mem_insert_iff, OddC']
      refine ⟨fun ⟨hxH, hodd⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hxY : x = y
        · exact .inl hxY
        · refine .inr ⟨?_, hodd⟩; by_contra hxNot
          have ⟨hfinX, hdegEq⟩ := degree_edgeInduce_eq_of_notMem_edgeCompl (C := C) hFfin hxNot
          exact (Nat.not_even_iff_odd.mpr hodd)
            (hdegEq ▸ hEvenNe x ((C.edgeInduce_le F).vertexSet_mono hxH) hxY hfinX)
      · rcases h with rfl | ⟨_, hodd⟩
        · exact ⟨mem_vertexSet_of_odd_degree hyOddH, hyOddH⟩
        · exact ⟨mem_vertexSet_of_odd_degree hodd, hodd⟩
    have hOddC'_fin : OddC'.Finite :=
      (C.finite_vertexSet_edgeInduce hFfin).subset fun _ ⟨_, ho⟩ ↦ mem_vertexSet_of_odd_degree ho
    have hEvenTot : Even {x ∈ V(H) | Odd (H.degree x)}.ncard := H.even_ncard_odd_degree
    rw [hOddEq, Set.ncard_insert_of_notMem (a := y) (s := OddC')
      (fun h ↦ hyNotC' h.1) hOddC'_fin] at hEvenTot
    have hCard1 : OddC'.ncard = 1 := by
      change OddC'.ncard ≤ 1 at hle1; rcases hEvenTot with ⟨m, hm⟩; omega
    obtain ⟨y', hy'Eq⟩ := Set.ncard_eq_one.mp hCard1
    have hy'Mem : y' ∈ OddC' := (Set.ext_iff.mp hy'Eq y').mpr (mem_singleton y')
    have hyy' : y ≠ y' := fun heq ↦ hyNotC' (heq ▸ hy'Mem.1)
    obtain ⟨pH, hpHeul⟩ := (H.exists_isEulerianTrail_iff_of_ne hyy').mpr
      ⟨hConnF.isActiveConnected, by rw [hOddEq, hy'Eq]⟩
    let p : C.Walk y y' := pH.mapLe (C.edgeInduce_le F)
    have hpEdges : {e | e ∈ p.edges} = F := by
      rw [Walk.edges_mapLe_eq_edges, (pH.isEulerianTrail_iff_setOf_mem_edges_eq.mp hpHeul).2,
        edgeSet_edgeInduce, inter_eq_right.mpr hFE]
    have he₀F : e₀ ∈ F := hSeedF (mem_insert _ _)
    have hpPos : 0 < p.length := by
      rw [← Walk.length_edges]
      exact List.length_pos_iff_exists_mem.mpr ⟨e₀, (Set.ext_iff.mp hpEdges e₀).mpr he₀F⟩
    have hEvenC'_ne (x : α) (hxC' : x ∈ V(C.edgeCompl F)) (hxy' : x ≠ y')
        (hxFin' : ((C.edgeCompl F).incidenceSet x).Finite) : Even ((C.edgeCompl F).degree x) := by
      have hxFin := (finite_incidenceSet_edgeCompl_iff hFfin x).mp hxFin'
      have hEvenH : Even (H.degree x) := by_contra fun hnotE ↦
        hxy' (mem_singleton_iff.mp (hy'Eq ▸ ⟨hxC', Nat.not_even_iff_odd.mp hnotE⟩))
      exact even_of_add_eq_even (degree_edgeCompl_add_degree_edgeInduce (C := C) hFfin hxFin)
        (hEvenNe x ((C.edgeCompl_le F).vertexSet_mono hxC') (fun h ↦ hyNotC' (h ▸ hxC')) hxFin)
        hEvenH
    have hs' : IsOneWayState (C.edgeCompl F) y' := by
      refine ⟨hC'conn, hC'inf, hC'end, hy'Mem.1, ?_⟩
      by_cases hy'Fin' : ((C.edgeCompl F).incidenceSet y').Finite
      · have hy'Fin := (finite_incidenceSet_edgeCompl_iff hFfin y').mp hy'Fin'
        exact .inl ⟨hy'Fin', odd_of_add_eq_even
          (degree_edgeCompl_add_degree_edgeInduce (C := C) hFfin hy'Fin)
          (hEvenNe y' ((C.edgeCompl_le F).vertexSet_mono hy'Mem.1) hyy'.symm hy'Fin) hy'Mem.2,
          hEvenC'_ne⟩
      · exact .inr ⟨hy'Fin', fun x hxC' hxFin' ↦
          hEvenC'_ne x hxC' (fun h ↦ hy'Fin' (h ▸ hxFin')) hxFin'⟩
    exact ⟨F, y', p, he₀F, hFE, hFfin, hpPos,
      (Walk.isTrail_mapLe _ pH).mpr (pH.isEulerianTrail_def.mp hpHeul).1, hpEdges, hs'⟩
  · obtain ⟨F, Q, he₀F, hFE, hFfin, hQeul, hQpos, hQedges, hC'conn, hC'inf, hC'end, hEvenC'⟩ :=
      exists_even_eulerianCircuit_step hC hEinf hend hEvenAll hyV he₀
    have hyInf' : ((C.edgeCompl F).incidenceSet y).Infinite :=
      fun hfin ↦ hyInf ((finite_incidenceSet_edgeCompl_iff hFfin y).mp hfin)
    obtain ⟨eRem, heRem⟩ := hyInf'.nonempty
    have hyC' := (((C.edgeCompl F).mem_incidenceSet y eRem).mp heRem).vertex_mem
    let p : C.Walk y y := Q.mapLe (C.edgeInduce_le F)
    exact ⟨F, y, p, he₀F, hFE, hFfin, by simpa [p, Walk.length_mapLe] using hQpos,
      (Walk.isTrail_mapLe _ Q).mpr (Q.isEulerianTrail_def.mp hQeul).1,
      by simpa [p, Walk.edges_mapLe_eq_edges] using hQedges,
      ⟨hC'conn, hC'inf, hC'end, hyC', .inr ⟨hyInf', hEvenC'⟩⟩⟩

private structure OneWayIter (G : Graph α β) where
  C : Graph α β
  y : α
  hle : C ≤ G
  hst : IsOneWayState C y

private theorem exists_isOneWayEulerianTrail_from_state {G : Graph α β} {y₀ : α}
    (hcnt : E(G).Countable) (hs₀ : IsOneWayState G y₀) :
    ∃ (v : ℕ → α) (e : ℕ → β), v 0 = y₀ ∧ G.IsOneWayEulerianTrail v e := by
  classical
  obtain ⟨g, hg⟩ := (Set.countable_iff_exists_surjective hs₀.2.1.nonempty).mp hcnt
  let pickEdge (S : OneWayIter G) (k : ℕ) : β :=
    if (g k).val ∈ E(S.C) then (g k).val else S.hst.2.1.nonempty.some
  have hpickMem (S : OneWayIter G) (k : ℕ) : pickEdge S k ∈ E(S.C) := by
    dsimp only [pickEdge]; split_ifs with h <;> [exact h; exact S.hst.2.1.nonempty.some_mem]
  let stepSpec (S : OneWayIter G) (k : ℕ) := oneWay_step S.hst (hpickMem S k)
  let nextIter (S : OneWayIter G) (k : ℕ) : OneWayIter G :=
    let F := (stepSpec S k).choose
    ⟨S.C.edgeCompl F, (stepSpec S k).choose_spec.choose, (S.C.edgeCompl_le F).trans S.hle,
      (stepSpec S k).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2⟩
  let iter (k : ℕ) : OneWayIter G := Nat.rec ⟨G, y₀, le_rfl, hs₀⟩ (fun i S ↦ nextIter S i) k
  let stepWalk (k : ℕ) : G.Walk (iter k).y (iter (k + 1)).y :=
    ((stepSpec (iter k) k).choose_spec.choose_spec.choose).mapLe (iter k).hle
  have hW_prop (k : ℕ) : (chainWalk stepWalk k).IsTrail ∧ k ≤ (chainWalk stepWalk k).length ∧
      {e | e ∈ (chainWalk stepWalk k).edges} = E(G) \ E((iter k).C) := by
    induction k with
    | zero => exact ⟨(Walk.isTrail_def _).mpr (by simp), Nat.zero_le _, by simp [iter]⟩
    | succ k ih =>
      obtain ⟨htrailK, hlenK, hedK⟩ := ih
      let Fk := (stepSpec (iter k) k).choose
      let pk := (stepSpec (iter k) k).choose_spec.choose_spec.choose
      obtain ⟨_, hFkE, _, hpkPos, hpkTrail, hpkEdges, _⟩ :=
        (stepSpec (iter k) k).choose_spec.choose_spec.choose_spec
      have hstepEdges : {e | e ∈ (stepWalk k).edges} = Fk := by
        simpa only [stepWalk, Walk.edges_mapLe_eq_edges] using hpkEdges
      have htrail' : (chainWalk stepWalk (k + 1)).IsTrail := by
        rw [Walk.isTrail_def, chainWalk_succ, Walk.edges_append]
        refine List.nodup_append.mpr ⟨(Walk.isTrail_def _).mp htrailK,
          (Walk.isTrail_def _).mp ((Walk.isTrail_mapLe _ pk).mpr hpkTrail),
          fun f hf1 _ hf2 hfeq ↦ ?_⟩
        subst hfeq
        exact ((Set.ext_iff.mp hedK f).mp hf1).2 (hFkE ((Set.ext_iff.mp hstepEdges f).mp hf2))
      have hlen' : k + 1 ≤ (chainWalk stepWalk (k + 1)).length := by
        rw [chainWalk_succ, Walk.length_append]
        have hp : 0 < (stepWalk k).length := by
          simpa only [stepWalk, Walk.length_mapLe] using hpkPos
        omega
      have hed' : {e | e ∈ (chainWalk stepWalk (k + 1)).edges} = E(G) \ E((iter (k + 1)).C) := by
        have hun : {e | e ∈ (chainWalk stepWalk (k + 1)).edges} =
            {e | e ∈ (chainWalk stepWalk k).edges} ∪ {e | e ∈ (stepWalk k).edges} := by
          ext; simp only [chainWalk_succ, Walk.edges_append, List.mem_append, mem_union,
            mem_ofPred_eq]
        rw [hun, hedK, hstepEdges]
        exact sdiff_union_eq_sdiff_edgeCompl (iter k).hle hFkE
      exact ⟨htrail', hlen', hed'⟩
  obtain ⟨v, e, hv0, hl, hinj, hrange⟩ := exists_oneWay_of_chain stepWalk (fun k ↦ (hW_prop k).1)
    (fun N ↦ ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (hW_prop (N + 1)).2.1⟩)
  have hrangeG : Set.range e = E(G) := by
    rw [hrange]; refine Subset.antisymm (iUnion_subset fun k _ hf ↦ ((hW_prop k).2.2 ▸ hf).1) ?_
    intro f hfG; obtain ⟨k, hgk⟩ := hg ⟨f, hfG⟩
    refine mem_iUnion.mpr ⟨k + 1, (hW_prop (k + 1)).2.2.symm ▸ ⟨hfG, ?_⟩⟩
    change f ∉ E(((iter k).C).edgeCompl (stepSpec (iter k) k).choose)
    rw [edgeSet_edgeCompl]; rintro ⟨hfCk, hfNotFk⟩
    have hpickEq : pickEdge (iter k) k = f := by simp [pickEdge, congrArg Subtype.val hgk, hfCk]
    exact hfNotFk (hpickEq ▸ (stepSpec (iter k) k).choose_spec.choose_spec.choose_spec.1)
  exact ⟨v, e, hv0, (G.isOneWayEulerianTrail_def v e).mpr ⟨hl, hinj, hrangeG⟩⟩

/-- If `G.SatisfiesEulerOne` and `y₀ ∈ V(G)` has finite odd degree, then `G` admits a one-way
infinite Eulerian trail starting at `y₀`. -/
theorem SatisfiesEulerOne.exists_isOneWayEulerianTrail_of_odd_degree {G : Graph α β}
    (h : G.SatisfiesEulerOne) {y₀ : α} (hy₀V : y₀ ∈ V(G)) (hy₀Fin : (G.incidenceSet y₀).Finite)
    (hy₀Odd : Odd (G.degree y₀)) :
    ∃ (v : ℕ → α) (e : ℕ → β), v 0 = y₀ ∧ G.IsOneWayEulerianTrail v e := by
  obtain ⟨hG, hcnt, hend, hdeg⟩ := G.satisfiesEulerOne_def.mp h
  rcases hdeg with ⟨u, ⟨_, _, _⟩, huUniq⟩ | ⟨_, hAllEven⟩
  · obtain rfl : y₀ = u := huUniq y₀ ⟨hy₀V, hy₀Fin, hy₀Odd⟩
    refine exists_isOneWayEulerianTrail_from_state hcnt ⟨hG,
      infinite_edgeSet_of_edgeEndCount_eq_one hend, hend, hy₀V,
      .inl ⟨hy₀Fin, hy₀Odd, fun x hxV hxne hxFin ↦ ?_⟩⟩
    by_contra hnotE; exact hxne (huUniq x ⟨hxV, hxFin, Nat.not_even_iff_odd.mp hnotE⟩)
  · exact ((Nat.not_even_iff_odd.mpr hy₀Odd) (hAllEven y₀ hy₀V hy₀Fin)).elim

/-- If `G.SatisfiesEulerOne`, every finite-incidence vertex has even degree, and `y₀ ∈ V(G)` has
infinite incidence, then `G` admits a one-way infinite Eulerian trail starting at `y₀`. -/
theorem SatisfiesEulerOne.exists_isOneWayEulerianTrail_of_infinite_incidenceSet {G : Graph α β}
    (h : G.SatisfiesEulerOne) (heven : ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x))
    {y₀ : α} (hy₀V : y₀ ∈ V(G)) (hy₀Inf : (G.incidenceSet y₀).Infinite) :
    ∃ (v : ℕ → α) (e : ℕ → β), v 0 = y₀ ∧ G.IsOneWayEulerianTrail v e := by
  obtain ⟨hG, hcnt, hend, _⟩ := G.satisfiesEulerOne_def.mp h
  exact exists_isOneWayEulerianTrail_from_state hcnt
    ⟨hG, infinite_edgeSet_of_edgeEndCount_eq_one hend, hend, hy₀V, .inr ⟨hy₀Inf, heven⟩⟩

/-- **Sufficiency for One-Way Infinite Eulerian Trails**: `G.SatisfiesEulerOne` implies
`G.HasOneWayEulerianTrail`. -/
theorem SatisfiesEulerOne.hasOneWayEulerianTrail {G : Graph α β} (h : G.SatisfiesEulerOne) :
    G.HasOneWayEulerianTrail := by
  rcases (G.satisfiesEulerOne_def.mp h).2.2.2 with ⟨y₀, ⟨hy₀V, hy₀Fin, hy₀Odd⟩, _⟩ |
    ⟨⟨y₀, hy₀V, hy₀Inf⟩, heven⟩
  · obtain ⟨v, e, _, ht⟩ := h.exists_isOneWayEulerianTrail_of_odd_degree hy₀V hy₀Fin hy₀Odd
    exact G.hasOneWayEulerianTrail_def.mpr ⟨v, e, ht⟩
  · obtain ⟨v, e, _, ht⟩ := h.exists_isOneWayEulerianTrail_of_infinite_incidenceSet heven hy₀V
      hy₀Inf
    exact G.hasOneWayEulerianTrail_def.mpr ⟨v, e, ht⟩

/-- **Erdős--Grünwald--Vázsonyi One-Way Characterization**: a connected multigraph `G` admits a
one-way (`ℕ`-indexed) infinite Eulerian trail if and only if `G.SatisfiesEulerOne`. -/
theorem hasOneWayEulerianTrail_iff_satisfiesEulerOne {G : Graph α β} (hG : G.Connected) :
    G.HasOneWayEulerianTrail ↔ G.SatisfiesEulerOne :=
  ⟨fun h ↦ h.satisfiesEulerOne hG, SatisfiesEulerOne.hasOneWayEulerianTrail⟩

/-- Locally finite specialization of the Erdős--Grünwald--Vázsonyi one-way characterization. -/
theorem hasOneWayEulerianTrail_iff_of_locallyFinite {G : Graph α β} (hG : G.Connected)
    (hloc : ∀ x ∈ V(G), (G.incidenceSet x).Finite) :
    G.HasOneWayEulerianTrail ↔
      E(G).Countable ∧ G.edgeEndCount = 1 ∧ ∃! x, x ∈ V(G) ∧ Odd (G.degree x) := by
  rw [hasOneWayEulerianTrail_iff_satisfiesEulerOne hG, satisfiesEulerOne_iff_of_locallyFinite hloc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hG, h⟩⟩

/-! ### 2. Erdős--Grünwald--Vázsonyi Characterization of Two-Way Infinite Trails -/

private def IsTwoWayOneEndState (C : Graph α β) (u : α) : Prop :=
  C.Connected ∧ E(C).Infinite ∧ C.edgeEndCount = 1 ∧ u ∈ V(C) ∧
    ∀ x ∈ V(C), (C.incidenceSet x).Finite → Even (C.degree x)

private theorem twoWay_oneEnd_step {C : Graph α β} {u : α} (hs : IsTwoWayOneEndState C u)
    {e₀ : β} (he₀ : e₀ ∈ E(C)) (turn : Bool) :
    ∃ (F : Set β) (u' : α) (qL : C.Walk u u') (qR : C.Walk u' u),
      e₀ ∈ F ∧ F ⊆ E(C) ∧ F.Finite ∧
      qL.IsTrail ∧ qR.IsTrail ∧ Disjoint {e | e ∈ qL.edges} {e | e ∈ qR.edges} ∧
      {e | e ∈ qL.edges} ∪ {e | e ∈ qR.edges} = F ∧
      (turn = true → 0 < qL.length) ∧ (turn = false → 0 < qR.length) ∧
      IsTwoWayOneEndState (C.edgeCompl F) u' := by
  classical
  obtain ⟨hC, hEinf, hend, huV, hEvenAll⟩ := hs
  obtain ⟨F, Q, he₀F, hFE, hFfin, hQeul, hQpos, hQedges, hC'conn, hC'inf, hC'end, hEvenC'⟩ :=
    exists_even_eulerianCircuit_step hC hEinf hend hEvenAll huV he₀
  let H := C.edgeInduce F
  have huH : u ∈ V(H) := Q.support_subset_vertexSet_of_pos hQpos u Q.start_mem_support
  have hInterNe : (V(H) ∩ V(C.edgeCompl F)).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hC'conn.nonempty
    obtain ⟨_, ⟨r⟩⟩ := reachable_def.mp (hC.reachable huV ((C.edgeCompl_le F).vertexSet_mono hz₀))
    have hwalk {x b : α} (p : C.Walk x b) :
        x ∈ V(H) → b ∈ V(C.edgeCompl F) → (V(H) ∩ V(C.edgeCompl F)).Nonempty := by
      induction p with
      | nil => exact fun hx hb ↦ ⟨_, hx, hb⟩
      | @cons x _ _ e he _ ih =>
        refine fun hx hb ↦ if hx' : x ∈ V(C.edgeCompl F) then ⟨x, hx, hx'⟩ else ?_
        have heF : e ∈ F := by_contra fun hn ↦
          hx' ((C.vertexSet_edgeCompl F).symm ▸ ⟨he.left_mem, e, he.inc_left, hn⟩)
        exact ih ((C.edgeInduce_isLink F).mpr ⟨heF, he⟩).right_mem hb
    exact hwalk r huH hz₀
  obtain ⟨u', hu'H, hu'C'⟩ := hInterNe
  have hu'Supp : u' ∈ Q.support := by
    obtain ⟨f, hfF, w, hfw⟩ := (C.mem_vertexSet_edgeInduce_iff F).mp hu'H
    have hfH : H.IsLink f u' w := (C.edgeInduce_isLink F).mpr ⟨hfF, hfw⟩
    exact Q.mem_support_of_isLink_of_mem_edges hfH ((Q.isEulerianTrail_def.mp hQeul).2 hfH.edge_mem)
  have hs' : IsTwoWayOneEndState (C.edgeCompl F) u' := ⟨hC'conn, hC'inf, hC'end, hu'C', hEvenC'⟩
  have hQtrail : Q.IsTrail := (Q.isEulerianTrail_def.mp hQeul).1
  by_cases hu'u : u' = u
  · subst hu'u; cases turn
    · exact ⟨F, u', .nil, Q.mapLe (C.edgeInduce_le F), he₀F, hFE, hFfin,
        (Walk.isTrail_def _).mpr (by simp), (Walk.isTrail_mapLe _ Q).mpr hQtrail, by simp,
        by simp only [Walk.edges_nil, List.not_mem_nil, ofPred_false, empty_union,
          Walk.edges_mapLe_eq_edges, hQedges],
        fun h ↦ (Bool.false_ne_true h).elim, fun _ ↦ by simpa [Walk.length_mapLe] using hQpos, hs'⟩
    · exact ⟨F, u', Q.mapLe (C.edgeInduce_le F), .nil, he₀F, hFE, hFfin,
        (Walk.isTrail_mapLe _ Q).mpr hQtrail, (Walk.isTrail_def _).mpr (by simp), by simp,
        by simp only [Walk.edges_nil, List.not_mem_nil, ofPred_false, union_empty,
          Walk.edges_mapLe_eq_edges, hQedges],
        fun _ ↦ by simpa [Walk.length_mapLe] using hQpos,
        fun h ↦ (Bool.false_ne_true h.symm).elim, hs'⟩
  · let qLH := Q.takeUntil u' hu'Supp; let qRH := Q.dropUntil u' hu'Supp
    have hApp : qLH.append qRH = Q := Q.takeUntil_append_dropUntil hu'Supp
    have ⟨hN1, hN2, hDisjList⟩ := List.nodup_append.mp
      (Walk.edges_append qLH qRH ▸ hApp ▸ (Walk.isTrail_def Q).mp hQtrail)
    let qL := qLH.mapLe (C.edgeInduce_le F); let qR := qRH.mapLe (C.edgeInduce_le F)
    have hPosL : 0 < qL.length := by
      rw [Walk.length_mapLe]; by_contra h0; exact hu'u (qLH.eq_of_length_eq_zero (by omega)).symm
    have hPosR : 0 < qR.length := by
      rw [Walk.length_mapLe]; by_contra h0; exact hu'u (qRH.eq_of_length_eq_zero (by omega))
    have hUnion : {e | e ∈ qL.edges} ∪ {e | e ∈ qR.edges} = F := by
      ext e; simp only [qL, qR, Walk.edges_mapLe_eq_edges, mem_union, mem_ofPred_eq,
        ← List.mem_append, ← Walk.edges_append, hApp]; exact Set.ext_iff.mp hQedges e
    exact ⟨F, u', qL, qR, he₀F, hFE, hFfin,
      (Walk.isTrail_mapLe _ qLH).mpr ((Walk.isTrail_def _).mpr hN1),
      (Walk.isTrail_mapLe _ qRH).mpr ((Walk.isTrail_def _).mpr hN2),
      by rw [Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges]
         exact Set.disjoint_left.mpr fun e h1 h2 ↦ hDisjList e h1 e h2 rfl,
      hUnion, fun _ ↦ hPosL, fun _ ↦ hPosR, hs'⟩

private structure TwoWayIter (G : Graph α β) where
  C : Graph α β
  u : α
  hle : C ≤ G
  hst : IsTwoWayOneEndState C u

private theorem hasTwoWayEulerianTrail_of_oneEnded {G : Graph α β} (hG : G.Connected)
    (hcnt : E(G).Countable) (heven : ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x))
    (hend : G.edgeEndCount = 1) : G.HasTwoWayEulerianTrail := by
  classical
  have hEinf : E(G).Infinite := infinite_edgeSet_of_edgeEndCount_eq_one hend
  obtain ⟨u₀, hu₀⟩ := hG.nonempty
  have hs₀ : IsTwoWayOneEndState G u₀ := ⟨hG, hEinf, hend, hu₀, heven⟩
  obtain ⟨g, hg⟩ := (Set.countable_iff_exists_surjective hEinf.nonempty).mp hcnt
  let pickEdge (S : TwoWayIter G) (k : ℕ) : β :=
    if (g k).val ∈ E(S.C) then (g k).val else S.hst.2.1.nonempty.some
  have hpickMem (S : TwoWayIter G) (k : ℕ) : pickEdge S k ∈ E(S.C) := by
    dsimp only [pickEdge]; split_ifs with h <;> [exact h; exact S.hst.2.1.nonempty.some_mem]
  let stepSpec (S : TwoWayIter G) (k : ℕ) :=
    twoWay_oneEnd_step S.hst (hpickMem S k) (decide (k % 2 = 0))
  let nextIter (S : TwoWayIter G) (k : ℕ) : TwoWayIter G :=
    let F := (stepSpec S k).choose
    ⟨S.C.edgeCompl F, (stepSpec S k).choose_spec.choose, (S.C.edgeCompl_le F).trans S.hle,
      (stepSpec S k).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2⟩
  let iter : ℕ → TwoWayIter G := fun k ↦ Nat.rec ⟨G, u₀, le_rfl, hs₀⟩ (fun i S ↦ nextIter S i) k
  let sR (k : ℕ) : G.Walk (iter k).u (iter (k + 1)).u :=
    ((stepSpec (iter k) k).choose_spec.choose_spec.choose).mapLe (iter k).hle
  let sL (k : ℕ) : G.Walk (iter k).u (iter (k + 1)).u :=
    (((stepSpec (iter k) k).choose_spec.choose_spec.choose_spec.choose).reverse).mapLe (iter k).hle
  have hInv : ∀ k : ℕ, (chainWalk sL k).IsTrail ∧ (chainWalk sR k).IsTrail ∧
      Disjoint {e | e ∈ (chainWalk sL k).edges} {e | e ∈ (chainWalk sR k).edges} ∧
      {e | e ∈ (chainWalk sL k).edges} ∪ {e | e ∈ (chainWalk sR k).edges} =
        E(G) \ E((iter k).C) ∧
      k / 2 ≤ (chainWalk sL k).length ∧ (k + 1) / 2 ≤ (chainWalk sR k).length := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨(Walk.isTrail_def _).mpr (by simp), (Walk.isTrail_def _).mpr (by simp),
        by simp, by simp [iter], Nat.zero_le _, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨htL, htR, hdLRk, hcovK, hlenL, hlenR⟩ := ih
      let Fk := (stepSpec (iter k) k).choose
      let qL := (stepSpec (iter k) k).choose_spec.choose_spec.choose
      let qR := (stepSpec (iter k) k).choose_spec.choose_spec.choose_spec.choose
      obtain ⟨_, hFkE, _, hqLt, hqRt, hdq, huq, hposEven, hposOdd, _⟩ :=
        (stepSpec (iter k) k).choose_spec.choose_spec.choose_spec.choose_spec
      have huq' : {e | e ∈ qL.edges} ∪ {e | e ∈ qR.edges} = Fk := huq
      have hsL_ed : {e | e ∈ (sL k).edges} = {e | e ∈ qR.edges} := by
        ext e; change e ∈ (((qR.reverse).mapLe (iter k).hle).edges) ↔ e ∈ qR.edges
        rw [Walk.edges_mapLe_eq_edges, Walk.edges_reverse, List.mem_reverse]
      have hsR_ed : {e | e ∈ (sR k).edges} = {e | e ∈ qL.edges} := by
        ext e; change e ∈ ((qL.mapLe (iter k).hle).edges) ↔ e ∈ qL.edges
        rw [Walk.edges_mapLe_eq_edges]
      have hDisjPrev : Disjoint (E(G) \ E((iter k).C)) Fk :=
        Set.disjoint_left.mpr fun _ ⟨_, hnotC⟩ heFk ↦ hnotC (hFkE heFk)
      have htL' : (chainWalk sL (k + 1)).IsTrail := by
        rw [Walk.isTrail_def, chainWalk_succ, Walk.edges_append]
        have hsLt : (sL k).IsTrail :=
          (Walk.isTrail_mapLe _ _).mpr ((Walk.isTrail_reverse qR).mpr hqRt)
        refine List.nodup_append.mpr ⟨(Walk.isTrail_def _).mp htL, (Walk.isTrail_def _).mp hsLt,
          fun e he1 _ he2 heq ↦ ?_⟩
        subst heq
        have he1' : e ∈ E(G) \ E((iter k).C) :=
          (Set.ext_iff.mp hcovK e).mp (.inl he1)
        have he2' : e ∈ Fk :=
          (Set.ext_iff.mp huq' e).mp (.inr ((Set.ext_iff.mp hsL_ed e).mp he2))
        exact Set.disjoint_left.mp hDisjPrev he1' he2'
      have htR' : (chainWalk sR (k + 1)).IsTrail := by
        rw [Walk.isTrail_def, chainWalk_succ, Walk.edges_append]
        have hsRt : (sR k).IsTrail := (Walk.isTrail_mapLe _ _).mpr hqLt
        refine List.nodup_append.mpr ⟨(Walk.isTrail_def _).mp htR, (Walk.isTrail_def _).mp hsRt,
          fun e he1 _ he2 heq ↦ ?_⟩
        subst heq
        have he1' : e ∈ E(G) \ E((iter k).C) :=
          (Set.ext_iff.mp hcovK e).mp (.inr he1)
        have he2' : e ∈ Fk :=
          (Set.ext_iff.mp huq' e).mp (.inl ((Set.ext_iff.mp hsR_ed e).mp he2))
        exact Set.disjoint_left.mp hDisjPrev he1' he2'
      have heL_step : {e | e ∈ (chainWalk sL (k + 1)).edges} =
          {e | e ∈ (chainWalk sL k).edges} ∪ {e | e ∈ qR.edges} := by
        ext e; simp only [chainWalk_succ, Walk.edges_append, List.mem_append]
        exact or_congr_right (Set.ext_iff.mp hsL_ed e)
      have heR_step : {e | e ∈ (chainWalk sR (k + 1)).edges} =
          {e | e ∈ (chainWalk sR k).edges} ∪ {e | e ∈ qL.edges} := by
        ext e; simp only [chainWalk_succ, Walk.edges_append, List.mem_append]
        exact or_congr_right (Set.ext_iff.mp hsR_ed e)
      have hdLR' : Disjoint {e | e ∈ (chainWalk sL (k + 1)).edges}
          {e | e ∈ (chainWalk sR (k + 1)).edges} := by
        rw [heL_step, heR_step]
        exact Disjoint.union_left
          (Disjoint.union_right hdLRk
            (hDisjPrev.mono (hcovK ▸ subset_union_left) (huq' ▸ subset_union_left)))
          (Disjoint.union_right
            (hDisjPrev.symm.mono (huq' ▸ subset_union_right) (hcovK ▸ subset_union_right)) hdq.symm)
      have hcov' : {e | e ∈ (chainWalk sL (k + 1)).edges} ∪
          {e | e ∈ (chainWalk sR (k + 1)).edges} = E(G) \ E((iter (k + 1)).C) := by
        have hrearr : ({e | e ∈ (chainWalk sL k).edges} ∪ {e | e ∈ qR.edges}) ∪
            ({e | e ∈ (chainWalk sR k).edges} ∪ {e | e ∈ qL.edges}) =
            ({e | e ∈ (chainWalk sL k).edges} ∪ {e | e ∈ (chainWalk sR k).edges}) ∪
              ({e | e ∈ qL.edges} ∪ {e | e ∈ qR.edges}) := by ext; simp only [mem_union]; tauto
        rw [heL_step, heR_step, hrearr, hcovK, huq']
        exact sdiff_union_eq_sdiff_edgeCompl (iter k).hle hFkE
      have hlenL' : (k + 1) / 2 ≤ (chainWalk sL (k + 1)).length := by
        rw [chainWalk_succ, Walk.length_append]
        have hsL_len : (sL k).length = qR.length := by
          change ((qR.reverse).mapLe (iter k).hle).length = qR.length
          rw [Walk.length_mapLe, ← Walk.length_edges, ← Walk.length_edges,
            Walk.edges_reverse, List.length_reverse]
        rw [hsL_len]; by_cases hk : k % 2 = 0
        · omega
        · have hpos : 0 < qR.length := hposOdd (decide_eq_false hk); omega
      have hlenR' : (k + 2) / 2 ≤ (chainWalk sR (k + 1)).length := by
        rw [chainWalk_succ, Walk.length_append]
        have hsR_len : (sR k).length = qL.length := Walk.length_mapLe _ _
        rw [hsR_len]; by_cases hk : k % 2 = 0
        · have hpos : 0 < qL.length := hposEven (decide_eq_true hk); omega
        · omega
      exact ⟨htL', htR', hdLR', hcov', hlenL', hlenR'⟩
  obtain ⟨vL, eL, hvL0, hlL, hinjL, hrL⟩ := exists_oneWay_of_chain sL (fun k ↦ (hInv k).1)
    (fun N ↦ ⟨2 * (N + 1), by have hN := (hInv (2 * (N + 1))).2.2.2.2.1; omega⟩)
  obtain ⟨vR, eR, hvR0, hlR, hinjR, hrR⟩ := exists_oneWay_of_chain sR (fun k ↦ (hInv k).2.1)
    (fun N ↦ ⟨2 * (N + 1), by have hN := (hInv (2 * (N + 1))).2.2.2.2.2; omega⟩)
  have hdLR : Disjoint (Set.range eL) (Set.range eR) := by
    rw [hrL, hrR]; refine Set.disjoint_left.mpr fun _ hfL hfR ↦ ?_
    obtain ⟨k₁, h1⟩ := mem_iUnion.mp hfL; obtain ⟨k₂, h2⟩ := mem_iUnion.mp hfR
    exact Set.disjoint_left.mp (hInv (max k₁ k₂)).2.2.1
      (chainWalk_edges_mono sL (le_max_left k₁ k₂) h1)
      (chainWalk_edges_mono sR (le_max_right k₁ k₂) h2)
  have hcovAll : Set.range eL ∪ {f | f ∈ (Walk.nil : G.Walk u₀ u₀).edges} ∪ Set.range eR =
      E(G) := by
    simp only [Walk.edges_nil, List.not_mem_nil, ofPred_false, union_empty, hrL, hrR]
    refine Subset.antisymm (union_subset
      (iUnion_subset fun k _ hf ↦ ((Set.ext_iff.mp (hInv k).2.2.2.1 _).mp (.inl hf)).1)
      (iUnion_subset fun k _ hf ↦ ((Set.ext_iff.mp (hInv k).2.2.2.1 _).mp (.inr hf)).1))
      fun f hfG ↦ ?_
    obtain ⟨k, hgk⟩ := hg ⟨f, hfG⟩
    have hmemDiff : f ∈ E(G) \ E((iter (k + 1)).C) := by
      refine ⟨hfG, ?_⟩
      change f ∉ E(((iter k).C).edgeCompl (stepSpec (iter k) k).choose)
      rw [edgeSet_edgeCompl]; rintro ⟨hfCk, hfNotFk⟩
      have hpickEq : pickEdge (iter k) k = f := by simp [pickEdge, congrArg Subtype.val hgk, hfCk]
      exact hfNotFk
        (hpickEq ▸ (stepSpec (iter k) k).choose_spec.choose_spec.choose_spec.choose_spec.1)
    have hmemU : f ∈ {f | f ∈ (chainWalk sL (k + 1)).edges} ∪
        {f | f ∈ (chainWalk sR (k + 1)).edges} :=
      (Set.ext_iff.mp (hInv (k + 1)).2.2.2.1 f).mpr hmemDiff
    rcases hmemU with hfL | hfR <;>
      [exact .inl (mem_iUnion.mpr ⟨k + 1, hfL⟩); exact .inr (mem_iUnion.mpr ⟨k + 1, hfR⟩)]
  exact hasTwoWayEulerianTrail_of_splice (.nil : G.Walk u₀ u₀)
    ((Walk.isTrail_def _).mpr (by simp)) hvL0 hlL hinjL hvR0 hlR hinjR
    (by simp) (by simp) hdLR hcovAll

private theorem isConnectedComponentOf_of_closed {H K : Graph α β} (hH : H.Connected)
    (hHK : H ≤c K) : H.IsConnectedComponentOf K :=
  isConnectedComponentOf_iff.mpr ⟨hHK, hH.nonempty, fun _ hLK hLne hLH ↦
    hH.ext_of_isClosedSubgraph (hLK.anti_right hLH hHK.le) hLne⟩

private theorem edgeEndCount_one_of_twoEnded_split {G : Graph α β} (hend : G.edgeEndCount = 2)
    {F₁ : Set β} (hF₁ : F₁.Finite) {C₁ C₂ : Graph α β}
    (hC₁cl : C₁ ≤c G.deleteEdges F₁) (hC₂cl : C₂ ≤c G.deleteEdges F₁)
    (hC₁conn : C₁.Connected) (hC₂conn : C₂.Connected)
    (hC₁inf : E(C₁).Infinite) (hC₂inf : E(C₂).Infinite) (hDisjV : Disjoint V(C₁) V(C₂)) :
    C₁.edgeEndCount = 1 := by
  classical
  refine le_antisymm (edgeEndCount_le_iff.mpr fun S hSC₁ hSfin ↦ ?_)
    (hC₁conn.one_le_edgeEndCount hC₁inf)
  let F' := F₁ ∪ S
  have hDisjSC₂ : Disjoint S E(C₂) :=
    (disjoint_edgeSet_of_disjoint_vertexSet (hC₁cl.le.trans deleteEdges_le)
      (hC₂cl.le.trans deleteEdges_le) hDisjV).mono_left hSC₁
  have hC₁DelCl : C₁.deleteEdges S ≤c G.deleteEdges F' :=
    IsClosedSubgraph.mk'
      ((Compatible.of_le_le (deleteEdges_le.trans (hC₁cl.le.trans deleteEdges_le))
        deleteEdges_le).le_iff.mpr ⟨hC₁cl.le.vertexSet_mono, fun _ he ↦ by
          obtain ⟨heC₁, heNotS⟩ := (edgeSet_deleteEdges C₁ S) ▸ he
          obtain ⟨heG, heNotF₁⟩ := (edgeSet_deleteEdges G F₁) ▸ hC₁cl.le.edgeSet_mono heC₁
          exact (edgeSet_deleteEdges G F').symm ▸ ⟨heG, fun h ↦ h.elim heNotF₁ heNotS⟩⟩)
      fun _ _ hinc hx ↦ (edgeSet_deleteEdges C₁ S).symm ▸
        ⟨hC₁cl.closed ((deleteEdges_inc ..).mpr ⟨((deleteEdges_inc ..).mp hinc).1,
          fun h ↦ ((deleteEdges_inc ..).mp hinc).2 (.inl h)⟩) hx,
          fun h ↦ ((deleteEdges_inc ..).mp hinc).2 (.inr h)⟩
  have hC₂DelCl : C₂ ≤c G.deleteEdges F' :=
    IsClosedSubgraph.mk'
      ((Compatible.of_le_le (hC₂cl.le.trans deleteEdges_le) deleteEdges_le).le_iff.mpr
        ⟨hC₂cl.le.vertexSet_mono, fun _ he ↦ by
          obtain ⟨heG, heNotF₁⟩ := (edgeSet_deleteEdges G F₁) ▸ hC₂cl.le.edgeSet_mono he
          exact (edgeSet_deleteEdges G F').symm ▸
            ⟨heG, fun h ↦ h.elim heNotF₁ (Set.disjoint_right.mp hDisjSC₂ he)⟩⟩)
      fun _ _ hinc hx ↦ hC₂cl.closed ((deleteEdges_inc ..).mpr
        ⟨((deleteEdges_inc ..).mp hinc).1, fun h ↦ ((deleteEdges_inc ..).mp hinc).2 (.inl h)⟩) hx
  have hsub : Subsingleton {B : (C₁.deleteEdges S).ConnectedComponent // E(B.val).Infinite} :=
    ⟨fun B₁ B₂ ↦ by
      by_contra hne
      let c₀ : {Q : (G.deleteEdges F').ConnectedComponent // E(Q.val).Infinite} :=
        ⟨⟨C₂, isConnectedComponentOf_of_closed hC₂conn hC₂DelCl⟩, hC₂inf⟩
      let c₁ : {Q : (G.deleteEdges F').ConnectedComponent // E(Q.val).Infinite} :=
        ⟨⟨B₁.val.val, isConnectedComponentOf_of_closed B₁.val.property.connected
          (B₁.val.property.isClosedSubgraph.trans hC₁DelCl)⟩, B₁.property⟩
      let c₂ : {Q : (G.deleteEdges F').ConnectedComponent // E(Q.val).Infinite} :=
        ⟨⟨B₂.val.val, isConnectedComponentOf_of_closed B₂.val.property.connected
          (B₂.val.property.isClosedSubgraph.trans hC₁DelCl)⟩, B₂.property⟩
      have hne0 {B : (C₁.deleteEdges S).ConnectedComponent} (h : C₂ = B.val) : False :=
        let ⟨z, hz⟩ := B.property.nonempty
        Set.disjoint_left.mp hDisjV (B.property.le.vertexSet_mono hz) (h.symm ▸ hz)
      have hne01 : c₀ ≠ c₁ := fun h ↦ hne0 (congrArg (·.val.val) h)
      have hne02 : c₀ ≠ c₂ := fun h ↦ hne0 (congrArg (·.val.val) h)
      have hne12 : c₁ ≠ c₂ := fun h ↦ hne (Subtype.ext (Subtype.ext (congrArg (·.val.val) h)))
      let f : Fin 3 → {Q : (G.deleteEdges F').ConnectedComponent // E(Q.val).Infinite} :=
        fun i ↦ if i.val = 0 then c₀ else if i.val = 1 then c₁ else c₂
      have hinj : Function.Injective f := fun i j hij ↦ by
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        interval_cases i <;> interval_cases j <;> simp only [f, ↓reduceIte] at hij
        · rfl
        · exact (hne01 hij).elim
        · exact (hne02 hij).elim
        · exact (hne01 hij.symm).elim
        · rfl
        · exact (hne12 hij).elim
        · exact (hne02 hij.symm).elim
        · exact (hne12 hij.symm).elim
        · rfl
      have h3le2 : (3 : ℕ∞) ≤ 2 := calc
        (3 : ℕ∞) = ENat.card (Fin 3) := by simp
        _ ≤ G.infCompCount F' := (G.infCompCount_def F') ▸ ENat.card_le_card_of_injective hinj
        _ ≤ 2 := hend ▸ G.infCompCount_le_edgeEndCount (hF₁.union hSfin)
      exact absurd h3le2 (by decide)⟩
  rw [infCompCount_def]; exact ENat.card_le_one

private theorem isOneWayState_of_twoEnded_part {G Cp Co : Graph α β} {FS : Set β} {z₀ : α}
    (heven : ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x)) (hFSfin : FS.Finite)
    (hEd : E(G) \ FS = E(Cp) ∪ E(Co)) (hDV : Disjoint V(Cp) V(Co)) (hCpG : Cp ≤ G) (hCoG : Co ≤ G)
    (hCpC : Cp.Connected) (hCpI : E(Cp).Infinite) (hCpE : Cp.edgeEndCount = 1) (hz₀V : z₀ ∈ V(Cp))
    (hz₀Odd : Odd ((G.edgeInduce FS).degree z₀))
    (hzNe : ∀ z ∈ V(Cp), z ≠ z₀ → ¬ Odd ((G.edgeInduce FS).degree z)) :
    IsOneWayState Cp z₀ := by
  have hIncEq : ∀ z ∈ V(Cp), Cp.incidenceSet z = (G.edgeCompl FS).incidenceSet z := fun z hzCp ↦ by
    ext e; simp only [mem_incidenceSet, edgeCompl_inc]
    refine ⟨fun hi ↦ ⟨hi.mono hCpG, ((Set.ext_iff.mp hEd e).mpr (.inl hi.edge_mem)).2⟩, ?_⟩
    rintro ⟨hiG, hnFS⟩
    rcases (Set.ext_iff.mp hEd e).mp ⟨hiG.edge_mem, hnFS⟩ with heP | heO
    · exact inc_of_inc_super hCpG heP hiG
    · exact (Set.disjoint_left.mp hDV hzCp (inc_of_inc_super hCoG heO hiG).vertex_mem).elim
  have hDegEq : ∀ z ∈ V(Cp), Cp.degree z = (G.edgeCompl FS).degree z := fun z hzCp ↦
    degree_eq_of_incidenceSet_eq hCpG (G.edgeCompl_le FS) (hIncEq z hzCp)
  have hEvenNe (z : α) (hzCp : z ∈ V(Cp)) (hzne : z ≠ z₀) (hzFin : (Cp.incidenceSet z).Finite) :
      Even (Cp.degree z) := by
    have hzFinG := (finite_incidenceSet_edgeCompl_iff hFSfin z).mp (hIncEq z hzCp ▸ hzFin)
    exact even_of_add_eq_even
      (hDegEq z hzCp ▸ degree_edgeCompl_add_degree_edgeInduce (C := G) hFSfin hzFinG)
      (heven z (hCpG.vertexSet_mono hzCp) hzFinG) (Nat.not_odd_iff_even.mp (hzNe z hzCp hzne))
  refine ⟨hCpC, hCpI, hCpE, hz₀V, ?_⟩
  by_cases hz₀Fin : (Cp.incidenceSet z₀).Finite
  · have hz₀FinG := (finite_incidenceSet_edgeCompl_iff hFSfin z₀).mp (hIncEq z₀ hz₀V ▸ hz₀Fin)
    exact .inl ⟨hz₀Fin, odd_of_add_eq_even
      (hDegEq z₀ hz₀V ▸ degree_edgeCompl_add_degree_edgeInduce (C := G) hFSfin hz₀FinG)
      (heven z₀ (hCpG.vertexSet_mono hz₀V) hz₀FinG) hz₀Odd, hEvenNe⟩
  · exact .inr ⟨hz₀Fin, fun z hzCp hzFin ↦ hEvenNe z hzCp (fun h ↦ hz₀Fin (h ▸ hzFin)) hzFin⟩

private theorem hasTwoWayEulerianTrail_of_twoEnded {G : Graph α β} (hG : G.Connected)
    (hcnt : E(G).Countable) (heven : ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x))
    (hend : G.edgeEndCount = 2)
    (hnonsep : ∀ F : Set β, F ⊆ E(G) → F.Finite → (G.edgeInduce F).IsEven → G.infCompCount F = 1) :
    G.HasTwoWayEulerianTrail := by
  classical
  have hnotLe1 : ¬ G.edgeEndCount ≤ 1 := by rw [hend]; decide
  rw [edgeEndCount_le_iff] at hnotLe1; push Not at hnotLe1
  obtain ⟨F_raw, hFrawE, hFrawFin, hFrawGt1⟩ := hnotLe1
  have hFrawNe : F_raw.Nonempty := by_contra fun hemp ↦ by
    rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
    have _ : Finite G.ConnectedComponent := by
      simpa only [deleteEdges_empty] using hG.finite_connectedComponent_deleteEdges finite_empty
    have hc1 := G.componentCount_def.symm.trans (componentCount_eq_one_iff.mpr hG)
    have _ : Subsingleton G.ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact (not_le_of_gt hFrawGt1) (infCompCount_empty G ▸ ENat.card_le_one)
  obtain ⟨F₀, hFrawF₀, hF₀E, hF₀fin, hConn₀⟩ :=
    exists_connected_edgeInduce_superset hG hFrawE hFrawFin hFrawNe
  let F₁ := absorbFiniteSet G F₀
  obtain ⟨hF₀F₁, hF₁E, hF₁fin, hConn₁, _, hEdges₁, hVerts₁⟩ :=
    absorbFiniteSet_props hG hF₀E hF₀fin hConn₀
  have hCountF₀ : G.infCompCount F₀ = 2 := le_antisymm
    (hend ▸ G.infCompCount_le_edgeEndCount hF₀fin)
    ((Order.succ_le_of_lt hFrawGt1).trans (G.infCompCount_mono hFrawF₀ hF₀fin))
  let InfComp₀ := {U : (G.deleteEdges F₀).ConnectedComponent // E(U.val).Infinite}
  have _ : Finite (G.deleteEdges F₀).ConnectedComponent :=
    hG.finite_connectedComponent_deleteEdges hF₀fin
  let _ : Fintype InfComp₀ := Fintype.ofFinite InfComp₀
  have hCard2 : (Finset.univ : Finset InfComp₀).card = 2 := by
    have he : ENat.card InfComp₀ = 2 := (G.infCompCount_def F₀) ▸ hCountF₀
    rw [ENat.card_eq_coe_fintype_card, ← Finset.card_univ] at he; exact_mod_cast he
  obtain ⟨U₁, U₂, hU₁₂ne, hUnivEq⟩ := Finset.card_eq_two.mp hCard2
  have hCompOr (U : InfComp₀) : U = U₁ ∨ U = U₂ := by
    simpa using (hUnivEq ▸ Finset.mem_univ U : U ∈ ({U₁, U₂} : Finset InfComp₀))
  let C₁₀ := U₁.val.val; let C₂₀ := U₂.val.val
  have hDisjV₀ : Disjoint V(C₁₀) V(C₂₀) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hU₁₂ne (Subtype.ext (ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂))
  have hEdgesSplit : E(G) \ F₁ = E(C₁₀) ∪ E(C₂₀) := by
    rw [hEdges₁]; ext e; simp only [mem_iUnion, mem_union]
    refine ⟨fun ⟨U, he⟩ ↦ ?_, fun h ↦ h.elim (⟨U₁, ·⟩) (⟨U₂, ·⟩)⟩
    rcases hCompOr U with rfl | rfl <;> [exact .inl he; exact .inr he]
  have hClDel (U : InfComp₀) : U.val.val ≤c G.deleteEdges F₁ :=
    IsClosedSubgraph.mk'
      ((Compatible.of_le_le (U.val.property.le.trans deleteEdges_le) deleteEdges_le).le_iff.mpr
        ⟨U.val.property.le.vertexSet_mono, fun _ he ↦
          (edgeSet_deleteEdges G F₁).symm ▸ (hEdges₁.symm ▸ mem_iUnion.mpr ⟨U, he⟩)⟩)
      fun _ _ hinc hx ↦ U.val.property.isClosedSubgraph.closed ((deleteEdges_inc ..).mpr
        ⟨((deleteEdges_inc ..).mp hinc).1, fun h ↦ ((deleteEdges_inc ..).mp hinc).2 (hF₀F₁ h)⟩) hx
  have hLeCompl (U : InfComp₀) : U.val.val ≤ G.edgeCompl F₁ :=
    (Compatible.of_le_le (U.val.property.le.trans deleteEdges_le) (G.edgeCompl_le F₁)).le_iff.mpr
      ⟨fun _ hv ↦ hVerts₁.symm ▸ mem_iUnion.mpr ⟨U, hv⟩,
       fun _ he ↦ (edgeSet_edgeCompl G F₁).symm ▸ (hEdges₁.symm ▸ mem_iUnion.mpr ⟨U, he⟩)⟩
  have hC₁₀end : C₁₀.edgeEndCount = 1 := edgeEndCount_one_of_twoEnded_split hend hF₁fin
    (hClDel U₁) (hClDel U₂) U₁.val.property.connected U₂.val.property.connected U₁.property
        U₂.property hDisjV₀
  have hC₂₀end : C₂₀.edgeEndCount = 1 := edgeEndCount_one_of_twoEnded_split hend hF₁fin
    (hClDel U₂) (hClDel U₁) U₂.val.property.connected U₁.val.property.connected U₂.property
        U₁.property hDisjV₀.symm
  obtain ⟨A₁, hA₁E, hA₁fin, _, hConn₂, _, hC₁conn, hC₁inf, hC₁end, hOdd₁le1⟩ :=
    reduce_odd_in_oneEnded hF₁fin hConn₁
        (hLeCompl U₁) U₁.val.property.connected U₁.property hC₁₀end le_rfl
  let F₂ := F₁ ∪ A₁; let C₁ := C₁₀.edgeCompl A₁
  have hF₂fin : F₂.Finite := hF₁fin.union hA₁fin
  have hDisjEC₁₂ : Disjoint E(C₁₀) E(C₂₀) :=
    disjoint_edgeSet_of_disjoint_vertexSet (U₁.val.property.le.trans deleteEdges_le)
      (U₂.val.property.le.trans deleteEdges_le) hDisjV₀
  have hC₂₀le₂ : C₂₀ ≤ G.edgeCompl F₂ :=
    le_edgeCompl_of_edgeSet_subset (U₂.val.property.le.trans deleteEdges_le)
      (fun _ he ↦ let hs : _ ∈ E(G) \ F₁ := hEdgesSplit ▸ (.inr he : _ ∈ E(C₁₀) ∪ E(C₂₀))
        ⟨hs.1, fun h ↦ h.elim hs.2 fun hA₁ ↦ Set.disjoint_left.mp hDisjEC₁₂ (hA₁E hA₁) he⟩)
      fun _ hv ↦ mem_activeVertexSet_iff.mp
        ((U₂.val.property.connected.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet
            U₂.property.nonempty) ▸ hv)
  obtain ⟨A₂, hA₂E, hA₂fin, hDisjF₂A₂, hConnS, hC₂leS, hC₂conn, hC₂inf, hC₂end, hOdd₂le1⟩ :=
    reduce_odd_in_oneEnded hF₂fin hConn₂ hC₂₀le₂ U₂.val.property.connected U₂.property hC₂₀end
        le_rfl
  let FS := F₂ ∪ A₂; let C₂ := C₂₀.edgeCompl A₂
  have hFSfin : FS.Finite := hF₂fin.union hA₂fin
  have hFSE : FS ⊆ E(G) := union_subset
    (union_subset hF₁E (hA₁E.trans ((U₁.val.property.le.trans deleteEdges_le).edgeSet_mono)))
    (hA₂E.trans ((U₂.val.property.le.trans deleteEdges_le).edgeSet_mono))
  have hC₁G : C₁ ≤ G := (C₁₀.edgeCompl_le A₁).trans (U₁.val.property.le.trans deleteEdges_le)
  have hC₂G : C₂ ≤ G := (C₂₀.edgeCompl_le A₂).trans (U₂.val.property.le.trans deleteEdges_le)
  have hDisjVC₁₂ : Disjoint V(C₁) V(C₂) :=
    hDisjV₀.mono (C₁₀.edgeCompl_le A₁).vertexSet_mono (C₂₀.edgeCompl_le A₂).vertexSet_mono
  have hdEC₁₂ : Disjoint E(C₁) E(C₂) :=
    hDisjEC₁₂.mono (C₁₀.edgeCompl_le A₁).edgeSet_mono (C₂₀.edgeCompl_le A₂).edgeSet_mono
  have hEdgesFS : E(G) \ FS = E(C₁) ∪ E(C₂) := by
    ext e; simp only [FS, F₂, C₁, C₂, edgeSet_edgeCompl, mem_sdiff, mem_union]
    refine ⟨fun ⟨heG, heNot⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hSplitE : e ∈ E(C₁₀) ∪ E(C₂₀) :=
        (Set.ext_iff.mp hEdgesSplit e).mp ⟨heG, fun h ↦ heNot (.inl (.inl h))⟩
      rcases hSplitE with he₁ | he₂
      · exact .inl ⟨he₁, fun h ↦ heNot (.inl (.inr h))⟩
      · exact .inr ⟨he₂, fun h ↦ heNot (.inr h)⟩
    · rcases h with ⟨he₁, hnA₁⟩ | ⟨he₂, hnA₂⟩
      · have hs₁ : e ∈ E(G) \ F₁ := (Set.ext_iff.mp hEdgesSplit e).mpr (.inl he₁)
        exact ⟨hs₁.1, fun h ↦ h.elim (fun h' ↦ h'.elim hs₁.2 hnA₁)
          fun hA₂ ↦ Set.disjoint_left.mp hDisjEC₁₂ he₁ (hA₂E hA₂)⟩
      · have hs₂ : e ∈ E(G) \ F₁ := (Set.ext_iff.mp hEdgesSplit e).mpr (.inr he₂)
        exact ⟨hs₂.1, fun h ↦ h.elim (fun h' ↦ h'.elim hs₂.2
          fun hA₁ ↦ Set.disjoint_left.mp hDisjEC₁₂ (hA₁E hA₁) he₂) hnA₂⟩
  have hle₁ : C₁ ≤ G.edgeCompl FS :=
    le_edgeCompl_of_edgeSet_subset hC₁G (fun _ he ↦ hEdgesFS.symm ▸ Or.inl he) fun _ hz ↦
      let ⟨_, e, hi, hn⟩ := (C₁₀.vertexSet_edgeCompl A₁) ▸ hz
      ⟨e, (C₁₀.edgeCompl_inc A₁).mpr ⟨hi, hn⟩⟩
  have hVertsFS : V(G.edgeCompl FS) = V(C₁) ∪ V(C₂) := by
    refine Subset.antisymm (fun _ hv ↦ ?_) (union_subset hle₁.vertexSet_mono hC₂leS.vertexSet_mono)
    obtain ⟨_, e, hinc, heNot⟩ := (G.vertexSet_edgeCompl FS) ▸ hv
    rcases (Set.ext_iff.mp hEdgesFS e).mp ⟨hinc.edge_mem, heNot⟩ with he₁ | he₂
    · exact .inl (inc_of_inc_super hC₁G he₁ hinc).vertex_mem
    · exact .inr (inc_of_inc_super hC₂G he₂ hinc).vertex_mem
  have hO₁le1 : {z ∈ V(C₁) | Odd ((G.edgeInduce FS).degree z)}.ncard ≤ 1 := by
    suffices {z ∈ V(C₁) | Odd ((G.edgeInduce FS).degree z)} =
        {z ∈ V(C₁) | Odd ((G.edgeInduce F₂).degree z)} by rwa [this]
    ext z; simp only [FS, mem_ofPred_eq]; refine and_congr_right fun hz₁ ↦ ?_
    have hDeg0 : (G.edgeInduce A₂).degree z = 0 := by
      apply (G.edgeInduce A₂).degree_eq_zero_of_notMem; intro hzA₂
      obtain ⟨e, heA₂, hincG⟩ := (G.mem_vertexSet_edgeInduce_iff A₂).mp hzA₂
      exact Set.disjoint_left.mp hDisjV₀ ((C₁₀.edgeCompl_le A₁).vertexSet_mono hz₁)
        (inc_of_inc_super (U₂.val.property.le.trans deleteEdges_le) (hA₂E heA₂) hincG).vertex_mem
    rw [G.degree_edgeInduce_union hF₂fin hA₂fin hDisjF₂A₂ z, hDeg0, add_zero]
  have hCountFS : G.infCompCount FS = 2 := le_antisymm
    (hend ▸ G.infCompCount_le_edgeEndCount hFSfin)
    (hCountF₀ ▸ G.infCompCount_mono (hF₀F₁.trans (subset_union_left.trans subset_union_left))
      hFSfin)
  let HS := G.edgeInduce FS
  let _ : Finite V(HS) := (G.finite_vertexSet_edgeInduce hFSfin).to_subtype
  let _ : Finite E(HS) := (G.finite_edgeSet_edgeInduce hFSfin).to_subtype
  let O₁ := {z ∈ V(C₁) | Odd (HS.degree z)}; let O₂ := {z ∈ V(C₂) | Odd (HS.degree z)}
  have hOddSplit : {x ∈ V(HS) | Odd (HS.degree x)} = O₁ ∪ O₂ := by
    ext x; simp only [mem_ofPred_eq, mem_union, O₁, O₂]
    refine ⟨fun ⟨hxHS, hodd⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxCompl : x ∈ V(G.edgeCompl FS)
      · rcases hVertsFS ▸ hxCompl with hx₁ | hx₂
        · exact .inl ⟨hx₁, hodd⟩
        · exact .inr ⟨hx₂, hodd⟩
      · have ⟨hfinX, hdegEq⟩ := degree_edgeInduce_eq_of_notMem_edgeCompl (C := G) hFSfin hxCompl
        exact ((Nat.not_even_iff_odd.mpr hodd)
          (hdegEq ▸ heven x ((G.edgeInduce_le FS).vertexSet_mono hxHS) hfinX)).elim
    · rcases h with ⟨_, hodd⟩ | ⟨_, hodd⟩ <;> exact ⟨mem_vertexSet_of_odd_degree hodd, hodd⟩
  have hNotEvenHS : ¬ HS.IsEven := fun hEv ↦
    absurd (hCountFS.symm.trans (hnonsep FS hFSE hFSfin hEv)) (by decide)
  have hO₁fin : O₁.Finite :=
    (G.finite_vertexSet_edgeInduce hFSfin).subset fun _ h ↦ mem_vertexSet_of_odd_degree h.2
  have hO₂fin : O₂.Finite :=
    (G.finite_vertexSet_edgeInduce hFSfin).subset fun _ h ↦ mem_vertexSet_of_odd_degree h.2
  have hDisjO₁₂ : Disjoint O₁ O₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hDisjVC₁₂ h1.1 h2.1
  have hEvenSum : Even (O₁.ncard + O₂.ncard) := by
    have hev := HS.even_ncard_odd_degree
    rwa [hOddSplit, Set.ncard_union_eq hDisjO₁₂ hO₁fin hO₂fin] at hev
  have hNotBothZero : ¬ (O₁.ncard = 0 ∧ O₂.ncard = 0) := fun ⟨h01, h02⟩ ↦ hNotEvenHS <|
    HS.isEven_def.mpr fun x hxHS ↦
      ⟨incidenceSet_edgeInduce_eq_inter G FS x ▸ hFSfin.subset inter_subset_right, by
        by_contra hnotE
        have hmemU : x ∈ O₁ ∪ O₂ :=
          (Set.ext_iff.mp hOddSplit x).mp ⟨hxHS, Nat.not_even_iff_odd.mp hnotE⟩
        rcases hmemU with hx₁ | hx₂
        · exact notMem_empty x (((Set.ncard_eq_zero (hs := hO₁fin)).mp h01) ▸ hx₁)
        · exact notMem_empty x (((Set.ncard_eq_zero (hs := hO₂fin)).mp h02) ▸ hx₂)⟩
  have hBothOne : O₁.ncard = 1 ∧ O₂.ncard = 1 := by
    change O₁.ncard ≤ 1 at hO₁le1; change O₂.ncard ≤ 1 at hOdd₂le1
    rcases hEvenSum with ⟨m, hm⟩; omega
  obtain ⟨x₀, hx₀Eq⟩ := Set.ncard_eq_one.mp hBothOne.1
  obtain ⟨y₀, hy₀Eq⟩ := Set.ncard_eq_one.mp hBothOne.2
  have hx₀Mem : x₀ ∈ O₁ := (Set.ext_iff.mp hx₀Eq x₀).mpr (mem_singleton x₀)
  have hy₀Mem : y₀ ∈ O₂ := (Set.ext_iff.mp hy₀Eq y₀).mpr (mem_singleton y₀)
  have hxy₀ : x₀ ≠ y₀ := fun heq ↦ Set.disjoint_left.mp hDisjVC₁₂ hx₀Mem.1 (heq ▸ hy₀Mem.1)
  obtain ⟨wH, hwHeul⟩ := (HS.exists_isEulerianTrail_iff_of_ne hxy₀).mpr
    ⟨hConnS.isActiveConnected, by rw [hOddSplit, hx₀Eq, hy₀Eq, singleton_union]⟩
  let wMid : G.Walk x₀ y₀ := wH.mapLe (G.edgeInduce_le FS)
  have hwMidEdges : {f | f ∈ wMid.edges} = FS := by
    rw [Walk.edges_mapLe_eq_edges, (wH.isEulerianTrail_iff_setOf_mem_edges_eq.mp hwHeul).2,
      edgeSet_edgeInduce, inter_eq_right.mpr hFSE]
  have hs₁ : IsOneWayState C₁ x₀ :=
    isOneWayState_of_twoEnded_part heven hFSfin hEdgesFS hDisjVC₁₂ hC₁G hC₂G hC₁conn hC₁inf
      hC₁end hx₀Mem.1 hx₀Mem.2 fun z hz₁ hzx ho ↦ hzx (mem_singleton_iff.mp (hx₀Eq ▸ ⟨hz₁, ho⟩))
  have hs₂ : IsOneWayState C₂ y₀ :=
    isOneWayState_of_twoEnded_part heven hFSfin (union_comm E(C₁) E(C₂) ▸ hEdgesFS)
      hDisjVC₁₂.symm hC₂G hC₁G hC₂conn hC₂inf hC₂end hy₀Mem.1 hy₀Mem.2
      fun z hz₂ hzy ho ↦ hzy (mem_singleton_iff.mp (hy₀Eq ▸ ⟨hz₂, ho⟩))
  obtain ⟨vL, eL, hvL0, htL⟩ :=
    exists_isOneWayEulerianTrail_from_state (hcnt.mono hC₁G.edgeSet_mono) hs₁
  obtain ⟨vR, eR, hvR0, htR⟩ :=
    exists_isOneWayEulerianTrail_from_state (hcnt.mono hC₂G.edgeSet_mono) hs₂
  obtain ⟨hlL, hinjL, hrL⟩ := (C₁.isOneWayEulerianTrail_def vL eL).mp htL
  obtain ⟨hlR, hinjR, hrR⟩ := (C₂.isOneWayEulerianTrail_def vR eR).mp htR
  have hdLM : Disjoint (Set.range eL) {f | f ∈ wMid.edges} := by
    rw [hrL, hwMidEdges]
    exact Set.disjoint_left.mpr fun _ h₁ ↦ ((Set.ext_iff.mp hEdgesFS _).mpr (.inl h₁)).2
  have hdMR : Disjoint {f | f ∈ wMid.edges} (Set.range eR) := by
    rw [hwMidEdges, hrR]
    exact Set.disjoint_right.mpr fun _ h₂ ↦ ((Set.ext_iff.mp hEdgesFS _).mpr (.inr h₂)).2
  have hdLR : Disjoint (Set.range eL) (Set.range eR) := by rw [hrL, hrR]; exact hdEC₁₂
  have hcovAll : Set.range eL ∪ {f | f ∈ wMid.edges} ∪ Set.range eR = E(G) := by
    rw [hrL, hwMidEdges, hrR]; ext e; simp only [mem_union]
    refine ⟨fun h ↦ ?_, fun heG ↦ ?_⟩
    · rcases h with (he₁ | heFS) | he₂
      · exact hC₁G.edgeSet_mono he₁
      · exact hFSE heFS
      · exact hC₂G.edgeSet_mono he₂
    · by_cases heFS : e ∈ FS
      · exact .inl (.inr heFS)
      · rcases (Set.ext_iff.mp hEdgesFS e).mp ⟨heG, heFS⟩ with he₁ | he₂ <;>
          [exact .inl (.inl he₁); exact .inr he₂]
  exact hasTwoWayEulerianTrail_of_splice wMid
    ((Walk.isTrail_mapLe _ wH).mpr (wH.isEulerianTrail_def.mp hwHeul).1)
    hvL0 (fun n ↦ (hlL n).mono hC₁G) hinjL hvR0 (fun n ↦ (hlR n).mono hC₂G) hinjR
    hdLM hdMR hdLR hcovAll

/-- **Sufficiency for Two-Way Infinite Eulerian Trails**: `G.SatisfiesEulerTwo` implies
`G.HasTwoWayEulerianTrail`. -/
theorem SatisfiesEulerTwo.hasTwoWayEulerianTrail {G : Graph α β} (h : G.SatisfiesEulerTwo) :
    G.HasTwoWayEulerianTrail := by
  obtain ⟨hG, hcnt, heven, hend, hnonsep⟩ := G.satisfiesEulerTwo_def.mp h
  rcases hend with h1 | h2
  · exact hasTwoWayEulerianTrail_of_oneEnded hG hcnt heven h1
  · exact hasTwoWayEulerianTrail_of_twoEnded hG hcnt heven h2 hnonsep

/-- **Erdős--Grünwald--Vázsonyi Two-Way Characterization**: a connected multigraph `G` admits a
two-way (`ℤ`-indexed) infinite Eulerian trail if and only if `G.SatisfiesEulerTwo`. -/
theorem hasTwoWayEulerianTrail_iff_satisfiesEulerTwo {G : Graph α β} (hG : G.Connected) :
    G.HasTwoWayEulerianTrail ↔ G.SatisfiesEulerTwo :=
  ⟨fun h ↦ h.satisfiesEulerTwo hG, SatisfiesEulerTwo.hasTwoWayEulerianTrail⟩

/-- Locally finite specialization of the Erdős--Grünwald--Vázsonyi two-way characterization. -/
theorem hasTwoWayEulerianTrail_iff_of_locallyFinite {G : Graph α β} (hG : G.Connected)
    (hloc : ∀ x ∈ V(G), (G.incidenceSet x).Finite) :
    G.HasTwoWayEulerianTrail ↔
      E(G).Countable ∧ G.IsEven ∧ (G.edgeEndCount = 1 ∨ G.edgeEndCount = 2) ∧
        ∀ F : Set β, F ⊆ E(G) → F.Finite → (G.edgeInduce F).IsEven → G.infCompCount F = 1 := by
  rw [hasTwoWayEulerianTrail_iff_satisfiesEulerTwo hG, satisfiesEulerTwo_iff_of_locallyFinite hloc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hG, h⟩⟩

/-- **One-Ended Two-Way Characterization**: on a connected multigraph `G` with `G.edgeEndCount = 1`,
even-subgraph non-separation holds automatically, so `G.HasTwoWayEulerianTrail` is equivalent to
edge countability and even degree at every finite-incidence vertex. -/
theorem hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one {G : Graph α β} (hG : G.Connected)
    (h1 : G.edgeEndCount = 1) :
    G.HasTwoWayEulerianTrail ↔
      E(G).Countable ∧ ∀ x ∈ V(G), (G.incidenceSet x).Finite → Even (G.degree x) := by
  rw [hasTwoWayEulerianTrail_iff_satisfiesEulerTwo hG, satisfiesEulerTwo_def]
  refine ⟨fun ⟨_, hc, hev, _, _⟩ ↦ ⟨hc, hev⟩, fun ⟨hc, hev⟩ ↦ ⟨hG, hc, hev, .inl h1, fun F _ hf _ ↦
    le_antisymm (h1 ▸ G.infCompCount_le_edgeEndCount hf)
      (hG.one_le_infCompCount (infinite_edgeSet_of_edgeEndCount_eq_one h1) hf)⟩⟩

private theorem connected_hasse_int : (SimpleGraph.hasse ℤ).Connected := by
  have hadd : ∀ (z : ℤ) (k : ℕ), (SimpleGraph.hasse ℤ).Reachable z (z + k) := fun z k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable
        (SimpleGraph.adj_hasse_int_iff.mpr (.inl (by push_cast; omega))))
  refine ⟨fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · exact (show x + (y - x).toNat = y by omega) ▸ hadd x (y - x).toNat
  · exact ((show y + (x - y).toNat = x by omega) ▸ hadd y (x - y).toNat).symm

/-- **Planar Integer Lattice Witness**: the 4-regular planar integer grid
`Graph.ofSimpleGraph (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ)` admits a two-way infinite
Eulerian trail and admits no one-way infinite Eulerian trail. -/
theorem hasTwoWayEulerianTrail_ofSimpleGraph_boxProd_hasse_int :
    let G := Graph.ofSimpleGraph (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ)
    G.HasTwoWayEulerianTrail ∧ ¬ G.HasOneWayEulerianTrail := by
  let S := SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ
  let G := Graph.ofSimpleGraph S
  have hGconn : G.Connected := connected_iff_toSimpleGraph_connected.mpr
    ((toSimpleGraphOfSimpleGraphIso S).symm.connected_iff.mp
      (connected_hasse_int.boxProd connected_hasse_int))
  have hend : G.edgeEndCount = 1 :=
    edgeEndCount_ofSimpleGraph_boxProd connected_hasse_int connected_hasse_int
  have hLoopless : G.Loopless :=
    { not_isLoopAt := fun _ x h ↦ S.loopless.irrefl x ((ofSimpleGraph_adj_iff x x).mp h.adj) }
  have hadjS : ∀ a b c d : ℤ, S.Adj (a, b) (c, d) ↔
      ((a + 1 = c ∨ c + 1 = a) ∧ b = d) ∨ (a = c ∧ (b + 1 = d ∨ d + 1 = b)) := fun a b c d ↦ by
    change (SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ).Adj (a, b) (c, d) ↔ _
    rw [SimpleGraph.boxProd_adj, SimpleGraph.adj_hasse_int_iff, SimpleGraph.adj_hasse_int_iff]
    dsimp only; exact or_congr_right and_comm
  have hIncSet : ∀ p : ℤ × ℤ, G.incidenceSet p =
      {s(p, (p.1 - 1, p.2)), s(p, (p.1 + 1, p.2)),
       s(p, (p.1, p.2 - 1)), s(p, (p.1, p.2 + 1))} := fun ⟨a, b⟩ ↦ by
    ext e; rw [G.mem_incidenceSet (a, b) e]
    simp only [G, Inc, ofSimpleGraph_isLink, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨c, d⟩, rfl, hadj⟩
      rcases (hadjS a b c d).mp hadj with ⟨h1 | h1, rfl⟩ | ⟨rfl, h2 | h2⟩
      · exact .inr (.inl (congrArg (fun x ↦ s((a, b), (x, b))) h1.symm))
      · exact .inl (congrArg (fun x ↦ s((a, b), (x, b))) (by omega))
      · exact .inr (.inr (.inr (congrArg (fun y ↦ s((a, b), (a, y))) h2.symm)))
      · exact .inr (.inr (.inl (congrArg (fun y ↦ s((a, b), (a, y))) (by omega))))
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨(a - 1, b), rfl, (hadjS a b (a - 1) b).mpr (.inl ⟨.inr (by omega), rfl⟩)⟩
      · exact ⟨(a + 1, b), rfl, (hadjS a b (a + 1) b).mpr (.inl ⟨.inl rfl, rfl⟩)⟩
      · exact ⟨(a, b - 1), rfl, (hadjS a b a (b - 1)).mpr (.inr ⟨rfl, .inr (by omega)⟩)⟩
      · exact ⟨(a, b + 1), rfl, (hadjS a b a (b + 1)).mpr (.inr ⟨rfl, .inl rfl⟩)⟩
  have hEvenDeg : ∀ p : ℤ × ℤ, (G.incidenceSet p).Finite ∧ Even (G.degree p) := fun ⟨a, b⟩ ↦ by
    have hfin : (G.incidenceSet (a, b)).Finite :=
      hIncSet (a, b) ▸ ((((finite_singleton _).insert _).insert _).insert _)
    refine ⟨hfin, ?_⟩
    rw [G.degree_eq_ncard_add_ncard hfin, G.loopSet_eq_empty (a, b), ncard_empty, add_zero,
      hIncSet (a, b),
      Set.ncard_insert_of_notMem
        (by simp only [mem_insert_iff, mem_singleton_iff, Sym2.eq_iff, Prod.mk.injEq]; omega),
      Set.ncard_insert_of_notMem
        (by simp only [mem_insert_iff, mem_singleton_iff, Sym2.eq_iff, Prod.mk.injEq]; omega),
      Set.ncard_insert_of_notMem
        (by simp only [mem_singleton_iff, Sym2.eq_iff, Prod.mk.injEq]; omega),
      Set.ncard_singleton]
    exact ⟨2, rfl⟩
  exact ⟨(hasTwoWayEulerianTrail_iff_of_edgeEndCount_eq_one hGconn hend).mpr
      ⟨Set.to_countable _, fun p _ _ ↦ (hEvenDeg p).2⟩, fun hOne ↦ by
    obtain ⟨_, _, p, ⟨_, hpOdd⟩, _⟩ :=
      (hasOneWayEulerianTrail_iff_of_locallyFinite hGconn fun p _ ↦ (hEvenDeg p).1).mp hOne
    exact (Nat.not_even_iff_odd.mpr hpOdd) (hEvenDeg p).2⟩

end Graph
