module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycleSplit

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit

/-!
# Outer-Face Chopping Initialization and Inductive Step

This module proves the two core drivers of the Chen--Yu outer-face chopping procedure:

* `initChoppingState`: initializes chopping from `G - u` on a circuit graph `(G, ν, γ, C)` with
  outer edge `s(u, v)`, yielding either a degree-$2$ witness at `v` (ready for
  `degTwoReduce_circuit`) or a valid `OuterBlockDecomp`.
* `stepChoppingState`: advances an `OuterBlockDecomp` from block `B` to the unique block `D` of
  `B - a_t` containing `v` whenever `pTop, pBot` have at least $3$ vertices and `v` is not a cut
  vertex of `B - a_t`, strictly shrinking `Nat.card B` and ensuring `2 ≤ C_out.length`.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Metric Real Set SimpleGraph TauCeti
open PaperLib.Combinatorics.StructuralDecomposition (OuterBlockDecomp exists_outerBlockDecomp)
open PaperLib.SimpleGraph
  (adj_mem_block_of_not_isCutVertex cycle_split_of_subpath exists_subpath_outside)
open scoped unitInterval

section ChoppingSteps

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

variable {V : Type*}

private lemma mem_support_map_induce' {G : SimpleGraph V} {s : Set V} {a b : s}
    (q : (G.induce s).Walk a b) {x : V}
    (hx : x ∈ (q.map (Embedding.induce s).toHom).support) :
    ∃ u : s, u ∈ q.support ∧ u.val = x := by
  rw [Walk.support_map, List.mem_map] at hx
  exact hx

private lemma val_mem_support_of_induce' {G : SimpleGraph V} {s : Set V} {a b : V}
    {w : G.Walk a b} {hw : ∀ z ∈ w.support, z ∈ s} {u : s}
    (hu : u ∈ (w.induce s hw).support) : u.val ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hu ⊢
    exact congrArg Subtype.val hu
  | cons _ _ ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (ih hu')

private lemma support_map_val_induce {G : SimpleGraph V} {s : Set V} {a b : V}
    (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ s) :
    (q.induce s hq).support.map Subtype.val = q.support := by
  induction q with
  | nil => rfl
  | cons _ _ _ => simp

private lemma length_induce_eq {G : SimpleGraph V} {s : Set V} {a b : V}
    (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ s) :
    (q.induce s hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma mem_edges_of_support_getElem {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    ∀ j (hj : j + 1 < p.support.length),
      s(p.support[j]'(by omega), p.support[j + 1]'hj) ∈ p.edges := by
  induction p with
  | nil => intro j hj; simp at hj
  | @cons x y z hxy p' ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [Walk.support_cons, Walk.edges_cons, List.getElem_cons_zero, List.getElem_cons_succ,
        List.mem_cons]
      left
      have h0 : p'.support[0]'(by simp) = y := by
        rw [← List.head_eq_getElem_zero (Walk.support_ne_nil p'), Walk.head_support]
      rw [h0]
    | succ j' =>
      simp only [Walk.support_cons, Walk.edges_cons, List.getElem_cons_succ, List.mem_cons]
      exact Or.inr (ih j' (by simpa using hj))

/-- **Base chopping initialization**: given a circuit graph `(G, ν, γ, C)` and an outer edge
`s(u, v) ∈ cycleEdgeSet C`, rotating/reversing `C` to `C₁ = u :: P` (`P.getLast = v`) yields
either a degree-$2$ witness at `v` (with neighbors `u` and `a₁`) or a valid `OuterBlockDecomp` for
`(G, ν, γ, C₁, u, v)`. -/
theorem initChoppingState [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V}
    (hG : IsCircuitGraph G ν γ C) {u v : V} (huv : s(u, v) ∈ cycleEdgeSet C) :
    ∃ C₁ : List V,
      IsCircuitGraph G ν γ C₁ ∧
      cycleEdgeSet C₁ = cycleEdgeSet C ∧
      ((∃ a₁ : V, u ≠ a₁ ∧ G.Adj v u ∧ G.Adj v a₁ ∧
          ∀ y : V, G.Adj v y → y = u ∨ y = a₁) ∨
        Nonempty (OuterBlockDecomp G ν γ C₁ u v)) := by
  classical
  obtain ⟨C₁, ⟨k, hk⟩, hC1_ne, hC1_head, hC1_last⟩ :=
    exists_rotate_edge hG.outer.cycle huv
  have hrot : IsCircuitGraph G ν γ C₁ := by
    rcases hk with rfl | rfl
    · exact hG.rotate k
    · exact (hG.reverse).rotate k
  have hC1_edges : cycleEdgeSet C₁ = cycleEdgeSet C := by
    rcases hk with rfl | rfl
    · exact cycleEdgeSet_rotate C k
    · rw [cycleEdgeSet_rotate, cycleEdgeSet_reverse]
  cases hC1_eq : C₁ with
  | nil => exact (hC1_ne hC1_eq).elim
  | cons u0 P =>
    have hu0 : u0 = u := by simpa [hC1_eq] using hC1_head
    subst u0
    have hP_len : 2 ≤ P.length := by
      have := hrot.outer.cycle.2.1; rw [hC1_eq, List.length_cons] at this; omega
    have hP_ne : P ≠ [] := fun h0 ↦ by simp [h0] at hP_len
    have hnodup : (u :: P).Nodup := hC1_eq ▸ hrot.outer.cycle.1
    rw [List.nodup_cons] at hnodup
    obtain ⟨hu_notP, hP_nodup⟩ := hnodup
    have hP_last : P[P.length - 1]'(by omega) = v := by
      have h1 := hC1_last
      simp only [hC1_eq, List.getLast_cons hP_ne, List.getLast_eq_getElem] at h1
      exact h1
    have hvu : G.Adj v u := (hG.outer.cycle.adj_of_mem_cycleEdgeSet huv).symm
    let Vu : Set V := {w : V | w ≠ u}
    let H : SimpleGraph Vu := G.induce Vu
    have hv_ne_u : P[P.length - 1]'(by omega) ≠ u := fun hEq ↦
      hu_notP (hEq ▸ List.getElem_mem (by omega))
    have hncut : ¬ H.IsCutVertex ⟨P[P.length - 1]'(by omega), hv_ne_u⟩ := by
      intro hcut
      obtain ⟨j, -, hj1, hPj, -, -⟩ := deleteOuter_cutVertex_dichotomy hrot hC1_eq hcut
      have hinj := List.nodup_iff_injective_getElem.mp hP_nodup
      have hEq : j = P.length - 1 := congrArg Fin.val
        (hinj hPj : (⟨j, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩)
      omega
    obtain ⟨D, L, R, i1, i2, hi1, hi2, hi2_lt, hD_neu, hL_neu, hR_neu,
        hLD, hDR, hLR, hpart, hv_D, hi1_D, -, hD_block, hP_L, hP_D, -,
        hi1_zero, hi2_end, -, -, hL_reach, -, -⟩ :=
      deleteOuter_uniqueBlock hrot hC1_eq (iv := P.length - 1) (by omega) hncut
    have hi2_eq : i2 = P.length - 1 := by omega
    have hR_empty : R = ∅ := hi2_end hi2_eq
    have hvD : v ∈ D := hP_last ▸ hv_D
    have hprev_adj : G.Adj (P[P.length - 2]'(by omega)) v := by
      have hrot' : IsCircuitGraph G ν γ (u :: P) := hC1_eq ▸ hrot
      have hadj := hrot'.outer.cycle.2.2 (P.length - 1) (by simp)
      have hmod : (P.length - 1 + 1) % (u :: P).length = P.length := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by simp)]
      have h1 : (u :: P)[P.length - 1]'(by simp) = P[P.length - 2]'(by omega) := by
        rw [List.getElem_cons]
        simp only [show P.length - 1 ≠ 0 by omega, ↓reduceDIte]
        exact list_getElem_eq (by omega) (by omega) (by omega)
      have h2 : (u :: P)[(P.length - 1 + 1) % (u :: P).length]'(Nat.mod_lt _
          hrot'.outer.cycle.length_pos) = v := by
        have hEq : (u :: P)[(P.length - 1 + 1) % (u :: P).length]'(Nat.mod_lt _
            hrot'.outer.cycle.length_pos) = (u :: P)[P.length]'(by simp) :=
          list_getElem_eq _ _ hmod
        rw [hEq, List.getElem_cons]
        simp [show P.length ≠ 0 by omega, hP_last]
      rwa [h1, h2] at hadj
    have hprev_neu : P[P.length - 2]'(by omega) ≠ u := fun hEq ↦
      hu_notP (hEq ▸ List.getElem_mem (by omega))
    have hprev_D : P[P.length - 2]'(by omega) ∈ D := by
      have hadjH : H.Adj ⟨P[P.length - 1]'(by omega), hv_ne_u⟩
          ⟨P[P.length - 2]'(by omega), hprev_neu⟩ := by
        change G.Adj (P[P.length - 1]'(by omega)) (P[P.length - 2]'(by omega))
        rw [hP_last]; exact hprev_adj.symm
      exact adj_mem_block_of_not_isCutVertex hD_block hv_D hncut hadjH
    have hP0_adj_u : G.Adj u (P[0]'(by omega)) := by
      have hrot' : IsCircuitGraph G ν γ (u :: P) := hC1_eq ▸ hrot
      have hadj := hrot'.outer.cycle.2.2 0 (by simp)
      have hmod : (0 + 1) % (u :: P).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
      simpa only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] using hadj
    by_cases hD3 : 3 ≤ Nat.card D
    · refine ⟨u :: P, hC1_eq ▸ hrot, hC1_eq ▸ hC1_edges, Or.inr ?_⟩
      have hi1_lt : i1 < P.length - 1 := by
        by_contra hge
        have hprev_L : P[P.length - 2]'(by omega) ∈ L :=
          hP_L (P.length - 2) (by omega) (by omega)
        exact Set.disjoint_left.mp hLD hprev_L hprev_D
      have hD_conn2 : (G.induce D).IsVertexConnected 2 := by
        let DB : Set Vu := {x : Vu | x.val ∈ D}
        have hDB_card : Nat.card DB = Nat.card D :=
          Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.property⟩,
            fun y ↦ ⟨⟨y.val, hD_neu y.val y.property⟩, y.property⟩,
            fun x ↦ by cases x; rfl, fun y ↦ by cases y; rfl⟩
        have hDB2 : (H.induce DB).IsVertexConnected 2 :=
          IsBlock.isVertexConnected_two_of_natCard hD_block (by omega)
        let iso : H.induce DB ≃g G.induce D := {
          toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, hD_neu y.val y.property⟩, y.property⟩
          left_inv := fun x ↦ by cases x; rfl
          right_inv := fun y ↦ by cases y; rfl
          map_rel_iff' := Iff.rfl }
        exact iso.isVertexConnected_iff.mpr hDB2
      have hu_notD : u ∉ D := fun huD ↦ hD_neu u huD rfl
      have hreach_out : ∀ x : V, x ∉ D → ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∉ D := by
        intro x hxD
        by_cases hxu : x = u
        · subst hxu
          exact ⟨Walk.nil, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu_notD⟩
        · have hxL : x ∈ L := by
            rcases hpart x hxu with h1 | h2 | h3
            · exact h1
            · exact (hxD h2).elim
            · rw [hR_empty] at h3; exact h3.elim
          obtain ⟨q, hqL⟩ := hL_reach x hxL
          refine ⟨Walk.cons hP0_adj_u q.reverse, fun z hz ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hu_notD
          · rw [Walk.support_reverse, List.mem_reverse] at hz'
            exact Set.disjoint_left.mp hLD (hqL z hz')
      obtain ⟨C_D, hD_circ, -, hD_edge, hD_out, -⟩ :=
        (hC1_eq ▸ hrot).of_outerDeleted_block (a := u) (by simp) hu_notD hD_conn2 hreach_out
      let C_out : List V := u :: P.take i1
      let C_in : List V := P.drop i1
      have hCin_ne : C_in ≠ [] := by simp only [C_in, ne_eq, List.drop_eq_nil_iff]; omega
      obtain ⟨s, -, -, -⟩ := exists_outerBlockDecomp (u := u) (v := v) (hC1_eq ▸ hrot)
        (A := {u}) (D := D) (C_out := C_out) (C_in := C_in) (a_t := P[i1]'(by omega))
        (by simp [C_out, C_in]) (List.cons_ne_nil _ _) hCin_ne rfl
        (by rw [List.head_eq_getElem_zero]; simp [C_in])
        (by rw [List.getLast_eq_getElem]
            simp only [C_in, List.getElem_drop, List.length_drop]
            rw [← hP_last]
            exact list_getElem_eq (by omega) (by omega) (by omega))
        (fun hEq ↦ by
          have hinj := List.nodup_iff_injective_getElem.mp hP_nodup
          have : i1 = P.length - 1 := congrArg Fin.val
            (hinj (hEq.trans hP_last.symm) :
              (⟨i1, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩)
          omega)
        (fun x hx ↦ by
          simp only [C_out, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hu_notD
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
            rw [List.length_take] at hj; rw [List.getElem_take]
            exact Set.disjoint_left.mp hLD (hP_L j (by omega) (by omega)))
        (fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          simp only [C_in, List.length_drop] at hj
          simp only [C_in, List.getElem_drop]
          exact hP_D (i1 + j) (by omega) (by omega) (by omega))
        (fun a ha ↦ by rw [mem_singleton_iff.mp ha]; simp [C_out])
        (mem_singleton u) hD_circ hD_edge hD_out hreach_out
        (fun x hxD hxv ↦ by
          by_contra hxu
          have hadjH : H.Adj ⟨P[P.length - 1]'(by omega), hv_ne_u⟩ ⟨x, hxu⟩ := by
            change G.Adj (P[P.length - 1]'(by omega)) x; rw [hP_last]; exact hxv.symm
          exact hxD (adj_mem_block_of_not_isCutVertex hD_block hv_D hncut hadjH))
        (fun x hxD y hyD q hq hq_len hq_noA hq_int ↦ by
          have hq_neu : ∀ z ∈ q.support, z ∈ Vu := fun z hz hzu ↦
            hq_noA u (mem_singleton u) (hzu ▸ hz)
          let qH : H.Walk ⟨x, hD_neu x hxD⟩ ⟨y, hD_neu y hyD⟩ := q.induce Vu hq_neu
          have hqH_path : qH.IsPath := by
            rw [Walk.isPath_def]
            exact List.Nodup.of_map Subtype.val
              ((support_map_val_induce q hq_neu).symm ▸ hq.support_nodup)
          have hqH_len : 2 ≤ qH.length := by
            change 2 ≤ (q.induce Vu hq_neu).length
            rw [length_induce_eq]; exact hq_len
          exact IsBlock.no_external_path hD_block hxD hyD qH hqH_path hqH_len
            fun z hz hzx hzy ↦
              hq_int z.val (val_mem_support_of_induce' hz)
                (fun hEq ↦ hzx (Subtype.ext hEq)) (fun hEq ↦ hzy (Subtype.ext hEq)))
        (fun hlen1 x hxD ↦ by
          have hi1_0 : i1 = 0 := by
            simp only [C_out, List.length_cons, List.length_take] at hlen1; omega
          have hL_empty : L = ∅ := hi1_zero hi1_0
          by_contra hxu
          rcases hpart x hxu with h1 | h2 | h3
          · rw [hL_empty] at h1; exact h1
          · exact hxD h2
          · rw [hR_empty] at h3; exact h3)
      exact ⟨s⟩
    · refine ⟨u :: P, hC1_eq ▸ hrot, hC1_eq ▸ hC1_edges, Or.inl ?_⟩
      let a₁ : V := P[P.length - 2]'(by omega)
      have ha1_ne_v : a₁ ≠ v := hprev_adj.ne
      refine ⟨a₁, hprev_neu.symm, hvu, hprev_adj.symm, fun y hvy ↦ ?_⟩
      by_cases hyu : y = u
      · exact Or.inl hyu
      · right
        have hadjH : H.Adj ⟨P[P.length - 1]'(by omega), hv_ne_u⟩ ⟨y, hyu⟩ := by
          change G.Adj (P[P.length - 1]'(by omega)) y; rw [hP_last]; exact hvy
        have hyD : y ∈ D := adj_mem_block_of_not_isCutVertex hD_block hv_D hncut hadjH
        have hyv : y ≠ v := hvy.ne.symm
        by_contra hya1
        have h3 : 3 ≤ Nat.card D := by
          rw [Nat.card_coe_set_eq]
          have hsub : ({v, a₁, y} : Set V) ⊆ D := by
            rintro z (rfl | rfl | rfl)
            · exact hvD
            · exact hprev_D
            · exact hyD
          have hle := Set.ncard_le_ncard hsub (Set.toFinite D)
          rw [Set.ncard_insert_of_notMem (by simp [ha1_ne_v.symm, hyv.symm]),
            Set.ncard_insert_of_notMem (by simp [Ne.symm hya1]), Set.ncard_singleton] at hle
          exact hle
        exact hD3 h3

/-- **Inductive chopping step**: if `3 ≤ pTop.support.length`, `3 ≤ pBot.support.length`, and `v`
is NOT a cut vertex of `(G.induce s.B) - s.aT`, then advancing to the unique block `D` of
`(G.induce s.B) - s.aT` containing `v` yields a strictly smaller `OuterBlockDecomp s'` with
`s'.B ⊆ s.B`, `s.aT ∉ s'.B`, and `2 ≤ s'.cOut.length`. -/
theorem stepChoppingState [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (hpTop_len : 3 ≤ s.pTop.support.length) (hpBot_len : 3 ≤ s.pBot.support.length)
    (hncut : ¬ ((G.induce s.B).induce ({w : s.B | w.val ≠ s.aT} : Set s.B)).IsCutVertex
      ⟨⟨v, s.v_mem_B⟩, s.hav.symm⟩) :
    ∃ s' : OuterBlockDecomp G ν γ C u v,
      s'.B ⊆ s.B ∧ s.aT ∉ s'.B ∧ 2 ≤ s'.cOut.length ∧
        Nat.card s'.B < Nat.card s.B := by
  classical
  let a_t' : s.B := ⟨s.aT, s.aT_mem_B⟩
  let v' : s.B := ⟨v, s.v_mem_B⟩
  let L_B : List s.B := s.cIn.attach.map fun ⟨w, hw⟩ ↦ ⟨w, s.hCin_in w hw⟩
  have hLB_map : L_B.map Subtype.val = s.cIn := by simp [L_B, List.map_map]
  have hLB_nodup : L_B.Nodup := by
    have hnd : s.cIn.Nodup := s.hpTop_supp ▸ s.hpTop.support_nodup
    rw [← hLB_map] at hnd
    exact hnd.of_map _
  have hLB_eq_pTop : L_B.length = s.pTop.support.length := by
    rw [s.hpTop_supp]; simp [L_B]
  have hLB_len : 3 ≤ L_B.length := by omega
  have hLB_edges : ∀ j (hj : j + 1 < L_B.length),
      s(L_B[j]'(by omega), L_B[j + 1]'hj) ∈ cycleEdgeSet s.cB := by
    intro j hj
    have hsupp_eq : L_B.map Subtype.val = s.pTop.support := by rw [hLB_map, s.hpTop_supp]
    have hj' : j + 1 < s.pTop.support.length := by omega
    have hmemE := mem_edges_of_support_getElem s.pTop j hj'
    have h1 : s.pTop.support[j]'(by omega) = (L_B[j]'(by omega)).val := by
      simp only [← hsupp_eq, List.getElem_map]
    have h2 : s.pTop.support[j + 1]'hj' = (L_B[j + 1]'hj).val := by
      simp only [← hsupp_eq, List.getElem_map]
    rw [h1, h2] at hmemE
    exact (cycleEdgeSet_map_val_iff (C := s.cB)).mp ((s.hCB_edges _).mpr (Or.inl hmemE))
  obtain ⟨C_B1, kB, -, -, hkB, htakeB, -, -, -, -, -, -, -, -⟩ :=
    cycle_split_of_subpath
      ⟨s.hB_circ.outer.cycle.1, s.hB_circ.outer.cycle.2.1, s.hB_circ.outer.cycle.2.2⟩
      hLB_nodup (by omega) (fun j hj ↦ hLB_edges j hj)
  have hB_rot :
      IsCircuitGraph (G.induce s.B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_B1 := by
    rcases hkB with rfl | rfl
    · exact s.hB_circ.rotate kB
    · exact (s.hB_circ.reverse).rotate kB
  have hLB_ne : L_B ≠ [] := fun h0 ↦ by simp [h0] at hLB_len
  have hLB_head : L_B.head hLB_ne = a_t' := by
    apply Subtype.ext
    rw [List.head_eq_getElem_zero]
    simp only [L_B, List.getElem_map, List.getElem_attach]
    rw [← List.head_eq_getElem_zero s.hCin_ne, s.hCin_head]
  have hLB_last : L_B.getLast hLB_ne = v' := by
    apply Subtype.ext
    rw [List.getLast_eq_getElem]
    simp only [L_B, List.getElem_map, List.getElem_attach, List.length_map, List.length_attach]
    rw [← List.getLast_eq_getElem s.hCin_ne, s.hCin_last]
  have hCB1_ne : C_B1 ≠ [] := fun h0 ↦ by
    have := hB_rot.outer.cycle.2.1; simp [h0] at this
  cases hCB1_eq : C_B1 with
  | nil => exact (hCB1_ne hCB1_eq).elim
  | cons b0 P_B =>
    have hb0 : b0 = a_t' := by
      have h0 : C_B1[0]'(by rw [hCB1_eq]; simp) = L_B[0]'(by omega) := by
        have h1 : (C_B1.take L_B.length)[0]'(by rw [htakeB]; omega) =
            C_B1[0]'(by rw [hCB1_eq]; simp) := List.getElem_take
        rw [← h1]; simp only [htakeB]
      rw [← List.head_eq_getElem_zero hLB_ne, hLB_head] at h0
      simpa [hCB1_eq] using h0
    subst b0
    let iv : ℕ := L_B.length - 2
    have hCB_card_eq : C_B1.length = s.pTop.support.length + s.pBot.support.length - 2 := by
      have h1 : (C_B1.map Subtype.val).Nodup :=
        (isSimpleCycle_map_val_of_induce hB_rot.outer.cycle).1
      have h2 : (C_B1.map Subtype.val).toFinset =
          s.pTop.support.toFinset ∪ s.pBot.support.toFinset := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_union]
        have hmem_eq : x ∈ C_B1.map Subtype.val ↔ x ∈ s.cB.map Subtype.val := by
          rcases hkB with rfl | rfl
          · rw [List.map_rotate, List.mem_rotate]
          · rw [List.map_rotate, List.map_reverse, List.mem_rotate, List.mem_reverse]
        rw [hmem_eq, s.hCB_verts]
      have hinter_set : s.pTop.support.toFinset ∩ s.pBot.support.toFinset = {s.aT, v} := by
        ext x
        simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact s.hCB_inter x h1 h2
        · rintro (rfl | rfl)
          · exact ⟨s.pTop.start_mem_support, s.pBot.start_mem_support⟩
          · exact ⟨s.pTop.end_mem_support, s.pBot.end_mem_support⟩
      have hcard_u :=
        Finset.card_union_add_card_inter s.pTop.support.toFinset s.pBot.support.toFinset
      rw [← h2, hinter_set, Finset.card_pair s.hav,
        List.toFinset_card_of_nodup h1, List.length_map,
        List.toFinset_card_of_nodup s.hpTop.support_nodup,
        List.toFinset_card_of_nodup s.hpBot.support_nodup] at hcard_u
      omega
    have hiv_pos : 0 < iv := by omega
    have hPB_len : P_B.length = C_B1.length - 1 := by rw [hCB1_eq, List.length_cons]; omega
    have hiv_lt_last : iv + 1 < P_B.length := by omega
    have hPB_take : P_B.take (iv + 1) = L_B.tail := by
      have h1 : (a_t' :: P_B).take L_B.length = L_B := hCB1_eq ▸ htakeB
      have h2 : L_B = a_t' :: L_B.tail := by
        cases hLB : L_B with
        | nil => exact (hLB_ne hLB).elim
        | cons x xs =>
          have hx : x = a_t' := by simpa [hLB] using hLB_head
          rw [hx, List.tail_cons]
      have h3 : L_B.length = (iv + 1) + 1 := by omega
      rw [h3, List.take_succ_cons] at h1
      rw [h2] at h1
      exact (List.cons.inj h1).2
    have hPB_iv : P_B[iv]'(by omega) = v' := by
      have h1 : (P_B.take (iv + 1))[iv]'(by simp; omega) = P_B[iv]'(by omega) := List.getElem_take
      rw [← h1]
      have h2 : L_B.tail[iv]'(by rw [List.length_tail]; omega) = L_B[iv + 1]'(by omega) :=
        List.getElem_tail _
      have h3 : (P_B.take (iv + 1))[iv]'(by simp; omega) =
          L_B.tail[iv]'(by rw [List.length_tail]; omega) := by simp only [hPB_take]
      rw [h3, h2]
      have h4 : L_B[iv + 1]'(by omega) = L_B[L_B.length - 1]'(by omega) :=
        list_getElem_eq (by omega) (by omega) (by omega)
      rw [h4, ← List.getLast_eq_getElem hLB_ne, hLB_last]
    have hnodup_B : (a_t' :: P_B).Nodup := hCB1_eq ▸ hB_rot.outer.cycle.1
    rw [List.nodup_cons] at hnodup_B
    obtain ⟨hat_notPB, hPB_nodup⟩ := hnodup_B
    let VaB : Set s.B := {w : s.B | w ≠ a_t'}
    have hVaB_eq : ({w : s.B | w.val ≠ s.aT} : Set s.B) = VaB := by
      ext w; simp [VaB, a_t', Subtype.ext_iff]
    have hPB_ne_at : ∀ j (hj : j < P_B.length), P_B[j]'hj ≠ a_t' := fun j hj hEq ↦
      hat_notPB (hEq ▸ List.getElem_mem hj)
    have hncut' : ¬ ((G.induce s.B).induce VaB).IsCutVertex
        ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩ := by
      have hEq : (⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩ : VaB) =
          ⟨v', fun hEq ↦ s.hav (congrArg Subtype.val hEq).symm⟩ := Subtype.ext hPB_iv
      rw [hEq]
      intro hcut
      let hiso : (G.induce s.B).induce ({w : s.B | w.val ≠ s.aT} : Set s.B) ≃g
          (G.induce s.B).induce VaB := {
        toFun := fun x ↦ ⟨x.val, fun hEq ↦ x.property (congrArg Subtype.val hEq)⟩
        invFun := fun y ↦ ⟨y.val, fun hEq ↦ y.property (Subtype.ext hEq)⟩
        left_inv := fun x ↦ by cases x; rfl
        right_inv := fun y ↦ by cases y; rfl
        map_rel_iff' := Iff.rfl }
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
      obtain ⟨x, y, hxv, hyv, ⟨p⟩, hall⟩ := hcut
      apply hncut
      rw [isCutVertex_iff_exists_forall_walk_mem_support]
      refine ⟨hiso.symm x, hiso.symm y,
        fun hEq ↦ hxv (by rw [← hiso.apply_symm_apply x, hEq]; rfl),
        fun hEq ↦ hyv (by rw [← hiso.apply_symm_apply y, hEq]; rfl),
        ⟨p.map hiso.symm.toHom⟩, fun q ↦ ?_⟩
      have hmem := hall ((q.map hiso.toHom).copy (hiso.apply_symm_apply x)
        (hiso.apply_symm_apply y))
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
      obtain ⟨z, hz, hzEq⟩ := hmem
      have : z = ⟨v', s.hav.symm⟩ := by
        rw [← hiso.symm_apply_apply z]; exact (congrArg hiso.symm hzEq).trans rfl
      exact this ▸ hz
    obtain ⟨D_B, L_B', R_B', i1, i2, hi1, hi2, hi2_lt, hDB_ne, hLB'_ne, hRB'_ne,
        hLDB, hDRB, hLRB, hpartB, hv_DB, hi1_DB, -, hDB_block, hPB_L, hPB_D, -,
        -, -, -, -, hLB'_reach, hRB'_reach, -⟩ :=
      deleteOuter_uniqueBlock hB_rot hCB1_eq (iv := iv) (by omega) hncut'
    have hB_rot' :
        IsCircuitGraph (G.induce s.B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) (a_t' :: P_B) :=
      hCB1_eq ▸ hB_rot
    have hPB_adj : ∀ j (hj : j + 1 < P_B.length),
        G.Adj (P_B[j]'(by omega)).val (P_B[j + 1]'hj).val := by
      intro j hj
      have hadj := hB_rot'.outer.cycle.2.2 (j + 1) (by simp; omega)
      have hmod : (j + 1 + 1) % (a_t' :: P_B).length = j + 2 :=
        Nat.mod_eq_of_lt (by simp; omega)
      have hadj' : (G.induce s.B).Adj (P_B[j]'(by omega)) (P_B[j + 1]'hj) := by
        simpa only [hmod, List.getElem_cons_succ] using hadj
      exact hadj'
    have hprev_DB : P_B[iv - 1]'(by omega) ∈ D_B := by
      have hadj : ((G.induce s.B).induce VaB).Adj
          ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩
          ⟨P_B[iv - 1]'(by omega), hPB_ne_at (iv - 1) (by omega)⟩ := by
        change G.Adj (P_B[iv]'(by omega)).val (P_B[iv - 1]'(by omega)).val
        have h1 := hPB_adj (iv - 1) (by omega)
        have hidx : iv - 1 + 1 = iv := by omega
        exact (by simpa only [hidx] using h1 : G.Adj _ _).symm
      exact adj_mem_block_of_not_isCutVertex hDB_block hv_DB hncut' hadj
    have hnext_DB : P_B[iv + 1]'(by omega) ∈ D_B := by
      have hadj : ((G.induce s.B).induce VaB).Adj
          ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩
          ⟨P_B[iv + 1]'(by omega), hPB_ne_at (iv + 1) (by omega)⟩ :=
        hPB_adj iv (by omega)
      exact adj_mem_block_of_not_isCutVertex hDB_block hv_DB hncut' hadj
    have hi1_lt_iv : i1 < iv := by
      by_contra hge
      exact Set.disjoint_left.mp hLDB (hPB_L (iv - 1) (by omega) (by omega)) hprev_DB
    have hDB_card3 : 3 ≤ Nat.card D_B := by
      rw [Nat.card_coe_set_eq]
      have hinj := List.nodup_iff_injective_getElem.mp hPB_nodup
      have hne1 : P_B[iv - 1]'(by omega) ≠ P_B[iv]'(by omega) := fun hEq ↦ by
        have : iv - 1 = iv := congrArg Fin.val (hinj hEq :
          (⟨iv - 1, by omega⟩ : Fin P_B.length) = ⟨iv, by omega⟩)
        omega
      have hne2 : P_B[iv - 1]'(by omega) ≠ P_B[iv + 1]'(by omega) := fun hEq ↦ by
        have : iv - 1 = iv + 1 := congrArg Fin.val (hinj hEq :
          (⟨iv - 1, by omega⟩ : Fin P_B.length) = ⟨iv + 1, by omega⟩)
        omega
      have hne3 : P_B[iv]'(by omega) ≠ P_B[iv + 1]'(by omega) := fun hEq ↦ by
        have : iv = iv + 1 := congrArg Fin.val (hinj hEq :
          (⟨iv, by omega⟩ : Fin P_B.length) = ⟨iv + 1, by omega⟩)
        omega
      have hsub : ({P_B[iv - 1]'(by omega), P_B[iv]'(by omega), P_B[iv + 1]'(by omega)} :
          Set s.B) ⊆ D_B := by
        rintro z (rfl | rfl | rfl)
        · exact hprev_DB
        · exact hv_DB
        · exact hnext_DB
      have hle := Set.ncard_le_ncard hsub (Set.toFinite D_B)
      rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]),
        Set.ncard_insert_of_notMem (by simp [hne3]), Set.ncard_singleton] at hle
      exact hle
    let D : Set V := Subtype.val '' D_B
    have hD_sub_B : D ⊆ s.B := by rintro _ ⟨w, -, rfl⟩; exact w.property
    have hat_notD : s.aT ∉ D := by
      rintro ⟨w, hw, hEq⟩
      exact hDB_ne w hw (Subtype.ext hEq)
    have hD_conn2 : (G.induce D).IsVertexConnected 2 := by
      let DB_set : Set VaB := {x : VaB | x.val ∈ D_B}
      have hDB_card : Nat.card DB_set = Nat.card D_B :=
        Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.property⟩,
          fun y ↦ ⟨⟨y.val, hDB_ne y.val y.property⟩, y.property⟩,
          fun x ↦ by cases x; rfl, fun y ↦ by cases y; rfl⟩
      have hDB2 : (((G.induce s.B).induce VaB).induce DB_set).IsVertexConnected 2 :=
        IsBlock.isVertexConnected_two_of_natCard hDB_block (by omega)
      let iso : ((G.induce s.B).induce VaB).induce DB_set ≃g G.induce D := {
        toFun := fun x ↦ ⟨x.val.val.val, ⟨x.val.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨⟨y.val, hD_sub_B y.property⟩, fun hEq ↦ hat_notD (by
            have : y.val = s.aT := congrArg Subtype.val hEq
            exact this ▸ y.property)⟩, by
          obtain ⟨w, hw, hwEq⟩ := y.property
          have : (⟨y.val, hD_sub_B y.property⟩ : s.B) = w := Subtype.ext hwEq.symm
          exact this ▸ hw⟩
        left_inv := fun x ↦ by cases x; rfl
        right_inv := fun y ↦ by cases y; rfl
        map_rel_iff' := Iff.rfl }
      exact iso.isVertexConnected_iff.mpr hDB2
    have hPB0_adj : G.Adj s.aT (P_B[0]'(by omega)).val := by
      have hadj := hB_rot'.outer.cycle.2.2 0 (by simp)
      have hmod : (0 + 1) % (a_t' :: P_B).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
      have hadj' : (G.induce s.B).Adj a_t' (P_B[0]'(by omega)) := by
        simpa only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] using hadj
      exact hadj'
    have hPBlast_adj : G.Adj s.aT (P_B[P_B.length - 1]'(by omega)).val := by
      have hadj := hB_rot'.outer.cycle.2.2 P_B.length (by simp)
      have hmod : (P_B.length + 1) % (a_t' :: P_B).length = 0 := by
        rw [List.length_cons, Nat.mod_self]
      have hlast : (a_t' :: P_B)[P_B.length]'(by simp) = P_B[P_B.length - 1]'(by omega) := by
        rw [List.getElem_cons]; simp [show P_B.length ≠ 0 by omega]
      have hstep : (G.induce s.B).Adj (P_B[P_B.length - 1]'(by omega)) a_t' := by
        simpa only [hmod, hlast, List.getElem_cons_zero] using hadj
      exact hstep.symm
    have hwalk_u_at : ∃ q : G.Walk u s.aT, ∀ z ∈ q.support, z ∉ D := by
      let ulast := s.cOut.getLast s.hCout_ne
      obtain ⟨q0, hq0⟩ := s.hB_out_reach ulast (s.hCout_out ulast (List.getLast_mem s.hCout_ne))
      refine ⟨q0.concat (s.adj_last_out_aT hG), fun z hz ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with h1 | rfl
      · exact fun hzD ↦ hq0 z h1 (hD_sub_B hzD)
      · exact hat_notD
    have hreach_out : ∀ x : V, x ∉ D → ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∉ D := by
      intro x hxD
      by_cases hxB : x ∈ s.B
      · obtain ⟨qat, hqat⟩ := hwalk_u_at
        let xB : s.B := ⟨x, hxB⟩
        by_cases hxat : xB = a_t'
        · have hx_eq : x = s.aT := congrArg Subtype.val hxat
          subst hx_eq; exact ⟨qat, hqat⟩
        · have hx_notDB : xB ∉ D_B := fun hm ↦ hxD ⟨xB, hm, rfl⟩
          rcases hpartB xB hxat with hxL | hxDB | hxR
          · obtain ⟨qL, hqL⟩ := hLB'_reach xB hxL
            let qG : G.Walk (P_B[0]'(by omega)).val x :=
              qL.reverse.map (Embedding.induce s.B).toHom
            refine ⟨qat.append (Walk.cons hPB0_adj qG), fun z hz ↦ ?_⟩
            rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
            · exact hqat z h1
            · rw [Walk.support_cons, List.mem_cons] at h2
              rcases h2 with rfl | h3
              · exact hat_notD
              · obtain ⟨w, hw, rfl⟩ := mem_support_map_induce' qL.reverse h3
                rw [Walk.support_reverse, List.mem_reverse] at hw
                rintro ⟨w', hw', hEq⟩
                exact Set.disjoint_left.mp hLDB (hqL w hw) ((Subtype.ext hEq.symm) ▸ hw')
          · exact (hx_notDB hxDB).elim
          · obtain ⟨qR, hqR⟩ := hRB'_reach xB hxR
            let qG : G.Walk (P_B[P_B.length - 1]'(by omega)).val x :=
              qR.reverse.map (Embedding.induce s.B).toHom
            refine ⟨qat.append (Walk.cons hPBlast_adj qG), fun z hz ↦ ?_⟩
            rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
            · exact hqat z h1
            · rw [Walk.support_cons, List.mem_cons] at h2
              rcases h2 with rfl | h3
              · exact hat_notD
              · obtain ⟨w, hw, rfl⟩ := mem_support_map_induce' qR.reverse h3
                rw [Walk.support_reverse, List.mem_reverse] at hw
                rintro ⟨w', hw', hEq⟩
                exact Set.disjoint_right.mp hDRB (hqR w hw) ((Subtype.ext hEq.symm) ▸ hw')
      · obtain ⟨q, hq⟩ := s.hB_out_reach x hxB
        exact ⟨q, fun z hz hzD ↦ hq z hz (hD_sub_B hzD)⟩
    have hu_C : u ∈ C := s.hC_eq ▸ List.mem_append_left _ s.u_mem_cOut
    have hu_notD : u ∉ D := fun huD ↦ s.u_notMem_B (hD_sub_B huD)
    obtain ⟨C_D, hD_circ, -, hD_edge, hD_out, -⟩ :=
      hG.of_outerDeleted_block hu_C hu_notD hD_conn2 hreach_out
    have hCin_decomp : s.cIn = s.aT :: (P_B.take (iv + 1)).map Subtype.val := by
      have hLB_eq : L_B = a_t' :: L_B.tail := by
        cases hLB : L_B with
        | nil => exact (hLB_ne hLB).elim
        | cons x xs =>
          have hx : x = a_t' := by simpa [hLB] using hLB_head
          rw [hx, List.tail_cons]
      rw [← hLB_map, hLB_eq, List.map_cons, hPB_take]
    let C_mid : List V := s.aT :: (P_B.take i1).map Subtype.val
    let C_out' : List V := s.cOut ++ C_mid
    let C_in' : List V := ((P_B.take (iv + 1)).drop i1).map Subtype.val
    have hCin_split : s.cIn = C_mid ++ C_in' := by
      rw [hCin_decomp]
      have h1 : P_B.take (iv + 1) = P_B.take i1 ++ (P_B.take (iv + 1)).drop i1 := by
        have htd := (List.take_append_drop i1 (P_B.take (iv + 1))).symm
        rw [List.take_take, Nat.min_eq_left (by omega)] at htd
        exact htd
      conv_lhs => rw [h1, List.map_append]
      rfl
    have hC_eq' : C = C_out' ++ C_in' := by rw [s.hC_eq, hCin_split, List.append_assoc]
    have hCout'_ne : C_out' ≠ [] := List.append_ne_nil_of_left_ne_nil s.hCout_ne _
    have hCout'_len : 2 ≤ C_out'.length := by
      have h1 : 1 ≤ s.cOut.length := List.length_pos_of_ne_nil s.hCout_ne
      simp only [C_out', C_mid, List.length_append, List.length_cons]; omega
    have hCin'_len : 2 ≤ C_in'.length := by
      simp only [C_in', List.length_map, List.length_drop, List.length_take]; omega
    have hCin'_ne : C_in' ≠ [] := fun h0 ↦ by simp [h0] at hCin'_len
    have hnot_adj_at_v : ¬ G.Adj s.aT v := by
      intro hadj
      have hH_conn : ((G.induce s.B).induce VaB).Connected := by
        have hB2 := s.hB_circ.conn2
        rw [isVertexConnected_two_iff] at hB2
        refine @SimpleGraph.Connected.mk VaB ((G.induce s.B).induce VaB) (fun x y ↦ ?_)
          ⟨⟨v', fun hEq ↦ s.hav (congrArg Subtype.val hEq).symm⟩⟩
        have hreach : (G.induce s.B).Reachable x.val y.val := hB2.2.1 x.val y.val
        by_contra hno
        have hall : ∀ p : (G.induce s.B).Walk x.val y.val, a_t' ∈ p.support := fun p ↦ by
          by_contra hnot
          exact hno ⟨p.induce VaB fun z hz hEq ↦ hnot (hEq ▸ hz)⟩
        exact hB2.2.2 a_t' (isCutVertex_iff_exists_forall_walk_mem_support.mpr
          ⟨x.val, y.val, x.property, y.property, hreach, hall⟩)
      have h0_ne_v : (⟨P_B[0]'(by omega), hPB_ne_at 0 (by omega)⟩ : VaB) ≠
          ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩ := fun hEq ↦ by
        have : 0 = iv := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hPB_nodup
          (congrArg Subtype.val hEq) : (⟨0, by omega⟩ : Fin P_B.length) = ⟨iv, by omega⟩)
        omega
      have hlast_ne_v :
          (⟨P_B[P_B.length - 1]'(by omega), hPB_ne_at (P_B.length - 1) (by omega)⟩ : VaB) ≠
            ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩ := fun hEq ↦ by
        have : P_B.length - 1 = iv := congrArg Fin.val
          (List.nodup_iff_injective_getElem.mp hPB_nodup (congrArg Subtype.val hEq) :
            (⟨P_B.length - 1, by omega⟩ : Fin P_B.length) = ⟨iv, by omega⟩)
        omega
      have hex_q : ∃ q : ((G.induce s.B).induce VaB).Walk
          ⟨P_B[0]'(by omega), hPB_ne_at 0 (by omega)⟩
          ⟨P_B[P_B.length - 1]'(by omega), hPB_ne_at (P_B.length - 1) (by omega)⟩,
          ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩ ∉ q.support := by
        by_contra hno; push Not at hno
        exact hncut' (isCutVertex_iff_exists_forall_walk_mem_support.mpr
          ⟨_, _, h0_ne_v, hlast_ne_v, hH_conn _ _, hno⟩)
      obtain ⟨qVa, hqVa⟩ := hex_q
      let qB : (G.induce s.B).Walk (P_B[0]'(by omega)) (P_B[P_B.length - 1]'(by omega)) :=
        qVa.map (Embedding.induce VaB).toHom
      have hadjB : (G.induce s.B).Adj a_t' v' := hadj
      let pB : (G.induce s.B).Walk a_t' v' := Walk.cons hadjB Walk.nil
      have hC0 : (a_t' :: P_B)[0]'(by simp) = a_t' := rfl
      have hC1 : (a_t' :: P_B)[1]'(by simp; omega) = P_B[0]'(by omega) := rfl
      have hC2 : (a_t' :: P_B)[iv + 1]'(by simp; omega) = v' := by simp [hPB_iv]
      have hC3 : (a_t' :: P_B)[P_B.length]'(by simp) = P_B[P_B.length - 1]'(by omega) := by
        rw [List.getElem_cons]; simp [show P_B.length ≠ 0 by omega]
      obtain ⟨w, hwp, hwq⟩ := hB_rot'.outer.exists_mem_support_of_alternating
        (i := 0) (j := 1) (k := iv + 1) (l := P_B.length)
        (by omega) (by omega) (by omega) (by simp)
        (pB.copy hC0.symm hC2.symm) (qB.copy hC1.symm hC3.symm)
      rw [Walk.support_copy] at hwp hwq
      obtain ⟨w', hw', rfl⟩ := mem_support_map_induce' qVa hwq
      simp only [pB, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hwp
      rcases hwp with hEq | hEq
      · exact w'.property hEq
      · apply hqVa
        have : w' = ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩ :=
          Subtype.ext (hEq.trans hPB_iv.symm)
        exact this ▸ hw'
    let a_next : V := (P_B[i1]'(by omega)).val
    have hcard_lt : Nat.card D < Nat.card s.B := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard
        (ssubset_iff_subset_ne.mpr ⟨hD_sub_B, fun hEq ↦ hat_notD (hEq ▸ s.aT_mem_B)⟩)
        (Set.toFinite s.B)
    obtain ⟨s', -, hs'B, hs'Cout⟩ := exists_outerBlockDecomp (u := u) (v := v) hG
      (A := insert s.aT s.A) (D := D) (C_out := C_out') (C_in := C_in') (a_t := a_next)
      hC_eq' hCout'_ne hCin'_ne
      (by simp [C_out', List.head_append_of_ne_nil s.hCout_ne, s.hCout_head])
      (by rw [List.head_eq_getElem_zero]
          simp only [C_in', List.getElem_map, List.getElem_drop, List.getElem_take, add_zero,
            a_next])
      (by rw [List.getLast_eq_getElem]
          simp only [C_in', List.getElem_map, List.getElem_drop, List.getElem_take,
            List.length_map, List.length_drop, List.length_take]
          have h1 : P_B[i1 + (min (iv + 1) P_B.length - i1 - 1)]'(by omega) =
              P_B[iv]'(by omega) :=
            list_getElem_eq (by omega) (by omega) (by omega)
          rw [h1, hPB_iv])
      (fun hEq ↦ by
        have hEqB : P_B[i1]'(by omega) = P_B[iv]'(by omega) :=
          Subtype.ext (hEq.trans (congrArg Subtype.val hPB_iv).symm)
        have : i1 = iv := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hPB_nodup hEqB :
          (⟨i1, by omega⟩ : Fin P_B.length) = ⟨iv, by omega⟩)
        omega)
      (fun x hx ↦ by
        simp only [C_out', List.mem_append] at hx
        rcases hx with h1 | h2
        · exact fun hxD ↦ s.hCout_out x h1 (hD_sub_B hxD)
        · simp only [C_mid, List.mem_cons, List.mem_map] at h2
          rcases h2 with rfl | ⟨w, hw, rfl⟩
          · exact hat_notD
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
            rw [List.length_take] at hj; rw [List.getElem_take]
            rintro ⟨w', hw', hEq⟩
            exact Set.disjoint_left.mp hLDB (hPB_L j (by omega) (by omega))
              ((Subtype.ext hEq.symm) ▸ hw'))
      (fun x hx ↦ by
        simp only [C_in', List.mem_map] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        simp only [List.length_drop, List.length_take] at hj
        rw [List.getElem_drop, List.getElem_take]
        exact ⟨P_B[i1 + j]'(by omega), hPB_D (i1 + j) (by omega) (by omega) (by omega), rfl⟩)
      (fun a ha ↦ by
        simp only [mem_insert_iff] at ha
        rcases ha with rfl | ha'
        · simp [C_out', C_mid]
        · exact List.mem_append_left _ (s.hA_sub a ha'))
      (Or.inr s.hu_A) hD_circ hD_edge hD_out hreach_out
      (fun x hxD hxv ↦ by
        by_cases hxB : x ∈ s.B
        · by_cases hxat : x = s.aT
          · exact (hnot_adj_at_v (hxat ▸ hxv)).elim
          · exfalso
            have hadjB : ((G.induce s.B).induce VaB).Adj
                ⟨P_B[iv]'(by omega), hPB_ne_at iv (by omega)⟩
                ⟨⟨x, hxB⟩, fun hEq ↦ hxat (congrArg Subtype.val hEq)⟩ := by
              change G.Adj (P_B[iv]'(by omega)).val x; rw [hPB_iv]; exact hxv.symm
            exact hxD ⟨⟨x, hxB⟩,
              adj_mem_block_of_not_isCutVertex hDB_block hv_DB hncut' hadjB, rfl⟩
        · exact s.hv_out_adj x hxB hxv)
      (fun x hxD y hyD q hq hq_len hq_noA hq_int ↦ by
        by_cases hallB : ∀ z ∈ q.support, z ∈ s.B
        · have hq_not_at : s.aT ∉ q.support := hq_noA s.aT (mem_insert _ _)
          let qB : (G.induce s.B).Walk ⟨x, hD_sub_B hxD⟩ ⟨y, hD_sub_B hyD⟩ := q.induce s.B hallB
          have hqB_ne : ∀ z ∈ qB.support, z ∈ VaB := fun z hz hEq ↦ by
            have hz1 : z.val = s.aT := congrArg Subtype.val hEq
            exact hq_not_at (hz1 ▸ val_mem_support_of_induce' hz)
          have hxVa : (⟨x, hD_sub_B hxD⟩ : s.B) ∈ VaB := fun hEq ↦ by
            have hx1 : x = s.aT := congrArg Subtype.val hEq
            exact hq_not_at (hx1 ▸ q.start_mem_support)
          have hyVa : (⟨y, hD_sub_B hyD⟩ : s.B) ∈ VaB := fun hEq ↦ by
            have hy1 : y = s.aT := congrArg Subtype.val hEq
            exact hq_not_at (hy1 ▸ q.end_mem_support)
          let qVa : ((G.induce s.B).induce VaB).Walk ⟨⟨x, hD_sub_B hxD⟩, hxVa⟩
              ⟨⟨y, hD_sub_B hyD⟩, hyVa⟩ := qB.induce VaB hqB_ne
          have hqVa_path : qVa.IsPath := by
            rw [Walk.isPath_def]
            have h1 : qVa.support.map (Subtype.val ∘ Subtype.val) = q.support := by
              rw [← List.map_map, support_map_val_induce qB hqB_ne,
                support_map_val_induce q hallB]
            exact List.Nodup.of_map (Subtype.val ∘ Subtype.val) (h1.symm ▸ hq.support_nodup)
          have hqVa_len : 2 ≤ qVa.length := by
            change 2 ≤ (qB.induce VaB hqB_ne).length
            rw [length_induce_eq]
            change 2 ≤ (q.induce s.B hallB).length
            rw [length_induce_eq]; exact hq_len
          have hxDB : (⟨x, hD_sub_B hxD⟩ : s.B) ∈ D_B := by
            rcases hxD with ⟨w, hw, rfl⟩; exact hw
          have hyDB : (⟨y, hD_sub_B hyD⟩ : s.B) ∈ D_B := by
            rcases hyD with ⟨w, hw, rfl⟩; exact hw
          exact IsBlock.no_external_path hDB_block hxDB hyDB qVa hqVa_path hqVa_len
            fun z hz hzx hzy hDB ↦
              hq_int z.val.val (val_mem_support_of_induce' (val_mem_support_of_induce' hz))
                (fun hEq ↦ hzx (Subtype.ext (Subtype.ext hEq)))
                (fun hEq ↦ hzy (Subtype.ext (Subtype.ext hEq)))
                ⟨z.val, hDB, rfl⟩
        · push Not at hallB
          obtain ⟨b₁, b₂, r, hb₁, hb₂, hr_path, hr_len, hr_sub, hr_int⟩ :=
            exists_subpath_outside (hD_sub_B hxD) (hD_sub_B hyD) q hq hallB
          exact s.hNoExt b₁ hb₁ b₂ hb₂ r hr_path hr_len
            (fun a ha hm ↦ hq_noA a (Or.inr ha) (hr_sub a hm)) hr_int)
      (fun h1 ↦ by omega)
    exact ⟨s', hs'B ▸ hD_sub_B, hs'B ▸ hat_notD, hs'Cout ▸ hCout'_len, hs'B ▸ hcard_lt⟩

end ChoppingSteps

end ChenYuPlanar
