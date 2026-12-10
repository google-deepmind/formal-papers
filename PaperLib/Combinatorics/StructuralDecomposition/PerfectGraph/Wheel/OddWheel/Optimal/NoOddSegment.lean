/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Segment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ThreeCompleteEdges
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No odd segment for the enlarged hub

Let `(C, Y)` be an odd wheel in a graph in `F₆`, chosen with `Y` maximal and then with as few
`Y`-complete rim edges as possible. The first step of the proof that `G` has a balanced skew
partition shows that no vertex `v` off `C ∪ Y`, not `Y`-complete, has nonadjacent rim neighbours of
opposite wheel parity. This file proves the first half of the first step. Suppose `v` has
nonadjacent rim neighbours. If there were an odd `(Y ∪ {v})`-segment, then by maximality of `Y` the
pair `(C, Y ∪ {v})` is not a wheel, so `C` has a unique `(Y ∪ {v})`-complete edge. The result on
holes with one complete edge then shows that `v` has only two rim neighbours or some vertex of `Y`
has only three, a contradiction.

## Main results

* `no_odd_ext_segment`: no odd segment

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-! ### Small bridges between `CycVert`, `CycEdge` and the list -/

private theorem cycVert_getElem (hn : 0 < C.length) {m : ℕ}
    (h : CycVert G Y C m) :
    VertexComplete G (C[m % C.length]'(Nat.mod_lt _ hn)) Y := by
  obtain ⟨u, hu, huY⟩ := h
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hu
  rw [Option.some_injective _ hu]
  exact huY

private theorem cycEdge_congr {a b : ℕ} (h : a % C.length = b % C.length) :
    CycEdge G Y C a ↔ CycEdge G Y C b := by
  simp only [CycEdge, h, add_mod_congr h 1]

private theorem cycVert_of_cycEdge_left {m : ℕ}
    (h : CycEdge G Y C m) : CycVert G Y C m := by
  obtain ⟨u, w, hu, hw, hE⟩ := h
  exact ⟨u, hu, hE.2.1⟩

private theorem cycVert_of_cycEdge_right {m : ℕ}
    (h : CycEdge G Y C m) : CycVert G Y C (m + 1) := by
  obtain ⟨u, w, hu, hw, hE⟩ := h
  exact ⟨w, hw, hE.2.2⟩

private theorem hole_adj_cyc (hC : IsHoleList G C) (hn : 0 < C.length) (m : ℕ) :
    G.Adj (C[m % C.length]'(Nat.mod_lt _ hn)) (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) := by
  refine (hole_adj_iff hC (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)).mpr (Or.inl ?_)
  rw [Nat.mod_add_mod]

private theorem cycEdge_of_cycVert (hC : IsHoleList G C) (hn : 0 < C.length) {m : ℕ}
    (h1 : CycVert G Y C m) (h2 : CycVert G Y C (m + 1)) :
    CycEdge G Y C m :=
  ⟨_, _, List.getElem?_eq_getElem (Nat.mod_lt _ hn),
    List.getElem?_eq_getElem (Nat.mod_lt _ hn),
    ⟨hole_adj_cyc hC hn m, cycVert_getElem hn h1, cycVert_getElem hn h2⟩⟩

private theorem succ_mod_inj' {n p q : ℕ} (hp : p < n) (hq : q < n)
    (h : (p + 1) % n = (q + 1) % n) : p = q := by
  have e1 : (p + 1) % n = if p + 1 = n then 0 else p + 1 := by
    by_cases h' : p + 1 = n
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  have e2 : (q + 1) % n = if q + 1 = n then 0 else q + 1 := by
    by_cases h' : q + 1 = n
    · simp [h']
    · rw [ite_eq_right h', Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2] at h
  split_ifs at h <;> omega

private theorem edgeComplete_of_cycEdge' (hn : 0 < C.length) {m : ℕ}
    (h : CycEdge G Y C m) :
    EdgeComplete G Y (C[m % C.length]'(Nat.mod_lt _ hn))
      (C[(m + 1) % C.length]'(Nat.mod_lt _ hn)) := by
  obtain ⟨u, w, hu, hw, hE⟩ := h
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hu hw
  rw [Option.some_injective _ hu, Option.some_injective _ hw]
  exact hE

/-! ### Pigeonhole -/

private theorem three_not_in_two {x y p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : p = x ∨ p = y) (hq : q = x ∨ q = y) (hr : r = x ∨ r = y) : False := by
  have hsub : ({p, q, r} : Set V) ⊆ ({x, y} : Set V) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  have e1 : p ∉ ({q, r} : Set V) := by simp [hpq, hpr]
  have e2 : q ∉ ({r} : Set V) := by simp [hqr]
  have h3 : ({p, q, r} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem e1 (Set.toFinite _),
      Set.ncard_insert_of_notMem e2 (Set.toFinite _), Set.ncard_singleton]
  have h2 : ({x, y} : Set V).ncard ≤ 2 := by
    refine le_trans (Set.ncard_insert_le _ _) ?_
    rw [Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

private theorem four_not_in_three {z₁ z₂ z₃ p q r s : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hp : p = z₁ ∨ p = z₂ ∨ p = z₃) (hq : q = z₁ ∨ q = z₂ ∨ q = z₃)
    (hr : r = z₁ ∨ r = z₂ ∨ r = z₃) (hs : s = z₁ ∨ s = z₂ ∨ s = z₃) : False := by
  have hsub : ({p, q, r, s} : Set V) ⊆ ({z₁, z₂, z₃} : Set V) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
    · exact hs
  have e1 : p ∉ ({q, r, s} : Set V) := by simp [hpq, hpr, hps]
  have e2 : q ∉ ({r, s} : Set V) := by simp [hqr, hqs]
  have e3 : r ∉ ({s} : Set V) := by simp [hrs]
  have h4 : ({p, q, r, s} : Set V).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem e1 (Set.toFinite _),
      Set.ncard_insert_of_notMem e2 (Set.toFinite _),
      Set.ncard_insert_of_notMem e3 (Set.toFinite _), Set.ncard_singleton]
  have h3 : ({z₁, z₂, z₃} : Set V).ncard ≤ 3 := by
    refine le_trans (Set.ncard_insert_le _ _) ?_
    have := Set.ncard_insert_le z₂ ({z₃} : Set V)
    rw [Set.ncard_singleton] at this
    omega
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-! ### A vertex of a leap has only three neighbours on the rim -/

private theorem leap_nbrs_gen {c' u₁ u₂ : V} {i j₁ j₂ j₃ : ℕ}
    (hadj : ∀ (m : ℕ) (hm : m < (C.rotate i).length),
      ((G.deleteEdges {s(u₁, u₂)}).Adj c' ((C.rotate i)[m]'hm) ↔ (m = j₁ ∨ m = j₂ ∨ m = j₃)))
    (h1 : c' ≠ u₁) (h2 : c' ≠ u₂) :
    ∃ z₁ z₂ z₃ : V, ∀ z ∈ C, G.Adj c' z → z = z₁ ∨ z = z₂ ∨ z = z₃ := by
  classical
  refine ⟨(C.rotate i).getD j₁ c', (C.rotate i).getD j₂ c', (C.rotate i).getD j₃ c', ?_⟩
  intro z hz hadjz
  obtain ⟨m, hm, hmz⟩ := List.getElem_of_mem (List.mem_rotate.mpr hz)
  have hHadj : (G.deleteEdges {s(u₁, u₂)}).Adj c' ((C.rotate i)[m]'hm) := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨by rw [hmz]; exact hadjz, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro he
    rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1 e1
    · exact h2 e1
  rcases (hadj m hm).mp hHadj with rfl | rfl | rfl
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ hm]; exact hmz.symm)
  · exact Or.inr (Or.inl (by rw [List.getD_eq_getElem _ _ hm]; exact hmz.symm))
  · exact Or.inr (Or.inr (by rw [List.getD_eq_getElem _ _ hm]; exact hmz.symm))

private theorem leap_nbrs_pair {u₁ u₂ a' b' : V}
    (hleap : IsLeapForHole G C u₁ u₂ a' b')
    (ha1 : a' ≠ u₁) (ha2 : a' ≠ u₂) (hb1 : b' ≠ u₁) (hb2 : b' ≠ u₂) :
    (∃ z₁ z₂ z₃ : V, ∀ z ∈ C, G.Adj a' z → z = z₁ ∨ z = z₂ ∨ z = z₃) ∧
      (∃ z₁ z₂ z₃ : V, ∀ z ∈ C, G.Adj b' z → z = z₁ ∨ z = z₂ ∨ z = z₃) ∧ a' ≠ b' := by
  obtain ⟨-, i, -, -, -, -, hne, -, ha_adj, hb_adj⟩ := hleap
  exact ⟨leap_nbrs_gen ha_adj ha1 ha2, leap_nbrs_gen hb_adj hb1 hb2, hne⟩

/-- If `(C, W)` is not a wheel but `C` has an odd `W`-segment, then `C` has an odd number of
`W`-complete edges. -/
private theorem not_even_cycCount_of_odd_segment [Finite V]
    {W : Set V} {S : List V}
    (hhole : IsHoleList G C) (hlen6 : 6 ≤ holeLength C)
    (hWne : W.Nonempty) (hWanti : AnticonnectedSet G W) (hCW : ∀ u ∈ C, u ∉ W)
    (hnotW : ¬ IsWheel G C W)
    (hS : IsSegment G C W S) (hSodd : Odd (pathLength S)) :
    ¬ Even (cycCount G W C C.length) := by
  have := Fintype.ofFinite V
  classical
  have hn6 : 6 ≤ C.length := hlen6
  have hn : 0 < C.length := by omega
  obtain ⟨hSpath, -, hSmemC⟩ := hS.1
  have hSlenpos : 1 ≤ S.length := path_length_pos hSpath
  have hSeven : Even S.length := (odd_pathLength_iff_even_length hSlenpos).mp hSodd
  have hSlt4 : S.length < 4 := by
    by_contra hcon
    push Not at hcon
    have i0 : (0 : ℕ) < S.length := by omega
    have i1 : (1 : ℕ) < S.length := by omega
    have i2 : (2 : ℕ) < S.length := by omega
    have i3 : (3 : ℕ) < S.length := by omega
    have e01 : G.Adj (S[0]'i0) (S[1]'i1) := path_adj_succ hSpath (by omega)
    have e23 : G.Adj (S[2]'i2) (S[3]'i3) := path_adj_succ hSpath (by omega)
    exact hnotW ⟨hhole, hlen6, hWne, hWanti, hCW,
      S[0]'i0, S[1]'i1, S[2]'i2, S[3]'i3,
      (hSmemC _ (List.getElem_mem i0)).1, (hSmemC _ (List.getElem_mem i1)).1,
      (hSmemC _ (List.getElem_mem i2)).1, (hSmemC _ (List.getElem_mem i3)).1,
      ⟨e01, (hSmemC _ (List.getElem_mem i0)).2, (hSmemC _ (List.getElem_mem i1)).2⟩,
      ⟨e23, (hSmemC _ (List.getElem_mem i2)).2, (hSmemC _ (List.getElem_mem i3)).2⟩,
      path_ne_of_ne_index hSpath i0 i2 (by omega),
      path_ne_of_ne_index hSpath i0 i3 (by omega),
      path_ne_of_ne_index hSpath i1 i2 (by omega),
      path_ne_of_ne_index hSpath i1 i3 (by omega)⟩
  have hSlen2 : S.length = 2 := by rcases hSeven with ⟨m, hm⟩; omega
  obtain ⟨k, -, hall, hnext, hprev, -⟩ := isSegment_run hhole hS (by omega)
  rw [hSlen2] at hall hnext
  have hcek : CycEdge G W C k := cycEdge_of_cycVert hhole hn (hall 0 (by omega)) (hall 1 (by omega))
  have hcount : cycCount G W C C.length ≤ 2 := by
    have h := yEdgeCount_le_two_of_not_isWheel hhole hlen6 hWne hWanti hCW hnotW
    rw [yEdgeCount_def, ncard_yEdges_eq_cycCount hhole] at h
    exact h
  have hkmem : k % C.length ∈ (Finset.range C.length).filter (fun m => CycEdge G W C m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn),
      (cycEdge_congr (Nat.mod_mod k C.length).symm).mp hcek⟩
  intro heven
  have hpos : 1 ≤ cycCount G W C C.length := by
    rw [cycCount]
    exact Finset.card_pos.mpr ⟨_, hkmem⟩
  have h2 : cycCount G W C C.length = 2 := by rcases heven with ⟨c, hc⟩; omega
  rw [cycCount] at h2
  obtain ⟨m, hmerase⟩ : (((Finset.range C.length).filter (fun m => CycEdge G W C m)).erase
      (k % C.length)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hkmem, h2]; omega
  obtain ⟨hmne, hmmem⟩ := Finset.mem_erase.mp hmerase
  obtain ⟨hmrange, hcem⟩ := Finset.mem_filter.mp hmmem
  have hmlt : m < C.length := Finset.mem_range.mp hmrange
  have hmm : m % C.length = m := Nat.mod_eq_of_lt hmlt
  have hcvm : CycVert G W C m := cycVert_of_cycEdge_left hcem
  have hcvm1 : CycVert G W C (m + 1) := cycVert_of_cycEdge_right hcem
  have hcase1 : m ≠ (k + 1) % C.length := by
    intro hcon
    refine hnext ((cycVert_congr ?_).mpr hcvm1)
    rw [hcon, add_mod_congr (show (k + 1) % C.length % C.length = (k + 1) % C.length by simp) 1]
  have hcase2 : (m + 1) % C.length ≠ k % C.length := by
    intro hcon
    refine hprev ((cycVert_congr ?_).mpr hcvm)
    have e := add_mod_congr hcon (C.length - 1)
    rw [show m + 1 + (C.length - 1) = m + C.length by omega, Nat.add_mod_right] at e
    rw [← e]
  have hd1 : k % C.length ≠ m := fun h => hmne h.symm
  have hd2 : (k + 1) % C.length ≠ m := fun h => hcase1 h.symm
  have hd3 : k % C.length ≠ (m + 1) % C.length := fun h => hcase2 h.symm
  have hd4 : (k + 1) % C.length ≠ (m + 1) % C.length := fun hcon =>
    hd1 (succ_mod_inj' (Nat.mod_lt _ hn) hmlt (by rw [Nat.mod_add_mod]; exact hcon))
  refine hnotW ⟨hhole, hlen6, hWne, hWanti, hCW,
    C[k % C.length]'(Nat.mod_lt _ hn), C[(k + 1) % C.length]'(Nat.mod_lt _ hn),
    C[m % C.length]'(Nat.mod_lt _ hn), C[(m + 1) % C.length]'(Nat.mod_lt _ hn),
    List.getElem_mem _, List.getElem_mem _, List.getElem_mem _, List.getElem_mem _,
    edgeComplete_of_cycEdge' hn hcek,
    edgeComplete_of_cycEdge' hn hcem, ?_, ?_, ?_, ?_⟩
  · exact hole_ne_of_ne_index hhole _ _ (by rw [hmm]; exact hd1)
  · exact hole_ne_of_ne_index hhole _ _ hd3
  · exact hole_ne_of_ne_index hhole _ _ (by rw [hmm]; exact hd2)
  · exact hole_ne_of_ne_index hhole _ _ hd4

/-- An odd number of `(Y ∪ {v})`-complete rim edges contradicts either `v` having nonadjacent rim
neighbours or every vertex of `Y` having four distinct rim neighbours. -/
private theorem false_of_odd_ext_cycCount [Finite V]
    (hBerge : IsBerge G) (hw : IsWheel G C Y)
    {v a b : V} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnadj : ¬ G.Adj a b)
    (hWanti : AnticonnectedSet G (Y ∪ {v} : Set V))
    (hCW : ∀ u ∈ C, u ∉ (Y ∪ {v} : Set V))
    (hnoteven : ¬ Even (cycCount G (Y ∪ {v} : Set V) C C.length)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hhole, hlen6, -, -, -, p, q, r, t, hpC, hqC, hrC, htC, hpq, hrt,
    hpr, hpt, hqr, hqt⟩ := hw
  have hn6 : 6 ≤ C.length := hlen6
  have hpar := (completeEdge_parity G hBerge (Y ∪ {v} : Set V)
    hWanti C hCW).2 hhole
  rw [ncard_yEdges_eq_cycCount hhole] at hpar
  obtain ⟨x, y, hset, -, hxyadj⟩ := hpar.resolve_left hnoteven
  have hmemxy : ∀ w : V, w ∈ C → VertexComplete G w (Y ∪ {v} : Set V) → w = x ∨ w = y := by
    intro w hwC hwY
    have hmw : w ∈ ({x, y} : Set V) := by rw [← hset]; exact ⟨hwC, hwY⟩
    simpa using hmw
  have hxmem : x ∈ ({x, y} : Set V) := by simp
  have hymem : y ∈ ({x, y} : Set V) := by simp
  rw [← hset] at hxmem hymem
  have hhatleap := hat_or_leap_of_complete_edge G hBerge (Y ∪ {v} : Set V)
    hWanti C hhole hCW (by omega) x y hxmem.1 hymem.1 hxyadj hxmem.2 hymem.2 hmemxy
  have hfour : ∀ z ∈ Y, G.Adj z p ∧ G.Adj z q ∧ G.Adj z r ∧ G.Adj z t := fun z hz =>
    ⟨(hpq.2.1 z hz).symm, (hpq.2.2 z hz).symm, (hrt.2.1 z hz).symm, (hrt.2.2 z hz).symm⟩
  have hpqne : p ≠ q := hpq.1.ne
  have hrtne : r ≠ t := hrt.1.ne
  have hxne : ∀ c' : V, c' ∈ (Y ∪ {v} : Set V) → c' ≠ x ∧ c' ≠ y := fun c' hc' =>
    ⟨fun he => hCW x hxmem.1 (he ▸ hc'), fun he => hCW y hymem.1 (he ▸ hc')⟩
  rcases hhatleap with ⟨h, hhW, hhat⟩ | ⟨a', ha'W, b', hb'W, hleap⟩
  · obtain ⟨-, -, -, -, -, -, honly'⟩ := hhat
    have hnb : ∀ z ∈ C, G.Adj h z → z = x ∨ z = y := by
      intro z hzC hadj
      by_contra hcon
      push Not at hcon
      exact honly' z hzC hcon.1 hcon.2 hadj
    have hhv : h = v := by
      rcases hhW with hY | hv'
      · obtain ⟨h1, h2, h3, -⟩ := hfour h hY
        exact False.elim (three_not_in_two hpqne hpr hqr (hnb p hpC h1) (hnb q hqC h2)
          (hnb r hrC h3))
      · exact Set.mem_singleton_iff.mp hv'
    subst hhv
    rcases hnb a haC hva with e1 | e1 <;> rcases hnb b hbC hvb with e2 | e2
    · exact hab (e1.trans e2.symm)
    · exact hnadj (by rw [e1, e2]; exact hxyadj)
    · exact hnadj (by rw [e1, e2]; exact hxyadj.symm)
    · exact hab (e1.trans e2.symm)
  · have hkill : ∀ c' : V, c' ∈ (Y ∪ {v} : Set V) →
        (∃ z₁ z₂ z₃ : V, ∀ z ∈ C, G.Adj c' z → z = z₁ ∨ z = z₂ ∨ z = z₃) → c' = v := by
      rintro c' (hY | hv') ⟨z₁, z₂, z₃, hz⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hfour c' hY
        exact False.elim (four_not_in_three hpqne hpr hpt hqr hqt hrtne
          (hz p hpC h1) (hz q hqC h2) (hz r hrC h3) (hz t htC h4))
      · exact Set.mem_singleton_iff.mp hv'
    obtain ⟨hna, hnb, hne'⟩ :
        (∃ z₁ z₂ z₃ : V, ∀ z ∈ C, G.Adj a' z → z = z₁ ∨ z = z₂ ∨ z = z₃) ∧
          (∃ z₁ z₂ z₃ : V, ∀ z ∈ C, G.Adj b' z → z = z₁ ∨ z = z₂ ∨ z = z₃) ∧ a' ≠ b' := by
      rcases hleap with hl | hl
      · exact leap_nbrs_pair hl (hxne a' ha'W).1 (hxne a' ha'W).2
          (hxne b' hb'W).1 (hxne b' hb'W).2
      · exact leap_nbrs_pair hl (hxne a' ha'W).2 (hxne a' ha'W).1
          (hxne b' hb'W).2 (hxne b' hb'W).1
    exact hne' ((hkill a' ha'W hna).trans (hkill b' hb'W hnb).symm)

/-! ### The main statement -/

/-- Let `G` be Berge and `(C, Y)` a wheel such that no odd wheel has a hub strictly containing `Y`.
Let `v` be off `C ∪ Y`, not `Y`-complete, with two distinct nonadjacent rim neighbours. Then `C` has
no odd `(Y ∪ {v})`-segment. -/
theorem no_odd_ext_segment [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {C : List V} {Y : Set V} (hw : IsWheel G C Y)
    (hYmax : ¬ ∃ (C' : List V) (Y' : Set V), IsOddWheel G C' Y' ∧ Y ⊂ Y')
    {v : V} (hvC : v ∉ C) (hvY : v ∉ Y) (hvnY : ¬ VertexComplete G v Y)
    {a b : V} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hnadj : ¬ G.Adj a b) :
    ¬ ∃ S : List V, IsSegment G C (Y ∪ {v}) S ∧ Odd (pathLength S) := by
  rintro ⟨S, hS, hSodd⟩
  have hWne : (Y ∪ {v} : Set V).Nonempty := ⟨v, Or.inr rfl⟩
  have hCW : ∀ u ∈ C, u ∉ (Y ∪ {v} : Set V) := by
    intro u hu hmem
    rcases hmem with h | h
    · exact hw.notMem u hu h
    · exact hvC (by rw [← Set.mem_singleton_iff.mp h]; exact hu)
  have hWanti : AnticonnectedSet G (Y ∪ {v} : Set V) := by
    obtain ⟨y₀, hy₀Y, hy₀⟩ : ∃ y₀ ∈ Y, ¬ G.Adj v y₀ := by
      by_contra hcon; push Not at hcon; exact hvnY hcon
    exact connectedSet_union_singleton hw.anticonnected
      ⟨y₀, hy₀Y, ⟨fun h => hvY (by rw [h]; exact hy₀Y), hy₀⟩⟩
  have hYW : Y ⊂ (Y ∪ {v} : Set V) :=
    ⟨Set.subset_union_left, fun hsub => hvY (hsub (Or.inr rfl))⟩
  have hnotW : ¬ IsWheel G C (Y ∪ {v} : Set V) := fun hWwheel =>
    hYmax ⟨C, Y ∪ {v}, ⟨hWwheel, S, hS, hSodd⟩, hYW⟩
  have hnoteven := not_even_cycCount_of_odd_segment hw.isHoleList hw.six_le_holeLength
    hWne hWanti hCW hnotW hS hSodd
  exact false_of_odd_ext_cycCount hBerge hw haC hbC hab hva hvb hnadj hWanti hCW hnoteven

end PaperLib.PerfectGraph
