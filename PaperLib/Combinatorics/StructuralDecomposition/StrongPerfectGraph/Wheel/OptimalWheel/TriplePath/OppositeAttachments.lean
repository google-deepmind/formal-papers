/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# A connected set with opposite attachments

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. This file
finds a connected set `F` off the wheel, with no `Y`-complete vertex, whose attachments on the rim
include two nonadjacent vertices of opposite wheel parity. The set `F` is the interior of a minimal
path, and it is the input to the attachment theorem for odd wheels.

## Main results

* `exists_opposite_attachments_set`: the connected set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Auxiliary lemmas -/

/-- A singleton vertex set is connected. -/
private theorem singleton_connected (H : SimpleGraph V) (v : V) :
    ConnectedSet H ({v} : Set V) := by
  intro p q
  have hpq : p = q := Subtype.ext (p.2.trans q.2.symm)
  rw [hpq]

/-- Every vertex lies in a maximal anticonnected set of `G`. -/
private theorem exists_anticomponent [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ B : Set V, IsAnticomponent G Set.univ B ∧ v ∈ B := by
  classical
  obtain ⟨B, hB⟩ := Set.Finite.exists_maximal
    (s := {B : Set V | AnticonnectedSet G B ∧ v ∈ B}) (Set.toFinite _)
    ⟨({v} : Set V), singleton_connected Gᶜ v, rfl⟩
  refine ⟨B, ⟨Set.subset_univ _, hB.1.1, ?_⟩, hB.1.2⟩
  intro D hBD _ hD
  have hvD : v ∈ D := hBD hB.1.2
  exact Set.Subset.antisymm (hB.2 ⟨hD, hvD⟩ hBD) hBD

/-- A hole of length at least six contains no four-cycle. -/
private theorem no_four_cycle {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    (hn : 6 ≤ C.length) {p q r s : V} (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C)
    (hpr : p ≠ r) (hqs : q ≠ s)
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s) (hsp : G.Adj s p) : False := by
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hq
  obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hr
  obtain ⟨l, hl, hlv⟩ := List.getElem_of_mem hs
  have e1 := hole_adj_index hC hi hj (by rw [hiv, hjv]; exact hpq)
  have e2 := hole_adj_index hC hj hk (by rw [hjv, hkv]; exact hqr)
  have e3 := hole_adj_index hC hk hl (by rw [hkv, hlv]; exact hrs)
  have e4 := hole_adj_index hC hl hi (by rw [hlv, hiv]; exact hsp)
  have hik : i ≠ k := by rintro rfl; exact hpr (hiv.symm.trans hkv)
  have hjl : j ≠ l := by rintro rfl; exact hqs (hjv.symm.trans hlv)
  rcases e1 with h1 | h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases e2 with h2 | h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases e3 with h3 | h3 | ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
        rcases e4 with h4 | h4 | ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> omega

/-- Two vertices with neighbours in a connected set `N` are joined by an induced path with interior
in `N`. -/
private theorem exists_path_interior_in' {G : SimpleGraph V} {N : Set V}
    (hN : ConnectedSet G N) {u w : V}
    (hu : ∃ t ∈ N, G.Adj u t) (hw : ∃ t ∈ N, G.Adj w t) :
    ∃ q : List V, IsPathFrom G q u w ∧ ∀ t ∈ interior q, t ∈ N := by
  obtain ⟨c, hcN, huc⟩ := hu
  obtain ⟨d, hdN, hwd⟩ := hw
  have h1 : ConnectedSet G (N ∪ {u}) := connectedSet_union_singleton hN ⟨c, hcN, huc⟩
  have h2 : ConnectedSet G ((N ∪ {u}) ∪ {w}) :=
    connectedSet_union_singleton h1 ⟨d, Or.inl hdN, hwd⟩
  obtain ⟨q, hq, hqmem⟩ :=
    exists_isPathFrom_of_connected h2 (Or.inl (Or.inr rfl)) (Or.inr rfl)
  refine ⟨q, hq, ?_⟩
  intro z hz
  obtain ⟨hzq, hzu, hzw⟩ := (mem_interior_iff_of_pathFrom hq).mp hz
  rcases hqmem z hzq with (h | h) | h
  · exact h
  · exact absurd h hzu
  · exact absurd h hzw

/-- One end of a path with at least three vertices has a neighbour in the interior. -/
private theorem end_adj_interior {G : SimpleGraph V} {Q : List V} {u w : V}
    (hQ : IsPathFrom G Q u w) (hlen : 3 ≤ Q.length) :
    ∃ f, f ∈ interior Q ∧ G.Adj u f := by
  refine ⟨Q[1]'(by omega), getElem_mem_interior hQ.1 (by omega) le_rfl (by omega), ?_⟩
  have h0 : Q[0]'(show 0 < Q.length by omega) = u := getElem_zero_of_head? hQ.2.1 (by omega)
  have hadj := path_adj_succ hQ.1 (i := 0) (show 0 + 1 < Q.length by omega)
  rw [h0] at hadj
  exact hadj

/-- Every wheel rim in a Berge graph has two nonadjacent `Y`-complete vertices of opposite wheel
parity. -/
private theorem exists_nonadj_complete_opposite {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hwheel : IsWheel G C Y) (heven : Even (cycCount G Y C C.length))
    {π : V → ℕ} (hπ2 : ∀ x, π x < 2)
    (hπ : ∀ x y, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y)) :
    ∃ a b : V, a ∈ C ∧ b ∈ C ∧ VertexComplete G a Y ∧ VertexComplete G b Y ∧
      a ≠ b ∧ ¬ G.Adj a b ∧ ¬ SameWheelParity G C Y a b := by
  have hCh : IsHoleList G C := hwheel.isHoleList
  have hClen : 6 ≤ C.length := hwheel.six_le_holeLength
  obtain ⟨p, q, r, s, hpC, hqC, hrC, hsC, hEpq, hErs, hpr, hps, hqr, hqs⟩ := hwheel.exists_edges
  have hpq : G.Adj p q := hEpq.1
  have hrs : G.Adj r s := hErs.1
  have hmk : ∀ u w : V, u ∈ C → w ∈ C → VertexComplete G u Y → VertexComplete G w Y →
      π u ≠ π w → ¬ G.Adj u w →
      ∃ a b : V, a ∈ C ∧ b ∈ C ∧ VertexComplete G a Y ∧ VertexComplete G b Y ∧
        a ≠ b ∧ ¬ G.Adj a b ∧ ¬ SameWheelParity G C Y a b := by
    intro u w hu hw hcu hcw hne hnadj
    have huw : u ≠ w := fun h => hne (by rw [h])
    exact ⟨u, w, hu, hw, hcu, hcw, huw, hnadj, fun hsm => hne ((hπ u w hu hw huw).mp hsm)⟩
  have hπpq : π p ≠ π q := fun h =>
    not_sameWheelParity_of_edgeComplete hCh heven hpC hqC hEpq ((hπ p q hpC hqC hpq.ne).mpr h)
  have hπrs : π r ≠ π s := fun h =>
    not_sameWheelParity_of_edgeComplete hCh heven hrC hsC hErs ((hπ r s hrC hsC hrs.ne).mpr h)
  by_cases hcase : π p = π r
  · by_cases h1 : G.Adj p s
    · by_cases h2 : G.Adj q r
      · exact (no_four_cycle hCh hClen hpC hqC hrC hsC hpr hqs hpq h2 hrs h1.symm).elim
      · exact hmk q r hqC hrC hEpq.2.2 hErs.2.1 (by rw [← hcase]; exact fun h => hπpq h.symm) h2
    · exact hmk p s hpC hsC hEpq.2.1 hErs.2.2 (by rw [hcase]; exact hπrs) h1
  · by_cases h1 : G.Adj p r
    · by_cases h2 : G.Adj q s
      · exact (no_four_cycle hCh hClen hpC hqC hsC hrC hps hqr hpq h2 hrs.symm h1.symm).elim
      · refine hmk q s hqC hsC hEpq.2.2 hErs.2.2 ?_ h2
        have := hπ2 p; have := hπ2 q; have := hπ2 r; have := hπ2 s; omega
    · exact hmk p r hpC hrC hEpq.2.1 hErs.2.1 hcase h1

/-- A subpath of `P` whose interior avoids `C` and whose ends lie in `C` with opposite wheel parity
yields a connected set off `C` and `Y` with no `Y`-complete vertex and opposite nonadjacent
attachments. -/
private theorem exists_set_of_clean_opposite_path {G : SimpleGraph V} {C P Q : List V} {Y : Set V}
    {a b u w : V} (hCh : IsHoleList G C) (heven : Even (cycCount G Y C C.length))
    (hnadjab : ¬ G.Adj a b) (hP : IsPathFrom G P a b)
    (hPprop : ∀ t ∈ interior P, t ∉ Y ∧ ¬ VertexComplete G t Y)
    (hQ : IsPathFrom G Q u w) (hQP : ∀ t ∈ Q, t ∈ P)
    (hQint : ∀ t ∈ interior Q, t ∈ interior P)
    (huC : u ∈ C) (hwC : w ∈ C) (huw : u ≠ w) (hnsame : ¬ SameWheelParity G C Y u w)
    (hint : ∀ t ∈ interior Q, t ∉ C) :
    ∃ F : Set V,
      (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧
      ConnectedSet G F ∧ (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
      ∃ x ∈ attachments G F {z : V | z ∈ C},
        ∃ y ∈ attachments G F {z : V | z ∈ C},
          OppositeWheelParity G C Y x y ∧ ¬ G.Adj x y := by
  have hnadjuw : ¬ G.Adj u w := by
    intro hadj
    have hcu : VertexComplete G u Y := by
      by_contra hc
      exact hnsame (sameWheelParity_of_adj_of_not_complete hCh heven huC hwC hadj hc)
    have hcw : VertexComplete G w Y := by
      by_contra hc
      exact hnsame (sameWheelParity_symm
        (sameWheelParity_of_adj_of_not_complete hCh heven hwC huC hadj.symm hc))
    have hu2 : u = a ∨ u = b := by
      by_contra hcon; push Not at hcon
      exact (hPprop u ((mem_interior_iff_of_pathFrom hP).mpr
        ⟨hQP u (isPathFrom_ends_mem hQ).1, hcon.1, hcon.2⟩)).2 hcu
    have hw2 : w = a ∨ w = b := by
      by_contra hcon; push Not at hcon
      exact (hPprop w ((mem_interior_iff_of_pathFrom hP).mpr
        ⟨hQP w (isPathFrom_ends_mem hQ).2, hcon.1, hcon.2⟩)).2 hcw
    rcases hu2 with hu' | hu' <;> rcases hw2 with hw' | hw'
    · exact huw (hu'.trans hw'.symm)
    · exact hnadjab (by rw [← hu', ← hw']; exact hadj)
    · exact hnadjab (by rw [← hw', ← hu']; exact hadj.symm)
    · exact huw (hu'.trans hw'.symm)
  have hpos : 0 < Q.length := path_length_pos hQ.1
  have hlen2 : 2 ≤ Q.length := by
    by_contra hcon; push Not at hcon
    obtain ⟨hum, hwm⟩ := isPathFrom_ends_mem hQ
    obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hum
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hwm
    have hij : i = j := by omega
    subst hij; exact huw (hiu.symm.trans hjw)
  have hlen3 : 3 ≤ Q.length := by
    rcases Nat.lt_or_ge Q.length 3 with hlt | hge
    · exfalso
      have h2' : Q.length = 2 := by omega
      exact hnadjuw (isPathFrom_ends_adj_of_length_one hQ (by rw [pathLength.eq_1, h2']))
    · exact hge
  refine ⟨{z : V | z ∈ interior Q}, hint, fun f hf => (hPprop f (hQint f hf)).1, ?_,
    fun f hf => (hPprop f (hQint f hf)).2, u, ?_, w, ?_, ⟨huw, huC, hwC, hnsame⟩, hnadjuw⟩
  · have hIntPath : IsPathList G (interior Q) := by
      rw [interior_eq_drop_take]
      exact isPathList_take (isPathList_drop hQ.1 (by omega)) (by omega)
    exact connectedSet_setOf_mem_of_isPathList hIntPath
  · obtain ⟨f, hf, hadjf⟩ := end_adj_interior hQ hlen3
    exact ⟨huC, f, hf, hadjf⟩
  · obtain ⟨f, hf, hadjf⟩ := end_adj_interior (isPathFrom_reverse hQ) (by simpa using hlen3)
    exact ⟨hwC, f, mem_interior_reverse.mp hf, hadjf⟩

/-- Descending along subpaths of `P` with ends in `C` of opposite wheel parity produces a connected
set off `C` and `Y` with opposite nonadjacent attachments. -/
private theorem exists_set_of_opposite_path {G : SimpleGraph V} {C P : List V} {Y : Set V}
    {a b : V} (hCh : IsHoleList G C) (heven : Even (cycCount G Y C C.length))
    {π : V → ℕ} (hπ : ∀ x y, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y))
    (hnadjab : ¬ G.Adj a b) (hP : IsPathFrom G P a b)
    (hPprop : ∀ t ∈ interior P, t ∉ Y ∧ ¬ VertexComplete G t Y) :
    ∀ n : ℕ, ∀ (Q : List V) (u w : V), Q.length ≤ n →
      IsPathFrom G Q u w → (∀ t ∈ Q, t ∈ P) → (∀ t ∈ interior Q, t ∈ interior P) →
      u ∈ C → w ∈ C → u ≠ w → ¬ SameWheelParity G C Y u w →
      ∃ F : Set V,
        (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧
        ConnectedSet G F ∧ (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
        ∃ x ∈ attachments G F {z : V | z ∈ C},
          ∃ y ∈ attachments G F {z : V | z ∈ C},
            OppositeWheelParity G C Y x y ∧ ¬ G.Adj x y := by
  intro n
  induction n with
  | zero =>
      intro Q u w hlen hQ _ _ _ _ _ _
      exact absurd hlen (by have := path_length_pos hQ.1; omega)
  | succ m ih =>
      intro Q u w hlen hQ hQP hQint huC hwC huw hnsame
      have hπuw : π u ≠ π w := fun h => hnsame ((hπ u w huC hwC huw).mpr h)
      by_cases hint : ∃ t ∈ interior Q, t ∈ C
      · obtain ⟨t, htint, htC⟩ := hint
        obtain ⟨k, hk, hk1, hk2, hkt⟩ := exists_getElem_of_mem_interior hQ.1 htint
        by_cases hpar : π u = π t
        · have hπtw : π t ≠ π w := by rw [← hpar]; exact hπuw
          have hklt : k < Q.length - 1 := by omega
          have hlast : Q.length - 1 < Q.length := by omega
          refine ih ((Q.drop k).take (Q.length - 1 - k + 1)) t w ?_
            ⟨isPathList_slice hQ.1 hklt hlast, ?_, ?_⟩ ?_ ?_ htC hwC
            (fun h => hπtw (by rw [h]))
            (fun hs => hπtw ((hπ t w htC hwC (fun h => hπtw (by rw [h]))).mp hs))
          · rw [length_slice Q (le_of_lt hklt) hlast]; omega
          · rw [head?_slice Q (le_of_lt hklt) hlast]; exact congrArg some hkt
          · rw [getLast?_slice Q (le_of_lt hklt) hlast]
            exact congrArg some (getElem_last_of_getLast? hQ.2.2 (by omega))
          · intro z hz
            obtain ⟨idx, hidx, -, -, rfl⟩ := (mem_slice_iff Q (le_of_lt hklt) hlast).mp hz
            exact hQP _ (List.getElem_mem hidx)
          · intro z hz
            obtain ⟨idx, hidx, hlo, hhi, rfl⟩ :=
              (mem_interior_slice_iff hQ.1 hklt hlast).mp hz
            exact hQint _ (getElem_mem_interior hQ.1 hidx (by omega) (by omega))
        · have hk0 : (0 : ℕ) < k := by omega
          refine ih ((Q.drop 0).take (k - 0 + 1)) u t ?_
            ⟨isPathList_slice hQ.1 hk0 hk, ?_, ?_⟩ ?_ ?_ huC htC
            (fun h => hpar (by rw [h]))
            (fun hs => hpar ((hπ u t huC htC (fun h => hpar (by rw [h]))).mp hs))
          · rw [length_slice Q (Nat.zero_le k) hk]; omega
          · rw [head?_slice Q (Nat.zero_le k) hk]
            exact congrArg some (getElem_zero_of_head? hQ.2.1 (by omega))
          · rw [getLast?_slice Q (Nat.zero_le k) hk]; exact congrArg some hkt
          · intro z hz
            obtain ⟨idx, hidx, -, -, rfl⟩ := (mem_slice_iff Q (Nat.zero_le k) hk).mp hz
            exact hQP _ (List.getElem_mem hidx)
          · intro z hz
            obtain ⟨idx, hidx, hlo, hhi, rfl⟩ := (mem_interior_slice_iff hQ.1 hk0 hk).mp hz
            exact hQint _ (getElem_mem_interior hQ.1 hidx (by omega) (by omega))
      · push Not at hint
        exact exists_set_of_clean_opposite_path hCh heven hnadjab hP hPprop hQ hQP hQint
          huC hwC huw hnsame hint

/-! ### The theorem -/

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Then
there is a connected set `F`, disjoint from `C` and `Y`, with no `Y`-complete vertex, such that two
nonadjacent attachments of `F` on the rim have opposite wheel parity. -/
theorem exists_opposite_attachments_set [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y) :
    ∃ F : Set V,
      (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧
      ConnectedSet G F ∧ (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
      ∃ a ∈ attachments G F {u : V | u ∈ C},
        ∃ b ∈ attachments G F {u : V | u ∈ C},
          OppositeWheelParity G C Y a b ∧ ¬ G.Adj a b := by
  have := Fintype.ofFinite V
  classical
  have hwheel : IsWheel G C Y := hopt.1
  have hCh : IsHoleList G C := hwheel.isHoleList
  have hClen : 6 ≤ C.length := hwheel.six_le_holeLength
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hF6 : InF6 G := hG.1.1
  have heven := even_cycCount_of_wheel hBerge hwheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hCh heven
  obtain ⟨a, b, haC, hbC, haY, hbY, hab, hnadjab, hnsameab⟩ :=
    exists_nonadj_complete_opposite hwheel heven hπ2 hπ
  have hXYdisj : Disjoint {v : V | VertexComplete G v Y} Y :=
    Set.disjoint_left.mpr fun v hvX hvY => G.irrefl (hvX v hvY)
  have h152 := connectedSet_outside_complete_pair G hF6 hbsp
    {v : V | VertexComplete G v Y} Y ⟨a, haY⟩ hwheel.nonempty hXYdisj (fun v hv => hv)
  have hXYne : {v : V | VertexComplete G v Y} ∪ Y ≠ Set.univ := by
    intro hun
    rcases h152.1 hun with hcompleteG | ⟨⟨B₁, B₂, -, hB1, hB2, hall⟩, hcard⟩
    · exact hnadjab (hcompleteG a b hab)
    · have hsub : (Set.univ : Set V) ⊆ B₁ ∪ B₂ := fun v _ => by
        obtain ⟨B, hB, hvB⟩ := exists_anticomponent G v
        rcases hall B hB with h | h
        · exact Or.inl (h ▸ hvB)
        · exact Or.inr (h ▸ hvB)
      have h4 : (Set.univ : Set V).ncard ≤ 4 := by
        refine le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) ?_
        refine le_trans (Set.ncard_union_le _ _) ?_
        have hc1 := hcard B₁ hB1
        have hc2 := hcard B₂ hB2
        omega
      rw [Set.ncard_univ] at h4
      have hcard' : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
      have hle : C.length ≤ Fintype.card V := List.Nodup.length_le_card hCh.nodup
      omega
  obtain ⟨hNconn, hXnbr⟩ := h152.2 hXYne
  have hXnt : ({v : V | VertexComplete G v Y}).Nontrivial := ⟨a, haY, b, hbY, hab⟩
  obtain ⟨za, hza, hadja⟩ := hXnbr hXnt a haY
  obtain ⟨zb, hzb, hadjb⟩ := hXnbr hXnt b hbY
  obtain ⟨P, hP, hPint⟩ := exists_path_interior_in' hNconn ⟨za, hza, hadja⟩ ⟨zb, hzb, hadjb⟩
  have hPprop : ∀ t ∈ interior P, t ∉ Y ∧ ¬ VertexComplete G t Y := fun t ht =>
    ⟨fun hy => hPint t ht (Or.inr hy), fun hc => hPint t ht (Or.inl hc)⟩
  exact exists_set_of_opposite_path hCh heven hπ hnadjab hP hPprop P.length P a b le_rfl hP
    (fun t ht => ht) (fun t ht => ht) haC hbC hab hnsameab

end PaperLib.PerfectGraph
