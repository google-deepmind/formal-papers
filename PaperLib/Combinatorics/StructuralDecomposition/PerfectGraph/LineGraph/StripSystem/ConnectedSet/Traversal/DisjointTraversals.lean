/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.TwoHubs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.Degenerate
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Two traversals with no common end

This file shows that a choice of rungs cannot have two traversals with no common end. Suppose `ij`
satisfies the first two conditions of a traversal, `ab` is a traversal, and `i, j, a, b` are
distinct. The third condition for `ab` confines the neighbours of `i` to `{j, a, b}` and those of
`j` to `{i, a, b}`. Since `J` is 3-connected, it is `K₄` on these four vertices. Each of the four
rungs between `{i, j}` and `{a, b}` has one vertex in both end sets, so it has length zero. Then the
line graph formed by the choice is degenerate, which the hypothesis on choices of rungs excludes.
The file also proves small facts about 3-connected graphs and `K₄`.

## Main results

* `cover_of_hub_neighbourhoods`: the four vertices are all of `J`
* `false_of_disjoint_traversals`: no two disjoint traversals
* `k4_of_edges_meet`: two edges that every nearby edge meets span `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-! ## Two small graph facts -/

/-- A set closed under taking neighbours contains everything reachable from it. -/
private theorem mem_of_walk {W : Type*} {Γ : SimpleGraph W} {T : Set W}
    (hT : ∀ x ∈ T, ∀ y : W, Γ.Adj x y → y ∈ T) :
    ∀ {x y : W}, Γ.Walk x y → x ∈ T → y ∈ T := by
  intro x y w
  induction w with
  | nil => exact id
  | cons hadj _ ih => exact fun hx => ih (hT _ hx _ hadj)

/-- A vertex of a 3-connected graph has more than two neighbours. -/
theorem not_two_neighbours [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3)
    (u p q : U) (hsub : ∀ w : U, J.Adj u w → w = p ∨ w = q) : False := by
  have := Fintype.ofFinite U
  have hle : (J.neighborSet u).ncard ≤ ({p, q} : Set U).ncard :=
    Set.ncard_le_ncard (fun w hw => by rcases hsub w hw with h | h
                                       · exact Or.inl h
                                       · exact Or.inr h) (Set.toFinite _)
  have hpq : ({p, q} : Set U).ncard ≤ 2 := by
    refine le_trans (Set.ncard_insert_le _ _) ?_
    simp [Set.ncard_singleton]
  have := three_le_degree_of_three_connected J hJ u
  omega

/-- In a 3-connected graph every vertex has a neighbour outside any prescribed pair. -/
theorem exists_adj_ne_two [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3) (a b c : U) :
    ∃ w : U, J.Adj a w ∧ w ≠ b ∧ w ≠ c := by
  have := Fintype.ofFinite U
  classical
  by_contra hcon
  push Not at hcon
  refine not_two_neighbours hJ a b c ?_
  intro w hw
  by_cases hb : w = b
  · exact Or.inl hb
  · exact Or.inr (hcon w hw hb)

/-- Let `ij` be an edge of a 3-connected graph `J`, and let `a` and `b` be two other vertices. If
every neighbour of `i` is in `{j, a, b}` and every neighbour of `j` is in `{i, a, b}`, then every
vertex of `J` is one of `i, j, a, b`. Otherwise deleting `a` and `b` would separate `i` and `j` from
the rest. -/
theorem cover_of_hub_neighbourhoods [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {i j a b : U} (hia : i ≠ a) (hib : i ≠ b)
    (hNi : ∀ w : U, J.Adj i w → w = j ∨ w = a ∨ w = b)
    (hNj : ∀ w : U, J.Adj j w → w = i ∨ w = a ∨ w = b) :
    ∀ c : U, c = i ∨ c = j ∨ c = a ∨ c = b := by
  have := Fintype.ofFinite U
  classical
  intro c
  by_cases hca : c = a
  · exact Or.inr (Or.inr (Or.inl hca))
  by_cases hcb : c = b
  · exact Or.inr (Or.inr (Or.inr hcb))
  -- delete `a` and `b`
  have hpair : ({a, b} : Set U).ncard < 3 := by
    have := Set.ncard_insert_le a ({b} : Set U)
    rw [Set.ncard_singleton] at this
    omega
  have hconn := hJ.2 ({a, b} : Set U) hpair
  have hiT : i ∈ ({a, b} : Set U)ᶜ := by
    rintro (h | h)
    · exact hia h
    · exact hib h
  have hcT : c ∈ ({a, b} : Set U)ᶜ := by
    rintro (h | h)
    · exact hca h
    · exact hcb h
  set T : Set U := ({a, b} : Set U)ᶜ with hTdef
  set D : Set (↥T) := {x : ↥T | (x : U) = i ∨ (x : U) = j} with hDdef
  have hclosed : ∀ x ∈ D, ∀ y : ↥T, (J.induce T).Adj x y → y ∈ D := by
    intro x hx y hxy
    have hadj : J.Adj (x : U) (y : U) := hxy
    have hyT : (y : U) ∉ ({a, b} : Set U) := y.2
    rcases hx with hx | hx
    · rw [hx] at hadj
      rcases hNi _ hadj with h | h | h
      · exact Or.inr h
      · exact absurd (h ▸ Set.mem_insert _ _) hyT
      · exact absurd (h ▸ Set.mem_insert_of_mem _ rfl) hyT
    · rw [hx] at hadj
      rcases hNj _ hadj with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ Set.mem_insert _ _) hyT
      · exact absurd (h ▸ Set.mem_insert_of_mem _ rfl) hyT
  obtain ⟨w⟩ := hconn.preconnected ⟨i, hiT⟩ ⟨c, hcT⟩
  have hmem : c = i ∨ c = j := mem_of_walk hclosed w (Or.inl rfl)
  rcases hmem with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- In `K₄` on `{h,i,j,k}`, an edge meeting each of `hj`, `hk`, `ij`, `ik` is `hi` or `jk`. -/
theorem edge_meeting_four {h i j k p q : U} (hnd : [h, i, j, k].Nodup)
    (hcover : ∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k) (hpq : p ≠ q)
    (d1 : h = p ∨ h = q ∨ j = p ∨ j = q) (d2 : h = p ∨ h = q ∨ k = p ∨ k = q)
    (d3 : i = p ∨ i = q ∨ j = p ∨ j = q) (d4 : i = p ∨ i = q ∨ k = p ∨ k = q) :
    (p = h ∧ q = i) ∨ (p = i ∧ q = h) ∨ (p = j ∧ q = k) ∨ (p = k ∧ q = j) := by
  have hd : h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at hnd
    tauto
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hd
  have e1' := e1.symm
  have e2' := e2.symm
  have e3' := e3.symm
  have e4' := e4.symm
  have e5' := e5.symm
  have e6' := e6.symm
  rcases hcover p with rfl | rfl | rfl | rfl <;> rcases hcover q with rfl | rfl | rfl | rfl <;>
    simp_all

/-- Four ends of two different edges meeting all other incident edges in a 3-connected graph are
pairwise distinct. -/
private theorem nodup_of_edges_meet [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {h i j k : U} (hhi : J.Adj h i) (hjk : J.Adj j k) (hne : s(h, i) ≠ s(j, k))
    (hmeet : ∀ w : U, w ≠ i → J.Adj h w → (w = j ∨ w = k ∨ h = j ∨ h = k))
    (hmeet' : ∀ w : U, w ≠ h → J.Adj i w → (w = j ∨ w = k ∨ i = j ∨ i = k)) :
    [h, i, j, k].Nodup := by
  have hhj : h ≠ j := by
    intro heq
    have hik : i ≠ k := fun heq2 => hne (by rw [heq, heq2])
    refine not_two_neighbours hJ i h k fun w hw => ?_
    by_cases hwh : w = h
    · exact Or.inl hwh
    · rcases hmeet' w hwh hw with hc | hc | hc | hc
      · exact Or.inl (hc.trans heq.symm)
      · exact Or.inr hc
      · exact absurd (hc.trans heq.symm) hhi.ne'
      · exact absurd hc hik
  have hhk : h ≠ k := by
    intro heq
    have hij2 : i ≠ j := fun heq2 => hne (by rw [heq, heq2, Sym2.eq_swap])
    refine not_two_neighbours hJ i h j fun w hw => ?_
    by_cases hwh : w = h
    · exact Or.inl hwh
    · rcases hmeet' w hwh hw with hc | hc | hc | hc
      · exact Or.inr hc
      · exact Or.inl (hc.trans heq.symm)
      · exact absurd hc hij2
      · exact absurd (hc.trans heq.symm) hhi.ne'
  have hij' : i ≠ j := by
    intro heq
    refine not_two_neighbours hJ h i k fun w hw => ?_
    by_cases hwi : w = i
    · exact Or.inl hwi
    · rcases hmeet w hwi hw with hc | hc | hc | hc
      · exact Or.inl (hc.trans heq.symm)
      · exact Or.inr hc
      · exact absurd hc hhj
      · exact absurd hc hhk
  have hik' : i ≠ k := by
    intro heq
    refine not_two_neighbours hJ h i j fun w hw => ?_
    by_cases hwi : w = i
    · exact Or.inl hwi
    · rcases hmeet w hwi hw with hc | hc | hc | hc
      · exact Or.inr hc
      · exact Or.inl (hc.trans heq.symm)
      · exact absurd hc hhj
      · exact absurd hc hhk
  have h1 : h ≠ i := hhi.ne
  have h2 : j ≠ k := hjk.ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    and_true, not_or]
  tauto

/-- Let `hi` and `jk` be different edges of a 3-connected graph `J`. Suppose every other edge at `h`
or `i` has an end in `{j, k}`, and every other edge at `j` or `k` has an end in `{h, i}`. Then
`h, i, j, k` are distinct, and each of them is adjacent exactly to the other three. Each of the four
vertices has at least three neighbours, so a coincidence among them would leave some vertex with at
most two neighbours. -/
theorem k4_of_edges_meet [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3) {h i j k : U}
    (hhi : J.Adj h i) (hjk : J.Adj j k) (hne : s(h, i) ≠ s(j, k))
    (hmeet : ∀ w : U, w ≠ i → J.Adj h w → (w = j ∨ w = k ∨ h = j ∨ h = k))
    (hmeet' : ∀ w : U, w ≠ h → J.Adj i w → (w = j ∨ w = k ∨ i = j ∨ i = k))
    (hmeetj : ∀ w : U, w ≠ k → J.Adj j w → (w = h ∨ w = i ∨ j = h ∨ j = i))
    (hmeetk : ∀ w : U, w ≠ j → J.Adj k w → (w = h ∨ w = i ∨ k = h ∨ k = i)) :
    [h, i, j, k].Nodup ∧
      (∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj j w ↔ (w = h ∨ w = i ∨ w = k)) ∧
      (∀ w : U, J.Adj k w ↔ (w = h ∨ w = i ∨ w = j)) := by
  have hdeg : ∀ a : U, 3 ≤ (J.neighborSet a).ncard :=
    fun a => three_le_degree_of_three_connected J hJ a
  have hnd : [h, i, j, k].Nodup := nodup_of_edges_meet hJ hhi hjk hne hmeet hmeet'
  have hd : h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at hnd
    tauto
  obtain ⟨-, hhj, hhk, hij', hik', -⟩ := hd
  have hsubh : ∀ w : U, J.Adj h w → (w = i ∨ w = j ∨ w = k) := by
    intro w hw
    by_cases hwi : w = i
    · exact Or.inl hwi
    · rcases hmeet w hwi hw with hc | hc | hc | hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
      · exact absurd hc hhj
      · exact absurd hc hhk
  have hsubi : ∀ w : U, J.Adj i w → (w = h ∨ w = j ∨ w = k) := by
    intro w hw
    by_cases hwh : w = h
    · exact Or.inl hwh
    · rcases hmeet' w hwh hw with hc | hc | hc | hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
      · exact absurd hc hij'
      · exact absurd hc hik'
  have hsubj : ∀ w : U, J.Adj j w → (w = h ∨ w = i ∨ w = k) := by
    intro w hw
    by_cases hwk : w = k
    · exact Or.inr (Or.inr hwk)
    · rcases hmeetj w hwk hw with hc | hc | hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact absurd hc.symm hhj
      · exact absurd hc.symm hij'
  have hsubk : ∀ w : U, J.Adj k w → (w = h ∨ w = i ∨ w = j) := by
    intro w hw
    by_cases hwj : w = j
    · exact Or.inr (Or.inr hwj)
    · rcases hmeetk w hwj hw with hc | hc | hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact absurd hc.symm hhk
      · exact absurd hc.symm hik'
  have hfill : ∀ (a b c d : U), b ≠ c → b ≠ d → c ≠ d →
      (∀ w : U, J.Adj a w → (w = b ∨ w = c ∨ w = d)) →
      (∀ w : U, J.Adj a w ↔ (w = b ∨ w = c ∨ w = d)) := by
    intro a b c d hbc hbd hcd hsub
    have hsub' : J.neighborSet a ⊆ ({b, c, d} : Set U) := fun w hw => by
      rcases hsub w hw with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
    have hcard : ({b, c, d} : Set U).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩
    have heq : J.neighborSet a = ({b, c, d} : Set U) :=
      Set.eq_of_subset_of_ncard_le hsub' (by rw [hcard]; exact hdeg a) (Set.toFinite _)
    intro w
    refine ⟨hsub w, fun hw => ?_⟩
    have : w ∈ J.neighborSet a := by
      rw [heq]
      rcases hw with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
    exact this
  exact ⟨hnd, hfill h i j k hij' hik' hjk.ne hsubh, hfill i h j k hhj hhk hjk.ne hsubi,
    hfill j h i k hhi.ne hhk hik' hsubj, hfill k h i j hhi.ne hhj hij' hsubk⟩

/-! ## Rungs of length zero -/

/-- A rung with a vertex in `N_u ∩ N_v` has length `0`. -/
theorem zero_rung_of_common_end {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
    {N : U → Set V} {u v : U} {L : List V} (hL : IsUVRung G J S N u v L)
    {x : V} (hxL : x ∈ L) (hxu : x ∈ N u) (hxv : x ∈ N v) : pathLength L = 0 := by
  obtain ⟨-, s, t, hpath, -, hsN, htN⟩ := hL
  have hxs : x = s := (hsN x hxL).mp hxu
  have hxt : x = t := (htN x hxL).mp hxv
  have hst : s = t := hxs ▸ hxt
  have hpos : 0 < L.length := path_length_pos hpath.isPathList
  have hfirst := getElem_zero_of_head? hpath.head?_eq hpos
  have hlast := getElem_last_of_getLast? hpath.getLast?_eq hpos
  have helem : L[0]'hpos = L[L.length - 1]'(by omega) := hfirst.trans (hst.trans hlast.symm)
  have hind : 0 = L.length - 1 := hpath.nodup.getElem_inj_iff.mp helem
  simp only [pathLength]
  omega

/-- A symmetric rung whose unique edge to `F` meets both `N u` and `N v` has length `0`. -/
private theorem zero_rung_of_both_unique_edges {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} {F : Set V} {f : V}
    {R : U → U → List V} {u v : U}
    (hRuv : IsUVRung G J S N u v (R u v)) (hRsym : R v u = (R u v).reverse)
    (h1 : ∃ r : V, r ∈ R u v ∧ r ∈ N u ∧ UniqueEdgeBetween G {x : V | x ∈ R u v} F r f)
    (h2 : ∃ r' : V, r' ∈ R v u ∧ r' ∈ N v ∧
      ∃ f' : V, UniqueEdgeBetween G {x : V | x ∈ R v u} F r' f') :
    pathLength (R u v) = 0 := by
  obtain ⟨r, hrR, hrN, -, -, -, huniq⟩ := h1
  obtain ⟨r', hr'R, hr'N, f', -, hf'F, hrf', -⟩ := h2
  have hr'mem : r' ∈ R u v := by rw [hRsym, List.mem_reverse] at hr'R; exact hr'R
  have hrr : r' = r := (huniq r' hr'mem f' hf'F hrf').1
  exact zero_rung_of_common_end hRuv hrR hrN (hrr ▸ hr'N)

/-- A 3-connected graph covered by four vertices is isomorphic to `K₄`. -/
private theorem k4_of_four_vertex_cover [Finite U] {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {i j a b : U} (hcover : ∀ c : U, c = i ∨ c = j ∨ c = a ∨ c = b) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  refine k4_of_two_hubs J hJ i j fun w hwi hwj x hx y hy => ?_
  have hx' : x = b ∨ x = a := by
    rcases hcover x with h | h | h | h
    · exact absurd h hx.2.1
    · exact absurd h hx.2.2
    · exact Or.inr h
    · exact Or.inl h
  have hy' : y = b ∨ y = a := by
    rcases hcover y with h | h | h | h
    · exact absurd h hy.2.1
    · exact absurd h hy.2.2
    · exact Or.inr h
    · exact Or.inl h
  rcases hcover w with h | h | h | h
  · exact absurd h hwi
  · exact absurd h hwj
  · subst h
    rcases hx' with hx1 | hx1
    · rcases hy' with hy1 | hy1
      · rw [hx1, hy1]
      · exact absurd (hy1 ▸ hy.1) (SimpleGraph.irrefl J)
    · exact absurd (hx1 ▸ hx.1) (SimpleGraph.irrefl J)
  · subst h
    rcases hx' with hx1 | hx1
    · exact absurd (hx1 ▸ hx.1) (SimpleGraph.irrefl J)
    · rcases hy' with hy1 | hy1
      · exact absurd (hy1 ▸ hy.1) (SimpleGraph.irrefl J)
      · rw [hx1, hy1]

/-! ## The degenerate four-cycle -/

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Suppose that
for every choice of rungs forming `L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and
`L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Let `R` be a symmetric choice of rungs, and
let `i, j, a, b` be distinct vertices of `J`. Suppose that for every neighbour `w ≠ j` of `i`, the
only edge between `R i w` and `F` joins its end in `N i` to `f₁`, and that for every neighbour
`w ≠ i` of `j`, the only edge between `R j w` and `F` joins its end in `N j` to `fn`. If `ab` is a
traversal of `R`, then we get a contradiction. -/
theorem false_of_disjoint_traversals [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (f₁ fn : V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ Rc u v} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (R : U → U → List V) (hR : RungChoice G J S N R)
    (i j a b : U) (hnd : [i, j, a, b].Nodup)
    (hb1 : ∀ w : U, w ≠ j → J.Adj i w →
        ∃ r : V, r ∈ R i w ∧ r ∈ N i ∧ UniqueEdgeBetween G {x : V | x ∈ R i w} F r f₁)
    (hb2 : ∀ w : U, w ≠ i → J.Adj j w →
        ∃ r : V, r ∈ R j w ∧ r ∈ N j ∧ UniqueEdgeBetween G {x : V | x ∈ R j w} F r fn)
    (htrav : IsTraversal G J N F f₁ fn R a b) :
    False := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨hRfam, hRsym⟩ := hR
  obtain ⟨-, htrA, htrB, htrOut⟩ := htrav
  have hd : i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ a ≠ b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at hnd
    tauto
  obtain ⟨hijne, hia, hib, hja, hjb, habne⟩ := hd
  have hNsub : ∀ (u v : U) (f : V), u ≠ a → u ≠ b →
      (∀ w : U, w ≠ v → J.Adj u w →
        ∃ r : V, r ∈ R u w ∧ r ∈ N u ∧ UniqueEdgeBetween G {x : V | x ∈ R u w} F r f) →
      ∀ w : U, J.Adj u w → w = v ∨ w = a ∨ w = b := by
    intro u v f hua hub hbu w huw
    by_cases hwv : w = v
    · exact Or.inl hwv
    by_cases hwa : w = a
    · exact Or.inr (Or.inl hwa)
    by_cases hwb : w = b
    · exact Or.inr (Or.inr hwb)
    exfalso
    obtain ⟨r, -, -, hrR, hfF, hrf, -⟩ := hbu w hwv huw
    have huwne : u ≠ w := huw.ne
    have hnd2 : [u, w, a, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or]
      tauto
    exact htrOut u w huw hnd2 hrR hfF hrf
  have hNi : ∀ w : U, J.Adj i w → w = j ∨ w = a ∨ w = b := hNsub i j f₁ hia hib hb1
  have hNj : ∀ w : U, J.Adj j w → w = i ∨ w = a ∨ w = b := hNsub j i fn hja hjb hb2
  have hadj3 : ∀ (u x y z : U), (∀ w : U, J.Adj u w → w = x ∨ w = y ∨ w = z) →
      J.Adj u y ∧ J.Adj u z := fun u x y z hNu =>
    ⟨by by_contra hc; exact not_two_neighbours hJ u x z fun w hw => by
          rcases hNu w hw with h | h | h
          · exact Or.inl h
          · exact absurd (h ▸ hw) hc
          · exact Or.inr h,
     by by_contra hc; exact not_two_neighbours hJ u x y fun w hw => by
          rcases hNu w hw with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ hw) hc⟩
  obtain ⟨hiaAdj, hibAdj⟩ := hadj3 i j a b hNi
  obtain ⟨hjaAdj, hjbAdj⟩ := hadj3 j i a b hNj
  have hcover : ∀ c : U, c = i ∨ c = j ∨ c = a ∨ c = b :=
    cover_of_hub_neighbourhoods hJ hia hib hNi hNj
  have hz_ia : pathLength (R i a) = 0 :=
    zero_rung_of_both_unique_edges (hRfam i a hiaAdj) (hRsym i a hiaAdj)
      (hb1 a hja.symm hiaAdj)
      (let ⟨r', h1, h2, h3⟩ := htrA i hib hiaAdj.symm; ⟨r', h1, h2, f₁, h3⟩)
  have hz_ib : pathLength (R i b) = 0 :=
    zero_rung_of_both_unique_edges (hRfam i b hibAdj) (hRsym i b hibAdj)
      (hb1 b hjb.symm hibAdj)
      (let ⟨r', h1, h2, h3⟩ := htrB i hia hibAdj.symm; ⟨r', h1, h2, fn, h3⟩)
  have hz_ja : pathLength (R j a) = 0 :=
    zero_rung_of_both_unique_edges (hRfam j a hjaAdj) (hRsym j a hjaAdj)
      (hb2 a hia.symm hjaAdj)
      (let ⟨r', h1, h2, h3⟩ := htrA j hjb hjaAdj.symm; ⟨r', h1, h2, f₁, h3⟩)
  have hz_jb : pathLength (R j b) = 0 :=
    zero_rung_of_both_unique_edges (hRfam j b hjbAdj) (hRsym j b hjbAdj)
      (hb2 b hib.symm hjbAdj)
      (let ⟨r', h1, h2, h3⟩ := htrB j hja hjbAdj.symm; ⟨r', h1, h2, fn, h3⟩)
  have hz_aj : pathLength (R a j) = 0 := by rw [hRsym j a hjaAdj]; simpa [pathLength] using hz_ja
  have hz_bi : pathLength (R b i) = 0 := by rw [hRsym i b hibAdj]; simpa [pathLength] using hz_ib
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN R hRfam hRsym
  have hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := k4_of_four_vertex_cover hJ hcover
  have hnd4 : [i, a, j, b].Nodup := by
    have haj : a ≠ j := hja.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or]
    tauto
  have hdegen : DegenerateAppearance J H :=
    degenerate_of_zero_four_cycle hJ hSN hForms hK4 hnd4
      (fun u => by rcases hcover u with h | h | h | h
                   · exact Or.inl h
                   · exact Or.inr (Or.inr (Or.inl h))
                   · exact Or.inr (Or.inl h)
                   · exact Or.inr (Or.inr (Or.inr h)))
      hiaAdj hjaAdj.symm hjbAdj hibAdj.symm hz_ia hz_aj hz_jb hz_bi
  obtain ⟨-, ⟨phi⟩⟩ := hForms.2
  exact (hallNotSat n H R _ phi rfl hForms).2 hK4 hdegen

end PaperLib.PerfectGraph
