/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Data.List.GetD
import Mathlib.Tactic.TypeStar

/-!
# Rung ends and the edges at branch-vertices

Let a choice of rungs `R` form `L(H)`, where `J` is 3-connected. This file shows that the first
vertices of the rungs at a vertex `u` of `J` correspond to the edges of `H` at one branch-vertex.
These first vertices are pairwise adjacent, by the axioms of a strip system, so they form a clique
with at least three vertices in `L(H)`. In the line graph of a bipartite graph, three pairwise
meeting edges share a vertex, so these first vertices come from the edges at one vertex `ι u` of
`H`. Counting degrees in the subdivision then shows that they are all the edges at `ι u`. The file
also proves small facts about `Sym2`, triangle-free graphs and degrees that are used on the way.

## Main results

* `exists_rung_end_dictionary_of_iso`: rung ends and edges at branch-vertices, for a given
  isomorphism
* `exists_iso_rung_end_dictionary`: the same, for some isomorphism
* `ncard_neighborSet_branch_le`: degrees of branch-vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

section Counting

variable {α : Type*} [Finite α]

/-- A set with at least two elements has two distinct members. -/
theorem exists_two_mem {s : Set α} (hs : 2 ≤ s.ncard) : ∃ a b, a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  obtain ⟨a, ha⟩ : s.Nonempty := by rw [← Set.ncard_pos (Set.toFinite _)]; omega
  have hc : (s \ {a}).ncard = s.ncard - 1 := Set.ncard_sdiff_singleton_of_mem ha
  obtain ⟨b, hb⟩ : (s \ {a}).Nonempty := by rw [← Set.ncard_pos (Set.toFinite _)]; omega
  exact ⟨a, b, ha, hb.1, fun h => hb.2 (by rw [← h]; rfl)⟩

omit [Finite α] in
/-- Removing one element from a set with at least three elements leaves at least two elements. -/
theorem two_le_ncard_diff {s : Set α} {a : α} (hs : 3 ≤ s.ncard) : 2 ≤ (s \ {a}).ncard := by
  by_cases h : a ∈ s
  · rw [Set.ncard_sdiff_singleton_of_mem h]; omega
  · rw [Set.sdiff_singleton_eq_self h]; omega

end Counting

section GeneralGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Two distinct vertices lying on the same `Sym2` pin it down. -/
theorem eq_sym2_of_mem_mem {a b : W} {e : Sym2 W} (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) :
    e = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩

/-- A bipartite graph has no triangle. -/
theorem no_triangle_of_bipartite (hbip : H.IsBipartite) {a b c : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c) : False := by
  obtain ⟨col⟩ := hbip
  have h1 : col a ≠ col b := col.valid hab
  have h2 : col b ≠ col c := col.valid hbc
  have h3 : col a ≠ col c := col.valid hac
  have e1 : (col a : ℕ) ≠ (col b : ℕ) := fun h => h1 (Fin.ext h)
  have e2 : (col b : ℕ) ≠ (col c : ℕ) := fun h => h2 (Fin.ext h)
  have e3 : (col a : ℕ) ≠ (col c : ℕ) := fun h => h3 (Fin.ext h)
  have l1 := (col a).isLt
  have l2 := (col b).isLt
  have l3 := (col c).isLt
  omega

/-- The two ends of an edge of `H` are distinct. -/
private theorem ne_of_mem_edge {a b : W} {e : Sym2 W} (he : e ∈ H.edgeSet) (hab : e = s(a, b)) :
    a ≠ b := by
  subst hab
  exact (SimpleGraph.mem_edgeSet _).mp he |>.ne

/-- Two distinct edges of `H` share at most one vertex. -/
theorem subsingleton_inter_of_ne {e f : Sym2 W} (hef : e ≠ f) {a b : W}
    (ha : a ∈ e) (ha' : a ∈ f) (hb : b ∈ e) (hb' : b ∈ f) : a = b := by
  by_contra hab
  exact hef ((eq_sym2_of_mem_mem hab ha hb).trans (eq_sym2_of_mem_mem hab ha' hb').symm)

/-- Three vertices on a single `Sym2` cannot be pairwise distinct. -/
private theorem two_eq_of_three_mem {e : Sym2 W} {a b c : W} (ha : a ∈ e) (hb : b ∈ e)
    (hc : c ∈ e) :
    a = b ∨ a = c ∨ b = c := by
  revert ha hb hc
  induction e using Sym2.ind with
  | _ p q => simp only [Sym2.mem_iff]; rintro (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> tauto

/-- **Three pairwise-intersecting edges of a triangle-free graph share a vertex.** -/
theorem exists_common_of_three (hbip : H.IsBipartite) {e₁ e₂ e₃ : Sym2 W}
    (h1 : e₁ ∈ H.edgeSet) (h2 : e₂ ∈ H.edgeSet) (h3 : e₃ ∈ H.edgeSet)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (m12 : ∃ w, w ∈ e₁ ∧ w ∈ e₂) (m13 : ∃ w, w ∈ e₁ ∧ w ∈ e₃)
    (m23 : ∃ w, w ∈ e₂ ∧ w ∈ e₃) :
    ∃ w : W, w ∈ e₁ ∧ w ∈ e₂ ∧ w ∈ e₃ := by
  obtain ⟨a, ha1, ha2⟩ := m12
  obtain ⟨b, hb1, hb3⟩ := m13
  obtain ⟨c, hc2, hc3⟩ := m23
  by_cases hab : a = b
  · exact ⟨a, ha1, ha2, hab ▸ hb3⟩
  · exfalso
    have he1 : e₁ = s(a, b) := eq_sym2_of_mem_mem hab ha1 hb1
    have hca : c ≠ a := by
      rintro rfl
      exact h13 (he1.trans (eq_sym2_of_mem_mem hab hc3 hb3).symm)
    have hcb : c ≠ b := by
      rintro rfl
      exact h12 (he1.trans (eq_sym2_of_mem_mem hab ha2 hc2).symm)
    have he2 : e₂ = s(a, c) := eq_sym2_of_mem_mem (Ne.symm hca) ha2 hc2
    have he3 : e₃ = s(b, c) := eq_sym2_of_mem_mem (Ne.symm hcb) hb3 hc3
    refine no_triangle_of_bipartite hbip (a := a) (b := b) (c := c) ?_ ?_ ?_
    · exact (SimpleGraph.mem_edgeSet _).mp (he1 ▸ h1)
    · exact (SimpleGraph.mem_edgeSet _).mp (he3 ▸ h3)
    · exact (SimpleGraph.mem_edgeSet _).mp (he2 ▸ h2)

/-- **Once three pairwise-distinct edges share a vertex `w`, every edge meeting all three
contains `w`.** -/
theorem mem_of_meets_three {e₁ e₂ e₃ e : Sym2 W} {w : W}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hw1 : w ∈ e₁) (hw2 : w ∈ e₂) (hw3 : w ∈ e₃)
    (m1 : ∃ x, x ∈ e ∧ x ∈ e₁) (m2 : ∃ x, x ∈ e ∧ x ∈ e₂)
    (m3 : ∃ x, x ∈ e ∧ x ∈ e₃) : w ∈ e := by
  by_contra hwe
  obtain ⟨x₁, hx1e, hx11⟩ := m1
  obtain ⟨x₂, hx2e, hx22⟩ := m2
  obtain ⟨x₃, hx3e, hx33⟩ := m3
  have hn1 : x₁ ≠ w := by rintro rfl; exact hwe hx1e
  have hn2 : x₂ ≠ w := by rintro rfl; exact hwe hx2e
  have hn3 : x₃ ≠ w := by rintro rfl; exact hwe hx3e
  have hE1 : e₁ = s(w, x₁) := eq_sym2_of_mem_mem (Ne.symm hn1) hw1 hx11
  have hE2 : e₂ = s(w, x₂) := eq_sym2_of_mem_mem (Ne.symm hn2) hw2 hx22
  have hE3 : e₃ = s(w, x₃) := eq_sym2_of_mem_mem (Ne.symm hn3) hw3 hx33
  rcases two_eq_of_three_mem hx1e hx2e hx3e with h | h | h
  · exact h12 (by rw [hE1, hE2, h])
  · exact h13 (by rw [hE1, hE3, h])
  · exact h23 (by rw [hE2, hE3, h])

/-- Every `Sym2` has a member. -/
theorem sym2_exists_mem (e : Sym2 W) : ∃ w : W, w ∈ e := by
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

/-- The number of edges of `H` at `w` equals the number of neighbours of `w`. -/
theorem incidentEdges_ncard (w : W) :
    (incidentEdges H w).ncard = (H.neighborSet w).ncard := by
  have himg : incidentEdges H w = (fun x => s(w, x)) '' (H.neighborSet w) := by
    ext e
    constructor
    · rintro ⟨he, hw⟩
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hw
      exact ⟨x, (SimpleGraph.mem_edgeSet _).mp he, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(SimpleGraph.mem_edgeSet _).mpr hx, Sym2.mem_mk_left _ _⟩
  rw [himg]
  refine Set.InjOn.ncard_image ?_
  intro a _ b _ hab
  exact (Sym2.congr_right).mp hab

/-- The last entry of a track from `a` to `b` is `b`. -/
theorem track_getElem_length_sub_one {q : List W} {a b : W} (h : IsTrackFrom H q a b) (hlen : 0 <
    q.length) :
    q[q.length - 1]'(by omega) = b := by
  have h' := h.getLast?_eq
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
  exact Option.some_injective _ h'

end GeneralGraph

section SubdivisionDegree

variable {U W : Type*} [Finite U] {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W}
  {T : U → U → List W}

/-- Let `H` be a subdivision of `J` given by an injective map `ι` and tracks `T u v`. Then `ι p` has
at most as many neighbours in `H` as `p` has in `J`, since every edge of `H` at `ι p` is the first
edge of the track of some edge of `J` at `p`. -/
theorem ncard_neighborSet_branch_le
    (hι : Function.Injective ι)
    (htrack : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlen : ∀ u v : U, J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse)
    (hnew : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hedges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v))
    (p : U) :
    (H.neighborSet (ι p)).ncard ≤ (J.neighborSet p).ncard := by
  have hsub : H.neighborSet (ι p) ⊆
      (fun q => (T p q).getD 1 (ι p)) '' (J.neighborSet p) := by
    intro x hx
    have hxe : s(ι p, x) ∈ H.edgeSet := (SimpleGraph.mem_edgeSet _).mpr hx
    rw [hedges] at hxe
    simp only [Set.mem_iUnion] at hxe
    obtain ⟨c, d, hcd, i, hi, hie⟩ := hxe
    have hlen2 : 2 ≤ (T c d).length := by
      have := hlen c d hcd; simp only [trackLength] at this; omega
    rcases Sym2.eq_iff.mp hie with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · -- `ι p` is the `i`-th vertex; it must be the first
      have hi0 : i = 0 := by
        by_contra hne
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact hnew c d hcd _ (mem_trackInterior_getElem (T c d) j (by omega)) ⟨p, e1⟩
      subst hi0
      have hpc : p = c := hι (by rw [e1, track_head (htrack c d hcd) (by omega)])
      subst hpc
      refine ⟨d, hcd, ?_⟩
      -- unfold the goal: the steps below need this form
      change (T p d).getD 1 (ι p) = x
      rw [List.getD_eq_getElem _ _ (by omega), e2]
    · -- `ι p` is the `(i+1)`-st vertex; it must be the last
      have hilast : i + 2 = (T c d).length := by
        by_contra hne
        exact hnew c d hcd _ (mem_trackInterior_getElem (T c d) i (by omega)) ⟨p, e1⟩
      have hpd : p = d := by
        refine hι ?_
        rw [e1, ← track_getElem_length_sub_one (htrack c d hcd) (by omega)]
        exact getElem_eq_of_index_eq (T c d) (by omega) _ _
      subst hpd
      refine ⟨c, hcd.symm, ?_⟩
      -- unfold the goal: the steps below need this form
      change (T p c).getD 1 (ι p) = x
      have hrv : (T p c) = (T c p).reverse := hrev c p hcd
      rw [List.getD_eq_getElem?_getD, hrv,
        List.getElem?_reverse (l := T c p) (i := 1) (by omega),
        (by omega : (T c p).length - 1 - 1 = i),
        List.getElem?_eq_getElem (by omega : i < (T c p).length)]
      simp [e2]
  calc (H.neighborSet (ι p)).ncard
      ≤ ((fun q => (T p q).getD 1 (ι p)) '' (J.neighborSet p)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (J.neighborSet p).ncard := Set.ncard_image_le (Set.toFinite _)

end SubdivisionDegree

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Each vertex `u` of `J` has a common vertex `ι u` belonging to every edge `Emap u v` for
neighbours `v` of `u`, and distinct neighbours give distinct edges. -/
private theorem exists_common_vertex_of_rung_edges {U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {H : SimpleGraph W} (hbip : H.IsBipartite)
    {R : U → U → List V}
    {φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})}
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard)
    {sfun : U → U → V}
    (hsStrip : ∀ u v : U, J.Adj u v → sfun u v ∈ S u v)
    (hsN : ∀ u v : U, J.Adj u v → sfun u v ∈ N u)
    (hsK : ∀ u v : U, J.Adj u v →
      sfun u v ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    {Emap : U → U → Sym2 W}
    (hEmap : ∀ (u v : U) (h : J.Adj u v), Emap u v = (↑(φ.symm ⟨sfun u v, hsK u v h⟩) : Sym2 W))
    (hEedge : ∀ u v : U, J.Adj u v → Emap u v ∈ H.edgeSet) :
    (∀ u v v' : U, J.Adj u v → J.Adj u v' → v ≠ v' → Emap u v ≠ Emap u v') ∧
      ∃ ι : U → W, ∀ u v : U, J.Adj u v → ι u ∈ Emap u v := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  have hEdgeNe : ∀ u v v' : U, J.Adj u v → J.Adj u v' → v ≠ v' → s(u, v) ≠ s(u, v') := by
    intro u v v' huv huv' hne hcon
    rcases Sym2.eq_iff.mp hcon with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hne h2
    · exact absurd huv (by rw [h2]; exact J.loopless.irrefl u)
  have hsne : ∀ u v v' : U, J.Adj u v → J.Adj u v' → v ≠ v' → sfun u v ≠ sfun u v' := by
    intro u v v' huv huv' hne hcon
    have hd := strip_disjoint hSN huv huv' (hEdgeNe u v v' huv huv' hne)
    exact Set.disjoint_left.mp hd (hsStrip u v huv) (hcon ▸ hsStrip u v' huv')
  have hEne : ∀ u v v' : U, J.Adj u v → J.Adj u v' → v ≠ v' → Emap u v ≠ Emap u v' := by
    intro u v v' huv huv' hne heq
    have h1 : (φ.symm ⟨sfun u v, hsK u v huv⟩ : H.edgeSet)
        = φ.symm ⟨sfun u v', hsK u v' huv'⟩ :=
      Subtype.ext (by rw [← hEmap u v huv, ← hEmap u v' huv', heq])
    exact hsne u v v' huv huv' hne (congrArg Subtype.val (φ.symm.injective h1))
  have hEmeet : ∀ u v v' : U, J.Adj u v → J.Adj u v' →
      ∃ w : W, w ∈ Emap u v ∧ w ∈ Emap u v' := by
    intro u v v' huv huv'
    rcases eq_or_ne v v' with rfl | hne
    · obtain ⟨w, hw⟩ := sym2_exists_mem (Emap u v)
      exact ⟨w, hw, hw⟩
    · have hadjG : G.Adj (sfun u v) (sfun u v') :=
        stripSystemNuv_complete hSN huv huv' hne ⟨hsN u v huv, hsStrip u v huv⟩
          ⟨hsN u v' huv', hsStrip u v' huv'⟩
      have hadjL : H.lineGraph.Adj (φ.symm ⟨sfun u v, hsK u v huv⟩)
          (φ.symm ⟨sfun u v', hsK u v' huv'⟩) := φ.symm.map_rel_iff.mpr hadjG
      obtain ⟨-, w, hw1, hw2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadjL
      exact ⟨w, by rw [hEmap u v huv]; exact hw1, by rw [hEmap u v' huv']; exact hw2⟩
  have hIotaEx : ∀ u : U, ∃ w : W, ∀ v : U, J.Adj u v → w ∈ Emap u v := by
    intro u
    have hn := hdeg u
    obtain ⟨v₁, hv₁⟩ : (J.neighborSet u).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    have hc1 : (J.neighborSet u \ {v₁}).ncard = (J.neighborSet u).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem hv₁
    obtain ⟨v₂, hv₂⟩ : (J.neighborSet u \ {v₁}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    have hc2 : ((J.neighborSet u \ {v₁}) \ {v₂}).ncard = (J.neighborSet u \ {v₁}).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem hv₂
    obtain ⟨v₃, hv₃⟩ : ((J.neighborSet u \ {v₁}) \ {v₂}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    have h12 : v₁ ≠ v₂ := fun h => hv₂.2 h.symm
    have h13 : v₁ ≠ v₃ := fun h => hv₃.1.2 h.symm
    have h23 : v₂ ≠ v₃ := fun h => hv₃.2 h.symm
    obtain ⟨w, hw1, hw2, hw3⟩ :=
      exists_common_of_three hbip (hEedge u v₁ hv₁) (hEedge u v₂ hv₂.1) (hEedge u v₃ hv₃.1.1)
        (hEne u v₁ v₂ hv₁ hv₂.1 h12) (hEne u v₁ v₃ hv₁ hv₃.1.1 h13)
        (hEmeet u v₁ v₂ hv₁ hv₂.1) (hEmeet u v₁ v₃ hv₁ hv₃.1.1) (hEmeet u v₂ v₃ hv₂.1 hv₃.1.1)
    exact ⟨w, fun v hv => mem_of_meets_three
      (hEne u v₁ v₂ hv₁ hv₂.1 h12) (hEne u v₁ v₃ hv₁ hv₃.1.1 h13)
      (hEne u v₂ v₃ hv₂.1 hv₃.1.1 h23) hw1 hw2 hw3
      (hEmeet u v v₁ hv hv₁) (hEmeet u v v₂ hv hv₂.1) (hEmeet u v v₃ hv hv₃.1.1)⟩
  choose ι hιmem using hIotaEx
  exact ⟨hEne, ι, hιmem⟩

omit [Fintype V] [DecidableEq V] in
/-- The common-vertex map `ι` sends every vertex of `J` to a branch-vertex of `H` and is
injective. -/
private theorem branch_and_injective_of_rung_map {U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {H : SimpleGraph W} {R : U → U → List V}
    {φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})}
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard)
    {sfun : U → U → V}
    (hsStrip : ∀ u v : U, J.Adj u v → sfun u v ∈ S u v)
    (hsK : ∀ u v : U, J.Adj u v →
      sfun u v ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    {Emap : U → U → Sym2 W}
    (hEmap : ∀ (u v : U) (h : J.Adj u v), Emap u v = (↑(φ.symm ⟨sfun u v, hsK u v h⟩) : Sym2 W))
    (hEedge : ∀ u v : U, J.Adj u v → Emap u v ∈ H.edgeSet)
    (hEne : ∀ u v v' : U, J.Adj u v → J.Adj u v' → v ≠ v' → Emap u v ≠ Emap u v')
    {ι : U → W} (hιmem : ∀ u v : U, J.Adj u v → ι u ∈ Emap u v) :
    (∀ u : U, ι u ∈ branchVertices H) ∧ Function.Injective ι := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  constructor
  · intro u
    have hn := hdeg u
    obtain ⟨v₁, hv₁⟩ : (J.neighborSet u).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    have hc1 : (J.neighborSet u \ {v₁}).ncard = (J.neighborSet u).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem hv₁
    obtain ⟨v₂, hv₂⟩ : (J.neighborSet u \ {v₁}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    have hc2 : ((J.neighborSet u \ {v₁}) \ {v₂}).ncard = (J.neighborSet u \ {v₁}).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem hv₂
    obtain ⟨v₃, hv₃⟩ : ((J.neighborSet u \ {v₁}) \ {v₂}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨x₁, hx₁⟩ := Sym2.mem_iff_exists.mp (hιmem u v₁ hv₁)
    obtain ⟨x₂, hx₂⟩ := Sym2.mem_iff_exists.mp (hιmem u v₂ hv₂.1)
    obtain ⟨x₃, hx₃⟩ := Sym2.mem_iff_exists.mp (hιmem u v₃ hv₃.1.1)
    have hadj : ∀ (v : U) (x : W), J.Adj u v → Emap u v = s(ι u, x) → H.Adj (ι u) x := by
      intro v x hv hx
      have := hEedge u v hv; rw [hx] at this; exact (SimpleGraph.mem_edgeSet _).mp this
    have hn12 : x₁ ≠ x₂ := fun h => hEne u v₁ v₂ hv₁ hv₂.1 (fun h' => hv₂.2 h'.symm)
      (hx₁.trans (h ▸ hx₂.symm))
    have hn13 : x₁ ≠ x₃ := fun h => hEne u v₁ v₃ hv₁ hv₃.1.1 (fun h' => hv₃.1.2 h'.symm)
      (hx₁.trans (h ▸ hx₃.symm))
    have hn23 : x₂ ≠ x₃ := fun h => hEne u v₂ v₃ hv₂.1 hv₃.1.1 (fun h' => hv₃.2 h'.symm)
      (hx₂.trans (h ▸ hx₃.symm))
    have hsubset : ({x₁, x₂, x₃} : Set W) ⊆ H.neighborSet (ι u) := by
      rintro y (rfl | rfl | rfl)
      · exact hadj v₁ _ hv₁ hx₁
      · exact hadj v₂ _ hv₂.1 hx₂
      · exact hadj v₃ _ hv₃.1.1 hx₃
    have hcard3 : ({x₁, x₂, x₃} : Set W).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨x₁, x₂, x₃, hn12, hn13, hn23, rfl⟩
    rw [mem_branchVertices_iff]
    calc (3 : ℕ) = ({x₁, x₂, x₃} : Set W).ncard := hcard3.symm
      _ ≤ (H.neighborSet (ι u)).ncard := Set.ncard_le_ncard hsubset (Set.toFinite _)
  · intro u u' heq
    by_contra hne
    obtain ⟨v₁, v₂, hv₁, hv₂, -⟩ := exists_two_mem (two_le_ncard_diff (a := u') (hdeg u))
    obtain ⟨w₁, w₂, hw₁, hw₂, hw12⟩ := exists_two_mem (two_le_ncard_diff (a := u) (hdeg u'))
    obtain ⟨v, w, hvmem, hwmem, hvw⟩ :
        ∃ v w : U, v ∈ J.neighborSet u \ {u'} ∧ w ∈ J.neighborSet u' \ {u} ∧ v ≠ w := by
      by_cases hc : v₁ = w₁
      · exact ⟨v₁, w₂, hv₁, hw₂, by rw [hc]; exact hw12⟩
      · exact ⟨v₁, w₁, hv₁, hw₁, hc⟩
    have huv : J.Adj u v := hvmem.1
    have hu'w : J.Adj u' w := hwmem.1
    have hvu' : v ≠ u' := fun h => hvmem.2 (by rw [h]; rfl)
    have hwu : w ≠ u := fun h => hwmem.2 (by rw [h]; rfl)
    have hnd : [u, v, u', w].Nodup := by
      have e1 : u ≠ v := huv.ne; have e2 : u' ≠ w := hu'w.ne
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, not_or]
      tauto
    have hnotadj : ¬ G.Adj (sfun u v) (sfun u' w) :=
      not_adj_of_disjoint_edges hSN huv hu'w hnd (hsStrip u v huv) (hsStrip u' w hu'w)
    have hsdiff : sfun u v ≠ sfun u' w := by
      intro hcon
      have hsymne : s(u, v) ≠ s(u', w) := by
        intro hcon2
        rcases Sym2.eq_iff.mp hcon2 with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hne h1
        · exact hwu h1.symm
      exact Set.disjoint_left.mp (strip_disjoint hSN huv hu'w hsymne)
        (hsStrip u v huv) (hcon ▸ hsStrip u' w hu'w)
    have hEdgeNe2 : (φ.symm ⟨sfun u v, hsK u v huv⟩ : H.edgeSet)
        ≠ φ.symm ⟨sfun u' w, hsK u' w hu'w⟩ := fun hcon =>
      hsdiff (congrArg Subtype.val (φ.symm.injective hcon))
    have hmem1 : ι u ∈ ((φ.symm ⟨sfun u v, hsK u v huv⟩ : H.edgeSet) : Sym2 W) := by
      rw [← hEmap u v huv]; exact hιmem u v huv
    have hmem2 : ι u ∈ ((φ.symm ⟨sfun u' w, hsK u' w hu'w⟩ : H.edgeSet) : Sym2 W) := by
      rw [← hEmap u' w hu'w, heq]; exact hιmem u' w hu'w
    exact hnotadj (φ.symm.map_rel_iff.mp
      (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hEdgeNe2, ι u, hmem1, hmem2⟩))

omit [Fintype V] [DecidableEq V] in
/-- Counting degrees over the subdivision shows `Set.range ι = branchVertices H` and identifies
all edges incident to `ι u` with `{Emap u v | J.Adj u v}`. -/
private theorem range_and_incidentEdges_of_rung_map {U W : Type*} [Finite U] [Finite W]
    {J : SimpleGraph U} {H : SimpleGraph W} (hsub : IsSubdivision J H)
    (hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard)
    {Emap : U → U → Sym2 W}
    (hEedge : ∀ u v : U, J.Adj u v → Emap u v ∈ H.edgeSet)
    (hEne : ∀ u v v' : U, J.Adj u v → J.Adj u v' → v ≠ v' → Emap u v ≠ Emap u v')
    {ι : U → W} (hιmem : ∀ u v : U, J.Adj u v → ι u ∈ Emap u v)
    (hιbranch : ∀ u : U, ι u ∈ branchVertices H) (hιinj : Function.Injective ι) :
    Set.range ι = branchVertices H ∧
      ∀ u : U, incidentEdges H (ι u) = {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = Emap u v} := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι₀, T, hι₀, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hsub
  have hbranchrange : branchVertices H = Set.range ι₀ :=
    Set.Subset.antisymm
      (branchVertices_subset_range htrack hrev hdisjint hcover hedges)
      (range_subset_branchVertices hι₀ htrack hlen hdisjint hnew hdeg)
  have hrangecard : ∀ f : U → W, Function.Injective f → (Set.range f).ncard = Nat.card U := by
    intro f hf
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]
  have hrange : Set.range ι = branchVertices H := by
    refine Set.eq_of_subset_of_ncard_le (fun w hw => ?_) ?_ (Set.toFinite _)
    · obtain ⟨u, rfl⟩ := hw; exact hιbranch u
    · rw [hbranchrange, hrangecard ι₀ hι₀, hrangecard ι hιinj]
  have hincl : ∀ u : U, {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = Emap u v} ⊆
      incidentEdges H (ι u) := by
    rintro u e ⟨v, hv, rfl⟩; exact ⟨hEedge u v hv, hιmem u v hv⟩
  have hinjOn : ∀ u : U, Set.InjOn (Emap u) (J.neighborSet u) := fun u v hv v' hv' heq => by
    by_contra h; exact hEne u v v' hv hv' h heq
  have hle : ∀ u : U, (J.neighborSet u).ncard ≤ (H.neighborSet (ι u)).ncard := fun u => by
    rw [← incidentEdges_ncard (H := H) (ι u)]
    exact Set.ncard_le_ncard_of_injOn (Emap u)
      (fun v hv => ⟨hEedge u v hv, hιmem u v hv⟩) (hinjOn u) (Set.toFinite _)
  have hsigmaEx : ∀ u : U, ∃ p : U, ι₀ p = ι u := fun u => by
    have : ι u ∈ Set.range ι₀ := by rw [← hbranchrange]; exact hιbranch u
    exact this
  choose σ hσ using hsigmaEx
  have hσbij : Function.Bijective σ :=
    (Finite.injective_iff_bijective).mp fun a b hab => hιinj (by rw [← hσ a, ← hσ b, hab])
  have hsum : ∑ u : U, (H.neighborSet (ι u)).ncard = ∑ p : U, (H.neighborSet (ι₀ p)).ncard :=
    Fintype.sum_bijective σ hσbij _ _ fun u => by rw [hσ u]
  have hsumle : ∑ u : U, (J.neighborSet u).ncard = ∑ u : U, (H.neighborSet (ι u)).ncard := by
    refine le_antisymm (Finset.sum_le_sum fun u _ => hle u) ?_
    rw [hsum]
    exact Finset.sum_le_sum fun p _ =>
      ncard_neighborSet_branch_le hι₀ htrack hlen hrev hnew hedges p
  have hdegeq : ∀ u : U, (J.neighborSet u).ncard = (H.neighborSet (ι u)).ncard := fun u =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsumle u (Finset.mem_univ u)
  have hcount : ∀ u : U, (incidentEdges H (ι u)).ncard = (J.neighborSet u).ncard := fun u => by
    rw [incidentEdges_ncard, ← hdegeq u]
  have himg : ∀ u : U, {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = Emap u v}
      = (Emap u) '' (J.neighborSet u) := fun u => by
    ext e; constructor <;> (rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
  refine ⟨hrange, fun u => (Set.eq_of_subset_of_ncard_le (hincl u) ?_ (Set.toFinite _)).symm⟩
  rw [himg u, (hinjOn u).ncard_image, hcount u]

omit [Fintype V] [DecidableEq V] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, let a choice of rungs `R` form `L(H)`,
and let `φ` be an isomorphism from `L(H)` to the subgraph induced on the vertices of the rungs. Then
there are an injective map `ι` from the vertices of `J` onto the branch-vertices of `H`, and edges
`E u v` of `H` for the edges `uv` of `J`, with these properties. The edges of `H` at `ι u` are
exactly the edges `E u v`, and different neighbours `v` give different edges. For every edge `uv`,
the isomorphism `φ` sends `E u v` to the first vertex of `R u v`. -/
theorem exists_rung_end_dictionary_of_iso {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})) :
    ∃ (ι : U → W) (E : U → U → Sym2 W),
      Function.Injective ι ∧
      Set.range ι = branchVertices H ∧
      (∀ u v : U, J.Adj u v → E u v ∈ H.edgeSet) ∧
      (∀ u : U, incidentEdges H (ι u) = {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = E u v}) ∧
      (∀ u v v' : U, J.Adj u v → J.Adj u v' → E u v = E u v' → v = v') ∧
      (∀ u v : U, J.Adj u v → ∀ he : E u v ∈ H.edgeSet, ∀ s t : V,
        IsPathFrom G (R u v) s t → (↑(φ ⟨E u v, he⟩) : V) = s) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  obtain ⟨hR, ⟨hsub, hbip⟩, -⟩ := hForms
  have hdeg : ∀ u : U, 3 ≤ (J.neighborSet u).ncard :=
    fun u => three_le_degree_of_three_connected J hJ u
  have hUne : Nonempty U := (Nat.card_pos_iff.mp (by have := hJ.1; omega)).1
  have hhead : ∀ u v : U, J.Adj u v → ∃ s : V,
      (R u v).head? = some s ∧ s ∈ R u v ∧ s ∈ S u v ∧ s ∈ N u := by
    intro u v huv
    obtain ⟨-, s, t, hp, hsubR, hs, -⟩ := hR u v huv
    have hsR : s ∈ R u v := List.mem_of_mem_head? hp.head?_eq
    exact ⟨s, hp.head?_eq, hsR, hsubR s hsR, (hs s hsR).mpr rfl⟩
  have hVne : Nonempty V := by
    obtain ⟨u⟩ := hUne
    obtain ⟨v, hv⟩ : (J.neighborSet u).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; have := hdeg u; omega
    obtain ⟨s, -, -, -, -⟩ := hhead u v hv
    exact ⟨s⟩
  choose! sfun hsHead hsMem hsStrip hsN using hhead
  have hsK : ∀ u v : U, J.Adj u v →
      sfun u v ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}) := fun u v huv => by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨u, v, huv, hsMem u v huv⟩
  obtain ⟨ι₀, -⟩ := id hsub
  obtain ⟨u₀⟩ := hUne
  set Emap : U → U → Sym2 W :=
    fun u v => if h : J.Adj u v then (↑(φ.symm ⟨sfun u v, hsK u v h⟩) : Sym2 W)
      else s(ι₀ u₀, ι₀ u₀) with hEmapDef
  have hEmap : ∀ (u v : U) (h : J.Adj u v),
      Emap u v = (↑(φ.symm ⟨sfun u v, hsK u v h⟩) : Sym2 W) := fun u v h => by
    rw [hEmapDef]; exact dite_eq_left h
  have hEedge : ∀ u v : U, J.Adj u v → Emap u v ∈ H.edgeSet := fun u v h => by
    rw [hEmap u v h]; exact (φ.symm ⟨sfun u v, hsK u v h⟩).2
  have hEφ : ∀ (u v : U) (h : J.Adj u v) (he : Emap u v ∈ H.edgeSet),
      (↑(φ ⟨Emap u v, he⟩) : V) = sfun u v := fun u v h he => by
    have : (⟨Emap u v, he⟩ : H.edgeSet) = φ.symm ⟨sfun u v, hsK u v h⟩ :=
      Subtype.ext (hEmap u v h)
    rw [this, RelIso.apply_symm_apply]
  obtain ⟨hEne, ι, hιmem⟩ :=
    exists_common_vertex_of_rung_edges hSN hbip hdeg hsStrip hsN hsK hEmap hEedge
  obtain ⟨hιbranch, hιinj⟩ :=
    branch_and_injective_of_rung_map hSN hdeg hsStrip hsK hEmap hEedge hEne hιmem
  obtain ⟨hrange, hincid⟩ :=
    range_and_incidentEdges_of_rung_map hsub hdeg hEedge hEne hιmem hιbranch hιinj
  refine ⟨ι, Emap, hιinj, hrange, hEedge, hincid, fun u v v' huv huv' heq => ?_,
    fun u v huv he s t hst => ?_⟩
  · by_contra hne; exact hEne u v v' huv huv' hne heq
  · rw [hEφ u v huv he]
    exact Option.some_injective _ ((hsHead u v huv).symm.trans hst.head?_eq)

omit [Fintype V] [DecidableEq V] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)`. Then there are an isomorphism `φ` from `L(H)` to the subgraph induced on the vertices of the
rungs, an injective map `ι` from the vertices of `J` onto the branch-vertices of `H`, and edges `E u
v` of `H` for the edges `uv` of `J`, with these properties. The edges of `H` at `ι u` are exactly
the edges `E u v`, and different neighbours `v` give different edges. For every edge `uv`, the
isomorphism `φ` sends `E u v` to the first vertex of `R u v`. -/
theorem exists_iso_rung_end_dictionary {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H) :
    ∃ (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
      (ι : U → W) (E : U → U → Sym2 W),
      Function.Injective ι ∧
      Set.range ι = branchVertices H ∧
      (∀ u v : U, J.Adj u v → E u v ∈ H.edgeSet) ∧
      (∀ u : U, incidentEdges H (ι u) = {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = E u v}) ∧
      (∀ u v v' : U, J.Adj u v → J.Adj u v' → E u v = E u v' → v = v') ∧
      (∀ u v : U, J.Adj u v → ∀ he : E u v ∈ H.edgeSet, ∀ s t : V,
        IsPathFrom G (R u v) s t → (↑(φ ⟨E u v, he⟩) : V) = s) := by
  obtain ⟨-, -, ⟨φ⟩⟩ := id hForms
  obtain ⟨ι, E, h⟩ := exists_rung_end_dictionary_of_iso G J hJ S N hSN H R hForms φ
  exact ⟨φ, ι, E, h⟩

end Main

end PaperLib.PerfectGraph
