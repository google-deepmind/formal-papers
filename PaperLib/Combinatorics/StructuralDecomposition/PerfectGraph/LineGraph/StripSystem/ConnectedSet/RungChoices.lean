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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.SymmetricRungChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Choosing rungs through given vertices

This file collects small tools used throughout the proof of the attachment theorem for strip
systems. A rung chosen for each ordered pair of adjacent vertices can be turned into a symmetric
choice, where the rung for `vu` is the reverse of the rung for `uv`. For any set `D`, some symmetric
choice of rungs meets `D` on every edge whose strip meets `D`. In a 3-connected graph, the two ends
of an edge have further neighbours that give two edges with four distinct ends. If a set `X` that is
not local lies in the strips at a vertex `v`, then it has a vertex `x` in some `S u v` outside `N v`
and a vertex `x'` in another strip `S u' v`, and `{x, x'}` is not local. Finally, if a vertex `w₀`
is an end of every edge whose strip meets `X`, then `X` lies in the strips at `w₀`.

## Main results

* `exists_symmetric_rung_family_of_choice`: making a choice symmetric
* `exists_rung_family_meeting`: a choice meeting a given set
* `exists_nonlocal_pair_at_vertex`: a nonlocal pair at one vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ## Private helper -/

/-- A set of size ≥ 3 has a member outside any prescribed pair. -/
private theorem exists_mem_ne_pair {α : Type*} {s : Set α} (hs : 3 ≤ s.ncard) (y z : α) :
    ∃ x ∈ s, x ≠ y ∧ x ≠ z := by
  by_contra h
  push Not at h
  have hsub : s ⊆ ({y, z} : Set α) := by
    intro x hx
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (h x hx hxy)
  have h1 : s.ncard ≤ ({y, z} : Set α).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({y, z} : Set α).ncard ≤ 2 := by
    have := Set.ncard_insert_le y ({z} : Set α)
    simpa using this
  omega

section

variable {V U : Type*} [Fintype U] {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V}

omit [Fintype U] in
/-- Let `ab` be an edge of a 3-connected graph `J`. Then there are neighbours `w` of `a` and `w'` of
`b` such that `a, w, b, w'` are distinct, so the edges `aw` and `bw'` have no common end. -/
theorem exists_disjoint_edges_at_ends [Finite U] (hJ : IsKConnected J 3) {a b : U}
    (hab : J.Adj a b) : ∃ w w' : U, J.Adj a w ∧ J.Adj b w' ∧ [a, w, b, w'].Nodup := by
  have := Fintype.ofFinite U
  have hdb : 3 ≤ (J.neighborSet b).ncard :=
    three_le_degree_of_three_connected J hJ b
  have hda : 3 ≤ (J.neighborSet a).ncard :=
    three_le_degree_of_three_connected J hJ a
  obtain ⟨w', hw', hw'a, -⟩ := exists_mem_ne_pair hdb a a
  obtain ⟨w, hw, hwb, hww'⟩ := exists_mem_ne_pair hda b w'
  refine ⟨w, w', hw, hw', ?_⟩
  have hab' : a ≠ b := hab.ne
  have haw : a ≠ w := (SimpleGraph.mem_neighborSet .. |>.mp hw).ne
  have haw' : a ≠ w' := fun h => hw'a h.symm
  have hbw' : b ≠ w' := (SimpleGraph.mem_neighborSet .. |>.mp hw').ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, and_true, not_or]
  tauto

omit [Fintype U] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected on a finite type, and let `C a b` be an
`ab`-rung for every ordered pair of adjacent vertices. Then there is a symmetric choice of rungs
`R`, where `R b a` is the reverse of `R a b`, such that each `R a b` is `C a b` or the reverse of `C
b a`. -/
theorem exists_symmetric_rung_family_of_choice [Finite U] (hSN : IsJStripSystem G J S N)
    (C : U → U → List V) (hC : ∀ a b : U, J.Adj a b → IsUVRung G J S N a b (C a b)) :
    ∃ R : U → U → List V,
      (∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b)) ∧
      (∀ a b : U, J.Adj a b → R b a = (R a b).reverse) ∧
      (∀ a b : U, J.Adj a b → R a b = C a b ∨ R a b = (C b a).reverse) := by
  have := Fintype.ofFinite U
  classical
  set f : U → Fin (Fintype.card U) := fun a => (Fintype.equivFin U) a with hf
  have hfinj : Function.Injective f := (Fintype.equivFin U).injective
  refine ⟨fun a b => if f a ≤ f b then C a b else (C b a).reverse, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases h : f a ≤ f b
    · simpa [h] using hC a b hab
    · simp only [h, ite_false]
      exact isUVRung_reverse hSN (hC b a hab.symm)
  · intro a b hab
    have hne : f a ≠ f b := fun h => hab.ne (hfinj h)
    by_cases h : f a ≤ f b
    · have h' : ¬ f b ≤ f a := by
        intro hc; exact hne (le_antisymm h hc)
      simp [h, h']
    · have h' : f b ≤ f a := le_of_not_ge h
      simp [h, h']
  · intro a b _
    by_cases h : f a ≤ f b
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])

omit [Fintype U] in
/-- Let `(S, N)` be a `J`-strip system, and let `D` be a set of vertices. Then there is a symmetric
choice of rungs `R` such that on every edge `ab` whose strip meets `D`, the rung `R a b` meets `D`.
-/
theorem exists_rung_family_meeting [Finite U] (hSN : IsJStripSystem G J S N) (D : Set V) :
    ∃ R : U → U → List V,
      (∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b)) ∧
      (∀ a b : U, J.Adj a b → R b a = (R a b).reverse) ∧
      (∀ a b : U, J.Adj a b → (D ∩ S a b).Nonempty → ∃ z ∈ D, z ∈ R a b) := by
  have := Fintype.ofFinite U
  classical
  have hCex : ∀ a b : U, ∃ L : List V, (J.Adj a b → IsUVRung G J S N a b L) ∧
      (J.Adj a b → (D ∩ S a b).Nonempty → ∃ z ∈ D, z ∈ L) := by
    intro a b
    by_cases hab : J.Adj a b
    · by_cases hD : (D ∩ S a b).Nonempty
      · obtain ⟨z, hzD, hzS⟩ := hD
        obtain ⟨L, hL, hzL⟩ := exists_uvRung_of_mem_strip hSN hab hzS
        exact ⟨L, fun _ => hL, fun _ _ => ⟨z, hzD, hzL⟩⟩
      · obtain ⟨L, hL⟩ := exists_uvRung hSN hab
        exact ⟨L, fun _ => hL, fun _ h => absurd h hD⟩
    · exact ⟨[], fun h => absurd h hab, fun h => absurd h hab⟩
  choose C hC1 hC2 using hCex
  obtain ⟨R, hR1, hR2, hR3⟩ :=
    exists_symmetric_rung_family_of_choice hSN C (fun a b hab => hC1 a b hab)
  refine ⟨R, hR1, hR2, ?_⟩
  intro a b hab hD
  rcases hR3 a b hab with h | h
  · rw [h]; exact hC2 a b hab hD
  · rw [h]
    have hD' : (D ∩ S b a).Nonempty := by
      rwa [strip_symm hSN hab.symm]
    obtain ⟨z, hzD, hzL⟩ := hC2 b a hab.symm hD'
    exact ⟨z, hzD, by simpa using hzL⟩

omit [Fintype U] in
/-- Let `(S, N)` be a `J`-strip system, and let `X` be a set that is not local and lies in the union
of the strips at `v`. Then there are neighbours `u ≠ u'` of `v` and vertices `x` and `x'` of `X`
such that `x` lies in `S u v` but not in `N v`, `x'` lies in `S u' v` but not in `S u v`, and `{x,
x'}` is not local. -/
theorem exists_nonlocal_pair_at_vertex (hSN : IsJStripSystem G J S N)
    (X : Set V) (hXnotlocal : ¬ LocalForStripSystem J S N X)
    (v : U) (hXv : X ⊆ ⋃ (u : U) (_ : J.Adj u v), S u v) :
    ∃ (u u' : U) (x x' : V), J.Adj u v ∧ J.Adj u' v ∧ u ≠ u' ∧
      x ∈ X ∧ x ∈ S u v ∧ x ∉ N v ∧
      x' ∈ X ∧ x' ∈ S u' v ∧ x' ∉ S u v ∧
      ¬ LocalForStripSystem J S N ({x, x'} : Set V) := by
  classical
  -- `X ⊄ N_v`, since `X` is not local.
  have hXNv : ¬ X ⊆ N v := fun h => hXnotlocal (Or.inl ⟨v, h⟩)
  obtain ⟨x, hxX, hxNv⟩ := Set.not_subset.mp hXNv
  obtain ⟨u, huv, hxS⟩ : ∃ u : U, J.Adj u v ∧ x ∈ S u v := by
    have := hXv hxX
    simp only [Set.mem_iUnion] at this
    obtain ⟨u, huv, hx⟩ := this
    exact ⟨u, huv, hx⟩
  -- `X ⊄ S_uv`, since `X` is not local.
  have hXS : ¬ X ⊆ S u v := fun h => hXnotlocal (Or.inr ⟨u, v, huv, h⟩)
  obtain ⟨x', hx'X, hx'S⟩ := Set.not_subset.mp hXS
  obtain ⟨u', hu'v, hx'S'⟩ : ∃ u' : U, J.Adj u' v ∧ x' ∈ S u' v := by
    have := hXv hx'X
    simp only [Set.mem_iUnion] at this
    obtain ⟨u', hu'v, hx'⟩ := this
    exact ⟨u', hu'v, hx'⟩
  have huu' : u ≠ u' := by
    intro h; exact hx'S (h ▸ hx'S')
  refine ⟨u, u', x, x', huv, hu'v, huu', hxX, hxS, hxNv, hx'X, hx'S', hx'S, ?_⟩
  rintro (⟨w, hw⟩ | ⟨a, b, hab, hsub⟩)
  · -- `x ∈ N_w` forces `w = u` (it cannot be `v`), while `x' ∈ N_w` forces `w ∈ {v, u'}`.
    have hxw : x ∈ N w := hw (by simp)
    have hx'w : x' ∈ N w := hw (by simp)
    have hwu : w = u := by
      by_contra hc
      have hwv : w ≠ v := by rintro rfl; exact hxNv hxw
      have h0 : x ∈ S u v ∩ N w := ⟨hxS, hxw⟩
      rw [strip_inter_N_eq_empty hSN huv hc hwv] at h0
      exact h0
    subst hwu
    have hwu'v : w = u' ∨ w = v := by
      by_contra hc
      push Not at hc
      have h0 : x' ∈ S u' v ∩ N w := ⟨hx'S', hx'w⟩
      rw [strip_inter_N_eq_empty hSN hu'v hc.1 hc.2] at h0
      exact h0
    rcases hwu'v with h | h
    · exact huu' h
    · exact huv.ne h
  · -- both would lie in one strip, but they lie in the distinct strips `S_uv`, `S_{u'v}`.
    have h1 : s(a, b) = s(u, v) :=
      edge_eq_of_mem_strips hSN hab huv (hsub (by simp)) hxS
    have h2 : s(a, b) = s(u', v) :=
      edge_eq_of_mem_strips hSN hab hu'v (hsub (by simp)) hx'S'
    have h3 : s(u, v) = s(u', v) := h1.symm.trans h2
    rcases Sym2.eq_iff.mp h3 with ⟨h4, -⟩ | ⟨h4, h5⟩
    · exact huu' h4
    · exact huv.ne h4

omit [Fintype U] in
/-- Let `(S, N)` be a `J`-strip system, and let `X` lie in its vertex set. If `w₀` is an end of
every edge whose strip meets `X`, then `X` lies in the union of the strips at `w₀`. -/
theorem subset_iUnion_of_common_end (hSN : IsJStripSystem G J S N)
    (X : Set V) (hXV : X ⊆ stripSystemVertices J S) (w₀ : U)
    (hK : ∀ u v : U, J.Adj u v → (X ∩ S u v).Nonempty → w₀ = u ∨ w₀ = v) :
    X ⊆ ⋃ (u : U) (_ : J.Adj u w₀), S u w₀ := by
  intro x hx
  obtain ⟨u, v, huv, hxS⟩ : ∃ u v : U, J.Adj u v ∧ x ∈ S u v := by
    have := hXV hx
    simp only [stripSystemVertices, Set.mem_iUnion] at this
    obtain ⟨u, v, huv, hxS⟩ := this
    exact ⟨u, v, huv, hxS⟩
  have hne : (X ∩ S u v).Nonempty := ⟨x, hx, hxS⟩
  simp only [Set.mem_iUnion]
  rcases hK u v huv hne with rfl | rfl
  · exact ⟨v, huv.symm, (strip_symm hSN huv) ▸ hxS⟩
  · exact ⟨u, huv, hxS⟩

end

end PaperLib.PerfectGraph
