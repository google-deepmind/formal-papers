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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.NoLongAntihole.CompletePairPath.NoFarVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Triangles on holes and short antipaths

Let `G` be in `F₁₁` with no balanced skew partition. This file shows two facts. First, if a vertex
`z` off a hole `C` is adjacent to two adjacent vertices `a, b` of `C`, then `C` has length four and
`z` has a third neighbour on `C`. Second, `G` has no antipath of length four. For the first fact,
the result on vertices complete to a pair is applied to the path formed by `C` without `a` and `b`,
with the sets `{a}` and `{b}`. For the second, an antipath `r₀-r₁-r₂-r₃-r₄` gives the hole
`r₃-r₁-r₄-r₀` of length four. The vertex `r₂` is adjacent to `r₀` and `r₄` but to no other vertex of
this hole, against the first fact.

## Main results

* `hole_triangle_and_no_antipath_of_length_four`: the two facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 24.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Small helpers -/

private theorem anticonnected_singleton {G : SimpleGraph V} (x : V) :
    AnticonnectedSet G ({x} : Set V) := by
  intro a b
  have h : a = b := Subtype.ext (a.property.trans b.property.symm)
  rw [h]

/-- The first `m` vertices of a hole form an induced path, as long as at least one vertex of the
hole is left out (so that the wrap-around edge is not among them). -/
private theorem hole_take_isPathList' {G : SimpleGraph V} {c : List V} (hc : IsHoleList G c)
    {m : ℕ} (hm2 : 2 ≤ m) (hm : m + 1 ≤ c.length) : IsPathList G (c.take m) := by
  obtain ⟨hlen4, hnd, hadj⟩ := hc
  refine ⟨?_, List.Nodup.sublist (List.take_sublist m c) hnd, ?_⟩
  · intro h
    have h0 : (c.take m).length = 0 := by rw [h]; rfl
    rw [List.length_take] at h0
    omega
  · intro i j hi hj
    have hilt : i < min m c.length := by rw [← List.length_take]; exact hi
    have hjlt : j < min m c.length := by rw [← List.length_take]; exact hj
    have hi' : i < c.length := by omega
    have hj' : j < c.length := by omega
    rw [List.getElem_take, List.getElem_take, hadj i j hi' hj']
    have e1 : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have e2 : (j + 1) % c.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    omega

/-- Three named vertices at positions `0, 1, 2` of a list form a prefix of it. -/
private theorem prefix_three' {l : List V} {x y z : V} (h : 3 ≤ l.length)
    (h0 : l[0]'(by omega) = x) (h1 : l[1]'(by omega) = y) (h2 : l[2]'(by omega) = z) :
    [x, y, z] <+: l := by
  subst h0
  subst h1
  subst h2
  match l, h with
  | (a :: b :: c :: t), _ => exact ⟨t, by simp⟩

variable {V : Type*}
/-- The end of the proof of `length_eq_four_of_adj_last_two`. Here `u, v` are the last two
vertices of a hole, and `z` is adjacent to `u`, to `v` and to the first or third-to-last vertex.
Since `G` is in `F₁₁`, the hole has length four, and the vertex seen by `z` is the required third
vertex. -/
private theorem length_eq_four_of_adj_end {G : SimpleGraph V} (hG : InF11 G) {cyc : List V}
    (hc : IsHoleList G cyc) (hM : 4 ≤ cyc.length) {z u v : V}
    (hu' : (cyc[cyc.length - 2]'(by omega)) = u) (hv' : (cyc[cyc.length - 1]'(by omega)) = v)
    (hzu : G.Adj z u) (hzv : G.Adj z v)
    (hzend : G.Adj z (cyc[0]'(by omega)) ∨ G.Adj z (cyc[cyc.length - 3]'(by omega))) :
    cyc.length = 4 ∧ ∃ w ∈ cyc, w ≠ u ∧ w ≠ v ∧ G.Adj z w := by
  have hberge : IsBerge G := hG.isBerge
  have hnd : cyc.Nodup := hc.nodup
  set M := cyc.length with hMdef
  have hp₁mem : (cyc[0]'(by omega)) ∈ cyc := List.getElem_mem _
  have hpₙmem : (cyc[M - 3]'(by omega)) ∈ cyc := List.getElem_mem _
  have hp₁ne : (cyc[0]'(by omega)) ≠ u ∧ (cyc[0]'(by omega)) ≠ v := by
    constructor
    · rw [← hu']; intro h; have := hnd.getElem_inj_iff.mp h; omega
    · rw [← hv']; intro h; have := hnd.getElem_inj_iff.mp h; omega
  have hpₙne : (cyc[M - 3]'(by omega)) ≠ u ∧ (cyc[M - 3]'(by omega)) ≠ v := by
    constructor
    · rw [← hu']; intro h; have := hnd.getElem_inj_iff.mp h; omega
    · rw [← hv']; intro h; have := hnd.getElem_inj_iff.mp h; omega
  refine ⟨?_, ?_⟩
  · -- `G` is in `F₁₁`, so `C` has length four
    by_contra hM4
    have hHL : cyc.length = M := rfl
    have hM6 : 6 ≤ M := by
      have heven : Even cyc.length := hberge.even_of_isHoleList hc
      rw [hHL] at heven
      obtain ⟨k, hk⟩ := heven
      omega
    have hgc : ∀ (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length), i = j →
        (cyc[i]'hi) = (cyc[j]'hj) := by
      intro i j hi hj h
      subst h
      rfl
    have hF10 := hG.1.2.1
    rcases hzend with hz1 | hz2
    · refine hG.inF10.not_exists_adj_consecutive (isHoleList_rotate hc (M - 2)) ?_
        ⟨z, u, v, (cyc[0]'(by omega)), ⟨0, ?_⟩, hzu, hzv, hz1⟩
      · rw [List.length_rotate, hHL]; omega
      · rw [List.rotate_zero]
        refine prefix_three' (by rw [List.length_rotate]; omega) ?_ ?_ ?_
        · simp only [List.getElem_rotate]
          exact (hgc _ _ _ _ (by
            rw [Nat.mod_eq_of_lt (show 0 + (M - 2) < cyc.length by omega)]; omega)).trans hu'
        · simp only [List.getElem_rotate]
          exact (hgc _ _ _ _ (by
            rw [Nat.mod_eq_of_lt (show 1 + (M - 2) < cyc.length by omega)]; omega)).trans hv'
        · simp only [List.getElem_rotate]
          exact hgc _ _ _ _ (by
            rw [show 2 + (M - 2) = cyc.length by omega, Nat.mod_self])
    · refine hG.inF10.not_exists_adj_consecutive (isHoleList_rotate hc (M - 3)) ?_
        ⟨z, (cyc[M - 3]'(by omega)), u, v, ⟨0, ?_⟩, hz2, hzu, hzv⟩
      · rw [List.length_rotate, hHL]; omega
      · rw [List.rotate_zero]
        refine prefix_three' (by rw [List.length_rotate]; omega) ?_ ?_ ?_
        · simp only [List.getElem_rotate]
          exact hgc _ _ _ _ (by
            rw [Nat.mod_eq_of_lt (show 0 + (M - 3) < cyc.length by omega)]; omega)
        · simp only [List.getElem_rotate]
          exact (hgc _ _ _ _ (by
            rw [Nat.mod_eq_of_lt (show 1 + (M - 3) < cyc.length by omega)]; omega)).trans hu'
        · simp only [List.getElem_rotate]
          exact (hgc _ _ _ _ (by
            rw [Nat.mod_eq_of_lt (show 2 + (M - 3) < cyc.length by omega)]; omega)).trans hv'
  · rcases hzend with hz1 | hz2
    · exact ⟨_, hp₁mem, hp₁ne.1, hp₁ne.2, hz1⟩
    · exact ⟨_, hpₙmem, hpₙne.1, hpₙne.2, hz2⟩

/-- On the path `cyc.take (cyc.length - 2)` obtained by deleting the last two vertices `u, v` of a
hole `cyc`, `cyc[0]` is the unique `{v}`-complete vertex and `cyc[cyc.length - 3]` is the unique
`{u}`-complete vertex. -/
private lemma hole_take_unique_end_nbrs {G : SimpleGraph V} {cyc : List V} (hc : IsHoleList G cyc)
    {u v : V} (hM : 4 ≤ cyc.length)
    (hu' : (cyc[cyc.length - 2]'(by omega)) = u) (hv' : (cyc[cyc.length - 1]'(by omega)) = v) :
    (∀ w ∈ cyc.take (cyc.length - 2), VertexComplete G w {v} ↔ w = cyc[0]'(by omega)) ∧
    (∀ w ∈ cyc.take (cyc.length - 2),
      VertexComplete G w {u} ↔ w = cyc[cyc.length - 3]'(by omega)) := by
  set M := cyc.length
  have hnd : cyc.Nodup := hc.nodup
  have hplen : (cyc.take (M - 2)).length = M - 2 := by rw [List.length_take]; omega
  have hpmem : ∀ w ∈ cyc.take (M - 2), ∃ (t : ℕ) (ht : t < cyc.length),
      t < M - 2 ∧ (cyc[t]'ht) = w := fun w hw => by
    obtain ⟨t, htp, htw⟩ := List.getElem_of_mem hw
    exact ⟨t, by omega, hplen ▸ htp, by rw [← List.getElem_take (i := t)]; exact htw⟩
  have hgc : ∀ (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length), i = j →
      (cyc[i]'hi) = (cyc[j]'hj) := fun _ _ _ _ h => by subst h; rfl
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨t, htlt, htm, htw⟩ := hpmem w hw
    constructor
    · intro hcomp
      have hadjwv : G.Adj (cyc[t]'htlt) (cyc[M - 1]'(by omega)) := by
        rw [htw, hv']; exact hcomp v rfl
      rw [hc.adj_iff (i := t) (j := M - 1) htlt (by omega), Nat.mod_eq_of_lt (by omega),
        (by omega : M - 1 + 1 = M), Nat.mod_self] at hadjwv
      rw [← htw]; exact hgc t 0 htlt (by omega) (by omega)
    · intro he x hx
      have ht0 : t = 0 := hnd.getElem_inj_iff.mp (htw.trans he)
      rw [show x = v from hx, ← htw, hgc t 0 htlt (by omega) ht0, ← hv']
      refine (hc.adj_iff (i := 0) (j := M - 1) (by omega) (by omega)).mpr (Or.inr ?_)
      rw [show M - 1 + 1 = M by omega, Nat.mod_self]
  · obtain ⟨t, htlt, htm, htw⟩ := hpmem w hw
    constructor
    · intro hcomp
      have hadjwu : G.Adj (cyc[t]'htlt) (cyc[M - 2]'(by omega)) := by
        rw [htw, hu']; exact hcomp u rfl
      rw [hc.adj_iff (i := t) (j := M - 2) htlt (by omega), Nat.mod_eq_of_lt (by omega),
        (by omega : M - 2 + 1 = M - 1), Nat.mod_eq_of_lt (by omega)] at hadjwu
      rw [← htw]; exact hgc t (M - 3) htlt (by omega) (by omega)
    · intro he x hx
      have ht0 : t = M - 3 := hnd.getElem_inj_iff.mp (htw.trans he)
      rw [show x = u from hx, ← htw, hgc t (M - 3) htlt (by omega) ht0, ← hu']
      refine (hc.adj_iff (i := M - 3) (j := M - 2) (by omega) (by omega)).mpr (Or.inl ?_)
      rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- The main claim of statement 24.6 of Chudnovsky, Robertson, Seymour and Thomas (2006), for a
hole whose last two vertices `u, v` are the two adjacent neighbours of `z`. Let `p₁-⋯-pₙ` be the
rest of the hole. In it, `p₁` is the only neighbour of `v` and `pₙ` is the only neighbour of `u`.
If `z` missed both `p₁` and `pₙ`, then `z` would be complete to `{u, v}` and miss both ends of
the path, which `not_exists_complete_vertex_missing_path_ends` rules out. So `z` sees `p₁` or
`pₙ`, and `length_eq_four_of_adj_end` finishes the proof. -/
private theorem length_eq_four_of_adj_last_two [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) (cyc : List V) (hc : IsHoleList G cyc) (z u v : V)
    (hzc : z ∉ cyc) (hu : ∀ h : cyc.length - 2 < cyc.length, (cyc[cyc.length - 2]'h) = u)
    (hv : ∀ h : cyc.length - 1 < cyc.length, (cyc[cyc.length - 1]'h) = v)
    (hzu : G.Adj z u) (hzv : G.Adj z v) :
    cyc.length = 4 ∧ ∃ w ∈ cyc, w ≠ u ∧ w ≠ v ∧ G.Adj z w := by
  have hM : 4 ≤ cyc.length := hc.four_le_length
  have hnd : cyc.Nodup := hc.nodup
  set M := cyc.length
  have hu' : (cyc[M - 2]'(by omega)) = u := hu (by omega)
  have hv' : (cyc[M - 1]'(by omega)) = v := hv (by omega)
  have hppath : IsPathList G (cyc.take (M - 2)) := hole_take_isPathList' hc (by omega) (by omega)
  have hplen : (cyc.take (M - 2)).length = M - 2 := by rw [List.length_take]; omega
  have hpmem : ∀ w ∈ cyc.take (M - 2), ∃ (t : ℕ) (ht : t < cyc.length),
      t < M - 2 ∧ (cyc[t]'ht) = w := fun w hw => by
    obtain ⟨t, htp, htw⟩ := List.getElem_of_mem hw
    exact ⟨t, by omega, hplen ▸ htp, by rw [← List.getElem_take (i := t)]; exact htw⟩
  have hphead : (cyc.take (M - 2)).head? = some (cyc[0]'(by omega)) := by
    rw [List.head?_take, ite_eq_right (by omega), List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
  have hplast : (cyc.take (M - 2)).getLast? = some (cyc[M - 3]'(by omega)) := by
    rw [List.getLast?_take, ite_eq_right (by omega), show M - 2 - 1 = M - 3 by omega,
      List.getElem?_eq_getElem (by omega), Option.some_or]
  have hne_uv : u ≠ v := fun h => by
    rw [← hu', ← hv'] at h; have := hnd.getElem_inj_iff.mp h; omega
  have hpne : ∀ w ∈ cyc.take (M - 2), w ≠ u ∧ w ≠ v := fun w hw => by
    obtain ⟨t, htlt, htm, htw⟩ := hpmem w hw
    exact ⟨fun h => by rw [← htw, ← hu'] at h; have := hnd.getElem_inj_iff.mp h; omega,
      fun h => by rw [← htw, ← hv'] at h; have := hnd.getElem_inj_iff.mp h; omega⟩
  obtain ⟨hvuniq, huuniq⟩ := hole_take_unique_end_nbrs hc hM hu' hv'
  have hzend : G.Adj z (cyc[0]'(by omega)) ∨ G.Adj z (cyc[M - 3]'(by omega)) := by
    by_contra hcon; push Not at hcon
    refine not_exists_complete_vertex_missing_path_ends G hG hbsp ({v} : Set V) ({u} : Set V)
      (Set.disjoint_singleton.mpr (Ne.symm hne_uv)) (anticonnected_singleton v)
      (anticonnected_singleton u)
      (fun x hx y hy => by
        rw [show x = v from hx, show y = u from hy, ← hu', ← hv']
        exact (hc.adj_iff (i := M - 1) (j := M - 2) (by omega) (by omega)).mpr
          (Or.inr (by rw [Nat.mod_eq_of_lt (by omega)]; omega)))
      (cyc.take (M - 2)) (cyc[0]'(by omega)) (cyc[M - 3]'(by omega)) hppath
      (fun w hw hmem => hmem.elim (hpne w hw).2 (hpne w hw).1) (by omega) hphead hplast
      hvuniq huuniq ⟨z, ?_, ?_, fun h => hzc (List.take_subset _ _ h), ?_, hcon.1, hcon.2⟩
    · exact fun h => hzc (by rw [show z = v from h, ← hv']; exact List.getElem_mem _)
    · exact fun h => hzc (by rw [show z = u from h, ← hu']; exact List.getElem_mem _)
    · exact fun x hx => hx.elim (fun h => by rw [show x = v from h]; exact hzv)
        (fun h => by rw [show x = u from h]; exact hzu)
  exact length_eq_four_of_adj_end hG hc hM hu' hv' hzu hzv hzend

/-- The first part of statement 24.6 of Chudnovsky, Robertson, Seymour and Thomas (2006). If a
vertex `z` off a hole `C` is adjacent to two adjacent vertices `a, b` of `C`, then `C` has length
four and `z` is adjacent to a third vertex of `C`. The proof rotates `C` so that `a` and `b` are its
last two vertices and applies `length_eq_four_of_adj_last_two`. -/
private theorem length_eq_four_of_adj_adj [Finite V] {G : SimpleGraph V} (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {C : List V} (hC : IsHoleList G C) {z a b : V}
    (hzC : z ∉ C) (haC : a ∈ C) (hbC : b ∈ C) (hza : G.Adj z a) (hzb : G.Adj z b)
    (hab : G.Adj a b) : C.length = 4 ∧ ∃ c ∈ C, c ≠ a ∧ c ≠ b ∧ G.Adj z c := by
  have hM : 4 ≤ C.length := hC.four_le_length
  have hgc : ∀ (s t : ℕ) (hs : s < C.length) (ht : t < C.length), s = t →
      (C[s]'hs) = (C[t]'ht) := by
    intro s t hs ht h
    subst h
    rfl
  -- the rotation step, for a pair given by an index and its cyclic successor
  have rot : ∀ (u v : V) (i : ℕ) (hi : i < C.length),
      (C[i]'hi) = u →
      (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) = v →
      G.Adj z u → G.Adj z v →
      C.length = 4 ∧ ∃ w ∈ C, w ≠ u ∧ w ≠ v ∧ G.Adj z w := by
    intro u v i hi hiu hiv hzu hzv
    have hres := length_eq_four_of_adj_last_two hG hbsp (C.rotate (i + 2))
      (isHoleList_rotate hC (i + 2)) z u v
      (fun h => hzC (List.mem_rotate.mp h))
      (by
        intro h
        simp only [List.getElem_rotate, List.length_rotate]
        exact (hgc _ _ _ _ (by
          rw [show C.length - 2 + (i + 2) = C.length + i by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hi])).trans hiu)
      (by
        intro h
        simp only [List.getElem_rotate, List.length_rotate]
        exact (hgc _ _ _ _ (by
          rw [show C.length - 1 + (i + 2) = C.length + (i + 1) by omega,
            Nat.add_mod_left])).trans hiv)
      hzu hzv
    obtain ⟨hlen4, w, hwmem, hwu, hwv, hwadj⟩ := hres
    refine ⟨?_, w, List.mem_rotate.mp hwmem, hwu, hwv, hwadj⟩
    rw [← List.length_rotate C (i + 2)]
    exact hlen4
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem haC
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hbC
  have hcase : (j = (i + 1) % C.length ∨ i = (j + 1) % C.length) := by
    rw [← hC.2.2 i j hi hj, hia, hjb]
    exact hab
  rcases hcase with h | h
  · exact rot a b i hi hia ((hgc _ _ _ _ h.symm).trans hjb) hza hzb
  · obtain ⟨hlen4, w, hwmem, hwb, hwa, hwadj⟩ :=
      rot b a j hj hjb ((hgc _ _ _ _ h.symm).trans hia) hzb hza
    exact ⟨hlen4, w, hwmem, hwa, hwb, hwadj⟩

/-- Let `G` be in `F₁₁` with no balanced skew partition. If a vertex `z` off a hole `C` is adjacent
to two adjacent vertices `a, b` of `C`, then `C` has length four and `z` is adjacent to a third
vertex of `C`. Moreover, `G` has no antipath of length four. This is statement 24.6 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem hole_triangle_and_no_antipath_of_length_four [Finite V] (G : SimpleGraph V) (hG : InF11 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    (∀ C : List V, IsHoleList G C →
        ∀ z a b : V, z ∉ C → a ∈ C → b ∈ C →
          G.Adj z a → G.Adj z b → G.Adj a b →
            C.length = 4 ∧ ∃ c ∈ C, c ≠ a ∧ c ≠ b ∧ G.Adj z c) ∧
    (¬ ∃ q : List V, IsAntipathList G q ∧ pathLength q = 4) := by
  have part1 : ∀ C : List V, IsHoleList G C →
      ∀ z a b : V, z ∉ C → a ∈ C → b ∈ C →
        G.Adj z a → G.Adj z b → G.Adj a b →
          C.length = 4 ∧ ∃ c ∈ C, c ≠ a ∧ c ≠ b ∧ G.Adj z c :=
    fun _ hC _ _ _ hzC haC hbC hza hzb hab =>
      length_eq_four_of_adj_adj hG hbsp hC hzC haC hbC hza hzb hab
  refine ⟨part1, ?_⟩
  -- second conclusion: `G` has no antipath of length four
  rintro ⟨q, hq, hqlen⟩
  have hq5 : q.length = 5 := by
    have h1 := pathLength.eq_1 q
    have h2 : 0 < q.length := path_length_pos (hq : IsPathList Gᶜ q)
    omega
  obtain ⟨r0, r1, r2, r3, r4, hqe⟩ := length_eq_five hq5
  subst hqe
  have hnd5 : ([r0, r1, r2, r3, r4] : List V).Nodup := hq.2.1
  -- the four non-edges of `G`: the consecutive pairs of the antipath
  have n01 : ¬ G.Adj r0 r1 := ((hq.2.2 0 1 (by simp) (by simp)).mpr (Or.inl rfl)).2
  have n12 : ¬ G.Adj r1 r2 := ((hq.2.2 1 2 (by simp) (by simp)).mpr (Or.inl rfl)).2
  have n23 : ¬ G.Adj r2 r3 := ((hq.2.2 2 3 (by simp) (by simp)).mpr (Or.inl rfl)).2
  have n34 : ¬ G.Adj r3 r4 := ((hq.2.2 3 4 (by simp) (by simp)).mpr (Or.inl rfl)).2
  -- the six edges of `G`: the non-consecutive pairs
  have d02 : r0 ≠ r2 := by rintro rfl; simp at hnd5
  have d03 : r0 ≠ r3 := by rintro rfl; simp at hnd5
  have d04 : r0 ≠ r4 := by rintro rfl; simp at hnd5
  have d13 : r1 ≠ r3 := by rintro rfl; simp at hnd5
  have d14 : r1 ≠ r4 := by rintro rfl; simp at hnd5
  have d24 : r2 ≠ r4 := by rintro rfl; simp at hnd5
  have d01 : r0 ≠ r1 := by rintro rfl; simp at hnd5
  have d12 : r1 ≠ r2 := by rintro rfl; simp at hnd5
  have d23 : r2 ≠ r3 := by rintro rfl; simp at hnd5
  have d34 : r3 ≠ r4 := by rintro rfl; simp at hnd5
  have e02 : G.Adj r0 r2 := by
    by_contra h
    have hc : Gᶜ.Adj r0 r2 := ⟨d02, h⟩
    have := (hq.2.2 0 2 (by simp) (by simp)).mp hc
    omega
  have e03 : G.Adj r0 r3 := by
    by_contra h
    have hc : Gᶜ.Adj r0 r3 := ⟨d03, h⟩
    have := (hq.2.2 0 3 (by simp) (by simp)).mp hc
    omega
  have e04 : G.Adj r0 r4 := by
    by_contra h
    have hc : Gᶜ.Adj r0 r4 := ⟨d04, h⟩
    have := (hq.2.2 0 4 (by simp) (by simp)).mp hc
    omega
  have e13 : G.Adj r1 r3 := by
    by_contra h
    have hc : Gᶜ.Adj r1 r3 := ⟨d13, h⟩
    have := (hq.2.2 1 3 (by simp) (by simp)).mp hc
    omega
  have e14 : G.Adj r1 r4 := by
    by_contra h
    have hc : Gᶜ.Adj r1 r4 := ⟨d14, h⟩
    have := (hq.2.2 1 4 (by simp) (by simp)).mp hc
    omega
  have e24 : G.Adj r2 r4 := by
    by_contra h
    have hc : Gᶜ.Adj r2 r4 := ⟨d24, h⟩
    have := (hq.2.2 2 4 (by simp) (by simp)).mp hc
    omega
  -- `r₃-r₁-r₄-r₀-r₃` is a hole of `G` of length 4
  have hpath : IsPathFrom G [r4, r0] r4 r0 :=
    ⟨isPathList_pair e04.symm, by simp, by simp⟩
  have hhole : IsHoleList G [r3, r1, r4, r0] := by
    refine isHoleList_of_path_add_two_vertices hpath (by simp [pathLength])
      e14 e03.symm e13 (by simp [d14, Ne.symm d01]) (by simp [d34, Ne.symm d03])
      (fun h => n01 h.symm) n34 ?_ ?_
    · intro x hx
      simp [interior] at hx
    · intro x hx
      simp [interior] at hx
  have hr2 : r2 ∉ ([r3, r1, r4, r0] : List V) := by
    simp [d23, Ne.symm d12, d24, Ne.symm d02]
  obtain ⟨-, w, hwmem, hw4, hw0, hwadj⟩ :=
    part1 [r3, r1, r4, r0] hhole r2 r4 r0 hr2 (by simp) (by simp) e24 e02.symm e04.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwmem
  rcases hwmem with h | h | h | h
  · exact n23 (by rw [← h]; exact hwadj)
  · exact n12 (by rw [← h]; exact hwadj.symm)
  · exact hw4 h
  · exact hw0 h

end PaperLib.PerfectGraph
