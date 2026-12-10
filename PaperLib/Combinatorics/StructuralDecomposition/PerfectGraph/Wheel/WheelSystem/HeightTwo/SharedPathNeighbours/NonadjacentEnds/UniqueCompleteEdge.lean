/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar
import Aesop.Frontend.Tactic
import Aesop.Main

/-!
# The unique complete edge of the shorter hole

Let `pᵢ` be a vertex of `P` and `u` a vertex adjacent to it. If `P` has no `Y`-complete edge, the
hole `z-u-pᵢ-⋯-pₙ-x₁-z` has `zx₁` as its only `Y`-complete edge. So `z` and `x₁` are its only
`Y`-complete vertices.

## Main results

* `complete_vertices_of_shorter_hole`: the complete vertices of the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If no two consecutive vertices of a path form a `Y`-complete edge, then no two vertices of the
path form a `Y`-complete edge. -/
theorem not_edgeComplete_of_no_consecutive {G : SimpleGraph V} {Y : Set V} {P : List V} (hP :
    IsPathList G P)
    (hno : ∀ i (hi : i + 1 < P.length), ¬ EdgeComplete G Y (P[i]'(by omega)) (P[i+1]'hi)) :
    ∀ u ∈ P, ∀ v ∈ P, ¬ EdgeComplete G Y u v := by
  intro u hu v hv hE
  obtain ⟨i, hi, hiu⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
  have hadj : G.Adj (P[i]'hi) (P[j]'hj) := by rw [hiu, hjv]; exact hE.1
  rcases (path_adj_iff hP hi hj).mp hadj with hij | hji
  · subst j
    exact hno i hj (by rwa [hiu, hjv])
  · subst i
    exact hno j hi (by rw [hiu, hjv]; exact ⟨hE.1.symm, hE.2.2, hE.2.1⟩)

omit [DecidableEq V] [Fintype V] in
private theorem only_complete_of_unique_edge [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {Y : Set V} (hY : AnticonnectedSet G Y) {C : List V} (hC : IsHoleList G C)
    (hCY : ∀ w ∈ C, w ∉ Y) {a b : V} (ha : a ∈ C) (hb : b ∈ C)
    (hab : EdgeComplete G Y a b)
    (honly : ∀ u ∈ C, ∀ v ∈ C, EdgeComplete G Y u v → s(u, v) = s(a, b)) :
    ∀ w ∈ C, VertexComplete G w Y → w = a ∨ w = b := by
  classical
  have := Fintype.ofFinite V
  have hset : {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u,v) ∧ EdgeComplete G Y u v} = {s(a,b)} := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, he, hE⟩
      exact he.trans (honly u hu v hv hE)
    · intro he
      exact ⟨a, ha, b, hb, he, hab⟩
  rcases (completeEdge_parity G hG Y hY C hCY).2 hC
      with heven | ⟨u, v, huv, hne, hadj⟩
  · rw [hset, Set.ncard_singleton] at heven
    simp at heven
  · have ha' : a = u ∨ a = v := by
      have : a ∈ {w : V | w ∈ C ∧ VertexComplete G w Y} := ⟨ha, hab.2.1⟩
      rwa [huv] at this
    have hb' : b = u ∨ b = v := by
      have : b ∈ {w : V | w ∈ C ∧ VertexComplete G w Y} := ⟨hb, hab.2.2⟩
      rwa [huv] at this
    intro w hw hwc
    have hw' : w = u ∨ w = v := by
      have : w ∈ {w : V | w ∈ C ∧ VertexComplete G w Y} := ⟨hw, hwc⟩
      rwa [huv] at this
    have habne := hab.1.ne
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
      rcases hw' with hw' | hw' <;> aesop

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and `Y` anticonnected, and let `P` be a path from `a` to `b` with no
`Y`-complete edge. Let `0 < i` be a position before the last one, and suppose `z`, `u` and the tail
of `P` from position `i` form a hole off `Y`. Suppose `z` and `b` are adjacent and `Y`-complete, `u`
is not `Y`-complete, and `z` has no neighbour in the interior of `P`. Then the only `Y`-complete
vertices of this hole are `z` and `b`. -/
theorem complete_vertices_of_shorter_hole [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {Y : Set V} (hY : AnticonnectedSet G Y) {P : List V} {a b z u : V}
    (hP : IsPathFrom G P a b) {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hC : IsHoleList G (z :: u :: P.drop i))
    (hCY : ∀ w ∈ z :: u :: P.drop i, w ∉ Y)
    (hzY : VertexComplete G z Y) (hbY : VertexComplete G b Y)
    (huY : ¬ VertexComplete G u Y) (hzb : G.Adj z b)
    (hzI : ∀ w ∈ interior P, ¬ G.Adj z w)
    (hno : ∀ k (hk : k + 1 < P.length), ¬ EdgeComplete G Y (P[k]'(by omega)) (P[k+1]'hk)) :
    ∀ w ∈ z :: u :: P.drop i, VertexComplete G w Y → w = z ∨ w = b := by
  classical
  have := Fintype.ofFinite V
  have hmem : ∀ w ∈ P.drop i, w ∈ P ∧ (w = b ∨ w ∈ interior P) := by
    intro w hw
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
    have hik : i + k < P.length := by rw [List.length_drop] at hk; omega
    have he : (P[i+k]'hik) = w := by simpa only [List.getElem_drop] using hkw
    refine ⟨List.mem_of_mem_drop hw, ?_⟩
    by_cases hlast : i + k = P.length - 1
    · left
      rw [← he]
      exact (hP.nodup.getElem_inj_iff.mpr hlast).trans
        (getElem_last_of_getLast? hP.getLast?_eq (by omega))
    · right
      rw [← he]
      exact getElem_mem_interior hP.isPathList hik (by omega) (by omega)
  have hbC : b ∈ z :: u :: P.drop i := by
    simp only [List.mem_cons]
    right; right
    rw [List.mem_iff_getElem]
    refine ⟨P.length - 1 - i, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have he : i + (P.length - 1 - i) = P.length - 1 := by omega
    simpa only [he] using getElem_last_of_getLast? hP.getLast?_eq (by omega)
  have hznbr : ∀ w ∈ z :: u :: P.drop i, VertexComplete G w Y → G.Adj z w → w = b := by
    intro w hw hwY hzw
    rcases List.mem_cons.mp hw with hwz | hw
    · exact (hzw.ne hwz.symm).elim
    rcases List.mem_cons.mp hw with hwu | hw
    · exact (huY (hwu ▸ hwY)).elim
    rcases (hmem w hw).2 with hwb | hwI
    · exact hwb
    · exact (hzI w hwI hzw).elim
  apply only_complete_of_unique_edge hG hY hC hCY (by simp) hbC ⟨hzb, hzY, hbY⟩
  intro r hr s hs hE
  by_cases hrz : r = z
  · have hsb := hznbr s hs hE.2.2 (hrz ▸ hE.1)
    rw [hrz, hsb]
  by_cases hsz : s = z
  · have hrb := hznbr r hr hE.2.1 (hsz ▸ hE.1.symm)
    rw [hrb, hsz, Sym2.eq_swap]
  have hrP : r ∈ P := by
    rcases List.mem_cons.mp hr with hr | hr
    · exact (hrz hr).elim
    rcases List.mem_cons.mp hr with hr | hr
    · exact (huY (hr ▸ hE.2.1)).elim
    · exact (hmem r hr).1
  have hsP : s ∈ P := by
    rcases List.mem_cons.mp hs with hs | hs
    · exact (hsz hs).elim
    rcases List.mem_cons.mp hs with hs | hs
    · exact (huY (hs ▸ hE.2.2)).elim
    · exact (hmem s hs).1
  exact (not_edgeComplete_of_no_consecutive hP.1 hno r hrP s hsP hE).elim

end PaperLib.PerfectGraph
