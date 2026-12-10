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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar

/-!
# Deleting a vertex of the rim

Once a wheel lies in `{x₀, x₁, z} ∪ A`, delete `z` from its rim. Its only rim neighbours are `x₀`
and `x₁`, so the rest is a path with interior in `A`. By the parity of complete edges, deleting the
two complete edges at `z` leaves at least two complete edges.

## Main results

* `exists_path_of_wheel_through_vertex`: the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Delete `z` from a hole whose only neighbours of `z` are the named ends. -/
private theorem delete_vertex {G : SimpleGraph V} {C : List V} {z a b : V}
    (hC : IsHoleList G C) (hlen : 5 ≤ C.length) (hz : z ∈ C)
    (honly : ∀ v ∈ C, G.Adj z v → v = a ∨ v = b) :
    ∃ P : List V, IsPathFrom G P a b ∧
      ∀ v, v ∈ P ↔ v ∈ C ∧ v ≠ z := by
  obtain ⟨r, hr⟩ := exists_rotate_head hz
  let R := C.rotate r
  have hR : IsHoleList G R := isHoleList_rotate hC r
  have hRl : 5 ≤ R.length := by simpa [R] using hlen
  have hR0 : R[0]'(by omega) = z := hr _
  have hP := isPathFrom_tail_of_isHoleList hR hRl
  have hends := hole_getElem_one_ne_last hR hRl
  have hfirst : R[1]'(by omega) = a ∨ R[1]'(by omega) = b := by
    apply honly _ (List.mem_rotate.mp (List.getElem_mem (l := R) (by omega)))
    rw [← hR0]
    exact (hole_adj_head_iff hR hRl (by omega)).mpr (Or.inl rfl)
  have hlast : R[R.length - 1]'(by omega) = a ∨ R[R.length - 1]'(by omega) = b := by
    apply honly _ (List.mem_rotate.mp (List.getElem_mem (l := R) (by omega)))
    rw [← hR0]
    exact (hole_adj_head_iff hR hRl (by omega)).mpr (Or.inr rfl)
  have hmem : ∀ v, v ∈ R.tail ↔ v ∈ C ∧ v ≠ z := by
    intro v
    rw [hole_mem_tail_iff hR hRl, hR0]
    exact and_congr_left (fun _ => List.mem_rotate)
  rcases hfirst with hfirst | hfirst <;> rcases hlast with hlast | hlast
  · exact (hends (hfirst.trans hlast.symm)).elim
  · exact ⟨R.tail, by simpa only [hfirst, hlast] using hP, hmem⟩
  · refine ⟨R.tail.reverse, ?_, ?_⟩
    · simpa only [hfirst, hlast] using isPathFrom_reverse hP
    · intro v
      rw [List.mem_reverse, hmem]
  · exact (hends (hfirst.trans hlast.symm)).elim

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and `(C, W)` a wheel. Let `z`, `a`, `b` be `W`-complete rim vertices with `a ≠
b`, both adjacent to `z`. If the rim lies in `{a, b, z} ∪ A` and `z` has no neighbour in `A`, then
there is a path from `a` to `b` with interior in `A` that contains at least two `W`-complete edges.
-/
theorem exists_path_of_wheel_through_vertex [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {C : List V} {W A : Set V} {z a b : V}
    (hW : IsWheel G C W) (hz : z ∈ C) (ha : a ∈ C) (hb : b ∈ C)
    (hab : a ≠ b) (hza : G.Adj z a) (hzb : G.Adj z b)
    (hzW : VertexComplete G z W) (haW : VertexComplete G a W)
    (hbW : VertexComplete G b W)
    (hsub : {v | v ∈ C} ⊆ ({a,b,z} : Set V) ∪ A)
    (hAz : ∀ v ∈ A, ¬ G.Adj z v) :
    ∃ P : List V, IsPathFrom G P a b ∧
      (∀ v ∈ interior P, v ∈ A) ∧
      2 ≤ {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u,v) ∧ EdgeComplete G W u v}.ncard := by
  have := Fintype.ofFinite V
  classical
  have honly : ∀ v ∈ C, G.Adj z v → v = a ∨ v = b := by
    intro v hv hadj
    rcases hsub hv with hv | hv
    · rcases hv with hv | hv | hv
      · exact Or.inl hv
      · exact Or.inr hv
      · exact (G.irrefl (hv ▸ hadj)).elim
    · exact (hAz v hv hadj).elim
  have hlen : 5 ≤ C.length := le_trans (by omega) hW.six_le_holeLength
  obtain ⟨P, hP, hmem⟩ := delete_vertex hW.isHoleList hlen hz honly
  have hzP : z ∉ P := fun h => (hmem z).mp h |>.2 rfl
  refine ⟨P, hP, ?_, ?_⟩
  · intro v hv
    have hv' := (mem_interior_iff_of_pathFrom hP).mp hv
    rcases hsub ((hmem v).mp hv'.1).1 with hs | hs
    · rcases hs with hs | hs | hs
      · exact (hv'.2.1 hs).elim
      · exact (hv'.2.2 hs).elim
      · exact (((hmem v).mp hv'.1).2 hs).elim
    · exact hs
  set E : Set (Sym2 V) := {e | ∃ u ∈ P, ∃ v ∈ P, e = s(u,v) ∧ EdgeComplete G W u v}
  set F : Set (Sym2 V) := {e | ∃ u ∈ C, ∃ v ∈ C, e = s(u,v) ∧ EdgeComplete G W u v}
  have he0 : s(z,a) ∈ F := ⟨z,hz,a,ha,rfl,hza,hzW,haW⟩
  have he1 : s(z,b) ∈ F := ⟨z,hz,b,hb,rfl,hzb,hzW,hbW⟩
  have hEF : E ⊆ F := by
    rintro e ⟨u,hu,v,hv,he,hc⟩
    exact ⟨u,((hmem u).mp hu).1,v,((hmem v).mp hv).1,he,hc⟩
  have hsplit : F = insert s(z,a) (insert s(z,b) E) := by
    apply Set.Subset.antisymm
    · rintro e ⟨u,hu,v,hv,rfl,hc⟩
      by_cases huz : u = z
      · rcases honly v hv (huz ▸ hc.1) with hvb | hvb
        · exact Or.inl (by rw [huz, hvb])
        · exact Or.inr (Or.inl (by rw [huz, hvb]))
      by_cases hvz : v = z
      · rcases honly u hu (hvz ▸ hc.1.symm) with hua | hua
        · exact Or.inl (by rw [hvz, hua, Sym2.eq_swap])
        · exact Or.inr (Or.inl (by rw [hvz, hua, Sym2.eq_swap]))
      · exact Or.inr (Or.inr ⟨u,(hmem u).mpr ⟨hu,huz⟩,
          v,(hmem v).mpr ⟨hv,hvz⟩,rfl,hc⟩)
    · rintro e (rfl | rfl | he)
      · exact he0
      · exact he1
      · exact hEF he
  have hno : ∀ t, s(z,t) ∉ E := by
    rintro t ⟨u,hu,v,hv,he,_⟩
    have hzuv : z = u ∨ z = v := by
      have hm : z ∈ s(u,v) := he ▸ (Sym2.mem_mk_left z t)
      simpa only [Sym2.mem_iff] using hm
    rcases hzuv with hzuv | hzuv
    · exact hzP (hzuv ▸ hu)
    · exact hzP (hzuv ▸ hv)
  have he01 : s(z,a) ≠ s(z,b) := by
    intro he
    have he' := Sym2.eq_iff.mp he
    rcases he' with ⟨_,he'⟩ | ⟨he',he''⟩
    · exact hab he'
    · exact hza.ne he''.symm
  have hcard : F.ncard = E.ncard + 2 := by
    rw [hsplit, Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, not_or]; exact ⟨he01,hno a⟩),
      Set.ncard_insert_of_notMem (hno b)]
  have hEpos : 0 < E.ncard := by
    apply (Set.ncard_pos (Set.toFinite E)).mpr
    obtain ⟨u,v,s,t,hu,hv,hs,ht,huv,hst,hus,hut,hvs,hvt⟩ := hW.exists_edges
    by_cases huvz : u ≠ z ∧ v ≠ z
    · exact ⟨s(u,v),u,(hmem u).mpr ⟨hu,huvz.1⟩,
        v,(hmem v).mpr ⟨hv,huvz.2⟩,rfl,huv⟩
    · have hsz : s ≠ z := by
        intro he
        exact huvz ⟨fun h => hus (h.trans he.symm), fun h => hvs (h.trans he.symm)⟩
      have htz : t ≠ z := by
        intro he
        exact huvz ⟨fun h => hut (h.trans he.symm), fun h => hvt (h.trans he.symm)⟩
      exact ⟨s(s,t),s,(hmem s).mpr ⟨hs,hsz⟩,
        t,(hmem t).mpr ⟨ht,htz⟩,rfl,hst⟩
  have hFeven : Even F.ncard := by
    rcases (completeEdge_parity G hG W hW.anticonnected C
      hW.notMem).2 hW.isHoleList with he | ⟨u,v,huv,_,_⟩
    · exact he
    · have hpair : ∀ w ∈ C, VertexComplete G w W → w = u ∨ w = v := by
        intro w hw hc
        have hm : w ∈ {t | t ∈ C ∧ VertexComplete G t W} := ⟨hw,hc⟩
        rw [huv] at hm
        exact hm
      have hzuv := hpair z hz hzW
      have hauv := hpair a ha haW
      have hbuv := hpair b hb hbW
      have hza' := hza.ne
      have hzb' := hzb.ne
      rcases hzuv with hzuv | hzuv <;> rcases hauv with hauv | hauv <;>
        rcases hbuv with hbuv | hbuv <;> simp_all
  obtain ⟨k,hk⟩ := hFeven
  omega

end PaperLib.PerfectGraph
