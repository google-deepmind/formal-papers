/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Major vertices when a path of a prism is replaced

Two prisms in a Berge graph have the same triangle `b` and two common paths, and the paths of the
first prism have even length. This file shows that a major vertex `y` for the first prism is major
for the second one.

Otherwise `y` sees exactly one vertex `a j` of the new triangle, on a common path. If `y` sees an
inner vertex of another path `P`, then it can be linked onto the new triangle, unless it sees
neither `b j` nor the third path. If it sees no such vertex but sees the end of `P` in the triangle
`b`, then `y`, `a j` and `P` form an odd hole. These two facts leave no possibility for the two
vertices of the triangle `b` that `y` sees.

## Main results

* `IsEvenPrism.majorForPrism_of_replaced`: the vertex is major for the second prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b a' : Fin 3 → V} {R R' : Fin 3 → List V} {y : V}
  {i j k : Fin 3}

namespace IsPrism

/-- A major vertex for a prism is not on the prism. A vertex of the path `R i` with two neighbours
in the triangle `a` is equal to `a i`, and similarly for `b`. -/
theorem notMem_of_majorForPrism (h : IsPrism G a b R) (hy : MajorForPrism G a b y) (i : Fin 3) :
    y ∉ R i := by
  intro hyR
  obtain ⟨j, k, hji, hki, hjk⟩ := (by decide : ∀ i : Fin 3, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k) i
  have ha : y = a i := (mem_or_mem_of_nontrivial hy.1 hjk).elim (h.eq_a_of_adj hji.symm hyR)
    (h.eq_a_of_adj hki.symm hyR)
  have hb : y = b i := (mem_or_mem_of_nontrivial hy.2 hjk).elim (h.eq_b_of_adj hji.symm hyR)
    (h.eq_b_of_adj hki.symm hyR)
  exact h.ne i (ha.symm.trans hb)

/-- If `y` sees no vertex of the triangle `a` except `a j`, but sees a vertex of `R i` other than
`b i`, then it sees neither `b j` nor a vertex of the third path `R k`. Otherwise `y` can be linked
onto the triangle `a`. -/
private theorem not_adj_of_adj_inner (h : IsPrism G a b R) (hG : IsBerge G)
    (hj : 1 < pathLength (R j)) (hik : i ≠ k) (hyj : G.Adj y (a j))
    (hyi : ¬ G.Adj y (a i)) (hyk : ¬ G.Adj y (a k)) (hy : ∃ x ∈ R i, x ≠ b i ∧ G.Adj y x) :
    ¬ G.Adj y (b j) ∧ ∀ x ∈ R k, ¬ G.Adj y x := by
  have hij : i ≠ j := fun h => hyi (h ▸ hyj)
  have hjk : j ≠ k := fun h => hyk (h ▸ hyj)
  by_contra hno
  have hsee : ∃ x ∈ insert (b j) {x | x ∈ R k}, G.Adj y x := by
    by_contra! hc
    exact hno ⟨hc _ (Set.mem_insert _ _), fun x hx => hc x (Set.mem_insert_of_mem _ hx)⟩
  obtain ⟨x, hx, hxb, hyx⟩ := hy
  have hconn : ConnectedSet G (insert (b j) {x | x ∈ R k}) := by
    rw [Set.insert_eq]
    exact (connectedSet_singleton G _).union (h.isPathFrom k).isPathList.connectedSet_setOf_mem
      (Or.inr ⟨b j, rfl, b k, h.b_mem k, h.adj_b hjk⟩)
  have key := adj_two_of_connectedSets hG (v := y) (h.isPathFrom i).connectedSet_sdiff_last
    (connectedSet_singleton G (a j)) hconn ⟨h.a_mem i, h.ne i⟩ rfl
    (Set.mem_insert_of_mem _ (h.a_mem k)) (h.adj_a hij) (h.adj_a hik) (h.adj_a hjk)
    (Set.disjoint_singleton_right.mpr fun hc => h.disjoint hij hc.1 (h.a_mem j)) ?_ ?_ ?_ ?_ ?_
    ⟨x, ⟨hx, hxb⟩, hyx⟩ ⟨a j, rfl, hyj⟩ hsee
  · rcases key with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    exacts [hyi h1, hyi h1, hyk h1]
  · refine Set.disjoint_left.mpr ?_
    rintro u hu (rfl | hu')
    exacts [h.disjoint hij hu.1 (h.b_mem j), h.disjoint hik hu.1 hu']
  · refine Set.disjoint_singleton_left.mpr ?_
    rintro (he | hu')
    exacts [h.ne j he, h.disjoint hjk (h.a_mem j) hu']
  · rintro u hu _ rfl huv
    exact ⟨h.eq_a_of_adj hij hu.1 huv, rfl⟩
  · rintro u hu v (rfl | hv) huv
    · exact absurd (h.eq_b_of_adj hij hu.1 huv) hu.2
    · exact ((h.adj_iff hik hu.1 hv).mp huv).resolve_right fun hc => hu.2 hc.1
  · rintro _ rfl v (rfl | hv) huv
    · exact absurd huv ((h.isPathFrom j).not_adj_of_two_le_pathLength hj)
    · exact ⟨rfl, h.eq_a_of_adj hjk.symm hv huv.symm⟩

/-- If `y` sees `a j` and `b i` for some `i ≠ j`, and the path `R i` has even length, then `y` sees
a vertex of `R i` other than `b i`. Otherwise `y`, `a j` and `R i` form an odd hole. -/
private theorem exists_adj_inner (h : IsPrism G a b R) (hG : IsBerge G)
    (hi : Even (pathLength (R i))) (hyi : y ∉ R i) (hij : i ≠ j) (hya : G.Adj y (a j))
    (hyb : G.Adj y (b i)) : ∃ x ∈ R i, x ≠ b i ∧ G.Adj y x := by
  by_contra! hno
  have hp : IsPathFrom G [a j, y] (a j) y := isPathFrom_pair hya.symm
  have key := even_length_add_of_ends_joined hG hp (h.isPathFrom i) (fun z hz => ?_)
    (fun z hz x hx => ?_) (by
      have := h.two_le_length i
      simp only [List.length_cons, List.length_nil]
      omega)
  · have := h.two_le_length i
    rw [pathLength, Nat.even_iff] at hi
    simp only [List.length_cons, List.length_nil, Nat.even_iff] at key
    omega
  · rcases List.mem_pair.mp hz with rfl | rfl
    exacts [h.disjoint hij.symm (h.a_mem j), hyi]
  · have hay : a j ≠ y := hya.ne'
    rcases List.mem_pair.mp hz with rfl | rfl
    · simpa [hay] using ⟨fun hadj => h.eq_a_of_adj hij hx hadj.symm,
        fun he => he ▸ h.adj_a hij.symm⟩
    · simpa [hay.symm] using ⟨fun hadj => by_contra fun hxb => hno x hx hxb hadj,
        fun he => he ▸ hyb⟩

end IsPrism

/-- Let two prisms in a Berge graph have the same triangle `b`, and let them differ only in the path
`R m` and its end `a m`. Suppose the paths of the first prism have even length. Then every major
vertex for the first prism is major for the second one. This is statement 7.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem IsEvenPrism.majorForPrism_of_replaced (h : IsEvenPrism G a b R)
    (h' : IsPrism G a' b R') (hG : IsBerge G) {m : Fin 3} (ha : ∀ l, l ≠ m → a' l = a l)
    (hR : ∀ l, l ≠ m → R' l = R l) (hy : MajorForPrism G a b y) :
    MajorForPrism G a' b y := by
  refine ⟨?_, hy.2⟩
  by_contra hno
  have hnot : ∀ {i j}, i ≠ j → G.Adj y (a' i) → ¬ G.Adj y (a' j) := fun hij hi hj =>
    hno ⟨_, hi, _, hj, hij⟩
  -- the vertex `y` sees one common vertex `a j` of the two triangles
  obtain ⟨j, hjm, hyj⟩ : ∃ j, j ≠ m ∧ G.Adj y (a j) := by
    obtain ⟨j, hj, hjm⟩ := hy.1.exists_ne m
    exact ⟨j, hjm, hj⟩
  obtain ⟨k, hkm, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt m j (by decide)
  have hyj' : G.Adj y (a' j) := (ha j hjm).symm ▸ hyj
  have hym := hnot hjm hyj'
  have hyk := hnot hkj.symm hyj'
  have hyam : G.Adj y (a m) := (mem_or_mem_of_nontrivial hy.1 hkm.symm).resolve_right
    (ha k hkm ▸ hyk)
  -- all paths have even length at least two
  have heven' : ∀ l, Even (pathLength (R' l)) := fun l =>
    (h'.even_pathLength_iff hG l j).mpr (hR j hjm ▸ h.even j)
  have hj2 : 1 < pathLength (R' j) := h'.one_lt_pathLength_of_even (heven' j)
  have hyR : ∀ l, y ∉ R l := h.notMem_of_majorForPrism hy
  -- if `y` sees `b m`, then it sees an inner vertex of the new path and hence no other `b l`
  have hbm : ¬ G.Adj y (b m) := by
    intro hb
    by_cases hyP : y ∈ R' m
    · obtain ⟨l, hl, hlm⟩ := hy.2.exists_ne m
      have hb' := h'.eq_b_of_adj hlm.symm hyP hl
      exact G.irrefl (hb' ▸ hb)
    · have hinner := h'.exists_adj_inner hG (heven' m) hyP hjm.symm hyj' hb
      obtain ⟨h1, h2⟩ := h'.not_adj_of_adj_inner hG hj2 hkm.symm hyj' hym hyk
        hinner
      exact (mem_or_mem_of_nontrivial hy.2 hkj).elim (h2 _ (h'.b_mem k)) h1
  -- so `y` sees `b j` and `b k`, and an inner vertex of the third path by the old prism
  have hbj := (mem_or_mem_of_nontrivial hy.2 hjm.symm).resolve_left hbm
  have hbk := (mem_or_mem_of_nontrivial hy.2 hkm.symm).resolve_left hbm
  have hinner := h.exists_adj_inner hG (h.even k) (hyR k) hkm hyam hbk
  rw [← hR k hkm] at hinner
  exact (h'.not_adj_of_adj_inner hG hj2 hkm hyj' hyk hym hinner).1 hbj

end PaperLib.PerfectGraph
