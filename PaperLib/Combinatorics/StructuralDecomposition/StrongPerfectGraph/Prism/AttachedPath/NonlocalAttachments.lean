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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.TriangleToRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.TwoRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.TwoTriangles
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Nonlocal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# Connected sets with nonlocal attachments to a prism

Let `F` be a connected set outside a prism of a Berge graph, without major vertices, whose set of
attachments is not local. This file shows that `F` contains a path that is attached to the prism in
one of the ways of `Prism/AttachedPath/Defs`.

A set of attachments is not local exactly when two attachments on different paths of the prism are
not adjacent. So `F` contains a path with nonlocal attachments. Take a shortest one, say from `s` to
`t`. If it has only one vertex, then this vertex sees two or three paths of the prism. Otherwise the
attachments of the path without `s` are local, and so are those of the path without `t`. So each of
these two sets lies on one path or in one triangle of the prism, and each combination gives one of
the ways above or is impossible.

## Main results

* `exists_attached_path`: the path in `F`
* `IsPrism.not_localForPrism`: the attachments are not local if two of them, on different paths of
  the prism, are not adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {F : Set V}

/-- If two vertices on different paths of a prism are not adjacent and have neighbours in `F`, then
the attachments of `F` are not local. -/
theorem IsPrism.not_localForPrism (h : IsPrism G a b R) {i j : Fin 3} (hij : i ≠ j) {x y : V}
    (hx : x ∈ R i) (hfx : ∃ z ∈ F, G.Adj z x) (hy : y ∈ R j) (hfy : ∃ z ∈ F, G.Adj z y)
    (hxy : ¬ G.Adj x y) :
    ¬ LocalForPrism a b R (attachments G F (⋃ i, {v | v ∈ R i})) := by
  rw [h.localForPrism_iff fun x (hx : x ∈ attachments G F _) =>
    Set.mem_iUnion.mp hx.1]
  have hatt : ∀ l, ∀ y ∈ R l, (∃ z ∈ F, G.Adj z y) →
      y ∈ attachments G F (⋃ i, {v | v ∈ R i}) := fun l y hy ⟨z, hz, hzy⟩ =>
    ⟨Set.mem_iUnion.mpr ⟨l, hy⟩, z, hz, hzy.symm⟩
  exact fun hloc => hxy (hloc hij x (hatt i x hx hfx) hx y (hatt j y hy hfy) hy)

/-- If the attachments of `F` are not local, then two of them on different paths of the prism are
not adjacent. -/
private theorem isNonlocal_of_not_localForPrism (h : IsPrism G a b R)
    (hloc : ¬ LocalForPrism a b R (attachments G F (⋃ i, {v | v ∈ R i}))) :
    IsNonlocal G (fun i => {v | v ∈ R i}) F := by
  rw [h.localForPrism_iff fun x (hx : x ∈ attachments G F _) =>
    Set.mem_iUnion.mp hx.1] at hloc
  push Not at hloc
  obtain ⟨i, j, hij, x, ⟨-, z, hz, hxz⟩, hx, y, ⟨-, w, hw, hyw⟩, hy, hxy⟩ := hloc
  exact ⟨i, j, hij, x, hx, y, hy, hxy, ⟨z, hz, hxz.symm⟩, ⟨w, hw, hyw.symm⟩⟩

/-- If any two attachments of `F` on different paths of the prism are adjacent, then all attachments
of `F` are on one path or in one triangle. -/
private theorem cases_of_not_isNonlocal (h : IsPrism G a b R)
    (hF : ¬ IsNonlocal G (fun i => {v | v ∈ R i}) F) :
    (∃ i, ∀ z ∈ F, ∀ l, ∀ y ∈ R l, G.Adj z y → l = i) ∨
      (∀ z ∈ F, ∀ l, ∀ y ∈ R l, G.Adj z y → y = a l) ∨
        ∀ z ∈ F, ∀ l, ∀ y ∈ R l, G.Adj z y → y = b l := by
  have hloc := not_imp_comm.mp (isNonlocal_of_not_localForPrism h) hF
  have hmem : ∀ z ∈ F, ∀ l, ∀ y ∈ R l, G.Adj z y →
      y ∈ attachments G F (⋃ i, {v | v ∈ R i}) := fun z hz l y hy hzy =>
    ⟨Set.mem_iUnion.mpr ⟨l, hy⟩, z, hz, hzy.symm⟩
  rcases hloc with ⟨i, hi⟩ | ha | hb
  · exact Or.inl ⟨i, fun z hz l y hy hzy => h.eq_of_mem hy (hi (hmem z hz l y hy hzy))⟩
  · refine Or.inr (Or.inl fun z hz l y hy hzy => ?_)
    obtain ⟨k, rfl⟩ := ha (hmem z hz l y hy hzy)
    rw [h.eq_of_mem (h.a_mem k) hy]
  · refine Or.inr (Or.inr fun z hz l y hy hzy => ?_)
    obtain ⟨k, rfl⟩ := hb (hmem z hz l y hy hzy)
    rw [h.eq_of_mem (h.b_mem k) hy]

/-- If a vertex `v` outside the prism has neighbours on all three paths, sees at most one vertex of
the triangle `b`, and has two nonadjacent neighbours on different paths, then `v` sees two vertices
of the triangle `a`, and no other vertices on these two paths. If `v` had other neighbours on two
paths, then it could be linked onto the triangle `b`. -/
private theorem joinsTriangleToRung_singleton (hG : IsBerge G) (h : IsPrism G a b R) {v : V}
    (hall : ∀ l, ∃ y ∈ R l, G.Adj v y) (hb : ¬ {l | G.Adj v (b l)}.Nontrivial)
    (hpair : IsNonlocal G (fun i => {v | v ∈ R i}) {v}) :
    ∃ m, JoinsTriangleToRung G a R m [v] v v := by
  -- only one path has a neighbour of `v` outside the triangle `a`
  have hone : ∀ i j, i ≠ j → (∃ y ∈ R i, y ≠ a i ∧ G.Adj v y) → ∀ y ∈ R j, G.Adj v y → y = a j := by
    rintro i j hij ⟨x, hx, hxa, hvx⟩ y hy hvy
    by_contra hya
    obtain ⟨m, hmi, hmj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    refine hb ?_
    have hcross : ∀ k l, k ≠ l → ∀ u ∈ R k, u ≠ a k → ∀ w ∈ R l, G.Adj u w → u = b k ∧ w = b l :=
      fun k l hkl u hu hua w hw huw => ((h.adj_iff hkl hu hw).mp huw).resolve_left
        fun hc => hua hc.1
    rcases adj_two_of_connectedSets hG (v := v) (h.isPathFrom i).connectedSet_sdiff_first
      (h.isPathFrom j).connectedSet_sdiff_first
      (h.isPathFrom m).isPathList.connectedSet_setOf_mem
      ⟨h.b_mem i, (h.ne i).symm⟩ ⟨h.b_mem j, (h.ne j).symm⟩ (h.b_mem m) (h.adj_b hij)
      (h.adj_b hmi.symm) (h.adj_b hmj.symm)
      (Set.disjoint_left.mpr fun u hu hu' => h.disjoint hij hu.1 hu'.1)
      (Set.disjoint_left.mpr fun u hu hu' => h.disjoint hmi hu' hu.1)
      (Set.disjoint_left.mpr fun u hu hu' => h.disjoint hmj hu' hu.1)
      (fun u hu w hw => hcross i j hij u hu.1 hu.2 w hw.1)
      (fun u hu w hw => hcross i m hmi.symm u hu.1 hu.2 w hw)
      (fun u hu w hw => hcross j m hmj.symm u hu.1 hu.2 w hw)
      ⟨x, ⟨hx, hxa⟩, hvx⟩ ⟨y, ⟨hy, hya⟩, hvy⟩ (hall m) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨i, h1, j, h2, hij⟩, ⟨i, h1, m, h2, hmi.symm⟩, ⟨j, h1, m, h2, hmj.symm⟩]
  obtain ⟨m, hm⟩ : ∃ m, ∃ y ∈ R m, y ≠ a m ∧ G.Adj v y := by
    obtain ⟨i, j, hij, x, hx, y, hy, hxy, ⟨z, hz, hvx⟩, ⟨w, hw, hvy⟩⟩ := hpair
    rw [Set.mem_singleton_iff.mp hz] at hvx
    rw [Set.mem_singleton_iff.mp hw] at hvy
    by_cases hxa : x = a i
    · exact ⟨j, y, hy, fun hya => hxy (by rw [hxa, hya]; exact h.adj_a hij), hvy⟩
    · exact ⟨i, x, hx, hxa, hvx⟩
  refine ⟨m, fun {l} hl => ?_, hm, fun {z} hz {l y} hy _ hzy => ?_⟩
  · obtain ⟨y, hy, hvy⟩ := hall l
    exact hone m l hl.symm hm y hy hvy ▸ hvy
  · obtain rfl := List.mem_singleton.mp hz
    by_cases hlm : l = m
    exacts [Or.inr ⟨rfl, hlm⟩, Or.inl ⟨rfl, hlm, hone m l (Ne.symm hlm) hm y hy hzy⟩]

/-- One of the outcomes of the theorem on nonlocal attachments holds for some path in `F`. -/
private def HasAttachedPath (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (F : Set V) : Prop :=
  ∃ f s t, IsPathFrom G f s t ∧ (∀ z ∈ f, z ∈ F) ∧
    (JoinsTwoEdges G R f s t ∨ JoinsTriangles G a b R f s t ∨
      (∃ m, JoinsTriangleToRung G a R m f s t) ∨ ∃ m, JoinsTriangleToRung G b R m f s t)

/-- The case where all edges from `f` to the prism end on the path `R m`, except edges at `s`, and
all of them end in one triangle, except edges at `t`. -/
private theorem hasAttachedPath_of_triangle_and_rung (hG : IsBerge G) {f : List V} {s t : V}
    (h : IsPathOutsidePrism G a b R f s t) (hst : s ≠ t)
    (hpair : IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ f})
    {m : Fin 3} (hm : ∀ z ∈ f, z ≠ s → ∀ l, ∀ y ∈ R l, G.Adj z y → l = m)
    (ht : (∀ z ∈ f, z ≠ t → ∀ l, ∀ y ∈ R l, G.Adj z y → y = a l) ∨
      ∀ z ∈ f, z ≠ t → ∀ l, ∀ y ∈ R l, G.Adj z y → y = b l) :
    HasAttachedPath G a b R {z | z ∈ f} := by
  obtain ⟨i, j, hij, x, hx, y, hy, hxy, hfx, hfy⟩ := hpair
  refine ⟨f, s, t, h.isPathFrom, fun _ hz => hz, Or.inr (Or.inr (ht.imp (fun ha => ⟨m, ?_⟩)
    fun hb => ⟨m, JoinsTriangleToRung.of_reverse ?_⟩))⟩
  · exact joinsTriangleToRung_of_triangle_and_rung hG h hst ha hm hij hx hfx hy hfy hxy
  · exact joinsTriangleToRung_of_triangle_and_rung hG h.swap hst
      (fun z hz hzt l y hy => hb z hz hzt l y (by simpa using hy))
      (fun z hz hzs l y hy => hm z hz hzs l y (by simpa using hy)) hij (by simpa using hx) hfx
      (by simpa using hy) hfy hxy

/-- The case where all edges from `f` to the prism end in the triangle `a`, except edges at `t`, and
all of them end in the triangle `b`, except edges at `s`. -/
private theorem hasAttachedPath_of_two_triangles (hG : IsBerge G) {f : List V} {s t : V}
    (h : IsPathOutsidePrism G a b R f s t) (hst : s ≠ t)
    (hpair : IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ f})
    (ha : ∀ z ∈ f, z ≠ t → ∀ l, ∀ y ∈ R l, G.Adj z y → y = a l)
    (hb : ∀ z ∈ f, z ≠ s → ∀ l, ∀ y ∈ R l, G.Adj z y → y = b l) :
    HasAttachedPath G a b R {z | z ∈ f} := by
  have hedge : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → (z = s ∧ y = a l) ∨ (z = t ∧ y = b l) := by
    intro z hz l y hy hzy
    by_cases hzs : z = s
    · exact Or.inl ⟨hzs, ha z hz (hzs ▸ hst) l y hy hzy⟩
    · have hyb := hb z hz hzs l y hy hzy
      exact Or.inr ⟨by_contra fun hzt =>
        h.prism.a_ne_b l l ((ha z hz hzt l y hy hzy).symm.trans hyb), hyb⟩
  have key : ∀ i j, i ≠ j → G.Adj s (a i) → G.Adj t (b j) →
      HasAttachedPath G a b R {z | z ∈ f} := by
    intro i j hij hi hj
    rcases joinsTriangles_of_two_triangles hG h hst hedge hij hi hj with h' | h' | h'
    · exact ⟨f, s, t, h.isPathFrom, fun _ hz => hz, Or.inr (Or.inl h')⟩
    · exact ⟨f, s, t, h.isPathFrom, fun _ hz => hz, Or.inr (Or.inr (Or.inl h'))⟩
    · exact ⟨f.reverse, t, s, h.isPathFrom.reverse, fun _ hz => List.mem_reverse.mp hz,
        Or.inr (Or.inr (Or.inr h'))⟩
  obtain ⟨i, j, hij, x, hx, y, hy, hxy, ⟨z, hz, hzx⟩, ⟨w, hw, hwy⟩⟩ := hpair
  rcases hedge z hz i x hx hzx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hedge w hw j y hy hwy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [absurd (h.prism.adj_a hij) hxy, key i j hij hzx hwy, key j i hij.symm hwy hzx,
    absurd (h.prism.adj_b hij) hxy]

/-- The case where all edges from `f` to the prism end on the path `R i`, except edges at `t`, and
all of them end on the path `R j`, except edges at `s`. -/
private theorem hasAttachedPath_of_two_rungs (hG : IsBerge G) {f : List V} {s t : V}
    (h : IsPathOutsidePrism G a b R f s t) (hst : s ≠ t) (hs : ¬ MajorForPrism G a b s)
    (ht : ¬ MajorForPrism G a b t) (hpair : IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ f})
    {i j : Fin 3}
    (hi : ∀ z ∈ f, z ≠ t → ∀ l, ∀ y ∈ R l, G.Adj z y → l = i)
    (hj : ∀ z ∈ f, z ≠ s → ∀ l, ∀ y ∈ R l, G.Adj z y → l = j) :
    HasAttachedPath G a b R {z | z ∈ f} := by
  obtain ⟨k, l, hkl, x, hx, y, hy, hxy, ⟨z, hz, hzx⟩, ⟨w, hw, hwy⟩⟩ := hpair
  -- every edge starts at `s`, or at `t`, or ends on both paths
  have hcases : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → (z = s ∧ l = i) ∨ (z = t ∧ l = j) ∨
      (l = i ∧ l = j) := by
    intro z hz l y hy hzy
    by_cases hzs : z = s
    · exact Or.inl ⟨hzs, hi z hz (hzs ▸ hst) l y hy hzy⟩
    · by_cases hzt : z = t
      · exact Or.inr (Or.inl ⟨hzt, hj z hz hzs l y hy hzy⟩)
      · exact Or.inr (Or.inr ⟨hi z hz hzt l y hy hzy, hj z hz hzs l y hy hzy⟩)
  have hij : i ≠ j := by
    rintro rfl
    have key : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → l = i := fun z hz l y hy hzy =>
      (hcases z hz l y hy hzy).elim And.right fun hc => hc.elim And.right And.left
    exact hkl ((key z hz k x hx hzx).trans (key w hw l y hy hwy).symm)
  have hedge : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → (z = s ∧ l = i) ∨ (z = t ∧ l = j) :=
    fun z hz l y hy hzy => (hcases z hz l y hy hzy).imp_right fun h' => h'.elim id fun hc =>
      absurd (hc.1.symm.trans hc.2) hij
  refine ⟨f, s, t, h.isPathFrom, fun _ hz => hz, Or.inl ?_⟩
  rcases hedge z hz k x hx hzx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hedge w hw l y hy hwy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [absurd rfl hkl, joinsTwoEdges_of_two_rungs hG h hij hedge hs ht hx hzx hy hwy hxy,
    joinsTwoEdges_of_two_rungs hG h hij hedge hs ht hy hwy hx hzx fun hyx => hxy hyx.symm,
    absurd rfl hkl]

/-- If all attachments of `f` lie in one triangle, then any two of them are adjacent. -/
private theorem not_isNonlocal_of_triangle (h : IsPrism G a b R) {f : List V} {s t : V}
    (hst : s ≠ t) {c : Fin 3 → V} (hc : c = a ∨ c = b)
    (hS : ∀ z ∈ f, z ≠ s → ∀ l, ∀ y ∈ R l, G.Adj z y → y = c l)
    (hT : ∀ z ∈ f, z ≠ t → ∀ l, ∀ y ∈ R l, G.Adj z y → y = c l) :
    ¬ IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ f} := by
  rintro ⟨i, j, hij, x, hx, y, hy, hxy, ⟨z, hz, hzx⟩, ⟨w, hw, hwy⟩⟩
  have key : ∀ z ∈ f, ∀ l, ∀ y ∈ R l, G.Adj z y → y = c l := fun z hz l y hy hzy => by
    by_cases hzs : z = s
    exacts [hT z hz (hzs ▸ hst) l y hy hzy, hS z hz hzs l y hy hzy]
  rw [key z hz i x hx hzx, key w hw j y hy hwy] at hxy
  rcases hc with rfl | rfl
  exacts [hxy (h.adj_a hij), hxy (h.adj_b hij)]

/-- Let `R 0, R 1, R 2` form a prism in a Berge graph `G`, and let `F` be a connected set outside
the prism whose set of attachments is not local. Assume no vertex of `F` is major. Then there is a
path `f` in `F` from `s` to `t` with one of the following properties.

* The neighbours of `s` in the prism are two adjacent vertices of one path, the neighbours of `t`
  are two adjacent vertices of another path, and there are no other edges between `f` and the prism.
* The vertices `s ≠ t` are adjacent to `a i` and `b i`, for at least two indices `i`, and there are
  no other edges between `f` and the prism.
* Up to exchanging the triangles, `s` is adjacent to two vertices of the triangle `a`, `t` has a
  neighbour on the third path other than its end `a m`, and there are no other edges between `f` and
  the prism, except edges that end in `a m`.

This is statement 10.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). The second case is their
second and third outcome. -/
theorem exists_attached_path (hG : IsBerge G) (h : IsPrism G a b R)
    (hFR : ∀ z ∈ F, ∀ i, z ∉ R i) (hF : ConnectedSet G F)
    (hmaj : ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hloc : ¬ LocalForPrism a b R (attachments G F (⋃ i, {v | v ∈ R i}))) :
    ∃ f s t, IsPathFrom G f s t ∧ (∀ z ∈ f, z ∈ F) ∧
      (JoinsTwoEdges G R f s t ∨ JoinsTriangles G a b R f s t ∨
        (∃ m, JoinsTriangleToRung G a R m f s t) ∨ ∃ m, JoinsTriangleToRung G b R m f s t) := by
  -- take a shortest path in `F` with nonlocal attachments
  obtain ⟨f, ⟨hf, hfF, hpair⟩, hmin⟩ := exists_min_nat
    (fun f => IsPathList G f ∧ (∀ z ∈ f, z ∈ F) ∧
      IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ f}) List.length <| by
      obtain ⟨i, j, hij, x, hx, y, hy, hxy, ⟨z, hz, hzx⟩, ⟨w, hw, hwy⟩⟩ :=
        isNonlocal_of_not_localForPrism h hloc
      obtain ⟨p, hp, hpF⟩ := hF.exists_path_interior_in ⟨z, hz, hzx.symm⟩ ⟨w, hw, hwy.symm⟩
      have h3 := hp.three_le_length_of_not_adj (fun he => h.disjoint hij hx (he ▸ hy)) hxy
      obtain ⟨u, hu, hxu⟩ := hp.exists_interior_adj_head h3
      obtain ⟨v, hv, hyv⟩ := hp.exists_interior_adj_last h3
      exact ⟨interior p, (hp.isPathList.isPathFrom_interior h3).isPathList, hpF, i, j, hij, x, hx,
        y, hy, hxy, ⟨u, hu, hxu.symm⟩, ⟨v, hv, hyv.symm⟩⟩
  obtain ⟨s, t, hfst⟩ : ∃ s t, IsPathFrom G f s t :=
    ⟨_, _, hf.isPathFrom⟩
  obtain ⟨hs, ht⟩ := hfst.ends_mem
  have hout : IsPathOutsidePrism G a b R f s t := ⟨h, hfst, fun z hz => hFR z (hfF z hz)⟩
  obtain ⟨i, j, hij, x, hx, y, hy, hxy, hfx, hfy⟩ := id hpair
  by_cases hst : s = t
  · -- the path consists of one vertex `s`
    subst hst
    obtain rfl := hfst.eq_singleton_of_self
    refine ⟨[s], s, s, hfst, hfF, ?_⟩
    have hpair' : IsNonlocal G (fun i => {v | v ∈ R i}) {s} := by simpa using hpair
    have hsx : G.Adj s x := by simpa using hfx
    have hsy : G.Adj s y := by simpa using hfy
    by_cases hall : ∀ l, ∃ y ∈ R l, G.Adj s y
    · rcases not_and_or.mp (hmaj s (hfF s hs)) with ha | hb
      · obtain ⟨m, hm⟩ := joinsTriangleToRung_singleton hG h.swap (fun l => by simpa using hall l)
          ha (by simpa using hpair')
        exact Or.inr (Or.inr (Or.inr ⟨m, hm.of_reverse⟩))
      · exact Or.inr (Or.inr (Or.inl (joinsTriangleToRung_singleton hG h hall hb hpair')))
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      have hi : i ≠ m := fun he => hm x (he ▸ hx) hsx
      have hj : j ≠ m := fun he => hm y (he ▸ hy) hsy
      refine Or.inl (joinsTwoEdges_of_two_rungs hG hout hij (fun z hz l y hy hzy => ?_)
        (hmaj s (hfF s hs)) (hmaj s (hfF s hs)) hx hsx hy hsy hxy)
      obtain rfl := List.mem_singleton.mp hz
      have hl : l ≠ m := fun he => hm y (he ▸ hy) hzy
      have : l = i ∨ l = j := by omega
      exact this.imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)
  -- the attachments of the path without `s` are local, and so are those of the path without `t`
  have h2 := hfst.two_le_length_of_ends_ne hst
  have hcases : ∀ p, IsPathList G p → (∀ z ∈ p, z ∈ f) → p.length < f.length →
      ¬ IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ p} := fun p hp hpf hlt hno =>
    (hmin p ⟨hp, fun z hz => hfF z (hpf z hz), hno⟩).not_gt hlt
  have hS := cases_of_not_isNonlocal h
    (hcases f.tail (hf.tail h2) (fun _ => List.mem_of_mem_tail)
      (by rw [List.length_tail]; omega))
  have hT := cases_of_not_isNonlocal h
    (hcases f.dropLast (hf.dropLast h2) (fun _ => List.mem_of_mem_dropLast)
      (by rw [List.length_dropLast]; omega))
  simp only [Set.mem_ofPred_eq, hfst.mem_tail_iff, and_imp] at hS
  simp only [Set.mem_ofPred_eq, hfst.mem_dropLast_iff, and_imp] at hT
  have hpair' : IsNonlocal G (fun i => {v | v ∈ R i}) {z | z ∈ f.reverse} := by simpa using hpair
  obtain ⟨f', s', t', hf', hsub, hf'R⟩ : HasAttachedPath G a b R {z | z ∈ f} := by
    rcases hS with ⟨j, hj⟩ | hS <;> rcases hT with ⟨i, hi⟩ | hT
    · exact hasAttachedPath_of_two_rungs hG hout hst (hmaj s (hfF s hs)) (hmaj t (hfF t ht))
        hpair hi hj
    · exact hasAttachedPath_of_triangle_and_rung hG hout hst hpair hj hT
    · simpa using hasAttachedPath_of_triangle_and_rung hG hout.reverse (Ne.symm hst) hpair'
        (by simpa using hi) (by simpa using hS)
    · rcases hS with hS | hS <;> rcases hT with hT | hT
      · exact absurd hpair (not_isNonlocal_of_triangle h hst (Or.inl rfl) hS hT)
      · simpa using hasAttachedPath_of_two_triangles hG hout.reverse (Ne.symm hst) hpair'
          (by simpa using hS) (by simpa using hT)
      · exact hasAttachedPath_of_two_triangles hG hout hst hpair hT hS
      · exact absurd hpair (not_isNonlocal_of_triangle h hst (Or.inr rfl) hS hT)
  exact ⟨f', s', t', hf', fun z hz => hfF z (hsub z hz), hf'R⟩

end PaperLib.PerfectGraph
