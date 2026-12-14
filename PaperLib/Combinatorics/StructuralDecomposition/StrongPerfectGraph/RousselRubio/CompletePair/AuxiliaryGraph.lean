/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AdjoinVertex
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.RestrictTo
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AdjoinVertexAnticonnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The auxiliary graph for a complete pair

To study a path between two complete anticonnected sets `X` and `Y`, delete `Y` and add one new
vertex `y` adjacent to `X` and to `pₙ`. If the new graph is Berge, the Roussel–Rubio lemma gives the
first outcome. The case of a path of length two is handled directly with two antipaths.

## Main definitions

* `completePairKeptSet`: the kept vertices `V(P) ∪ X`
* `completePairNewNeighbours`: the neighbours `X ∪ {pₙ}` of the new vertex
* `completePairRestrict`: the graph on the kept vertices
* `completePairAuxGraph`: the kept graph with the new vertex

## Main results

* `not_balanced_of_cases`: each outcome breaks a balance
* `antipaths_of_length_two`: the case of length two
* `exists_path_of_auxGraph_berge`: the case of a Berge auxiliary graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Aux

variable {V : Type*}

/-- The set `V(P) ∪ X` of vertices kept after deleting `Y`. -/
def completePairKeptSet (p : List V) (X : Set V) : Set V := {w | w ∈ p} ∪ X

/-- The neighbour set `X ∪ {pₙ}` of the new vertex. -/
@[expose] def completePairNewNeighbours (X : Set V) (pn : V) : Set V := X ∪ {pn}

/-- The graph `G` restricted to `V(P) ∪ X`. -/
@[expose] def completePairRestrict (G : SimpleGraph V) (p : List V) (X : Set V) : SimpleGraph V :=
  restrictTo G (completePairKeptSet p X)

/-- The graph on `V ⊕ Unit` made of `G` restricted to `V(P) ∪ X` and one new vertex adjacent exactly
to `X ∪ {pₙ}`. -/
@[expose] def completePairAuxGraph (G : SimpleGraph V) (p : List V) (X : Set V) (pn : V) :
    SimpleGraph (V ⊕ Unit) :=
  adjoinVertex (completePairRestrict G p X) (completePairNewNeighbours X pn)

/-- A vertex is kept if and only if it lies on `P` or in `X`. -/
theorem mem_completePairKeptSet {p : List V} {X : Set V} {a : V} : a ∈ completePairKeptSet p X ↔ (a
    ∈ p ∨ a ∈ X) := Iff.rfl

/-- Membership in `completePairNewNeighbours`. -/
private theorem mem_cS {X : Set V} {pn a : V} : a ∈ completePairNewNeighbours X pn ↔ (a ∈ X ∨ a =
    pn) := by
  simp only [completePairNewNeighbours, Set.mem_union, Set.mem_singleton_iff]

/-- Two old vertices are adjacent in the auxiliary graph if and only if they are adjacent in `G` and
both are kept. -/
theorem completePairAuxGraph_adj_inl {G : SimpleGraph V} {p : List V} {X : Set V} {pn : V} (a b
    : V) :
    (completePairAuxGraph G p X pn).Adj (Sum.inl a) (Sum.inl b) ↔
      (G.Adj a b ∧ (a ∈ p ∨ a ∈ X) ∧ (b ∈ p ∨ b ∈ X)) := by
  rw [completePairAuxGraph, adjoinVertex_adj_inl_inl]
  exact Iff.rfl

/-- An old vertex is adjacent to the new vertex if and only if it lies in `X` or equals `pₙ`. -/
theorem completePairAuxGraph_adj_inl_inr {G : SimpleGraph V} {p : List V} {X : Set V} {pn : V}
    (a : V)
    (t : Unit) : (completePairAuxGraph G p X pn).Adj (Sum.inl a) (Sum.inr t) ↔ (a ∈ X ∨ a =
        pn) := by
  rw [completePairAuxGraph, adjoinVertex_adj_inl_inr]
  exact mem_cS

/-- The new vertex is adjacent to an old vertex if and only if that vertex lies in `X` or equals
`pₙ`. -/
theorem completePairAuxGraph_adj_inr_inl {G : SimpleGraph V} {p : List V} {X : Set V} {pn : V}
    (a : V)
    (t : Unit) : (completePairAuxGraph G p X pn).Adj (Sum.inr t) (Sum.inl a) ↔ (a ∈ X ∨ a =
        pn) := by
  rw [completePairAuxGraph, adjoinVertex_adj_inr_inl]
  exact mem_cS

end Aux

section Closing

variable {V : Type*}
/-- Let `P` have even positive length. If one of the three outcomes of the complete pair theorem
holds, then `(V(P) \ {p₁}, X)` or `(V(P) \ {pₙ}, Y)` is not balanced. -/
theorem not_balanced_of_cases {G : SimpleGraph V} {X Y : Set V} {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (heven : Even (pathLength p)) (hpos : 0 < pathLength p)
    (hfirst :
      ((4 ≤ pathLength p ∧ ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧
          IsPathList G (x₁ :: (p.tail ++ [x₂]))) ∨
        (4 ≤ pathLength p ∧ ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
          IsPathList G (y₁ :: (p.dropLast ++ [y₂]))) ∨
        (pathLength p = 2 ∧ ∃ c : V, p = [p₁, c, pn] ∧
          ∃ Q R : List V,
            (IsAntipathFrom G Q c pn ∧ ∀ w ∈ interior Q, w ∈ X) ∧
            (IsAntipathFrom G R p₁ c ∧ ∀ w ∈ interior R, w ∈ Y) ∧
            Xor (Odd (pathLength Q)) (Odd (pathLength R))))) :
    (¬ Balanced G ({w : V | w ∈ p} \ {p₁}) X ∨
      ¬ Balanced G ({w : V | w ∈ p} \ {pn}) Y) := by
  have hplen : p.length = pathLength p + 1 := length_eq_pathLength_add_one hp
  have hnd : p.Nodup := hp.2.1
  have hne : p ≠ [] := hp.ne_nil
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  have hPF : IsPathFrom G p p₁ pn := ⟨hp, hhead, hlast⟩
  have hne1n : p₁ ≠ pn := isPathFrom_ends_ne hPF (by omega)
  have hpcons : p = p₁ :: p.tail := by
    cases hpe : p with
    | nil => rw [hpe] at hhead; simp at hhead
    | cons z t =>
      rw [hpe] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]
  have hp₁tail : p₁ ∉ p.tail := by
    have h := hnd
    rw [hpcons] at h
    exact (List.nodup_cons.mp h).1
  rcases hfirst with ⟨h4, x₁, hx₁, x₂, hx₂, hnadj, hpath⟩ |
    ⟨h4, y₁, hy₁, y₂, hy₂, hnadj, hpath⟩ | ⟨h2, c₀, hpdef, Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, hxor⟩
  · refine Or.inl (fun hbal => ?_)
    have hgl : (x₁ :: (p.tail ++ [x₂])).getLast? = some x₂ := by
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    refine hbal.1 x₁ x₂ (x₁ :: (p.tail ++ [x₂])) hx₁ hx₂ hnadj
      ⟨hpath, rfl, hgl⟩ ?_ ?_
    · intro w hw
      have hwt : w ∈ p.tail := by
        have : interior (x₁ :: (p.tail ++ [x₂])) = p.tail := by simp [interior]
        rwa [this] at hw
      exact ⟨List.tail_subset p hwt, fun hc => hp₁tail (hc ▸ hwt)⟩
    · rw [pathLength_cons_append_singleton, Nat.odd_iff]
      have : p.tail.length = p.length - 1 := by simp
      rw [Nat.even_iff] at heven
      omega
  · refine Or.inr (fun hbal => ?_)
    have hgl : (y₁ :: (p.dropLast ++ [y₂])).getLast? = some y₂ := by
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
    refine hbal.1 y₁ y₂ (y₁ :: (p.dropLast ++ [y₂])) hy₁ hy₂ hnadj
      ⟨hpath, rfl, hgl⟩ ?_ ?_
    · intro w hw
      have hwt : w ∈ p.dropLast := by
        have : interior (y₁ :: (p.dropLast ++ [y₂])) = p.dropLast := by simp [interior]
        rwa [this] at hw
      rw [mem_dropLast_iff hnd hne] at hwt
      have hgl : p.getLast hne = pn := by
        have h1 : p.getLast? = some (p.getLast hne) := List.getLast?_eq_some_getLast hne
        rw [hlast] at h1
        exact (Option.some_injective _ h1).symm
      exact ⟨hwt.1, fun hc => hwt.2 (hc.trans hgl.symm)⟩
    · rw [pathLength_cons_append_singleton, Nat.odd_iff]
      have : p.dropLast.length = p.length - 1 := by simp
      rw [Nat.even_iff] at heven
      omega
  · -- `P` has length 2: exactly one of `Q`, `R` is odd
    have hc₀p : c₀ ∈ p := by rw [hpdef]; simp
    have hpnp : pn ∈ p := by rw [hpdef]; simp
    have hp₁p : p₁ ∈ p := by rw [hpdef]; simp
    have hnd' : [p₁, c₀, pn].Nodup := by rw [← hpdef]; exact hnd
    have hc₀1 : c₀ ≠ p₁ := by rintro rfl; simp at hnd'
    have hc₀n : c₀ ≠ pn := by rintro rfl; simp at hnd'
    have hpl' : IsPathList G [p₁, c₀, pn] := by rw [← hpdef]; exact hp
    have hadjcn : G.Adj c₀ pn := by
      have h := path_adj_succ hpl' (i := 1) (by simp)
      simpa using h
    have hadj1c : G.Adj p₁ c₀ := by
      have h := path_adj_succ hpl' (i := 0) (by simp)
      simpa using h
    rcases hxor with ⟨hQodd, -⟩ | ⟨hRodd, -⟩
    · exact Or.inl (fun hbal =>
        hbal.2 c₀ pn Q ⟨hc₀p, hc₀1⟩ ⟨hpnp, fun hc => hne1n hc.symm⟩ hadjcn hQ hQint hQodd)
    · exact Or.inr (fun hbal =>
        hbal.2 p₁ c₀ R ⟨hp₁p, hne1n⟩ ⟨hc₀p, hc₀n⟩ hadj1c hR hRint hRodd)

end Closing

section Len2

variable {V : Type*}
/-- An antipath between two adjacent vertices has length at least three. -/
private theorem three_le_length_of_antipath_adj {G : SimpleGraph V} {Q : List V} {u v : V}
    (hQ : IsAntipathFrom G Q u v) (huv : G.Adj u v) : 3 ≤ Q.length := by
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQ.isPathList
  have hQ2 : 2 ≤ Q.length := by
    by_contra hcon
    have hpos := path_length_pos hQ.isPathList
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : Q.length = 1)
    have e1 : z = u := by simpa only [List.head?_cons, Option.some.injEq] using hQ.head?_eq
    have e2 : z = v := by
      simpa only [List.getLast?_singleton, Option.some.injEq] using hQ.getLast?_eq
    exact huv.ne (e1.symm.trans e2)
  by_contra hcon
  exact (isPathFrom_ends_adj_of_length_one hQ (by omega)).2 huv

/-- Characterizes complement edges between `Q` (from `b` to `pn`, interior in `X`) and
`p₁ :: interior R` (where `R` goes from `p₁` to `b`, interior in `Y`), when `p = [p₁, b, pn]`. -/
private theorem antipath_cross_adj_len_two {G : SimpleGraph V} {X Y : Set V}
    {p₁ b pn : V} {Q R : List V}
    (hcompl : G.IsCompleteBetween X Y) (hp₁nY : p₁ ∉ Y)
    (hbn : b ≠ pn) (h1n : p₁ ≠ pn) (hadj1b : G.Adj p₁ b) (hn1n : ¬ G.Adj p₁ pn)
    (hp₁X : VertexComplete G p₁ X) (hpnY : VertexComplete G pn Y)
    (hQ : IsAntipathFrom G Q b pn) (hQint : ∀ w ∈ interior Q, w ∈ X)
    (hR : IsAntipathFrom G R p₁ b) (hRint : ∀ w ∈ interior R, w ∈ Y) (hR3 : 3 ≤ R.length) :
    ∀ x ∈ Q, ∀ z ∈ p₁ :: interior R,
      Gᶜ.Adj x z ↔ (x = pn ∧ z = p₁) ∨ (x = b ∧ z = R[R.length - 2]'(by omega)) := by
  have hRl := hR.isPathList
  have hRn : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.getLast?_eq (by omega)
  have hQsplit : ∀ x ∈ Q, x = b ∨ x = pn ∨ x ∈ interior Q := fun x hx => by
    by_cases h1 : x = b
    · exact Or.inl h1
    by_cases h2 : x = pn
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, h1, h2⟩))
  intro x hx z hz
  rcases List.mem_cons.mp hz with rfl | hzi
  · have hRm2Y : R[R.length - 2]'(by omega) ∈ Y :=
      hRint _ (getElem_mem_interior hRl (by omega) (by omega) (by omega))
    rcases hQsplit x hx with rfl | rfl | h'
    · refine iff_of_false (fun hcc => hcc.2 hadj1b.symm) ?_
      rintro (⟨hcc, -⟩ | ⟨-, hcc⟩)
      · exact hbn hcc
      · exact hp₁nY (hcc ▸ hRm2Y)
    · exact iff_of_true ⟨fun hcc => h1n hcc.symm, fun hcc => hn1n hcc.symm⟩ (Or.inl ⟨rfl, rfl⟩)
    · have hne' := (mem_interior_iff_of_pathFrom hQ).mp h'
      refine iff_of_false (fun hcc => hcc.2 (hp₁X x (hQint x h')).symm) ?_
      rintro (⟨hcc, -⟩ | ⟨hcc, -⟩)
      · exact hne'.2.2 hcc
      · exact hne'.2.1 hcc
  · have hzY : z ∈ Y := hRint z hzi
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hRl hzi
    have hzp₁ : R[k]'hk ≠ p₁ := fun hc => hp₁nY (hc ▸ hzY)
    rcases hQsplit x hx with h' | h' | h'
    · rw [h']
      have hA : Gᶜ.Adj b (R[k]'hk) ↔ k = R.length - 2 := by
        rw [← hRn, hR.adj_iff (i := R.length - 1) (j := k) (by omega) hk]; omega
      have hE : R[k]'hk = R[R.length - 2]'(by omega) ↔ k = R.length - 2 := hR.nodup.getElem_inj_iff
      rw [hA]
      refine ⟨fun hcc => Or.inr ⟨rfl, hE.mpr hcc⟩, ?_⟩
      rintro (⟨hcc, -⟩ | ⟨-, hcc⟩)
      · exact absurd hcc hbn
      · exact hE.mp hcc
    · rw [h']
      refine iff_of_false (fun hcc => hcc.2 (hpnY _ hzY)) ?_
      rintro (⟨-, hcc⟩ | ⟨hcc, -⟩)
      · exact hzp₁ hcc
      · exact hbn hcc.symm
    · have hne' := (mem_interior_iff_of_pathFrom hQ).mp h'
      refine iff_of_false (fun hcc => hcc.2 (hcompl (hQint x h') hzY)) ?_
      rintro (⟨hcc, -⟩ | ⟨hcc, -⟩)
      · exact hne'.2.2 hcc
      · exact hne'.2.1 hcc

/-- Let `G` be Berge, let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other, and let `P = p₁-⋯-pₙ` be a path off `X ∪ Y` of even length, such that `p₁` is the only
`X`-complete vertex of `P` and `pₙ` is the only `Y`-complete vertex of `P`. If `P` has length two,
say `P = p₁-c-pₙ`, then there are an antipath from `c` to `pₙ` with interior in `X` and an antipath
from `p₁` to `c` with interior in `Y`, exactly one of which is odd. Together they form an antihole.
-/
theorem antipaths_of_length_two {G : SimpleGraph V} (hG : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn : V} (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pn))
    (h2 : pathLength p = 2) :
    ∃ c : V, p = [p₁, c, pn] ∧ ∃ Q R : List V,
      (IsAntipathFrom G Q c pn ∧ ∀ w ∈ interior Q, w ∈ X) ∧
      (IsAntipathFrom G R p₁ c ∧ ∀ w ∈ interior R, w ∈ Y) ∧
      Xor (Odd (pathLength Q)) (Odd (pathLength R)) := by
  classical
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hc => hpXY w hw (Or.inl hc)
  have hpY : ∀ w ∈ p, w ∉ Y := fun w hw hc => hpXY w hw (Or.inr hc)
  have hXnY : ∀ x ∈ X, x ∉ Y := fun x hx hc => (Set.disjoint_left.mp hXY) hx hc
  have hlen3 : p.length = 3 := by have := length_eq_pathLength_add_one hp; omega
  obtain ⟨a, b, c, hpdef0⟩ := length_eq_three hlen3
  have hae : a = p₁ := by rw [hpdef0] at hhead; simpa using hhead
  have hce : c = pn := by rw [hpdef0] at hlast; simpa using hlast
  have hpdef : p = [p₁, b, pn] := by rw [hpdef0, hae, hce]
  refine ⟨b, hpdef, ?_⟩
  have hbp : b ∈ p := by rw [hpdef]; simp
  have hpnp : pn ∈ p := by rw [hpdef]; simp
  have hp₁p : p₁ ∈ p := by rw [hpdef]; simp
  have hnd' : [p₁, b, pn].Nodup := hpdef ▸ hp.nodup
  have hb1 : b ≠ p₁ := by rintro rfl; simp at hnd'
  have hbn : b ≠ pn := by rintro rfl; simp at hnd'
  have h1n : p₁ ≠ pn := by rintro rfl; simp at hnd'
  have hpl' : IsPathList G [p₁, b, pn] := hpdef ▸ hp
  have hadj1b : G.Adj p₁ b := by simpa using path_adj_succ hpl' (i := 0) (by simp)
  have hadjbn : G.Adj b pn := by simpa using path_adj_succ hpl' (i := 1) (by simp)
  have hn1n : ¬ G.Adj p₁ pn := by
    simpa using path_not_adj_of_gap hpl' (i := 0) (j := 2) (by simp) (by simp) (by omega) (by omega)
  have hncX : ∀ w ∈ p, w ≠ p₁ → ∃ x ∈ X, ¬ G.Adj w x := fun w hw hwne => by
    by_contra hcon; push Not at hcon; exact hwne ((hXuniq w hw).mp hcon)
  have hncY : ∀ w ∈ p, w ≠ pn → ∃ y ∈ Y, ¬ G.Adj w y := fun w hw hwne => by
    by_contra hcon; push Not at hcon; exact hwne ((hYuniq w hw).mp hcon)
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hXa
    (hpX b hbp) (hpX pn hpnp) (hncX b hbp hb1) (hncX pn hpnp (fun hc => h1n hc.symm))
  obtain ⟨R, hR, hRint⟩ := exists_antipath_interior_in hYa
    (hpY p₁ hp₁p) (hpY b hbp) (hncY p₁ hp₁p h1n) (hncY b hbp hbn)
  refine ⟨Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, ?_⟩
  have hQlen := length_eq_pathLength_add_one hQ.isPathList
  have hRlen := length_eq_pathLength_add_one hR.isPathList
  have hQ3 : 3 ≤ Q.length := three_le_length_of_antipath_adj hQ hadjbn
  have hR3 : 3 ≤ R.length := three_le_length_of_antipath_adj hR hadj1b
  have hR0 : R[0]'(by omega) = p₁ := getElem_zero_of_head? hR.head?_eq (by omega)
  have hR' : IsPathFrom Gᶜ (p₁ :: interior R) p₁ (R[R.length - 2]'(by omega)) := by
    refine isPathFrom_cons (isPathFrom_interior hR.isPathList hR3)
      (by rw [← hR0]; exact (hR.adj_iff (i := 0) (j := 1) (by omega) (by omega)).mpr (Or.inl rfl))
      (fun h => hpY p₁ hp₁p (hRint p₁ h)) ?_
    intro z hz hzne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hR.isPathList hz
    rw [← hR0] at hadj
    have hcc := (hR.adj_iff (i := 0) (j := k) (by omega) hk).mp hadj
    exact hzne (by congr 1; omega)
  have hdisj : ∀ x ∈ Q, x ∉ p₁ :: interior R := by
    intro x hx hxR
    have hsplit : x = b ∨ x = pn ∨ x ∈ interior Q := by
      by_cases h1 : x = b
      · exact Or.inl h1
      by_cases h2 : x = pn
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hx, h1, h2⟩))
    rcases List.mem_cons.mp hxR with h | h
    · rcases hsplit with h' | h' | h'
      · exact hb1 (h'.symm.trans h)
      · exact h1n (h.symm.trans h')
      · exact hpX p₁ hp₁p (h ▸ hQint x h')
    · rcases hsplit with h' | h' | h'
      · exact hpY b hbp (h' ▸ hRint x h)
      · exact hpY pn hpnp (h' ▸ hRint x h)
      · exact hXnY x (hQint x h') (hRint x h)
  have hhole : IsHoleList Gᶜ (Q ++ p₁ :: interior R) :=
    glue_hole hQ hR' hdisj
      (antipath_cross_adj_len_two hcompl (hpY p₁ hp₁p) hbn h1n hadj1b hn1n
        ((hXuniq p₁ hp₁p).mpr rfl) ((hYuniq pn hpnp).mpr rfl) hQ hQint hR hRint hR3)
      (by simp only [List.length_cons, length_interior]; omega)
  have heven := hG.even_of_isHoleList_compl hhole
  have hlenhole : holeLength (Q ++ p₁ :: interior R) = Q.length + (R.length - 1) := by
    simp only [holeLength, List.length_append, List.length_cons, length_interior]; omega
  rw [hlenhole, Nat.even_iff] at heven
  rcases Nat.even_or_odd (pathLength Q) with hq | hq
  · rw [Nat.even_iff] at hq
    exact Or.inr ⟨by rw [Nat.odd_iff]; omega, by rw [Nat.not_odd_iff_even, Nat.even_iff]; omega⟩
  · rw [Nat.odd_iff] at hq
    exact Or.inl ⟨by rw [Nat.odd_iff]; omega, by rw [Nat.not_odd_iff_even, Nat.even_iff]; omega⟩

end Len2

section BergeBranch

variable {V : Type*}

/-- Constructs the extended odd path `p.map Sum.inl ++ [Sum.inr ()]` in the auxiliary graph,
showing it avoids `Sum.inl '' X`, has `Sum.inl '' X`-complete ends, and has no `Sum.inl '' X`-
complete edge. -/
private theorem auxGraph_extended_path {G : SimpleGraph V} {X : Set V} {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, VertexComplete G w X ↔ w = p₁) (heven : Even (pathLength p)) :
    let G0 := completePairAuxGraph G p X pn
    let P' : List (V ⊕ Unit) := p.map Sum.inl ++ [Sum.inr ()]
    IsPathFrom G0 P' (Sum.inl p₁) (Sum.inr ()) ∧
    (∀ z ∈ P', z ∉ Sum.inl '' X) ∧
    Odd (pathLength P') ∧
    VertexComplete G0 (Sum.inl p₁) (Sum.inl '' X) ∧
    VertexComplete G0 (Sum.inr ()) (Sum.inl '' X) ∧
    ¬ ∃ w ∈ P', ∃ w' ∈ P', EdgeComplete G0 (Sum.inl '' X) w w' := by
  intro G0 P'
  have hplen := length_eq_pathLength_add_one hp
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hPF : IsPathFrom G p p₁ pn := ⟨hp, hhead, hlast⟩
  have hne1n : p₁ ≠ pn := isPathFrom_ends_ne hPF (by omega)
  have hpmap : IsPathFrom G0 (p.map Sum.inl) (Sum.inl p₁) (Sum.inl pn) :=
    (isPathFrom_map_inl (completePairRestrict G p X) (completePairNewNeighbours X pn) p p₁ pn).mp
      ((isPathFrom_iff_of_subset (fun z hz => Or.inl hz)).mpr hPF)
  have hyother : ∀ z ∈ p.map (Sum.inl : V → V ⊕ Unit), z ≠ Sum.inl pn →
      ¬ G0.Adj (Sum.inr ()) z := by
    intro z hz hzne
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    rw [completePairAuxGraph_adj_inr_inl]
    rintro (hcc | hcc)
    · exact hpX w hw hcc
    · exact hzne (by rw [hcc])
  have hP' : IsPathFrom G0 P' (Sum.inl p₁) (Sum.inr ()) :=
    isPathFrom_concat hpmap ((completePairAuxGraph_adj_inr_inl pn ()).mpr (Or.inr rfl))
      (fun h => by obtain ⟨_, -, hz⟩ := List.mem_map.mp h; exact absurd hz (by simp)) hyother
  have hP'len : P'.length = p.length + 1 := by simp [P']
  have hP'X : ∀ z ∈ P', z ∉ Sum.inl '' X := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      rintro ⟨x, hx, hxe⟩; exact hpX w hw (Sum.inl_injective hxe ▸ hx)
    · rw [List.mem_singleton.mp h]; exact inr_notMem_image_inl
  have hodd : Odd (pathLength P') := by
    rw [Nat.odd_iff]; simp only [pathLength, hP'len]; rw [Nat.even_iff] at heven; omega
  have hcy : VertexComplete G0 (Sum.inr ()) (Sum.inl '' X) := by
    rintro z ⟨x, hx, rfl⟩; exact (completePairAuxGraph_adj_inr_inl x ()).mpr (Or.inl hx)
  have hcp₁ : VertexComplete G0 (Sum.inl p₁) (Sum.inl '' X) := by
    rintro z ⟨x, hx, rfl⟩
    exact (completePairAuxGraph_adj_inl p₁ x).mpr
      ⟨(hXuniq p₁ hp₁mem).mpr rfl x hx, Or.inl hp₁mem, Or.inr hx⟩
  refine ⟨hP', hP'X, hodd, hcp₁, hcy, ?_⟩
  rintro ⟨w, hw, w', hw', hadj, hwc, hw'c⟩
  have hclass : ∀ z ∈ P', VertexComplete G0 z (Sum.inl '' X) →
      z = Sum.inl p₁ ∨ z = Sum.inr () := by
    intro z hz hzc
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      refine Or.inl ?_
      rw [(hXuniq u hu).mp fun x hx =>
        ((completePairAuxGraph_adj_inl u x).mp (hzc (Sum.inl x) ⟨x, hx, rfl⟩)).1]
    · exact Or.inr (List.mem_singleton.mp h)
  have hnadj : ¬ G0.Adj (Sum.inl p₁) (Sum.inr ()) := by
    rw [completePairAuxGraph_adj_inl_inr]
    rintro (hcc | hcc)
    · exact hpX p₁ hp₁mem hcc
    · exact hne1n hcc
  rcases hclass w hw hwc with rfl | rfl <;> rcases hclass w' hw' hw'c with rfl | rfl
  · exact G0.irrefl hadj
  · exact hnadj hadj
  · exact hnadj hadj.symm
  · exact G0.irrefl hadj

/-- Converts a leap in `Sum.inl '' X` for `p.map Sum.inl ++ [Sum.inr ()]` in the auxiliary graph
into nonadjacent `a₀, b₀ ∈ X` extending `p.tail` to an induced path `a₀ :: (p.tail ++ [b₀])`. -/
private theorem pathList_tail_of_auxGraph_leap {G : SimpleGraph V} {X : Set V}
    {p : List V} {p₁ pn a₀ b₀ : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (ha₀X : a₀ ∈ X) (hb₀X : b₀ ∈ X)
    (hleap : IsLeapForPath (completePairAuxGraph G p X pn)
      (p.map Sum.inl ++ [Sum.inr ()]) (Sum.inl a₀) (Sum.inl b₀)) :
    ¬ G.Adj a₀ b₀ ∧ IsPathList G (a₀ :: (p.tail ++ [b₀])) := by
  obtain ⟨-, -, hab, hnab, hAd, hBd⟩ := hleap
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hplast : p[p.length - 1]'(by omega) = pn := getElem_last_of_getLast? hlast (by omega)
  have hpcons : p = p₁ :: p.tail := by
    cases hpe : p with
    | nil => rw [hpe] at hhead; simp at hhead
    | cons z t =>
      rw [hpe] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]
  have hp₁tail : p₁ ∉ p.tail := (List.nodup_cons.mp (hpcons ▸ hp.nodup)).1
  have htailidx : ∀ w ∈ p.tail, ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ p[k]'hk = w := by
    intro w hw
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.tail_subset p hw)
    refine ⟨k, hk, ?_, hkeq⟩
    by_contra hcon
    have hk0 : k = 0 := by omega
    subst hk0
    rw [hp0] at hkeq
    exact hp₁tail (hkeq ▸ hw)
  have hmemtail : ∀ (k : ℕ) (hk : k < p.length), 1 ≤ k → p[k]'hk ∈ p.tail := by
    intro k hk hk1
    rw [← List.drop_one]
    have hlt : k - 1 < (p.drop 1).length := by simp only [List.length_drop]; omega
    have heq : (p.drop 1)[k - 1]'hlt = p[k]'hk := by
      rw [List.getElem_drop]; exact hp.nodup.getElem_inj_iff.mpr (by omega)
    rw [← heq]; exact List.getElem_mem hlt
  have htailpath : IsPathFrom G p.tail (p[1]'(by omega)) pn :=
    ⟨by rw [← List.drop_one]; exact isPathList_drop hp (by omega),
      by rw [← List.drop_one, List.head?_drop, List.getElem?_eq_getElem (by omega)],
      by rw [← List.drop_one, List.getLast?_drop, ite_eq_right (by omega)]; exact hlast⟩
  have hP'len : (p.map (Sum.inl : V → V ⊕ Unit) ++ [Sum.inr ()]).length = p.length + 1 := by simp
  have htr : ∀ x ∈ X, ∀ (k : ℕ) (hk : k < p.length),
      (completePairAuxGraph G p X pn).Adj (Sum.inl x)
        ((p.map Sum.inl ++ [Sum.inr ()])[k]'(by omega)) ↔ G.Adj x (p[k]'hk) := by
    intro x hx k hk
    have hklt : k < (p.map (Sum.inl : V → V ⊕ Unit)).length := by simpa using hk
    rw [List.getElem_append_left hklt, List.getElem_map, completePairAuxGraph_adj_inl]
    exact ⟨fun h => h.1, fun h => ⟨h, Or.inr hx, Or.inl (List.getElem_mem hk)⟩⟩
  have hA : ∀ w ∈ p.tail, G.Adj a₀ w ↔ w = p[1]'(by omega) := by
    intro w hw; obtain ⟨k, hk, hk1, rfl⟩ := htailidx w hw
    rw [← htr a₀ ha₀X k hk, hAd k (by omega)]
    exact ⟨fun h => hp.nodup.getElem_inj_iff.mpr (by omega),
      fun h => by have := hp.nodup.getElem_inj_iff.mp h; omega⟩
  have hB : ∀ w ∈ p.tail, G.Adj b₀ w ↔ w = pn := by
    intro w hw; obtain ⟨k, hk, hk1, rfl⟩ := htailidx w hw
    rw [← htr b₀ hb₀X k hk, hBd k (by omega)]
    exact ⟨fun h => by rw [← hplast]; exact hp.nodup.getElem_inj_iff.mpr (by omega),
      fun h => by rw [← hplast] at h; have := hp.nodup.getElem_inj_iff.mp h; omega⟩
  have hnadj : ¬ G.Adj a₀ b₀ := fun hadj =>
    hnab ((completePairAuxGraph_adj_inl a₀ b₀).mpr ⟨hadj, Or.inr ha₀X, Or.inr hb₀X⟩)
  refine ⟨hnadj, (isPathFrom_cons_concat htailpath
    ((hA _ (hmemtail 1 (by omega) (by omega))).mpr rfl)
    ((hB pn (by rw [← hplast]; exact hmemtail (p.length - 1) (by omega) (by omega))).mpr rfl)
    hnadj (fun hc => hab (by rw [hc]))
    (fun h => hpX a₀ (List.tail_subset p h) ha₀X)
    (fun h => hpX b₀ (List.tail_subset p h) hb₀X)
    (fun z hz hzne hadj => hzne ((hA z hz).mp hadj))
    (fun z hz hzne hadj => hzne ((hB z hz).mp hadj))).isPathList⟩

/-- Let `X` be anticonnected and let `P` be a path off `X` with at least five vertices and even
length, whose only `X`-complete vertex is `p₁`. If the auxiliary graph is Berge, then there are
nonadjacent `x₁, x₂ ∈ X` such that `x₁-p₂-⋯-pₙ-x₂` is a path. The path `p₁-⋯-pₙ-y` of the auxiliary
graph is odd, and the Roussel–Rubio lemma gives a leap in `X`. -/
theorem exists_path_of_auxGraph_berge [Finite V] {G : SimpleGraph V} {X : Set V}
    (hXa : AnticonnectedSet G X) {p : List V} {p₁ pn : V}
    (hp : IsPathList G p) (hpX : ∀ w ∈ p, w ∉ X) (hn5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (heven : Even (pathLength p))
    (hBerge : IsBerge (completePairAuxGraph G p X pn)) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ G.Adj x₁ x₂ ∧ IsPathList G (x₁ :: (p.tail ++ [x₂])) := by
  classical
  have hX' : AnticonnectedSet (completePairAuxGraph G p X pn) (Sum.inl '' X) :=
    anticonnectedSet_adjoinVertex_restrictTo (fun _ hz => Or.inr hz) hXa
  obtain ⟨hP', hP'X, hodd, hcp₁, hcy, hnoedge⟩ :=
    auxGraph_extended_path hp hpX hn5 hhead hlast hXuniq heven
  rcases completeEdge_or_leap_or_short_antipath (completePairAuxGraph G p X pn) hBerge
      (Sum.inl '' X) hX' (p.map Sum.inl ++ [Sum.inr ()]) (Sum.inl p₁) (Sum.inr ())
      hP' hP'X hodd hcp₁ hcy with hc1 | ⟨-, a, haX, b, hbX, hleap⟩ | ⟨hc3, -⟩
  · exact absurd hc1 hnoedge
  · obtain ⟨a₀, ha₀X, rfl⟩ := haX
    obtain ⟨b₀, hb₀X, rfl⟩ := hbX
    obtain ⟨hnadj, hpath⟩ :=
      pathList_tail_of_auxGraph_leap hp hpX hn5 hhead hlast ha₀X hb₀X hleap
    exact ⟨a₀, ha₀X, b₀, hb₀X, hnadj, hpath⟩
  · exfalso
    have hP'len : (p.map (Sum.inl : V → V ⊕ Unit) ++ [Sum.inr ()]).length = p.length + 1 := by simp
    simp only [pathLength, hP'len] at hc3
    omega

end BergeBranch

end PaperLib.PerfectGraph
