/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/

module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import Mathlib.Tactic.TypeStar

/-!
# A hole with an antipath between two consecutive vertices

Let `uv` be an edge of a hole of length at least six in a Berge graph, and let `u-q-v` be an
antipath of even length at least four, where `q` goes from `r` to `s`. The other vertices of the
hole form a path `P` from `a` to `b`, where `a` is next to `v` and `b` is next to `u`. The aim is
that at most one vertex of `P` is complete to `q` without `s` or to `q` without `r`, and that such a
vertex is `a` or `b`. This needs a further hypothesis on the graph. This file has the part of the
proof that does not depend on it.

Short odd antiholes show the following. If a vertex of `P` other than `b` is complete to `q` without
`s`, then it is complete to `q`. The same holds for vertices other than `a` and the set `q` without
`r`. Not both `a` and `b` are complete to `q`, and it is not possible that `a` misses only `r` and
`b` misses only `s`. Now suppose that some paths of the hole between complete vertices are even. If
a vertex of `P` other than `b` is complete to `q` without `s` and `a` is not complete to `q`, then
we find two vertices of `P` that are complete to `q`, with an odd number of vertices of `P` before
the first one. If this does not occur, then the result follows.

## Main definitions

* `HoleWithAntipath`: the hole and the antipath
* `EvenHoleWithAntipath`: the same, where some paths of the hole are even
* `CompletePair`: the two complete vertices of `P`
* `CompleteToEither`: a vertex is complete to `q` without one of its ends

## Main results

* `exists_holeWithAntipath`: every such hole and antipath have this form
* `EvenHoleWithAntipath.subsingleton_of_no_completePair`: the result if there is no complete pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {P q : List V} {u v a b r s w : V}

/-- The vertex `w` is complete to `q` without its last vertex or to `q` without its first vertex. -/
abbrev CompleteToEither (G : SimpleGraph V) (q : List V) (w : V) : Prop :=
  VertexComplete G w {z | z ∈ q.dropLast} ∨ VertexComplete G w {z | z ∈ q.tail}

/-- In a Berge graph, the path `P` from `a` to `b` has at least four vertices and forms a hole
`u-v-P-u` with the edge `uv`. The list `u-q-v` is an antipath of even length at least four, where
`q` goes from `r` to `s`. -/
structure HoleWithAntipath (G : SimpleGraph V) (P : List V) (u v a b : V) (q : List V) (r s : V) :
    Prop where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- The vertices `u` and `v` are adjacent. -/
  adj : G.Adj u v
  /-- The list `P` is a path from `a` to `b`. -/
  isPathFrom : IsPathFrom G P a b
  /-- The hole has at least six vertices. -/
  four_le_length : 4 ≤ P.length
  /-- The only neighbour of `u` on `P` is `b`. -/
  left_adj_iff : ∀ w ∈ P, (G.Adj u w ↔ w = b)
  /-- The only neighbour of `v` on `P` is `a`. -/
  right_adj_iff : ∀ w ∈ P, (G.Adj v w ↔ w = a)
  /-- The list `q` is an antipath from `r` to `s`. -/
  isAntipathFrom : IsAntipathFrom G q r s
  /-- The antipath `q` has even length. -/
  even_pathLength : Even (pathLength q)
  /-- The antipath `q` has length at least two. -/
  two_le_pathLength : 2 ≤ pathLength q
  /-- The vertex `u` is adjacent to the vertices of `q` other than `r`. -/
  left_complete : VertexComplete G u ({z | z ∈ q} \ {r})
  /-- The vertex `v` is adjacent to the vertices of `q` other than `s`. -/
  right_complete : VertexComplete G v ({z | z ∈ q} \ {s})
  /-- The vertices `u` and `r` are distinct and nonadjacent. -/
  left_compl_adj : Gᶜ.Adj u r
  /-- The vertices `v` and `s` are distinct and nonadjacent. -/
  right_compl_adj : Gᶜ.Adj v s

namespace HoleWithAntipath

/-- Reading the hole and the antipath backwards keeps the setting. -/
theorem reverse (h : HoleWithAntipath G P u v a b q r s) :
    HoleWithAntipath G P.reverse v u b a q.reverse s r where
  isBerge := h.isBerge
  adj := h.adj.symm
  isPathFrom := h.isPathFrom.reverse
  four_le_length := by simpa using h.four_le_length
  left_adj_iff := by simpa using h.right_adj_iff
  right_adj_iff := by simpa using h.left_adj_iff
  isAntipathFrom := h.isAntipathFrom.reverse
  even_pathLength := by simpa using h.even_pathLength
  two_le_pathLength := by simpa using h.two_le_pathLength
  left_complete := by simpa using h.right_complete
  right_complete := by simpa using h.left_complete
  left_compl_adj := h.right_compl_adj
  right_compl_adj := h.left_compl_adj

/-- The vertices `a` and `b` are distinct and nonadjacent. -/
theorem compl_adj_ends (h : HoleWithAntipath G P u v a b q r s) : Gᶜ.Adj a b := by
  have := h.four_le_length
  exact ⟨h.isPathFrom.ends_ne (by rw [pathLength]; omega),
    h.isPathFrom.not_adj_of_two_le_pathLength (by rw [pathLength]; omega)⟩

/-- The vertex `u` is not on `P`. Otherwise `u` is the only neighbour `a` of `v` on `P`, but `u` is
adjacent to `b` and `a` is not. -/
theorem left_notMem (h : HoleWithAntipath G P u v a b q r s) : u ∉ P := fun hu =>
  h.compl_adj_ends.2 ((h.right_adj_iff u hu).mp h.adj.symm ▸
    (h.left_adj_iff b h.isPathFrom.ends_mem.2).mpr rfl)

/-- The vertex `v` is not on `P`. -/
theorem right_notMem (h : HoleWithAntipath G P u v a b q r s) : v ∉ P := by
  simpa using h.reverse.left_notMem

/-- The vertices `u` and `v` and the path `P` form a hole. -/
theorem isHoleList (h : HoleWithAntipath G P u v a b q r s) : IsHoleList G (u :: v :: P) :=
  h.isPathFrom.isHoleList_of_two_attachments (by rw [pathLength]; have := h.four_le_length; omega)
    h.adj.symm ⟨h.right_notMem, h.right_adj_iff⟩ ⟨h.left_notMem, h.left_adj_iff⟩

/-- The ends of the antipath are distinct. -/
theorem ends_ne (h : HoleWithAntipath G P u v a b q r s) : r ≠ s :=
  h.isAntipathFrom.ends_ne (by have := h.two_le_pathLength; omega)

/-- The path `P` has odd length, since the hole is even. -/
theorem odd_pathLength (h : HoleWithAntipath G P u v a b q r s) : Odd (pathLength P) := by
  have := h.isBerge.even_of_isHoleList h.isHoleList
  have := h.four_le_length
  simp only [List.length_cons, Nat.even_iff] at *
  rw [pathLength, Nat.odd_iff]
  omega

/-- A vertex of `P` other than `b` that is complete to `q` without `s` is complete to `q`. Otherwise
it closes `u-q` to an odd antihole. -/
theorem complete_of_ne_last (h : HoleWithAntipath G P u v a b q r s) (hw : w ∈ P)
    (hwb : w ≠ b) (hc : VertexComplete G w ({z | z ∈ q} \ {s})) :
    VertexComplete G w {z | z ∈ q} := by
  have hs : G.Adj w s := by
    by_contra hn
    exact Nat.not_even_iff_odd.mpr
      (odd_pathLength_of_nonadjacent_missing_ends h.isBerge h.isAntipathFrom (fun _ hz => hz)
        h.ends_ne h.left_complete hc h.left_compl_adj.2 hn
        (fun ha => hwb ((h.left_adj_iff w hw).mp ha)))
      h.even_pathLength
  exact hc.of_diff_singleton hs

/-- A vertex of `P` other than `a` that is complete to `q` without `r` is complete to `q`. -/
theorem complete_of_ne_first (h : HoleWithAntipath G P u v a b q r s) (hw : w ∈ P)
    (hwa : w ≠ a) (hc : VertexComplete G w ({z | z ∈ q} \ {r})) :
    VertexComplete G w {z | z ∈ q} := by
  simpa using h.reverse.complete_of_ne_last (by simpa using hw) hwa
    (by simpa using hc)

/-- The vertices `a` and `b` are not both complete to `q`. Otherwise `v-b-a-u` closes `q` to an odd
antihole. -/
private theorem not_complete_ends (h : HoleWithAntipath G P u v a b q r s)
    (ha : VertexComplete G a {z | z ∈ q}) (hb : VertexComplete G b {z | z ∈ q}) : False := by
  have hab := h.compl_adj_ends
  obtain ⟨haP, hbP⟩ := h.isPathFrom.ends_mem
  have hua : Gᶜ.Adj u a := ⟨fun he => h.left_notMem (he ▸ haP),
    fun hc => hab.1 ((h.left_adj_iff a haP).mp hc)⟩
  have hvb : Gᶜ.Adj v b := ⟨fun he => h.right_notMem (he ▸ hbP),
    fun hc => hab.1 ((h.right_adj_iff b hbP).mp hc).symm⟩
  have hva := (h.right_adj_iff a haP).mpr rfl
  have hub := (h.left_adj_iff b hbP).mpr rfl
  have hR : IsAntipathFrom G [v, b, a, u] v u :=
    ⟨isPathList_four_iff.mpr ⟨hvb, hab.symm, hua.symm, fun hc => hc.2 hva, fun hc => hc.2
    h.adj.symm, fun hc => hc.2 hub.symm⟩, rfl, rfl⟩
  have heven := even_add_pathLength_of_antipaths_missing_ends h.isBerge h.isAntipathFrom
    (fun _ hz => hz) hR (by simpa [interior] using ⟨hb, ha⟩) h.left_complete h.right_complete
    h.left_compl_adj.2 h.right_compl_adj.2 (by simp)
  rw [show pathLength [v, b, a, u] = 3 from rfl] at heven
  have := h.even_pathLength
  rw [Nat.even_iff] at this heven
  omega

/-- If `a` misses only `r` and `b` misses only `s`, then `a` and `b` close `q` to an odd
antihole. -/
theorem false_of_complete_ends (h : HoleWithAntipath G P u v a b q r s)
    (ha : VertexComplete G a ({z | z ∈ q} \ {r})) (hb : VertexComplete G b ({z | z ∈ q} \ {s}))
    (ha' : ¬ VertexComplete G a {z | z ∈ q}) (hb' : ¬ VertexComplete G b {z | z ∈ q}) : False :=
  Nat.not_even_iff_odd.mpr (odd_pathLength_of_nonadjacent_missing_ends h.isBerge h.isAntipathFrom
    (fun _ hz => hz) h.ends_ne ha hb (fun hc => ha' (ha.of_diff_singleton hc))
    (fun hc => hb' (hb.of_diff_singleton hc)) h.compl_adj_ends.2) h.even_pathLength

variable {A E : List V} {x : V}

/-- An initial piece of `P` together with `v` is a path. -/
theorem isPathFrom_left (h : HoleWithAntipath G (A ++ x :: E) u v a b q r s) :
    IsPathFrom G (v :: (A ++ [x])) v x := by
  refine ⟨IsHoleList.isPathList_of_append (l' := E ++ [u]) ?_ (by simp) (by simp), rfl,
    List.getLast?_concat (l := v :: A)⟩
  simpa using h.isHoleList.append_comm (l := [u])

/-- A final piece of `P` together with `u` is a path. -/
theorem isPathFrom_right (h : HoleWithAntipath G (A ++ x :: E) u v a b q r s) :
    IsPathFrom G (x :: (E ++ [u])) x u := by
  refine ⟨IsHoleList.isPathList_of_append (l' := v :: A) ?_ (by simp) (by simp), rfl,
    List.getLast?_concat (l := x :: E)⟩
  simpa using h.isHoleList.append_comm (l := u :: v :: A)

end HoleWithAntipath

/-- Let `C` be a hole of length at least six in a Berge graph, let `uv` be an edge of `C`, and let
`u-q-v` be an antipath of even length at least four. Then the other vertices of `C` form a path `P`
as in `HoleWithAntipath`. -/
theorem exists_holeWithAntipath (hG : IsBerge G) {C : List V} (hC : IsHoleList G C)
    (h6 : 6 ≤ C.length) (hu : u ∈ C) (hv : v ∈ C) (huv : G.Adj u v)
    (hQ : IsAntipathFrom G (u :: (q ++ [v])) u v) (h4 : 4 ≤ pathLength (u :: (q ++ [v])))
    (heven : Even (pathLength (u :: (q ++ [v])))) :
    ∃ P a b r s, HoleWithAntipath G P u v a b q r s ∧ (∀ w, w ∈ P ↔ w ∈ C ∧ w ≠ u ∧ w ≠ v) ∧
      ∀ w, CompleteToEither G q w ↔
        VertexComplete G w ({z | z ∈ q} \ {s}) ∨ VertexComplete G w ({z | z ∈ q} \ {r}) := by
  obtain ⟨P, a, b, hP, hlen, hmem, hva, hub⟩ := hC.exists_path_minus_edge hv hu huv.symm
  rw [pathLength_cons_append_singleton] at h4 heven
  obtain ⟨r, s, hq, hr, hs⟩ := hQ.exists_interior_ends (by grind)
  rw [interior_cons_append_singleton] at hq hr hs
  obtain ⟨hrq, hsq⟩ := hq.ends_mem
  have hnd := hQ.nodup
  simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append] at hnd
  obtain ⟨⟨huq, -⟩, -, -, hqv⟩ := hnd
  have hcomplete : ∀ {x t : V}, x ∉ q → (∀ z ∈ q, (Gᶜ.Adj x z ↔ z = t)) →
      VertexComplete G x ({z | z ∈ q} \ {t}) := fun hx ht z hz =>
    by_contra fun hn => hz.2 ((ht z hz.1).mp ⟨fun he => hx (he ▸ hz.1), hn⟩)
  refine ⟨P, a, b, r, s, ⟨hG, huv, hP, by omega, hub, hva, hq, ?_,
    by rw [pathLength]; omega, hcomplete huq hr,
    hcomplete (fun h => hqv v h v rfl rfl) hs,
    (hr r hrq).mpr rfl, (hs s hsq).mpr rfl⟩, fun w => by rw [hmem, and_comm (a := w ≠ v)],
    fun w => by
      simp only [CompleteToEither, VertexComplete, Set.mem_ofPred_eq, Set.mem_sdiff,
        Set.mem_singleton_iff, hq.mem_dropLast_iff, hq.mem_tail_iff]⟩
  rw [pathLength, Nat.even_iff] at *
  omega

/-- The setting of `HoleWithAntipath` with two more facts. No vertex of `P` is on `q`. A path of the
hole with interior `I` in `P` has even length if its ends are complete to an anticonnected part of
`q` while no internal vertex is. -/
structure EvenHoleWithAntipath (G : SimpleGraph V) (P : List V) (u v a b : V) (q : List V)
    (r s : V) : Prop extends HoleWithAntipath G P u v a b q r s where
  /-- No vertex of `P` is on `q`. -/
  notMem : ∀ w ∈ P, w ∉ q
  /-- Paths of the hole between complete vertices are even. -/
  odd_length : ∀ Z ⊆ {z | z ∈ q}, AnticonnectedSet G Z → ∀ (x : V) (I : List V) (y : V),
    IsPathList G (x :: (I ++ [y])) → I ≠ [] → x ∈ u :: v :: P → y ∈ u :: v :: P →
    (∀ w ∈ I, w ∈ P) → VertexComplete G x Z → VertexComplete G y Z →
    (∀ w ∈ I, ¬ VertexComplete G w Z) → Odd I.length

/-- The path `P` is `A-x-B-y-D`, where `x` and `y` are complete to `q`. The number of vertices of
`A` is odd, none of them is complete to `q` without `s`, and no vertex of `D` is complete to `q`
without `r`. -/
structure CompletePair (G : SimpleGraph V) (P q : List V) (r s : V) (A : List V) (x : V)
    (B : List V) (y : V) (D : List V) : Prop where
  /-- The five parts of `P`. -/
  eq_append : P = A ++ x :: (B ++ y :: D)
  /-- The number of vertices of `A` is odd. -/
  odd_length : Odd A.length
  /-- The vertex `x` is complete to `q`. -/
  complete_first : VertexComplete G x {z | z ∈ q}
  /-- The vertex `y` is complete to `q`. -/
  complete_last : VertexComplete G y {z | z ∈ q}
  /-- No vertex before `x` is complete to `q` without `s`. -/
  before : ∀ w ∈ A, ¬ VertexComplete G w ({z | z ∈ q} \ {s})
  /-- No vertex after `y` is complete to `q` without `r`. -/
  after : ∀ w ∈ D, ¬ VertexComplete G w ({z | z ∈ q} \ {r})

/-- In a complete pair, the first vertex of `P` comes before `x`, and `y` is another vertex. -/
theorem CompletePair.mem_and_notMem {A B D : List V} {x y : V}
    (hp : CompletePair G P q r s A x B y D) (hP : IsPathFrom G P a b) :
    a ∈ A ∧ y ∉ A ++ [x] := by
  obtain ⟨rfl, hodd, -⟩ := hp
  have hnd := hP.nodup
  rcases A with _ | ⟨c, A⟩
  · simp at hodd
  · obtain rfl : c = a := by simpa using hP.head?_eq
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd ⊢
    obtain ⟨-, ⟨hx, -⟩, hA⟩ := hnd
    refine ⟨.inl trivial, ?_⟩
    rintro (h | rfl | h)
    exacts [hA y h y (by simp) rfl, hx (by simp), absurd h (by simp)]

namespace EvenHoleWithAntipath

/-- Reading the hole and the antipath backwards keeps the setting. -/
theorem reverse (h : EvenHoleWithAntipath G P u v a b q r s) :
    EvenHoleWithAntipath G P.reverse v u b a q.reverse s r where
  toHoleWithAntipath := h.toHoleWithAntipath.reverse
  notMem := by simpa using h.notMem
  odd_length Z hZ hZa x I y hI hne hx hy hIP := by
    have hmem : ∀ {w}, w ∈ v :: u :: P.reverse → w ∈ u :: v :: P := fun hw => by
      simp only [List.mem_cons, List.mem_reverse] at hw ⊢
      tauto
    exact h.odd_length Z (by simpa using hZ) hZa x I y hI hne (hmem hx) (hmem hy)
      (by simpa using hIP)

/-- If a vertex of `P` other than `b` is complete to `q` without `s`, but `a` is not complete to
`q`, then `P` contains a complete pair. The vertex `x` is the first vertex of `P` that is complete
to `q` without `s`. The path from `v` to `x` is even, so the path from `x` to `u` is odd and has an
internal vertex that is complete to `q` without `r`. The last such vertex is `y`. -/
private theorem exists_completePair (h : EvenHoleWithAntipath G P u v a b q r s) (hw : w ∈ P)
    (hwb : w ≠ b) (hc : VertexComplete G w ({z | z ∈ q} \ {s}))
    (ha : ¬ VertexComplete G a {z | z ∈ q}) :
    ∃ A x B y D, CompletePair G P q r s A x B y D := by
  obtain ⟨A, x, E, rfl, hx, hA⟩ := exists_split_first
    (Q := fun w => VertexComplete G w ({z | z ∈ q} \ {s})) ⟨w, hw, hc⟩
  have hP := h.isPathFrom
  have hbE : b ∈ E := by
    rcases E.eq_nil_or_concat' with rfl | ⟨E, e, rfl⟩
    · obtain rfl : x = b := by simpa using hP.getLast?_eq
      simp only [List.mem_append, List.mem_singleton] at hw
      exact (hw.elim (fun hwA => hA w hwA hc) hwb).elim
    · have hlast := hP.getLast?_eq
      rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat, Option.some_inj] at hlast
      simp [hlast]
  have hnd := List.nodup_append.mp hP.nodup
  have hxE : x ∉ E := (List.nodup_cons.mp hnd.2.1).1
  have hxP : x ∈ A ++ x :: E := by simp
  have hxq := h.complete_of_ne_last hxP (fun he => hxE (he ▸ hbE)) hx
  have haA : a ∈ A := by
    rcases A with _ | ⟨c, A⟩
    · obtain rfl : x = a := by simpa using hP.head?_eq
      exact absurd hxq ha
    · obtain rfl : c = a := by simpa using hP.head?_eq
      exact List.mem_cons_self
  have hodd : Odd A.length :=
    h.odd_length _ Set.sdiff_subset h.isAntipathFrom.connectedSet_sdiff_last v A x
      h.isPathFrom_left.isPathList (List.ne_nil_of_mem haA) (by simp) (by simp)
        (by simp only [List.mem_append, List.mem_cons]; tauto)
      h.right_complete hx hA
  obtain ⟨y', hy'E, hy'⟩ : ∃ y ∈ E, VertexComplete G y ({z | z ∈ q} \ {r}) := by
    by_contra! hno
    have hoddE := h.odd_length _ Set.sdiff_subset h.isAntipathFrom.connectedSet_sdiff_first x E u
      h.isPathFrom_right.isPathList (List.ne_nil_of_mem hbE) (by simp) (by simp)
        (by simp only [List.mem_append, List.mem_cons]; tauto)
      (hxq.mono Set.sdiff_subset) h.left_complete hno
    have hPodd := h.odd_pathLength
    simp only [pathLength, List.length_append, List.length_cons, Nat.odd_iff] at *
    omega
  obtain ⟨B, y, D, rfl, hy, hD⟩ := exists_split_last
    (Q := fun w => VertexComplete G w ({z | z ∈ q} \ {r})) ⟨y', hy'E, hy'⟩
  have hyP : y ∈ A ++ x :: (B ++ y :: D) := by simp
  exact ⟨A, x, B, y, D, rfl, hodd, hxq, h.complete_of_ne_first hyP
    (fun he => hnd.2.2 a haA y (by simp) he.symm) hy, hA, hD⟩

/-- Suppose that `P` contains no complete pair, in both directions. Then at most one vertex of `P`
is complete to `q` without `r` or to `q` without `s`, and such a vertex is adjacent to `u` or `v`.
-/
theorem subsingleton_of_no_completePair (h : EvenHoleWithAntipath G P u v a b q r s)
    (hno : ∀ A x B y D, ¬ CompletePair G P q r s A x B y D)
    (hno' : ∀ A x B y D, ¬ CompletePair G P.reverse q.reverse s r A x B y D) :
    {w | w ∈ P ∧ (VertexComplete G w ({z | z ∈ q} \ {s}) ∨
      VertexComplete G w ({z | z ∈ q} \ {r}))}.Subsingleton ∧
    ∀ w ∈ P, (VertexComplete G w ({z | z ∈ q} \ {s}) ∨ VertexComplete G w ({z | z ∈ q} \ {r})) →
      G.Adj w u ∨ G.Adj w v := by
  -- by symmetry, we may assume that `a` is not complete to `q`
  wlog ha : ¬ VertexComplete G a {z | z ∈ q} generalizing P u v a b q r s
  · have hb := fun hb => h.not_complete_ends (not_not.mp ha) hb
    obtain ⟨h1, h2⟩ := this h.reverse hno' (by simpa using hno) (by simpa using hb)
    simp only [List.mem_reverse] at h1 h2
    exact ⟨fun x hx y hy => h1 ⟨hx.1, hx.2.symm⟩ ⟨hy.1, hy.2.symm⟩,
      fun w hw hc => (h2 w hw hc.symm).symm⟩
  obtain ⟨haP, hbP⟩ := h.isPathFrom.ends_mem
  have hab := h.compl_adj_ends
  -- a vertex that is complete to `q` without `s` is `b`, and one that is complete to `q` without
  -- `r` is an end
  have h1 : ∀ w ∈ P, VertexComplete G w ({z | z ∈ q} \ {s}) → w = b := fun w hw hc => by
    by_contra hwb
    obtain ⟨A, x, B, y, D, hp⟩ := h.exists_completePair hw hwb hc ha
    exact hno A x B y D hp
  have h2 : ∀ w ∈ P, VertexComplete G w ({z | z ∈ q} \ {r}) → w = a ∨ w = b := fun w hw hc =>
    or_iff_not_imp_left.mpr fun hwa =>
      h1 w hw fun z hz => h.complete_of_ne_first hw hwa hc z hz.1
  have hends : ∀ w ∈ P, _ ∨ _ → w = a ∨ w = b := fun w hw =>
    Or.rec (fun hc => .inr (h1 w hw hc)) (h2 w hw)
  refine ⟨?_, fun w hw hc => (hends w hw hc).elim
    (fun he => .inr ((h.right_adj_iff w hw).mpr he).symm)
    fun he => .inl ((h.left_adj_iff w hw).mpr he).symm⟩
  -- it remains to show that not both `a` and `b` have one of the two properties
  suffices hnot : (VertexComplete G a ({z | z ∈ q} \ {s}) ∨
      VertexComplete G a ({z | z ∈ q} \ {r})) → ¬ (VertexComplete G b ({z | z ∈ q} \ {s}) ∨
      VertexComplete G b ({z | z ∈ q} \ {r})) by
    rintro x ⟨hx, hxc⟩ y ⟨hy, hyc⟩
    rcases hends x hx hxc with rfl | rfl <;> rcases hends y hy hyc with rfl | rfl
    exacts [rfl, (hnot hxc hyc).elim, (hnot hyc hxc).elim, rfl]
  intro hac hbc
  have hac := hac.resolve_left fun hc => hab.1 (h1 a haP hc)
  by_cases hb : VertexComplete G b ({z | z ∈ q} \ {r})
  · -- the condition `odd_length` on `P` contradicts the parity of `P`
    have hPeq := h.isPathFrom.eq_cons_interior_append hab.1
    have hodd := h.odd_length _ Set.sdiff_subset h.isAntipathFrom.connectedSet_sdiff_first a
      (interior P) b (hPeq ▸ h.isPathFrom.isPathList) (fun he => by
        have := h.four_le_length
        rw [hPeq, he] at this
        simp at this) (by simp [haP]) (by simp [hbP]) (fun w hw => interior_subset hw) hac hb
      fun w hw hc => by
        obtain ⟨hwP, hwa, hwb⟩ := h.isPathFrom.mem_interior_iff.mp hw
        exact (h2 w hwP hc).elim hwa hwb
    have hPodd := h.odd_pathLength
    rw [hPeq] at hPodd
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil, Nat.odd_iff]
      at hPodd hodd
    omega
  · exact h.false_of_complete_ends hac (hbc.resolve_right hb) ha
      fun hc => hb (hc.mono Set.sdiff_subset)

end EvenHoleWithAntipath

/-! ### Examples -/

/-- In the path `0 1 2` the vertex `2` is complete to `[1, 0]` without its last vertex. -/
example : CompleteToEither (SimpleGraph.fromRel fun x y : Fin 3 => y.val = x.val + 1) [1, 0] 2 :=
  Or.inl fun z hz => by
    obtain rfl := List.mem_singleton.mp hz
    simp

end PaperLib.PerfectGraph
