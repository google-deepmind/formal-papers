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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.Squares
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.Tactic.TypeStar

/-!
# Paths beside squares

Let `f` be a path from `s` to `t` in a Berge graph `G`, and consider vertices off `f` that see at
most one end of `f` and no other vertex of it. This file gives two kinds of facts about such
vertices. The case where the vertex does see this end is `SeesOnly`.

The first kind is parity. Suppose `a` sees only `s` on `f`, and `b` sees only `t`. A path from `a`
to `b` whose interior vertices see nothing on `f` closes `f` to a hole. So the length of this path
has the same parity as the length of `f`. The lemmas below state this for paths of length one, two,
three and four.

The second kind is a prism. Let `a₁-b₁-b₂-a₂-a₁` be a square such that `a₁` and `a₂` see only `s` on
`f`, and `b₁` and `b₂` see only `t`. Then the paths `a₁-b₁`, `a₂-b₂` and `f` form a prism. If `G` is
in `F₅`, then it has no long prism, so `f` has length at most one.

## Main definitions

* `SeesNone`: a vertex off a list with no neighbour on it
* `SeesAtMost`: a vertex off a list with at most one given neighbour on it

## Main results

* `odd_pathLength_of_one_step`, `even_pathLength_of_two_step`, `odd_pathLength_of_three_step`,
  `even_pathLength_of_four_step`: the parity of a path `f`
* `IsSquareIn.isPrism`: the prism formed by a square and a path
* `pathLength_le_one_of_square`: in `F₅`, this path has length at most one
* `false_of_square_of_cons`, `false_of_square_of_cons_concat`: the same for paths that are longer by
  one or two vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S T : Set V} {f g : List V}
  {s t a b w w₁ w₂ w₃ a₁ a₂ b₁ b₂ : V}

/-! ### Vertices that see one vertex of a path, or none -/

/-- The vertex `a` is not on the list `f` and has no neighbour on it. -/
structure SeesNone (G : SimpleGraph V) (f : List V) (a : V) : Prop where
  /-- The vertex is not on the list. -/
  notMem : a ∉ f
  /-- There is no neighbour on the list. -/
  not_adj : ∀ x ∈ f, ¬ G.Adj a x

/-- The vertex `a` is not on the list `f` and has no neighbour on it other than `s`. -/
structure SeesAtMost (G : SimpleGraph V) (f : List V) (s a : V) : Prop where
  /-- The vertex is not on the list. -/
  notMem : a ∉ f
  /-- Every neighbour on the list is `s`. -/
  eq_of_adj : ∀ x ∈ f, G.Adj a x → x = s

/-- A neighbour `a` of `s` that sees at most `s` sees only `s`. -/
theorem SeesAtMost.seesOnly (h : SeesAtMost G f s a) (has : G.Adj a s) : SeesOnly G f s a :=
  ⟨h.notMem, fun x hx => ⟨h.eq_of_adj x hx, fun hxs => hxs ▸ has⟩⟩

/-- A nonneighbour `a` of `s` that sees at most `s` sees no vertex. -/
theorem SeesAtMost.seesNone (h : SeesAtMost G f s a) (has : ¬ G.Adj a s) : SeesNone G f a :=
  ⟨h.notMem, fun x hx hax => has (h.eq_of_adj x hx hax ▸ hax)⟩

/-- Seeing no vertex depends only on the vertices of the list. -/
theorem SeesNone.reverse (h : SeesNone G f a) : SeesNone G f.reverse a :=
  ⟨fun ha => h.notMem (List.mem_reverse.mp ha), fun x hx => h.not_adj x (List.mem_reverse.mp hx)⟩

/-- Seeing at most `s` depends only on the vertices of the list. -/
theorem SeesAtMost.reverse (h : SeesAtMost G f s a) : SeesAtMost G f.reverse s a :=
  ⟨fun ha => h.notMem (List.mem_reverse.mp ha), fun x hx => h.eq_of_adj x (List.mem_reverse.mp hx)⟩

/-- If `a` sees only `s` on `f`, and `w` is another vertex that is not adjacent to `a`, then `a`
sees only `s` on `f` together with `w`. -/
private theorem SeesOnly.insert (h : SeesOnly G f s a) (hs : s ∈ f) (haw : ¬ G.Adj a w)
    (hne : a ≠ w) (hg : ∀ x, x ∈ g ↔ x = w ∨ x ∈ f) : SeesOnly G g s a := by
  refine ⟨fun ha => ((hg a).mp ha).elim hne h.notMem, fun x hx => ?_⟩
  rcases (hg x).mp hx with rfl | hx
  · exact iff_of_false haw fun hxs => haw (hxs ▸ (h.adj_iff s hs).mpr rfl)
  · exact h.adj_iff x hx

/-- If `a` sees no vertex of `f`, and `w` is a neighbour of `a`, then `a` sees only `w` on `f`
together with `w`. -/
private theorem SeesNone.insert_of_adj (h : SeesNone G f a) (haw : G.Adj a w)
    (hg : ∀ x, x ∈ g ↔ x = w ∨ x ∈ f) : SeesOnly G g w a := by
  refine ⟨fun ha => ((hg a).mp ha).elim haw.ne h.notMem, fun x hx => ?_⟩
  rcases (hg x).mp hx with rfl | hx
  · exact iff_of_true haw rfl
  · exact iff_of_false (h.not_adj x hx) fun hxw => h.not_adj x hx (hxw ▸ haw)

/-- If `a` sees no vertex of `f`, and `w` is another vertex that is not adjacent to `a`, then `a`
sees no vertex of `f` together with `w`. -/
private theorem SeesNone.insert (h : SeesNone G f a) (haw : ¬ G.Adj a w) (hne : a ≠ w)
    (hg : ∀ x, x ∈ g ↔ x = w ∨ x ∈ f) : SeesNone G g a :=
  ⟨fun ha => ((hg a).mp ha).elim hne h.notMem, fun x hx => ((hg x).mp hx).elim
    (fun hxw => hxw ▸ haw) (h.not_adj x)⟩

/-! ### Parity -/

/-- Let `f` be a path from `s` to `t ≠ s` in a Berge graph, and let `ab` be an edge such that `a`
sees only `s` on `f` and `b` sees only `t`. Then `f` has odd length. -/
theorem odd_pathLength_of_one_step (hG : IsBerge G) (hf : IsPathFrom G f s t) (hst : s ≠ t)
    (ha : SeesOnly G f s a) (hb : SeesOnly G f t b) (hab : G.Adj a b) : Odd (pathLength f) :=
  odd_pathLength_of_two_attachments hG hf (hf.one_le_pathLength_of_ends_ne hst)
    hab ha.adj_iff hb.adj_iff

/-- Let `f` be a path from `s` to `t` in a Berge graph, and let `a-w-b` be a path such that `a`
sees only `s` on `f`, `b` sees only `t`, and `w` sees nothing. Then `f` has even length. -/
theorem even_pathLength_of_two_step (hG : IsBerge G) (hf : IsPathFrom G f s t)
    (ha : SeesOnly G f s a) (hb : SeesOnly G f t b) (hw : SeesNone G f w) (haw : G.Adj a w)
    (hwb : G.Adj w b) (hab : ¬ G.Adj a b) : Even (pathLength f) := by
  by_contra hodd
  obtain ⟨x, hx, hwx⟩ := exists_adj_of_odd_pathLength_of_two_attachments hG hf
    (Nat.not_even_iff_odd.mp hodd) hab ha.adj_iff hb.adj_iff haw.symm hwb
  exact hw.not_adj x hx hwx

/-- Let `f` be a path of odd length from `s` to `t` in a Berge graph, and let `a-w-b` be a path such
that `a` sees only `s` on `f` and `b` sees only `t`. Then `w` sees some vertex of `f`. -/
theorem not_seesNone_of_two_step (hG : IsBerge G) (hf : IsPathFrom G f s t)
    (hodd : Odd (pathLength f)) (ha : SeesOnly G f s a) (hb : SeesOnly G f t b) (haw : G.Adj a w)
    (hwb : G.Adj w b) (hab : ¬ G.Adj a b) : ¬ SeesNone G f w := fun hw =>
  Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_two_step hG hf ha hb hw haw hwb hab)

/-- Let `f` be a path from `s` to `t ≠ s` in a Berge graph, and let `a-w₁-w₂-b` be a path such that
`a` sees only `s` on `f`, `b` sees only `t`, and `w₁` and `w₂` see nothing. Then `f` has odd length.
-/
theorem odd_pathLength_of_three_step (hG : IsBerge G) (hf : IsPathFrom G f s t) (hst : s ≠ t)
    (ha : SeesOnly G f s a) (hb : SeesOnly G f t b) (hw₁ : SeesNone G f w₁)
    (hw₂ : SeesNone G f w₂) (haw : G.Adj a w₁) (hw : G.Adj w₁ w₂) (hwb : G.Adj w₂ b)
    (haw₂ : ¬ G.Adj a w₂) (hab : ¬ G.Adj a b) (hw₁b : ¬ G.Adj w₁ b) : Odd (pathLength f) := by
  have hne : a ≠ b := fun h => haw₂ (h ▸ hwb.symm)
  have hQ : IsPathFrom G [a, w₁, w₂, b] a b :=
      ⟨isPathList_four_iff.mpr ⟨haw, hw, hwb, haw₂, hab, hw₁b⟩, rfl, rfl⟩
  refine Nat.not_even_iff_odd.mp fun heven => ?_
  have h := (even_pathLength_iff_of_two_attachments hG hf hst hQ ha.adj_iff hb.adj_iff
    ?_).mp heven
  · exact (by decide : ¬ Even 3) h
  · intro y hy
    simp only [interior, List.tail_cons, List.dropLast_cons_cons, List.dropLast_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [hw₁.not_adj, hw₂.not_adj]

/-- Let `f` be a path from `s` to `t ≠ s` in a Berge graph, and let `a-w₁-w₂-w₃-b` be a path such
that `a` sees only `s` on `f`, `b` sees only `t`, and `w₁`, `w₂` and `w₃` see nothing. Then `f` has
even length. -/
theorem even_pathLength_of_four_step (hG : IsBerge G) (hf : IsPathFrom G f s t) (hst : s ≠ t)
    (ha : SeesOnly G f s a) (hb : SeesOnly G f t b) (hw₁ : SeesNone G f w₁)
    (hw₂ : SeesNone G f w₂) (hw₃ : SeesNone G f w₃) (haw : G.Adj a w₁) (hw₁₂ : G.Adj w₁ w₂)
    (hw₂₃ : G.Adj w₂ w₃) (hwb : G.Adj w₃ b) (haw₂ : ¬ G.Adj a w₂) (haw₃ : ¬ G.Adj a w₃)
    (hab : ¬ G.Adj a b) (hw₁₃ : ¬ G.Adj w₁ w₃) (hw₁b : ¬ G.Adj w₁ b) (hw₂b : ¬ G.Adj w₂ b) :
    Even (pathLength f) := by
  have hne : a ≠ b := fun h => haw₃ (h ▸ hwb.symm)
  have hQ : IsPathFrom G [a, w₁, w₂, w₃, b] a b := ⟨isPathList_five haw hw₁₂
    hw₂₃ hwb haw₂ haw₃ hab hw₁₃ hw₁b hw₂b, rfl, rfl⟩
  refine (even_pathLength_iff_of_two_attachments hG hf hst hQ ha.adj_iff hb.adj_iff
    ?_).mpr (by decide : Even 4)
  intro y hy
  simp only [interior, List.tail_cons, List.dropLast_cons_cons, List.dropLast_singleton,
    List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  exacts [hw₁.not_adj, hw₂.not_adj, hw₃.not_adj]

/-! ### Prisms -/

/-- Let `a₁-b₁-b₂-a₂-a₁` be a square and let `f` be a path from `s` to `t ≠ s`. If `a₁` and `a₂` see
only `s` on `f`, and `b₁` and `b₂` see only `t`, then the paths `a₁-b₁`, `a₂-b₂` and `f` form a
prism. -/
theorem IsSquareIn.isPrism (hsq : IsSquareIn G S T a₁ b₁ b₂ a₂) (hf : IsPathFrom G f s t)
    (hst : s ≠ t) (ha₁ : SeesOnly G f s a₁) (ha₂ : SeesOnly G f s a₂) (hb₁ : SeesOnly G f t b₁)
    (hb₂ : SeesOnly G f t b₂) :
    IsPrism G ![a₁, a₂, s] ![b₁, b₂, t] ![[a₁, b₁], [a₂, b₂], f] := by
  have hcross : ∀ {a b : V}, G.Adj a b → SeesOnly G f s a → SeesOnly G f t b →
      ∀ x ∈ [a, b], ∀ y ∈ f, (G.Adj x y ↔ (x = a ∧ y = s) ∨ (x = b ∧ y = t)) := by
    intro a b hab ha hb x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [ha.adj_iff y hy, hab.ne]
    · simp [hb.adj_iff y hy, hab.ne']
  refine isPrism_of_paths hsq.adj₁.ne hsq.adj₂.ne hst (isPathFrom_pair hsq.adj₁)
    (isPathFrom_pair hsq.adj₂) hf ?_ (hcross hsq.adj₁ ha₁ hb₁) (hcross hsq.adj₂ ha₂ hb₂)
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp [hsq.adj_left]
  · simp [hsq.not_adj₁, hsq.adj₁.ne, hsq.adj₂.ne']
  · simp [hsq.swap.not_adj₁, hsq.adj₁.ne', hsq.adj₂.ne]
  · simp [hsq.adj_right]

/-- Let `G` be in `F₅`, let `a₁-b₁-b₂-a₂-a₁` be a square, and let `f` be a path from `s` to `t ≠ s`.
If `a₁` and `a₂` see only `s` on `f`, and `b₁` and `b₂` see only `t`, then `f` has length at most
one. Otherwise there would be a long prism. -/
theorem pathLength_le_one_of_square (hG : InF5 G) (hsq : IsSquareIn G S T a₁ b₁ b₂ a₂)
    (hf : IsPathFrom G f s t) (hst : s ≠ t) (ha₁ : SeesOnly G f s a₁) (ha₂ : SeesOnly G f s a₂)
    (hb₁ : SeesOnly G f t b₁) (hb₂ : SeesOnly G f t b₂) : pathLength f ≤ 1 :=
  not_lt.mp fun h => hG.not_isLongPrism
    ⟨_, _, _, hsq.isPrism hf hst ha₁ ha₂ hb₁ hb₂, 2, h⟩

/-- Let `G` be in `F₅`, let `f` be a path from `s` to `t ≠ s`, and let `w` see only `s` on `f`. Then
there is no square `a₁-b₁-b₂-a₂-a₁` such that `b₁` and `b₂` see only `t` on `f` and not `w`, while
`a₁` and `a₂` are adjacent to `w` and see nothing on `f`. The path `w-f` would be too long. -/
theorem false_of_square_of_cons (hG : InF5 G) (hsq : IsSquareIn G S T a₁ b₁ b₂ a₂)
    (hf : IsPathFrom G f s t) (hst : s ≠ t) (hw : SeesOnly G f s w) (ha₁ : SeesNone G f a₁)
    (ha₂ : SeesNone G f a₂) (hb₁ : SeesOnly G f t b₁) (hb₂ : SeesOnly G f t b₂)
    (ha₁w : G.Adj a₁ w) (ha₂w : G.Adj a₂ w) (hb₁w : ¬ G.Adj b₁ w) (hb₂w : ¬ G.Adj b₂ w) :
    False := by
  have ht := hf.ends_mem.2
  have h := pathLength_le_one_of_square hG hsq
    (hf.cons_of_seesOnly hw) (fun h => hw.notMem (h ▸ ht))
    (ha₁.insert_of_adj ha₁w fun _ => List.mem_cons) (ha₂.insert_of_adj ha₂w fun _ => List.mem_cons)
    (hb₁.insert ht hb₁w (fun h => hsq.not_adj₂ (h ▸ ha₂w)) fun _ => List.mem_cons)
    (hb₂.insert ht hb₂w (fun h => hsq.not_adj₁ (h ▸ ha₁w)) fun _ => List.mem_cons)
  have h2 := hf.two_le_length_of_ends_ne hst
  rw [pathLength, List.length_cons] at h
  omega

/-- Let `G` be in `F₅`, and let `f` be a path from `s` to `t`. Let `w₁` see only `s` on `f`, let
`w₂` see only `t`, and let `w₁` and `w₂` be nonadjacent. Then there is no square `a₁-b₁-b₂-a₂-a₁`
whose vertices see nothing on `f`, such that `a₁` and `a₂` are adjacent to `w₁` and not to `w₂`,
while `b₁` and `b₂` are adjacent to `w₂` and not to `w₁`. The path `w₁-f-w₂` would be too long. -/
theorem false_of_square_of_cons_concat (hG : InF5 G) (hsq : IsSquareIn G S T a₁ b₁ b₂ a₂)
    (hf : IsPathFrom G f s t) (hw₁ : SeesOnly G f s w₁) (hw₂ : SeesOnly G f t w₂)
    (hw : ¬ G.Adj w₁ w₂) (ha₁ : SeesNone G f a₁) (ha₂ : SeesNone G f a₂) (hb₁ : SeesNone G f b₁)
    (hb₂ : SeesNone G f b₂) (ha₁w : G.Adj a₁ w₁) (ha₂w : G.Adj a₂ w₁) (hb₁w : G.Adj b₁ w₂)
    (hb₂w : G.Adj b₂ w₂) (ha₁w' : ¬ G.Adj a₁ w₂) (ha₂w' : ¬ G.Adj a₂ w₂) (hb₁w' : ¬ G.Adj b₁ w₁)
    (hb₂w' : ¬ G.Adj b₂ w₁) : False := by
  obtain ⟨hs, ht⟩ := hf.ends_mem
  have hmem : ∀ x, x ∈ f ++ [w₂] ↔ x = w₂ ∨ x ∈ f := fun x => by simp [or_comm]
  exact false_of_square_of_cons hG hsq (hf.concat ((hw₂.adj_iff t ht).mpr rfl) hw₂.notMem
      fun x hx hxt h => hxt ((hw₂.adj_iff x hx).mp h)) (fun h => hw₂.notMem (h ▸ hs))
    (hw₁.insert hs hw (fun h => hb₁w' (h ▸ hb₁w)) hmem)
    (ha₁.insert ha₁w' (fun h => hsq.not_adj₁ (h ▸ hb₂w.symm)) hmem)
    (ha₂.insert ha₂w' (fun h => hsq.not_adj₂ (h ▸ hb₁w.symm)) hmem)
    (hb₁.insert_of_adj hb₁w hmem) (hb₂.insert_of_adj hb₂w hmem) ha₁w ha₂w hb₁w' hb₂w'

/-! ### Examples -/

section Examples

/-- On the path `0-1-2-3`, the vertex `0` sees no vertex of the list `[2, 3]`. -/
example : SeesNone (SimpleGraph.pathGraph 4) [2, 3] 0 :=
  ⟨by decide, by simp [SimpleGraph.pathGraph_adj]⟩

/-- On the path `0-1-2-3`, the vertex `0` sees at most `2` on the list `[2, 3]`. -/
example : SeesAtMost (SimpleGraph.pathGraph 4) [2, 3] 2 0 :=
  ⟨by decide, by simp [SimpleGraph.pathGraph_adj]⟩

end Examples

end PaperLib.PerfectGraph
