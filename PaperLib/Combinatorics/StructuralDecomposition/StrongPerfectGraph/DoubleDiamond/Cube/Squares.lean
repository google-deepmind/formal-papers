/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import Mathlib.Tactic.TypeStar

/-!
# Squares and square-connected pairs

A square in `(A, B)` is a hole `a₁-b₁-b₂-a₂-a₁` with `a₁, a₂ ∈ A` and `b₁, b₂ ∈ B`. This file lists
the edges and nonedges of a square, and its symmetries. An antisquare is a square of the complement,
so it is described by the opposite edges and nonedges.

The pair `(A, B)` is square-connected if squares cross every partition of `A` and every partition of
`B` into two nonempty sets. So for every property that some vertices of `A` have and others do not,
there is a square with `a₁` of the first kind and `a₂` of the second. Applied to a single vertex,
this gives every vertex of `A` a neighbour and a nonneighbour in `B`. A square-connected pair stays
square-connected when new vertices are added to `A` and `B`, as long as each of them is joined to an
old vertex of the same side by a square.

## Main results

* `isSquareIn_of_adj`, `isSquareIn_compl_of_adj`: squares and antisquares from their edges
* `SquareConnected.exists_square_left`, `SquareConnected.exists_square_right`: a square that crosses
  a property
* `SquareConnected.exists_square_of_mem`: every vertex of `A` is in a square
* `SquareConnected.extend`: adding vertices to a square-connected pair
* `IsCube.isSquareIn`: the square formed by an edge between `A` and `B` and one between `C` and `D`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V} {a₁ b₁ b₂ a₂ : V}

/-! ### One square -/

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₁` and `b₁` are adjacent. -/
theorem IsSquareIn.adj₁ (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : G.Adj a₁ b₁ := by
  simpa using h.isHoleList.adj_succ (i := 0) (by simp)

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `b₁` and `b₂` are adjacent. -/
theorem IsSquareIn.adj_right (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : G.Adj b₁ b₂ := by
  simpa using h.isHoleList.adj_succ (i := 1) (by simp)

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₁` and `b₂` are not adjacent. -/
theorem IsSquareIn.not_adj₁ (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : ¬ G.Adj a₁ b₂ := by
  simpa using (h.isHoleList.adj_getElem_iff (i := 0) (j := 2) (by simp) (by simp)).not

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₁` and `b₂` are distinct. -/
private theorem IsSquareIn.ne₁ (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : a₁ ≠ b₂ := by
  have h := h.isHoleList.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨-, h, -⟩, -⟩ := h
  exact h

/-- Reading a square backwards exchanges the two vertices on each side. -/
theorem IsSquareIn.reverse (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : IsSquareIn G A B a₂ b₂ b₁ a₁ :=
  ⟨by simpa using h.isHoleList.reverse, h.a₂_mem, h.a₁_mem, h.b₂_mem, h.b₁_mem⟩

/-- Starting a square on the other side exchanges the two sides. -/
theorem IsSquareIn.swap (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : IsSquareIn G B A b₁ a₁ a₂ b₂ :=
  ⟨by simpa using h.reverse.isHoleList.rotate 2, h.b₁_mem, h.b₂_mem, h.a₁_mem, h.a₂_mem⟩

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₂` and `b₂` are adjacent. -/
theorem IsSquareIn.adj₂ (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : G.Adj a₂ b₂ := h.reverse.adj₁

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₁` and `a₂` are adjacent. -/
theorem IsSquareIn.adj_left (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : G.Adj a₁ a₂ := h.swap.adj_right

/-- In a square `a₁-b₁-b₂-a₂-a₁`, the vertices `a₂` and `b₁` are not adjacent. -/
theorem IsSquareIn.not_adj₂ (h : IsSquareIn G A B a₁ b₁ b₂ a₂) : ¬ G.Adj a₂ b₁ := h.reverse.not_adj₁

/-- Four vertices with the edges and the nonedges of a square form a square. -/
theorem isSquareIn_of_adj (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h₁ : G.Adj a₁ b₁) (hb : G.Adj b₁ b₂) (h₂ : G.Adj a₂ b₂) (ha : G.Adj a₁ a₂)
    (hn₁ : ¬ G.Adj a₁ b₂) (hn₂ : ¬ G.Adj a₂ b₁) (hne₁ : a₁ ≠ b₂) (hne₂ : a₂ ≠ b₁) :
    IsSquareIn G A B a₁ b₁ b₂ a₂ :=
  ⟨isHoleList_four h₁ hb h₂.symm ha.symm hne₁ hne₂.symm hn₁ fun h => hn₂ h.symm, ha₁, ha₂, hb₁,
    hb₂⟩

/-- An antisquare `a₁-b₁-b₂-a₂-a₁` has the edge `a₁b₂` of `G`. -/
theorem IsSquareIn.adj_compl₁ (h : IsSquareIn Gᶜ A B a₁ b₁ b₂ a₂) : G.Adj a₁ b₂ :=
  not_not.mp fun hn => h.not_adj₁ ⟨h.ne₁, hn⟩

/-- An antisquare `a₁-b₁-b₂-a₂-a₁` has the edge `a₂b₁` of `G`. -/
theorem IsSquareIn.adj_compl₂ (h : IsSquareIn Gᶜ A B a₁ b₁ b₂ a₂) : G.Adj a₂ b₁ :=
  h.reverse.adj_compl₁

/-- Four vertices whose only edges are `a₁b₂` and `a₂b₁` form an antisquare `a₁-b₁-b₂-a₂-a₁`. -/
theorem isSquareIn_compl_of_adj (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h₁ : ¬ G.Adj a₁ b₁) (hb : ¬ G.Adj b₁ b₂) (h₂ : ¬ G.Adj a₂ b₂) (ha : ¬ G.Adj a₁ a₂)
    (hn₁ : G.Adj a₁ b₂) (hn₂ : G.Adj a₂ b₁) : IsSquareIn Gᶜ A B a₁ b₁ b₂ a₂ :=
  isSquareIn_of_adj ha₁ ha₂ hb₁ hb₂ ⟨fun h => ha (h ▸ hn₂.symm), h₁⟩ ⟨fun h => h₁ (h ▸ hn₁), hb⟩
    ⟨fun h => ha (h ▸ hn₁), h₂⟩ ⟨fun h => h₂ (h ▸ hn₁), ha⟩ (fun h => h.2 hn₁) (fun h => h.2 hn₂)
    hn₁.ne hn₂.ne

/-! ### Square-connected pairs -/

/-- If `(A, B)` is square-connected, then so is `(B, A)`. -/
theorem SquareConnected.symm (h : SquareConnected G A B) : SquareConnected G B A where
  nontrivial_left := h.nontrivial_right
  nontrivial_right := h.nontrivial_left
  exists_square_of_union_left X Y hXY hd hX hY :=
    have ⟨a₁, b₁, b₂, a₂, hsq, hb⟩ := h.exists_square_of_union_right X Y hXY hd hX hY
    ⟨b₁, a₁, a₂, b₂, hsq.swap, hb⟩
  exists_square_of_union_right X Y hXY hd hX hY :=
    have ⟨a₁, b₁, b₂, a₂, hsq, ha⟩ := h.exists_square_of_union_left X Y hXY hd hX hY
    ⟨b₁, a₁, a₂, b₂, hsq.swap, ha⟩

/-- Let `(A, B)` be square-connected. If some vertices of `A` have a property and others do not,
then there is a square `a₁-b₁-b₂-a₂-a₁` such that `a₁` has the property and `a₂` does not. -/
theorem SquareConnected.exists_square_left (h : SquareConnected G A B) {p : V → Prop}
    (h₁ : ∃ a ∈ A, p a) (h₂ : ∃ a ∈ A, ¬ p a) :
    ∃ a₁ b₁ b₂ a₂, IsSquareIn G A B a₁ b₁ b₂ a₂ ∧ p a₁ ∧ ¬ p a₂ := by
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁, ha₂⟩ := h.exists_square_of_union_left {a ∈ A | p a}
    {a ∈ A | ¬ p a} (by ext a; by_cases hpa : p a <;> simp [hpa])
    (Set.disjoint_left.mpr fun _ h h' => h'.2 h.2) h₁ h₂
  exact ⟨a₁, b₁, b₂, a₂, hsq, ha₁.2, ha₂.2⟩

/-- Let `(A, B)` be square-connected. If some vertices of `B` have a property and others do not,
then there is a square `a₁-b₁-b₂-a₂-a₁` such that `b₁` has the property and `b₂` does not. -/
theorem SquareConnected.exists_square_right (h : SquareConnected G A B) {p : V → Prop}
    (h₁ : ∃ b ∈ B, p b) (h₂ : ∃ b ∈ B, ¬ p b) :
    ∃ a₁ b₁ b₂ a₂, IsSquareIn G A B a₁ b₁ b₂ a₂ ∧ p b₁ ∧ ¬ p b₂ :=
  have ⟨b₁, a₁, a₂, b₂, hsq, hb₁, hb₂⟩ := h.symm.exists_square_left h₁ h₂
  ⟨a₁, b₁, b₂, a₂, hsq.swap, hb₁, hb₂⟩

/-- If `(A, B)` is square-connected, then every vertex of `A` is in a square. -/
theorem SquareConnected.exists_square_of_mem (h : SquareConnected G A B) {a : V} (ha : a ∈ A) :
    ∃ b₁ b₂ a₂, IsSquareIn G A B a b₁ b₂ a₂ := by
  obtain ⟨a', ha', hne⟩ := h.nontrivial_left.exists_ne a
  obtain ⟨_, b₁, b₂, a₂, hsq, rfl, -⟩ := h.exists_square_left (p := (· = a)) ⟨a, ha, rfl⟩
    ⟨a', ha', hne⟩
  exact ⟨b₁, b₂, a₂, hsq⟩

/-- A square-connected pair has a square. -/
theorem SquareConnected.exists_square (h : SquareConnected G A B) :
    ∃ a₁ b₁ b₂ a₂, IsSquareIn G A B a₁ b₁ b₂ a₂ :=
  have ⟨a, ha⟩ := h.nontrivial_left.nonempty
  ⟨a, h.exists_square_of_mem ha⟩

/-- If `(A, B)` is square-connected, then every vertex of `A` has a neighbour in `B`. -/
theorem SquareConnected.exists_adj (h : SquareConnected G A B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, G.Adj a b :=
  have ⟨b₁, _, _, hsq⟩ := h.exists_square_of_mem ha
  ⟨b₁, hsq.b₁_mem, hsq.adj₁⟩

/-- If `(A, B)` is square-connected, then every vertex of `A` has a nonneighbour in `B`. -/
theorem SquareConnected.exists_not_adj (h : SquareConnected G A B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b :=
  have ⟨_, b₂, _, hsq⟩ := h.exists_square_of_mem ha
  ⟨b₂, hsq.b₂_mem, hsq.not_adj₁⟩

/-- If `(A, B)` is square-connected and the graph is finite, then `B` is connected. If `P` were a
component of `B` with a vertex of `B` outside it, then some square would have an edge that leaves
`P`. -/
theorem SquareConnected.connectedSet_right (h : SquareConnected G A B) :
    ConnectedSet G B := by
  by_contra hcon
  obtain ⟨P, hP, ⟨x, hx⟩, y, hy, hyP⟩ := exists_isComponent_sdiff_nonempty hcon
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hb₁, hb₂⟩ := h.exists_square_right (p := (· ∈ P))
    ⟨x, hP.subset hx, hx⟩ ⟨y, hy, hyP⟩
  exact hb₂ (hP.mem_of_adj hb₁ hsq.b₂_mem hsq.adj_right)

/-- If `(A, B)` is antisquare-connected, then so is `(B, A)`. -/
theorem AntisquareConnected.symm (h : AntisquareConnected G A B) : AntisquareConnected G B A :=
  SquareConnected.symm h

/-- If `(A, B)` is antisquare-connected, then every vertex of `A` has a neighbour in `B`. -/
theorem AntisquareConnected.exists_adj (h : AntisquareConnected G A B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, G.Adj a b :=
  have ⟨_, b₂, _, hsq⟩ := SquareConnected.exists_square_of_mem h ha
  ⟨b₂, hsq.b₂_mem, hsq.adj_compl₁⟩

/-- If `(A, B)` is antisquare-connected, then every vertex of `A` has a nonneighbour in `B`. -/
theorem AntisquareConnected.exists_not_adj (h : AntisquareConnected G A B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b :=
  have ⟨b₁, _, _, hsq⟩ := SquareConnected.exists_square_of_mem h ha
  ⟨b₁, hsq.b₁_mem, hsq.adj₁.2⟩

/-- Let `A` be contained in `A'`, and suppose that squares of `(A, B)` cross every partition of `A`.
If every new vertex of `A'` is joined to a vertex of `A` by a square of `(A', B')`, then squares of
`(A', B')` cross every partition of `A'`. -/
private theorem exists_square_of_partition {A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B')
    (h : SquareConnected G A B)
    (hnew : ∀ x ∈ A' \ A, ∃ b₁ b₂, ∃ a ∈ A, IsSquareIn G A' B' x b₁ b₂ a) (X Y : Set V)
    (hXY : X ∪ Y = A') (hd : Disjoint X Y) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ a₁ b₁ b₂ a₂, IsSquareIn G A' B' a₁ b₁ b₂ a₂ ∧ a₁ ∈ X ∧ a₂ ∈ Y := by
  have hmem : ∀ x ∈ A', x ∉ X → x ∈ Y := fun x hx => (hXY ▸ hx : x ∈ X ∪ Y).resolve_left
  by_cases h₁ : ∃ a ∈ A, a ∈ X
  · by_cases h₂ : ∃ a ∈ A, a ∉ X
    · obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁, ha₂⟩ := h.exists_square_left h₁ h₂
      exact ⟨a₁, b₁, b₂, a₂, hsq.mono hA hB, ha₁, hmem a₂ (hA hsq.a₂_mem) ha₂⟩
    · -- all of `A` lies in `X`, so a vertex of `Y` is new
      push Not at h₂
      obtain ⟨y, hy⟩ := hY
      have hyX := Set.disjoint_right.mp hd hy
      obtain ⟨b₁, b₂, a, ha, hsq⟩ := hnew y ⟨hXY ▸ Or.inr hy, fun hyA => hyX (h₂ y hyA)⟩
      exact ⟨a, b₂, b₁, y, hsq.reverse, h₂ a ha, hy⟩
  · -- all of `A` lies in `Y`, so a vertex of `X` is new
    push Not at h₁
    obtain ⟨x, hx⟩ := hX
    obtain ⟨b₁, b₂, a, ha, hsq⟩ := hnew x ⟨hXY ▸ Or.inl hx, fun hxA => h₁ x hxA hx⟩
    exact ⟨x, b₁, b₂, a, hsq, hx, hmem a (hA ha) (h₁ a ha)⟩

/-- Let `(A, B)` be square-connected, and let `A'` and `B'` contain `A` and `B`. If every new vertex
is joined to an old vertex of its own side by a square of `(A', B')`, then `(A', B')` is
square-connected. -/
theorem SquareConnected.extend (h : SquareConnected G A B) {A' B' : Set V} (hA : A ⊆ A')
    (hB : B ⊆ B') (hA' : ∀ x ∈ A' \ A, ∃ b₁ b₂, ∃ a ∈ A, IsSquareIn G A' B' x b₁ b₂ a)
    (hB' : ∀ y ∈ B' \ B, ∃ a₁ a₂, ∃ b ∈ B, IsSquareIn G A' B' a₁ y b a₂) :
    SquareConnected G A' B' := by
  refine ⟨h.nontrivial_left.mono hA, h.nontrivial_right.mono hB,
    exists_square_of_partition hA hB h hA', fun X Y hXY hd hX hY => ?_⟩
  obtain ⟨b₁, a₁, a₂, b₂, hsq, hb₁, hb₂⟩ := exists_square_of_partition hB hA h.symm
    (fun y hy => have ⟨a₁, a₂, b, hb, hsq⟩ := hB' y hy; ⟨a₁, a₂, b, hb, hsq.swap⟩) X Y hXY hd hX hY
  exact ⟨a₁, b₁, b₂, a₂, hsq.swap, hb₁, hb₂⟩

/-- In a cube, an edge `ab` between `A` and `B` and an edge `cd` between `C` and `D` form the square
`a-b-d-c-a`. -/
theorem IsCube.isSquareIn {C D : Set V} (h : IsCube G A B C D) {a b c d : V} (ha : a ∈ A)
    (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D) (hab : G.Adj a b) (hcd : G.Adj c d) :
    IsSquareIn G (A ∪ C) (B ∪ D) a b d c :=
  isSquareIn_of_adj (Or.inl ha) (Or.inr hc) (Or.inl hb) (Or.inr hd) hab (h.complete_B_D hb hd) hcd
    (h.complete_A_C ha hc) (h.anticomplete_A_D ha hd) (h.anticomplete_B_C.symm hc hb)
    (h.disjoint_A_D.ne_of_mem ha hd) (h.disjoint_B_C.ne_of_mem hb hc).symm

end PaperLib.PerfectGraph
