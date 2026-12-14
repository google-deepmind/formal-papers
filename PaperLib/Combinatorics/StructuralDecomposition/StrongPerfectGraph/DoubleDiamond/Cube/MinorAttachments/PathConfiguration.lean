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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CyclicHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A smallest counterexample is a path

This file sets up the proof that minor vertices attach to two sides of a cube. It collects facts
about squares and square-connected pairs, defines a set with spread attachments, and shows that a
smallest such set is a path `f₁-⋯-f_k` whose first vertex alone sees `A` and whose last vertex alone
sees `D`. It then rules out the first case for the attachments of the path, for even `k` and for odd
`k` with `f₁` complete to `A`.

## Main definitions

* `HasSpreadAttachments`: a connected set of minor vertices whose attachments lie in none of the
  four allowed unions
* `PathConfig`: the path form of a smallest set with spread attachments

## Main results

* `exists_pathConfig`: a smallest set with spread attachments is a path
* `meets_diagonal`: spread attachments meet `A` and `D`, or `B` and `C`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ## Squares -/

private theorem isSquare_mono {G : SimpleGraph V} {S S' T T' : Set V} {a₁ b₁ b₂ a₂ : V}
    (hS : S ⊆ S') (hT : T ⊆ T') (h : IsSquare G S T a₁ b₁ b₂ a₂) :
    IsSquare G S' T' a₁ b₁ b₂ a₂ :=
  ⟨h.isHoleList, hS h.a₁_mem, hS h.a₂_mem, hT h.b₁_mem, hT h.b₂_mem⟩

/-- A square `a₁-b₁-b₂-a₂-a₁` read backwards is again a square. -/
theorem isSquare_rev {G : SimpleGraph V} {S T : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G S T a₁ b₁ b₂ a₂) : IsSquare G S T a₂ b₂ b₁ a₁ := by
  refine ⟨?_, h.a₂_mem, h.a₁_mem, h.b₂_mem, h.b₁_mem⟩
  have := isHoleList_reverse h.isHoleList
  simpa using this

/-- The `T`-side twin: a square of `(S,T)` is a square of `(T,S)` after rotating by two. -/
private theorem isSquare_swap {G : SimpleGraph V} {S T : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G S T a₁ b₁ b₂ a₂) : IsSquare G T S b₂ a₂ a₁ b₁ := by
  refine ⟨?_, h.b₂_mem, h.b₁_mem, h.a₂_mem, h.a₁_mem⟩
  have := isHoleList_rotate h.isHoleList 2
  simpa [List.rotate_eq_drop_append_take] using this

private theorem squareConnected_symm {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) : SquareConnected G T S := by
  obtain ⟨⟨hS, hT⟩, hA, hB⟩ := h
  refine ⟨⟨hT, hS⟩, ?_, ?_⟩
  · intro X Y hXY hdisj hX hY
    obtain ⟨a₁, b₁, b₂, a₂, hsq, hb₁, hb₂⟩ :=
      hB Y X (by rw [Set.union_comm]; exact hXY) hdisj.symm hY hX
    exact ⟨b₂, a₂, a₁, b₁, isSquare_swap hsq, hb₂, hb₁⟩
  · intro X Y hXY hdisj hX hY
    obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁, ha₂⟩ :=
      hA Y X (by rw [Set.union_comm]; exact hXY) hdisj.symm hY hX
    exact ⟨b₂, a₂, a₁, b₁, isSquare_swap hsq, ha₂, ha₁⟩

/-- A partition of `S` into `P ∩ S` and `S \ P` yields a square crossing it. -/
theorem exists_square_cross_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) (P : Set V)
    (hP : (S ∩ P).Nonempty) (hQ : (S \ P).Nonempty) :
    ∃ a₁ b₁ b₂ a₂, IsSquare G S T a₁ b₁ b₂ a₂ ∧ a₁ ∈ P ∧ a₂ ∉ P := by
  obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ :=
    h.2.1 (S ∩ P) (S \ P)
      (by ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
      (by rw [Set.disjoint_left]; rintro u ⟨-, hu⟩ ⟨-, hu'⟩; exact hu' hu)
      hP hQ
  exact ⟨a₁, b₁, b₂, a₂, hsq, h1.2, h2.2⟩

/-- If `(S, T)` is square-connected and `P` splits `T` into two nonempty parts, then some square has
`b₁ ∈ P` and `b₂ ∉ P`. -/
theorem exists_square_cross_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) (P : Set V)
    (hP : (T ∩ P).Nonempty) (hQ : (T \ P).Nonempty) :
    ∃ a₁ b₁ b₂ a₂, IsSquare G S T a₁ b₁ b₂ a₂ ∧ b₁ ∈ P ∧ b₂ ∉ P := by
  obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ :=
    h.2.2 (T ∩ P) (T \ P)
      (by ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
      (by rw [Set.disjoint_left]; rintro u ⟨-, hu⟩ ⟨-, hu'⟩; exact hu' hu)
      hP hQ
  exact ⟨a₁, b₁, b₂, a₂, hsq, h1.2, h2.2⟩

/-- Every vertex of `S` sits in a square, as its first corner. -/
theorem exists_square_of_mem_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {s : V} (hs : s ∈ S) :
    ∃ b₁ b₂ a₂, IsSquare G S T s b₁ b₂ a₂ := by
  obtain ⟨u, hu, v, hv, huv⟩ := h.1.1
  have hQ : (S \ {s}).Nonempty := by
    by_cases hus : u = s
    · exact ⟨v, hv, fun hv' => huv (hus.trans (Set.mem_singleton_iff.mp hv').symm)⟩
    · exact ⟨u, hu, fun hu' => hus (Set.mem_singleton_iff.mp hu')⟩
  obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ :=
    exists_square_cross_left h {s} ⟨s, hs, rfl⟩ hQ
  rw [Set.mem_singleton_iff] at h1
  exact ⟨b₁, b₂, a₂, h1 ▸ hsq⟩

private theorem exists_square_of_mem_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {t : V} (ht : t ∈ T) :
    ∃ a₁ b₂ a₂, IsSquare G S T a₁ t b₂ a₂ := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left (squareConnected_symm h) ht
  exact ⟨b₁, a₂, b₂, isSquare_rev (isSquare_swap hsq)⟩

/-- Every vertex of `S` has a neighbour in `T`. -/
theorem exists_adj_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {s : V} (hs : s ∈ S) : ∃ t ∈ T, G.Adj s t := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left h hs
  exact ⟨b₁, hsq.b₁_mem, (square_adj hsq).1⟩

/-- Every vertex of `S` has a non-neighbour in `T`. -/
theorem exists_not_adj_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {s : V} (hs : s ∈ S) : ∃ t ∈ T, ¬ G.Adj s t := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left h hs
  obtain ⟨-, -, -, -, h, -⟩ := square_adj hsq
  exact ⟨b₂, hsq.b₂_mem, h⟩

/-- If `(S, T)` is square-connected, every vertex of `T` has a neighbour in `S`. -/
theorem exists_adj_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {t : V} (ht : t ∈ T) : ∃ s ∈ S, G.Adj t s :=
  exists_adj_right (squareConnected_symm h) ht

/-- If `(S, T)` is square-connected, every vertex of `T` has a nonneighbour in `S`. -/
theorem exists_not_adj_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {t : V} (ht : t ∈ T) : ∃ s ∈ S, ¬ G.Adj t s :=
  exists_not_adj_right (squareConnected_symm h) ht

/-! ## Adjoining one new vertex to each side of a square-connected pair -/

/-- If `X ∪ Y = S ∪ {x}`, then `S ∩ X` and `S ∩ Y` together cover `S`. -/
private theorem inter_union_inter_eq {S X Y : Set V} {x : V} (hXY : X ∪ Y = S ∪ {x}) :
    S ∩ X ∪ S ∩ Y = S := by
  rw [← Set.inter_union_distrib_left, hXY]
  exact Set.inter_eq_left.mpr Set.subset_union_left

/-- Let `X ∪ Y = S ∪ {x}` with `Y` nonempty. Then `Y` meets `S`, or else `S ⊆ X` and `x ∈ Y`. -/
private theorem partition_cases {S X Y : Set V} {x : V} (hXY : X ∪ Y = S ∪ {x})
    (hY : Y.Nonempty) : (S ∩ Y).Nonempty ∨ (S ⊆ X ∧ x ∈ Y) := by
  by_cases hSY : (S ∩ Y).Nonempty
  · exact Or.inl hSY
  right
  refine ⟨fun s hs => ?_, ?_⟩
  · have : s ∈ X ∪ Y := by rw [hXY]; exact Or.inl hs
    rcases this with h' | h'
    · exact h'
    · exact absurd ⟨s, hs, h'⟩ hSY
  · obtain ⟨u, hu⟩ := hY
    have : u ∈ S ∪ {x} := by rw [← hXY]; exact Or.inr hu
    rcases this with h' | h'
    · exact absurd ⟨u, h', hu⟩ hSY
    · exact (Set.mem_singleton_iff.mp h') ▸ hu

/-- Let `(S, T)` be square-connected. If some square of `(S ∪ {x}, T ∪
{y})` has `x` as first corner and its other `S`-corner in `S`, and some square has `y` as second
corner and its other `T`-corner in `T`, then `(S ∪ {x}, T ∪ {y})` is square-connected. -/
theorem squareConnected_adjoin_both {G : SimpleGraph V} {S T : Set V} {x y : V}
    (h : SquareConnected G S T)
    (hcrossS : ∃ b₁ b₂ a₂, IsSquare G (S ∪ {x}) (T ∪ {y}) x b₁ b₂ a₂ ∧ a₂ ∈ S)
    (hcrossT : ∃ a₁ b₂ a₂, IsSquare G (S ∪ {x}) (T ∪ {y}) a₁ y b₂ a₂ ∧ b₂ ∈ T) :
    SquareConnected G (S ∪ {x}) (T ∪ {y}) := by
  obtain ⟨cb₁, cb₂, ca₂, hcS, hca₂⟩ := hcrossS
  obtain ⟨da₁, db₂, da₂, hcT, hdb₂⟩ := hcrossT
  have hmono : ∀ {a₁ b₁ b₂ a₂ : V}, IsSquare G S T a₁ b₁ b₂ a₂ →
      IsSquare G (S ∪ {x}) (T ∪ {y}) a₁ b₁ b₂ a₂ :=
    fun hsq => isSquare_mono Set.subset_union_left Set.subset_union_left hsq
  refine ⟨⟨h.1.1.mono Set.subset_union_left, h.1.2.mono Set.subset_union_left⟩, ?_, ?_⟩
  · -- partitions of `S ∪ {x}`
    intro X Y hXY hdisj hX hY
    rcases partition_cases hXY hY with hSY | ⟨hSX, hxY⟩
    · rcases partition_cases ((Set.union_comm Y X).trans hXY) hX with hSX | ⟨hSY, hxX⟩
      · obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ := h.2.1 (S ∩ X) (S ∩ Y) (inter_union_inter_eq hXY)
          (hdisj.mono Set.inter_subset_right Set.inter_subset_right) hSX hSY
        exact ⟨a₁, b₁, b₂, a₂, hmono hsq, h1.2, h2.2⟩
      · exact ⟨x, cb₁, cb₂, ca₂, hcS, hxX, hSY hca₂⟩
    · exact ⟨ca₂, cb₂, cb₁, x, isSquare_rev hcS, hSX hca₂, hxY⟩
  · -- partitions of `T ∪ {y}`
    intro X Y hXY hdisj hX hY
    rcases partition_cases hXY hY with hTY | ⟨hTX, hyY⟩
    · rcases partition_cases ((Set.union_comm Y X).trans hXY) hX with hTX | ⟨hTY, hyX⟩
      · obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ := h.2.2 (T ∩ X) (T ∩ Y) (inter_union_inter_eq hXY)
          (hdisj.mono Set.inter_subset_right Set.inter_subset_right) hTX hTY
        exact ⟨a₁, b₁, b₂, a₂, hmono hsq, h1.2, h2.2⟩
      · exact ⟨da₁, y, db₂, da₂, hcT, hyX, hTY hdb₂⟩
    · exact ⟨da₂, db₂, y, da₁, isSquare_rev hcT, hTX hdb₂, hyY⟩

/-! ## Elementary complement bookkeeping -/

/-- Two distinct vertices that are not adjacent in `Gᶜ` are adjacent in `G`. -/
theorem adj_of_not_adj_compl {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    (h : ¬ Gᶜ.Adj u v) : G.Adj u v := by
  simp only [SimpleGraph.compl_adj, not_and, not_not] at h
  exact h hne

/-- Two vertices adjacent in `Gᶜ` are not adjacent in `G`. -/
theorem not_adj_of_compl_adj {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) : ¬ G.Adj u v := by
  simp only [SimpleGraph.compl_adj] at h
  exact h.2

/-! ## The `(A,B,C,D) ↦ (B,A,D,C)` symmetry of a cube -/

/-- The union `B ∪ A ∪ D ∪ C` equals `A ∪ B ∪ C ∪ D`. -/
theorem union4_swap (A B C D : Set V) : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := by
  ext u; simp only [Set.mem_union]; tauto

private theorem cube_swap {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    IsCube G B A D C := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := h
  exact ⟨⟨⟨dAB.symm, dBD, dBC, dAD, dAC, dCD.symm⟩, nB, nA, nD, nC⟩,
    ⟨cBD, cAC, aBC, aAD⟩, squareConnected_symm sAB, squareConnected_symm sCD⟩

/-- If `(A, B, C, D)` is a maximal cube, so is `(B, A, D, C)`. -/
theorem maximalCube_swap_pairs {G : SimpleGraph V} {A B C D : Set V} (h : MaximalCube G A B C D) :
    MaximalCube G B A D C := by
  refine ⟨cube_swap h.1, ?_⟩
  intro A' B' C' D' hcube hBA' hAB' hDC' hCD'
  obtain ⟨e1, e2, e3, e4⟩ := h.2 B' A' D' C' (cube_swap hcube) hAB' hBA' hCD' hDC'
  exact ⟨e2, e1, e4, e3⟩

/-- A minor vertex for `(A, B, C, D)` is minor for `(B, A, D, C)`. -/
theorem minorForCube_swap {G : SimpleGraph V} {A B C D : Set V} {v : V}
    (h : MinorForCube G A B C D v) : MinorForCube G B A D C v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hU : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := union4_swap A B C D
  have hBA : B ∪ A = A ∪ B := Set.union_comm B A
  have hDC : D ∪ C = C ∪ D := Set.union_comm D C
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]; exact h1
  · rw [hU, hBA, hDC]
    rcases h2 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [hU]
    exact h3.symm

/-! ## The bad sets -/

/-- `F` is a connected set of minor vertices outside the cube whose attachments lie in none of `A ∪
B`, `C ∪ D`, `A ∪ C` and `B ∪ D`. -/
@[expose] def HasSpreadAttachments (G : SimpleGraph V) (A B C D F : Set V) : Prop :=
  F ⊆ (A ∪ B ∪ C ∪ D)ᶜ ∧ ConnectedSet G F ∧
    (∀ v ∈ F, MinorForCube G A B C D v) ∧
    ¬ (attachments G F (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
       attachments G F (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
       attachments G F (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
       attachments G F (A ∪ B ∪ C ∪ D) ⊆ B ∪ D)

/-- Spread attachments for `(A, B, C, D)` are spread attachments for `(B, A, D, C)`. -/
theorem hasSpreadAttachments_swap {G : SimpleGraph V} {A B C D F : Set V} (h : HasSpreadAttachments
    G A B C D F) :
    HasSpreadAttachments G B A D C F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hU : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := union4_swap A B C D
  have hBA : B ∪ A = A ∪ B := Set.union_comm B A
  have hDC : D ∪ C = C ∪ D := Set.union_comm D C
  refine ⟨by rw [hU]; exact h1, h2, fun v hv => minorForCube_swap (h3 v hv), ?_⟩
  rw [hU, hBA, hDC]
  intro hc
  refine h4 ?_
  rcases hc with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- If `F` has spread attachments, then its attachments meet both `A` and `D`, or both `B` and `C`.
The symmetry `(A, B, C, D) ↦ (B, A, D, C)` exchanges the two cases. -/
theorem meets_diagonal {G : SimpleGraph V} {A B C D F : Set V} (h : HasSpreadAttachments G A B C
    D F) :
    ((∃ x ∈ attachments G F (A ∪ B ∪ C ∪ D), x ∈ A) ∧
        (∃ y ∈ attachments G F (A ∪ B ∪ C ∪ D), y ∈ D)) ∨
      ((∃ x ∈ attachments G F (A ∪ B ∪ C ∪ D), x ∈ B) ∧
        (∃ y ∈ attachments G F (A ∪ B ∪ C ∪ D), y ∈ C)) := by
  obtain ⟨-, -, -, h4⟩ := h
  set X := attachments G F (A ∪ B ∪ C ∪ D) with hXdef
  have hXK : ∀ x ∈ X, x ∈ A ∪ B ∪ C ∪ D := fun x hx => hx.1
  have e1 : ¬ (X ⊆ A ∪ B) := fun hh => h4 (Or.inl hh)
  have e2 : ¬ (X ⊆ C ∪ D) := fun hh => h4 (Or.inr (Or.inl hh))
  have e3 : ¬ (X ⊆ A ∪ C) := fun hh => h4 (Or.inr (Or.inr (Or.inl hh)))
  have e4 : ¬ (X ⊆ B ∪ D) := fun hh => h4 (Or.inr (Or.inr (Or.inr hh)))
  rw [Set.not_subset] at e1 e2 e3 e4
  obtain ⟨u1, hu1, hu1'⟩ := e1
  obtain ⟨u2, hu2, hu2'⟩ := e2
  obtain ⟨u3, hu3, hu3'⟩ := e3
  obtain ⟨u4, hu4, hu4'⟩ := e4
  have d1 : (∃ x ∈ X, x ∈ C) ∨ (∃ x ∈ X, x ∈ D) := by
    rcases hXK u1 hu1 with (h' | h') | h'
    · rcases h' with h' | h'
      · exact absurd (Or.inl h') hu1'
      · exact absurd (Or.inr h') hu1'
    · exact Or.inl ⟨u1, hu1, h'⟩
    · exact Or.inr ⟨u1, hu1, h'⟩
  have d2 : (∃ x ∈ X, x ∈ A) ∨ (∃ x ∈ X, x ∈ B) := by
    rcases hXK u2 hu2 with (h' | h') | h'
    · rcases h' with h' | h'
      · exact Or.inl ⟨u2, hu2, h'⟩
      · exact Or.inr ⟨u2, hu2, h'⟩
    · exact absurd (Or.inl h') hu2'
    · exact absurd (Or.inr h') hu2'
  have d3 : (∃ x ∈ X, x ∈ B) ∨ (∃ x ∈ X, x ∈ D) := by
    rcases hXK u3 hu3 with (h' | h') | h'
    · rcases h' with h' | h'
      · exact absurd (Or.inl h') hu3'
      · exact Or.inl ⟨u3, hu3, h'⟩
    · exact absurd (Or.inr h') hu3'
    · exact Or.inr ⟨u3, hu3, h'⟩
  have d4 : (∃ x ∈ X, x ∈ A) ∨ (∃ x ∈ X, x ∈ C) := by
    rcases hXK u4 hu4 with (h' | h') | h'
    · rcases h' with h' | h'
      · exact Or.inl ⟨u4, hu4, h'⟩
      · exact absurd (Or.inl h') hu4'
    · exact Or.inr ⟨u4, hu4, h'⟩
    · exact absurd (Or.inr h') hu4'
  by_cases hA : ∃ x ∈ X, x ∈ A
  · by_cases hD : ∃ y ∈ X, y ∈ D
    · exact Or.inl ⟨hA, hD⟩
    · rcases d3 with hB | hD'
      · rcases d1 with hC | hD'
        · exact Or.inr ⟨hB, hC⟩
        · exact absurd hD' hD
      · exact absurd hD' hD
  · rcases d2 with hA' | hB
    · exact absurd hA' hA
    · rcases d4 with hA' | hC
      · exact absurd hA' hA
      · exact Or.inr ⟨hB, hC⟩

/-! ## List surgery -/

/-- A vertex lies in `l.dropLast` exactly when it is `l[i]` for some `i` with `i + 1 < l.length`. -/
theorem mem_dropLast_iff_exists_getElem {l : List V} {x : V} :
    x ∈ l.dropLast ↔ ∃ (i : ℕ) (h : i < l.length), i + 1 < l.length ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hl : l.dropLast.length = l.length - 1 := by simp
    rw [hl] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, hi2, rfl⟩
    exact ⟨i, by simp only [List.length_dropLast]; omega, by simp⟩

/-- A vertex lies in `l.tail` exactly when it is `l[i]` for some `i ≥ 1`. -/
theorem mem_tail_iff_exists_getElem {l : List V} {x : V} :
    x ∈ l.tail ↔ ∃ (i : ℕ) (h : i < l.length), 1 ≤ i ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hl : l.tail.length = l.length - 1 := by simp
    rw [hl] at hi
    exact ⟨i + 1, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, hi1, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact ⟨j, by simp only [List.length_tail]; omega, by simp⟩

private theorem mem_drop_iff {l : List V} {m : ℕ} {x : V} :
    x ∈ l.drop m ↔ ∃ (i : ℕ) (h : i < l.length), m ≤ i ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_drop] at hi
    exact ⟨m + i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, hmi, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
    exact ⟨j, by simp only [List.length_drop]; omega, by simp⟩

/-- A vertex lies in `l.take m` exactly when it is `l[i]` for some `i < m`. -/
theorem mem_take_iff {l : List V} {m : ℕ} {x : V} :
    x ∈ l.take m ↔ ∃ (i : ℕ) (h : i < l.length), i < m ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_take] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, him, rfl⟩
    exact ⟨i, by simp only [List.length_take]; omega, by simp⟩

/-- If `i + 1 < l.length`, then `l[i]` lies in `l.dropLast`. -/
theorem getElem_mem_dropLast {l : List V} {i : ℕ} (h : i < l.length) (h2 : i + 1 < l.length) :
    l[i]'h ∈ l.dropLast := mem_dropLast_iff_exists_getElem.mpr ⟨i, h, h2, rfl⟩

/-- If `1 ≤ i`, then `l[i]` lies in `l.tail`. -/
theorem getElem_mem_tail {l : List V} {i : ℕ} (h : i < l.length) (h1 : 1 ≤ i) :
    l[i]'h ∈ l.tail := mem_tail_iff_exists_getElem.mpr ⟨i, h, h1, rfl⟩

/-- Entry `k` of the interior of `p` is entry `k + 1` of `p`. -/
theorem interior_getElem (p : List V) (k : ℕ) (hk : k < (interior p).length) :
    (interior p)[k]'hk = p[k + 1]'(by
      have := length_interior p; omega) := by
  have h := List.getElem_of_eq (interior_eq_drop_take p) hk
  rw [h]
  simp

/-! ## A minimal path from `A` to `D` outside the cube -/

/-- A path `f` outside the cube, with vertices `a ∈ A` and `d ∈ D`, such that `a` is adjacent only
to the first vertex of `f`, `d` only to the last, the first vertex is the only one with a neighbour
in `A`, the last is the only one with a neighbour in `D`, all vertices are minor, and the
attachments of `f` without its last vertex, and of `f` without its first vertex, lie in two sides of
the cube. -/
structure PathConfig (G : SimpleGraph V) (A B C D : Set V) (f : List V) (a d : V) : Prop where
  /-- The list `f` is a path. -/
  path : IsPathList G f
  /-- The path has at least two vertices. -/
  len : 2 ≤ f.length
  /-- The path avoids the cube. -/
  outside : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D
  /-- The vertex `a` lies in `A`. -/
  a_mem_A : a ∈ A
  /-- The vertex `d` lies in `D`. -/
  d_mem_D : d ∈ D
  /-- The only neighbour of `a` on the path is its first vertex. -/
  adj_a_iff : ∀ (i : ℕ) (hi : i < f.length), G.Adj a (f[i]'hi) ↔ i = 0
  /-- The only neighbour of `d` on the path is its last vertex. -/
  adj_d_iff : ∀ (i : ℕ) (hi : i < f.length), G.Adj d (f[i]'hi) ↔ i = f.length - 1
  /-- Only the first vertex of the path has a neighbour in `A`. -/
  eq_zero_of_adj_A : ∀ (i : ℕ) (hi : i < f.length), (∃ x ∈ A, G.Adj x (f[i]'hi)) → i = 0
  /-- Only the last vertex of the path has a neighbour in `D`. -/
  eq_length_sub_one_of_adj_D : ∀ (i : ℕ) (hi : i < f.length),
    (∃ x ∈ D, G.Adj x (f[i]'hi)) → i = f.length - 1
  /-- Every vertex of the path is minor for the cube. -/
  minor : ∀ z ∈ f, MinorForCube G A B C D z
  /-- The attachments of the path without its last vertex lie in `A ∪ B` or in `A ∪ C`. -/
  attachments_dropLast_subset :
    attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
      attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C
  /-- The attachments of the path without its first vertex lie in `B ∪ D` or in `C ∪ D`. -/
  attachments_tail_subset :
    attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D ∨
      attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D

/-- Let `A, B, C, D` be pairwise disjoint, apart from `B` and `C`. A set that meets both `A` and `D`
lies in none of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`. -/
private theorem not_local_of_mem_A_of_mem_D {A B C D X : Set V} (dAB : Disjoint A B)
    (dAC : Disjoint A C) (dAD : Disjoint A D) (dBD : Disjoint B D) (dCD : Disjoint C D)
    {x y : V} (hxX : x ∈ X) (hyX : y ∈ X) (hx : x ∈ A) (hy : y ∈ D) :
    ¬ (X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D) := by
  rintro (h | h | h | h)
  · rcases h hyX with h' | h'
    · exact Set.disjoint_left.mp dAD h' hy
    · exact Set.disjoint_left.mp dBD h' hy
  · rcases h hxX with h' | h'
    · exact Set.disjoint_left.mp dAC hx h'
    · exact Set.disjoint_left.mp dAD hx h'
  · rcases h hyX with h' | h'
    · exact Set.disjoint_left.mp dAD h' hy
    · exact Set.disjoint_left.mp dCD h' hy
  · rcases h hxX with h' | h'
    · exact Set.disjoint_left.mp dAB hx h'
    · exact Set.disjoint_left.mp dAD hx h'

/-- A list that misses an entry of `f` does not have the same vertex set as `f`. -/
private theorem setOf_mem_ne {f g : List V} {x : V} (hx : x ∈ f) (hxg : x ∉ g) :
    {z : V | z ∈ g} ≠ {z : V | z ∈ f} :=
  fun he => hxg ((Set.ext_iff.mp he x).mpr hx)

/-- In the setting of `exists_pathConfig`, only the first vertex of the path `f` has a neighbour in
`A`. Otherwise the path from that vertex to the end of `f` is a proper connected part of `f` whose
attachments meet both `A` and `D`, so they are not local. -/
private theorem pathConfig_uniqA {G : SimpleGraph V} {A B C D : Set V} {d : V} (hdD : d ∈ D)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAD : Disjoint A D) (dBD : Disjoint B D)
    (dCD : Disjoint C D) {f : List V} (hfpath : IsPathList G f) (hfnd : f.Nodup)
    (hadjD : ∀ (i : ℕ) (hi : i < f.length), G.Adj d (f[i]'hi) ↔ i = f.length - 1)
    (hlocal : ∀ F' : Set V, F' ⊆ {z : V | z ∈ f} → F' ≠ {z : V | z ∈ f} → ConnectedSet G F' →
      attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
        attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) :
    ∀ (i : ℕ) (hi : i < f.length), (∃ x ∈ A, G.Adj x (f[i]'hi)) → i = 0 := by
  rintro i hi ⟨x, hxA, hxadj⟩
  by_contra hi0
  have hipos : 1 ≤ i := by omega
  have hsub : {z : V | z ∈ f.drop i} ⊆ {z : V | z ∈ f} :=
    fun z hz => List.drop_subset _ _ hz
  have hnotmem : (f[0]'(by omega)) ∉ f.drop i := by
    intro hmem
    obtain ⟨j, hj, hij, hje⟩ := mem_drop_iff.mp hmem
    have := (List.Nodup.getElem_inj_iff hfnd).mp hje
    omega
  have hne' : {z : V | z ∈ f.drop i} ≠ {z : V | z ∈ f} :=
    setOf_mem_ne (List.getElem_mem _) hnotmem
  have hconn' : ConnectedSet G {z : V | z ∈ f.drop i} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_drop hfpath hi)
  have hxatt : x ∈ attachments G {z : V | z ∈ f.drop i} (A ∪ B ∪ C ∪ D) :=
    ⟨Or.inl (Or.inl (Or.inl hxA)), f[i]'hi, mem_drop_iff.mpr ⟨i, hi, le_refl i, rfl⟩, hxadj⟩
  have hdatt' : d ∈ attachments G {z : V | z ∈ f.drop i} (A ∪ B ∪ C ∪ D) :=
    ⟨Or.inr hdD, f[f.length - 1]'(by omega),
      mem_drop_iff.mpr ⟨f.length - 1, by omega, by omega, rfl⟩,
      (hadjD (f.length - 1) (by omega)).mpr rfl⟩
  -- `x ∈ A` and `d ∈ D` make the attachment set non-local
  exact not_local_of_mem_A_of_mem_D dAB dAC dAD dBD dCD hxatt hdatt' hxA hdD
    (hlocal _ hsub hne' hconn')

/-- In the setting of `exists_pathConfig`, only the last vertex of the path `f` has a neighbour in
`D`. Otherwise the path from the start of `f` to that vertex is a proper connected part of `f`
whose attachments meet both `A` and `D`, so they are not local. -/
private theorem pathConfig_uniqD {G : SimpleGraph V} {A B C D : Set V} {a : V} (haA : a ∈ A)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAD : Disjoint A D) (dBD : Disjoint B D)
    (dCD : Disjoint C D) {f : List V} (hfpath : IsPathList G f) (hfnd : f.Nodup)
    (hadjA : ∀ (i : ℕ) (hi : i < f.length), G.Adj a (f[i]'hi) ↔ i = 0)
    (hlocal : ∀ F' : Set V, F' ⊆ {z : V | z ∈ f} → F' ≠ {z : V | z ∈ f} → ConnectedSet G F' →
      attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
        attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) :
    ∀ (i : ℕ) (hi : i < f.length), (∃ x ∈ D, G.Adj x (f[i]'hi)) → i = f.length - 1 := by
  rintro i hi ⟨x, hxD, hxadj⟩
  by_contra hi0
  have hilt : i + 1 < f.length := by omega
  have hsub : {z : V | z ∈ f.take (i + 1)} ⊆ {z : V | z ∈ f} :=
    fun z hz => List.take_subset _ _ hz
  have hnotmem : (f[f.length - 1]'(by omega)) ∉ f.take (i + 1) := by
    intro hmem
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hj
    rw [List.getElem_take] at hje
    have := (List.Nodup.getElem_inj_iff hfnd).mp hje
    omega
  have hne' : {z : V | z ∈ f.take (i + 1)} ≠ {z : V | z ∈ f} :=
    setOf_mem_ne (List.getElem_mem _) hnotmem
  have hconn' : ConnectedSet G {z : V | z ∈ f.take (i + 1)} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_take hfpath (by omega))
  have hmemi : (f[i]'hi) ∈ f.take (i + 1) :=
    List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hmem0 : (f[0]'(by omega)) ∈ f.take (i + 1) :=
    List.mem_iff_getElem.mpr ⟨0, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hxatt : x ∈ attachments G {z : V | z ∈ f.take (i + 1)} (A ∪ B ∪ C ∪ D) :=
    ⟨Or.inr hxD, f[i]'hi, hmemi, hxadj⟩
  have haatt' : a ∈ attachments G {z : V | z ∈ f.take (i + 1)} (A ∪ B ∪ C ∪ D) :=
    ⟨Or.inl (Or.inl (Or.inl haA)), f[0]'(by omega), hmem0, (hadjA 0 (by omega)).mpr rfl⟩
  exact not_local_of_mem_A_of_mem_D dAB dAC dAD dBD dCD haatt' hxatt haA hxD
    (hlocal _ hsub hne' hconn')

/-- In the setting of `exists_pathConfig`, the attachments of `f` without its last vertex lie in
`A ∪ B` or in `A ∪ C`. This part of `f` is proper and connected, so its attachments are local, and
they contain `a ∈ A`. -/
private theorem pathConfig_locX1 {G : SimpleGraph V} {A B C D : Set V} {a : V} (haA : a ∈ A)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAD : Disjoint A D) {f : List V}
    (hfpath : IsPathList G f) (hfnd : f.Nodup) (hk2 : 2 ≤ f.length)
    (hadjA : ∀ (i : ℕ) (hi : i < f.length), G.Adj a (f[i]'hi) ↔ i = 0)
    (hlocal : ∀ F' : Set V, F' ⊆ {z : V | z ∈ f} → F' ≠ {z : V | z ∈ f} → ConnectedSet G F' →
      attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
        attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) :
    attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
      attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C := by
  have hsub : {z : V | z ∈ f.dropLast} ⊆ {z : V | z ∈ f} :=
    fun z hz => List.dropLast_subset _ hz
  have hnotmem : (f[f.length - 1]'(by omega)) ∉ f.dropLast := by
    intro hmem
    obtain ⟨j, hj, hj2, hje⟩ := mem_dropLast_iff_exists_getElem.mp hmem
    have := (List.Nodup.getElem_inj_iff hfnd).mp hje
    omega
  have hne' : {z : V | z ∈ f.dropLast} ≠ {z : V | z ∈ f} :=
    setOf_mem_ne (List.getElem_mem _) hnotmem
  have hpath' : IsPathList G f.dropLast := by
    rw [List.dropLast_eq_take]
    exact isPathList_take hfpath (by omega)
  have hconn' : ConnectedSet G {z : V | z ∈ f.dropLast} :=
    connectedSet_setOf_mem_of_isPathList hpath'
  have haatt' : a ∈ attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) :=
    ⟨Or.inl (Or.inl (Or.inl haA)), f[0]'(by omega), getElem_mem_dropLast (by omega) (by omega),
      (hadjA 0 (by omega)).mpr rfl⟩
  rcases hlocal _ hsub hne' hconn' with h | h | h | h
  · exact Or.inl h
  · exact absurd (h haatt') (by
      rintro (h' | h')
      · exact Set.disjoint_left.mp dAC haA h'
      · exact Set.disjoint_left.mp dAD haA h')
  · exact Or.inr h
  · exact absurd (h haatt') (by
      rintro (h' | h')
      · exact Set.disjoint_left.mp dAB haA h'
      · exact Set.disjoint_left.mp dAD haA h')

/-- In the setting of `exists_pathConfig`, the attachments of `f` without its first vertex lie in
`B ∪ D` or in `C ∪ D`. This part of `f` is proper and connected, so its attachments are local, and
they contain `d ∈ D`. -/
private theorem pathConfig_locX2 {G : SimpleGraph V} {A B C D : Set V} {d : V} (hdD : d ∈ D)
    (dAD : Disjoint A D) (dBD : Disjoint B D) (dCD : Disjoint C D) {f : List V}
    (hfpath : IsPathList G f) (hfnd : f.Nodup) (hk2 : 2 ≤ f.length)
    (hadjD : ∀ (i : ℕ) (hi : i < f.length), G.Adj d (f[i]'hi) ↔ i = f.length - 1)
    (hlocal : ∀ F' : Set V, F' ⊆ {z : V | z ∈ f} → F' ≠ {z : V | z ∈ f} → ConnectedSet G F' →
      attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
        attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨ attachments G F' (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) :
    attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D ∨
      attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D := by
  have hsub : {z : V | z ∈ f.tail} ⊆ {z : V | z ∈ f} :=
    fun z hz => List.tail_subset _ hz
  have hnotmem : (f[0]'(by omega)) ∉ f.tail := by
    intro hmem
    obtain ⟨j, hj, hj1, hje⟩ := mem_tail_iff_exists_getElem.mp hmem
    have := (List.Nodup.getElem_inj_iff hfnd).mp hje
    omega
  have hne' : {z : V | z ∈ f.tail} ≠ {z : V | z ∈ f} :=
    setOf_mem_ne (List.getElem_mem _) hnotmem
  have hpath' : IsPathList G f.tail := by
    rw [← List.drop_one]
    exact isPathList_drop hfpath (by omega)
  have hconn' : ConnectedSet G {z : V | z ∈ f.tail} :=
    connectedSet_setOf_mem_of_isPathList hpath'
  have hdatt' : d ∈ attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) :=
    ⟨Or.inr hdD, f[f.length - 1]'(by omega), getElem_mem_tail (by omega) (by omega),
      (hadjD (f.length - 1) (by omega)).mpr rfl⟩
  rcases hlocal _ hsub hne' hconn' with h | h | h | h
  · exact absurd (h hdatt') (by
      rintro (h' | h')
      · exact Set.disjoint_left.mp dAD h' hdD
      · exact Set.disjoint_left.mp dBD h' hdD)
  · exact Or.inr h
  · exact absurd (h hdatt') (by
      rintro (h' | h')
      · exact Set.disjoint_left.mp dAD h' hdD
      · exact Set.disjoint_left.mp dCD h' hdD)
  · exact Or.inl h

/-- Let `F` be a set with spread attachments, minimal under inclusion, with attachments `a ∈ A` and
`d ∈ D`. Then `F` is the vertex set of a path `f` with `PathConfig G A B C D f a d`. -/
theorem exists_pathConfig {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D)
    (F : Set V) (hbad : HasSpreadAttachments G A B C D F)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ¬ HasSpreadAttachments G A B C D F')
    (a d : V) (haX : a ∈ attachments G F (A ∪ B ∪ C ∪ D)) (haA : a ∈ A)
    (hdX : d ∈ attachments G F (A ∪ B ∪ C ∪ D)) (hdD : d ∈ D) :
    ∃ f : List V, F = {z : V | z ∈ f} ∧ PathConfig G A B C D f a d := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  obtain ⟨hFK, hFconn, hFminor, hFloc⟩ := hbad
  have haK : a ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inl haA))
  have hdK : d ∈ A ∪ B ∪ C ∪ D := Or.inr hdD
  have haF : a ∉ F := fun h => (hFK h) haK
  have hdF : d ∉ F := fun h => (hFK h) hdK
  have hne : a ≠ d := by
    intro he
    rw [he] at haA
    exact Set.disjoint_left.mp dAD haA hdD
  have hnadj : ¬ G.Adj a d := aAD haA hdD
  obtain ⟨p, hp, h3, hint, hintconn, ⟨ea, hea, hadja⟩, ⟨ed, hed, hadjd⟩⟩ :=
    exists_path_interior_attached hFconn hne hnadj haX.2 hdX.2
  have hpl : IsPathList G p := hp.1
  have hfsubF : {z : V | z ∈ interior p} ⊆ F := hint
  have haatt : a ∈ attachments G {z : V | z ∈ interior p} (A ∪ B ∪ C ∪ D) :=
    ⟨haK, ea, hea, hadja⟩
  have hdatt : d ∈ attachments G {z : V | z ∈ interior p} (A ∪ B ∪ C ∪ D) :=
    ⟨hdK, ed, hed, hadjd⟩
  have hFeq : F = {z : V | z ∈ interior p} := by
    by_contra hcon
    -- a set attached to both `a ∈ A` and `d ∈ D` is never local
    refine not_local_of_mem_A_of_mem_D dAB dAC dAD dBD dCD haatt hdatt haA hdD ?_
    by_contra hloc
    exact hmin _ hfsubF (fun he => hcon he.symm)
      ⟨hfsubF.trans hFK, hintconn, fun v hv => hFminor v (hfsubF hv), hloc⟩
  refine ⟨interior p, hFeq, ?_⟩
  set f := interior p with hfdef
  have hfK : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D := by
    intro z hz
    exact hFK (by rw [hFeq]; exact hz)
  have hfminor : ∀ z ∈ f, MinorForCube G A B C D z := by
    intro z hz
    exact hFminor z (by rw [hFeq]; exact hz)
  have hflen : f.length = p.length - 2 := length_interior p
  have hfne : f ≠ [] := interior_ne_nil hpl h3
  have hf1 : 1 ≤ f.length := List.length_pos_of_ne_nil hfne
  have hfpath : IsPathList G f := by
    rw [hfdef, interior_eq_drop_take]
    exact isPathList_take (isPathList_drop hpl (by omega)) (by omega)
  have hfnd : f.Nodup := hfpath.nodup
  have hfget : ∀ (i : ℕ) (hi : i < f.length), f[i]'hi = p[i + 1]'(by omega) := by
    intro i hi
    exact interior_getElem p i hi
  have h0 : p[0]'(by omega) = a := getElem_zero_of_head? hp.2.1 (by omega)
  have hlastp : p[p.length - 1]'(by omega) = d :=
    getElem_last_of_getLast? hp.2.2 (by omega)
  have hadjA : ∀ (i : ℕ) (hi : i < f.length), (G.Adj a (f[i]'hi) ↔ i = 0) := by
    intro i hi
    rw [hfget i hi, ← h0, hpl.adj_iff (by omega) (by omega)]
    omega
  have hadjD : ∀ (i : ℕ) (hi : i < f.length), (G.Adj d (f[i]'hi) ↔ i = f.length - 1) := by
    intro i hi
    rw [hfget i hi, ← hlastp, hpl.adj_iff (by omega) (by omega)]
    omega
  -- every proper connected subset of `f` has a local attachment set
  have hlocal_of_proper : ∀ F' : Set V, F' ⊆ {z : V | z ∈ f} → F' ≠ {z : V | z ∈ f} →
      ConnectedSet G F' →
      (attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
       attachments G F' (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
       attachments G F' (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
       attachments G F' (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) := by
    intro F' hsub hne' hconn'
    by_contra hloc
    refine hmin F' (by rw [hFeq]; exact hsub) (by rw [hFeq]; exact hne') ?_
    refine ⟨?_, hconn', ?_, hloc⟩
    · intro z hz
      exact hfK z (hsub hz)
    · intro z hz
      exact hfminor z (hsub hz)
  -- `k ≥ 2`
  have hk2 : 2 ≤ f.length := by
    by_contra hcon
    have h1 : f.length = 1 := by omega
    have hall : ∀ z ∈ f, z = f[0]'(by omega) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      have : i = 0 := by omega
      subst this
      rfl
    have hsubN : attachments G {z : V | z ∈ f} (A ∪ B ∪ C ∪ D) ⊆
        G.neighborSet (f[0]'(by omega)) ∩ (A ∪ B ∪ C ∪ D) := by
      rintro v ⟨hvK, z, hz, hvz⟩
      exact ⟨by rw [SimpleGraph.mem_neighborSet, ← hall z hz]; exact hvz.symm, hvK⟩
    refine hFloc ?_
    rw [hFeq]
    rcases (hfminor _ (List.getElem_mem (show 0 < f.length by omega))).2.1 with h | h | h | h
    · exact Or.inl (hsubN.trans h)
    · exact Or.inr (Or.inl (hsubN.trans h))
    · exact Or.inr (Or.inr (Or.inl (hsubN.trans h)))
    · exact Or.inr (Or.inr (Or.inr (hsubN.trans h)))
  -- the attachments of the parts of `f`
  have huniqA := pathConfig_uniqA hdD dAB dAC dAD dBD dCD hfpath hfnd hadjD hlocal_of_proper
  have huniqD := pathConfig_uniqD haA dAB dAC dAD dBD dCD hfpath hfnd hadjA hlocal_of_proper
  have hlocX1 := pathConfig_locX1 haA dAB dAC dAD hfpath hfnd hk2 hadjA hlocal_of_proper
  have hlocX2 := pathConfig_locX2 hdD dAD dBD dCD hfpath hfnd hk2 hadjD hlocal_of_proper
  exact ⟨hfpath, hk2, hfK, haA, hdD, hadjA, hadjD, huniqA, huniqD, hfminor, hlocX1, hlocX2⟩

/-! ## Holes and prisms built from the path configuration -/

/-- If `a, b, c` are distinct, `a` is adjacent to `b`, `b` to `c`, and `a` is not adjacent to `c`,
then `[a, b, c]` is a path. -/
theorem isPathList_triple {G : SimpleGraph V} {a b c : V}
    (hnd : ([a, b, c] : List V).Nodup)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (n1 : ¬ G.Adj a c) :
    IsPathList G [a, b, c] := by
  have key : ∀ i j : ℕ, i < 3 → j < 3 →
      ∀ (hi : i < ([a, b, c] : List V).length) (hj : j < ([a, b, c] : List V).length),
        (G.Adj (([a, b, c] : List V)[i]'hi) (([a, b, c] : List V)[j]'hj) ↔
          (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi4 hj4
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by first | omega | simp)
      | exact iff_of_true h1 (by first | omega | simp)
      | exact iff_of_true h2 (by first | omega | simp)
      | exact iff_of_true h1.symm (by first | omega | simp)
      | exact iff_of_true h2.symm (by first | omega | simp)
      | exact iff_of_false n1 (by omega)
      | exact iff_of_false (fun h => n1 h.symm) (by omega)
  exact ⟨by simp, hnd, fun i j hi hj => key i j (by simpa using hi) (by simpa using hj) hi hj⟩

/-- Three disjoint paths `P₀`, `P₁` and `P₂`, with exactly one edge from the end of each to the
start of the next and no other edges between them, form a hole when they have at least four vertices
in total. -/
theorem isHoleList_three_blocks {G : SimpleGraph V} {P₀ P₁ P₂ : List V}
    {s₀ t₀ s₁ t₁ s₂ t₂ : V}
    (h0 : IsPathFrom G P₀ s₀ t₀) (h1 : IsPathFrom G P₁ s₁ t₁) (h2 : IsPathFrom G P₂ s₂ t₂)
    (d01 : ∀ x ∈ P₀, x ∉ P₁) (d02 : ∀ x ∈ P₀, x ∉ P₂) (d12 : ∀ x ∈ P₁, x ∉ P₂)
    (l01 : ∀ x ∈ P₀, ∀ y ∈ P₁, (G.Adj x y ↔ (x = t₀ ∧ y = s₁)))
    (l12 : ∀ x ∈ P₁, ∀ y ∈ P₂, (G.Adj x y ↔ (x = t₁ ∧ y = s₂)))
    (l20 : ∀ x ∈ P₂, ∀ y ∈ P₀, (G.Adj x y ↔ (x = t₂ ∧ y = s₀)))
    (h4 : 4 ≤ P₀.length + P₁.length + P₂.length) :
    IsHoleList G (P₀ ++ P₁ ++ P₂) := by
  have hlist : ([P₀, P₁, P₂] : List (List V)).flatMap id = P₀ ++ P₁ ++ P₂ := by
    simp [List.flatMap_cons, List.append_assoc]
  have hd10 : ∀ x ∈ P₁, x ∉ P₀ := fun x hx hx' => d01 x hx' hx
  have hd20 : ∀ x ∈ P₂, x ∉ P₀ := fun x hx hx' => d02 x hx' hx
  have hd21 : ∀ x ∈ P₂, x ∉ P₁ := fun x hx hx' => d12 x hx' hx
  rw [← hlist]
  refine isHoleList_flatMap_of_cyclic G [P₀, P₁, P₂]
    (fun i => if i = 0 then s₀ else if i = 1 then s₁ else s₂)
    (fun i => if i = 0 then t₀ else if i = 1 then t₁ else t₂)
    (by simp) ?_ ?_ ?_ ?_ (by rw [hlist]; simp only [List.length_append]; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
      first
        | exact absurd rfl hij
        | exact d01 | exact d02 | exact d12 | exact hd10 | exact hd20 | exact hd21
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simpa using l01
    · simpa using l12
    · simpa using l20
  · intro i j hi hj hij h1' h2'
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all

/-- Two triangles `{a₁, a₂, a₃}` and `{b₁, b₂, b₃}` with distinct vertices, and paths `Pᵢ` from `aᵢ`
to `bᵢ` whose only edges between them are the triangle edges, form a prism. -/
theorem formPrism_of_triangles_and_paths {G : SimpleGraph V}
    {a₁ a₂ a₃ b₁ b₂ b₃ : V} {P₁ P₂ P₃ : List V}
    (ha12 : G.Adj a₁ a₂) (ha13 : G.Adj a₁ a₃) (ha23 : G.Adj a₂ a₃)
    (hb12 : G.Adj b₁ b₂) (hb13 : G.Adj b₁ b₃) (hb23 : G.Adj b₂ b₃)
    (n11 : a₁ ≠ b₁) (n12 : a₁ ≠ b₂) (n13 : a₁ ≠ b₃)
    (n21 : a₂ ≠ b₁) (n22 : a₂ ≠ b₂) (n23 : a₂ ≠ b₃)
    (n31 : a₃ ≠ b₁) (n32 : a₃ ≠ b₂) (n33 : a₃ ≠ b₃)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂) (hP₃ : IsPathFrom G P₃ a₃ b₃)
    (h12 : ∀ u ∈ P₁, ∀ v ∈ P₂, (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)))
    (h13 : ∀ u ∈ P₁, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a₁ ∧ v = a₃) ∨ (u = b₁ ∧ v = b₃)))
    (h23 : ∀ u ∈ P₂, ∀ v ∈ P₃, (G.Adj u v ↔ (u = a₂ ∧ v = a₃) ∨ (u = b₂ ∧ v = b₃))) :
    FormPrism G ![a₁, a₂, a₃] ![b₁, b₂, b₃] P₁ P₂ P₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ha12.symm, ha13.symm, ha23.symm]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hb12.symm, hb13.symm, hb23.symm]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all
  · simpa using hP₁
  · simpa using hP₂
  · simpa using hP₃
  · simpa using h12
  · simpa using h13
  · simpa using h23

/-! ## Small conveniences -/

/-- Every hole of a Berge graph has even length. -/
theorem no_odd_hole {G : SimpleGraph V} (hG : IsBerge G) {c : List V} (h : IsHoleList G c) :
    Even c.length := hG.even_of_isHoleList h

/-- A path is a path from its first vertex to its last vertex. -/
theorem isPathFrom_self {G : SimpleGraph V} {l : List V} (h : IsPathList G l)
    (hpos : 0 < l.length) :
    IsPathFrom G l (l[0]'hpos) (l[l.length - 1]'(by omega)) := by
  refine ⟨h, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)]

/-- The first `m + 1` vertices of a path form a path from its first vertex to its `m`-th vertex. -/
theorem isPathFrom_take {G : SimpleGraph V} {l : List V} (h : IsPathList G l) {m : ℕ}
    (hm : 0 < m) (hml : m < l.length) :
    IsPathFrom G (l.take (m + 1)) (l[0]'(by omega)) (l[m]'hml) := by
  simpa using isPathFrom_slice h hm hml

/-- In a list with no repeated entries, two entries are equal exactly when their positions are
equal. -/
theorem getElem_eq_iff {l : List V} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj ↔ i = j :=
  List.Nodup.getElem_inj_iff hnd

/-- The only edges between the sides `[a₁, b₁]` and `[a₂, b₂]` of a square `a₁ b₁ b₂ a₂` are `a₁a₂`
and `b₁b₂`. -/
theorem IsSquare.adj_iff_sides {G : SimpleGraph V} {S T : Set V} {a₁ b₁ b₂ a₂ : V}
    (hsq : IsSquare G S T a₁ b₁ b₂ a₂) :
    ∀ u ∈ [a₁, b₁], ∀ v ∈ [a₂, b₂], (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
  obtain ⟨-, e12, -, e30, n02, n13, ne01, -, -, -, -, ne23⟩ := square_adj hsq
  intro u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact iff_of_true e30.symm (Or.inl ⟨rfl, rfl⟩)
  · refine iff_of_false n02 ?_
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    exacts [ne23 h, ne01 h]
  · refine iff_of_false n13 ?_
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    exacts [ne01 h.symm, ne23 h.symm]
  · exact iff_of_true e12 (Or.inr ⟨rfl, rfl⟩)

/-- For a path `f` as in `PathConfig`, appending `d` to `f` gives a path from the first vertex of
`f` to `d`. -/
theorem PathConfig.isPathFrom_append {G : SimpleGraph V} {A B C D : Set V} {f : List V} {a d : V}
    (hcfg : PathConfig G A B C D f a d) :
    IsPathFrom G (f ++ [d]) (f[0]'(by have := hcfg.len; omega)) d := by
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  refine glue_path (isPathFrom_self hcfg.path hfpos) ⟨isPathList_singleton G d, rfl, rfl⟩ ?_ ?_
  · intro x hx hmem
    rw [List.mem_singleton] at hmem
    rw [hmem] at hx
    exact hcfg.outside d hx (Or.inr hcfg.d_mem_D)
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.mem_singleton] at hy
    rw [hy, getElem_eq_iff hcfg.path.nodup hi (by omega), ← hcfg.adj_d_iff i hi, G.adj_comm]
    simp

/-- If `C` and `D` are disjoint and `(C, D)` is antisquare-connected, then every vertex of `D` has a
neighbour in `C`. -/
theorem exists_adj_of_mem_right {G : SimpleGraph V} {C D : Set V} (hdisj : Disjoint C D)
    (h : SquareConnected Gᶜ C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, G.Adj c d := by
  obtain ⟨c, hcC, hnadj⟩ := exists_not_adj_left h hd
  have hne : d ≠ c := fun he => Set.disjoint_left.mp hdisj hcC (he ▸ hd)
  exact ⟨c, hcC, (adj_of_not_adj_compl hne hnadj).symm⟩

/-- If `(C, D)` is antisquare-connected, then every vertex of `D` has a nonneighbour in `C`. -/
theorem exists_not_adj_of_mem_right {G : SimpleGraph V} {C D : Set V}
    (h : SquareConnected Gᶜ C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, ¬ G.Adj c d := by
  obtain ⟨c, hcC, hadj⟩ := exists_adj_left h hd
  exact ⟨c, hcC, fun hh => not_adj_of_compl_adj hadj hh.symm⟩

/-- If `C` and `D` are disjoint and `(C, D)` is antisquare-connected, then every vertex of `C` has a
neighbour in `D`. -/
theorem exists_adj_of_mem_left {G : SimpleGraph V} {C D : Set V} (hdisj : Disjoint C D)
    (h : SquareConnected Gᶜ C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, G.Adj c d := by
  obtain ⟨d, hdD, hnadj⟩ := exists_not_adj_right h hc
  have hne : c ≠ d := fun he => Set.disjoint_left.mp hdisj hc (he ▸ hdD)
  exact ⟨d, hdD, adj_of_not_adj_compl hne hnadj⟩

/-- If `(C, D)` is antisquare-connected, then every vertex of `C` has a nonneighbour in `D`. -/
theorem exists_not_adj_of_mem_left {G : SimpleGraph V} {C D : Set V}
    (h : SquareConnected Gᶜ C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, ¬ G.Adj c d := by
  obtain ⟨d, hdD, hadj⟩ := exists_adj_right h hc
  exact ⟨d, hdD, not_adj_of_compl_adj hadj⟩

/-- A graph in `F₃` has no nondegenerate appearance of `K₄`. -/
theorem noK4_of_inF3 {G : SimpleGraph V} (hG : InF3 G) :
    ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
  rintro ⟨n, H, K', ⟨hsub, ⟨φ⟩⟩, -⟩
  exact (hG.2 n H hsub).1 ⟨K', ⟨φ.symm⟩⟩

/-! ## The first claim: the path configuration -/

/-- Let `f` be a path as in `PathConfig` with an even number of vertices, and suppose no vertex of
`C` has a neighbour in `f`. Then `G` is not in `F₅`. With `a`, `d` and a neighbour `c ∈ C` of `d`,
the cycle `a-f-d-c-a` is an odd hole. -/
theorem false_of_pathConfig_even {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    (hkeven : Even f.length) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD, hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  have haK : a ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inl haA))
  have hcK : c ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inr hcC)
  have hdK : d ∈ A ∪ B ∪ C ∪ D := Or.inr hdD
  have had : a ≠ d := by rintro rfl; exact Set.disjoint_left.mp dAD haA hdD
  have hac : a ≠ c := by rintro rfl; exact Set.disjoint_left.mp dAC haA hcC
  have hdc : d ≠ c := by rintro rfl; exact Set.disjoint_left.mp dCD hcC hdD
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have hhole : IsHoleList G ([a] ++ f ++ [d, c]) := by
    refine isHoleList_three_blocks
      (P₀ := [a]) (P₁ := f) (P₂ := [d, c])
      (s₀ := a) (t₀ := a) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'(by omega))
      (s₂ := d) (t₂ := c)
      ⟨isPathList_singleton G a, rfl, rfl⟩
      (isPathFrom_self hfpath hfpos)
      ⟨isPathList_pair hcd.symm, rfl, rfl⟩
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx hx'
      simp only [List.mem_singleton] at hx
      subst hx
      exact hfout x hx' haK
    · intro x hx hmem
      simp only [List.mem_singleton] at hx
      subst hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact had h
      · exact hac h
    · intro x hx hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact hfne x hx d hdK h
      · exact hfne x hx c hcK h
    · intro x hx y hy
      simp only [List.mem_singleton] at hx
      subst hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [hadjA i hi]
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨-, h⟩
        exact (getElem_eq_iff hfnd hi hfpos).mp h
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · constructor
        · intro hadj
          have hii : i = f.length - 1 := (hadjD i hi).mp hadj.symm
          exact ⟨(getElem_eq_iff hfnd hi (by omega)).mpr hii, rfl⟩
        · rintro ⟨h, -⟩
          have hii : i = f.length - 1 := (getElem_eq_iff hfnd hi (by omega)).mp h
          exact ((hadjD i hi).mpr hii).symm
      · constructor
        · intro hadj
          exact absurd hadj.symm (hnoC _ hcC i hi)
        · rintro ⟨-, h⟩
          exact absurd h.symm hdc
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · constructor
        · intro hadj
          exact absurd hadj.symm (aAD haA hdD)
        · rintro ⟨h, -⟩
          exact absurd h hdc
      · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => (cAC haA hcC).symm⟩
    · simp only [List.length_cons, List.length_nil]
      omega
  have hlen : ([a] ++ f ++ [d, c]).length = f.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hev := no_odd_hole hG.isBerge hhole
  rw [hlen] at hev
  obtain ⟨m, hm⟩ := hkeven
  obtain ⟨n, hn⟩ := hev
  omega

/-- Let `f` be a path as in `PathConfig`, let `x ∈ A` be adjacent to the first vertex of `f`, and
let `y ∈ B` have no neighbour in `f`. Then the only edges between `[x, y]` and `f ++ [d]` join `x`
to the first vertex of `f` and `y` to `d`. -/
private theorem adj_iff_of_pair_append {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D) {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hxf : G.Adj (f[0]'(by have := hcfg.len; omega)) x)
    (hyf : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj y (f[i]'hi)) :
    ∀ u ∈ [x, y], ∀ v ∈ f ++ [d],
      (G.Adj u v ↔ (u = x ∧ v = f[0]'(by have := hcfg.len; omega)) ∨ (u = y ∧ v = d)) := by
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  have hxy : x ≠ y := fun h => Set.disjoint_left.mp hcube.disjoint_A_B hx (h ▸ hy)
  have hfd : ∀ (i : ℕ) (hi : i < f.length), f[i]'hi ≠ d := fun i hi h =>
    hcfg.outside _ (List.getElem_mem hi) (h ▸ Or.inr hcfg.d_mem_D)
  intro u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases List.mem_append.mp hv with hvf | hvd
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvf
    rcases hu with rfl | rfl
    · rw [getElem_eq_iff hcfg.path.nodup hi hfpos]
      constructor
      · intro hadj
        exact Or.inl ⟨rfl, hcfg.eq_zero_of_adj_A i hi ⟨_, hx, hadj⟩⟩
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact hxf.symm
        · exact absurd h hxy
    · refine iff_of_false (hyf i hi) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      exacts [hxy h.symm, hfd i hi h]
  · rw [List.mem_singleton] at hvd
    subst hvd
    rcases hu with rfl | rfl
    · refine iff_of_false (hcube.anticomplete_A_D hx hcfg.d_mem_D) ?_
      rintro (⟨-, h⟩ | ⟨h, -⟩)
      exacts [hfd 0 hfpos h.symm, hxy h]
    · exact iff_of_true (hcube.complete_B_D hy hcfg.d_mem_D) (Or.inr ⟨rfl, rfl⟩)

/-- Let `f` be a path as in `PathConfig` with no edges between `B` and `f`, and let `a₁ b₁ b₂ a₂`
be a square of `(A, B)` such that `a₁` and `a₂` are adjacent to the first vertex of `f`. Then `G` is
not in `F₅`: the edges `a₁b₁` and `a₂b₂` and the path `f` followed by `d` form a long prism. -/
theorem false_of_pathConfig_square_front {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    {a₁ b₁ b₂ a₂ : V} (hsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (ha₁f : G.Adj (f[0]'(by have := hcfg.len; omega)) a₁)
    (ha₂f : G.Adj (f[0]'(by have := hcfg.len; omega)) a₂)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi)) : False := by
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  have hdD := hcfg.d_mem_D
  have hfne : ∀ (i : ℕ) (hi : i < f.length), ∀ w ∈ A ∪ B ∪ C ∪ D, f[i]'hi ≠ w := by
    rintro i hi w hw h
    exact hcfg.outside _ (List.getElem_mem hi) (h ▸ hw)
  have ha₁A : a₁ ∈ A := hsq.a₁_mem
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₁B : b₁ ∈ B := hsq.b₁_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨e01, e12, e23, e30, -, -, ne01, ne02, -, -, ne13, ne23⟩ := square_adj hsq
  have hprism : FormPrism G ![a₁, a₂, f[0]'hfpos] ![b₁, b₂, d]
      [a₁, b₁] [a₂, b₂] (f ++ [d]) :=
    formPrism_of_triangles_and_paths e30.symm ha₁f.symm ha₂f.symm
      e12 (hcube.complete_B_D hb₁B hdD) (hcube.complete_B_D hb₂B hdD)
      ne01 ne02 (fun h => Set.disjoint_left.mp hcube.disjoint_A_D ha₁A (h ▸ hdD))
      ne13.symm ne23.symm (fun h => Set.disjoint_left.mp hcube.disjoint_A_D ha₂A (h ▸ hdD))
      (hfne 0 hfpos b₁ (Or.inl (Or.inl (Or.inr hb₁B))))
      (hfne 0 hfpos b₂ (Or.inl (Or.inl (Or.inr hb₂B))))
      (hfne 0 hfpos d (Or.inr hdD))
      ⟨isPathList_pair e01, rfl, rfl⟩ ⟨isPathList_pair e23.symm, rfl, rfl⟩
      hcfg.isPathFrom_append hsq.adj_iff_sides
      (adj_iff_of_pair_append hcube hcfg ha₁A hb₁B ha₁f (hnoB b₁ hb₁B))
      (adj_iff_of_pair_append hcube hcfg ha₂A hb₂B ha₂f (hnoB b₂ hb₂B))
  have hlong : 1 < pathLength (f ++ [d]) := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
    have := hcfg.len
    omega
  exact hG.not_isLongPrism ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩

/-- Let `f` be a path as in `PathConfig` whose first vertex is complete to `A`, with no edges
between `B` and `f`. Then `G` is not in `F₅`. A square of `(A, B)` through `a` and the path through
`f` form a long prism. -/
theorem false_of_pathConfig_complete_A_no_B {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi)) : False := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left hcube.squareConnected hcfg.a_mem_A
  exact false_of_pathConfig_square_front hG hcube hcfg hsq (hAcomp _ hcfg.a_mem_A _)
    (hAcomp _ hsq.a₂_mem _) hnoB

/-- A step of `false_of_pathConfig_complete_A_partial_B`. Let the first vertex `f₁` of the path be
complete to `A`, let `a₁-b₁-b₂-a₂` be a square of `(A, B)`, let `fᵢ` see `b₁`, and let no vertex
among `f₁, …, fᵢ` see `b₂`. Then `b₁` can be linked onto the triangle `f₁ a₁ a₂` through the paths
`f₁-⋯-fᵢ`, `a₁` and `b₂-a₂`. -/
private theorem vertexLinkedOntoTriangle_of_take {G : SimpleGraph V} {A B C D : Set V}
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d) {a₁ b₁ b₂ a₂ : V}
    (hsq : IsSquare G A B a₁ b₁ b₂ a₂) (hfpos : 0 < f.length)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x) {i₀ : ℕ} (hi₀ : i₀ < f.length)
    (hi₀pos : 1 ≤ i₀) (hb₁P : G.Adj (f[i₀]'hi₀) b₁)
    (hnoB_take : ∀ (j : ℕ) (hj : j < f.length), j ≤ i₀ → ¬ G.Adj (f[j]'hj) b₂) :
    VertexLinkedOntoTriangle G b₁ (f[0]'hfpos) a₁ a₂ (f.take (i₀ + 1)) [a₁] [b₂, a₂] := by
  obtain ⟨hfpath, -, hfout, -, -, -, -, huniqA, -, -, -, -⟩ := hcfg
  have hfnd : f.Nodup := hfpath.2.1
  have ha₁A : a₁ ∈ A := hsq.a₁_mem
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨e01, e12, e23, e30, n02, -, -, ne02, ne03, -, -, ne23⟩ := square_adj hsq
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  -- decoding membership in the initial stretch `f₁-⋯-f_i`
  have hmemtake : ∀ x ∈ f.take (i₀ + 1), ∃ (j : ℕ) (hj : j < f.length), j ≤ i₀ ∧ f[j]'hj = x := by
    intro x hx
    obtain ⟨j, hj, hji, hjx⟩ := mem_take_iff.mp hx
    exact ⟨j, hj, by omega, hjx⟩
  refine ⟨⟨isPathList_take hfpath (by omega),
      isPathList_singleton G a₁, isPathList_pair e23⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, Or.inl rfl, Or.inr rfl⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x hx hmem
    obtain ⟨j, hj, -, rfl⟩ := hmemtake x hx
    simp only [List.mem_singleton] at hmem
    exact hfne _ (List.getElem_mem hj) a₁ (hmA ha₁A) hmem
  · intro x hx hmem
    obtain ⟨j, hj, -, rfl⟩ := hmemtake x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact hfne _ (List.getElem_mem hj) b₂ (hmB hb₂B) h
    · exact hfne _ (List.getElem_mem hj) a₂ (hmA ha₂A) h
  · intro x hx hmem
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact ne02 h
    · exact ne03 h
  · exact Or.inl (by
      rw [List.head?_eq_getElem?,
        List.getElem?_eq_getElem (show 0 < (f.take (i₀ + 1)).length by
          simp only [List.length_take]; omega)]
      exact congrArg some (by simp))
  · intro x hx y hy
    obtain ⟨j, hj, hji, rfl⟩ := hmemtake x hx
    simp only [List.mem_singleton] at hy
    subst hy
    constructor
    · intro hadj
      exact ⟨(getElem_eq_iff hfnd hj hfpos).mpr (huniqA j hj ⟨y, ha₁A, hadj.symm⟩), rfl⟩
    · rintro ⟨h, -⟩
      rw [h]
      exact hAcomp y ha₁A hfpos
  · intro x hx y hy
    obtain ⟨j, hj, hji, rfl⟩ := hmemtake x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · constructor
      · intro hadj; exact absurd hadj (hnoB_take j hj hji)
      · rintro ⟨-, h⟩; exact absurd h ne23
    · constructor
      · intro hadj
        exact ⟨(getElem_eq_iff hfnd hj hfpos).mpr (huniqA j hj ⟨y, ha₂A, hadj.symm⟩), rfl⟩
      · rintro ⟨h, -⟩
        rw [h]
        exact hAcomp y ha₂A hfpos
  · intro x hx y hy
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · constructor
      · intro hadj; exact absurd hadj n02
      · rintro ⟨-, h⟩; exact absurd h ne23
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => e30.symm⟩
  · exact ⟨f[i₀]'hi₀,
      mem_take_iff.mpr ⟨i₀, hi₀, by omega, rfl⟩, hb₁P.symm⟩
  · exact ⟨a₁, by simp, e01.symm⟩
  · exact ⟨b₂, by simp, e12⟩

/-- Let `f` be a path as in `PathConfig` whose first vertex is complete to `A`. Let `fᵢ`, with `i ≥
1` least, be a vertex with a neighbour in `B`, and suppose `fᵢ` is not complete to `B`. Then `G` is
not in `F₅`. A square through a neighbour of `fᵢ` in `B` gives a vertex that can be linked onto a
triangle, which is impossible. -/
theorem false_of_pathConfig_complete_A_partial_B {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x)
    (i₀ : ℕ) (hi₀ : i₀ < f.length) (hi₀pos : 1 ≤ i₀)
    (hb₀ : ∃ b ∈ B, G.Adj (f[i₀]'hi₀) b)
    (hnotcomp : ∃ b ∈ B, ¬ G.Adj (f[i₀]'hi₀) b)
    (hminB : ∀ (j : ℕ) (hj : j < f.length), j < i₀ → ∀ b ∈ B, ¬ G.Adj (f[j]'hj) b) :
    False := by
  classical
  obtain ⟨-, -, sAB, -⟩ := hcube
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  -- the square with `f_i` adjacent to `b₁` and not to `b₂`
  obtain ⟨b, hbB, hbadj⟩ := hb₀
  obtain ⟨b', hb'B, hb'adj⟩ := hnotcomp
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hb₁P, hb₂P⟩ :=
    exists_square_cross_right sAB {x : V | G.Adj (f[i₀]'hi₀) x} ⟨b, hbB, hbadj⟩
      ⟨b', hb'B, hb'adj⟩
  have hb₁B : b₁ ∈ B := hsq.b₁_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨-, -, -, -, -, n13, -⟩ := square_adj hsq
  have hnoB_take : ∀ (j : ℕ) (hj : j < f.length), j ≤ i₀ → ¬ G.Adj (f[j]'hj) b₂ := by
    intro j hj hji
    rcases Nat.lt_or_ge j i₀ with h | h
    · exact hminB j hj h b₂ hb₂B
    · have : j = i₀ := by omega
      subst this
      exact hb₂P
  have hlink := vertexLinkedOntoTriangle_of_take hcfg hsq hfpos hAcomp hi₀ hi₀pos hb₁P hnoB_take
  have h24 := adj_two_of_linked_onto_triangle G hG.isBerge b₁ (f[0]'hfpos) a₁ a₂
    ⟨_, _, _, hlink⟩
  have hnf0 : ¬ G.Adj b₁ (f[0]'hfpos) := by
    intro hadj
    exact hminB 0 hfpos (by omega) b₁ hb₁B hadj.symm
  rcases h24 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact hnf0 h
  · exact hnf0 h
  · exact n13 h

/-! ### Examples -/

/-- A graph on six vertices with `A = {0}`, `B = {1}`, `C = {2}`, `D = {3}` and the path `4-5`,
where `4` is adjacent to `0` and `5` is adjacent to `3`. -/
private def spreadWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(4, 0), (5, 3), (4, 5)] : List (Fin 6 × Fin 6))

private instance : DecidableRel spreadWitness.Adj := fun x y => by
  unfold spreadWitness; infer_instance

/-- The vertices `4` and `5` of `spreadWitness` are minor for the cube sets `{0}, {1}, {2}, {3}`. -/
private theorem minorForCube_spreadWitness {v : Fin 6} (hv : v ∈ ({4, 5} : Set (Fin 6))) :
    MinorForCube spreadWitness {0} {1} {2} {3} v := by
  rcases hv with rfl | rfl <;> unfold MinorForCube SimpleGraph.IsCompleteBetween <;>
    simp only [Set.subset_def, Set.mem_inter_iff, SimpleGraph.mem_neighborSet] <;>
    refine ⟨by decide, ?_, by decide⟩
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))

/-- In `spreadWitness`, the set `{4, 5}` has spread attachments: its attachments are `0 ∈ A` and
`3 ∈ D`. -/
example : HasSpreadAttachments spreadWitness {0} {1} {2} {3} {4, 5} := by
  refine ⟨by intro x hx; revert x; decide,
    (SimpleGraph.induce_pair_connected_of_adj (by decide : spreadWitness.Adj 4 5)).preconnected,
    ?_, ?_⟩
  · exact fun v hv => minorForCube_spreadWitness hv
  · unfold attachments IsAttachment
    simp only [Set.subset_def, Set.mem_ofPred_eq, not_or]
    have h0 : (0 : Fin 6) ∈ ({0} ∪ {1} ∪ {2} ∪ {3} : Set (Fin 6)) ∧
        ∃ f ∈ ({4, 5} : Set (Fin 6)), spreadWitness.Adj 0 f := ⟨by simp, 4, by simp, by decide⟩
    have h3 : (3 : Fin 6) ∈ ({0} ∪ {1} ∪ {2} ∪ {3} : Set (Fin 6)) ∧
        ∃ f ∈ ({4, 5} : Set (Fin 6)), spreadWitness.Adj 3 f := ⟨by simp, 5, by simp, by decide⟩
    exact ⟨fun h => absurd (h 3 h3) (by decide), fun h => absurd (h 0 h0) (by decide),
      fun h => absurd (h 3 h3) (by decide), fun h => absurd (h 0 h0) (by decide)⟩

/-- In `spreadWitness`, the path `4-5` with `a = 0` and `d = 3` is a path configuration. -/
example : PathConfig spreadWitness {0} {1} {2} {3} [4, 5] 0 3 := by
  refine ⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, by simp, by decide, rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> decide +revert
  all_goals try
    intro i hi
    have hi2 : i < 2 := by simpa using hi
    interval_cases i <;> decide +revert
  · intro z hz
    exact minorForCube_spreadWitness (by simpa using hz)
  all_goals
    refine Or.inl ?_
    unfold attachments IsAttachment
    simp only [Set.subset_def, Set.mem_ofPred_eq]
    decide

end PaperLib.PerfectGraph
end
