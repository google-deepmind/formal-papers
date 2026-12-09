/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.DoubleDiamond
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CyclicPathConcatenationIsHole
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CubeMajorCoreContradiction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FiveHoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SquareConnectedAdjoinByCrossingSquare
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_4

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCore

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.DoubleDiamond PaperLib.PerfectGraph.Types.DoubleDiamond.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT

variable {V : Type*}

/-! ## Squares -/

theorem isSquare_mono {G : SimpleGraph V} {S S' T T' : Set V} {a₁ b₁ b₂ a₂ : V}
    (hS : S ⊆ S') (hT : T ⊆ T') (h : IsSquare G S T a₁ b₁ b₂ a₂) :
    IsSquare G S' T' a₁ b₁ b₂ a₂ :=
  ⟨h.1, hS h.2.1, hS h.2.2.1, hT h.2.2.2.1, hT h.2.2.2.2⟩

theorem isSquare_rev {G : SimpleGraph V} {S T : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G S T a₁ b₁ b₂ a₂) : IsSquare G S T a₂ b₂ b₁ a₁ := by
  refine ⟨?_, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩
  have := HoleBasics.isHoleList_reverse h.1
  simpa using this

/-- The `T`-side twin: a square of `(S,T)` is a square of `(T,S)` after rotating by two. -/
theorem isSquare_swap {G : SimpleGraph V} {S T : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G S T a₁ b₁ b₂ a₂) : IsSquare G T S b₂ a₂ a₁ b₁ := by
  refine ⟨?_, h.2.2.2.2, h.2.2.2.1, h.2.2.1, h.2.1⟩
  have := HoleBasics.isHoleList_rotate h.1 2
  simpa [List.rotate_eq_drop_append_take] using this

theorem squareConnected_symm {G : SimpleGraph V} {S T : Set V}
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

theorem exists_square_of_mem_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {t : V} (ht : t ∈ T) :
    ∃ a₁ b₂ a₂, IsSquare G S T a₁ t b₂ a₂ := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left (squareConnected_symm h) ht
  exact ⟨b₁, a₂, b₂, isSquare_rev (isSquare_swap hsq)⟩

/-- Every vertex of `S` has a neighbour in `T`. -/
theorem exists_adj_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {s : V} (hs : s ∈ S) : ∃ t ∈ T, G.Adj s t := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left h hs
  exact ⟨b₁, hsq.2.2.2.1, (CubeMajorCoreContradiction.square_adj hsq).1⟩

/-- Every vertex of `S` has a non-neighbour in `T`. -/
theorem exists_not_adj_right {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {s : V} (hs : s ∈ S) : ∃ t ∈ T, ¬ G.Adj s t := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left h hs
  exact ⟨b₂, hsq.2.2.2.2, (CubeMajorCoreContradiction.square_adj hsq).2.2.2.2.1⟩

theorem exists_adj_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {t : V} (ht : t ∈ T) : ∃ s ∈ S, G.Adj t s :=
  exists_adj_right (squareConnected_symm h) ht

theorem exists_not_adj_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {t : V} (ht : t ∈ T) : ∃ s ∈ S, ¬ G.Adj t s :=
  exists_not_adj_right (squareConnected_symm h) ht

/-! ## Adjoining one new vertex to each side of a square-connected pair -/

theorem squareConnected_adjoin_both {G : SimpleGraph V} {S T : Set V} {x y : V}
    (h : SquareConnected G S T) (_hxS : x ∉ S) (_hyT : y ∉ T)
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
    by_cases hSX : (S ∩ X).Nonempty
    · by_cases hSY : (S ∩ Y).Nonempty
      · obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ :=
          h.2.1 (S ∩ X) (S ∩ Y)
            (by
              ext u
              simp only [Set.mem_union, Set.mem_inter_iff]
              constructor
              · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
              · intro hu
                have : u ∈ X ∪ Y := by rw [hXY]; exact Or.inl hu
                rcases this with h' | h'
                · exact Or.inl ⟨hu, h'⟩
                · exact Or.inr ⟨hu, h'⟩)
            (by
              rw [Set.disjoint_left]
              rintro u ⟨-, hu⟩ ⟨-, hu'⟩
              exact (Set.disjoint_left.mp hdisj hu) hu')
            hSX hSY
        exact ⟨a₁, b₁, b₂, a₂, hmono hsq, h1.2, h2.2⟩
      · -- `Y ⊆ {x}` so `Y = {x}`
        have hYx : ∀ u ∈ Y, u = x := by
          intro u hu
          have : u ∈ S ∪ {x} := by rw [← hXY]; exact Or.inr hu
          rcases this with h' | h'
          · exact absurd ⟨u, h', hu⟩ hSY
          · exact h'
        obtain ⟨u, hu⟩ := hY
        have hxY : x ∈ Y := (hYx u hu) ▸ hu
        have hSXsub : S ⊆ X := by
          intro s hs
          have : s ∈ X ∪ Y := by rw [hXY]; exact Or.inl hs
          rcases this with h' | h'
          · exact h'
          · exact absurd ⟨s, hs, h'⟩ hSY
        exact ⟨ca₂, cb₂, cb₁, x, isSquare_rev hcS, hSXsub hca₂, hxY⟩
    · have hXx : ∀ u ∈ X, u = x := by
        intro u hu
        have : u ∈ S ∪ {x} := by rw [← hXY]; exact Or.inl hu
        rcases this with h' | h'
        · exact absurd ⟨u, h', hu⟩ hSX
        · exact h'
      obtain ⟨u, hu⟩ := hX
      have hxX : x ∈ X := (hXx u hu) ▸ hu
      have hSYsub : S ⊆ Y := by
        intro s hs
        have : s ∈ X ∪ Y := by rw [hXY]; exact Or.inl hs
        rcases this with h' | h'
        · exact absurd ⟨s, hs, h'⟩ hSX
        · exact h'
      exact ⟨x, cb₁, cb₂, ca₂, hcS, hxX, hSYsub hca₂⟩
  · -- partitions of `T ∪ {y}`
    intro X Y hXY hdisj hX hY
    by_cases hTX : (T ∩ X).Nonempty
    · by_cases hTY : (T ∩ Y).Nonempty
      · obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ :=
          h.2.2 (T ∩ X) (T ∩ Y)
            (by
              ext u
              simp only [Set.mem_union, Set.mem_inter_iff]
              constructor
              · rintro (⟨hu, -⟩ | ⟨hu, -⟩) <;> exact hu
              · intro hu
                have : u ∈ X ∪ Y := by rw [hXY]; exact Or.inl hu
                rcases this with h' | h'
                · exact Or.inl ⟨hu, h'⟩
                · exact Or.inr ⟨hu, h'⟩)
            (by
              rw [Set.disjoint_left]
              rintro u ⟨-, hu⟩ ⟨-, hu'⟩
              exact (Set.disjoint_left.mp hdisj hu) hu')
            hTX hTY
        exact ⟨a₁, b₁, b₂, a₂, hmono hsq, h1.2, h2.2⟩
      · have hYy : ∀ u ∈ Y, u = y := by
          intro u hu
          have : u ∈ T ∪ {y} := by rw [← hXY]; exact Or.inr hu
          rcases this with h' | h'
          · exact absurd ⟨u, h', hu⟩ hTY
          · exact h'
        obtain ⟨u, hu⟩ := hY
        have hyY : y ∈ Y := (hYy u hu) ▸ hu
        have hTXsub : T ⊆ X := by
          intro t ht
          have : t ∈ X ∪ Y := by rw [hXY]; exact Or.inl ht
          rcases this with h' | h'
          · exact h'
          · exact absurd ⟨t, ht, h'⟩ hTY
        exact ⟨da₂, db₂, y, da₁, isSquare_rev hcT, hTXsub hdb₂, hyY⟩
    · have hXy : ∀ u ∈ X, u = y := by
        intro u hu
        have : u ∈ T ∪ {y} := by rw [← hXY]; exact Or.inl hu
        rcases this with h' | h'
        · exact absurd ⟨u, h', hu⟩ hTX
        · exact h'
      obtain ⟨u, hu⟩ := hX
      have hyX : y ∈ X := (hXy u hu) ▸ hu
      have hTYsub : T ⊆ Y := by
        intro t ht
        have : t ∈ X ∪ Y := by rw [hXY]; exact Or.inl ht
        rcases this with h' | h'
        · exact absurd ⟨t, ht, h'⟩ hTX
        · exact h'
      exact ⟨da₁, y, db₂, da₂, hcT, hyX, hTYsub hdb₂⟩

/-! ## Elementary complement bookkeeping -/

theorem adj_of_not_compl_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    (h : ¬ Gᶜ.Adj u v) : G.Adj u v := by
  simp only [SimpleGraph.compl_adj, not_and, not_not] at h
  exact h hne

theorem not_adj_of_compl_adj {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) : ¬ G.Adj u v := by
  simp only [SimpleGraph.compl_adj] at h
  exact h.2

theorem complete_symm {G : SimpleGraph V} {X Y : Set V} (h : Complete G X Y) :
    Complete G Y X := fun y hy x hx => (h x hx y hy).symm

/-! ## The `(A,B,C,D) ↦ (B,A,D,C)` symmetry of a cube -/

theorem union4_swap (A B C D : Set V) : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := by
  ext u; simp only [Set.mem_union]; tauto

theorem cube_swap {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    IsCube G B A D C := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := h
  exact ⟨⟨⟨dAB.symm, dBD, dBC, dAD, dAC, dCD.symm⟩, nB, nA, nD, nC⟩,
    ⟨cBD, cAC, aBC, aAD⟩, squareConnected_symm sAB, squareConnected_symm sCD⟩

theorem maximalCube_swap {G : SimpleGraph V} {A B C D : Set V} (h : MaximalCube G A B C D) :
    MaximalCube G B A D C := by
  refine ⟨cube_swap h.1, ?_⟩
  intro A' B' C' D' hcube hBA' hAB' hDC' hCD'
  obtain ⟨e1, e2, e3, e4⟩ := h.2 B' A' D' C' (cube_swap hcube) hAB' hBA' hCD' hDC'
  exact ⟨e2, e1, e4, e3⟩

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
    exact complete_symm h3

/-! ## The bad sets of the proof of 14.2 -/

/-- The negation of the first assertion of 14.2, for a single connected set of minor
vertices `F`. -/
def Bad (G : SimpleGraph V) (A B C D F : Set V) : Prop :=
  F ⊆ (A ∪ B ∪ C ∪ D)ᶜ ∧ ConnectedSet G F ∧
    (∀ v ∈ F, MinorForCube G A B C D v) ∧
    ¬ (attachments G F (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
       attachments G F (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
       attachments G F (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
       attachments G F (A ∪ B ∪ C ∪ D) ⊆ B ∪ D)

theorem bad_swap {G : SimpleGraph V} {A B C D F : Set V} (h : Bad G A B C D F) :
    Bad G B A D C F := by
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

/-- PAPER (printed p. 88): *"We may assume that `X` meets both of `A`, `D`."*  A non-local
attachment set always meets one of the two *diagonal* pairs `{A, D}`, `{B, C}`; the
`(A,B,C,D) ↦ (B,A,D,C)` symmetry exchanges the two, which is what licenses the *"we may
assume"*. -/
theorem meets_diagonal {G : SimpleGraph V} {A B C D F : Set V} (h : Bad G A B C D F) :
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

theorem mem_dropLast_iff {l : List V} {x : V} :
    x ∈ l.dropLast ↔ ∃ (i : ℕ) (h : i < l.length), i + 1 < l.length ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hl : l.dropLast.length = l.length - 1 := by simp
    rw [hl] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, hi2, rfl⟩
    exact ⟨i, by simp only [List.length_dropLast]; omega, by simp⟩

theorem mem_tail_iff {l : List V} {x : V} :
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

theorem mem_drop_iff {l : List V} {m : ℕ} {x : V} :
    x ∈ l.drop m ↔ ∃ (i : ℕ) (h : i < l.length), m ≤ i ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_drop] at hi
    exact ⟨m + i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, hmi, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
    exact ⟨j, by simp only [List.length_drop]; omega, by simp⟩

theorem mem_take_iff {l : List V} {m : ℕ} {x : V} :
    x ∈ l.take m ↔ ∃ (i : ℕ) (h : i < l.length), i < m ∧ l[i]'h = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_take] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, him, rfl⟩
    exact ⟨i, by simp only [List.length_take]; omega, by simp⟩

theorem getElem_mem_dropLast {l : List V} {i : ℕ} (h : i < l.length) (h2 : i + 1 < l.length) :
    l[i]'h ∈ l.dropLast := mem_dropLast_iff.mpr ⟨i, h, h2, rfl⟩

theorem getElem_mem_tail {l : List V} {i : ℕ} (h : i < l.length) (h1 : 1 ≤ i) :
    l[i]'h ∈ l.tail := mem_tail_iff.mpr ⟨i, h, h1, rfl⟩

theorem interior_getElem (p : List V) (k : ℕ) (hk : k < (SPGT.interior p).length) :
    (SPGT.interior p)[k]'hk = p[k + 1]'(by
      have := PathBasics.interior_length p; omega) := by
  have h := List.getElem_of_eq (PathBasics.interior_eq_drop_take p) hk
  rw [h]
  simp

/-! ## The configuration produced by the first paragraph of the printed proof -/

/-- PAPER (printed p. 88): *"Since all vertices in `F` are minor, it follows that `F` is a
path `f₁-f₂-⋯-f_k` of length `≥ 1`.  We may assume `f₁` is the unique vertex of `F` with a
neighbour in `A`, and `f_k` is the unique vertex of `F` with a neighbour in `D`.  Let `X₁, X₂`
be the sets of attachments in `V(K)` of `F \ {f_k}`, `F \ {f₁}` respectively.  From the
minimality of `F` it follows that `X₁` is a subset of one of `A ∪ B`, `A ∪ C`, and `X₂` is a
subset of one of `B ∪ D`, `C ∪ D`."* -/
structure PathConfig (G : SimpleGraph V) (A B C D : Set V) (f : List V) (a d : V) : Prop where
  path : IsPathList G f
  len : 2 ≤ f.length
  outside : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D
  memA : a ∈ A
  memD : d ∈ D
  adjA : ∀ (i : ℕ) (hi : i < f.length), G.Adj a (f[i]'hi) ↔ i = 0
  adjD : ∀ (i : ℕ) (hi : i < f.length), G.Adj d (f[i]'hi) ↔ i = f.length - 1
  uniqA : ∀ (i : ℕ) (hi : i < f.length), (∃ x ∈ A, G.Adj x (f[i]'hi)) → i = 0
  uniqD : ∀ (i : ℕ) (hi : i < f.length), (∃ x ∈ D, G.Adj x (f[i]'hi)) → i = f.length - 1
  minor : ∀ z ∈ f, MinorForCube G A B C D z
  locX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
          attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C
  locX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D ∨
          attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D

theorem exists_pathConfig {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D)
    (F : Set V) (hbad : Bad G A B C D F)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ¬ Bad G A B C D F')
    (a d : V) (haX : a ∈ attachments G F (A ∪ B ∪ C ∪ D)) (haA : a ∈ A)
    (hdX : d ∈ attachments G F (A ∪ B ∪ C ∪ D)) (hdD : d ∈ D) :
    ∃ f : List V, F = {z : V | z ∈ f} ∧ PathConfig G A B C D f a d := by
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  obtain ⟨hFK, hFconn, hFminor, hFloc⟩ := hbad
  have haK : a ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inl haA))
  have hdK : d ∈ A ∪ B ∪ C ∪ D := Or.inr hdD
  -- a set attached to both `a ∈ A` and `d ∈ D` is never local
  have hnotlocal : ∀ S : Set V, a ∈ attachments G S (A ∪ B ∪ C ∪ D) →
      d ∈ attachments G S (A ∪ B ∪ C ∪ D) →
      ¬ (attachments G S (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
         attachments G S (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
         attachments G S (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
         attachments G S (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) := by
    rintro S ha hd (h | h | h | h)
    · rcases h hd with h' | h'
      · exact Set.disjoint_left.mp dAD h' hdD
      · exact Set.disjoint_left.mp dBD h' hdD
    · rcases h ha with h' | h'
      · exact Set.disjoint_left.mp dAC haA h'
      · exact Set.disjoint_left.mp dAD haA h'
    · rcases h hd with h' | h'
      · exact Set.disjoint_left.mp dAD h' hdD
      · exact Set.disjoint_left.mp dCD h' hdD
    · rcases h ha with h' | h'
      · exact Set.disjoint_left.mp dAB haA h'
      · exact Set.disjoint_left.mp dAD haA h'
  have haF : a ∉ F := fun h => (hFK h) haK
  have hdF : d ∉ F := fun h => (hFK h) hdK
  have hne : a ≠ d := by
    intro he
    rw [he] at haA
    exact Set.disjoint_left.mp dAD haA hdD
  have hnadj : ¬ G.Adj a d := aAD a haA d hdD
  obtain ⟨p, hp, h3, hint, hintconn, ⟨ea, hea, hadja⟩, ⟨ed, hed, hadjd⟩⟩ :=
    MinimalConnectedIsPath.exists_path_interior_attached hFconn hne hnadj haF hdF haX.2 hdX.2
  have hpl : IsPathList G p := hp.1
  have hfsubF : {z : V | z ∈ SPGT.interior p} ⊆ F := hint
  have haatt : a ∈ attachments G {z : V | z ∈ SPGT.interior p} (A ∪ B ∪ C ∪ D) :=
    ⟨haK, ea, hea, hadja⟩
  have hdatt : d ∈ attachments G {z : V | z ∈ SPGT.interior p} (A ∪ B ∪ C ∪ D) :=
    ⟨hdK, ed, hed, hadjd⟩
  have hFeq : F = {z : V | z ∈ SPGT.interior p} := by
    by_contra hcon
    refine hnotlocal _ haatt hdatt ?_
    by_contra hloc
    exact hmin _ hfsubF (fun he => hcon he.symm)
      ⟨hfsubF.trans hFK, hintconn, fun v hv => hFminor v (hfsubF hv), hloc⟩
  refine ⟨SPGT.interior p, hFeq, ?_⟩
  set f := SPGT.interior p with hfdef
  have hfK : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D := by
    intro z hz
    exact hFK (by rw [hFeq]; exact hz)
  have hfminor : ∀ z ∈ f, MinorForCube G A B C D z := by
    intro z hz
    exact hFminor z (by rw [hFeq]; exact hz)
  have hflen : f.length = p.length - 2 := PathBasics.interior_length p
  have hfne : f ≠ [] := PathBasics.interior_ne_nil hpl h3
  have hf1 : 1 ≤ f.length := List.length_pos_of_ne_nil hfne
  have hfpath : IsPathList G f := by
    rw [hfdef, PathBasics.interior_eq_drop_take]
    exact PathBasics.isPathList_take (PathBasics.isPathList_drop hpl (by omega)) (by omega)
  have hfnd : f.Nodup := PathBasics.path_nodup hfpath
  have hfget : ∀ (i : ℕ) (hi : i < f.length), f[i]'hi = p[i + 1]'(by omega) := by
    intro i hi
    exact interior_getElem p i hi
  have h0 : p[0]'(by omega) = a := PathBasics.getElem_zero_of_head? hp.2.1 (by omega)
  have hlastp : p[p.length - 1]'(by omega) = d :=
    PathBasics.getElem_last_of_getLast? hp.2.2 (by omega)
  have hadjA : ∀ (i : ℕ) (hi : i < f.length), (G.Adj a (f[i]'hi) ↔ i = 0) := by
    intro i hi
    rw [hfget i hi, ← h0, PathBasics.path_adj_iff hpl (by omega) (by omega)]
    omega
  have hadjD : ∀ (i : ℕ) (hi : i < f.length), (G.Adj d (f[i]'hi) ↔ i = f.length - 1) := by
    intro i hi
    rw [hfget i hi, ← hlastp, PathBasics.path_adj_iff hpl (by omega) (by omega)]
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
  -- uniqueness of the `A`-attached and `D`-attached vertices of `f`
  have huniqA : ∀ (i : ℕ) (hi : i < f.length), (∃ x ∈ A, G.Adj x (f[i]'hi)) → i = 0 := by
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
    have hne' : {z : V | z ∈ f.drop i} ≠ {z : V | z ∈ f} := by
      intro he
      refine hnotmem ?_
      have : (f[0]'(by omega)) ∈ {z : V | z ∈ f} := List.getElem_mem _
      rw [← he] at this
      exact this
    have hconn' : ConnectedSet G {z : V | z ∈ f.drop i} :=
      InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
        (PathBasics.isPathList_drop hfpath hi)
    have hxatt : x ∈ attachments G {z : V | z ∈ f.drop i} (A ∪ B ∪ C ∪ D) :=
      ⟨Or.inl (Or.inl (Or.inl hxA)), f[i]'hi, mem_drop_iff.mpr ⟨i, hi, le_refl i, rfl⟩, hxadj⟩
    have hdatt' : d ∈ attachments G {z : V | z ∈ f.drop i} (A ∪ B ∪ C ∪ D) :=
      ⟨hdK, f[f.length - 1]'(by omega),
        mem_drop_iff.mpr ⟨f.length - 1, by omega, by omega, rfl⟩,
        (hadjD (f.length - 1) (by omega)).mpr rfl⟩
    -- `x ∈ A` and `d ∈ D` make the attachment set non-local
    rcases hlocal_of_proper _ hsub hne' hconn' with h | h | h | h
    · rcases h hdatt' with h' | h'
      · exact Set.disjoint_left.mp dAD h' hdD
      · exact Set.disjoint_left.mp dBD h' hdD
    · rcases h hxatt with h' | h'
      · exact Set.disjoint_left.mp dAC hxA h'
      · exact Set.disjoint_left.mp dAD hxA h'
    · rcases h hdatt' with h' | h'
      · exact Set.disjoint_left.mp dAD h' hdD
      · exact Set.disjoint_left.mp dCD h' hdD
    · rcases h hxatt with h' | h'
      · exact Set.disjoint_left.mp dAB hxA h'
      · exact Set.disjoint_left.mp dAD hxA h'
  have huniqD : ∀ (i : ℕ) (hi : i < f.length),
      (∃ x ∈ D, G.Adj x (f[i]'hi)) → i = f.length - 1 := by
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
    have hne' : {z : V | z ∈ f.take (i + 1)} ≠ {z : V | z ∈ f} := by
      intro he
      refine hnotmem ?_
      have : (f[f.length - 1]'(by omega)) ∈ {z : V | z ∈ f} := List.getElem_mem _
      rw [← he] at this
      exact this
    have hconn' : ConnectedSet G {z : V | z ∈ f.take (i + 1)} :=
      InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
        (PathBasics.isPathList_take hfpath (by omega))
    have hmemi : (f[i]'hi) ∈ f.take (i + 1) :=
      List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
    have hmem0 : (f[0]'(by omega)) ∈ f.take (i + 1) :=
      List.mem_iff_getElem.mpr ⟨0, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
    have hxatt : x ∈ attachments G {z : V | z ∈ f.take (i + 1)} (A ∪ B ∪ C ∪ D) :=
      ⟨Or.inr hxD, f[i]'hi, hmemi, hxadj⟩
    have haatt' : a ∈ attachments G {z : V | z ∈ f.take (i + 1)} (A ∪ B ∪ C ∪ D) :=
      ⟨haK, f[0]'(by omega), hmem0, (hadjA 0 (by omega)).mpr rfl⟩
    rcases hlocal_of_proper _ hsub hne' hconn' with h | h | h | h
    · rcases h hxatt with h' | h'
      · exact Set.disjoint_left.mp dAD h' hxD
      · exact Set.disjoint_left.mp dBD h' hxD
    · rcases h haatt' with h' | h'
      · exact Set.disjoint_left.mp dAC haA h'
      · exact Set.disjoint_left.mp dAD haA h'
    · rcases h hxatt with h' | h'
      · exact Set.disjoint_left.mp dAD h' hxD
      · exact Set.disjoint_left.mp dCD h' hxD
    · rcases h haatt' with h' | h'
      · exact Set.disjoint_left.mp dAB haA h'
      · exact Set.disjoint_left.mp dAD haA h'
  -- the two sets `X₁`, `X₂`
  have hlocX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
      attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C := by
    have hsub : {z : V | z ∈ f.dropLast} ⊆ {z : V | z ∈ f} :=
      fun z hz => List.dropLast_subset _ hz
    have hnotmem : (f[f.length - 1]'(by omega)) ∉ f.dropLast := by
      intro hmem
      obtain ⟨j, hj, hj2, hje⟩ := mem_dropLast_iff.mp hmem
      have := (List.Nodup.getElem_inj_iff hfnd).mp hje
      omega
    have hne' : {z : V | z ∈ f.dropLast} ≠ {z : V | z ∈ f} := by
      intro he
      refine hnotmem ?_
      have : (f[f.length - 1]'(by omega)) ∈ {z : V | z ∈ f} := List.getElem_mem _
      rw [← he] at this
      exact this
    have hpath' : IsPathList G f.dropLast := by
      rw [List.dropLast_eq_take]
      exact PathBasics.isPathList_take hfpath (by omega)
    have hconn' : ConnectedSet G {z : V | z ∈ f.dropLast} :=
      InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hpath'
    have haatt' : a ∈ attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) :=
      ⟨haK, f[0]'(by omega), getElem_mem_dropLast (by omega) (by omega),
        (hadjA 0 (by omega)).mpr rfl⟩
    rcases hlocal_of_proper _ hsub hne' hconn' with h | h | h | h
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
  have hlocX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D ∨
      attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D := by
    have hsub : {z : V | z ∈ f.tail} ⊆ {z : V | z ∈ f} :=
      fun z hz => List.tail_subset _ hz
    have hnotmem : (f[0]'(by omega)) ∉ f.tail := by
      intro hmem
      obtain ⟨j, hj, hj1, hje⟩ := mem_tail_iff.mp hmem
      have := (List.Nodup.getElem_inj_iff hfnd).mp hje
      omega
    have hne' : {z : V | z ∈ f.tail} ≠ {z : V | z ∈ f} := by
      intro he
      refine hnotmem ?_
      have : (f[0]'(by omega)) ∈ {z : V | z ∈ f} := List.getElem_mem _
      rw [← he] at this
      exact this
    have hpath' : IsPathList G f.tail := by
      rw [← List.drop_one]
      exact PathBasics.isPathList_drop hfpath (by omega)
    have hconn' : ConnectedSet G {z : V | z ∈ f.tail} :=
      InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hpath'
    have hdatt' : d ∈ attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) :=
      ⟨hdK, f[f.length - 1]'(by omega), getElem_mem_tail (by omega) (by omega),
        (hadjD (f.length - 1) (by omega)).mpr rfl⟩
    rcases hlocal_of_proper _ hsub hne' hconn' with h | h | h | h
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
  exact ⟨hfpath, hk2, hfK, haA, hdD, hadjA, hadjD, huniqA, huniqD, hfminor, hlocX1, hlocX2⟩

/-! ## Building the holes and prisms of the printed proof -/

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

/-- Three paths glued cyclically form a hole.  Every hole of the printed proof of 14.2 has
this shape: a single vertex of `V(K)`, the path `f₁-⋯-f_k`, and a short return path through
`V(K)`. -/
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
  refine CyclicPathConcatenationIsHole.isHoleList_flatMap_of_cyclic G [P₀, P₁, P₂]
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

/-- Assembling `FormPrism` from the data the paper writes down. -/
theorem formPrism_of_data {G : SimpleGraph V}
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

theorem no_odd_hole {G : SimpleGraph V} (hG : Berge G) {c : List V} (h : IsHoleList G c) :
    Even c.length := hG.1 c h

theorem isPathFrom_self {G : SimpleGraph V} {l : List V} (h : IsPathList G l)
    (hpos : 0 < l.length) :
    IsPathFrom G l (l[0]'hpos) (l[l.length - 1]'(by omega)) := by
  refine ⟨h, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)]

theorem isPathFrom_take {G : SimpleGraph V} {l : List V} (h : IsPathList G l) {m : ℕ}
    (hm : 0 < m) (hml : m < l.length) :
    IsPathFrom G (l.take (m + 1)) (l[0]'(by omega)) (l[m]'hml) := by
  simpa using PathBasics.isPathFrom_slice h hm hml

theorem getElem_eq_iff {l : List V} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj ↔ i = j :=
  List.Nodup.getElem_inj_iff hnd

/-- From an antisquare through `d`: every vertex of `D` has a neighbour in `C`. -/
theorem exists_adj_of_mem_right {G : SimpleGraph V} {C D : Set V} (hdisj : Disjoint C D)
    (h : SquareConnected Gᶜ C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, G.Adj c d := by
  obtain ⟨c, hcC, hnadj⟩ := exists_not_adj_left h hd
  have hne : d ≠ c := fun he => Set.disjoint_left.mp hdisj hcC (he ▸ hd)
  exact ⟨c, hcC, (adj_of_not_compl_adj hne hnadj).symm⟩

/-- From an antisquare through `d`: every vertex of `D` has a non-neighbour in `C`. -/
theorem exists_not_adj_of_mem_right {G : SimpleGraph V} {C D : Set V}
    (h : SquareConnected Gᶜ C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, ¬ G.Adj c d := by
  obtain ⟨c, hcC, hadj⟩ := exists_adj_left h hd
  exact ⟨c, hcC, fun hh => not_adj_of_compl_adj hadj hh.symm⟩

theorem exists_adj_of_mem_left {G : SimpleGraph V} {C D : Set V} (hdisj : Disjoint C D)
    (h : SquareConnected Gᶜ C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, G.Adj c d := by
  obtain ⟨d, hdD, hnadj⟩ := exists_not_adj_right h hc
  have hne : c ≠ d := fun he => Set.disjoint_left.mp hdisj hc (he ▸ hdD)
  exact ⟨d, hdD, adj_of_not_compl_adj hne hnadj⟩

theorem exists_not_adj_of_mem_left {G : SimpleGraph V} {C D : Set V}
    (h : SquareConnected Gᶜ C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, ¬ G.Adj c d := by
  obtain ⟨d, hdD, hadj⟩ := exists_adj_right h hc
  exact ⟨d, hdD, not_adj_of_compl_adj hadj⟩

theorem noK4_of_inF3 {G : SimpleGraph V} (hG : InF3 G) :
    ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H := by
  rintro ⟨n, H, K', ⟨hsub, ⟨φ⟩⟩, -⟩
  exact (hG.2 n H hsub).1 ⟨K', ⟨φ.symm⟩⟩

/-! ## Claim (1) -/

/-- PAPER (printed p. 88, inside (1)): *"If `k` is even, choose `a ∈ A` adjacent to `f₁`, and
`d ∈ D` adjacent to `f_k`, and `c ∈ C` adjacent to `d`; then `a-f₁-⋯-f_k-d-c-a` is an odd hole,
a contradiction."* -/
theorem claim_one_even {G : SimpleGraph V} {A B C D : Set V}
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
      ⟨PathBasics.isPathList_singleton G a, rfl, rfl⟩
      (isPathFrom_self hfpath hfpos)
      ⟨PathBasics.isPathList_pair hcd.symm, rfl, rfl⟩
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
          exact absurd hadj.symm (aAD y haA x hdD)
        · rintro ⟨h, -⟩
          exact absurd h hdc
      · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => (cAC y haA x hcC).symm⟩
    · simp only [List.length_cons, List.length_nil]
      omega
  have hlen : ([a] ++ f ++ [d, c]).length = f.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hev := no_odd_hole hG.1.1 hhole
  rw [hlen] at hev
  obtain ⟨m, hm⟩ := hkeven
  obtain ⟨n, hn⟩ := hev
  omega

/-- PAPER (printed p. 88, inside (1)): *"Suppose first that `f₁` is complete to `A`.  Since it
is minor, it has no neighbours in `B` (for no vertex in `B` is `A`-complete).  If there are no
edges between `B` and `F`, let `a₁-b₁-b₂-a₂-a₁` be a square, and let `d ∈ D` be adjacent to
`f_k`; then `a₁-b₁`, `a₂-b₂`, `f₁-⋯-f_k-d` form a long prism, a contradiction."*  This is the
`B`-anticomplete half of the `A`-complete sub-case. -/
theorem claim_one_odd_Acomp_noB {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hk3 : 3 ≤ f.length)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi)) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD, hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left sAB haA
  have ha₂A : a₂ ∈ A := hsq.2.2.1
  have hb₁B : b₁ ∈ B := hsq.2.2.2.1
  have hb₂B : b₂ ∈ B := hsq.2.2.2.2
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    CubeMajorCoreContradiction.square_adj hsq
  -- the third path `f₁-⋯-f_k-d`
  have hdnotf : d ∉ f := fun hmem => hfne d hmem d (hmD hdD) rfl
  have hP₃ : IsPathFrom G (f ++ [d]) (f[0]'hfpos) d := by
    refine PathGlue.glue_path (isPathFrom_self hfpath hfpos)
      (⟨PathBasics.isPathList_singleton G d, rfl, rfl⟩) ?_ ?_
    · intro x hx hmem
      simp only [List.mem_singleton] at hmem
      exact hfne x hx d (hmD hdD) hmem
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.mem_singleton] at hy
      subst hy
      constructor
      · intro hadj
        exact ⟨(getElem_eq_iff hfnd hi (by omega)).mpr ((hadjD i hi).mp hadj.symm), rfl⟩
      · rintro ⟨h, -⟩
        exact ((hadjD i hi).mpr ((getElem_eq_iff hfnd hi (by omega)).mp h)).symm
  have hprism : FormPrism G ![a, a₂, f[0]'hfpos] ![b₁, b₂, d] [a, b₁] [a₂, b₂] (f ++ [d]) := by
    refine formPrism_of_data e30.symm (hAcomp a haA hfpos).symm (hAcomp a₂ ha₂A hfpos).symm
      e12 (cBD b₁ hb₁B d hdD) (cBD b₂ hb₂B d hdD)
      ne01 ne02 (by rintro rfl; exact Set.disjoint_left.mp dAD haA hdD)
      ne13.symm ne23.symm (by rintro rfl; exact Set.disjoint_left.mp dAD ha₂A hdD)
      (hfne _ (List.getElem_mem hfpos) b₁ (hmB hb₁B))
      (hfne _ (List.getElem_mem hfpos) b₂ (hmB hb₂B))
      (hfne _ (List.getElem_mem hfpos) d (hmD hdD))
      ⟨PathBasics.isPathList_pair e01, rfl, rfl⟩
      ⟨PathBasics.isPathList_pair e23.symm, rfl, rfl⟩ hP₃ ?_ ?_ ?_
    · intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => e30.symm⟩
      · exact ⟨fun hadj => absurd hadj n02,
          by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [absurd h ne23, absurd h ne01]⟩
      · exact ⟨fun hadj => absurd hadj n13,
          by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [absurd h ne01.symm, absurd h ne23.symm]⟩
      · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => e12⟩
    · intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases List.mem_append.mp hv with hv' | hv'
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
        rcases hu with rfl | rfl
        · rw [hadjA i hi]
          constructor
          · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact (getElem_eq_iff hfnd hi hfpos).mp h
            · exact absurd h ne01
        · constructor
          · intro hadj; exact absurd hadj (hnoB u hb₁B i hi)
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h ne01.symm
            · exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
      · simp only [List.mem_singleton] at hv'
        subst hv'
        rcases hu with rfl | rfl
        · constructor
          · intro hadj; exact absurd hadj (aAD u haA v hdD)
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact absurd h.symm (hfne _ (List.getElem_mem hfpos) v (hmD hdD))
            · exact absurd h ne01
        · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => cBD u hb₁B v hdD⟩
    · intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases List.mem_append.mp hv with hv' | hv'
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
        rcases hu with rfl | rfl
        · constructor
          · intro hadj
            have : i = 0 := huniqA i hi ⟨u, ha₂A, hadj⟩
            exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr this⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · rw [h]
              exact (hAcomp u ha₂A hfpos).symm
            · exact absurd h ne23.symm
        · constructor
          · intro hadj; exact absurd hadj (hnoB u hb₂B i hi)
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h ne23
            · exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
      · simp only [List.mem_singleton] at hv'
        subst hv'
        rcases hu with rfl | rfl
        · constructor
          · intro hadj; exact absurd hadj (aAD u ha₂A v hdD)
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact absurd h.symm (hfne _ (List.getElem_mem hfpos) v (hmD hdD))
            · exact absurd h ne23.symm
        · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => cBD u hb₂B v hdD⟩
  have hlong : 1 < pathLength (f ++ [d]) := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
    omega
  exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩

/-- PAPER (printed p. 88, inside (1)): *"Choose `i` with `1 ≤ i ≤ k` minimum such that `f_i` has
a neighbour in `B`.  If `f_i` is not complete to `B`, choose a square `a₁-b₁-b₂-a₂-a₁` such that
`f_i` is adjacent to `b₁` and not to `b₂`; then `b₁` can be linked onto the triangle
`{f₁, a₁, a₂}`, via `b₁-f_i-⋯-f₁`, `b₁-a₁`, `b₁-b₂-a₂`, contrary to 2.4."* -/
theorem claim_one_odd_Acomp_link [Finite V] {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x)
    (i₀ : ℕ) (hi₀ : i₀ < f.length) (hi₀pos : 1 ≤ i₀)
    (hb₀ : ∃ b ∈ B, G.Adj (f[i₀]'hi₀) b)
    (hnotcomp : ∃ b ∈ B, ¬ G.Adj (f[i₀]'hi₀) b)
    (hminB : ∀ (j : ℕ) (hj : j < f.length), j < i₀ → ∀ b ∈ B, ¬ G.Adj (f[j]'hj) b) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD, hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  -- the square with `f_i` adjacent to `b₁` and not to `b₂`
  obtain ⟨b, hbB, hbadj⟩ := hb₀
  obtain ⟨b', hb'B, hb'adj⟩ := hnotcomp
  obtain ⟨a₁, b₁, b₂, a₂, hsq, hb₁P, hb₂P⟩ :=
    exists_square_cross_right sAB {x : V | G.Adj (f[i₀]'hi₀) x} ⟨b, hbB, hbadj⟩
      ⟨b', hb'B, hb'adj⟩
  have ha₁A : a₁ ∈ A := hsq.2.1
  have ha₂A : a₂ ∈ A := hsq.2.2.1
  have hb₁B : b₁ ∈ B := hsq.2.2.2.1
  have hb₂B : b₂ ∈ B := hsq.2.2.2.2
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    CubeMajorCoreContradiction.square_adj hsq
  -- decoding membership in the initial stretch `f₁-⋯-f_i`
  have hmemtake : ∀ x ∈ f.take (i₀ + 1), ∃ (j : ℕ) (hj : j < f.length), j ≤ i₀ ∧ f[j]'hj = x := by
    intro x hx
    obtain ⟨j, hj, hji, hjx⟩ := mem_take_iff.mp hx
    exact ⟨j, hj, by omega, hjx⟩
  have hnoB_take : ∀ (j : ℕ) (hj : j < f.length), j ≤ i₀ → ¬ G.Adj (f[j]'hj) b₂ := by
    intro j hj hji
    rcases Nat.lt_or_ge j i₀ with h | h
    · exact hminB j hj h b₂ hb₂B
    · have : j = i₀ := by omega
      subst this
      exact hb₂P
  have hlink : VertexLinkedOntoTriangle G b₁ (f[0]'hfpos) a₁ a₂
      (f.take (i₀ + 1)) [a₁] [b₂, a₂] := by
    refine ⟨⟨PathBasics.isPathList_take hfpath (by omega),
        PathBasics.isPathList_singleton G a₁, PathBasics.isPathList_pair e23⟩,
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
  have h24 := PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_4 G hG.1.1 b₁ (f[0]'hfpos) a₁ a₂
    ⟨_, _, _, hlink⟩
  have hnf0 : ¬ G.Adj b₁ (f[0]'hfpos) := by
    intro hadj
    exact hminB 0 hfpos (by omega) b₁ hb₁B hadj.symm
  rcases h24 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  · exact hnf0 h
  · exact hnf0 h
  · exact n13 h

end PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCore
end
