/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MinorOrMajor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# From a double diamond to a maximal cube

A double diamond contains a cube, and a finite graph with a cube has a maximal cube. This file
proves both facts and shows that, for a maximal cube in a graph in `F₅`, every vertex outside the
cube is minor or major. These are the opening steps of the proof that a graph in `F₅` with no
decomposition has no double diamond.

## Main results

* `isCube_of_doubleDiamond`: the cube inside a double diamond
* `exists_maximalCube`: a maximal cube exists
* `minor_or_major`: every outside vertex is minor or major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### Four-vertex holes and two-element pairs -/

/-- Four pairwise distinct vertices form a duplicate-free list. -/
private theorem nodup_four' {x y z w : V} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w)
    (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) : ([x, y, z, w] : List V).Nodup := by
  simp [h1, h2, h3, h4, h5, h6]

/-- Four distinct vertices with cycle edges and non-adjacent diagonals form a 4-hole. -/
private theorem isHoleList_four' {G : SimpleGraph V} {x y z w : V}
    (hnd : ([x, y, z, w] : List V).Nodup)
    (e1 : G.Adj x y) (e2 : G.Adj y z) (e3 : G.Adj z w) (e4 : G.Adj w x)
    (n1 : ¬ G.Adj x z) (n2 : ¬ G.Adj y w) : IsHoleList G [x, y, z, w] := by
  have n1' : ¬ G.Adj z x := fun h => n1 h.symm
  have n2' : ¬ G.Adj w y := fun h => n2 h.symm
  refine ⟨by simp, hnd, ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [e1, e2, e3, e4, e1.symm, e2.symm, e3.symm, e4.symm, n1, n2, n1', n2']

/-- Two unordered pairs with no shared element are disjoint. -/
private theorem disjoint_pair {x y z w : V} (h1 : x ≠ z) (h2 : x ≠ w) (h3 : y ≠ z) (h4 : y ≠ w) :
    Disjoint ({x, y} : Set V) ({z, w} : Set V) := by
  rw [Set.disjoint_left]
  intro s hs ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

/-- Two pairs are complete to each other when all four cross-edges are present. -/
private theorem complete_pair {G : SimpleGraph V} {x y z w : V}
    (h1 : G.Adj x z) (h2 : G.Adj x w) (h3 : G.Adj y z) (h4 : G.Adj y w) :
    G.IsCompleteBetween ({x, y} : Set V) ({z, w} : Set V) := by
  intro s hs t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] <;> assumption

/-- Two pairs are anticomplete to each other when all four cross-edges are absent. -/
private theorem anticomplete_pair {G : SimpleGraph V} {x y z w : V}
    (h1 : ¬ G.Adj x z) (h2 : ¬ G.Adj x w) (h3 : ¬ G.Adj y z) (h4 : ¬ G.Adj y w) :
    G.IsAntiCompleteBetween ({x, y} : Set V) ({z, w} : Set V) := by
  intro s hs t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] <;> assumption

/-- A two-element pair is square-connected to another as soon as the two squares obtained by
swapping the roles both exist. -/
private theorem squareConnected_pair {G : SimpleGraph V} {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h₁ : IsSquare G ({a₁, a₂} : Set V) ({b₁, b₂} : Set V) a₁ b₁ b₂ a₂)
    (h₂ : IsSquare G ({a₁, a₂} : Set V) ({b₁, b₂} : Set V) a₂ b₂ b₁ a₁) :
    SquareConnected G ({a₁, a₂} : Set V) ({b₁, b₂} : Set V) := by
  have hsplit : ∀ (p q : V) (X Y : Set V), X ∪ Y = ({p, q} : Set V) → Disjoint X Y →
      X.Nonempty → Y.Nonempty → (p ∈ X ∧ q ∈ Y) ∨ (q ∈ X ∧ p ∈ Y) := by
    intro p q X Y hXY hd hX hY
    obtain ⟨s, hs⟩ := hX
    obtain ⟨t, ht⟩ := hY
    have hsm : s ∈ ({p, q} : Set V) := by rw [← hXY]; exact Or.inl hs
    have htm : t ∈ ({p, q} : Set V) := by rw [← hXY]; exact Or.inr ht
    have hst : s ≠ t := fun he => (Set.disjoint_left.mp hd hs) (by rw [he]; exact ht)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsm htm
    rcases hsm with hsm | hsm <;> rcases htm with htm | htm
    · exact absurd (hsm.trans htm.symm) hst
    · exact Or.inl ⟨by rw [← hsm]; exact hs, by rw [← htm]; exact ht⟩
    · exact Or.inr ⟨by rw [← hsm]; exact hs, by rw [← htm]; exact ht⟩
    · exact absurd (hsm.trans htm.symm) hst
  refine ⟨⟨⟨a₁, by simp, a₂, by simp, ha⟩, ⟨b₁, by simp, b₂, by simp, hb⟩⟩, ?_, ?_⟩
  · intro X Y hXY hd hX hY
    rcases hsplit a₁ a₂ X Y hXY hd hX hY with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a₁, b₁, b₂, a₂, h₁, h1, h2⟩
    · exact ⟨a₂, b₂, b₁, a₁, h₂, h1, h2⟩
  · intro X Y hXY hd hX hY
    rcases hsplit b₁ b₂ X Y hXY hd hX hY with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a₁, b₁, b₂, a₂, h₁, h1, h2⟩
    · exact ⟨a₂, b₂, b₁, a₁, h₂, h1, h2⟩

/-! ### The cube inside a double diamond -/

/-- A double diamond `a₁, …, a₄, b₁, …, b₄` gives the cube with `A = {a₁, a₂}`, `B = {b₁, b₂}`, `C =
{a₃, a₄}` and `D = {b₃, b₄}`. -/
theorem isCube_of_doubleDiamond {G : SimpleGraph V} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : V}
    (h : IsDoubleDiamond G a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) :
    IsCube G ({a₁, a₂} : Set V) ({b₁, b₂} : Set V) ({a₃, a₄} : Set V) ({b₃, b₄} : Set V) := by
  obtain ⟨hnd, ⟨e12, e13, e14, e23, e24, n34⟩, ⟨f12, f13, f14, f23, f24, m34⟩,
    ⟨g1, g2, g3, g4⟩, ⟨k12, k13, k14, k21, k23, k24, k31, k32, k34, k41, k42, k43⟩⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨p12, p13, p14, p15, p16, p17, p18⟩, ⟨p23, p24, p25, p26, p27, p28⟩,
    ⟨p34, p35, p36, p37, p38⟩, ⟨p45, p46, p47, p48⟩, ⟨p56, p57, p58⟩, ⟨p67, p68⟩, p78⟩ := hnd
  refine ⟨⟨⟨disjoint_pair p15 p16 p25 p26, disjoint_pair p13 p14 p23 p24,
      disjoint_pair p17 p18 p27 p28, disjoint_pair p35.symm p45.symm p36.symm p46.symm,
      disjoint_pair p57 p58 p67 p68, disjoint_pair p37 p38 p47 p48⟩,
    ⟨a₁, by simp⟩, ⟨b₁, by simp⟩, ⟨a₃, by simp⟩, ⟨b₃, by simp⟩⟩,
    ⟨complete_pair e13 e14 e23 e24, complete_pair f13 f14 f23 f24,
      anticomplete_pair k13 k14 k23 k24,
      anticomplete_pair (fun hx => k31 hx.symm) (fun hx => k41 hx.symm)
        (fun hx => k32 hx.symm) (fun hx => k42 hx.symm)⟩, ?_, ?_⟩
  · -- `(A,B)` is square-connected, via the squares `a₁-b₁-b₂-a₂` and `a₂-b₂-b₁-a₁`
    refine squareConnected_pair p12 p56 ⟨?_, by simp, by simp, by simp, by simp⟩
      ⟨?_, by simp, by simp, by simp, by simp⟩
    · exact isHoleList_four' (nodup_four' p15 p16 p12 p56 p25.symm p26.symm)
        g1 f12 g2.symm e12.symm k12 (fun hx => k21 hx.symm)
    · exact isHoleList_four' (nodup_four' p26 p25 p12.symm p56.symm p16.symm p15.symm)
        g2 f12.symm g1.symm e12 k21 (fun hx => k12 hx.symm)
  · -- `(C,D)` is antisquare-connected, via the *crossed* antisquares `a₃-b₄-b₃-a₄` and
    -- `a₄-b₃-b₄-a₃`
    unfold AntisquareConnected
    rw [Set.pair_comm b₃ b₄]
    refine squareConnected_pair p34 p78.symm ⟨?_, by simp, by simp, by simp, by simp⟩
      ⟨?_, by simp, by simp, by simp, by simp⟩
    · exact isHoleList_four' (nodup_four' p38 p37 p34 p78.symm p48.symm p47.symm)
        ⟨p38, k34⟩ ⟨p78.symm, fun hx => m34 hx.symm⟩ ⟨p47.symm, fun hx => k43 hx.symm⟩
        ⟨p34.symm, fun hx => n34 hx.symm⟩
        (fun hx => hx.2 g3) (fun hx => hx.2 g4.symm)
    · exact isHoleList_four' (nodup_four' p47 p48 p34.symm p78 p37.symm p38.symm)
        ⟨p47, k43⟩ ⟨p78, m34⟩ ⟨p38.symm, fun hx => k34 hx.symm⟩ ⟨p34, n34⟩
        (fun hx => hx.2 g4) (fun hx => hx.2 g3.symm)

/-! ### Maximal cubes -/

/-- A finite graph with a cube has a maximal cube. -/
theorem exists_maximalCube [Finite V] (G : SimpleGraph V)
    (hex : ∃ A B C D : Set V, IsCube G A B C D) :
    ∃ A B C D : Set V, MaximalCube G A B C D := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨A, B, C, D⟩, hcube, hmax⟩ :=
    exists_max_nat
      (fun (t : Set V × Set V × Set V × Set V) =>
        let (A, B, C, D) := t; IsCube G A B C D)
      (fun (t : Set V × Set V × Set V × Set V) =>
        let (A, B, C, D) := t; (A ∪ B ∪ C ∪ D).ncard) (Nat.card V)
      (fun _ _ => ncard_le_card _)
      (by obtain ⟨A, B, C, D, h⟩ := hex; exact ⟨⟨A, B, C, D⟩, h⟩)
  simp only at hcube hmax
  refine ⟨A, B, C, D, hcube, ?_⟩
  intro A' B' C' D' hcube' hA hB hC hD
  have hle := hmax ⟨A', B', C', D'⟩ hcube'
  simp only at hle
  have hsub : A ∪ B ∪ C ∪ D ⊆ A' ∪ B' ∪ C' ∪ D' := by
    rintro x (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (hA h)))
    · exact Or.inl (Or.inl (Or.inr (hB h)))
    · exact Or.inl (Or.inr (hC h))
    · exact Or.inr (hD h)
  have hUeq : A ∪ B ∪ C ∪ D = A' ∪ B' ∪ C' ∪ D' :=
    Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
  obtain ⟨⟨dA'B', dA'C', dA'D', dB'C', dB'D', dC'D'⟩, -⟩ := hcube'.1
  refine ⟨Set.Subset.antisymm hA ?_, Set.Subset.antisymm hB ?_, Set.Subset.antisymm hC ?_,
    Set.Subset.antisymm hD ?_⟩
  · intro x hx
    have hxU : x ∈ A ∪ B ∪ C ∪ D := by rw [hUeq]; exact Or.inl (Or.inl (Or.inl hx))
    rcases hxU with ((h | h) | h) | h
    · exact h
    · exact absurd (hB h) (Set.disjoint_left.mp dA'B' hx)
    · exact absurd (hC h) (Set.disjoint_left.mp dA'C' hx)
    · exact absurd (hD h) (Set.disjoint_left.mp dA'D' hx)
  · intro x hx
    have hxU : x ∈ A ∪ B ∪ C ∪ D := by rw [hUeq]; exact Or.inl (Or.inl (Or.inr hx))
    rcases hxU with ((h | h) | h) | h
    · exact absurd (hA h) (Set.disjoint_left.mp dA'B'.symm hx)
    · exact h
    · exact absurd (hC h) (Set.disjoint_left.mp dB'C' hx)
    · exact absurd (hD h) (Set.disjoint_left.mp dB'D' hx)
  · intro x hx
    have hxU : x ∈ A ∪ B ∪ C ∪ D := by rw [hUeq]; exact Or.inl (Or.inr hx)
    rcases hxU with ((h | h) | h) | h
    · exact absurd (hA h) (Set.disjoint_left.mp dA'C'.symm hx)
    · exact absurd (hB h) (Set.disjoint_left.mp dB'C'.symm hx)
    · exact h
    · exact absurd (hD h) (Set.disjoint_left.mp dC'D' hx)
  · intro x hx
    have hxU : x ∈ A ∪ B ∪ C ∪ D := by rw [hUeq]; exact Or.inr hx
    rcases hxU with ((h | h) | h) | h
    · exact absurd (hA h) (Set.disjoint_left.mp dA'D'.symm hx)
    · exact absurd (hB h) (Set.disjoint_left.mp dB'D'.symm hx)
    · exact absurd (hC h) (Set.disjoint_left.mp dC'D'.symm hx)
    · exact h

/-! ### The minor / major dichotomy -/

/-- Let `G` be in `F₅` and let `(A, B, C, D)` be a maximal cube. Then every vertex outside the cube
is minor or major for it. -/
theorem minor_or_major [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    {A B C D : Set V} (hcube : MaximalCube G A B C D) {v : V} (hv : v ∉ A ∪ B ∪ C ∪ D) :
    MinorForCube G A B C D v ∨ MajorForCube G A B C D v := by
  classical
  have := Fintype.ofFinite V
  rcases minor_or_major_of_maximalCube G hG A B C D hcube v hv
    (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) rfl with h | h
  · exact Or.inl ⟨hv, h.1, h.2⟩
  · exact Or.inr ⟨hv, h.1, h.2⟩

end PaperLib.PerfectGraph
