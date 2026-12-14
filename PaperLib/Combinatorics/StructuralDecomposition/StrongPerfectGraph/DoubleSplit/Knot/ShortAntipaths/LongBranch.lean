/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Long branches give the second and third outcomes

Let a knot have antipaths of length one and paths of odd length, so that its vertex set `K` is the
line graph of a subdivision of `K₄`. Suppose a path `T` attaches to a branch of this line graph in
one of the four patterns of the result on paths with nonlocal attachments, and the branch is carried
by one of the paths of the knot. This file shows that the second or the third outcome of the
attachment theorem for knots holds. The first pattern gives the second outcome, and the second
pattern gives the third. The third pattern needs a branch of even length, and the fourth needs a
branch whose two ends carry the same vertex, so neither occurs for a path of the knot.

## Main definitions

* `BranchAlternatives`: the four ways a path can attach to a branch
* `KnotLongBranch`: a branch carried by a path of the knot

## Main results

* `copy_outcomes_of_knotLongBranch`: the second or third outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The four ways in which a path `P` from `p₁` to `p₂` can attach to a branch carried by the path
`R` from `r₁` to `r₂`, where `N₁` and `N₂` are the cliques at the two ends of the branch. These are
the patterns in the second outcome of the result on paths with nonlocal attachments. -/
abbrev BranchAlternatives {V : Type*} (G : SimpleGraph V) (K N₁ N₂ : Set V)
    (R : List V) (r₁ r₂ : V) (P : List V) (p₁ p₂ : V) : Prop :=
  ((∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧
    (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
  ((∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂}) ∨
      (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
    (Even (pathLength P) ↔ Even (pathLength R))) ∨
  (p₁ = p₂ ∧ (∀ x ∈ (N₁ ∪ N₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
    (∀ y ∈ K, G.Adj p₁ y → y ∈ N₁ ∪ N₂ ∪ {z : V | z ∈ R}) ∧
    Even (pathLength R)) ∨
  (r₁ = r₂ ∧ (∀ x ∈ N₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N₂ \ {r₂}, G.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
      (x = p₁ ∧ y ∈ N₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N₂ \ {r₂})) ∧
    Even (pathLength P))

/-- The branch is carried by a path `P` of the knot with distinct ends `a` and `b`. The path `P` has
odd length, `K` is the disjoint union of `V(P)` and `S`, and the clique `N₁` without `a` is exactly
the set of neighbours of `a` in `S`. In the same way, the clique `N₂` without `b` is exactly the set
of neighbours of `b` in `S`. -/
structure KnotLongBranch {V : Type*} (G : SimpleGraph V) (P : List V) (a b : V)
    (K S N₁ N₂ : Set V) : Prop where
  path : IsPathList G P
  odd : Odd (pathLength P)
  a_mem : a ∈ P
  b_mem : b ∈ P
  ends_ne : a ≠ b
  cover : K = {v | v ∈ P} ∪ S
  disjoint : Disjoint {v | v ∈ P} S
  first : N₁ \ {a} = {w ∈ S | G.Adj a w}
  last : N₂ \ {b} = {w ∈ S | G.Adj b w}

/-- A path's length is determined by its vertex set. -/
theorem pathLength_eq_of_support {V : Type*} {G : SimpleGraph V} {P R : List V}
    (hP : IsPathList G P) (hR : IsPathList G R)
    (hset : {v | v ∈ R} = {v | v ∈ P}) : pathLength R = pathLength P := by
  have hp : R.Perm P := (List.perm_ext_iff_of_nodup hR.2.1 hP.2.1).mpr (fun v =>
    Set.ext_iff.mp hset v)
  exact congrArg (fun n => n - 1) hp.length_eq

/-- Let the branch be carried by a path `P` of the knot from `a` to `b`, with `S` the rest of the
knot, and let a path `T` from `p₁` to `p₂` attach to it in one of the four patterns. Then one of two
things holds. In the first, `p₁` has the same neighbours as `a` in `S`, the rest of `T` has no
neighbour in `S`, `p₂` has a neighbour in `P` other than `a`, and the rest of `T` has no neighbour
in `P` other than `a`. In the second, `T` has odd length, `p₁` and `p₂` have the same neighbours in
`S` as `a` and `b`, the interior of `T` has no neighbour in `S`, and the only edges between `T` and
`P` are `p₁a` and `p₂b`. -/
theorem copy_outcomes_of_knotLongBranch {V : Type*} {G : SimpleGraph V}
    {P R T : List V} {a b p₁ p₂ : V} {K S N₁ N₂ : Set V}
    (hs : KnotLongBranch G P a b K S N₁ N₂)
    (hR : IsPathList G R) (hset : {v | v ∈ R} = {v | v ∈ P})
    (hT : IsPathFrom G T p₁ p₂)
    (halt : BranchAlternatives G K N₁ N₂ R a b T p₁ p₂) :
    ((∀ w ∈ S, G.Adj p₁ w ↔ G.Adj a w) ∧
      G.IsAntiCompleteBetween ({v | v ∈ T} \ {p₁}) S ∧
      (∃ w ∈ ({v | v ∈ P} \ {a}), G.Adj p₂ w) ∧
      G.IsAntiCompleteBetween ({v | v ∈ T} \ {p₂}) ({v | v ∈ P} \ {a})) ∨
    (Odd (pathLength T) ∧
      (∀ w ∈ S, G.Adj p₁ w ↔ G.Adj a w) ∧
      (∀ w ∈ S, G.Adj p₂ w ↔ G.Adj b w) ∧
      G.IsAntiCompleteBetween {v | v ∈ interior T} S ∧
      (∀ u ∈ T, ∀ w ∈ P, G.Adj u w → ((u = p₁ ∧ w = a) ∨ (u = p₂ ∧ w = b)))) := by
  have hoddR : ¬ Even (pathLength R) := by
    rw [pathLength_eq_of_support hs.path hR hset]
    exact Nat.not_even_iff_odd.mpr hs.odd
  have haS : a ∉ S := fun h => Set.disjoint_left.mp hs.disjoint hs.a_mem h
  have hbS : b ∉ S := fun h => Set.disjoint_left.mp hs.disjoint hs.b_mem h
  have hS : S ⊆ K := by rw [hs.cover]; exact Set.subset_union_right
  have hP : {v | v ∈ P} ⊆ K := by rw [hs.cover]; exact Set.subset_union_left
  have hf : N₁ \ {a} ⊆ S := by rw [hs.first]; exact fun _ h => h.1
  have hl : N₂ \ {b} ⊆ S := by rw [hs.last]; exact fun _ h => h.1
  have hp₁ := (isPathFrom_ends_mem hT).1
  have hp₂ := (isPathFrom_ends_mem hT).2
  rcases halt with ⟨hfirst, hhit, hno⟩ | ⟨hfirst, hlast, hno, hpar⟩ | ⟨_, _, _, he⟩ | ⟨heq, _⟩
  · left
    have hno' : ∀ x ∈ T, ∀ y ∈ K, y ≠ a → G.Adj x y →
        (x = p₁ ∧ y ∈ N₁ \ {a}) ∨ (x = p₂ ∧ y ∈ {z | z ∈ P} \ {a}) := by
      simpa only [hset] using hno
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      constructor
      · intro hadj
        rcases hno' p₁ hp₁ w (hS hw) (fun h => haS (h ▸ hw)) hadj with h | h
        · exact (hs.first ▸ h.2).2
        · exact (Set.disjoint_left.mp hs.disjoint h.2.1 hw).elim
      · intro hadj
        exact hfirst w (by rw [hs.first]; exact ⟨hw, hadj⟩)
    · rintro u ⟨hu, hune⟩ w hw hadj
      rcases hno' u hu w (hS hw) (fun h => haS (h ▸ hw)) hadj with h | h
      · exact hune h.1
      · exact Set.disjoint_left.mp hs.disjoint h.2.1 hw
    · simpa only [hset] using hhit
    · rintro u ⟨hu, hune⟩ w ⟨hw, hwa⟩ hadj
      rcases hno' u hu w (hP hw) hwa hadj with h | h
      · exact Set.disjoint_left.mp hs.disjoint hw (hf h.2)
      · exact hune h.1
  · right
    have hoT : Odd (pathLength T) := Nat.not_even_iff_odd.mp (fun he => hoddR (hpar.mp he))
    have hne : p₁ ≠ p₂ := isPathFrom_ends_ne hT (by
      obtain ⟨k, hk⟩ := hoT
      omega)
    refine ⟨hoT, ?_, ?_, ?_, ?_⟩
    · intro w hw
      constructor
      · intro hadj
        rcases hno p₁ hp₁ w (hS hw) hadj with h | h | h | h
        · exact (hs.first ▸ h.2).2
        · exact (hne h.1).elim
        · exact (haS (h.2 ▸ hw)).elim
        · exact (hbS (h.2 ▸ hw)).elim
      · intro hadj
        exact hfirst w (by rw [hs.first]; exact ⟨hw, hadj⟩)
    · intro w hw
      constructor
      · intro hadj
        rcases hno p₂ hp₂ w (hS hw) hadj with h | h | h | h
        · exact (hne h.1.symm).elim
        · exact (hs.last ▸ h.2).2
        · exact (haS (h.2 ▸ hw)).elim
        · exact (hbS (h.2 ▸ hw)).elim
      · intro hadj
        exact hlast w (by rw [hs.last]; exact ⟨hw, hadj⟩)
    · intro u hu w hw hadj
      obtain ⟨huT, hune₁, hune₂⟩ := mem_interior_iff_of_pathFrom hT |>.mp hu
      rcases hno u huT w (hS hw) hadj with h | h | h | h
      exacts [hune₁ h.1, hune₂ h.1, hune₁ h.1, hune₂ h.1]
    · intro u hu w hw hadj
      rcases hno u hu w (hP hw) hadj with h | h | h | h
      · exact (Set.disjoint_left.mp hs.disjoint hw (hf h.2)).elim
      · exact (Set.disjoint_left.mp hs.disjoint hw (hl h.2)).elim
      · exact Or.inl h
      · exact Or.inr h
  · exact (hoddR he).elim
  · exact (hs.ends_ne heq).elim

end PaperLib.PerfectGraph
