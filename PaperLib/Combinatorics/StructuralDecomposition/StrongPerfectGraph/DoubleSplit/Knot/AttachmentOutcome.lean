/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import Mathlib.Tactic.TypeStar

/-!
# Names for the outcomes used with knots

The attachment theorem for knots and the result on paths with nonlocal attachments both end in long
disjunctions. This file gives them short names. It also names the dictionary between a knot with
antipaths of length one and the appearance of `K₄` that it carries.

## Main definitions

* `KnotAttachmentOutcome`: the four outcomes of the attachment theorem for knots
* `NonlocalPathOutcome`: the outcome of the result on paths with nonlocal attachments
* `KnotAppearanceDictionary`: how an appearance matches a knot
* `KnotAppearanceData`: a degenerate appearance matched to a knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The four outcomes of the attachment theorem for knots, for a set `F` outside the vertex set `K`
of a knot. First, the neighbours in `K` of some vertex of `F` resolve the knot. Second, up to
symmetry, there is a path `R` in `F` from `r₁` to `r₂` such that `r₁` has the same neighbours as
`a₁` in `P₂ ∪ Q₁ ∪ Q₂` and the rest of `R` has none there, while `r₂` has a neighbour in `P₁` minus
`a₁` and the rest of `R` has none there. Third, up to symmetry, there is an odd path `R` in `F`
whose ends have the same neighbours as `a₁` and `b₁` in `P₂ ∪ Q₁ ∪ Q₂`, whose interior has no
neighbours there, and whose only edges to `P₁` are `r₁a₁` and `r₂b₁`. Fourth, up to symmetry, some
vertex of `F` has the same neighbours as `x₁` in `P₁ ∪ P₂ ∪ Q₂` and a nonneighbour on `Q₁` other
than `x₁`. -/
abbrev KnotAttachmentOutcome (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V) (K F : Set V) : Prop :=
    (∃ f ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K)) ∨
    (∃ (a : V) (P P' : List V),
      ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
        (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)) ∧
      ∃ (R : List V) (r₁ r₂ : V),
        IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₁ w ↔ G.Adj a w)) ∧
        G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
          ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
        (∃ w ∈ ({v : V | v ∈ P} \ {a} : Set V), G.Adj r₂ w) ∧
        G.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {a})) ∨
    (∃ (a b : V) (P P' : List V),
      ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
        (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
      ∃ (R : List V) (r₁ r₂ : V),
        IsPathFrom G R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧ Odd (pathLength R) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₁ w ↔ G.Adj a w)) ∧
        (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
          (G.Adj r₂ w ↔ G.Adj b w)) ∧
        G.IsAntiCompleteBetween {v : V | v ∈ interior R}
          ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
        (∀ u ∈ R, ∀ w ∈ P, G.Adj u w → ((u = r₁ ∧ w = a) ∨ (u = r₂ ∧ w = b)))) ∨
    (∃ (x y : V) (Q' : List V),
      ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
        (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
      ∃ f ∈ F,
        (∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
          (G.Adj f w ↔ G.Adj x w)) ∧
        (∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w))

/-- The outcome of the result on paths with nonlocal attachments to an appearance `L(H)` with
cliques `N c`, for a set `F`. There is an induced path in `F` from `p₁` to `p₂` with one of two
properties. Either its ends are complete to `N c₁` and `N c₂` for two vertices `c₁, c₂` on no common
branch, and it has no other edges to `K`. Or it attaches in one of four patterns to a branch from
`d₁` to `d₂`, carried by a path `R` of `K` that meets `N d₁` only in `r₁` and `N d₂` only in `r₂`.
-/
abbrev NonlocalPathOutcome {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin n))
    (K : Set V) (phi : H.lineGraph ≃g G.induce K) (N : Fin n → Set V) (F : Set V) : Prop :=
    ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ F) ∧
      ((∃ c₁ c₂ : Fin n,
          (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
          (∀ x ∈ N c₁, G.Adj p₁ x) ∧ (∀ x ∈ N c₂, G.Adj p₂ x) ∧
          (∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ N c₁) ∨ (x = p₂ ∧ y ∈ N c₂))) ∨
       (∃ (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V),
          d₁ ∈ branchVertices H ∧ d₂ ∈ branchVertices H ∧
          IsBranch H q ∧ IsTrackFrom H q d₁ d₂ ∧
          IsPathList G R ∧
          {x : V | x ∈ R} =
            {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
              e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)} ∧
          N d₁ ∩ {x : V | x ∈ R} = {r₁} ∧ N d₂ ∩ {x : V | x ∈ R} = {r₂} ∧
          (((∀ x ∈ N d₁ \ {r₁}, G.Adj p₁ x) ∧
            (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
           ((∀ x ∈ N d₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N d₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
              (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N d₂ \ {r₂}) ∨
              (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
            (Even (pathLength P) ↔ Even (pathLength R))) ∨
           (p₁ = p₂ ∧ (∀ x ∈ (N d₁ ∪ N d₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
            (∀ y ∈ K, G.Adj p₁ y → y ∈ N d₁ ∪ N d₂ ∪ {z : V | z ∈ R}) ∧
            Even (pathLength R)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N d₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N d₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N d₂ \ {r₂})) ∧
            Even (pathLength P)))))

/-- How the line graph `L(H)`, carried by the vertex set `K` of a knot through `φ`, matches the
knot. The cliques `N c` are the images of the edges at `c`. The corners `c₁, c₂, c₃, c₄` are
distinct, form a four-cycle in `H`, and are the branch-vertices of `H`. The edges `c₁c₂, c₂c₃, c₃c₄,
c₄c₁` carry `x₁, y₂, y₁, x₂`, and the cliques at the four corners are `{x₁, x₂, a₁}`, `{x₁, y₂,
a₂}`, `{y₁, y₂, b₁}` and `{y₁, x₂, b₂}`. A branch from `c₁` to `c₃` carries `P₁`, and a branch from
`c₂` to `c₄` carries `P₂`. -/
abbrev KnotAppearanceDictionary {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin n))
    (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (P₁ P₂ : List V)
    (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V) : Prop :=
    (∀ c : Fin n, N c =
      {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)}) ∧
    [c₁, c₂, c₃, c₄].Nodup ∧
    H.Adj c₁ c₂ ∧ H.Adj c₂ c₃ ∧ H.Adj c₃ c₄ ∧ H.Adj c₄ c₁ ∧
    branchVertices H = ({c₁, c₂, c₃, c₄} : Set (Fin n)) ∧
    (∃ he : s(c₁, c₂) ∈ H.edgeSet, (↑(phi ⟨s(c₁, c₂), he⟩) : V) = x₁) ∧
    (∃ he : s(c₂, c₃) ∈ H.edgeSet, (↑(phi ⟨s(c₂, c₃), he⟩) : V) = y₂) ∧
    (∃ he : s(c₃, c₄) ∈ H.edgeSet, (↑(phi ⟨s(c₃, c₄), he⟩) : V) = y₁) ∧
    (∃ he : s(c₄, c₁) ∈ H.edgeSet, (↑(phi ⟨s(c₄, c₁), he⟩) : V) = x₂) ∧
    N c₁ = ({x₁, x₂, a₁} : Set V) ∧ N c₂ = ({x₁, y₂, a₂} : Set V) ∧
    N c₃ = ({y₁, y₂, b₁} : Set V) ∧ N c₄ = ({y₁, x₂, b₂} : Set V) ∧
    (∃ q : List (Fin n), IsBranch H q ∧ IsTrackFrom H q c₁ c₃ ∧
      {v : V | v ∈ P₁} =
        {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges q ∧ v = (↑(phi ⟨e, he⟩) : V)}) ∧
    (∃ q : List (Fin n), IsBranch H q ∧ IsTrackFrom H q c₂ c₄ ∧
      {v : V | v ∈ P₂} =
        {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges q ∧ v = (↑(phi ⟨e, he⟩) : V)})

/-- The set `K` carries a degenerate appearance `L(H)` of `K₄` in `G`, with `H` on `Fin n`, and
there are corners and cliques satisfying `KnotAppearanceDictionary`. -/
abbrev KnotAppearanceData (G : SimpleGraph V)
    (P₁ P₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V) (K : Set V) : Prop :=
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g G.induce K),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K ∧ DegenerateK4Appearance H ∧
      ∃ (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V),
        KnotAppearanceDictionary G H K phi P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ c₁ c₂ c₃ c₄ N

end PaperLib.PerfectGraph
