/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.ShortBranch
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.Enlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.SixBranches
import Mathlib.Tactic.TypeStar

/-!
# Long and short branches of a knot appearance

Let a knot have antipaths of length one, so that its vertex set is the line graph of a subdivision
`H` of `K₄`. Of the six branches of `H`, two carry the paths `P₁` and `P₂`, and four are single
edges carrying the vertices `x₁, y₂, y₁, x₂`. This file names the two kinds of branch,
`LongBranchCase` and `ShortBranchCase`, and states three results from the other files in this folder
in these terms. Every branch is long or short. A path whose ends attach to two branch-vertices that
lie on no common branch gives an appearance of a `K₄`-enlargement. A path with distinct ends
attached around a short branch gives an overshadowed appearance of `K₄`.

## Main definitions

* `LongBranchCase`: the branch is one of the two paths of the knot
* `ShortBranchCase`: the branch is one of the four single edges

## Main results

* `longBranchCase_or_shortBranchCase`: every branch is long or short
* `exists_enlargement_of_path_off_branches`: an enlargement appears
* `exists_overshadowed_of_short_branch`: an overshadowed appearance exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)

/-- One of the two path branches, with either orientation. -/
abbrev LongBranchCase {V : Type*} (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ : V) (K N₁ N₂ : Set V)
    (R : List V) (r₁ r₂ : V) : Prop :=
  ∃ (a b : V) (P P' : List V),
    ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
      (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
    KnotLongBranch G P a b K ({v | v ∈ P'} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}) N₁ N₂ ∧
    {v | v ∈ R} = {v | v ∈ P} ∧ r₁ = a ∧ r₂ = b

/-- One of the four cross edges, whose line-graph path has one vertex. -/
abbrev ShortBranchCase {V : Type*} (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V) (x₁ y₁ x₂ y₂ : V) (K N₁ N₂ : Set V)
    (R : List V) (r₁ r₂ : V) : Prop :=
  ∃ (x y : V) (Q' : List V),
    ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
    KnotShortBranch G x y K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q'}) N₁ N₂ ∧
    {v | v ∈ R} = {x} ∧ r₁ = x ∧ r₂ = x

/-- Let the knot have antipaths of length one and paths of odd length. Let `q` be a branch of `H`
from `d₁` to `d₂`, carried by the path `R` of `G` whose ends `r₁` and `r₂` carry edges at `d₁` and
`d₂`. Then the branch is long or short: `R` runs along `P₁` or `P₂`, or `R` is one of the single
vertices `x₁, y₁, x₂, y₂`. -/
theorem longBranchCase_or_shortBranchCase {V : Type*} [Finite V]
    (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hlen₁ : pathLength Q₁ = 1) (hlen₂ : pathLength Q₂ = 1)
    (hodd₁ : Odd (pathLength P₁)) (hodd₂ : Odd (pathLength P₂))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary G H K phi P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      c₁ c₂ c₃ c₄ N)
    (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V)
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqt : IsTrackFrom H q d₁ d₂) (hR : IsPathList G R)
    (hRset : {x | x ∈ R} = {x | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hR₁ : N d₁ ∩ {x | x ∈ R} = {r₁}) (hR₂ : N d₂ ∩ {x | x ∈ R} = {r₂}) :
    LongBranchCase G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ K (N d₁) (N d₂) R r₁ r₂ ∨
    ShortBranchCase G P₁ P₂ Q₁ Q₂ x₁ y₁ x₂ y₂ K (N d₁) (N d₂) R r₁ r₂ :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  long_or_short_of_branch G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂
    hlen₁ hlen₂ hodd₁ hodd₂ K hK H phi happ c₁ c₂ c₃ c₄ N hdict d₁ d₂ q R r₁ r₂ hd₁ hd₂ hq hqt
    hR hRset hR₁ hR₂

/-- Let `H` give a degenerate appearance of `K₄` in a Berge graph. Write `N d` for the set of
vertices of `G` that carry the edges of `H` at `d`. Let `d₁, d₂` be vertices of `H` that lie on no
common branch, and let `P` be a path from `p₁` to `p₂`. Suppose `p₁` is complete to `N d₁`, `p₂` is
complete to `N d₂`, and these are the only edges between `P` and the appearance. Then some
`K₄`-enlargement appears in `G`. -/
theorem exists_enlargement_of_path_off_branches {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) {n : ℕ}
    (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (N : Fin n → Set V)
    (hN : ∀ c, N c = {v | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂)
    (d₁ d₂ : Fin n)
    (hnb : ¬ ∃ q, IsBranch H q ∧ d₁ ∈ q ∧ d₂ ∈ q)
    (h₁ : ∀ x ∈ N d₁, G.Adj p₁ x) (h₂ : ∀ x ∈ N d₂, G.Adj p₂ x)
    (hno : ∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
      (x = p₁ ∧ y ∈ N d₁) ∨ (x = p₂ ∧ y ∈ N d₂)) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ Appears G J' :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  exists_enlargement_of_clique_attachment_path G hG H K phi happ N hN P p₁ p₂ hP
    d₁ d₂ hnb h₁ h₂ hno

/-- An even path with distinct ends attaching around a single-edge branch produces an overshadowed
appearance of `K₄`. -/
private theorem even_short_path_overshadowed_gap {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ}
    (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (N : Fin n → Set V)
    (hN : ∀ c, N c = {v | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (x : V)
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqt : IsTrackFrom H q d₁ d₂)
    (hRset : {v | v ∈ R} = {v | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (hR₁ : N d₁ ∩ {v | v ∈ R} = {x}) (hR₂ : N d₂ ∩ {v | v ∈ R} = {x})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hne : p₁ ≠ p₂)
    (hfirst : ∀ v ∈ N d₁ \ {x}, G.Adj p₁ v)
    (hlast : ∀ v ∈ N d₂ \ {x}, G.Adj p₂ v)
    (hno : ∀ u ∈ P, ∀ v ∈ K, v ≠ x → G.Adj u v →
      (u = p₁ ∧ v ∈ N d₁ \ {x}) ∨ (u = p₂ ∧ v ∈ N d₂ \ {x}))
    (heven : Even (pathLength P)) :
    ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  exists_overshadowed_of_even_path_at_edge_branch G H K phi happ N hN d₁ d₂ q R x hd₁ hd₂ hqt hRset
    hR₁ hR₂ P p₁ p₂ hP hne hfirst hlast hno heven

/-- Let `H` give a degenerate appearance of `K₄` in a Berge graph, and let the branch of `H` from
`d₁` to `d₂` be carried by a single vertex `x` of `G`. Let `P` be a path with distinct ends that
attaches to this branch in one of the patterns of the result on paths with nonlocal attachments to a
line graph. Then `G` has an overshadowed appearance of `K₄`. -/
theorem exists_overshadowed_of_short_branch {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ}
    (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (N : Fin n → Set V)
    (hN : ∀ c, N c = {v | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (x : V)
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqt : IsTrackFrom H q d₁ d₂) (hR : IsPathList G R)
    (hRset : {v | v ∈ R} = {v | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (hR₁ : N d₁ ∩ {v | v ∈ R} = {x}) (hR₂ : N d₂ ∩ {v | v ∈ R} = {x})
    (hshort : {v | v ∈ R} = {x})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom G P p₁ p₂) (hne : p₁ ≠ p₂)
    (halt : BranchAlternatives G K (N d₁) (N d₂) R x x P p₁ p₂) :
    ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi := by
  classical
  have := Fintype.ofFinite V
  have hlenR : pathLength R = 0 :=
    pathLength_eq_of_support (isPathList_singleton G x) hR (by simpa using hshort)
  have heR : Even (pathLength R) := by simp [hlenR]
  have finish := even_short_path_overshadowed_gap G H K phi happ N hN
    d₁ d₂ q R x hd₁ hd₂ hqt hRset hR₁ hR₂ P p₁ p₂ hP hne
  rcases halt with ⟨_, hhit, _⟩ | ⟨hfirst, hlast, hno, hpar⟩ | ⟨heq, _⟩ | ⟨_, hfirst, hlast, hno,
      heven⟩
  · obtain ⟨v, hv, _⟩ := hhit
    rw [hshort] at hv
    exact (hv.2 hv.1).elim
  · refine finish hfirst hlast ?_ (hpar.mpr heR)
    intro u hu v hv hvx hadj
    rcases hno u hu v hv hadj with h | h | h | h
    exacts [Or.inl h, Or.inr h, (hvx h.2).elim, (hvx h.2).elim]
  · exact (hne heq).elim
  · exact finish hfirst hlast hno heven

end PaperLib.PerfectGraph
