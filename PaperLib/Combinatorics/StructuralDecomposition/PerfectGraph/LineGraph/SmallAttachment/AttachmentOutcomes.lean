/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import Mathlib.Tactic.TypeStar

/-!
# Outcomes for the attachments of a connected set

This file names the possible outcomes of the small attachment theorem for a path with fixed ends,
and for a connected set. It also names the standing hypotheses on a path whose vertex set has
nonlocal attachments.

## Main definitions

* `PathAttachmentOutcome`: the outcomes for a path with fixed ends
* `ConnectedSetAttachmentOutcome`: the outcome for some path inside a connected set
* `IsNonlocalAttachmentPath`: the standing hypotheses on a path with nonlocal attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The outcomes for an induced path `P` from `p₁` to `p₂` outside the appearance. Either there are
two vertices `c₁, c₂` not in a common branch such that `p₁` is complete to the clique at `c₁`, `p₂`
is complete to the clique at `c₂`, and these are the only edges from `P` to the appearance. Or there
is a branch from `b₁` to `b₂` with rung `R` meeting the end cliques in `r₁` and `r₂`, and the ends
of `P` attach to the end cliques and `R` in one of four ways that allow a rung replacement. -/
@[expose] def PathAttachmentOutcome {V : Type*}
    (G : SimpleGraph V) (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V)
    (P : List V) (p₁ p₂ : V) : Prop :=
  (∃ c₁ c₂ : Fin n,
      (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
      (∀ x ∈ N c₁, G.Adj p₁ x) ∧ (∀ x ∈ N c₂, G.Adj p₂ x) ∧
      (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
        (x = p₁ ∧ y ∈ N c₁) ∨ (x = p₂ ∧ y ∈ N c₂))) ∨
  (∃ (b₁ b₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V),
      b₁ ∈ branchVertices H ∧ b₂ ∈ branchVertices H ∧
      IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
      IsPathList G R ∧
      {x : V | x ∈ R} =
        {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
      N b₁ ∩ {x : V | x ∈ R} = {r₁} ∧ N b₂ ∩ {x : V | x ∈ R} = {r₂} ∧
      (((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨
          (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
       ((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
          (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂}) ∨
          (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
        (Even (pathLength P) ↔ Even (pathLength R))) ∨
       (p₁ = p₂ ∧
        (∀ x ∈ (N b₁ ∪ N b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
        (∀ y ∈ K, G.Adj p₁ y → y ∈ N b₁ ∪ N b₂ ∪ {z : V | z ∈ R}) ∧
        Even (pathLength R)) ∨
       (r₁ = r₂ ∧
        (∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧
        (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
        (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
          (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂})) ∧
        Even (pathLength P))))

/-- Some induced path inside `F` satisfies `PathAttachmentOutcome`. -/
def ConnectedSetAttachmentOutcome {V : Type*}
    (G : SimpleGraph V) (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V) (F : Set V) : Prop :=
  ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧
    (∀ x ∈ P, x ∈ F) ∧ PathAttachmentOutcome G n H K φ N P p₁ p₂

/-- The standing hypotheses on a path: `G` is Berge, `J` is 3-connected, `H` is a bipartite
subdivision of `J`, `N c` is the clique of `L(H)` at `c`, `F` is outside the appearance and its
attachments are not local, and `F` is the vertex set of an induced path from `p₁` to `p₂` with at
least two vertices. -/
@[expose] def IsNonlocalAttachmentPath {V : Type*}
    (G : SimpleGraph V) (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (N : Fin n → Set V)
    (F : Set V) (P : List V) (p₁ p₂ : V) : Prop :=
  IsBerge G ∧ IsKConnected J 3 ∧ IsBipartiteSubdivision J H ∧
  (∀ c : Fin n, N c =
    {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)}) ∧
  F ⊆ Kᶜ ∧
  (¬ LocalForLineGraph H
    {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K}) ∧
  IsPathFrom G P p₁ p₂ ∧ {x : V | x ∈ P} = F ∧ 2 ≤ F.ncard

namespace IsNonlocalAttachmentPath

/-! ### The parts of `IsNonlocalAttachmentPath` -/

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {J : SimpleGraph (Fin m)} {n : ℕ}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
  {F : Set V} {P : List V} {p₁ p₂ : V}
  (h : IsNonlocalAttachmentPath G m J n H K φ N F P p₁ p₂)
include h

/-- The graph `G` is Berge. -/
theorem isBerge : IsBerge G := h.1

/-- The graph `J` is 3-connected. -/
theorem isKConnected : IsKConnected J 3 := h.2.1

/-- The graph `H` is a subdivision of `J`. -/
theorem isSubdivision : IsSubdivision J H := by
  obtain ⟨-, -, ⟨hsub, -⟩, -⟩ := h
  exact hsub

/-- The graph `H` is bipartite. -/
theorem isBipartite : H.IsBipartite := by
  obtain ⟨-, -, ⟨-, hbip⟩, -⟩ := h
  exact hbip

/-- The set `N c` is the clique of `L(H)` at `c`. -/
theorem star_eq (c : Fin n) : N c =
    {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)} := by
  obtain ⟨-, -, -, hN, -⟩ := h
  exact hN c

/-- The set `F` is outside the appearance. -/
theorem subset_compl : F ⊆ Kᶜ := by
  obtain ⟨-, -, -, -, hFK, -⟩ := h
  exact hFK

/-- The attachments of `F` are not local. -/
theorem not_local : ¬ LocalForLineGraph H
    {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ attachments G F K} := by
  obtain ⟨-, -, -, -, -, hnl, -⟩ := h
  exact hnl

/-- The list `P` is an induced path from `p₁` to `p₂`. -/
theorem isPathFrom : IsPathFrom G P p₁ p₂ := by
  obtain ⟨-, -, -, -, -, -, hP, -⟩ := h
  exact hP

/-- The vertex set of `P` is `F`. -/
theorem vertexSet_eq : {x : V | x ∈ P} = F := by
  obtain ⟨-, -, -, -, -, -, -, hPF, -⟩ := h
  exact hPF

/-- The set `F` has at least two vertices. -/
theorem two_le_ncard : 2 ≤ F.ncard := by
  obtain ⟨-, -, -, -, -, -, -, -, h2⟩ := h
  exact h2

end IsNonlocalAttachmentPath

end PaperLib.PerfectGraph
