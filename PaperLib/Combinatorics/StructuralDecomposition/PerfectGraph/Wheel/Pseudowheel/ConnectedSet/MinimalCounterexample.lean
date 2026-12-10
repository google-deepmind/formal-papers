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
# Covering subpaths for connected sets

This file names the notions used for connected sets attached to an optimal pseudowheel. A set is
attaching if it is connected, off `X ∪ Y` and `P`, and has no `Y`-complete vertex. It has a covering
subpath if some subpath of `P` contains its attachments, has no `Y`-complete internal vertex, and
meets the end condition. A smallest attaching set without a covering subpath exists if any does.

## Main definitions

* `IsAttachingSet`: the hypothesis on `F`
* `HasCoveringSubpath`: the conclusion for `F`
* `IsMinimalUncoveredSet`: a smallest counterexample

## Main results

* `exists_isMinimalUncoveredSet`: a smallest counterexample exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The set `F` is off `X ∪ Y` and `P`, is connected, and has no `Y`-complete vertex. -/
@[expose] def IsAttachingSet (G : SimpleGraph V) (X Y : Set V) (P : List V) (F : Set V) : Prop :=
  (∀ f ∈ F, f ∉ X ∪ Y ∧ f ∉ P) ∧ ConnectedSet G F ∧ (∀ f ∈ F, ¬ VertexComplete G f Y)

/-- There is a subpath of `P` that contains all attachments of `F` in `P`, has no `Y`-complete
internal vertex, and, if some vertex of `F` is `X`-complete, either consists of `p₁` alone or
contains `pₙ`. -/
@[expose] def HasCoveringSubpath (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V) (F :
    Set V) : Prop :=
  ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
    (∀ w ∈ attachments G F {w : V | w ∈ P}, w ∈ q) ∧
    (∀ w ∈ interior q, ¬ VertexComplete G w Y) ∧
    ((∃ f ∈ F, VertexComplete G f X) → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q))

/-- The set `F` is attaching and has no covering subpath, while every attaching set with fewer
vertices has one. -/
@[expose] def IsMinimalUncoveredSet (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V)
    (F : Set V) : Prop :=
  IsAttachingSet G X Y P F ∧ ¬ HasCoveringSubpath G X Y P p₁ pₙ F ∧
    ∀ F' : Set V, IsAttachingSet G X Y P F' → F'.ncard < F.ncard → HasCoveringSubpath G X Y P
        p₁ pₙ F'

/-- If some attaching set has no covering subpath, then a smallest such set exists. -/
theorem exists_isMinimalUncoveredSet [Finite V] (G : SimpleGraph V) (X Y : Set V) (P : List V)
    (p₁ pₙ : V)
    (F : Set V) (hF : IsAttachingSet G X Y P F) (hne : ¬ HasCoveringSubpath G X Y P p₁ pₙ F) :
    ∃ F₀ : Set V, IsMinimalUncoveredSet G X Y P p₁ pₙ F₀ := by
  have := Fintype.ofFinite V
  classical
  have hex : ∃ n : ℕ, ∃ F' : Set V,
      IsAttachingSet G X Y P F' ∧ ¬ HasCoveringSubpath G X Y P p₁ pₙ F' ∧ F'.ncard = n :=
          ⟨F.ncard, F, hF, hne, rfl⟩
  obtain ⟨F₀, hadm, hng, hcard⟩ := Nat.find_spec hex
  refine ⟨F₀, hadm, hng, ?_⟩
  intro F' hF' hlt
  by_contra hg
  exact Nat.find_min hex (m := F'.ncard) (by omega) ⟨F', hF', hg, rfl⟩

end PaperLib.PerfectGraph
