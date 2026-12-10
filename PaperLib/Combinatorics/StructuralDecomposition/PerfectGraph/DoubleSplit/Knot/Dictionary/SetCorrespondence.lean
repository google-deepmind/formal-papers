/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.KnotSide
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.LineGraphSide
import Mathlib.Tactic.TypeStar

/-!
# Local and resolving sets of a knot with short antipaths

Let a knot have antipaths of length one. Then its vertex set `K` is an appearance `L(H)` of `K₄`.
This file shows that a set `X ⊆ K` is local for the knot exactly when it is local for `L(H)`, and
that `X` resolves the knot exactly when `X` saturates `L(H)` and meets both paths. Both sides are
first described by triangles and flat components. The corner triangles of the knot are the triangles
of `L(H)`, and the two paths and four antipath vertices correspond to the six branches of `H`.

## Main results

* `knot_local_iff_and_resolves_iff`: the correspondence

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(P₁, P₂, Q₁, Q₂)` be a knot in `G` with vertex set `K`, where `Q₁` and `Q₂` have length
one, and let `L(H)` be an appearance of `K₄` on `K` given by `φ`. Let `X ⊆ K`. Then `X` is local for
the knot exactly when it is local for `L(H)`, and `X` resolves the knot exactly when `X` saturates
`L(H)` and meets both `P₁` and `P₂`. This is statement 9.2 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem knot_local_iff_and_resolves_iff [Finite V] (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hQ₁ : pathLength Q₁ = 1) (hQ₂ : pathLength Q₂ = 1)
    (n : ℕ) (H : SimpleGraph (Fin n)) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (X : Set V) (hX : X ⊆ K) :
    (LocalForKnot G P₁ P₂ Q₁ Q₂ X ↔
      LocalForLineGraph H
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}) ∧
    (ResolvesKnot G P₁ P₂ Q₁ Q₂ X ↔
      (SaturatesLineGraph H
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} ∧
        (X ∩ {v : V | v ∈ P₁}).Nonempty ∧ (X ∩ {v : V | v ∈ P₂}).Nonempty)) := by
  have := Fintype.ofFinite V
  classical
  let E : Set (Sym2 (Fin n)) :=
    {e | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}
  let X' : Set (↥K) := {v | (v : V) ∈ X}
  have hE : E ⊆ H.edgeSet := by
    intro e he
    exact he.choose
  have himage : φ '' edgeSubtypeSet H E = X' := by
    ext v
    constructor
    · rintro ⟨e, ⟨he', hx⟩, rfl⟩
      have heq : (⟨(e : Sym2 (Fin n)), he'⟩ : H.edgeSet) = e := Subtype.ext rfl
      simpa [X', heq] using hx
    · intro hv
      refine ⟨φ.symm v, ⟨(φ.symm v).property, ?_⟩, φ.apply_symm_apply v⟩
      simpa [X'] using hv
  have hsub := happ.isBipartiteSubdivision.1
  have hbip := happ.isBipartiteSubdivision.2
  have hlocalIso :
      IntrinsicLocal (G.induce K) X' ↔
        IntrinsicLocal H.lineGraph
          (edgeSubtypeSet H E) := by
    rw [← himage]
    exact intrinsicLocal_image_iff φ _
  have hsatIso :
      IntrinsicSaturates (G.induce K) X' ↔
        IntrinsicSaturates H.lineGraph
          (edgeSubtypeSet H E) := by
    rw [← himage]
    exact intrinsicSaturates_image_iff φ _
  constructor
  · calc
      LocalForKnot G P₁ P₂ Q₁ Q₂ X ↔
          IntrinsicLocal (G.induce K) X' :=
        localForKnot_iff_intrinsic
          G P₁ P₂ Q₁ Q₂ hknot K hK hQ₁ hQ₂ X hX
      _ ↔ IntrinsicLocal H.lineGraph
          (edgeSubtypeSet H E) := hlocalIso
      _ ↔ LocalForLineGraph H E :=
        (localForLineGraph_iff_intrinsic
          hsub hbip E hE).symm
  · calc
      ResolvesKnot G P₁ P₂ Q₁ Q₂ X ↔
          IntrinsicSaturates (G.induce K) X' ∧
            (X ∩ {v : V | v ∈ P₁}).Nonempty ∧
            (X ∩ {v : V | v ∈ P₂}).Nonempty :=
        resolvesKnot_iff_intrinsic
          G P₁ P₂ Q₁ Q₂ hknot K hK hQ₁ hQ₂ X
      _ ↔ IntrinsicSaturates H.lineGraph
            (edgeSubtypeSet H E) ∧
          (X ∩ {v : V | v ∈ P₁}).Nonempty ∧
          (X ∩ {v : V | v ∈ P₂}).Nonempty := and_congr hsatIso Iff.rfl
      _ ↔ SaturatesLineGraph H E ∧
          (X ∩ {v : V | v ∈ P₁}).Nonempty ∧
          (X ∩ {v : V | v ∈ P₂}).Nonempty := and_congr
        (saturatesLineGraph_iff_intrinsic
          hsub hbip E).symm Iff.rfl

end PaperLib.PerfectGraph
