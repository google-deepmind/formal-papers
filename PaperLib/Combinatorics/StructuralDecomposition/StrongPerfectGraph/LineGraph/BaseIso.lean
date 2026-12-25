/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import Mathlib.Tactic.TypeStar

/-!
# Appearances of isomorphic graphs

An appearance of `J` in `G` is also an appearance of every graph isomorphic to `J`. This file states
this for appearances, for enlargements, and for degenerate and overshadowed appearances.

## Main results

* `IsAppearance.of_iso_base`: appearances
* `DegenerateAppearance.of_iso_base`: degenerate appearances
* `IsJEnlargement.of_iso_base`: enlargements
* `EnlargementAppearsInEither.of_iso_base`: appearances of enlargements
* `HasOvershadowedAppearance.of_iso_base`: overshadowed appearances

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U U' W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {J' : SimpleGraph U'}
  {H : SimpleGraph W} {K : Set V}

/-- An appearance of `J` is an appearance of every graph isomorphic to `J`. -/
theorem IsAppearance.of_iso_base (e : J ≃g J') (h : IsAppearance G J H K) :
    IsAppearance G J' H K :=
  ⟨⟨h.isBipartiteSubdivision.1.of_iso_base e, h.isBipartiteSubdivision.2⟩, h.nonempty_iso⟩

/-- If `L(H)` is a degenerate appearance of `J`, it is a degenerate appearance of every graph
isomorphic to `J`. -/
theorem DegenerateAppearance.of_iso_base (e : J ≃g J') (h : DegenerateAppearance J H) :
    DegenerateAppearance J' H :=
  h.imp (fun ⟨⟨e₄⟩, hH⟩ => ⟨⟨e.symm.trans e₄⟩, hH⟩) fun ⟨h₄, ⟨e₃⟩, hH⟩ =>
    ⟨fun ⟨e₄⟩ => h₄ ⟨e.trans e₄⟩, ⟨e.symm.trans e₃⟩, hH⟩

/-- An enlargement of `J` is an enlargement of every graph isomorphic to `J`. -/
theorem IsJEnlargement.of_iso_base (e : J ≃g J') (h : IsJEnlargement J H) :
    IsJEnlargement J' H :=
  h.imp_right fun ⟨S, hS, n, D, hD, hiso⟩ => ⟨S, hS, n, D, hD.of_iso_base e, hiso⟩

/-- If an enlargement of `J` appears in `G` or in its complement, then so does an enlargement of
every graph isomorphic to `J`. -/
theorem EnlargementAppearsInEither.of_iso_base (e : J ≃g J') (h : EnlargementAppearsInEither G J) :
    EnlargementAppearsInEither G J' :=
  let ⟨m, L, hL, happ⟩ := h
  ⟨m, L, hL.of_iso_base e, happ⟩

/-- An overshadowed appearance of `J` is an overshadowed appearance of every graph isomorphic to
`J`. -/
theorem HasOvershadowedAppearance.of_iso_base (e : J ≃g J') (h : HasOvershadowedAppearance G J) :
    HasOvershadowedAppearance G J' :=
  let ⟨n, H, K, φ, happ, hover⟩ := h
  ⟨n, H, K, φ, happ.of_iso_base e, hover⟩

end PaperLib.PerfectGraph
