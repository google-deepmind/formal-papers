/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Path
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.RibbonGraph.RotationMap.Planarity

/-!
# Planar rotations for families of arcs

Suppose we are given a family of arcs in the plane with pairwise disjoint interiors.
To apply `SimpleGraph.IsTopologicallyPlanar.exists_isGraphRotation_rotationGenus_eq_zero`
we have to regard these as the edges of a simple graph. In applications it is more
convenient to index the arcs ourselves, e.g. by the segments of a subdivision.

`PaperLib.SimpleGraph.Planarization.exists_rotation_of_disjoint_arcs` gives the rotation
on the given type of oriented arcs. The only data we need to identify this type with
the darts of the graph are the initial point of each arc and the reversal map, provided
the two endpoints are distinct and determine the oriented arc.

## References

* C. Folkerts, *Indecomposable generalized permutahedra*, Lean development
  `graphical_zonotopes`. The construction adapts the indexed arc arguments in
  `Graph.IsArcK5.isDrawing` and `GraphicalZonotopes.PlaneDrawing.planeGraph_isLink`.
  The dart equivalence is shared with the supplementary `PlaneDrawing.exists_subdivision`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications* (2004),
  for the permutation description of maps.
-/

public section

open Equiv Function Set TauCeti SimpleGraph
open scoped unitInterval

namespace PaperLib.SimpleGraph.Planarization

open Equiv.Perm MulAction in
/-- Euler's inequality for a planar graph with at least three vertices. The cycles of
`ρ * H.dartSymmPerm` are the face cycles and `Nat.card H.Dart` is twice the number of edges.
We allow disconnected graphs, including the graph with no edges. -/
private lemma exists_rotation_euler {W : Type*} [Finite W] {H : SimpleGraph W}
    (h : H.IsTopologicallyPlanar) (hn : 3 ≤ Nat.card W) :
    ∃ ρ : Perm H.Dart, H.IsGraphRotation ρ ∧
      Nat.card H.Dart + 4 ≤ 2 * (Nat.card W + orbitCount (ρ * H.dartSymmPerm)) := by
  obtain ⟨ρ, hρ, hg⟩ := h.exists_isGraphRotation_rotationGenus_eq_zero
  refine ⟨ρ, hρ, ?_⟩
  let _ := Fintype.ofFinite H.Dart
  cases isEmpty_or_nonempty H.Dart with
  | inl he =>
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff.mpr he]
    omega
  | inr hd =>
    have hcomp : 0 < Nat.card (orbitRel.Quotient
        (Subgroup.closure {ρ, H.dartSymmPerm}) H.Dart) := by
      obtain ⟨d⟩ := hd
      exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ d⟩, inferInstance⟩
    have hv : orbitCount ρ ≤ Nat.card W := by
      let f : Quotient (SameCycle.setoid ρ) → W :=
        Quotient.lift (fun d : H.Dart ↦ d.fst) fun d e hde ↦ (hρ d e).mp hde
      rw [orbitCount_def]
      exact Nat.card_le_card_of_injective f fun x y ↦
        Quotient.inductionOn₂ x y fun d e he ↦ Quotient.sound ((hρ d e).mpr he)
    have he := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm H)
    have hχ := two_mul_rotationGenus H ρ
    rw [hg, dartEulerChar_def, orbitCount_mul_comm] at hχ
    rw [Nat.card_eq_fintype_card]
    omega

/-- Transfer Euler's inequality to any labelling of the darts which respects the initial
vertex and reversal. -/
private lemma transport_rotation {W D : Type*} [Finite W] {G : SimpleGraph W}
    (hW : 3 ≤ Nat.card W) (hg : G.IsTopologicallyPlanar) (start : D → W) (rev : Perm D)
    (e : G.Dart ≃ D) (hfst : ∀ d, d.fst = start (e d))
    (hrev : ∀ d, e d.symm = rev (e d)) :
    ∃ ρ : Perm D, (∀ a b, ρ.SameCycle a b ↔ start a = start b) ∧
      Nat.card D + 4 ≤ 2 * (Nat.card W + orbitCount (ρ * rev)) := by
  obtain ⟨ρ, hρ, heuler⟩ := exists_rotation_euler hg hW
  refine ⟨e.permCongr ρ, ?_, ?_⟩
  · intro a b
    rw [Perm.sameCycle_permCongr_iff, hρ]
    simp only [hfst, apply_symm_apply]
  · have hs : e.permCongr G.dartSymmPerm = rev := by
      ext d
      rw [Equiv.permCongr_apply, dartSymmPerm_apply, hrev, e.apply_symm_apply]
    rw [← hs, ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Nat.card_congr e.symm]
    exact heuler

/-- If each label is determined by its ordered pair of endpoints and the endpoints are
distinct, the labels can be identified with the darts of a simple graph on `W`. -/
private lemma exists_dart_equiv {W D : Type*} (start : D → W) (rev : Perm D)
    (hinv : Involutive rev) (hne : ∀ d, start d ≠ start (rev d))
    (hinj : ∀ d b, start d = start b → start (rev d) = start (rev b) → d = b) :
    ∃ (G : SimpleGraph W) (e : G.Dart ≃ D), (∀ d, d.fst = start (e d)) ∧
      (∀ d, d.snd = start (rev (e d))) ∧ ∀ d, e d.symm = rev (e d) := by
  let G : SimpleGraph W :=
    { Adj := fun x y ↦ ∃ d, x = start d ∧ y = start (rev d)
      symm := ⟨by
        rintro x y ⟨d, rfl, rfl⟩
        exact ⟨rev d, rfl, congrArg start (hinv d).symm⟩⟩
      loopless := ⟨by
        rintro x ⟨d, rfl, he⟩
        exact hne d he⟩ }
  -- The ordered endpoints recover the label, so this gives a bijection on darts.
  let toDart (d : D) : G.Dart := ⟨(start d, start (rev d)), d, rfl, rfl⟩
  have hbij : Bijective toDart := by
    constructor
    · exact fun d b h ↦ hinj d b (congrArg (·.fst) h) (congrArg (·.snd) h)
    · intro a
      obtain ⟨d, hx, hy⟩ := a.adj
      exact ⟨d, Dart.ext _ _ (Prod.ext hx.symm hy.symm)⟩
  let e : G.Dart ≃ D := (Equiv.ofBijective toDart hbij).symm
  have hfst (d : G.Dart) : d.fst = start (e d) := congrArg (·.fst) (e.symm_apply_apply d).symm
  have hsnd (d : G.Dart) : d.snd = start (rev (e d)) :=
    congrArg (·.snd) (e.symm_apply_apply d).symm
  have hrev (d : G.Dart) : e d.symm = rev (e d) := by
    apply hinj
    · exact (hfst d.symm).symm.trans (hsnd d)
    · rw [hinv]
      exact (hsnd d.symm).symm.trans (hfst d)
  exact ⟨G, e, hfst, hsnd, hrev⟩

/-- Let `W` be a finite set of at least three points in the plane. Suppose that some pairs of
distinct points of `W` are joined by simple arcs whose interiors are pairwise disjoint and
disjoint from `W`. Then there is a cyclic ordering of the arcs out of each point for which
$|W| + f \ge e + 2$, where $e$ is the number of unoriented arcs and $f$ is the number of cycles
of `ρ * rev`.

Here `D` indexes the oriented arcs. We only require the two parametrizations of an arc to
have the same range. -/
theorem exists_rotation_of_disjoint_arcs {W : Set ℂ} {D : Type*} [Finite W]
    (hW : 3 ≤ Nat.card W) (start : D → W) (rev : Perm D) (hinv : Involutive rev)
    (hne : ∀ d, start d ≠ start (rev d))
    (hinj : ∀ d b, start d = start b → start (rev d) = start (rev b) → d = b)
    (p : ∀ d, _root_.Path (start d : ℂ) (start (rev d) : ℂ))
    (hpi : ∀ d, Injective (p d)) (hpr : ∀ d, range (p (rev d)) = range (p d))
    (hpv : ∀ d, Disjoint (p d '' Ioo (0 : I) 1) W)
    (hpd : ∀ d b, d ≠ b → rev d ≠ b → Disjoint (p d '' Ioo (0 : I) 1) (p b '' Ioo (0 : I) 1)) :
    ∃ ρ : Perm D, (∀ a b, ρ.SameCycle a b ↔ start a = start b) ∧
      Nat.card D + 4 ≤ 2 * (Nat.card W + orbitCount (ρ * rev)) := by
  obtain ⟨G, e, hfst, hsnd, hrev⟩ := exists_dart_equiv start rev hinv hne hinj
  -- Use the given arcs to draw `G`. The casts only change the types of their endpoints.
  let q (d : G.Dart) : _root_.Path (d.fst : ℂ) (d.snd : ℂ) :=
    (p (e d)).cast (congrArg Subtype.val (hfst d)) (congrArg Subtype.val (hsnd d))
  have hg : G.IsTopologicallyPlanar := by
    refine isTopologicallyPlanar_iff.mpr ⟨Subtype.val, fun x y h ↦ q ⟨(x, y), h⟩,
      isPlanarDrawing_iff.mpr ⟨Subtype.val_injective, ?_, ?_, ?_, ?_⟩⟩
    · exact fun x y h ↦ hpi (e ⟨(x, y), h⟩)
    · intro x y h
      let d : G.Dart := ⟨(x, y), h⟩
      change range (p (e d.symm)) = range (p (e d))
      rw [hrev, hpr]
    · exact fun x y h w hw ↦ Set.disjoint_left.mp (hpv (e ⟨(x, y), h⟩)) hw w.property
    · intro x y a b h k hne'
      let d : G.Dart := ⟨(x, y), h⟩
      let c : G.Dart := ⟨(a, b), k⟩
      refine hpd (e d) (e c) (fun he ↦ hne' (congrArg Dart.edge (e.injective he))) ?_
      rw [← hrev]
      exact fun he ↦ hne' (d.edge_symm.symm.trans (congrArg Dart.edge (e.injective he)))
  exact transport_rotation hW hg start rev e hfst hrev

end PaperLib.SimpleGraph.Planarization
