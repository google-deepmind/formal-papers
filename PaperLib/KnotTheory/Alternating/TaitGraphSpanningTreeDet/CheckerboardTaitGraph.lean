/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Alternating.TaitGraphSpanningTreeDet.MultigraphMatrixTree
public import PaperLib.KnotTheory.PDCode.Region.Basic

import PaperLib.KnotTheory.PDCode.Alternating
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.KnotTheory.PDCode.Planar

/-!
# Checkerboard Tait Multigraphs, Signed Incidence Orthogonality, and Planar Duality

For an alternating planar diagram code `D : TauCeti.PDCode n`, this module constructs the
checkerboard face coloring (`faceIsOver`, `BlackFace`, `WhiteFace`), the black and white
checkerboard Tait multigraphs (`blackTaitMultigraph`, `whiteTaitMultigraph`) and their symmetries
and connectedness, signed incidence matrices (`blackTaitIncidence`, `whiteTaitIncidence`),
incidence orthogonality (`blackTaitIncidence_transpose_mul_whiteTaitIncidence`), planar
spanning-tree duality (`mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white`,
`spanningTreeCount_blackTaitMultigraph_eq_white`), and bridge--loop duality
(`isBridge_blackTaitMultigraph_iff_isLoop_white`,
`isBridge_whiteTaitMultigraph_iff_isLoop_black`), all under standard Lean axioms.

## Formalization notes

Upstream `PaperLib.KnotTheory.PDCode.TaitGraph.Checkerboard` currently fails to compile on
`v4.36.0` via its transitive dependencies `Combinatorics.SimpleGraph.OddGirth` and
`Algebra.Polynomial.Parity`, so this add-only module defines its checkerboard face carriers
directly on `PaperLib.KnotTheory.PDCode.Region.Basic`.
-/

public section

namespace KnotTheory.AlternatingKauffmanAlex

open Set Matrix TauCeti TauCeti.PDCode
open scoped Graph

/-! ### 1. Checkerboard Coloring and Face Carriers -/

section CheckerboardFaces

variable {n m : ℕ}

/-- Canonical face bijection between `D` and `D.mirror`. -/
noncomputable def mirrorFaceEquiv (D : PDCode n) : D.Face ≃ D.mirror.Face :=
  faceEquivOfConj D D.mirror (Equiv.refl _) (by ext x; simp [facePerm_mirror])

@[simp] theorem mirrorFaceEquiv_face (D : PDCode n) (h : Fin (4 * n)) :
    mirrorFaceEquiv D (D.face h) = D.mirror.face h :=
  faceEquivOfConj_face _ _ _ _ h

@[simp] theorem mirrorFaceEquiv_symm_face (D : PDCode n) (h : Fin (4 * n)) :
    (mirrorFaceEquiv D).symm (D.mirror.face h) = D.face h :=
  faceEquivOfConj_symm_face _ _ _ _ h

/-- Alternating checkerboard coloring assigning `true` (black) to over-corner faces and `false`
(white) to under-corner faces. -/
noncomputable def faceIsOver (D : PDCode n) (hAlt : D.IsAlternating) : D.Face → Bool :=
  D.faceLift D.halfEdgeIsOver fun _ _ hxy ↦
    hxy.apply_eq_of_apply_eq hAlt.halfEdgeIsOver_facePerm

theorem faceIsOver_def (D : PDCode n) (hAlt : D.IsAlternating) :
    faceIsOver D hAlt = D.faceLift D.halfEdgeIsOver fun _ _ hxy ↦
      hxy.apply_eq_of_apply_eq hAlt.halfEdgeIsOver_facePerm := by rfl

@[simp] theorem faceIsOver_face (D : PDCode n) (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    faceIsOver D hAlt (D.face h) = D.halfEdgeIsOver h :=
  D.faceLift_face _ _ h

theorem faceIsOver_crossing (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n)
    (s : Fin 4) : faceIsOver D hAlt (D.face (D.crossing i s)) = D.isOver i s := by
  rw [faceIsOver_face, halfEdgeIsOver_crossing]

theorem faceIsOver_face_edgePair (D : PDCode n) (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    faceIsOver D hAlt (D.face (D.edgePair.val h)) = !faceIsOver D hAlt (D.face h) := by
  rw [faceIsOver_face, faceIsOver_face, isAlternating_iff.mp hAlt h]

@[simp] theorem faceIsOver_mirror (D : PDCode n) (hAlt : D.IsAlternating) (f : D.Face) :
    faceIsOver D.mirror ((isAlternating_mirror_iff D).mpr hAlt) (mirrorFaceEquiv D f) =
      !faceIsOver D hAlt f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f; simp

@[simp] theorem faceIsOver_relabel (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (f : D.Face) :
    faceIsOver (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)
        (D.relabelFaceEquiv half cross f) = faceIsOver D hAlt f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f; simp

@[simp] theorem faceIsOver_rotateCrossing (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (f : D.Face) :
    faceIsOver (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt)
        (D.rotateCrossingFaceEquiv j f) = faceIsOver D hAlt f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f; simp

/-- The black (over-corner) faces of an alternating diagram `D`. -/
abbrev BlackFace (D : PDCode n) (hAlt : D.IsAlternating) : Type :=
  {f : D.Face // faceIsOver D hAlt f = true}

theorem blackFace_def (D : PDCode n) (hAlt : D.IsAlternating) :
    BlackFace D hAlt = {f : D.Face // faceIsOver D hAlt f = true} := by rfl

/-- The white (under-corner) faces of an alternating diagram `D`. -/
abbrev WhiteFace (D : PDCode n) (hAlt : D.IsAlternating) : Type :=
  {f : D.Face // faceIsOver D hAlt f = false}

theorem whiteFace_def (D : PDCode n) (hAlt : D.IsAlternating) :
    WhiteFace D hAlt = {f : D.Face // faceIsOver D hAlt f = false} := by rfl

/-- Unordered pair of black faces meeting at crossing `i`. -/
noncomputable def blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    Sym2 (BlackFace D hAlt) :=
  s(⟨D.face (D.crossing i (if D.overPair i then 1 else 0)),
      by cases ho : D.overPair i <;> simp [ho]⟩,
    ⟨D.face (D.crossing i (if D.overPair i then 3 else 2)),
      by cases ho : D.overPair i <;> simp [ho]⟩)

theorem blackCrossingFaces_def (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    blackCrossingFaces D hAlt i =
      s(⟨D.face (D.crossing i (if D.overPair i then 1 else 0)),
          by cases ho : D.overPair i <;> simp [ho]⟩,
        ⟨D.face (D.crossing i (if D.overPair i then 3 else 2)),
          by cases ho : D.overPair i <;> simp [ho]⟩) := by rfl

/-- Unordered pair of white faces meeting at crossing `i`. -/
noncomputable def whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    Sym2 (WhiteFace D hAlt) :=
  s(⟨D.face (D.crossing i (if D.overPair i then 0 else 1)),
      by cases ho : D.overPair i <;> simp [ho]⟩,
    ⟨D.face (D.crossing i (if D.overPair i then 2 else 3)),
      by cases ho : D.overPair i <;> simp [ho]⟩)

theorem whiteCrossingFaces_def (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    whiteCrossingFaces D hAlt i =
      s(⟨D.face (D.crossing i (if D.overPair i then 0 else 1)),
          by cases ho : D.overPair i <;> simp [ho]⟩,
        ⟨D.face (D.crossing i (if D.overPair i then 2 else 3)),
          by cases ho : D.overPair i <;> simp [ho]⟩) := by rfl

/-- A crossing is nugatory iff either its black or white crossing-face pair is diagonal. -/
theorem isNugatoryCrossing_iff_isDiag_crossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    D.IsNugatoryCrossing i ↔
      (blackCrossingFaces D hAlt i).IsDiag ∨ (whiteCrossingFaces D hAlt i).IsDiag := by
  rw [isNugatoryCrossing_iff, blackCrossingFaces_def, whiteCrossingFaces_def,
    Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff, Subtype.ext_iff, Subtype.ext_iff]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true]
  · tauto

/-- Mirroring maps black faces of `D` bijectively to white faces of `D.mirror`. -/
noncomputable def mirrorBlackToWhiteEquiv (D : PDCode n) (hAlt : D.IsAlternating) :
    BlackFace D hAlt ≃ WhiteFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt) where
  toFun u := ⟨mirrorFaceEquiv D u.val, by rw [faceIsOver_mirror D hAlt, u.property]; rfl⟩
  invFun v := ⟨(mirrorFaceEquiv D).symm v.val, by
    have hv := faceIsOver_mirror D hAlt ((mirrorFaceEquiv D).symm v.val)
    rw [(mirrorFaceEquiv D).apply_symm_apply, v.property] at hv
    simpa [Bool.not_eq_false] using hv.symm⟩
  left_inv u := Subtype.ext ((mirrorFaceEquiv D).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((mirrorFaceEquiv D).apply_symm_apply v.val)

@[simp] theorem mirrorBlackToWhiteEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (u : BlackFace D hAlt) : (mirrorBlackToWhiteEquiv D hAlt u).val = mirrorFaceEquiv D u.val :=
        by rfl

@[simp] theorem mirrorBlackToWhiteEquiv_symm_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (v : WhiteFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt)) :
    ((mirrorBlackToWhiteEquiv D hAlt).symm v).val = (mirrorFaceEquiv D).symm v.val := by rfl

/-- Mirroring maps white faces of `D` bijectively to black faces of `D.mirror`. -/
noncomputable def mirrorWhiteToBlackEquiv (D : PDCode n) (hAlt : D.IsAlternating) :
    WhiteFace D hAlt ≃ BlackFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt) where
  toFun u := ⟨mirrorFaceEquiv D u.val, by rw [faceIsOver_mirror D hAlt, u.property]; rfl⟩
  invFun v := ⟨(mirrorFaceEquiv D).symm v.val, by
    have hv := faceIsOver_mirror D hAlt ((mirrorFaceEquiv D).symm v.val)
    rw [(mirrorFaceEquiv D).apply_symm_apply, v.property] at hv
    simpa [Bool.not_eq_true] using hv.symm⟩
  left_inv u := Subtype.ext ((mirrorFaceEquiv D).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((mirrorFaceEquiv D).apply_symm_apply v.val)

@[simp] theorem mirrorWhiteToBlackEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (u : WhiteFace D hAlt) : (mirrorWhiteToBlackEquiv D hAlt u).val = mirrorFaceEquiv D u.val :=
        by rfl

@[simp] theorem mirrorWhiteToBlackEquiv_symm_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (v : BlackFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt)) :
    ((mirrorWhiteToBlackEquiv D hAlt).symm v).val = (mirrorFaceEquiv D).symm v.val := by rfl

@[simp] theorem mirrorBlackToWhiteEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    Sym2.map (mirrorBlackToWhiteEquiv D hAlt) (blackCrossingFaces D hAlt i) =
      whiteCrossingFaces D.mirror ((isAlternating_mirror_iff D).mpr hAlt) i := by
  simp only [blackCrossingFaces_def, whiteCrossingFaces_def, Sym2.map_mk,
    mirror_overPair, crossing_mirror]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [mirrorBlackToWhiteEquiv]))
        (Subtype.ext (by simp [mirrorBlackToWhiteEquiv]))

@[simp] theorem mirrorWhiteToBlackEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    Sym2.map (mirrorWhiteToBlackEquiv D hAlt) (whiteCrossingFaces D hAlt i) =
      blackCrossingFaces D.mirror ((isAlternating_mirror_iff D).mpr hAlt) i := by
  simp only [whiteCrossingFaces_def, blackCrossingFaces_def, Sym2.map_mk,
    mirror_overPair, crossing_mirror]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [mirrorWhiteToBlackEquiv]))
        (Subtype.ext (by simp [mirrorWhiteToBlackEquiv]))

/-- Relabelling bijects black faces of `D` and `D.relabel half cross`. -/
noncomputable def relabelBlackFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    BlackFace D hAlt ≃
      BlackFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt) where
  toFun u := ⟨D.relabelFaceEquiv half cross u.val, by rw [faceIsOver_relabel D hAlt, u.property]⟩
  invFun v := ⟨(D.relabelFaceEquiv half cross).symm v.val, by
    have hv := faceIsOver_relabel D hAlt half cross ((D.relabelFaceEquiv half cross).symm v.val)
    rw [(D.relabelFaceEquiv half cross).apply_symm_apply, v.property] at hv; exact hv.symm⟩
  left_inv u := Subtype.ext ((D.relabelFaceEquiv half cross).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.relabelFaceEquiv half cross).apply_symm_apply v.val)

@[simp] theorem relabelBlackFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (u : BlackFace D hAlt) :
    (relabelBlackFaceEquiv D hAlt half cross u).val = D.relabelFaceEquiv half cross u.val := by rfl

@[simp] theorem relabelBlackFaceEquiv_symm_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (v : BlackFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)) :
    ((relabelBlackFaceEquiv D hAlt half cross).symm v).val =
      (D.relabelFaceEquiv half cross).symm v.val := by rfl

/-- Relabelling bijects white faces of `D` and `D.relabel half cross`. -/
noncomputable def relabelWhiteFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    WhiteFace D hAlt ≃
      WhiteFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt) where
  toFun u := ⟨D.relabelFaceEquiv half cross u.val, by rw [faceIsOver_relabel D hAlt, u.property]⟩
  invFun v := ⟨(D.relabelFaceEquiv half cross).symm v.val, by
    have hv := faceIsOver_relabel D hAlt half cross ((D.relabelFaceEquiv half cross).symm v.val)
    rw [(D.relabelFaceEquiv half cross).apply_symm_apply, v.property] at hv; exact hv.symm⟩
  left_inv u := Subtype.ext ((D.relabelFaceEquiv half cross).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.relabelFaceEquiv half cross).apply_symm_apply v.val)

@[simp] theorem relabelWhiteFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (u : WhiteFace D hAlt) :
    (relabelWhiteFaceEquiv D hAlt half cross u).val = D.relabelFaceEquiv half cross u.val := by rfl

@[simp] theorem relabelWhiteFaceEquiv_symm_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (v : WhiteFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)) :
    ((relabelWhiteFaceEquiv D hAlt half cross).symm v).val =
      (D.relabelFaceEquiv half cross).symm v.val := by rfl

@[simp] theorem relabelBlackFaceEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (i : Fin n) :
    Sym2.map (relabelBlackFaceEquiv D hAlt half cross) (blackCrossingFaces D hAlt i) =
      blackCrossingFaces (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) (cross i) := by
  simp only [blackCrossingFaces_def, Sym2.map_mk, relabel_overPair, Equiv.symm_apply_apply,
    crossing_relabel]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [relabelBlackFaceEquiv]))
        (Subtype.ext (by simp [relabelBlackFaceEquiv]))

@[simp] theorem relabelWhiteFaceEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (i : Fin n) :
    Sym2.map (relabelWhiteFaceEquiv D hAlt half cross) (whiteCrossingFaces D hAlt i) =
      whiteCrossingFaces (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) (cross i) := by
  simp only [whiteCrossingFaces_def, Sym2.map_mk, relabel_overPair, Equiv.symm_apply_apply,
    crossing_relabel]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [relabelWhiteFaceEquiv]))
        (Subtype.ext (by simp [relabelWhiteFaceEquiv]))

/-- Rotating crossing `j` bijects black faces of `D` and `D.rotateCrossing j`. -/
noncomputable def rotateCrossingBlackFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    BlackFace D hAlt ≃
      BlackFace (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt) where
  toFun u := ⟨D.rotateCrossingFaceEquiv j u.val, by rw [faceIsOver_rotateCrossing D hAlt,
      u.property]⟩
  invFun v := ⟨(D.rotateCrossingFaceEquiv j).symm v.val, by
    have hv := faceIsOver_rotateCrossing D hAlt j ((D.rotateCrossingFaceEquiv j).symm v.val)
    rw [(D.rotateCrossingFaceEquiv j).apply_symm_apply, v.property] at hv; exact hv.symm⟩
  left_inv u := Subtype.ext ((D.rotateCrossingFaceEquiv j).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.rotateCrossingFaceEquiv j).apply_symm_apply v.val)

@[simp] theorem rotateCrossingBlackFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) (u : BlackFace D hAlt) :
    (rotateCrossingBlackFaceEquiv D hAlt j u).val = D.rotateCrossingFaceEquiv j u.val := by rfl

@[simp] theorem rotateCrossingBlackFaceEquiv_symm_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) (v : BlackFace (D.rotateCrossing j)
      ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) :
    ((rotateCrossingBlackFaceEquiv D hAlt j).symm v).val =
      (D.rotateCrossingFaceEquiv j).symm v.val := by rfl

/-- Rotating crossing `j` bijects white faces of `D` and `D.rotateCrossing j`. -/
noncomputable def rotateCrossingWhiteFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    WhiteFace D hAlt ≃
      WhiteFace (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt) where
  toFun u := ⟨D.rotateCrossingFaceEquiv j u.val, by rw [faceIsOver_rotateCrossing D hAlt,
      u.property]⟩
  invFun v := ⟨(D.rotateCrossingFaceEquiv j).symm v.val, by
    have hv := faceIsOver_rotateCrossing D hAlt j ((D.rotateCrossingFaceEquiv j).symm v.val)
    rw [(D.rotateCrossingFaceEquiv j).apply_symm_apply, v.property] at hv; exact hv.symm⟩
  left_inv u := Subtype.ext ((D.rotateCrossingFaceEquiv j).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.rotateCrossingFaceEquiv j).apply_symm_apply v.val)

@[simp] theorem rotateCrossingWhiteFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) (u : WhiteFace D hAlt) :
    (rotateCrossingWhiteFaceEquiv D hAlt j u).val = D.rotateCrossingFaceEquiv j u.val := by rfl

@[simp] theorem rotateCrossingWhiteFaceEquiv_symm_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) (v : WhiteFace (D.rotateCrossing j)
      ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) :
    ((rotateCrossingWhiteFaceEquiv D hAlt j).symm v).val =
      (D.rotateCrossingFaceEquiv j).symm v.val := by rfl

@[simp] theorem rotateCrossingBlackFaceEquiv_blackCrossingFaces (D : PDCode n)
    (hAlt : D.IsAlternating) (j i : Fin n) :
    Sym2.map (rotateCrossingBlackFaceEquiv D hAlt j) (blackCrossingFaces D hAlt i) =
      blackCrossingFaces (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) i := by
  simp only [blackCrossingFaces_def, Sym2.map_mk]
  by_cases hij : i = j
  · subst hij
    rcases Bool.dichotomy (D.overPair i) with ho | ho
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_false, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      rw [Sym2.eq_swap]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [rotateCrossingBlackFaceEquiv, Fin.reduceAdd]))
        (Subtype.ext (by simp [rotateCrossingBlackFaceEquiv, Fin.reduceAdd]))
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_true, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [rotateCrossingBlackFaceEquiv]))
        (Subtype.ext (by simp [rotateCrossingBlackFaceEquiv]))
  · rcases Bool.dichotomy (D.overPair i) with ho | ho <;>
      · simp only [ho, rotateCrossing_overPair_of_ne D j hij, ↓reduceIte, crossing_apply,
          rotateCrossing_crossing_of_ne D j hij]
        exact congrArg₂ (fun a b ↦ s(a, b))
          (Subtype.ext (by simp [rotateCrossingBlackFaceEquiv]))
          (Subtype.ext (by simp [rotateCrossingBlackFaceEquiv]))

@[simp] theorem rotateCrossingWhiteFaceEquiv_whiteCrossingFaces (D : PDCode n)
    (hAlt : D.IsAlternating) (j i : Fin n) :
    Sym2.map (rotateCrossingWhiteFaceEquiv D hAlt j) (whiteCrossingFaces D hAlt i) =
      whiteCrossingFaces (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) i := by
  simp only [whiteCrossingFaces_def, Sym2.map_mk]
  by_cases hij : i = j
  · subst hij
    rcases Bool.dichotomy (D.overPair i) with ho | ho
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_false, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [rotateCrossingWhiteFaceEquiv]))
        (Subtype.ext (by simp [rotateCrossingWhiteFaceEquiv]))
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_true, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      rw [Sym2.eq_swap]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [rotateCrossingWhiteFaceEquiv, Fin.reduceAdd]))
        (Subtype.ext (by simp [rotateCrossingWhiteFaceEquiv, Fin.reduceAdd]))
  · rcases Bool.dichotomy (D.overPair i) with ho | ho <;>
      · simp only [ho, rotateCrossing_overPair_of_ne D j hij, ↓reduceIte, crossing_apply,
          rotateCrossing_crossing_of_ne D j hij]
        exact congrArg₂ (fun a b ↦ s(a, b))
          (Subtype.ext (by simp [rotateCrossingWhiteFaceEquiv]))
          (Subtype.ext (by simp [rotateCrossingWhiteFaceEquiv]))

end CheckerboardFaces

/-! ### 2. Checkerboard Tait Multigraphs, Symmetries, and Connectedness -/

section TaitMultigraphs

/-- The **black checkerboard Tait multigraph** `G_B(D)` on `BlackFace D hAlt` with edges `Fin n`. -/
noncomputable def blackTaitMultigraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Graph (BlackFace D hAlt) (Fin n) :=
  mkGraphOfSym2 (blackCrossingFaces D hAlt)

/-- The **white checkerboard Tait multigraph** `G_W(D)` on `WhiteFace D hAlt` with edges `Fin n`. -/
noncomputable def whiteTaitMultigraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Graph (WhiteFace D hAlt) (Fin n) :=
  mkGraphOfSym2 (whiteCrossingFaces D hAlt)

@[simp] theorem blackTaitMultigraph_vertexSet {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    V(blackTaitMultigraph D hAlt) = Set.univ := mkGraphOfSym2_vertexSet _

@[simp] theorem blackTaitMultigraph_edgeSet {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    E(blackTaitMultigraph D hAlt) = Set.univ := mkGraphOfSym2_edgeSet _

@[simp] theorem blackTaitMultigraph_isLink_iff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (u v : BlackFace D hAlt) :
    (blackTaitMultigraph D hAlt).IsLink i u v ↔ blackCrossingFaces D hAlt i = s(u, v) :=
  mkGraphOfSym2_isLink_iff _ _ _ _

@[simp] theorem blackTaitMultigraph_isLoopAt_iff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (u : BlackFace D hAlt) :
    (blackTaitMultigraph D hAlt).IsLoopAt i u ↔ blackCrossingFaces D hAlt i = s(u, u) :=
  mkGraphOfSym2_isLink_iff _ _ _ _

@[simp] theorem whiteTaitMultigraph_vertexSet {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    V(whiteTaitMultigraph D hAlt) = Set.univ := mkGraphOfSym2_vertexSet _

@[simp] theorem whiteTaitMultigraph_edgeSet {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    E(whiteTaitMultigraph D hAlt) = Set.univ := mkGraphOfSym2_edgeSet _

@[simp] theorem whiteTaitMultigraph_isLink_iff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (u v : WhiteFace D hAlt) :
    (whiteTaitMultigraph D hAlt).IsLink i u v ↔ whiteCrossingFaces D hAlt i = s(u, v) :=
  mkGraphOfSym2_isLink_iff _ _ _ _

@[simp] theorem whiteTaitMultigraph_isLoopAt_iff {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (u : WhiteFace D hAlt) :
    (whiteTaitMultigraph D hAlt).IsLoopAt i u ↔ whiteCrossingFaces D hAlt i = s(u, u) :=
  mkGraphOfSym2_isLink_iff _ _ _ _

private lemma exists_eq_diag_iff_isDiag {α : Type*} (z : Sym2 α) :
    (∃ x : α, z = s(x, x)) ↔ z.IsDiag := by
  induction z using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨x, h⟩; rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rintro rfl; exact ⟨a, rfl⟩

/-- Crossing `i` is a self-loop in `G_B(D)` iff `blackCrossingFaces D hAlt i` is diagonal. -/
theorem isLoop_blackTaitMultigraph_iff_isDiag {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    IsLoop (blackTaitMultigraph D hAlt) i ↔ (blackCrossingFaces D hAlt i).IsDiag := by
  rw [isLoop_iff]; simp only [blackTaitMultigraph_isLoopAt_iff]
  exact exists_eq_diag_iff_isDiag _

/-- Crossing `i` is a self-loop in `G_W(D)` iff `whiteCrossingFaces D hAlt i` is diagonal. -/
theorem isLoop_whiteTaitMultigraph_iff_isDiag {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    IsLoop (whiteTaitMultigraph D hAlt) i ↔ (whiteCrossingFaces D hAlt i).IsDiag := by
  rw [isLoop_iff]; simp only [whiteTaitMultigraph_isLoopAt_iff]
  exact exists_eq_diag_iff_isDiag _

/-- An alternating diagram `D` is reduced iff no crossing is a self-loop in `G_B(D)` or `G_W(D)`. -/
theorem isReduced_iff_forall_not_isLoop_black_white {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) :
    D.IsReduced ↔ ∀ i : Fin n,
      ¬ IsLoop (blackTaitMultigraph D hAlt) i ∧ ¬ IsLoop (whiteTaitMultigraph D hAlt) i := by
  rw [PDCode.isReduced_iff]
  refine forall_congr' fun i ↦ ?_
  rw [isNugatoryCrossing_iff_isDiag_crossingFaces D hAlt i,
    ← isLoop_blackTaitMultigraph_iff_isDiag D hAlt i,
    ← isLoop_whiteTaitMultigraph_iff_isDiag D hAlt i, not_or]

/-- Mirror reflection induces `G_B(D) ≃ G_W(D.mirror)`. -/
noncomputable def mirrorBlackTaitMultigraphIso {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Graph.Iso (blackTaitMultigraph D hAlt)
      (whiteTaitMultigraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt)) :=
  mkGraphIsoOfSym2 (mirrorBlackToWhiteEquiv D hAlt) (Equiv.refl (Fin n))
    (mirrorBlackToWhiteEquiv_blackCrossingFaces D hAlt)

@[simp] theorem mirrorBlackTaitMultigraphIso_vertexEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (x : V(blackTaitMultigraph D hAlt)) :
    ((mirrorBlackTaitMultigraphIso D hAlt).vertexEquiv x).val =
      mirrorBlackToWhiteEquiv D hAlt x.val :=
  mkGraphIsoOfSym2_vertexEquiv_apply _ _ _ x

@[simp] theorem mirrorBlackTaitMultigraphIso_edgeEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (e : E(blackTaitMultigraph D hAlt)) :
    ((mirrorBlackTaitMultigraphIso D hAlt).edgeEquiv e).val = e.val :=
  mkGraphIsoOfSym2_edgeEquiv_apply _ _ _ e

/-- Mirror reflection induces `G_W(D) ≃ G_B(D.mirror)`. -/
noncomputable def mirrorWhiteTaitMultigraphIso {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Graph.Iso (whiteTaitMultigraph D hAlt)
      (blackTaitMultigraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt)) :=
  mkGraphIsoOfSym2 (mirrorWhiteToBlackEquiv D hAlt) (Equiv.refl (Fin n))
    (mirrorWhiteToBlackEquiv_whiteCrossingFaces D hAlt)

@[simp] theorem mirrorWhiteTaitMultigraphIso_vertexEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (x : V(whiteTaitMultigraph D hAlt)) :
    ((mirrorWhiteTaitMultigraphIso D hAlt).vertexEquiv x).val =
      mirrorWhiteToBlackEquiv D hAlt x.val :=
  mkGraphIsoOfSym2_vertexEquiv_apply _ _ _ x

@[simp] theorem mirrorWhiteTaitMultigraphIso_edgeEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (e : E(whiteTaitMultigraph D hAlt)) :
    ((mirrorWhiteTaitMultigraphIso D hAlt).edgeEquiv e).val = e.val :=
  mkGraphIsoOfSym2_edgeEquiv_apply _ _ _ e

/-- Relabelling induces a multigraph isomorphism on `G_B`. -/
noncomputable def relabelBlackTaitMultigraphIso {n m : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    Graph.Iso (blackTaitMultigraph D hAlt)
      (blackTaitMultigraph (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt)) :=
  mkGraphIsoOfSym2 (relabelBlackFaceEquiv D hAlt half cross) cross
    (relabelBlackFaceEquiv_blackCrossingFaces D hAlt half cross)

@[simp] theorem relabelBlackTaitMultigraphIso_vertexEquiv_apply {n m : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (x : V(blackTaitMultigraph D hAlt)) :
    ((relabelBlackTaitMultigraphIso D hAlt half cross).vertexEquiv x).val =
      relabelBlackFaceEquiv D hAlt half cross x.val :=
  mkGraphIsoOfSym2_vertexEquiv_apply _ _ _ x

@[simp] theorem relabelBlackTaitMultigraphIso_edgeEquiv_apply {n m : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : E(blackTaitMultigraph D hAlt)) :
    ((relabelBlackTaitMultigraphIso D hAlt half cross).edgeEquiv e).val = cross e.val :=
  mkGraphIsoOfSym2_edgeEquiv_apply _ _ _ e

/-- Relabelling induces a multigraph isomorphism on `G_W`. -/
noncomputable def relabelWhiteTaitMultigraphIso {n m : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    Graph.Iso (whiteTaitMultigraph D hAlt)
      (whiteTaitMultigraph (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt)) :=
  mkGraphIsoOfSym2 (relabelWhiteFaceEquiv D hAlt half cross) cross
    (relabelWhiteFaceEquiv_whiteCrossingFaces D hAlt half cross)

@[simp] theorem relabelWhiteTaitMultigraphIso_vertexEquiv_apply {n m : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (x : V(whiteTaitMultigraph D hAlt)) :
    ((relabelWhiteTaitMultigraphIso D hAlt half cross).vertexEquiv x).val =
      relabelWhiteFaceEquiv D hAlt half cross x.val :=
  mkGraphIsoOfSym2_vertexEquiv_apply _ _ _ x

@[simp] theorem relabelWhiteTaitMultigraphIso_edgeEquiv_apply {n m : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (e : E(whiteTaitMultigraph D hAlt)) :
    ((relabelWhiteTaitMultigraphIso D hAlt half cross).edgeEquiv e).val = cross e.val :=
  mkGraphIsoOfSym2_edgeEquiv_apply _ _ _ e

/-- Crossing rotation induces a multigraph isomorphism on `G_B`. -/
noncomputable def rotateCrossingBlackTaitMultigraphIso {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) :
    Graph.Iso (blackTaitMultigraph D hAlt)
      (blackTaitMultigraph (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) :=
  mkGraphIsoOfSym2 (rotateCrossingBlackFaceEquiv D hAlt j) (Equiv.refl (Fin n))
    (rotateCrossingBlackFaceEquiv_blackCrossingFaces D hAlt j)

@[simp] theorem rotateCrossingBlackTaitMultigraphIso_vertexEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) (x : V(blackTaitMultigraph D hAlt)) :
    ((rotateCrossingBlackTaitMultigraphIso D hAlt j).vertexEquiv x).val =
      rotateCrossingBlackFaceEquiv D hAlt j x.val :=
  mkGraphIsoOfSym2_vertexEquiv_apply _ _ _ x

@[simp] theorem rotateCrossingBlackTaitMultigraphIso_edgeEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) (e : E(blackTaitMultigraph D hAlt)) :
    ((rotateCrossingBlackTaitMultigraphIso D hAlt j).edgeEquiv e).val = e.val :=
  mkGraphIsoOfSym2_edgeEquiv_apply _ _ _ e

/-- Crossing rotation induces a multigraph isomorphism on `G_W`. -/
noncomputable def rotateCrossingWhiteTaitMultigraphIso {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) :
    Graph.Iso (whiteTaitMultigraph D hAlt)
      (whiteTaitMultigraph (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) :=
  mkGraphIsoOfSym2 (rotateCrossingWhiteFaceEquiv D hAlt j) (Equiv.refl (Fin n))
    (rotateCrossingWhiteFaceEquiv_whiteCrossingFaces D hAlt j)

@[simp] theorem rotateCrossingWhiteTaitMultigraphIso_vertexEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) (x : V(whiteTaitMultigraph D hAlt)) :
    ((rotateCrossingWhiteTaitMultigraphIso D hAlt j).vertexEquiv x).val =
      rotateCrossingWhiteFaceEquiv D hAlt j x.val :=
  mkGraphIsoOfSym2_vertexEquiv_apply _ _ _ x

@[simp] theorem rotateCrossingWhiteTaitMultigraphIso_edgeEquiv_apply {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) (e : E(whiteTaitMultigraph D hAlt)) :
    ((rotateCrossingWhiteTaitMultigraphIso D hAlt j).edgeEquiv e).val = e.val :=
  mkGraphIsoOfSym2_edgeEquiv_apply _ _ _ e

/-- Transitivity lift from `D.toPermutationTriple.IsConnected` to graph reachability along any
half-edge map `φ : Fin (4 * n) → α` compatible with `crossingRotation` and `edgePair`. -/
theorem monodromy_reachable {n : ℕ} {α β : Type*} (D : PDCode n)
    (hConn : D.toPermutationTriple.IsConnected) {G : Graph α β} (hV : V(G) = Set.univ)
    (φ : Fin (4 * n) → α)
    (hrot : ∀ x, G.Reachable (φ x) (φ (D.crossingRotation x)))
    (hep : ∀ x, G.Reachable (φ x) (φ (D.edgePair.val x))) (a b : Fin (4 * n)) :
    G.Reachable (φ a) (φ b) := by
  have hmem : b ∈ MulAction.orbit D.toPermutationTriple.monodromyGroup a := by
    have := hConn.isPretransitive
    exact MulAction.mem_orbit_iff.mpr (MulAction.exists_smul_eq _ a b)
  obtain ⟨g, rfl⟩ := hmem
  have hg : (g : Equiv.Perm (Fin (4 * n))) ∈
      Subgroup.closure ({D.toPermutationTriple.σ0, D.toPermutationTriple.σ1} :
        Set (Equiv.Perm (Fin (4 * n)))) :=
    D.toPermutationTriple.closure_pair_eq_monodromyGroup.symm ▸ g.property
  refine Subgroup.closure_induction
    (p := fun (σ : Equiv.Perm (Fin (4 * n))) _ ↦ ∀ x : Fin (4 * n), G.Reachable (φ x) (φ (σ x)))
    (fun σ hσ x ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · rw [D.toPermutationTriple_σ0]; exact hrot x
      · rw [D.toPermutationTriple_σ1]; exact hep x)
    (fun x ↦ Graph.Reachable.refl (hV ▸ Set.mem_univ _))
    (fun σ τ _ _ hσ hτ x ↦ (hτ x).trans (hσ (τ x)))
    (fun σ _ hσ x ↦ by
      have hb := hσ (σ⁻¹ x)
      have hinv : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      rw [hinv] at hb; exact hb.symm)
    hg a

private lemma crossingRotation_inv_crossing {n : ℕ} (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.crossingRotation⁻¹ (D.crossing i s) = D.crossing i (s - 1) := by
  apply D.crossingRotation.injective
  have hinv : D.crossingRotation (D.crossingRotation⁻¹ (D.crossing i s)) = D.crossing i s :=
    D.crossingRotation.apply_symm_apply _
  rw [hinv]
  simp [sub_add_cancel]

private lemma halfEdgeIsOver_crossingRotation_inv {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    D.halfEdgeIsOver (D.crossingRotation⁻¹ h) = !D.halfEdgeIsOver h := by
  have h1 := D.halfEdgeIsOver_crossingRotation (D.crossingRotation⁻¹ h)
  have hinv : D.crossingRotation (D.crossingRotation⁻¹ h) = h :=
    D.crossingRotation.apply_symm_apply _
  rw [hinv] at h1
  change D.halfEdgeIsOver h = !D.halfEdgeIsOver (D.crossingRotation⁻¹ h) at h1
  rw [h1]; cases D.halfEdgeIsOver (D.crossingRotation⁻¹ h) <;> rfl

private noncomputable def blackFaceOfHalf {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (h : Fin (4 * n)) : BlackFace D hAlt :=
  if hh : D.halfEdgeIsOver h = true then
    ⟨D.face h, by rw [faceIsOver_face D hAlt h, hh]⟩
  else
    ⟨D.face (D.crossingRotation⁻¹ h), by
      rw [faceIsOver_face D hAlt, halfEdgeIsOver_crossingRotation_inv]
      cases hb : D.halfEdgeIsOver h
      · rfl
      · exact (hh hb).elim⟩

private lemma blackFaceOfHalf_edgePair {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (h : Fin (4 * n)) :
    blackFaceOfHalf D hAlt (D.edgePair.val h) = blackFaceOfHalf D hAlt h := by
  have halt := (PDCode.isAlternating_iff.mp hAlt) h
  ext
  cases hb : D.halfEdgeIsOver h
  · simp only [blackFaceOfHalf, halt, hb, Bool.not_false, ↓reduceDIte, Bool.false_eq_true]
    have hfp : D.facePerm (D.crossingRotation⁻¹ h) = D.edgePair.val h := by
      simp [PDCode.facePerm_apply]
    rw [← hfp, D.face_facePerm]
  · simp only [blackFaceOfHalf, halt, hb, Bool.not_true, Bool.false_eq_true, ↓reduceDIte]
    have hfp : D.facePerm (D.crossingRotation⁻¹ (D.edgePair.val h)) = h := by
      simp [PDCode.facePerm_apply, D.edgePair.prop.involutive h]
    rw [← D.face_facePerm, hfp]

private lemma blackFaceOfHalf_crossingRotation_reachable {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    (blackTaitMultigraph D hAlt).Reachable
      (blackFaceOfHalf D hAlt h) (blackFaceOfHalf D hAlt (D.crossingRotation h)) := by
  have hrot := D.halfEdgeIsOver_crossingRotation h
  cases hb : D.halfEdgeIsOver h
  · obtain ⟨⟨i, s⟩, hs_eq⟩ := ((PDCode.crossingSlotEquiv n).trans D.halfEdge).surjective h
    have hEqC : D.crossing i s = h := (D.crossing_apply i s).trans hs_eq
    subst hEqC
    have hcr : D.crossingRotation (D.crossing i s) = D.crossing i (s + 1) := by
      rw [D.crossing_apply]; exact D.crossingRotation_crossing i s
    have hcr_inv := crossingRotation_inv_crossing D i s
    have h1 : blackFaceOfHalf D hAlt (D.crossing i s) =
        ⟨D.face (D.crossing i (s - 1)), by
          rw [faceIsOver_face D hAlt, ← hcr_inv, halfEdgeIsOver_crossingRotation_inv,
            hb]; rfl⟩ := by
      ext; simp only [blackFaceOfHalf, hb, Bool.false_eq_true, ↓reduceDIte, hcr_inv]
    have h2 : blackFaceOfHalf D hAlt (D.crossingRotation (D.crossing i s)) =
        ⟨D.face (D.crossing i (s + 1)), by
          rw [faceIsOver_face D hAlt, ← hcr, hrot, hb]; rfl⟩ := by
      ext; simp only [blackFaceOfHalf, hrot, hb, Bool.not_false, ↓reduceDIte]; rw [hcr]
    rw [h1, h2]
    have his : D.isOver i s = false := by simpa [PDCode.halfEdgeIsOver_crossing] using hb
    have hlink : (blackTaitMultigraph D hAlt).IsLink i
        ⟨D.face (D.crossing i (s - 1)), by
          rw [faceIsOver_face D hAlt, ← hcr_inv, halfEdgeIsOver_crossingRotation_inv, hb]; rfl⟩
        ⟨D.face (D.crossing i (s + 1)), by
          rw [faceIsOver_face D hAlt, ← hcr, hrot, hb]; rfl⟩ := by
      rw [blackTaitMultigraph_isLink_iff, blackCrossingFaces_def]
      simp only [Sym2.eq_iff, Subtype.ext_iff]
      have hs4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases Bool.dichotomy (D.overPair i) with hop | hop <;> rcases hs4 with rfl | rfl | rfl | rfl
      · simp [PDCode.isOver_def, hop] at his
      · simp [hop, show (1 : Fin 4) + 1 = 2 from rfl]
      · simp [PDCode.isOver_def, hop] at his
      · simp [hop, show (3 : Fin 4) - 1 = 2 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]
      · simp [hop, show (0 : Fin 4) - 1 = 3 from rfl, show (0 : Fin 4) + 1 = 1 from rfl]
      · simp [PDCode.isOver_def, hop] at his
      · simp [hop, show (2 : Fin 4) - 1 = 1 from rfl, show (2 : Fin 4) + 1 = 3 from rfl]
      · simp [PDCode.isOver_def, hop] at his
    exact hlink.reachable
  · have hEq : blackFaceOfHalf D hAlt (D.crossingRotation h) = blackFaceOfHalf D hAlt h := by
      ext; simp [blackFaceOfHalf, hrot, hb]
    rw [hEq]
    exact Graph.Reachable.refl (blackTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _)

/-- If `1 ≤ n` and the monodromy triple of an alternating diagram `D` is connected, then
`blackTaitMultigraph D hAlt` is connected. -/
theorem connected_blackTaitMultigraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hn : 1 ≤ n) (hConn : D.toPermutationTriple.IsConnected) :
    (blackTaitMultigraph D hAlt).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨blackFaceOfHalf D hAlt ⟨0, by omega⟩,
    blackTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _⟩, fun u v _ _ ↦ ?_⟩
  obtain ⟨hu, hhu⟩ := D.face_surjective u.val
  obtain ⟨hv, hhv⟩ := D.face_surjective v.val
  have hub : blackFaceOfHalf D hAlt hu = u := by
    ext; have hov : D.halfEdgeIsOver hu = true := by
        rw [← faceIsOver_face D hAlt, hhu]; exact u.property
    simp [blackFaceOfHalf, hov, hhu]
  have hvb : blackFaceOfHalf D hAlt hv = v := by
    ext; have hov : D.halfEdgeIsOver hv = true := by
        rw [← faceIsOver_face D hAlt, hhv]; exact v.property
    simp [blackFaceOfHalf, hov, hhv]
  rw [← hub, ← hvb]
  exact monodromy_reachable D hConn (blackTaitMultigraph_vertexSet D hAlt)
    (blackFaceOfHalf D hAlt) (blackFaceOfHalf_crossingRotation_reachable D hAlt)
    (fun x ↦ by
      rw [blackFaceOfHalf_edgePair]
      exact Graph.Reachable.refl (blackTaitMultigraph_vertexSet D hAlt ▸ Set.mem_univ _)) hu hv

/-- If `1 ≤ n` and the monodromy triple of an alternating diagram `D` is connected, then
`whiteTaitMultigraph D hAlt` is connected. -/
theorem connected_whiteTaitMultigraph {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hn : 1 ≤ n) (hConn : D.toPermutationTriple.IsConnected) :
    (whiteTaitMultigraph D hAlt).Connected := by
  have hMir := connected_blackTaitMultigraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt) hn
    (by rwa [D.toPermutationTriple_mirror])
  exact ((mirrorWhiteTaitMultigraphIso D hAlt).connected_iff).mp hMir

end TaitMultigraphs

/-! ### 3. Signed Incidence Matrices, Orthogonality, and Planar Spanning-Tree Duality -/

section IncidenceAndDuality

/-- The signed incidence matrix `B ∈ ℤ^{Fin n × BlackFace}` of `blackTaitMultigraph D hAlt`. -/
noncomputable def blackTaitIncidence {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Matrix (Fin n) (BlackFace D hAlt) ℤ :=
  Matrix.of fun i b ↦
    if D.overPair i then
      (if b.val = D.face (D.crossing i 1) then (1 : ℤ) else 0) -
        (if b.val = D.face (D.crossing i 3) then 1 else 0)
    else
      (if b.val = D.face (D.crossing i 0) then (1 : ℤ) else 0) -
        (if b.val = D.face (D.crossing i 2) then 1 else 0)

theorem blackTaitIncidence_def {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    blackTaitIncidence D hAlt = Matrix.of fun i b ↦
      if D.overPair i then
        (if b.val = D.face (D.crossing i 1) then (1 : ℤ) else 0) -
          (if b.val = D.face (D.crossing i 3) then 1 else 0)
      else
        (if b.val = D.face (D.crossing i 0) then (1 : ℤ) else 0) -
          (if b.val = D.face (D.crossing i 2) then 1 else 0) := by rfl

/-- The signed incidence matrix `B* ∈ ℤ^{Fin n × WhiteFace}` of `whiteTaitMultigraph D hAlt`. -/
noncomputable def whiteTaitIncidence {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    Matrix (Fin n) (WhiteFace D hAlt) ℤ :=
  Matrix.of fun i w ↦
    if D.overPair i then
      (if w.val = D.face (D.crossing i 0) then (1 : ℤ) else 0) -
        (if w.val = D.face (D.crossing i 2) then 1 else 0)
    else
      (if w.val = D.face (D.crossing i 3) then (1 : ℤ) else 0) -
        (if w.val = D.face (D.crossing i 1) then 1 else 0)

theorem whiteTaitIncidence_def {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    whiteTaitIncidence D hAlt = Matrix.of fun i w ↦
      if D.overPair i then
        (if w.val = D.face (D.crossing i 0) then (1 : ℤ) else 0) -
          (if w.val = D.face (D.crossing i 2) then 1 else 0)
      else
        (if w.val = D.face (D.crossing i 3) then (1 : ℤ) else 0) -
          (if w.val = D.face (D.crossing i 1) then 1 else 0) := by rfl

private lemma incidence_transpose_mul_eq_weightedLaplacian {α β : Type*}
    [DecidableEq α] (u v : β → α) (S : Set β) [Fintype S] :
    let G := (mkGraphOfSym2 (fun e : β ↦ s(u e, v e))).restrict S
    let M : Matrix S α ℤ := Matrix.of fun e x ↦
      (if x = u e.val then (1 : ℤ) else 0) - (if x = v e.val then 1 else 0)
    (Mᵀ * M).submatrix Subtype.val Subtype.val = weightedLaplacian G (fun _ ↦ (1 : ℤ)) := by
  classical
  intro G M
  let eFin : S ≃ (Set.toFinite S).toFinset :=
    Equiv.subtypeEquivRight fun _ ↦ (Set.toFinite S).mem_toFinset.symm
  have hE : E(G) = S := by simp [G]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.submatrix_apply, weightedLaplacian_apply_self, hE,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S),
      ← Finset.sum_coe_sort (Set.toFinite S).toFinset]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
    refine Fintype.sum_equiv eFin _ _ fun e ↦ ?_
    have hnl : G.IsNonloopAt e.val x.val ↔
        (x.val = u e.val ∨ x.val = v e.val) ∧ u e.val ≠ v e.val := by
      simp only [Graph.IsNonloopAt, G, Graph.restrict_isLink, mkGraphOfSym2_isLink_iff, e.property,
        true_and]
      constructor
      · rintro ⟨z, hxz, hlk⟩
        rcases Sym2.eq_iff.mp hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl h1.symm, fun huv ↦ hxz (h1.symm.trans (huv.trans h2)).symm⟩
        · exact ⟨Or.inr h2.symm, fun huv ↦ hxz (h2.symm.trans (huv.symm.trans h1)).symm⟩
      · rintro ⟨h | h, huv⟩
        · rw [h]; exact ⟨v e.val, huv.symm, rfl⟩
        · rw [h]; exact ⟨u e.val, huv, Sym2.eq_swap⟩
    simp only [eFin, Equiv.subtypeEquivRight_apply_coe, hnl]
    by_cases h1 : x.val = u e.val <;> by_cases h2 : x.val = v e.val
    · have huv : u e.val = v e.val := h1.symm.trans h2; simp [h1, huv]
    · have huv : u e.val ≠ v e.val := fun h ↦ h2 (h1.trans h); simp [h1, huv]
    · have huv : v e.val ≠ u e.val := fun h ↦ h1 (h2.trans h); simp [h2, huv, huv.symm]
    · simp [h1, h2]
  · have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
    rw [Matrix.submatrix_apply, weightedLaplacian_apply_of_ne _ _ hxy, hE,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S), ← Finset.sum_neg_distrib,
      ← Finset.sum_coe_sort (Set.toFinite S).toFinset]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
    refine Fintype.sum_equiv eFin _ _ fun e ↦ ?_
    have hlk : G.IsLink e.val x.val y.val ↔
      (x.val = u e.val ∧ y.val = v e.val) ∨ (x.val = v e.val ∧ y.val = u e.val) := by
      simp only [G, Graph.restrict_isLink, mkGraphOfSym2_isLink_iff, e.property, true_and,
          Sym2.eq_iff]
      tauto
    simp only [eFin, Equiv.subtypeEquivRight_apply_coe, hlk]
    by_cases huv : u e.val = v e.val
    · have hno : ¬ ((x.val = u e.val ∧ y.val = v e.val) ∨ (x.val = v e.val ∧ y.val = u e.val)) := by
        rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact hne (hx.trans (huv.trans hy.symm))
        · exact hne (hx.trans (huv.symm.trans hy.symm))
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]; simp [huv]
    · by_cases h1 : x.val = u e.val <;> by_cases h2 : x.val = v e.val <;>
        by_cases h3 : y.val = u e.val <;> by_cases h4 : y.val = v e.val
      all_goals
        try exact (huv (h1.symm.trans h2)).elim
        try exact (huv (h3.symm.trans h4)).elim
        try exact (hne (h1.trans h3.symm)).elim
        try exact (hne (h2.trans h4.symm)).elim
      all_goals simp [h1, h2, h3, h4, huv, Ne.symm huv]

/-- Canonical first black endpoint of crossing `i` in `G_B(D)`. -/
noncomputable def blackEnd₀ {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    BlackFace D hAlt :=
  ⟨D.face (D.crossing i (if D.overPair i then 1 else 0)), by cases ho : D.overPair i <;> simp [ho]⟩

@[simp] theorem blackEnd₀_val {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    (blackEnd₀ D hAlt i).val = D.face (D.crossing i (if D.overPair i then 1 else 0)) := by rfl

/-- Canonical second black endpoint of crossing `i` in `G_B(D)`. -/
noncomputable def blackEnd₁ {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    BlackFace D hAlt :=
  ⟨D.face (D.crossing i (if D.overPair i then 3 else 2)), by cases ho : D.overPair i <;> simp [ho]⟩

@[simp] theorem blackEnd₁_val {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    (blackEnd₁ D hAlt i).val = D.face (D.crossing i (if D.overPair i then 3 else 2)) := by rfl

/-- Canonical first white endpoint of crossing `i` in `G_W(D)`. -/
noncomputable def whiteEnd₀ {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    WhiteFace D hAlt :=
  ⟨D.face (D.crossing i (if D.overPair i then 0 else 3)), by cases ho : D.overPair i <;> simp [ho]⟩

@[simp] theorem whiteEnd₀_val {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    (whiteEnd₀ D hAlt i).val = D.face (D.crossing i (if D.overPair i then 0 else 3)) := by rfl

/-- Canonical second white endpoint of crossing `i` in `G_W(D)`. -/
noncomputable def whiteEnd₁ {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    WhiteFace D hAlt :=
  ⟨D.face (D.crossing i (if D.overPair i then 2 else 1)), by cases ho : D.overPair i <;> simp [ho]⟩

@[simp] theorem whiteEnd₁_val {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    (whiteEnd₁ D hAlt i).val = D.face (D.crossing i (if D.overPair i then 2 else 1)) := by rfl

theorem blackTaitMultigraph_eq_mkEnds {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    blackTaitMultigraph D hAlt =
      mkGraphOfSym2 (fun i : Fin n ↦ s(blackEnd₀ D hAlt i, blackEnd₁ D hAlt i)) := by
  refine Graph.ext (by rw [blackTaitMultigraph_vertexSet, mkGraphOfSym2_vertexSet]) fun i u v ↦ ?_
  simp only [blackTaitMultigraph_isLink_iff, blackCrossingFaces_def, mkGraphOfSym2_isLink_iff]
  rfl

theorem whiteTaitMultigraph_eq_mkEnds {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    whiteTaitMultigraph D hAlt =
      mkGraphOfSym2 (fun i : Fin n ↦ s(whiteEnd₀ D hAlt i, whiteEnd₁ D hAlt i)) := by
  refine Graph.ext (by rw [whiteTaitMultigraph_vertexSet, mkGraphOfSym2_vertexSet]) fun i u v ↦ ?_
  simp only [whiteTaitMultigraph_isLink_iff, whiteCrossingFaces_def, mkGraphOfSym2_isLink_iff,
    Sym2.eq_iff, Subtype.ext_iff, whiteEnd₀, whiteEnd₁]
  rcases Bool.dichotomy (D.overPair i) with ho | ho
  · simp only [ho, Bool.false_eq_true, ↓reduceIte]; tauto
  · simp only [ho, ↓reduceIte]

theorem blackTaitIncidence_apply_ends {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (b : BlackFace D hAlt) :
    blackTaitIncidence D hAlt i b =
      (if b = blackEnd₀ D hAlt i then (1 : ℤ) else 0) -
        (if b = blackEnd₁ D hAlt i then 1 else 0) := by
  rw [blackTaitIncidence_def]
  cases ho : D.overPair i <;>
    simp only [Matrix.of_apply, ho, Bool.false_eq_true, ↓reduceIte, blackEnd₀, blackEnd₁,
      Subtype.ext_iff]

theorem whiteTaitIncidence_apply_ends {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) (w : WhiteFace D hAlt) :
    whiteTaitIncidence D hAlt i w =
      (if w = whiteEnd₀ D hAlt i then (1 : ℤ) else 0) -
        (if w = whiteEnd₁ D hAlt i then 1 else 0) := by
  rw [whiteTaitIncidence_def]
  cases ho : D.overPair i <;>
    simp only [Matrix.of_apply, ho, Bool.false_eq_true, ↓reduceIte, whiteEnd₀, whiteEnd₁,
      Subtype.ext_iff]

/-- `Bᵀ * B` equals the unweighted Laplacian of `blackTaitMultigraph D hAlt`. -/
theorem blackTaitIncidence_transpose_mul_self {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    ((blackTaitIncidence D hAlt)ᵀ * blackTaitIncidence D hAlt).submatrix Subtype.val Subtype.val =
      weightedLaplacian (blackTaitMultigraph D hAlt) (fun _ ↦ (1 : ℤ)) := by
  have hres : (blackTaitMultigraph D hAlt).restrict Set.univ = blackTaitMultigraph D hAlt :=
    Graph.ext rfl fun _ _ _ ↦ by simp
  rw [← hres, blackTaitMultigraph_eq_mkEnds D hAlt,
    ← incidence_transpose_mul_eq_weightedLaplacian (blackEnd₀ D hAlt) (blackEnd₁ D hAlt) Set.univ]
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    blackTaitIncidence_apply_ends]
  exact (Fintype.sum_equiv (Equiv.Set.univ (Fin n))
    (fun (e : (Set.univ : Set (Fin n))) ↦
      ((if u.val = blackEnd₀ D hAlt e.val then (1 : ℤ) else 0) -
        (if u.val = blackEnd₁ D hAlt e.val then 1 else 0)) *
      ((if v.val = blackEnd₀ D hAlt e.val then (1 : ℤ) else 0) -
        (if v.val = blackEnd₁ D hAlt e.val then 1 else 0)))
    (fun i ↦
      ((if u.val = blackEnd₀ D hAlt i then (1 : ℤ) else 0) -
        (if u.val = blackEnd₁ D hAlt i then 1 else 0)) *
      ((if v.val = blackEnd₀ D hAlt i then (1 : ℤ) else 0) -
        (if v.val = blackEnd₁ D hAlt i then 1 else 0)))
    fun _ ↦ rfl).symm

/-- `(B*)ᵀ * B*` equals the unweighted Laplacian of `whiteTaitMultigraph D hAlt`. -/
theorem whiteTaitIncidence_transpose_mul_self {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating) :
    ((whiteTaitIncidence D hAlt)ᵀ * whiteTaitIncidence D hAlt).submatrix Subtype.val Subtype.val =
      weightedLaplacian (whiteTaitMultigraph D hAlt) (fun _ ↦ (1 : ℤ)) := by
  have hres : (whiteTaitMultigraph D hAlt).restrict Set.univ = whiteTaitMultigraph D hAlt :=
    Graph.ext rfl fun _ _ _ ↦ by simp
  rw [← hres, whiteTaitMultigraph_eq_mkEnds D hAlt,
    ← incidence_transpose_mul_eq_weightedLaplacian (whiteEnd₀ D hAlt) (whiteEnd₁ D hAlt) Set.univ]
  ext u v
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    whiteTaitIncidence_apply_ends]
  exact (Fintype.sum_equiv (Equiv.Set.univ (Fin n))
    (fun (e : (Set.univ : Set (Fin n))) ↦
      ((if u.val = whiteEnd₀ D hAlt e.val then (1 : ℤ) else 0) -
        (if u.val = whiteEnd₁ D hAlt e.val then 1 else 0)) *
      ((if v.val = whiteEnd₀ D hAlt e.val then (1 : ℤ) else 0) -
        (if v.val = whiteEnd₁ D hAlt e.val then 1 else 0)))
    (fun i ↦
      ((if u.val = whiteEnd₀ D hAlt i then (1 : ℤ) else 0) -
        (if u.val = whiteEnd₁ D hAlt i then 1 else 0)) *
      ((if v.val = whiteEnd₀ D hAlt i then (1 : ℤ) else 0) -
        (if v.val = whiteEnd₁ D hAlt i then 1 else 0)))
    fun _ ↦ rfl).symm

/-- **Signed incidence orthogonality**: `Bᵀ * B* = 0` for every alternating diagram `D`. -/
theorem blackTaitIncidence_transpose_mul_whiteTaitIncidence {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) :
    (blackTaitIncidence D hAlt)ᵀ * whiteTaitIncidence D hAlt = 0 := by
  ext b w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hterm : ∀ i : Fin n,
      blackTaitIncidence D hAlt i b * whiteTaitIncidence D hAlt i w =
        ∑ s : Fin 4,
          (if b.val = D.face (D.crossing i s) then (1 : ℤ) else 0) *
            ((if w.val = D.face (D.crossingRotation⁻¹ (D.crossing i s)) then (1 : ℤ) else 0) -
              (if w.val = D.face (D.crossingRotation (D.crossing i s)) then 1 else 0)) := fun i ↦ by
    have hcr : ∀ s : Fin 4, D.crossingRotation (D.crossing i s) = D.crossing i (s + 1) :=
      fun s ↦ by rw [D.crossing_apply]; exact D.crossingRotation_crossing i s
    have hcri := crossingRotation_inv_crossing D i
    have hne : ∀ s : Fin 4, D.isOver i s = false → b.val ≠ D.face (D.crossing i s) :=
      fun s hs hEq ↦ by
      have h1 := b.property; rw [hEq, faceIsOver_crossing D hAlt i s, hs] at h1
      exact Bool.false_ne_true h1
    rw [blackTaitIncidence_def, whiteTaitIncidence_def]
    simp only [Matrix.of_apply, Fin.sum_univ_four, hcr, hcri, Fin.reduceAdd, Fin.reduceSub]
    cases ho : D.overPair i
    · have h1 := hne 1 (by simp [PDCode.isOver_def, ho])
      have h3 := hne 3 (by simp [PDCode.isOver_def, ho])
      simp only [Bool.false_eq_true, ↓reduceIte, h1, h3, zero_mul, add_zero]; ring
    · have h0 := hne 0 (by simp [PDCode.isOver_def, ho])
      have h2 := hne 2 (by simp [PDCode.isOver_def, ho])
      simp only [↓reduceIte, h0, h2, zero_mul, add_zero, zero_add]; ring
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type']
  let eH : Fin n × Fin 4 ≃ Fin (4 * n) := (PDCode.crossingSlotEquiv n).trans D.halfEdge
  have hsum : (∑ x : Fin n × Fin 4,
      (if b.val = D.face (D.crossing x.1 x.2) then (1 : ℤ) else 0) *
        ((if w.val = D.face (D.crossingRotation⁻¹ (D.crossing x.1 x.2)) then (1 : ℤ) else 0) -
          (if w.val = D.face (D.crossingRotation (D.crossing x.1 x.2)) then 1 else 0))) =
      ∑ h : Fin (4 * n),
        (if b.val = D.face h then (1 : ℤ) else 0) *
          ((if w.val = D.face (D.crossingRotation⁻¹ h) then (1 : ℤ) else 0) -
            (if w.val = D.face (D.crossingRotation h) then 1 else 0)) :=
    Fintype.sum_equiv eH _ _ fun ⟨i, s⟩ ↦ by
      simp only [eH, Equiv.trans_apply, D.crossing_apply]
      rfl
  rw [hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  refine sub_eq_zero.mpr <| (Equiv.sum_comp D.facePerm fun h : Fin (4 * n) ↦
    (if b.val = D.face h then (1 : ℤ) else 0) *
      (if w.val = D.face (D.crossingRotation⁻¹ h) then (1 : ℤ) else 0)).symm.trans ?_
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hrot : D.face (D.crossingRotation⁻¹ (D.facePerm h)) = D.face (D.crossingRotation h) := by
    have hfp : D.facePerm (D.crossingRotation⁻¹ (D.facePerm h)) = D.crossingRotation h := by
      simp [PDCode.facePerm_apply]
    rw [← D.face_facePerm, hfp]
  rw [D.face_facePerm, hrot]

/-- Euler's face count identity for a connected planar alternating diagram:
`|V_B(D)| + |V_W(D)| = n + 2`. -/
theorem card_blackFace_add_card_whiteFace {n : ℕ} (D : PDCode n) (hAlt : D.IsAlternating)
    (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected) :
    Fintype.card (BlackFace D hAlt) + Fintype.card (WhiteFace D hAlt) = n + 2 := by
  have hEq : (BlackFace D hAlt ⊕ WhiteFace D hAlt) ≃ D.Face :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun f ↦ if hf : faceIsOver D hAlt f = true then .inl ⟨f, hf⟩
        else .inr ⟨f, Bool.eq_false_iff.mpr hf⟩
      left_inv := fun x ↦ by rcases x with ⟨f, hf⟩ | ⟨f, hf⟩ <;> simp [hf]
      right_inv := fun f ↦ by by_cases hf : faceIsOver D hAlt f = true <;> simp [hf] }
  rw [← Fintype.card_sum, Fintype.card_congr hEq, D.card_face_eq_faceCount,
    (D.isPlanar_iff_faceCount_eq_of_isConnected hConn).mp hPlan]

/-- Determinant of the reduced incidence Gram matrix on `S ⊆ β` equals the spanning-tree count of
the restricted multigraph. -/
theorem det_reduced_incidence_restrict {α β : Type*} [Fintype α] [DecidableEq α]
    (u v : β → α) (v₀ : α) (S : Set β) [Fintype S] :
    let G := (mkGraphOfSym2 (fun e : β ↦ s(u e, v e))).restrict S
    let B : Matrix S {x : α // x ≠ v₀} ℤ := Matrix.of fun e x ↦
      (if x.val = u e.val then (1 : ℤ) else 0) - (if x.val = v e.val then 1 else 0)
    (Bᵀ * B).det = (spanningTreeCount G : ℤ) := by
  classical
  intro G B
  have hL := incidence_transpose_mul_eq_weightedLaplacian u v S
  have hVG : V(G) = Set.univ := by rw [Graph.vertexSet_restrict, mkGraphOfSym2_vertexSet]
  let v₀' : V(G) := ⟨v₀, hVG ▸ Set.mem_univ _⟩
  let eV : {x : V(G) // x ≠ v₀'} ≃ {x : α // x ≠ v₀} :=
    { toFun := fun x ↦ ⟨x.val.val, fun h ↦ x.property (Subtype.ext h)⟩
      invFun := fun x ↦ ⟨⟨x.val, hVG ▸ Set.mem_univ _⟩, fun h ↦ x.property (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : reducedLaplacian G (fun _ ↦ (1 : ℤ)) v₀' = (Bᵀ * B).submatrix eV eV := by
    ext x y; rw [reducedLaplacian_apply, ← hL]; rfl
  have hEG : E(G) = S := by simp [G]
  have : Finite E(G) := by rw [hEG]; infer_instance
  have hdet := det_reducedLaplacian_one (R := ℤ) G v₀'
  rw [hsub, Matrix.det_submatrix_equiv_self eV] at hdet; exact hdet

/-- A spanning tree restricted to its own edge set has spanning-tree count `1`. -/
theorem spanningTreeCount_restrict_of_mem {α β : Type*} {G : Graph α β}
    {S : Set β} (hS : S ∈ spanningTreeSets G) : spanningTreeCount (G.restrict S) = 1 := by
  obtain ⟨hSE, hSconn, hSfin, hVfin, hScard⟩ := mem_spanningTreeSets_iff.mp hS
  have hsets : spanningTreeSets (G.restrict S) = {S} := by
    ext T; rw [mem_spanningTreeSets_iff, Set.mem_singleton_iff]
    have hEG : E(G.restrict S) = S := by
      rw [Graph.edgeSet_restrict]; exact Set.inter_eq_right.mpr hSE
    have hVG : V(G.restrict S) = V(G) := Graph.vertexSet_restrict G S
    constructor
    · rintro ⟨hTS, _, _, _, hTcard⟩
      rw [hEG] at hTS; rw [hVG] at hTcard
      exact Set.eq_of_subset_of_ncard_le hTS (by omega) hSfin
    · intro hTS; subst hTS
      have hrr : (G.restrict T).restrict T = G.restrict T :=
        Graph.ext rfl fun _ _ _ ↦ by simp
      rw [hEG, hVG, hrr]; exact ⟨Set.Subset.rfl, hSconn, hSfin, hVfin, hScard⟩
  rw [spanningTreeCount_def, hsets, Set.ncard_singleton]

/-- Orthogonal incidence duality: if `B₁ᵀ * B₂ = 0`, `|α₁| + |α₂| = |β| + 2`, and `G₂` is
connected, then the complement of any spanning tree of `G₁` is a spanning tree of `G₂`. -/
theorem orthogonal_dual_spanningTree {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [Fintype β]
    [DecidableEq α₁] [DecidableEq α₂]
    (u₁ v₁ : β → α₁) (u₂ v₂ : β → α₂) (a₀ : α₁) (b₀ : α₂)
    (hCard : Fintype.card α₁ + Fintype.card α₂ = Fintype.card β + 2)
    (hConn₂ : (mkGraphOfSym2 (fun e ↦ s(u₂ e, v₂ e))).Connected)
    (hOrth :
      let B₁ : Matrix β {x : α₁ // x ≠ a₀} ℤ := Matrix.of fun e x ↦
        (if x.val = u₁ e then (1 : ℤ) else 0) - (if x.val = v₁ e then 1 else 0)
      let B₂ : Matrix β {x : α₂ // x ≠ b₀} ℤ := Matrix.of fun e x ↦
        (if x.val = u₂ e then (1 : ℤ) else 0) - (if x.val = v₂ e then 1 else 0)
      B₁ᵀ * B₂ = 0)
    {S : Set β} (hS : S ∈ spanningTreeSets (mkGraphOfSym2 (fun e ↦ s(u₁ e, v₁ e)))) :
    Sᶜ ∈ spanningTreeSets (mkGraphOfSym2 (fun e ↦ s(u₂ e, v₂ e))) := by
  classical
  let G₁ := mkGraphOfSym2 (fun e ↦ s(u₁ e, v₁ e))
  let G₂ := mkGraphOfSym2 (fun e ↦ s(u₂ e, v₂ e))
  let B₁ : Matrix β {x : α₁ // x ≠ a₀} ℤ := Matrix.of fun e x ↦
    (if x.val = u₁ e then (1 : ℤ) else 0) - (if x.val = v₁ e then 1 else 0)
  let B₂ : Matrix β {x : α₂ // x ≠ b₀} ℤ := Matrix.of fun e x ↦
    (if x.val = u₂ e then (1 : ℤ) else 0) - (if x.val = v₂ e then 1 else 0)
  obtain ⟨_, _, _, _, hS_card⟩ := mem_spanningTreeSets_iff.mp hS
  have hS_ncard : S.ncard + 1 = Fintype.card α₁ := by
    simpa [G₁, mkGraphOfSym2_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card] using hS_card
  have hcard1 : Fintype.card {x : α₁ // x ≠ a₀} = Fintype.card α₁ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hcard2 : Fintype.card {x : α₂ // x ≠ b₀} = Fintype.card α₂ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos1 : 0 < Fintype.card α₁ := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hpos2 : 0 < Fintype.card α₂ := Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hS_fcard : Fintype.card S = Fintype.card {x : α₁ // x ≠ a₀} := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega
  have hSc_ncard : Sᶜ.ncard + 1 = Fintype.card α₂ := by
    have hadd := Set.ncard_add_ncard_compl S; rw [Nat.card_eq_fintype_card] at hadd; omega
  have hSc_fcard : Fintype.card (Sᶜ : Set β) = Fintype.card {x : α₂ // x ≠ b₀} := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; omega
  let eS : {x : α₁ // x ≠ a₀} ≃ S := (Fintype.equivOfCardEq hS_fcard).symm
  let eSc : {x : α₂ // x ≠ b₀} ≃ (Sᶜ : Set β) := (Fintype.equivOfCardEq hSc_fcard).symm
  let M₁ : Matrix {x : α₁ // x ≠ a₀} {x : α₁ // x ≠ a₀} ℤ := B₁.submatrix (fun i ↦ (eS i).val) id
  let M₂ : Matrix {x : α₂ // x ≠ b₀} {x : α₂ // x ≠ b₀} ℤ := B₂.submatrix (fun i ↦ (eSc i).val) id
  have hM₁_sq : M₁.det ^ 2 = 1 := by
    have h1 := det_reduced_incidence_restrict u₁ v₁ a₀ S
    dsimp only at h1
    rw [spanningTreeCount_restrict_of_mem hS] at h1
    have hsub1 : (B₁.submatrix (Subtype.val : S → β) id) = Matrix.of fun (e : S)
        (x : {x : α₁ // x ≠ a₀}) ↦ (if x.val = u₁ e.val then (1 : ℤ) else 0) -
          (if x.val = v₁ e.val then 1 else 0) := rfl
    have hmul : M₁ᵀ * M₁ = (B₁.submatrix (Subtype.val : S → β) id)ᵀ *
        (B₁.submatrix (Subtype.val : S → β) id) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, M₁, Matrix.submatrix_apply,
        id_eq]
      exact Fintype.sum_equiv eS
        (fun (k : {x : α₁ // x ≠ a₀}) ↦ B₁ (eS k).val i * B₁ (eS k).val j)
        (fun (k : S) ↦ B₁ k.val i * B₁ k.val j) fun _ ↦ rfl
    calc M₁.det ^ 2 = M₁ᵀ.det * M₁.det := by rw [sq, Matrix.det_transpose]
      _ = (M₁ᵀ * M₁).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hmul, hsub1]; exact_mod_cast h1
  have hM₁_ne : M₁.det ≠ 0 := by intro h0; rw [h0] at hM₁_sq; norm_num at hM₁_sq
  have hL₂_pos : 0 < (B₂ᵀ * B₂).det := by
    have h2 := det_reduced_incidence_restrict u₂ v₂ b₀ Set.univ
    dsimp only at h2
    have hres : G₂.restrict Set.univ = G₂ := Graph.ext rfl fun _ _ _ ↦ by simp
    let U := (Set.univ : Set β)
    have hmul : B₂ᵀ * B₂ = (B₂.submatrix (Subtype.val : U → β) id)ᵀ *
        (B₂.submatrix (Subtype.val : U → β) id) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact (Fintype.sum_equiv (Equiv.Set.univ β)
        (fun e : U ↦ B₂ e.val i * B₂ e.val j) (fun e : β ↦ B₂ e i * B₂ e j) fun _ ↦ rfl).symm
    rw [hmul, show (B₂.submatrix (Subtype.val : U → β) id) =
      Matrix.of fun (e : U) (x : {x : α₂ // x ≠ b₀}) ↦
        (if x.val = u₂ e.val then (1 : ℤ) else 0) - (if x.val = v₂ e.val then 1 else 0) from rfl,
      h2, hres]
    exact_mod_cast spanningTreeCount_pos_of_connected hConn₂
  have hM₂_ne : M₂.det ≠ 0 := by
    intro h0
    let φ := Int.castRingHom ℚ
    have h0Q : (M₂.map φ).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    obtain ⟨w, hw_ne, hM₂w⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0Q
    have hB₂w_compl : ∀ e : β, e ∉ S → ((B₂.map φ) *ᵥ w) e = 0 := fun e he ↦ by
      have hrow := congrFun hM₂w (eSc.symm ⟨e, he⟩)
      simpa [M₂, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, eSc.apply_symm_apply] using hrow
    have hM₁_mul : (M₁ᵀ.map φ) *ᵥ (fun i ↦ ((B₂.map φ) *ᵥ w) (eS i).val) = 0 := by
      ext x
      have horth_x : ((B₁.map φ)ᵀ *ᵥ ((B₂.map φ) *ᵥ w)) x = 0 := by
        have htm : (B₁.map φ)ᵀ * B₂.map φ = (B₁ᵀ * B₂).map φ :=
          (Matrix.map_mul (L := B₁ᵀ) (M := B₂) (f := φ)).symm
        rw [Matrix.mulVec_mulVec, htm, hOrth, Matrix.map_zero φ (map_zero φ),
          Matrix.zero_mulVec, Pi.zero_apply]
      rw [Pi.zero_apply, ← horth_x]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, M₁,
        Matrix.submatrix_apply, id_eq]
      have h_eq1 :
          (∑ i : {x : α₁ // x ≠ a₀}, φ (B₁ (eS i).val x) * ∑ j : {x : α₂ // x ≠ b₀},
            φ (B₂ (eS i).val j) * w j) =
          ∑ e : S, φ (B₁ e.val x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e.val j) * w j :=
        Fintype.sum_equiv eS
          (fun i : {x : α₁ // x ≠ a₀} ↦ φ (B₁ (eS i).val x) *
            ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ (eS i).val j) * w j)
          (fun e : S ↦ φ (B₁ e.val x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e.val j) * w j)
          fun _ ↦ rfl
      rw [h_eq1]
      let eFin : S ≃ (Set.toFinite S).toFinset :=
        Equiv.subtypeEquivRight fun _ ↦ (Set.toFinite S).mem_toFinset.symm
      have h_eq2 :
          (∑ e : S, φ (B₁ e.val x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e.val j) * w j) =
          ∑ e ∈ (Set.toFinite S).toFinset,
            φ (B₁ e x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e j) * w j := by
        rw [Fintype.sum_equiv eFin
          (fun e : S ↦ φ (B₁ e.val x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e.val j) * w j)
          (fun e : (Set.toFinite S).toFinset ↦
            φ (B₁ e.val x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e.val j) * w j)
          fun _ ↦ rfl]
        exact Finset.sum_coe_sort (Set.toFinite S).toFinset
          (fun e : β ↦ φ (B₁ e x) * ∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e j) * w j)
      rw [h_eq2]
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      have hbw : (∑ j : {x : α₂ // x ≠ b₀}, φ (B₂ e j) * w j) = 0 :=
        hB₂w_compl e (fun h ↦ he ((Set.toFinite S).mem_toFinset.mpr h))
      rw [hbw, mul_zero]
    have hM₁T_det : (M₁ᵀ.map φ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
      exact Int.cast_ne_zero.mpr hM₁_ne
    have hB₂w_S : (fun i ↦ ((B₂.map φ) *ᵥ w) (eS i).val) = 0 := by
      by_contra hne; exact hM₁T_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hM₁_mul⟩)
    have hB₂w : (B₂.map φ) *ᵥ w = 0 := by
      ext e; by_cases he : e ∈ S
      · simpa [eS.apply_symm_apply] using congrFun hB₂w_S (eS.symm ⟨e, he⟩)
      · exact hB₂w_compl e he
    have hL₂w : ((B₂ᵀ * B₂).map φ) *ᵥ w = 0 := by
      have htm : (B₂ᵀ * B₂).map φ = (B₂.map φ)ᵀ * B₂.map φ :=
        Matrix.map_mul (L := B₂ᵀ) (M := B₂) (f := φ)
      rw [htm, ← Matrix.mulVec_mulVec, hB₂w, Matrix.mulVec_zero]
    have hL₂Q : ((B₂ᵀ * B₂).map φ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hL₂w⟩
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hL₂Q
    have hL₂0 : (B₂ᵀ * B₂).det = 0 := Int.cast_eq_zero.mp hL₂Q
    omega
  have hM₂_sq : M₂.det ^ 2 = (spanningTreeCount (G₂.restrict Sᶜ) : ℤ) := by
    have h2 := det_reduced_incidence_restrict u₂ v₂ b₀ Sᶜ
    dsimp only at h2
    have hsub2 : (B₂.submatrix (Subtype.val : (Sᶜ : Set β) →
      β) id) = Matrix.of fun (e : (Sᶜ : Set β))
        (x : {x : α₂ // x ≠ b₀}) ↦ (if x.val = u₂ e.val then (1 : ℤ) else 0) -
          (if x.val = v₂ e.val then 1 else 0) := rfl
    have hmul : M₂ᵀ * M₂ = (B₂.submatrix (Subtype.val : (Sᶜ : Set β) → β) id)ᵀ *
        (B₂.submatrix (Subtype.val : (Sᶜ : Set β) → β) id) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, M₂, Matrix.submatrix_apply,
        id_eq]
      exact Fintype.sum_equiv eSc
        (fun (k : {x : α₂ // x ≠ b₀}) ↦ B₂ (eSc k).val i * B₂ (eSc k).val j)
        (fun (k : (Sᶜ : Set β)) ↦ B₂ k.val i * B₂ k.val j) fun _ ↦ rfl
    calc M₂.det ^ 2 = M₂ᵀ.det * M₂.det := by rw [sq, Matrix.det_transpose]
      _ = (M₂ᵀ * M₂).det := (Matrix.det_mul _ _).symm
      _ = (spanningTreeCount (G₂.restrict Sᶜ) : ℤ) := by rw [hmul, hsub2]; exact h2
  have htau_pos : 0 < spanningTreeCount (G₂.restrict Sᶜ) := by
    have hsq_pos : (0 : ℤ) < M₂.det ^ 2 := sq_pos_of_ne_zero hM₂_ne
    rw [hM₂_sq] at hsq_pos; exact_mod_cast hsq_pos
  have hConnSc : (G₂.restrict Sᶜ).Connected := by
    by_contra hnc
    rw [spanningTreeCount_def, spanningTreeSets_eq_empty_of_not_connected hnc,
      Set.ncard_empty] at htau_pos
    omega
  refine mem_spanningTreeSets_iff.mpr ⟨by rw [mkGraphOfSym2_edgeSet]; exact Set.subset_univ _,
    hConnSc, Set.toFinite _, Set.toFinite _, ?_⟩
  simpa [G₂, mkGraphOfSym2_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card] using hSc_ncard

/-- **Planar spanning-tree duality**: `S ∈ spanningTreeSets G_B(D)` iff
`Sᶜ ∈ spanningTreeSets G_W(D)`. -/
theorem mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) (S : Set (Fin n)) :
    S ∈ spanningTreeSets (blackTaitMultigraph D hAlt) ↔
      Sᶜ ∈ spanningTreeSets (whiteTaitMultigraph D hAlt) := by
  have hConnB := connected_blackTaitMultigraph D hAlt hn hConn
  have hConnW := connected_whiteTaitMultigraph D hAlt hn hConn
  obtain ⟨b₀, _⟩ := hConnB.nonempty
  obtain ⟨w₀, _⟩ := hConnW.nonempty
  have hCard := card_blackFace_add_card_whiteFace D hAlt hPlan hConn
  have hOrth_full := blackTaitIncidence_transpose_mul_whiteTaitIncidence D hAlt
  have hOrthBW :
      let B₁ : Matrix (Fin n) {x : BlackFace D hAlt // x ≠ b₀} ℤ := Matrix.of fun e x ↦
        (if x.val = blackEnd₀ D hAlt e then (1 : ℤ) else 0) -
          (if x.val = blackEnd₁ D hAlt e then 1 else 0)
      let B₂ : Matrix (Fin n) {x : WhiteFace D hAlt // x ≠ w₀} ℤ := Matrix.of fun e x ↦
        (if x.val = whiteEnd₀ D hAlt e then (1 : ℤ) else 0) -
          (if x.val = whiteEnd₁ D hAlt e then 1 else 0)
      B₁ᵀ * B₂ = 0 := by
    ext x y
    simpa [Matrix.mul_apply, Matrix.transpose_apply, blackTaitIncidence_apply_ends,
      whiteTaitIncidence_apply_ends] using congrFun (congrFun hOrth_full x.val) y.val
  have hOrthWB :
      let B₁ : Matrix (Fin n) {x : WhiteFace D hAlt // x ≠ w₀} ℤ := Matrix.of fun e x ↦
        (if x.val = whiteEnd₀ D hAlt e then (1 : ℤ) else 0) -
          (if x.val = whiteEnd₁ D hAlt e then 1 else 0)
      let B₂ : Matrix (Fin n) {x : BlackFace D hAlt // x ≠ b₀} ℤ := Matrix.of fun e x ↦
        (if x.val = blackEnd₀ D hAlt e then (1 : ℤ) else 0) -
          (if x.val = blackEnd₁ D hAlt e then 1 else 0)
      B₁ᵀ * B₂ = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]; exact hOrthBW
  rw [blackTaitMultigraph_eq_mkEnds D hAlt, whiteTaitMultigraph_eq_mkEnds D hAlt]
  constructor
  · exact orthogonal_dual_spanningTree (blackEnd₀ D hAlt) (blackEnd₁ D hAlt)
      (whiteEnd₀ D hAlt) (whiteEnd₁ D hAlt) b₀ w₀ (by simpa using hCard)
      (by rwa [← whiteTaitMultigraph_eq_mkEnds D hAlt]) hOrthBW
  · intro hSc
    simpa using orthogonal_dual_spanningTree (whiteEnd₀ D hAlt) (whiteEnd₁ D hAlt)
      (blackEnd₀ D hAlt) (blackEnd₁ D hAlt) w₀ b₀ (by simpa [add_comm] using hCard)
      (by rwa [← blackTaitMultigraph_eq_mkEnds D hAlt]) hOrthWB hSc

/-- `τ(G_B(D)) = τ(G_W(D))` for every connected planar alternating diagram `D` with `1 ≤ n`. -/
theorem spanningTreeCount_blackTaitMultigraph_eq_white {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) :
    spanningTreeCount (blackTaitMultigraph D hAlt) =
      spanningTreeCount (whiteTaitMultigraph D hAlt) := by
  rw [spanningTreeCount_def, spanningTreeCount_def]
  have hEq : spanningTreeSets (whiteTaitMultigraph D hAlt) =
      compl '' spanningTreeSets (blackTaitMultigraph D hAlt) := by
    ext T; simp only [Set.mem_image]
    constructor
    · intro hT
      exact ⟨Tᶜ, (mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white D hAlt hPlan hConn hn
        Tᶜ).mpr (by simpa using hT), compl_compl T⟩
    · rintro ⟨S, hS, rfl⟩
      exact (mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white D hAlt hPlan hConn hn S).mp hS
  rw [hEq, Set.ncard_image_of_injective _ compl_injective]

/-- **Bridge--loop duality (black to white)**: crossing `i` is a bridge in `G_B(D)` iff it is a
self-loop in `G_W(D)`. -/
theorem isBridge_blackTaitMultigraph_iff_isLoop_white {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) (i : Fin n) :
    (blackTaitMultigraph D hAlt).IsBridge i ↔ IsLoop (whiteTaitMultigraph D hAlt) i := by
  have hConnB := connected_blackTaitMultigraph D hAlt hn hConn
  have hConnW := connected_whiteTaitMultigraph D hAlt hn hConn
  rw [isBridge_iff_forall_mem_spanningTreeSets hConnB,
    isLoop_iff_forall_notMem_spanningTreeSets hConnW
      (whiteTaitMultigraph_edgeSet D hAlt ▸ Set.mem_univ i)]
  constructor
  · intro h T hT
    exact h Tᶜ ((mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white D hAlt hPlan hConn hn
      Tᶜ).mpr (by simpa using hT))
  · intro h T hT; by_contra hiT
    exact h Tᶜ ((mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white D hAlt hPlan hConn hn
      T).mp hT) hiT

/-- **Bridge--loop duality (white to black)**: crossing `i` is a bridge in `G_W(D)` iff it is a
self-loop in `G_B(D)`. -/
theorem isBridge_whiteTaitMultigraph_iff_isLoop_black {n : ℕ} (D : PDCode n)
    (hAlt : D.IsAlternating) (hPlan : D.IsPlanar) (hConn : D.toPermutationTriple.IsConnected)
    (hn : 1 ≤ n) (i : Fin n) :
    (whiteTaitMultigraph D hAlt).IsBridge i ↔ IsLoop (blackTaitMultigraph D hAlt) i := by
  have hConnB := connected_blackTaitMultigraph D hAlt hn hConn
  have hConnW := connected_whiteTaitMultigraph D hAlt hn hConn
  rw [isBridge_iff_forall_mem_spanningTreeSets hConnW,
    isLoop_iff_forall_notMem_spanningTreeSets hConnB
      (blackTaitMultigraph_edgeSet D hAlt ▸ Set.mem_univ i)]
  constructor
  · intro h T hT
    exact h Tᶜ ((mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white D hAlt hPlan hConn hn
      T).mp hT)
  · intro h T hT; by_contra hiT
    exact h Tᶜ ((mem_spanningTreeSets_blackTaitMultigraph_iff_compl_white D hAlt hPlan hConn hn
      Tᶜ).mpr (by simpa using hT)) hiT

end IncidenceAndDuality

end KnotTheory.AlternatingKauffmanAlex
