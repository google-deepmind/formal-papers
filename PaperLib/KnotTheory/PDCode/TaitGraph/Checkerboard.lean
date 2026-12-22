/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.KnotTheory.PDCode.Region.Basic

/-!
# Alternating Checkerboard Coloring and Consolidated Tait Graphs

This module constructs the alternating checkerboard coloring (`KnotTheory.TaitGraph.faceIsOver`),
black and white face vertex types (`KnotTheory.TaitGraph.BlackFace`,
`KnotTheory.TaitGraph.WhiteFace`), diagram non-splitness
(`KnotTheory.TaitGraph.IsNonSplitDiagram`), crossing incidence pairs
(`KnotTheory.TaitGraph.blackCrossingFaces`, `KnotTheory.TaitGraph.whiteCrossingFaces`), and simple
consolidated Tait graphs (`KnotTheory.TaitGraph.blackTaitGraph`,
`KnotTheory.TaitGraph.whiteTaitGraph`) for alternating planar diagram codes (`TauCeti.PDCode`),
together with symmetry transport and graph isomorphisms under `mirror`, `relabel`, and
`rotateCrossing`, all proved under standard Lean axioms.

## Main declarations

* `KnotTheory.TaitGraph.mirrorFaceEquiv`, `KnotTheory.TaitGraph.faceIsOver`.
* `KnotTheory.TaitGraph.BlackFace`, `KnotTheory.TaitGraph.WhiteFace`.
* `KnotTheory.TaitGraph.IsNonSplitDiagram`,
  `KnotTheory.TaitGraph.IsNonSplitDiagram.of_componentCount_le_one`,
  `KnotTheory.TaitGraph.isNonSplitDiagram_mirror_iff`,
  `KnotTheory.TaitGraph.isNonSplitDiagram_relabel_iff`,
  `KnotTheory.TaitGraph.isNonSplitDiagram_rotateCrossing_iff`.
* `KnotTheory.TaitGraph.blackCrossingFaces`, `KnotTheory.TaitGraph.whiteCrossingFaces`,
  `KnotTheory.TaitGraph.isNugatoryCrossing_iff_isDiag_crossingFaces`.
* `KnotTheory.TaitGraph.blackTaitGraph`, `KnotTheory.TaitGraph.whiteTaitGraph`.
* `KnotTheory.TaitGraph.mirrorBlackTaitGraphIso`, `KnotTheory.TaitGraph.mirrorWhiteTaitGraphIso`,
  `KnotTheory.TaitGraph.relabelBlackTaitGraphIso`, `KnotTheory.TaitGraph.relabelWhiteTaitGraphIso`,
  `KnotTheory.TaitGraph.rotateCrossingBlackTaitGraphIso`,
  `KnotTheory.TaitGraph.rotateCrossingWhiteTaitGraphIso`.

## References

* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory.TaitGraph

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

private lemma exists_crossing_map_iff {V₁ V₂ : Type*} (e : V₁ ≃ V₂) {n m : ℕ}
    (f₁ : Fin n → Sym2 V₁) (f₂ : Fin m → Sym2 V₂) (cross : Fin n ≃ Fin m)
    (hf : ∀ i, Sym2.map e (f₁ i) = f₂ (cross i)) (u v : V₁) :
    (∃ j : Fin m, f₂ j = s(e u, e v)) ↔ (∃ i : Fin n, f₁ i = s(u, v)) := by
  refine (Equiv.exists_congr cross fun i ↦ ?_).symm
  rw [← hf i, ← Sym2.map_mk]
  exact ((Sym2.map.injective e.injective).eq_iff).symm

section MirrorFaceEquiv

variable {n : ℕ}

/-- Canonical face bijection between `D` and its mirror image `D.mirror`. -/
noncomputable def mirrorFaceEquiv (D : PDCode n) : D.Face ≃ D.mirror.Face :=
  faceEquivOfConj D D.mirror (Equiv.refl _) (by ext x; simp [facePerm_mirror])

@[simp]
theorem mirrorFaceEquiv_face (D : PDCode n) (h : Fin (4 * n)) :
    mirrorFaceEquiv D (D.face h) = D.mirror.face h :=
  faceEquivOfConj_face _ _ _ _ h

@[simp]
theorem mirrorFaceEquiv_symm_face (D : PDCode n) (h : Fin (4 * n)) :
    (mirrorFaceEquiv D).symm (D.mirror.face h) = D.face h :=
  faceEquivOfConj_symm_face _ _ _ _ h

end MirrorFaceEquiv

section NonSplit

variable {n m : ℕ}

/-- A planar diagram code `D` is **non-split** when the sum of the number of connected components
of its crossing $4$-valent graph (`MonodromyOrbit`) and its crossing-free circle count is at most
`1`. -/
def IsNonSplitDiagram (D : PDCode n) : Prop :=
  Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1

/-- Definitional unfolding of `KnotTheory.TaitGraph.IsNonSplitDiagram`. -/
theorem isNonSplitDiagram_def (D : PDCode n) :
    IsNonSplitDiagram D =
      (Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1) := by
  rfl

@[simp, grind =]
theorem isNonSplitDiagram_iff {D : PDCode n} :
    IsNonSplitDiagram D ↔
      Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 := by
  rfl

/-- Every diagram with at most one link component (`D.componentCount ≤ 1`, in particular every
knot diagram and the empty diagram) is non-split. -/
theorem IsNonSplitDiagram.of_componentCount_le_one {D : PDCode n}
    (hc : D.componentCount ≤ 1) : IsNonSplitDiagram D := by
  rw [isNonSplitDiagram_iff]
  have hmono := card_monodromyOrbit_le_crossingComponentCount D
  rw [componentCount_eq] at hc
  omega

/-- Any non-split diagram has at most one crossing-graph component. -/
theorem IsNonSplitDiagram.card_monodromyOrbit_le_one {D : PDCode n}
    (h : IsNonSplitDiagram D) :
    Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 := by
  rw [isNonSplitDiagram_iff] at h
  omega

/-- Any non-split diagram with at least one crossing has zero crossing-free circle components. -/
theorem IsNonSplitDiagram.crossinglessComponentCount_eq_zero {D : PDCode n}
    (h : IsNonSplitDiagram D) (hn : n ≠ 0) :
    D.crossinglessComponentCount = 0 := by
  rw [isNonSplitDiagram_iff] at h
  have : Nonempty D.toPermutationTriple.MonodromyOrbit := ⟨Quotient.mk'' ⟨0, by omega⟩⟩
  have hpos : 0 < Nat.card D.toPermutationTriple.MonodromyOrbit := Nat.card_pos
  omega

/-- Mirror reflection preserves and reflects non-splitness. -/
theorem isNonSplitDiagram_mirror_iff (D : PDCode n) :
    IsNonSplitDiagram D.mirror ↔ IsNonSplitDiagram D := by
  rw [isNonSplitDiagram_iff, isNonSplitDiagram_iff, D.toPermutationTriple_mirror,
    D.mirror_crossinglessComponentCount]

/-- Relabelling half-edges and crossings preserves and reflects non-splitness. -/
theorem isNonSplitDiagram_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) :
    IsNonSplitDiagram (D.relabel half cross) ↔ IsNonSplitDiagram D := by
  have hnm : n = m := by simpa using Fintype.card_congr cross
  subst hnm
  have htr : PermutationTriple.transport half D.toPermutationTriple =
      half • D.toPermutationTriple := by ext <;> simp
  rw [isNonSplitDiagram_iff, isNonSplitDiagram_iff, D.toPermutationTriple_relabel half cross, htr,
    PermutationTriple.card_monodromyOrbit_smul, D.relabel_crossinglessComponentCount half cross]

/-- Rotating the starting slot at a crossing preserves and reflects non-splitness. -/
theorem isNonSplitDiagram_rotateCrossing_iff (D : PDCode n) (j : Fin n) :
    IsNonSplitDiagram (D.rotateCrossing j) ↔ IsNonSplitDiagram D := by
  rw [isNonSplitDiagram_iff, isNonSplitDiagram_iff, D.toPermutationTriple_rotateCrossing j,
    D.rotateCrossing_crossinglessComponentCount j]

end NonSplit

section Checkerboard

variable {n m : ℕ}

/-- On an alternating PD-code `D`, `faceIsOver D hAlt` assigns `true` (black) to faces whose
incident corners are over-strand corners and `false` (white) to faces whose corners are
under-strand corners. -/
noncomputable def faceIsOver (D : PDCode n) (hAlt : D.IsAlternating) : D.Face → Bool :=
  D.faceLift D.halfEdgeIsOver fun _ _ hxy ↦
    hxy.apply_eq_of_apply_eq hAlt.halfEdgeIsOver_facePerm

/-- Definitional unfolding of `KnotTheory.TaitGraph.faceIsOver`. -/
theorem faceIsOver_def (D : PDCode n) (hAlt : D.IsAlternating) :
    faceIsOver D hAlt = D.faceLift D.halfEdgeIsOver fun _ _ hxy ↦
      hxy.apply_eq_of_apply_eq hAlt.halfEdgeIsOver_facePerm := by rfl

@[simp]
theorem faceIsOver_face (D : PDCode n) (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    faceIsOver D hAlt (D.face h) = D.halfEdgeIsOver h :=
  D.faceLift_face _ _ h

/-- Evaluating `faceIsOver` on the face incident to slot `s` of crossing `i` recovers `isOver`. -/
theorem faceIsOver_crossing (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) (s : Fin 4) :
    faceIsOver D hAlt (D.face (D.crossing i s)) = D.isOver i s := by
  rw [faceIsOver_face, halfEdgeIsOver_crossing]

/-- Adjacent faces across any diagram arc receive opposite checkerboard colors. -/
theorem faceIsOver_face_edgePair (D : PDCode n) (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    faceIsOver D hAlt (D.face (D.edgePair.val h)) = !faceIsOver D hAlt (D.face h) := by
  rw [faceIsOver_face, faceIsOver_face, isAlternating_iff.mp hAlt h]

/-- Mirroring reverses the checkerboard color of every face. -/
@[simp]
theorem faceIsOver_mirror (D : PDCode n) (hAlt : D.IsAlternating) (f : D.Face) :
    faceIsOver D.mirror ((isAlternating_mirror_iff D).mpr hAlt) (mirrorFaceEquiv D f) =
      !faceIsOver D hAlt f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f
  simp

/-- Relabelling half-edges and crossings preserves face checkerboard colors. -/
@[simp]
theorem faceIsOver_relabel (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (f : D.Face) :
    faceIsOver (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)
        (D.relabelFaceEquiv half cross f) =
      faceIsOver D hAlt f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f
  simp

/-- Rotating the starting slot of a crossing preserves face checkerboard colors. -/
@[simp]
theorem faceIsOver_rotateCrossing (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (f : D.Face) :
    faceIsOver (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt)
        (D.rotateCrossingFaceEquiv j f) =
      faceIsOver D hAlt f := by
  obtain ⟨h, rfl⟩ := D.face_surjective f
  simp

/-- The black (over-corner) faces of an alternating PD-code `D`. -/
abbrev BlackFace (D : PDCode n) (hAlt : D.IsAlternating) : Type :=
  {f : D.Face // faceIsOver D hAlt f = true}

/-- Definitional unfolding of `KnotTheory.TaitGraph.BlackFace`. -/
theorem blackFace_def (D : PDCode n) (hAlt : D.IsAlternating) :
    BlackFace D hAlt = {f : D.Face // faceIsOver D hAlt f = true} := rfl

/-- The white (under-corner) faces of an alternating PD-code `D`. -/
abbrev WhiteFace (D : PDCode n) (hAlt : D.IsAlternating) : Type :=
  {f : D.Face // faceIsOver D hAlt f = false}

/-- Definitional unfolding of `KnotTheory.TaitGraph.WhiteFace`. -/
theorem whiteFace_def (D : PDCode n) (hAlt : D.IsAlternating) :
    WhiteFace D hAlt = {f : D.Face // faceIsOver D hAlt f = false} := rfl

/-- The unordered pair of black faces meeting at crossing `i` (from its two over-slots). -/
noncomputable def blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    Sym2 (BlackFace D hAlt) :=
  s(⟨D.face (D.crossing i (if D.overPair i then 1 else 0)),
      by cases ho : D.overPair i <;> simp [ho]⟩,
    ⟨D.face (D.crossing i (if D.overPair i then 3 else 2)),
      by cases ho : D.overPair i <;> simp [ho]⟩)

/-- Definitional unfolding of `KnotTheory.TaitGraph.blackCrossingFaces`. -/
theorem blackCrossingFaces_def (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    blackCrossingFaces D hAlt i =
      s(⟨D.face (D.crossing i (if D.overPair i then 1 else 0)),
          by cases ho : D.overPair i <;> simp [ho]⟩,
        ⟨D.face (D.crossing i (if D.overPair i then 3 else 2)),
          by cases ho : D.overPair i <;> simp [ho]⟩) := by
  rfl

/-- The unordered pair of white faces meeting at crossing `i` (from its two under-slots). -/
noncomputable def whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    Sym2 (WhiteFace D hAlt) :=
  s(⟨D.face (D.crossing i (if D.overPair i then 0 else 1)),
      by cases ho : D.overPair i <;> simp [ho]⟩,
    ⟨D.face (D.crossing i (if D.overPair i then 2 else 3)),
      by cases ho : D.overPair i <;> simp [ho]⟩)

/-- Definitional unfolding of `KnotTheory.TaitGraph.whiteCrossingFaces`. -/
theorem whiteCrossingFaces_def (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    whiteCrossingFaces D hAlt i =
      s(⟨D.face (D.crossing i (if D.overPair i then 0 else 1)),
          by cases ho : D.overPair i <;> simp [ho]⟩,
        ⟨D.face (D.crossing i (if D.overPair i then 2 else 3)),
          by cases ho : D.overPair i <;> simp [ho]⟩) := by
  rfl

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

/-- On a reduced alternating PD-code, no black crossing-face pair is diagonal. -/
theorem IsReduced.not_isDiag_blackCrossingFaces {D : PDCode n} (hRed : D.IsReduced)
    (hAlt : D.IsAlternating) (i : Fin n) :
    ¬ (blackCrossingFaces D hAlt i).IsDiag := fun h ↦
  isReduced_iff.mp hRed i ((isNugatoryCrossing_iff_isDiag_crossingFaces D hAlt i).mpr (.inl h))

/-- On a reduced alternating PD-code, no white crossing-face pair is diagonal. -/
theorem IsReduced.not_isDiag_whiteCrossingFaces {D : PDCode n} (hRed : D.IsReduced)
    (hAlt : D.IsAlternating) (i : Fin n) :
    ¬ (whiteCrossingFaces D hAlt i).IsDiag := fun h ↦
  isReduced_iff.mp hRed i ((isNugatoryCrossing_iff_isDiag_crossingFaces D hAlt i).mpr (.inr h))

/-- The consolidated simple **black Tait graph** $G_B^*(D)$ on `BlackFace D hAlt`. -/
noncomputable def blackTaitGraph (D : PDCode n) (hAlt : D.IsAlternating) :
    SimpleGraph (BlackFace D hAlt) where
  Adj u v := u ≠ v ∧ ∃ i : Fin n, blackCrossingFaces D hAlt i = s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `KnotTheory.TaitGraph.blackTaitGraph`. -/
theorem blackTaitGraph_def (D : PDCode n) (hAlt : D.IsAlternating) :
    blackTaitGraph D hAlt =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin n, blackCrossingFaces D hAlt i = s(u, v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem blackTaitGraph_adj (D : PDCode n) (hAlt : D.IsAlternating) (u v : BlackFace D hAlt) :
    (blackTaitGraph D hAlt).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin n, blackCrossingFaces D hAlt i = s(u, v) := by rfl

/-- Classical decidability of adjacency in `KnotTheory.TaitGraph.blackTaitGraph`. -/
noncomputable instance instDecidableRelBlackTaitGraphAdj (D : PDCode n) (hAlt : D.IsAlternating) :
    DecidableRel (blackTaitGraph D hAlt).Adj := fun _ _ ↦
  Classical.propDecidable _

/-- The consolidated simple **white Tait graph** $G_W^*(D)$ on `WhiteFace D hAlt`. -/
noncomputable def whiteTaitGraph (D : PDCode n) (hAlt : D.IsAlternating) :
    SimpleGraph (WhiteFace D hAlt) where
  Adj u v := u ≠ v ∧ ∃ i : Fin n, whiteCrossingFaces D hAlt i = s(u, v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `KnotTheory.TaitGraph.whiteTaitGraph`. -/
theorem whiteTaitGraph_def (D : PDCode n) (hAlt : D.IsAlternating) :
    whiteTaitGraph D hAlt =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin n, whiteCrossingFaces D hAlt i = s(u, v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem whiteTaitGraph_adj (D : PDCode n) (hAlt : D.IsAlternating) (u v : WhiteFace D hAlt) :
    (whiteTaitGraph D hAlt).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin n, whiteCrossingFaces D hAlt i = s(u, v) := by rfl

/-- Classical decidability of adjacency in `KnotTheory.TaitGraph.whiteTaitGraph`. -/
noncomputable instance instDecidableRelWhiteTaitGraphAdj (D : PDCode n) (hAlt : D.IsAlternating) :
    DecidableRel (whiteTaitGraph D hAlt).Adj := fun _ _ ↦
  Classical.propDecidable _

end Checkerboard

section GraphTransport

variable {n m : ℕ}

/-- Transport `BlackFace` along a propositional equality `h : D₁ = D₂`. -/
@[expose]
def blackFaceCast {D₁ D₂ : PDCode n} (h : D₁ = D₂) (hAlt₁ : D₁.IsAlternating)
    (hAlt₂ : D₂.IsAlternating) : BlackFace D₁ hAlt₁ ≃ BlackFace D₂ hAlt₂ :=
  Equiv.cast (by cases h; rfl)

@[simp]
theorem blackFaceCast_rfl {D : PDCode n} (hAlt₁ hAlt₂ : D.IsAlternating) :
    blackFaceCast (rfl : D = D) hAlt₁ hAlt₂ = Equiv.refl _ := rfl

/-- Transport `WhiteFace` along a propositional equality `h : D₁ = D₂`. -/
@[expose]
def whiteFaceCast {D₁ D₂ : PDCode n} (h : D₁ = D₂) (hAlt₁ : D₁.IsAlternating)
    (hAlt₂ : D₂.IsAlternating) : WhiteFace D₁ hAlt₁ ≃ WhiteFace D₂ hAlt₂ :=
  Equiv.cast (by cases h; rfl)

@[simp]
theorem whiteFaceCast_rfl {D : PDCode n} (hAlt₁ hAlt₂ : D.IsAlternating) :
    whiteFaceCast (rfl : D = D) hAlt₁ hAlt₂ = Equiv.refl _ := rfl

/-- Transport `blackTaitGraph` along a propositional equality `h : D₁ = D₂`. -/
noncomputable def blackTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    blackTaitGraph D₁ hAlt₁ ≃g blackTaitGraph D₂ hAlt₂ where
  toEquiv := blackFaceCast h hAlt₁ hAlt₂
  map_rel_iff' := by cases h; intro u v; rfl

/-- Transport `whiteTaitGraph` along a propositional equality `h : D₁ = D₂`. -/
noncomputable def whiteTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    whiteTaitGraph D₁ hAlt₁ ≃g whiteTaitGraph D₂ hAlt₂ where
  toEquiv := whiteFaceCast h hAlt₁ hAlt₂
  map_rel_iff' := by cases h; intro u v; rfl

/-- Underlying function of `KnotTheory.TaitGraph.blackTaitGraphIsoOfEq`. -/
theorem coe_blackTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    (blackTaitGraphIsoOfEq h hAlt₁ hAlt₂ : BlackFace D₁ hAlt₁ → BlackFace D₂ hAlt₂) =
      blackFaceCast h hAlt₁ hAlt₂ := by rfl

/-- Underlying function of `KnotTheory.TaitGraph.whiteTaitGraphIsoOfEq`. -/
theorem coe_whiteTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    (whiteTaitGraphIsoOfEq h hAlt₁ hAlt₂ : WhiteFace D₁ hAlt₁ → WhiteFace D₂ hAlt₂) =
      whiteFaceCast h hAlt₁ hAlt₂ := by rfl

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

@[simp]
theorem mirrorBlackToWhiteEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (u : BlackFace D hAlt) :
    (mirrorBlackToWhiteEquiv D hAlt u).val = mirrorFaceEquiv D u.val := by rfl

@[simp]
theorem mirrorWhiteToBlackEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (u : WhiteFace D hAlt) :
    (mirrorWhiteToBlackEquiv D hAlt u).val = mirrorFaceEquiv D u.val := by rfl

@[simp]
theorem mirrorBlackToWhiteEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    Sym2.map (mirrorBlackToWhiteEquiv D hAlt) (blackCrossingFaces D hAlt i) =
      whiteCrossingFaces D.mirror ((isAlternating_mirror_iff D).mpr hAlt) i := by
  simp only [blackCrossingFaces_def, whiteCrossingFaces_def, Sym2.map_mk,
    mirror_overPair, crossing_mirror]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))

@[simp]
theorem mirrorWhiteToBlackEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    Sym2.map (mirrorWhiteToBlackEquiv D hAlt) (whiteCrossingFaces D hAlt i) =
      blackCrossingFaces D.mirror ((isAlternating_mirror_iff D).mpr hAlt) i := by
  simp only [whiteCrossingFaces_def, blackCrossingFaces_def, Sym2.map_mk,
    mirror_overPair, crossing_mirror]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- Mirroring induces `blackTaitGraph D hAlt ≃g whiteTaitGraph D.mirror _`. -/
noncomputable def mirrorBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    blackTaitGraph D hAlt ≃g whiteTaitGraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt) where
  toEquiv := mirrorBlackToWhiteEquiv D hAlt
  map_rel_iff' {u v} := by
    simp only [whiteTaitGraph_adj, blackTaitGraph_adj,
      (mirrorBlackToWhiteEquiv D hAlt).injective.ne_iff]
    exact and_congr_right fun _ ↦
      exists_crossing_map_iff (mirrorBlackToWhiteEquiv D hAlt) (blackCrossingFaces D hAlt)
        (whiteCrossingFaces D.mirror _) (Equiv.refl _)
        (mirrorBlackToWhiteEquiv_blackCrossingFaces D hAlt) u v

/-- Mirroring induces `whiteTaitGraph D hAlt ≃g blackTaitGraph D.mirror _`. -/
noncomputable def mirrorWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    whiteTaitGraph D hAlt ≃g blackTaitGraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt) where
  toEquiv := mirrorWhiteToBlackEquiv D hAlt
  map_rel_iff' {u v} := by
    simp only [blackTaitGraph_adj, whiteTaitGraph_adj,
      (mirrorWhiteToBlackEquiv D hAlt).injective.ne_iff]
    exact and_congr_right fun _ ↦
      exists_crossing_map_iff (mirrorWhiteToBlackEquiv D hAlt) (whiteCrossingFaces D hAlt)
        (blackCrossingFaces D.mirror _) (Equiv.refl _)
        (mirrorWhiteToBlackEquiv_whiteCrossingFaces D hAlt) u v

/-- Relabelling maps black faces of `D` bijectively to black faces of `D.relabel half cross`. -/
noncomputable def relabelBlackFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    BlackFace D hAlt ≃
      BlackFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt) where
  toFun u := ⟨D.relabelFaceEquiv half cross u.val, by rw [faceIsOver_relabel D hAlt, u.property]⟩
  invFun v := ⟨(D.relabelFaceEquiv half cross).symm v.val, by
    have hv := faceIsOver_relabel D hAlt half cross ((D.relabelFaceEquiv half cross).symm v.val)
    rw [(D.relabelFaceEquiv half cross).apply_symm_apply, v.property] at hv
    exact hv.symm⟩
  left_inv u := Subtype.ext ((D.relabelFaceEquiv half cross).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.relabelFaceEquiv half cross).apply_symm_apply v.val)

/-- Relabelling maps white faces of `D` bijectively to white faces of `D.relabel half cross`. -/
noncomputable def relabelWhiteFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    WhiteFace D hAlt ≃
      WhiteFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt) where
  toFun u := ⟨D.relabelFaceEquiv half cross u.val, by rw [faceIsOver_relabel D hAlt, u.property]⟩
  invFun v := ⟨(D.relabelFaceEquiv half cross).symm v.val, by
    have hv := faceIsOver_relabel D hAlt half cross ((D.relabelFaceEquiv half cross).symm v.val)
    rw [(D.relabelFaceEquiv half cross).apply_symm_apply, v.property] at hv
    exact hv.symm⟩
  left_inv u := Subtype.ext ((D.relabelFaceEquiv half cross).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.relabelFaceEquiv half cross).apply_symm_apply v.val)

@[simp]
theorem relabelBlackFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (u : BlackFace D hAlt) :
    (relabelBlackFaceEquiv D hAlt half cross u).val = D.relabelFaceEquiv half cross u.val := by rfl

@[simp]
theorem relabelWhiteFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (u : WhiteFace D hAlt) :
    (relabelWhiteFaceEquiv D hAlt half cross u).val = D.relabelFaceEquiv half cross u.val := by rfl

@[simp]
theorem relabelBlackFaceEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (i : Fin n) :
    Sym2.map (relabelBlackFaceEquiv D hAlt half cross) (blackCrossingFaces D hAlt i) =
      blackCrossingFaces (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) (cross i) := by
  simp only [blackCrossingFaces_def, Sym2.map_mk, relabel_overPair, Equiv.symm_apply_apply,
    crossing_relabel]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))

@[simp]
theorem relabelWhiteFaceEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (i : Fin n) :
    Sym2.map (relabelWhiteFaceEquiv D hAlt half cross) (whiteCrossingFaces D hAlt i) =
      whiteCrossingFaces (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) (cross i) := by
  simp only [whiteCrossingFaces_def, Sym2.map_mk, relabel_overPair, Equiv.symm_apply_apply,
    crossing_relabel]
  rcases Bool.dichotomy (D.overPair i) with h | h <;>
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- Relabelling induces `blackTaitGraph D hAlt ≃g blackTaitGraph (D.relabel half cross) _`. -/
noncomputable def relabelBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    blackTaitGraph D hAlt ≃g
      blackTaitGraph (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)
    where
  toEquiv := relabelBlackFaceEquiv D hAlt half cross
  map_rel_iff' {u v} := by
    simp only [blackTaitGraph_adj, (relabelBlackFaceEquiv D hAlt half cross).injective.ne_iff]
    exact and_congr_right fun _ ↦
      exists_crossing_map_iff (relabelBlackFaceEquiv D hAlt half cross)
        (blackCrossingFaces D hAlt) (blackCrossingFaces (D.relabel half cross) _) cross
        (relabelBlackFaceEquiv_blackCrossingFaces D hAlt half cross) u v

/-- Relabelling induces `whiteTaitGraph D hAlt ≃g whiteTaitGraph (D.relabel half cross) _`. -/
noncomputable def relabelWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    whiteTaitGraph D hAlt ≃g
      whiteTaitGraph (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)
    where
  toEquiv := relabelWhiteFaceEquiv D hAlt half cross
  map_rel_iff' {u v} := by
    simp only [whiteTaitGraph_adj, (relabelWhiteFaceEquiv D hAlt half cross).injective.ne_iff]
    exact and_congr_right fun _ ↦
      exists_crossing_map_iff (relabelWhiteFaceEquiv D hAlt half cross)
        (whiteCrossingFaces D hAlt) (whiteCrossingFaces (D.relabel half cross) _) cross
        (relabelWhiteFaceEquiv_whiteCrossingFaces D hAlt half cross) u v

/-- Rotating crossing `j` maps black faces of `D` bijectively to black faces of
`D.rotateCrossing j`. -/
noncomputable def rotateCrossingBlackFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    BlackFace D hAlt ≃
      BlackFace (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt) where
  toFun u := ⟨D.rotateCrossingFaceEquiv j u.val, by rw [faceIsOver_rotateCrossing D hAlt,
      u.property]⟩
  invFun v := ⟨(D.rotateCrossingFaceEquiv j).symm v.val, by
    have hv := faceIsOver_rotateCrossing D hAlt j ((D.rotateCrossingFaceEquiv j).symm v.val)
    rw [(D.rotateCrossingFaceEquiv j).apply_symm_apply, v.property] at hv
    exact hv.symm⟩
  left_inv u := Subtype.ext ((D.rotateCrossingFaceEquiv j).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.rotateCrossingFaceEquiv j).apply_symm_apply v.val)

/-- Rotating crossing `j` maps white faces of `D` bijectively to white faces of
`D.rotateCrossing j`. -/
noncomputable def rotateCrossingWhiteFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    WhiteFace D hAlt ≃
      WhiteFace (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt) where
  toFun u := ⟨D.rotateCrossingFaceEquiv j u.val, by rw [faceIsOver_rotateCrossing D hAlt,
      u.property]⟩
  invFun v := ⟨(D.rotateCrossingFaceEquiv j).symm v.val, by
    have hv := faceIsOver_rotateCrossing D hAlt j ((D.rotateCrossingFaceEquiv j).symm v.val)
    rw [(D.rotateCrossingFaceEquiv j).apply_symm_apply, v.property] at hv
    exact hv.symm⟩
  left_inv u := Subtype.ext ((D.rotateCrossingFaceEquiv j).symm_apply_apply u.val)
  right_inv v := Subtype.ext ((D.rotateCrossingFaceEquiv j).apply_symm_apply v.val)

@[simp]
theorem rotateCrossingBlackFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (u : BlackFace D hAlt) :
    (rotateCrossingBlackFaceEquiv D hAlt j u).val = D.rotateCrossingFaceEquiv j u.val := by rfl

@[simp]
theorem rotateCrossingWhiteFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (u : WhiteFace D hAlt) :
    (rotateCrossingWhiteFaceEquiv D hAlt j u).val = D.rotateCrossingFaceEquiv j u.val := by rfl

@[simp]
theorem rotateCrossingBlackFaceEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (j i : Fin n) :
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
        (Subtype.ext (by simp [Fin.reduceAdd])) (Subtype.ext (by simp [Fin.reduceAdd]))
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_true, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))
  · rcases Bool.dichotomy (D.overPair i) with ho | ho <;>
      · simp only [ho, rotateCrossing_overPair_of_ne D j hij, ↓reduceIte, crossing_apply,
          rotateCrossing_crossing_of_ne D j hij]
        exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))

@[simp]
theorem rotateCrossingWhiteFaceEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (j i : Fin n) :
    Sym2.map (rotateCrossingWhiteFaceEquiv D hAlt j) (whiteCrossingFaces D hAlt i) =
      whiteCrossingFaces (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) i := by
  simp only [whiteCrossingFaces_def, Sym2.map_mk]
  by_cases hij : i = j
  · subst hij
    rcases Bool.dichotomy (D.overPair i) with ho | ho
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_false, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))
    · simp only [ho, rotateCrossing_overPair_self, Bool.not_true, ↓reduceIte,
        crossing_apply, rotateCrossing_crossing_self]
      rw [Sym2.eq_swap]
      exact congrArg₂ (fun a b ↦ s(a, b))
        (Subtype.ext (by simp [Fin.reduceAdd])) (Subtype.ext (by simp [Fin.reduceAdd]))
  · rcases Bool.dichotomy (D.overPair i) with ho | ho <;>
      · simp only [ho, rotateCrossing_overPair_of_ne D j hij, ↓reduceIte, crossing_apply,
          rotateCrossing_crossing_of_ne D j hij]
        exact congrArg₂ (fun a b ↦ s(a, b)) (Subtype.ext (by simp)) (Subtype.ext (by simp))

/-- Rotating crossing `j` induces
`blackTaitGraph D hAlt ≃g blackTaitGraph (D.rotateCrossing j) _`. -/
noncomputable def rotateCrossingBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    blackTaitGraph D hAlt ≃g
      blackTaitGraph (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt) where
  toEquiv := rotateCrossingBlackFaceEquiv D hAlt j
  map_rel_iff' {u v} := by
    simp only [blackTaitGraph_adj, (rotateCrossingBlackFaceEquiv D hAlt j).injective.ne_iff]
    exact and_congr_right fun _ ↦
      exists_crossing_map_iff (rotateCrossingBlackFaceEquiv D hAlt j) (blackCrossingFaces D hAlt)
        (blackCrossingFaces (D.rotateCrossing j) _) (Equiv.refl _)
        (rotateCrossingBlackFaceEquiv_blackCrossingFaces D hAlt j) u v

/-- Rotating crossing `j` induces
`whiteTaitGraph D hAlt ≃g whiteTaitGraph (D.rotateCrossing j) _`. -/
noncomputable def rotateCrossingWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    whiteTaitGraph D hAlt ≃g
      whiteTaitGraph (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt) where
  toEquiv := rotateCrossingWhiteFaceEquiv D hAlt j
  map_rel_iff' {u v} := by
    simp only [whiteTaitGraph_adj, (rotateCrossingWhiteFaceEquiv D hAlt j).injective.ne_iff]
    exact and_congr_right fun _ ↦
      exists_crossing_map_iff (rotateCrossingWhiteFaceEquiv D hAlt j) (whiteCrossingFaces D hAlt)
        (whiteCrossingFaces (D.rotateCrossing j) _) (Equiv.refl _)
        (rotateCrossingWhiteFaceEquiv_whiteCrossingFaces D hAlt j) u v

/-- Underlying function of `KnotTheory.TaitGraph.mirrorBlackTaitGraphIso`. -/
theorem coe_mirrorBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    (mirrorBlackTaitGraphIso D hAlt :
      BlackFace D hAlt → WhiteFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt)) =
      mirrorBlackToWhiteEquiv D hAlt := by rfl

/-- Underlying function of `KnotTheory.TaitGraph.mirrorWhiteTaitGraphIso`. -/
theorem coe_mirrorWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    (mirrorWhiteTaitGraphIso D hAlt :
      WhiteFace D hAlt → BlackFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt)) =
      mirrorWhiteToBlackEquiv D hAlt := by rfl

/-- Underlying function of `KnotTheory.TaitGraph.relabelBlackTaitGraphIso`. -/
theorem coe_relabelBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (relabelBlackTaitGraphIso D hAlt half cross :
      BlackFace D hAlt →
        BlackFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)) =
      relabelBlackFaceEquiv D hAlt half cross := by rfl

/-- Underlying function of `KnotTheory.TaitGraph.relabelWhiteTaitGraphIso`. -/
theorem coe_relabelWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (relabelWhiteTaitGraphIso D hAlt half cross :
      WhiteFace D hAlt →
        WhiteFace (D.relabel half cross) ((isAlternating_relabel_iff D half cross).mpr hAlt)) =
      relabelWhiteFaceEquiv D hAlt half cross := by rfl

/-- Underlying function of `KnotTheory.TaitGraph.rotateCrossingBlackTaitGraphIso`. -/
theorem coe_rotateCrossingBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n) :
    (rotateCrossingBlackTaitGraphIso D hAlt j :
      BlackFace D hAlt →
        BlackFace (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) =
      rotateCrossingBlackFaceEquiv D hAlt j := by rfl

/-- Underlying function of `KnotTheory.TaitGraph.rotateCrossingWhiteTaitGraphIso`. -/
theorem coe_rotateCrossingWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n) :
    (rotateCrossingWhiteTaitGraphIso D hAlt j :
      WhiteFace D hAlt →
        WhiteFace (D.rotateCrossing j) ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) =
      rotateCrossingWhiteFaceEquiv D hAlt j := by rfl

end GraphTransport

end KnotTheory.TaitGraph

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.PDCode

section CompatShims

variable {n m : ℕ}

/-- Compatibility alias for `KnotTheory.TaitGraph.mirrorFaceEquiv`. -/
noncomputable abbrev mirrorFaceEquiv (D : PDCode n) : D.Face ≃ D.mirror.Face :=
  KnotTheory.TaitGraph.mirrorFaceEquiv D

theorem mirrorFaceEquiv_face (D : PDCode n) (h : Fin (4 * n)) :
    D.mirrorFaceEquiv (D.face h) = D.mirror.face h :=
  KnotTheory.TaitGraph.mirrorFaceEquiv_face D h

theorem mirrorFaceEquiv_symm_face (D : PDCode n) (h : Fin (4 * n)) :
    D.mirrorFaceEquiv.symm (D.mirror.face h) = D.face h :=
  KnotTheory.TaitGraph.mirrorFaceEquiv_symm_face D h

/-- Compatibility alias for `KnotTheory.TaitGraph.IsNonSplitDiagram`. -/
abbrev IsNonSplitDiagram (D : PDCode n) : Prop :=
  KnotTheory.TaitGraph.IsNonSplitDiagram D

theorem isNonSplitDiagram_def (D : PDCode n) :
    D.IsNonSplitDiagram =
      (Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1) :=
  KnotTheory.TaitGraph.isNonSplitDiagram_def D

theorem isNonSplitDiagram_iff {D : PDCode n} :
    D.IsNonSplitDiagram ↔
      Nat.card D.toPermutationTriple.MonodromyOrbit + D.crossinglessComponentCount ≤ 1 :=
  KnotTheory.TaitGraph.isNonSplitDiagram_iff

theorem IsNonSplitDiagram.of_componentCount_le_one {D : PDCode n}
    (hc : D.componentCount ≤ 1) : D.IsNonSplitDiagram :=
  KnotTheory.TaitGraph.IsNonSplitDiagram.of_componentCount_le_one hc

theorem IsNonSplitDiagram.card_monodromyOrbit_le_one {D : PDCode n}
    (h : D.IsNonSplitDiagram) : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 :=
  KnotTheory.TaitGraph.IsNonSplitDiagram.card_monodromyOrbit_le_one h

theorem IsNonSplitDiagram.crossinglessComponentCount_eq_zero {D : PDCode n}
    (h : D.IsNonSplitDiagram) (hn : n ≠ 0) : D.crossinglessComponentCount = 0 :=
  KnotTheory.TaitGraph.IsNonSplitDiagram.crossinglessComponentCount_eq_zero h hn

theorem isNonSplitDiagram_mirror_iff (D : PDCode n) :
    D.mirror.IsNonSplitDiagram ↔ D.IsNonSplitDiagram :=
  KnotTheory.TaitGraph.isNonSplitDiagram_mirror_iff D

theorem isNonSplitDiagram_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).IsNonSplitDiagram ↔ D.IsNonSplitDiagram :=
  KnotTheory.TaitGraph.isNonSplitDiagram_relabel_iff D half cross

theorem isNonSplitDiagram_rotateCrossing_iff (D : PDCode n) (j : Fin n) :
    (D.rotateCrossing j).IsNonSplitDiagram ↔ D.IsNonSplitDiagram :=
  KnotTheory.TaitGraph.isNonSplitDiagram_rotateCrossing_iff D j

/-- Compatibility alias for `KnotTheory.TaitGraph.faceIsOver`. -/
noncomputable abbrev faceIsOver (D : PDCode n) (hAlt : D.IsAlternating) :
    D.Face → Bool :=
  KnotTheory.TaitGraph.faceIsOver D hAlt

theorem faceIsOver_def (D : PDCode n) (hAlt : D.IsAlternating) :
    D.faceIsOver hAlt = D.faceLift D.halfEdgeIsOver fun _ _ hxy ↦
      hxy.apply_eq_of_apply_eq hAlt.halfEdgeIsOver_facePerm :=
  KnotTheory.TaitGraph.faceIsOver_def D hAlt

theorem faceIsOver_face (D : PDCode n) (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    D.faceIsOver hAlt (D.face h) = D.halfEdgeIsOver h :=
  KnotTheory.TaitGraph.faceIsOver_face D hAlt h

theorem faceIsOver_crossing (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) (s : Fin 4) :
    D.faceIsOver hAlt (D.face (D.crossing i s)) = D.isOver i s :=
  KnotTheory.TaitGraph.faceIsOver_crossing D hAlt i s

theorem faceIsOver_face_edgePair (D : PDCode n) (hAlt : D.IsAlternating) (h : Fin (4 * n)) :
    D.faceIsOver hAlt (D.face (D.edgePair.val h)) = !D.faceIsOver hAlt (D.face h) :=
  KnotTheory.TaitGraph.faceIsOver_face_edgePair D hAlt h

theorem faceIsOver_mirror (D : PDCode n) (hAlt : D.IsAlternating) (f : D.Face) :
    D.mirror.faceIsOver ((isAlternating_mirror_iff D).mpr hAlt) (D.mirrorFaceEquiv f) =
      !D.faceIsOver hAlt f :=
  KnotTheory.TaitGraph.faceIsOver_mirror D hAlt f

theorem faceIsOver_relabel (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (f : D.Face) :
    (D.relabel half cross).faceIsOver ((isAlternating_relabel_iff D half cross).mpr hAlt)
        (D.relabelFaceEquiv half cross f) = D.faceIsOver hAlt f :=
  KnotTheory.TaitGraph.faceIsOver_relabel D hAlt half cross f

theorem faceIsOver_rotateCrossing (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (f : D.Face) :
    (D.rotateCrossing j).faceIsOver ((isAlternating_rotateCrossing_iff D j).mpr hAlt)
        (D.rotateCrossingFaceEquiv j f) = D.faceIsOver hAlt f :=
  KnotTheory.TaitGraph.faceIsOver_rotateCrossing D hAlt j f

/-- Compatibility alias for `KnotTheory.TaitGraph.BlackFace`. -/
abbrev BlackFace (D : PDCode n) (hAlt : D.IsAlternating) : Type :=
  KnotTheory.TaitGraph.BlackFace D hAlt

theorem blackFace_def (D : PDCode n) (hAlt : D.IsAlternating) :
    D.BlackFace hAlt = {f : D.Face // D.faceIsOver hAlt f = true} :=
  KnotTheory.TaitGraph.blackFace_def D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.WhiteFace`. -/
abbrev WhiteFace (D : PDCode n) (hAlt : D.IsAlternating) : Type :=
  KnotTheory.TaitGraph.WhiteFace D hAlt

theorem whiteFace_def (D : PDCode n) (hAlt : D.IsAlternating) :
    D.WhiteFace hAlt = {f : D.Face // D.faceIsOver hAlt f = false} :=
  KnotTheory.TaitGraph.whiteFace_def D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.blackCrossingFaces`. -/
noncomputable abbrev blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) : Sym2 (KnotTheory.TaitGraph.BlackFace D hAlt) :=
  KnotTheory.TaitGraph.blackCrossingFaces D hAlt i

theorem blackCrossingFaces_def (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    D.blackCrossingFaces hAlt i =
      s(⟨D.face (D.crossing i (if D.overPair i then 1 else 0)),
          by cases ho : D.overPair i <;> simp [ho]⟩,
        ⟨D.face (D.crossing i (if D.overPair i then 3 else 2)),
          by cases ho : D.overPair i <;> simp [ho]⟩) :=
  KnotTheory.TaitGraph.blackCrossingFaces_def D hAlt i

/-- Compatibility alias for `KnotTheory.TaitGraph.whiteCrossingFaces`. -/
noncomputable abbrev whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) : Sym2 (KnotTheory.TaitGraph.WhiteFace D hAlt) :=
  KnotTheory.TaitGraph.whiteCrossingFaces D hAlt i

theorem whiteCrossingFaces_def (D : PDCode n) (hAlt : D.IsAlternating) (i : Fin n) :
    D.whiteCrossingFaces hAlt i =
      s(⟨D.face (D.crossing i (if D.overPair i then 0 else 1)),
          by cases ho : D.overPair i <;> simp [ho]⟩,
        ⟨D.face (D.crossing i (if D.overPair i then 2 else 3)),
          by cases ho : D.overPair i <;> simp [ho]⟩) :=
  KnotTheory.TaitGraph.whiteCrossingFaces_def D hAlt i

theorem isNugatoryCrossing_iff_isDiag_crossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    D.IsNugatoryCrossing i ↔
      (D.blackCrossingFaces hAlt i).IsDiag ∨ (D.whiteCrossingFaces hAlt i).IsDiag :=
  KnotTheory.TaitGraph.isNugatoryCrossing_iff_isDiag_crossingFaces D hAlt i

theorem IsReduced.not_isDiag_blackCrossingFaces {D : PDCode n} (hRed : D.IsReduced)
    (hAlt : D.IsAlternating) (i : Fin n) : ¬ (D.blackCrossingFaces hAlt i).IsDiag :=
  KnotTheory.TaitGraph.IsReduced.not_isDiag_blackCrossingFaces hRed hAlt i

theorem IsReduced.not_isDiag_whiteCrossingFaces {D : PDCode n} (hRed : D.IsReduced)
    (hAlt : D.IsAlternating) (i : Fin n) : ¬ (D.whiteCrossingFaces hAlt i).IsDiag :=
  KnotTheory.TaitGraph.IsReduced.not_isDiag_whiteCrossingFaces hRed hAlt i

/-- Compatibility alias for `KnotTheory.TaitGraph.blackTaitGraph`. -/
noncomputable abbrev blackTaitGraph (D : PDCode n) (hAlt : D.IsAlternating) :
    SimpleGraph (KnotTheory.TaitGraph.BlackFace D hAlt) :=
  KnotTheory.TaitGraph.blackTaitGraph D hAlt

theorem blackTaitGraph_def (D : PDCode n) (hAlt : D.IsAlternating) :
    D.blackTaitGraph hAlt =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin n, D.blackCrossingFaces hAlt i = s(u, v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  KnotTheory.TaitGraph.blackTaitGraph_def D hAlt

theorem blackTaitGraph_adj (D : PDCode n) (hAlt : D.IsAlternating) (u v : D.BlackFace hAlt) :
    (D.blackTaitGraph hAlt).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin n, D.blackCrossingFaces hAlt i = s(u, v) :=
  KnotTheory.TaitGraph.blackTaitGraph_adj D hAlt u v

/-- Compatibility alias for `KnotTheory.TaitGraph.instDecidableRelBlackTaitGraphAdj`. -/
noncomputable abbrev instDecidableRelBlackTaitGraphAdj (D : PDCode n)
    (hAlt : D.IsAlternating) :
    DecidableRel (KnotTheory.TaitGraph.blackTaitGraph D hAlt).Adj :=
  KnotTheory.TaitGraph.instDecidableRelBlackTaitGraphAdj D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.whiteTaitGraph`. -/
noncomputable abbrev whiteTaitGraph (D : PDCode n) (hAlt : D.IsAlternating) :
    SimpleGraph (KnotTheory.TaitGraph.WhiteFace D hAlt) :=
  KnotTheory.TaitGraph.whiteTaitGraph D hAlt

theorem whiteTaitGraph_def (D : PDCode n) (hAlt : D.IsAlternating) :
    D.whiteTaitGraph hAlt =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin n, D.whiteCrossingFaces hAlt i = s(u, v)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  KnotTheory.TaitGraph.whiteTaitGraph_def D hAlt

theorem whiteTaitGraph_adj (D : PDCode n) (hAlt : D.IsAlternating) (u v : D.WhiteFace hAlt) :
    (D.whiteTaitGraph hAlt).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin n, D.whiteCrossingFaces hAlt i = s(u, v) :=
  KnotTheory.TaitGraph.whiteTaitGraph_adj D hAlt u v

/-- Compatibility alias for `KnotTheory.TaitGraph.instDecidableRelWhiteTaitGraphAdj`. -/
noncomputable abbrev instDecidableRelWhiteTaitGraphAdj (D : PDCode n)
    (hAlt : D.IsAlternating) :
    DecidableRel (KnotTheory.TaitGraph.whiteTaitGraph D hAlt).Adj :=
  KnotTheory.TaitGraph.instDecidableRelWhiteTaitGraphAdj D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.blackFaceCast`. -/
abbrev blackFaceCast {D₁ D₂ : PDCode n} (h : D₁ = D₂) (hAlt₁ : D₁.IsAlternating)
    (hAlt₂ : D₂.IsAlternating) :
    KnotTheory.TaitGraph.BlackFace D₁ hAlt₁ ≃ KnotTheory.TaitGraph.BlackFace D₂ hAlt₂ :=
  KnotTheory.TaitGraph.blackFaceCast h hAlt₁ hAlt₂

theorem blackFaceCast_rfl {D : PDCode n} (hAlt₁ hAlt₂ : D.IsAlternating) :
    blackFaceCast (rfl : D = D) hAlt₁ hAlt₂ = Equiv.refl _ :=
  KnotTheory.TaitGraph.blackFaceCast_rfl hAlt₁ hAlt₂

/-- Compatibility alias for `KnotTheory.TaitGraph.whiteFaceCast`. -/
abbrev whiteFaceCast {D₁ D₂ : PDCode n} (h : D₁ = D₂) (hAlt₁ : D₁.IsAlternating)
    (hAlt₂ : D₂.IsAlternating) :
    KnotTheory.TaitGraph.WhiteFace D₁ hAlt₁ ≃ KnotTheory.TaitGraph.WhiteFace D₂ hAlt₂ :=
  KnotTheory.TaitGraph.whiteFaceCast h hAlt₁ hAlt₂

theorem whiteFaceCast_rfl {D : PDCode n} (hAlt₁ hAlt₂ : D.IsAlternating) :
    whiteFaceCast (rfl : D = D) hAlt₁ hAlt₂ = Equiv.refl _ :=
  KnotTheory.TaitGraph.whiteFaceCast_rfl hAlt₁ hAlt₂

/-- Compatibility alias for `KnotTheory.TaitGraph.blackTaitGraphIsoOfEq`. -/
noncomputable abbrev blackTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    KnotTheory.TaitGraph.blackTaitGraph D₁ hAlt₁ ≃g
      KnotTheory.TaitGraph.blackTaitGraph D₂ hAlt₂ :=
  KnotTheory.TaitGraph.blackTaitGraphIsoOfEq h hAlt₁ hAlt₂

/-- Compatibility alias for `KnotTheory.TaitGraph.whiteTaitGraphIsoOfEq`. -/
noncomputable abbrev whiteTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    KnotTheory.TaitGraph.whiteTaitGraph D₁ hAlt₁ ≃g
      KnotTheory.TaitGraph.whiteTaitGraph D₂ hAlt₂ :=
  KnotTheory.TaitGraph.whiteTaitGraphIsoOfEq h hAlt₁ hAlt₂

theorem coe_blackTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    (blackTaitGraphIsoOfEq h hAlt₁ hAlt₂ : D₁.BlackFace hAlt₁ → D₂.BlackFace hAlt₂) =
      blackFaceCast h hAlt₁ hAlt₂ :=
  KnotTheory.TaitGraph.coe_blackTaitGraphIsoOfEq h hAlt₁ hAlt₂

theorem coe_whiteTaitGraphIsoOfEq {D₁ D₂ : PDCode n} (h : D₁ = D₂)
    (hAlt₁ : D₁.IsAlternating) (hAlt₂ : D₂.IsAlternating) :
    (whiteTaitGraphIsoOfEq h hAlt₁ hAlt₂ : D₁.WhiteFace hAlt₁ → D₂.WhiteFace hAlt₂) =
      whiteFaceCast h hAlt₁ hAlt₂ :=
  KnotTheory.TaitGraph.coe_whiteTaitGraphIsoOfEq h hAlt₁ hAlt₂

/-- Compatibility alias for `KnotTheory.TaitGraph.mirrorBlackToWhiteEquiv`. -/
noncomputable abbrev mirrorBlackToWhiteEquiv (D : PDCode n) (hAlt : D.IsAlternating) :
    KnotTheory.TaitGraph.BlackFace D hAlt ≃
      KnotTheory.TaitGraph.WhiteFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt) :=
  KnotTheory.TaitGraph.mirrorBlackToWhiteEquiv D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.mirrorWhiteToBlackEquiv`. -/
noncomputable abbrev mirrorWhiteToBlackEquiv (D : PDCode n) (hAlt : D.IsAlternating) :
    KnotTheory.TaitGraph.WhiteFace D hAlt ≃
      KnotTheory.TaitGraph.BlackFace D.mirror ((isAlternating_mirror_iff D).mpr hAlt) :=
  KnotTheory.TaitGraph.mirrorWhiteToBlackEquiv D hAlt

theorem mirrorBlackToWhiteEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (u : D.BlackFace hAlt) :
    (D.mirrorBlackToWhiteEquiv hAlt u).val = D.mirrorFaceEquiv u.val :=
  KnotTheory.TaitGraph.mirrorBlackToWhiteEquiv_apply D hAlt u

theorem mirrorWhiteToBlackEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (u : D.WhiteFace hAlt) :
    (D.mirrorWhiteToBlackEquiv hAlt u).val = D.mirrorFaceEquiv u.val :=
  KnotTheory.TaitGraph.mirrorWhiteToBlackEquiv_apply D hAlt u

theorem mirrorBlackToWhiteEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    Sym2.map (D.mirrorBlackToWhiteEquiv hAlt) (D.blackCrossingFaces hAlt i) =
      D.mirror.whiteCrossingFaces ((isAlternating_mirror_iff D).mpr hAlt) i :=
  KnotTheory.TaitGraph.mirrorBlackToWhiteEquiv_blackCrossingFaces D hAlt i

theorem mirrorWhiteToBlackEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (i : Fin n) :
    Sym2.map (D.mirrorWhiteToBlackEquiv hAlt) (D.whiteCrossingFaces hAlt i) =
      D.mirror.blackCrossingFaces ((isAlternating_mirror_iff D).mpr hAlt) i :=
  KnotTheory.TaitGraph.mirrorWhiteToBlackEquiv_whiteCrossingFaces D hAlt i

/-- Compatibility alias for `KnotTheory.TaitGraph.mirrorBlackTaitGraphIso`. -/
noncomputable abbrev mirrorBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    KnotTheory.TaitGraph.blackTaitGraph D hAlt ≃g
      KnotTheory.TaitGraph.whiteTaitGraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt) :=
  KnotTheory.TaitGraph.mirrorBlackTaitGraphIso D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.mirrorWhiteTaitGraphIso`. -/
noncomputable abbrev mirrorWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    KnotTheory.TaitGraph.whiteTaitGraph D hAlt ≃g
      KnotTheory.TaitGraph.blackTaitGraph D.mirror ((isAlternating_mirror_iff D).mpr hAlt) :=
  KnotTheory.TaitGraph.mirrorWhiteTaitGraphIso D hAlt

/-- Compatibility alias for `KnotTheory.TaitGraph.relabelBlackFaceEquiv`. -/
noncomputable abbrev relabelBlackFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    KnotTheory.TaitGraph.BlackFace D hAlt ≃
      KnotTheory.TaitGraph.BlackFace (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) :=
  KnotTheory.TaitGraph.relabelBlackFaceEquiv D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.relabelWhiteFaceEquiv`. -/
noncomputable abbrev relabelWhiteFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    KnotTheory.TaitGraph.WhiteFace D hAlt ≃
      KnotTheory.TaitGraph.WhiteFace (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) :=
  KnotTheory.TaitGraph.relabelWhiteFaceEquiv D hAlt half cross

theorem relabelBlackFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (u : D.BlackFace hAlt) :
    (D.relabelBlackFaceEquiv hAlt half cross u).val = D.relabelFaceEquiv half cross u.val :=
  KnotTheory.TaitGraph.relabelBlackFaceEquiv_apply D hAlt half cross u

theorem relabelWhiteFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (u : D.WhiteFace hAlt) :
    (D.relabelWhiteFaceEquiv hAlt half cross u).val = D.relabelFaceEquiv half cross u.val :=
  KnotTheory.TaitGraph.relabelWhiteFaceEquiv_apply D hAlt half cross u

theorem relabelBlackFaceEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (i : Fin n) :
    Sym2.map (D.relabelBlackFaceEquiv hAlt half cross) (D.blackCrossingFaces hAlt i) =
      (D.relabel half cross).blackCrossingFaces
        ((isAlternating_relabel_iff D half cross).mpr hAlt) (cross i) :=
  KnotTheory.TaitGraph.relabelBlackFaceEquiv_blackCrossingFaces D hAlt half cross i

theorem relabelWhiteFaceEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (i : Fin n) :
    Sym2.map (D.relabelWhiteFaceEquiv hAlt half cross) (D.whiteCrossingFaces hAlt i) =
      (D.relabel half cross).whiteCrossingFaces
        ((isAlternating_relabel_iff D half cross).mpr hAlt) (cross i) :=
  KnotTheory.TaitGraph.relabelWhiteFaceEquiv_whiteCrossingFaces D hAlt half cross i

/-- Compatibility alias for `KnotTheory.TaitGraph.relabelBlackTaitGraphIso`. -/
noncomputable abbrev relabelBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    KnotTheory.TaitGraph.blackTaitGraph D hAlt ≃g
      KnotTheory.TaitGraph.blackTaitGraph (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) :=
  KnotTheory.TaitGraph.relabelBlackTaitGraphIso D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.relabelWhiteTaitGraphIso`. -/
noncomputable abbrev relabelWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    KnotTheory.TaitGraph.whiteTaitGraph D hAlt ≃g
      KnotTheory.TaitGraph.whiteTaitGraph (D.relabel half cross)
        ((isAlternating_relabel_iff D half cross).mpr hAlt) :=
  KnotTheory.TaitGraph.relabelWhiteTaitGraphIso D hAlt half cross

/-- Compatibility alias for `KnotTheory.TaitGraph.rotateCrossingBlackFaceEquiv`. -/
noncomputable abbrev rotateCrossingBlackFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    KnotTheory.TaitGraph.BlackFace D hAlt ≃
      KnotTheory.TaitGraph.BlackFace (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) :=
  KnotTheory.TaitGraph.rotateCrossingBlackFaceEquiv D hAlt j

/-- Compatibility alias for `KnotTheory.TaitGraph.rotateCrossingWhiteFaceEquiv`. -/
noncomputable abbrev rotateCrossingWhiteFaceEquiv (D : PDCode n) (hAlt : D.IsAlternating)
    (j : Fin n) :
    KnotTheory.TaitGraph.WhiteFace D hAlt ≃
      KnotTheory.TaitGraph.WhiteFace (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) :=
  KnotTheory.TaitGraph.rotateCrossingWhiteFaceEquiv D hAlt j

theorem rotateCrossingBlackFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (u : D.BlackFace hAlt) :
    (D.rotateCrossingBlackFaceEquiv hAlt j u).val = D.rotateCrossingFaceEquiv j u.val :=
  KnotTheory.TaitGraph.rotateCrossingBlackFaceEquiv_apply D hAlt j u

theorem rotateCrossingWhiteFaceEquiv_apply (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n)
    (u : D.WhiteFace hAlt) :
    (D.rotateCrossingWhiteFaceEquiv hAlt j u).val = D.rotateCrossingFaceEquiv j u.val :=
  KnotTheory.TaitGraph.rotateCrossingWhiteFaceEquiv_apply D hAlt j u

theorem rotateCrossingBlackFaceEquiv_blackCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (j i : Fin n) :
    Sym2.map (D.rotateCrossingBlackFaceEquiv hAlt j) (D.blackCrossingFaces hAlt i) =
      (D.rotateCrossing j).blackCrossingFaces
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) i :=
  KnotTheory.TaitGraph.rotateCrossingBlackFaceEquiv_blackCrossingFaces D hAlt j i

theorem rotateCrossingWhiteFaceEquiv_whiteCrossingFaces (D : PDCode n) (hAlt : D.IsAlternating)
    (j i : Fin n) :
    Sym2.map (D.rotateCrossingWhiteFaceEquiv hAlt j) (D.whiteCrossingFaces hAlt i) =
      (D.rotateCrossing j).whiteCrossingFaces
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) i :=
  KnotTheory.TaitGraph.rotateCrossingWhiteFaceEquiv_whiteCrossingFaces D hAlt j i

/-- Compatibility alias for `KnotTheory.TaitGraph.rotateCrossingBlackTaitGraphIso`. -/
noncomputable abbrev rotateCrossingBlackTaitGraphIso (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) :
    KnotTheory.TaitGraph.blackTaitGraph D hAlt ≃g
      KnotTheory.TaitGraph.blackTaitGraph (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) :=
  KnotTheory.TaitGraph.rotateCrossingBlackTaitGraphIso D hAlt j

/-- Compatibility alias for `KnotTheory.TaitGraph.rotateCrossingWhiteTaitGraphIso`. -/
noncomputable abbrev rotateCrossingWhiteTaitGraphIso (D : PDCode n)
    (hAlt : D.IsAlternating) (j : Fin n) :
    KnotTheory.TaitGraph.whiteTaitGraph D hAlt ≃g
      KnotTheory.TaitGraph.whiteTaitGraph (D.rotateCrossing j)
        ((isAlternating_rotateCrossing_iff D j).mpr hAlt) :=
  KnotTheory.TaitGraph.rotateCrossingWhiteTaitGraphIso D hAlt j

theorem coe_mirrorBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    (D.mirrorBlackTaitGraphIso hAlt :
      D.BlackFace hAlt → D.mirror.WhiteFace ((isAlternating_mirror_iff D).mpr hAlt)) =
      D.mirrorBlackToWhiteEquiv hAlt :=
  KnotTheory.TaitGraph.coe_mirrorBlackTaitGraphIso D hAlt

theorem coe_mirrorWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) :
    (D.mirrorWhiteTaitGraphIso hAlt :
      D.WhiteFace hAlt → D.mirror.BlackFace ((isAlternating_mirror_iff D).mpr hAlt)) =
      D.mirrorWhiteToBlackEquiv hAlt :=
  KnotTheory.TaitGraph.coe_mirrorWhiteTaitGraphIso D hAlt

theorem coe_relabelBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabelBlackTaitGraphIso hAlt half cross :
      D.BlackFace hAlt →
        (D.relabel half cross).BlackFace ((isAlternating_relabel_iff D half cross).mpr hAlt)) =
      D.relabelBlackFaceEquiv hAlt half cross :=
  KnotTheory.TaitGraph.coe_relabelBlackTaitGraphIso D hAlt half cross

theorem coe_relabelWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabelWhiteTaitGraphIso hAlt half cross :
      D.WhiteFace hAlt →
        (D.relabel half cross).WhiteFace ((isAlternating_relabel_iff D half cross).mpr hAlt)) =
      D.relabelWhiteFaceEquiv hAlt half cross :=
  KnotTheory.TaitGraph.coe_relabelWhiteTaitGraphIso D hAlt half cross

theorem coe_rotateCrossingBlackTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n) :
    (D.rotateCrossingBlackTaitGraphIso hAlt j :
      D.BlackFace hAlt →
        (D.rotateCrossing j).BlackFace ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) =
      D.rotateCrossingBlackFaceEquiv hAlt j :=
  KnotTheory.TaitGraph.coe_rotateCrossingBlackTaitGraphIso D hAlt j

theorem coe_rotateCrossingWhiteTaitGraphIso (D : PDCode n) (hAlt : D.IsAlternating) (j : Fin n) :
    (D.rotateCrossingWhiteTaitGraphIso hAlt j :
      D.WhiteFace hAlt →
        (D.rotateCrossing j).WhiteFace ((isAlternating_rotateCrossing_iff D j).mpr hAlt)) =
      D.rotateCrossingWhiteFaceEquiv hAlt j :=
  KnotTheory.TaitGraph.coe_rotateCrossingWhiteTaitGraphIso D hAlt j

end CompatShims

end TauCeti.PDCode
