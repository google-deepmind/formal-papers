/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.PDCode.Region.Triangle
public import PaperLib.KnotTheory.PDCode.TaitGraph.Basic

/-!
# Explicit Evaluations on Trefoil and Nugatory Kink Diagrams

This module computes the consolidated black and white Tait graphs, edge weights, $CB_k$ and $CW_k$
polynomials, $WRP$ unordered pair, and mirror values on `TauCeti.rightHandedTrefoilPDCode`, and
records the length-`2` evaluations `KnotTheory.cbPoly_positiveKink_two` (`0`) and
`KnotTheory.cwPoly_positiveKink_two` (`cwrW`) on `TauCeti.OrientedPDCode.positiveKink` (which is
alternating but not reduced), all under standard Lean axioms.

## Main declarations

* `KnotTheory.rightHandedTrefoilBlackFaceEquiv`, `KnotTheory.rightHandedTrefoilWhiteFaceEquiv`.
* `KnotTheory.cbPoly_rightHandedTrefoilPDCode_two`,
  `KnotTheory.cbPoly_rightHandedTrefoilPDCode_three`,
  `KnotTheory.cbPoly_rightHandedTrefoilPDCode_of_three_lt`,
  `KnotTheory.cwPoly_rightHandedTrefoilPDCode_two`,
  `KnotTheory.cwPoly_rightHandedTrefoilPDCode_of_two_lt`,
  `KnotTheory.wrpSet_rightHandedTrefoilPDCode`.
* `KnotTheory.cbPoly_mirror_rightHandedTrefoilPDCode_two`,
  `KnotTheory.cwPoly_mirror_rightHandedTrefoilPDCode_two`,
  `KnotTheory.cwPoly_mirror_rightHandedTrefoilPDCode_three`.
* `KnotTheory.cbPoly_positiveKink_two`, `KnotTheory.cwPoly_positiveKink_two`.

## References

* Michal Jablonowski, *Squarefree Matrix Formulas for the CWR Invariant of Alternating Knots and
  Links*, arXiv:2608.06372 (2026) (source licensed under CC BY 4.0).
-/

public section

open TauCeti KnotTheory.TaitGraph KnotTheory.TaitGraph.Oriented

namespace KnotTheory

section TrefoilBenchmark

private def trefoilBlackFaceIdx : Fin 3 → Fin 5 := ![0, 2, 4]

private def trefoilWhiteFaceIdx : Fin 2 → Fin 5 := ![1, 3]

private lemma trefoil_corner_slot_eq (i : Fin 3) (m : Fin 4) :
    rightHandedTrefoilPDCode.cornerFace i m =
      rightHandedTrefoilPDCode.toPDCode.face
        (rightHandedTrefoilPDCode.toPDCode.crossing i (2 + m)) := by
  rw [OrientedPDCode.cornerFace_def, OrientedPDCode.cornerSlot_def,
    OrientedPDCode.overOutgoingSlot_def, rightHandedTrefoilPDCode_crossingSign,
    rightHandedTrefoilPDCode_overPair]
  simp only [↓reduceIte, PDCode.crossing_apply, rightHandedTrefoilPDCode_halfEdge,
    Equiv.Perm.one_apply, rightHandedTrefoilPDCode_orientation_crossing]
  have h10 : (if (false : Bool) = true then
      if decide ((2 : ℕ) ≤ ↑(1 : Fin 4)) = true then (1 : Fin 4) else 3
      else if decide ((2 : ℕ) ≤ ↑(0 : Fin 4)) = true then 0 else 2) = 2 := rfl
  rw [h10, add_comm]

private lemma faceIsOver_rightHandedTrefoilFaceEquiv (k : Fin 5) :
    faceIsOver rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
        (rightHandedTrefoilFaceEquiv k) =
      ![true, false, true, false, true] k := by
  have h := rightHandedTrefoilPDCode_corners
  have hc (i : Fin 3) (s : Fin 4) :
      faceIsOver rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
          (rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing i s)) =
        decide (s = 0 ∨ s = 2) := by
    rw [faceIsOver_crossing, PDCode.isOver_def, rightHandedTrefoilPDCode_overPair]
    fin_cases s <;> decide
  have h0A : rightHandedTrefoilPDCode.cornerA 0 = rightHandedTrefoilFaceEquiv 2 := h.1.1
  have h0B : rightHandedTrefoilPDCode.cornerB 0 = rightHandedTrefoilFaceEquiv 3 := h.1.2.1
  have h0C : rightHandedTrefoilPDCode.cornerC 0 = rightHandedTrefoilFaceEquiv 0 := h.1.2.2.1
  have h0D : rightHandedTrefoilPDCode.cornerD 0 = rightHandedTrefoilFaceEquiv 1 := h.1.2.2.2
  have h1A : rightHandedTrefoilPDCode.cornerA 1 = rightHandedTrefoilFaceEquiv 4 := h.2.1.1
  fin_cases k
  · change faceIsOver rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode (rightHandedTrefoilFaceEquiv 0) = true
    rw [← h0C, OrientedPDCode.cornerC_def, trefoil_corner_slot_eq]
    simpa using hc 0 (2 + 2)
  · change faceIsOver rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode (rightHandedTrefoilFaceEquiv 1) = false
    rw [← h0D, OrientedPDCode.cornerD_def, trefoil_corner_slot_eq]
    simpa using hc 0 (2 + 3)
  · change faceIsOver rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode (rightHandedTrefoilFaceEquiv 2) = true
    rw [← h0A, OrientedPDCode.cornerA_def, trefoil_corner_slot_eq]
    simpa using hc 0 (2 + 0)
  · change faceIsOver rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode (rightHandedTrefoilFaceEquiv 3) = false
    rw [← h0B, OrientedPDCode.cornerB_def, trefoil_corner_slot_eq]
    simpa using hc 0 (2 + 1)
  · change faceIsOver rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode (rightHandedTrefoilFaceEquiv 4) = true
    rw [← h1A, OrientedPDCode.cornerA_def, trefoil_corner_slot_eq]
    simpa using hc 1 (2 + 0)

/-- Explicit bijection `Fin 3 ≃ rightHandedTrefoilPDCode.toPDCode.BlackFace _`. -/
noncomputable def rightHandedTrefoilBlackFaceEquiv :
    Fin 3 ≃
      BlackFace rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
    where
  toFun i := ⟨rightHandedTrefoilFaceEquiv (trefoilBlackFaceIdx i), by
    rw [faceIsOver_rightHandedTrefoilFaceEquiv]
    fin_cases i <;> rfl⟩
  invFun u :=
    let k := rightHandedTrefoilFaceEquiv.symm u.val
    if k = 0 then 0 else if k = 2 then 1 else 2
  left_inv i := by fin_cases i <;> simp [trefoilBlackFaceIdx]
  right_inv u := by
    apply Subtype.ext
    have hu := u.property
    obtain ⟨k, hk⟩ := rightHandedTrefoilFaceEquiv.surjective u.val
    have hfo :
        faceIsOver rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
            (rightHandedTrefoilFaceEquiv k) = true := by
      rw [hk]; exact hu
    rw [faceIsOver_rightHandedTrefoilFaceEquiv] at hfo
    dsimp only
    rw [← hk, Equiv.symm_apply_apply]
    fin_cases k <;> simp_all [trefoilBlackFaceIdx]

/-- Explicit bijection `Fin 2 ≃ rightHandedTrefoilPDCode.toPDCode.WhiteFace _`. -/
noncomputable def rightHandedTrefoilWhiteFaceEquiv :
    Fin 2 ≃
      WhiteFace rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
    where
  toFun i := ⟨rightHandedTrefoilFaceEquiv (trefoilWhiteFaceIdx i), by
    rw [faceIsOver_rightHandedTrefoilFaceEquiv]
    fin_cases i <;> rfl⟩
  invFun u := if rightHandedTrefoilFaceEquiv.symm u.val = 1 then 0 else 1
  left_inv i := by fin_cases i <;> simp [trefoilWhiteFaceIdx]
  right_inv u := by
    apply Subtype.ext
    have hu := u.property
    obtain ⟨k, hk⟩ := rightHandedTrefoilFaceEquiv.surjective u.val
    have hfo :
        faceIsOver rightHandedTrefoilPDCode.toPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
            (rightHandedTrefoilFaceEquiv k) = false := by
      rw [hk]; exact hu
    rw [faceIsOver_rightHandedTrefoilFaceEquiv] at hfo
    dsimp only
    rw [← hk, Equiv.symm_apply_apply]
    fin_cases k <;> simp_all [trefoilWhiteFaceIdx]

private lemma rightHandedTrefoilBlackFaceEquiv_apply (i : Fin 3) :
    (rightHandedTrefoilBlackFaceEquiv i).val =
      rightHandedTrefoilFaceEquiv (trefoilBlackFaceIdx i) :=
  rfl

private lemma rightHandedTrefoilWhiteFaceEquiv_apply (i : Fin 2) :
    (rightHandedTrefoilWhiteFaceEquiv i).val =
      rightHandedTrefoilFaceEquiv (trefoilWhiteFaceIdx i) :=
  rfl

private lemma trefoil_crossing_eq_corner (j : Fin 3) (s : Fin 4) :
    rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.toPDCode.crossing j s) =
      rightHandedTrefoilPDCode.cornerFace j (s + 2) := by
  rw [trefoil_corner_slot_eq]
  have h22 : (2 : Fin 4) + (s + 2) = s := by fin_cases s <;> rfl
  rw [h22]

private lemma trefoil_crossingFaces (i : Fin 3) :
    blackCrossingFaces rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode i =
      Sym2.map rightHandedTrefoilBlackFaceEquiv
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) ∧
    whiteCrossingFaces rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode i =
      Sym2.map rightHandedTrefoilWhiteFaceEquiv s((0 : Fin 2), 1) := by
  have hc := rightHandedTrefoilPDCode_corners
  have hB0 : (rightHandedTrefoilBlackFaceEquiv 0).val = rightHandedTrefoilFaceEquiv 0 :=
    rightHandedTrefoilBlackFaceEquiv_apply 0
  have hB1 : (rightHandedTrefoilBlackFaceEquiv 1).val = rightHandedTrefoilFaceEquiv 2 :=
    rightHandedTrefoilBlackFaceEquiv_apply 1
  have hB2 : (rightHandedTrefoilBlackFaceEquiv 2).val = rightHandedTrefoilFaceEquiv 4 :=
    rightHandedTrefoilBlackFaceEquiv_apply 2
  have hW0 : (rightHandedTrefoilWhiteFaceEquiv 0).val = rightHandedTrefoilFaceEquiv 1 :=
    rightHandedTrefoilWhiteFaceEquiv_apply 0
  have hW1 : (rightHandedTrefoilWhiteFaceEquiv 1).val = rightHandedTrefoilFaceEquiv 3 :=
    rightHandedTrefoilWhiteFaceEquiv_apply 1
  simp only [blackCrossingFaces_def, whiteCrossingFaces_def,
    rightHandedTrefoilPDCode_overPair, Bool.false_eq_true, ↓reduceIte, Sym2.map_mk]
  fin_cases i
  · constructor
    · refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 0 0) =
          (rightHandedTrefoilBlackFaceEquiv 0).val
        rw [hB0, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerC_def rightHandedTrefoilPDCode 0).symm ▸ hc.1.2.2.1
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 0 2) =
          (rightHandedTrefoilBlackFaceEquiv 1).val
        rw [hB1, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerA_def rightHandedTrefoilPDCode 0).symm ▸ hc.1.1
    · refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 0 1) =
          (rightHandedTrefoilWhiteFaceEquiv 0).val
        rw [hW0, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerD_def rightHandedTrefoilPDCode 0).symm ▸ hc.1.2.2.2
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 0 3) =
          (rightHandedTrefoilWhiteFaceEquiv 1).val
        rw [hW1, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerB_def rightHandedTrefoilPDCode 0).symm ▸ hc.1.2.1
  · constructor
    · refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 1 0) =
          (rightHandedTrefoilBlackFaceEquiv 1).val
        rw [hB1, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerC_def rightHandedTrefoilPDCode 1).symm ▸ hc.2.1.2.2.1
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 1 2) =
          (rightHandedTrefoilBlackFaceEquiv 2).val
        rw [hB2, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerA_def rightHandedTrefoilPDCode 1).symm ▸ hc.2.1.1
    · refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 1 1) =
          (rightHandedTrefoilWhiteFaceEquiv 0).val
        rw [hW0, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerD_def rightHandedTrefoilPDCode 1).symm ▸ hc.2.1.2.2.2
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 1 3) =
          (rightHandedTrefoilWhiteFaceEquiv 1).val
        rw [hW1, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerB_def rightHandedTrefoilPDCode 1).symm ▸ hc.2.1.2.1
  · constructor
    · refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 2 0) =
          (rightHandedTrefoilBlackFaceEquiv 2).val
        rw [hB2, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerC_def rightHandedTrefoilPDCode 2).symm ▸ hc.2.2.2.2.1
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 2 2) =
          (rightHandedTrefoilBlackFaceEquiv 0).val
        rw [hB0, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerA_def rightHandedTrefoilPDCode 2).symm ▸ hc.2.2.1
    · refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 2 1) =
          (rightHandedTrefoilWhiteFaceEquiv 0).val
        rw [hW0, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerD_def rightHandedTrefoilPDCode 2).symm ▸ hc.2.2.2.2.2
      · refine Subtype.ext ?_
        change rightHandedTrefoilPDCode.toPDCode.face
            (rightHandedTrefoilPDCode.toPDCode.crossing 2 3) =
          (rightHandedTrefoilWhiteFaceEquiv 1).val
        rw [hW1, trefoil_crossing_eq_corner]
        exact (OrientedPDCode.cornerB_def rightHandedTrefoilPDCode 2).symm ▸ hc.2.2.2.1

private lemma trefoil_black_adj (u v : Fin 3) :
    (blackTaitGraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode).Adj
      (rightHandedTrefoilBlackFaceEquiv u) (rightHandedTrefoilBlackFaceEquiv v) ↔
      (⊤ : SimpleGraph (Fin 3)).Adj u v := by
  simp only [blackTaitGraph_adj, rightHandedTrefoilBlackFaceEquiv.injective.ne_iff,
    SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  fin_cases u <;> fin_cases v
  · exact absurd rfl hne
  · exact ⟨0, by rw [(trefoil_crossingFaces 0).1]; simp⟩
  · exact ⟨2, by rw [(trefoil_crossingFaces 2).1]; simp [Sym2.eq_swap]⟩
  · exact ⟨0, by rw [(trefoil_crossingFaces 0).1]; simp [Sym2.eq_swap]⟩
  · exact absurd rfl hne
  · exact ⟨1, by rw [(trefoil_crossingFaces 1).1]; simp⟩
  · exact ⟨2, by rw [(trefoil_crossingFaces 2).1]; simp⟩
  · exact ⟨1, by rw [(trefoil_crossingFaces 1).1]; simp [Sym2.eq_swap]⟩
  · exact absurd rfl hne

private noncomputable def trefoilBlackTaitGraphIso :
    (⊤ : SimpleGraph (Fin 3)) ≃g
      blackTaitGraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode where
  toEquiv := rightHandedTrefoilBlackFaceEquiv
  map_rel_iff' {u v} := trefoil_black_adj u v

private noncomputable def trefoilWhiteTaitGraphIso :
    (⊤ : SimpleGraph (Fin 2)) ≃g
      whiteTaitGraph rightHandedTrefoilPDCode.toPDCode
        PDCode.isAlternating_rightHandedTrefoilPDCode where
  toEquiv := rightHandedTrefoilWhiteFaceEquiv
  map_rel_iff' {u v} := by
    simp only [whiteTaitGraph_adj, rightHandedTrefoilWhiteFaceEquiv.injective.ne_iff,
      SimpleGraph.top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ⟨0, ?_⟩⟩⟩
    rw [(trefoil_crossingFaces 0).2, ← Sym2.map_mk]
    fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]

private lemma trefoil_blackEdgeWeight_map (ed : Sym2 (Fin 3)) (hnd : ¬ ed.IsDiag) :
    blackEdgeWeight rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
        (Sym2.map rightHandedTrefoilBlackFaceEquiv ed) =
      cwrW := by
  have hnd' : ¬ (Sym2.map rightHandedTrefoilBlackFaceEquiv ed).IsDiag := by
    induction ed using Sym2.ind with | _ a b =>
    simpa [Sym2.map_mk, rightHandedTrefoilBlackFaceEquiv.injective.eq_iff] using hnd
  rw [blackEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnd']
  induction ed using Sym2.ind with | _ a b =>
  rw [Sym2.mk_isDiag_iff] at hnd
  have hcw : ∀ i : Fin 3, crossingWeight rightHandedTrefoilPDCode i = cwrW := fun i ↦ by
    simp [crossingWeight_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin 3 ↦
        blackCrossingFaces rightHandedTrefoilPDCode.toPDCode
            PDCode.isAlternating_rightHandedTrefoilPDCode i =
          Sym2.map rightHandedTrefoilBlackFaceEquiv s(a, b)) =
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s(a, b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (trefoil_crossingFaces i).1]
    exact (Sym2.map.injective rightHandedTrefoilBlackFaceEquiv.injective).eq_iff
  rw [hfilt]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hnd
  · have h0 :
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((0 : Fin 3), 1)) = {0} := by decide
    change ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((0 : Fin 3), 1)),
      crossingWeight rightHandedTrefoilPDCode i = cwrW
    rw [h0, Finset.prod_singleton, hcw]
  · have h2 :
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((0 : Fin 3), 2)) = {2} := by decide
    change ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((0 : Fin 3), 2)),
      crossingWeight rightHandedTrefoilPDCode i = cwrW
    rw [h2, Finset.prod_singleton, hcw]
  · have h0 :
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((1 : Fin 3), 0)) = {0} := by decide
    change ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((1 : Fin 3), 0)),
      crossingWeight rightHandedTrefoilPDCode i = cwrW
    rw [h0, Finset.prod_singleton, hcw]
  · exact absurd rfl hnd
  · have h1 :
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((1 : Fin 3), 2)) = {1} := by decide
    change ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((1 : Fin 3), 2)),
      crossingWeight rightHandedTrefoilPDCode i = cwrW
    rw [h1, Finset.prod_singleton, hcw]
  · have h2 :
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((2 : Fin 3), 0)) = {2} := by decide
    change ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((2 : Fin 3), 0)),
      crossingWeight rightHandedTrefoilPDCode i = cwrW
    rw [h2, Finset.prod_singleton, hcw]
  · have h1 :
        Finset.univ.filter (fun i : Fin 3 ↦
          (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((2 : Fin 3), 1)) = {1} := by decide
    change ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦
        (![s((0 : Fin 3), 1), s(1, 2), s(2, 0)] i) = s((2 : Fin 3), 1)),
      crossingWeight rightHandedTrefoilPDCode i = cwrW
    rw [h1, Finset.prod_singleton, hcw]
  · exact absurd rfl hnd

private lemma trefoil_whiteEdgeWeight :
    whiteEdgeWeight rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode
        (Sym2.map rightHandedTrefoilWhiteFaceEquiv s(0, 1)) =
      cwrW ^ 3 := by
  have hnd : ¬ (Sym2.map rightHandedTrefoilWhiteFaceEquiv s((0 : Fin 2), 1)).IsDiag := by
    simp [Sym2.map_mk, rightHandedTrefoilWhiteFaceEquiv.injective.eq_iff]
  rw [whiteEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnd]
  have hfilt :
      Finset.univ.filter (fun i : Fin 3 ↦
        whiteCrossingFaces rightHandedTrefoilPDCode.toPDCode
            PDCode.isAlternating_rightHandedTrefoilPDCode i =
          Sym2.map rightHandedTrefoilWhiteFaceEquiv s(0, 1)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [(trefoil_crossingFaces i).2]
  rw [hfilt]
  simp [crossingWeight_def]

@[simp]
theorem cbPoly_rightHandedTrefoilPDCode_two :
    cbPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode 2 = 3 * cwrW := by
  rw [cbPoly_two]
  have h := trefoilBlackTaitGraphIso.symm.sum_edgeFinset
    (fun ed ↦ blackEdgeWeight rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode ed)
    (fun ed ↦ blackEdgeWeight rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode
        (Sym2.map rightHandedTrefoilBlackFaceEquiv ed))
    (fun ed ↦ by
      change blackEdgeWeight rightHandedTrefoilPDCode
          PDCode.isAlternating_rightHandedTrefoilPDCode
          (Sym2.map rightHandedTrefoilBlackFaceEquiv
            (Sym2.map rightHandedTrefoilBlackFaceEquiv.symm ed)) = _
      simp [Sym2.map_map])
  rw [← h]
  have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(1, 2), s(2, 0)} := by
    ext e; induction e using Sym2.ind with | _ a b => revert a b; decide
  rw [hedge, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    trefoil_blackEdgeWeight_map s(0, 1) (by decide),
    trefoil_blackEdgeWeight_map s(1, 2) (by decide),
    trefoil_blackEdgeWeight_map s(2, 0) (by decide)]
  ring

@[simp]
theorem cbPoly_rightHandedTrefoilPDCode_three :
    cbPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode 3 =
      cwrW ^ 3 := by
  rw [cbPoly_of_two_lt _ _ (by decide)]
  have h := trefoilBlackTaitGraphIso.symm.sum_cyclesOfLength 3
    (fun ed ↦ blackEdgeWeight rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode ed)
    (fun ed ↦ blackEdgeWeight rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode
        (Sym2.map rightHandedTrefoilBlackFaceEquiv ed))
    (fun ed ↦ by
      change blackEdgeWeight rightHandedTrefoilPDCode
          PDCode.isAlternating_rightHandedTrefoilPDCode
          (Sym2.map rightHandedTrefoilBlackFaceEquiv
            (Sym2.map rightHandedTrefoilBlackFaceEquiv.symm ed)) = _
      simp [Sym2.map_map])
  rw [← h]
  let w0 : (⊤ : SimpleGraph (Fin 3)).Walk (0 : Fin 3) (0 : Fin 3) :=
    SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))
  have hw0 : w0.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩
  let γ0 : (⊤ : SimpleGraph (Fin 3)).SimpleCycle := SimpleGraph.SimpleCycle.ofWalk w0 hw0
  have hcyc : (⊤ : SimpleGraph (Fin 3)).cyclesOfLength 3 = {γ0} := by
    have hcard1 : ((⊤ : SimpleGraph (Fin 3)).cyclesOfLength 3).card = 1 := by
      rw [← SimpleGraph.cycleCount_def, SimpleGraph.cycleCount_three_completeGraph_fin_three]
    rw [Finset.card_eq_one] at hcard1
    obtain ⟨γ, hγ⟩ := hcard1
    have hmem : γ0 ∈ (⊤ : SimpleGraph (Fin 3)).cyclesOfLength 3 := by
      rw [SimpleGraph.mem_cyclesOfLength]; rfl
    rw [hγ, Finset.mem_singleton] at hmem
    rw [hγ, hmem]
  rw [hcyc, Finset.sum_singleton]
  have hed : γ0.edges = {s(0, 1), s(1, 2), s(2, 0)} := by
    ext e
    simp only [γ0, w0, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]
  rw [hed, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    trefoil_blackEdgeWeight_map s(0, 1) (by decide),
    trefoil_blackEdgeWeight_map s(1, 2) (by decide),
    trefoil_blackEdgeWeight_map s(2, 0) (by decide)]
  ring

@[simp]
theorem cbPoly_rightHandedTrefoilPDCode_of_three_lt {k : ℕ} (hk : 3 < k) :
    cbPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode k = 0 := by
  refine cbPoly_eq_zero_of_card_lt _ _ ?_
  rw [Fintype.card_congr rightHandedTrefoilBlackFaceEquiv.symm, Fintype.card_fin]
  exact hk

@[simp]
theorem cwPoly_rightHandedTrefoilPDCode_two :
    cwPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode 2 =
      cwrW ^ 3 := by
  rw [cwPoly_two]
  have h := trefoilWhiteTaitGraphIso.symm.sum_edgeFinset
    (fun ed ↦ whiteEdgeWeight rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode ed)
    (fun ed ↦ whiteEdgeWeight rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode
        (Sym2.map rightHandedTrefoilWhiteFaceEquiv ed))
    (fun ed ↦ by
      change whiteEdgeWeight rightHandedTrefoilPDCode
          PDCode.isAlternating_rightHandedTrefoilPDCode
          (Sym2.map rightHandedTrefoilWhiteFaceEquiv
            (Sym2.map rightHandedTrefoilWhiteFaceEquiv.symm ed)) = _
      simp [Sym2.map_map])
  rw [← h]
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ a b => revert a b; decide
  rw [hedge, Finset.sum_singleton, trefoil_whiteEdgeWeight]

@[simp]
theorem cwPoly_rightHandedTrefoilPDCode_of_two_lt {k : ℕ} (hk : 2 < k) :
    cwPoly rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode k = 0 := by
  refine cwPoly_eq_zero_of_card_lt _ _ ?_
  rw [Fintype.card_congr rightHandedTrefoilWhiteFaceEquiv.symm, Fintype.card_fin]
  exact hk

@[simp]
theorem wrpSet_rightHandedTrefoilPDCode :
    wrpSet rightHandedTrefoilPDCode PDCode.isAlternating_rightHandedTrefoilPDCode =
      s(3 * cwrW ^ 2 + 2 * cwrW ^ 3, cwrW ^ 6) := by
  rw [wrpSet_eq_of_le _ _ (by rw [faceCount_rightHandedTrefoilPDCode])]
  have hIcc : Finset.Icc 3 5 = {3, 4, 5} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cbPoly_rightHandedTrefoilPDCode_two, cbPoly_rightHandedTrefoilPDCode_three,
    cbPoly_rightHandedTrefoilPDCode_of_three_lt (by decide : 3 < 4),
    cbPoly_rightHandedTrefoilPDCode_of_three_lt (by decide : 3 < 5),
    cwPoly_rightHandedTrefoilPDCode_two,
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 3),
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 4),
    cwPoly_rightHandedTrefoilPDCode_of_two_lt (by decide : 2 < 5)]
  simp only [map_mul, map_ofNat, map_pow, cwrSqSubst_cwrW]
  congr 1 <;> ring

/-- Value of $CB_2$ on the left-handed trefoil (`rightHandedTrefoilPDCode.mirror`). -/
theorem cbPoly_mirror_rightHandedTrefoilPDCode_two :
    cbPoly rightHandedTrefoilPDCode.mirror
        (by
          rw [OrientedPDCode.mirror_toPDCode, PDCode.isAlternating_mirror_iff]
          exact PDCode.isAlternating_rightHandedTrefoilPDCode) 2 =
      cwrR ^ 3 := by
  rw [cbPoly_mirror rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode 2,
    cwPoly_rightHandedTrefoilPDCode_two]
  simp [cwrW_def, cwrR_def, MvPolynomial.rename_X]

/-- Value of $CW_2$ on the left-handed trefoil (`rightHandedTrefoilPDCode.mirror`). -/
theorem cwPoly_mirror_rightHandedTrefoilPDCode_two :
    cwPoly rightHandedTrefoilPDCode.mirror
        (by
          rw [OrientedPDCode.mirror_toPDCode, PDCode.isAlternating_mirror_iff]
          exact PDCode.isAlternating_rightHandedTrefoilPDCode) 2 =
      3 * cwrR := by
  rw [cwPoly_mirror rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode 2,
    cbPoly_rightHandedTrefoilPDCode_two]
  simp [cwrW_def, cwrR_def, MvPolynomial.rename_X, map_ofNat]

/-- Value of $CW_3$ on the left-handed trefoil (`rightHandedTrefoilPDCode.mirror`). -/
theorem cwPoly_mirror_rightHandedTrefoilPDCode_three :
    cwPoly rightHandedTrefoilPDCode.mirror
        (by
          rw [OrientedPDCode.mirror_toPDCode, PDCode.isAlternating_mirror_iff]
          exact PDCode.isAlternating_rightHandedTrefoilPDCode) 3 =
      cwrR ^ 3 := by
  rw [cwPoly_mirror rightHandedTrefoilPDCode
      PDCode.isAlternating_rightHandedTrefoilPDCode 3,
    cbPoly_rightHandedTrefoilPDCode_three]
  simp [cwrW_def, cwrR_def, MvPolynomial.rename_X]

end TrefoilBenchmark

section KinkSharpness

/-- Sharpness witness for `eval_pderiv_add_cbPoly_two`: `OrientedPDCode.positiveKink` is
alternating (`1` crossing) but not reduced (`isNugatoryCrossing_kink`), and its consolidated black
Tait graph has no edges (`cbPoly _ 2 = 0`), because `PDCode.kink.overPair 0 = true` puts the
nugatory loop `(0, 1) ∼ (0, 3)` in `blackCrossingFaces`. -/
@[simp]
theorem cbPoly_positiveKink_two :
    cbPoly OrientedPDCode.positiveKink
      (by rw [OrientedPDCode.toPDCode_positiveKink]; exact PDCode.isAlternating_kink) 2 = 0 := by
  rw [cbPoly_two, Finset.sum_eq_zero]
  intro e he
  exfalso
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeFinset] at he
  have hadj : (blackTaitGraph OrientedPDCode.positiveKink.toPDCode
      (by rw [OrientedPDCode.toPDCode_positiveKink]; exact PDCode.isAlternating_kink)).Adj u v :=
    he
  rw [blackTaitGraph_adj] at hadj
  rcases hadj with ⟨hne, i, hi⟩
  have hi0 : i = 0 := Subsingleton.elim i 0
  rw [hi0] at hi
  have hdiag :
      (blackCrossingFaces OrientedPDCode.positiveKink.toPDCode
        (by rw [OrientedPDCode.toPDCode_positiveKink]; exact PDCode.isAlternating_kink)
        0).IsDiag := by
    rw [blackCrossingFaces_def, Sym2.mk_isDiag_iff, Subtype.ext_iff]
    have ho : OrientedPDCode.positiveKink.toPDCode.overPair 0 = true := by
      rw [OrientedPDCode.toPDCode_positiveKink, PDCode.kink_overPair]
    simp only [ho, ↓reduceIte]
    have hslot (m : Fin 4) : OrientedPDCode.positiveKink.cornerSlot 0 m = 1 + m := by
      rw [OrientedPDCode.cornerSlot_def, OrientedPDCode.overOutgoingSlot_def,
        OrientedPDCode.crossingSign_positiveKink]
      have h1 : PDCode.crossingSlotEquiv 1 (0, 1) = 1 := by
        apply Fin.ext; exact PDCode.crossingSlotEquiv_apply_val 0 1
      simp [PDCode.crossing_apply, OrientedPDCode.toPDCode_positiveKink,
        OrientedPDCode.orientation_positiveKink, h1]
    have hA : OrientedPDCode.positiveKink.cornerA 0 =
        OrientedPDCode.positiveKink.cornerC 0 := positiveKink_corners.1
    rw [OrientedPDCode.cornerA_def, OrientedPDCode.cornerC_def, OrientedPDCode.cornerFace_def,
      OrientedPDCode.cornerFace_def, hslot, hslot] at hA
    have hc1 : (OrientedPDCode.positiveKink.toPDCode.crossing 0 (1 + 0) : Fin 4) =
        OrientedPDCode.positiveKink.toPDCode.crossing 0 1 := by
      rw [PDCode.crossing_apply, PDCode.crossing_apply]; rfl
    have hc3 : (OrientedPDCode.positiveKink.toPDCode.crossing 0 (1 + 2) : Fin 4) =
        OrientedPDCode.positiveKink.toPDCode.crossing 0 3 := by
      rw [PDCode.crossing_apply, PDCode.crossing_apply]; rfl
    simpa [hc1, hc3] using hA
  rw [hi, Sym2.mk_isDiag_iff] at hdiag
  exact hne hdiag

/-- On `OrientedPDCode.positiveKink`, the two opposite white corners at crossing `0` are distinct
(`cornerB 0 ≠ cornerD 0`), yielding a single consolidated white edge of weight `cwrW` and
`cwPoly _ 2 = cwrW`. -/
@[simp]
theorem cwPoly_positiveKink_two :
    cwPoly OrientedPDCode.positiveKink
      (by rw [OrientedPDCode.toPDCode_positiveKink]; exact PDCode.isAlternating_kink) 2 =
      cwrW := by
  let hAlt : OrientedPDCode.positiveKink.toPDCode.IsAlternating := by
    rw [OrientedPDCode.toPDCode_positiveKink]; exact PDCode.isAlternating_kink
  let e₀ : Sym2 (WhiteFace OrientedPDCode.positiveKink.toPDCode hAlt) :=
    whiteCrossingFaces OrientedPDCode.positiveKink.toPDCode hAlt 0
  have hnd : ¬ e₀.IsDiag := by
    dsimp only [e₀]
    rw [whiteCrossingFaces_def, Sym2.mk_isDiag_iff, Subtype.ext_iff]
    have ho : OrientedPDCode.positiveKink.toPDCode.overPair 0 = true := by
      rw [OrientedPDCode.toPDCode_positiveKink, PDCode.kink_overPair]
    simp only [ho, ↓reduceIte]
    have hslot (m : Fin 4) : OrientedPDCode.positiveKink.cornerSlot 0 m = 1 + m := by
      rw [OrientedPDCode.cornerSlot_def, OrientedPDCode.overOutgoingSlot_def,
        OrientedPDCode.crossingSign_positiveKink]
      have h1 : PDCode.crossingSlotEquiv 1 (0, 1) = 1 := by
        apply Fin.ext; exact PDCode.crossingSlotEquiv_apply_val 0 1
      simp [PDCode.crossing_apply, OrientedPDCode.toPDCode_positiveKink,
        OrientedPDCode.orientation_positiveKink, h1]
    have hBD : OrientedPDCode.positiveKink.cornerB 0 ≠
        OrientedPDCode.positiveKink.cornerD 0 := positiveKink_corners.2
    rw [OrientedPDCode.cornerB_def, OrientedPDCode.cornerD_def, OrientedPDCode.cornerFace_def,
      OrientedPDCode.cornerFace_def, hslot, hslot] at hBD
    have hc2 : (OrientedPDCode.positiveKink.toPDCode.crossing 0 (1 + 1) : Fin 4) =
        OrientedPDCode.positiveKink.toPDCode.crossing 0 2 := by
      rw [PDCode.crossing_apply, PDCode.crossing_apply]; rfl
    have hc0 : (OrientedPDCode.positiveKink.toPDCode.crossing 0 (1 + 3) : Fin 4) =
        OrientedPDCode.positiveKink.toPDCode.crossing 0 0 := by
      rw [PDCode.crossing_apply, PDCode.crossing_apply]; rfl
    rw [hc2, hc0] at hBD
    exact Ne.symm hBD
  have hedge : (whiteTaitGraph OrientedPDCode.positiveKink.toPDCode hAlt).edgeFinset = {e₀} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    induction e using Sym2.ind with | _ u v =>
    change (whiteTaitGraph OrientedPDCode.positiveKink.toPDCode hAlt).Adj u v ↔ s(u, v) = e₀
    rw [whiteTaitGraph_adj]
    constructor
    · rintro ⟨_, i, hi⟩
      rw [Subsingleton.elim i 0] at hi
      exact hi.symm
    · intro heq
      refine ⟨?_, 0, heq.symm⟩
      intro huv
      apply hnd
      rw [← heq, Sym2.mk_isDiag_iff]
      exact huv
  change cwPoly OrientedPDCode.positiveKink hAlt 2 = cwrW
  rw [cwPoly_two, hedge, Finset.sum_singleton,
    whiteEdgeWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnd]
  have hfilt :
      Finset.univ.filter (fun i : Fin 1 ↦
        whiteCrossingFaces OrientedPDCode.positiveKink.toPDCode hAlt i = e₀) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Subsingleton.elim i 0]
    simp [e₀]
  rw [hfilt, Finset.prod_singleton, crossingWeight_def,
    OrientedPDCode.crossingSign_positiveKink]
  simp

end KinkSharpness

end KnotTheory
