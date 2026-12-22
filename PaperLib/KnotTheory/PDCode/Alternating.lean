module

public import PaperLib.KnotTheory.PDCode.Adequate

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
/-!
# Nugatory Crossings, Alternating PD-Codes, and the Kauffman–Murasugi–Thistlethwaite Theorem

On an alternating PD-code `D : TauCeti.PDCode n`, every arc joins an over-strand slot to an
under-strand slot, splitting `[4n]` into complementary `D.facePerm`- and constant-state
`D.statePerm`-invariant subsets where `D.facePerm` agrees piecewise with `(D.statePerm s_-)⁻¹` and
`(D.statePerm s_+)⁻¹`. This module develops nugatory crossings, reduced PD-codes, half-edge
over-strand indicators, and alternating PD-codes, proves the Turaev–Tait state–face identity,
adequacy–reducedness equivalence, and the Kauffman–Murasugi–Thistlethwaite spread and
crossing-minimality theorems, and gives positive and sharpness witnesses on
`rightHandedTrefoilPDCode`, `PDCode.kink`, `PDCode.twoCircleClasp`, and `toroidalGridLink`.

## Main declarations

* `TauCeti.PDCode.IsNugatoryCrossing`, `TauCeti.PDCode.IsReduced`,
  `TauCeti.PDCode.halfEdgeIsOver`, `TauCeti.PDCode.IsAlternating`.
* `TauCeti.PDCode.IsAlternating.allALoopCount_add_allBLoopCount`,
  `TauCeti.PDCode.IsAlternating.isPlanar_iff_allALoopCount_add_allBLoopCount_eq`,
  `TauCeti.PDCode.IsAlternating.isAdequate_iff_isReduced`,
  `TauCeti.PDCode.IsAlternating.kauffmanSpread_eq_four_mul`,
  `TauCeti.PDCode.IsAlternating.jonesSpread_eq_two_mul`,
  `TauCeti.PDCode.IsAlternating.le_crossing_of_reidemeisterEquiv_of_monodromyOrbit_add_le_one`,
  `TauCeti.PDCode.IsAlternating.le_crossing_of_reidemeisterEquiv_of_componentCount_le_one`,
  `TauCeti.OrientedPDCode.le_crossing_of_reidemeisterEquiv_of_isAlternating`.
* `TauCeti.faceCount_rightHandedTrefoilPDCode`,
  `TauCeti.isConnected_rightHandedTrefoilPDCode`,
  `TauCeti.isPlanar_rightHandedTrefoilPDCode`,
  `TauCeti.isPlanar_mirror_rightHandedTrefoilPDCode`,
  `TauCeti.PDCode.isAlternating_rightHandedTrefoilPDCode`,
  `TauCeti.PDCode.isReduced_rightHandedTrefoilPDCode`,
  `TauCeti.PDCode.kauffmanSpread_rightHandedTrefoilPDCode`,
  `TauCeti.OrientedPDCode.jonesSpread_rightHandedTrefoilPDCode`,
  `TauCeti.PDCode.isAlternating_kink`, `TauCeti.PDCode.isNugatoryCrossing_kink`,
  `TauCeti.PDCode.not_isReduced_kink`, `TauCeti.PDCode.not_isAlternating_twoCircleClasp`,
  `TauCeti.OrientedPDCode.toroidalGridLink`,
  `TauCeti.OrientedPDCode.kauffmanSpread_toroidalGridLink`.
-/
public section
open scoped Finset LaurentPolynomial
namespace TauCeti
open Equiv Equiv.Perm Finset LaurentPolynomial TemperleyLieb
namespace PDCode
section Definitions
variable {n m : ℕ}
/-- Computable equality of faces of `D : PDCode n` via cycle membership of `D.facePerm`. -/
instance instDecidableEqFace (D : PDCode n) : DecidableEq D.Face :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel D.facePerm.SameCycle))

/-- Crossing `c` is **nugatory** when opposite corner slots (`0, 2` or `1, 3`) share a face. -/
def IsNugatoryCrossing (D : PDCode n) (c : Fin n) : Prop :=
  D.face (D.crossing c 0) = D.face (D.crossing c 2) ∨
    D.face (D.crossing c 1) = D.face (D.crossing c 3)

/-- Definitional equality characterizing `TauCeti.PDCode.IsNugatoryCrossing`. -/
theorem isNugatoryCrossing_def (D : PDCode n) (c : Fin n) :
    D.IsNugatoryCrossing c = (D.face (D.crossing c 0) = D.face (D.crossing c 2) ∨
      D.face (D.crossing c 1) = D.face (D.crossing c 3)) := (rfl)

/-- Crossing `c` is nugatory iff opposite corner slots (`0, 2` or `1, 3`) lie in the same face. -/
@[grind =] theorem isNugatoryCrossing_iff {D : PDCode n} {c : Fin n} :
    D.IsNugatoryCrossing c ↔ D.face (D.crossing c 0) = D.face (D.crossing c 2) ∨
      D.face (D.crossing c 1) = D.face (D.crossing c 3) := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsNugatoryCrossing`. -/
instance instDecidablePredIsNugatoryCrossing (D : PDCode n) :
    DecidablePred D.IsNugatoryCrossing := fun c ↦ inferInstanceAs (Decidable
  (D.face (D.crossing c 0) = D.face (D.crossing c 2) ∨
    D.face (D.crossing c 1) = D.face (D.crossing c 3)))

/-- A PD-code is **reduced** when none of its crossings is nugatory. -/
def IsReduced (D : PDCode n) : Prop := ∀ c : Fin n, ¬ D.IsNugatoryCrossing c

/-- Definitional equality characterizing `TauCeti.PDCode.IsReduced`. -/
theorem isReduced_def (D : PDCode n) : D.IsReduced = ∀ c : Fin n, ¬ D.IsNugatoryCrossing c := (rfl)

/-- A PD-code is reduced iff no crossing is nugatory. -/
@[grind =] theorem isReduced_iff {D : PDCode n} :
    D.IsReduced ↔ ∀ c : Fin n, ¬ D.IsNugatoryCrossing c := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsReduced`. -/
instance instDecidablePredIsReduced : DecidablePred (IsReduced (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ c : Fin n, ¬ D.IsNugatoryCrossing c))

/-- Every crossing-free PD-code is vacuously reduced. -/
@[simp] theorem isReduced_of_zero (D : PDCode 0) : D.IsReduced := fun c ↦ c.elim0

/-- Mirror reflection preserves and reflects nugatory crossings. -/
@[simp] theorem isNugatoryCrossing_mirror_iff (D : PDCode n) (c : Fin n) :
    D.mirror.IsNugatoryCrossing c ↔ D.IsNugatoryCrossing c := by
  simp only [isNugatoryCrossing_iff, face_eq_face_iff, facePerm_mirror, crossing_mirror]

/-- Mirror reflection preserves and reflects reducedness of a PD-code. -/
@[simp] theorem isReduced_mirror_iff (D : PDCode n) : D.mirror.IsReduced ↔ D.IsReduced := by
  simp only [isReduced_iff, isNugatoryCrossing_mirror_iff]

/-- Crossing `c` in a relabelled PD-code is nugatory iff `cross.symm c` is nugatory in `D`. -/
@[simp] theorem isNugatoryCrossing_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (c : Fin m) :
    (D.relabel half cross).IsNugatoryCrossing c ↔ D.IsNugatoryCrossing (cross.symm c) := by
  simp only [isNugatoryCrossing_iff, crossing_relabel, face_relabel_eq_face_relabel_iff]

/-- Relabelling half-edges and crossings preserves and reflects reducedness. -/
@[simp] theorem isReduced_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).IsReduced ↔ D.IsReduced := by
  simp only [isReduced_iff, isNugatoryCrossing_relabel_iff]
  exact ⟨fun h c ↦ by simpa using h (cross c), fun h c ↦ h (cross.symm c)⟩

/-- Rotating the starting slot of a crossing preserves and reflects nugatory crossings. -/
@[simp] theorem isNugatoryCrossing_rotateCrossing_iff (D : PDCode n) (i c : Fin n) :
    (D.rotateCrossing i).IsNugatoryCrossing c ↔ D.IsNugatoryCrossing c := by
  simp only [isNugatoryCrossing_iff, face_eq_face_iff, facePerm_rotateCrossing]
  by_cases hci : c = i
  · subst hci; simp only [crossing_apply, rotateCrossing_crossing_self]
    rw [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]
    exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl h'.symm),
      fun h ↦ h.elim (fun h' ↦ Or.inr h'.symm) Or.inl⟩
  · simp [crossing_apply, hci]

/-- Rotating the starting slot of a crossing preserves and reflects reducedness. -/
@[simp] theorem isReduced_rotateCrossing_iff (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).IsReduced ↔ D.IsReduced := by
  simp only [isReduced_iff, isNugatoryCrossing_rotateCrossing_iff]

/-- Whether a half-edge `h` occupies an over-strand slot at its incident crossing. -/
def halfEdgeIsOver (D : PDCode n) (h : Fin (4 * n)) : Bool :=
  let p := (crossingSlotEquiv n).symm (D.halfEdge.symm h); D.isOver p.1 p.2

/-- Definitional unfolding of `TauCeti.PDCode.halfEdgeIsOver`. -/
theorem halfEdgeIsOver_def (D : PDCode n) (h : Fin (4 * n)) :
    D.halfEdgeIsOver h =
      (let p := (crossingSlotEquiv n).symm (D.halfEdge.symm h); D.isOver p.1 p.2) := (rfl)

/-- Evaluating `halfEdgeIsOver` on `D.crossing i s` agrees with `D.isOver i s`. -/
theorem halfEdgeIsOver_crossing (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.halfEdgeIsOver (D.crossing i s) = D.isOver i s := by simp [halfEdgeIsOver_def, crossing_apply]

/-- Evaluating `halfEdgeIsOver` on `D.halfEdge (crossingSlotEquiv n (i, s))` gives
`D.isOver i s`. -/
@[simp] theorem halfEdgeIsOver_halfEdge_crossingSlotEquiv (D : PDCode n) (i : Fin n) (s : Fin 4) :
    D.halfEdgeIsOver (D.halfEdge (crossingSlotEquiv n (i, s))) = D.isOver i s := by
  simp [halfEdgeIsOver_def]

private theorem exists_crossing_eq (D : PDCode n) (h : Fin (4 * n)) :
    ∃ (i : Fin n) (s : Fin 4), D.crossing i s = h := by
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z; exact ⟨i, s, D.crossing_apply i s⟩

/-- Counterclockwise crossing rotation flips the over/under indicator of a half-edge. -/
@[simp] theorem halfEdgeIsOver_crossingRotation (D : PDCode n) (h : Fin (4 * n)) :
    D.halfEdgeIsOver (D.crossingRotation h) = !D.halfEdgeIsOver h := by
  obtain ⟨i, s, rfl⟩ := D.exists_crossing_eq h
  rw [crossing_apply, crossingRotation_crossing, halfEdgeIsOver_crossing,
    halfEdgeIsOver_halfEdge_crossingSlotEquiv, isOver_def, isOver_def]
  fin_cases s <;> cases D.overPair i <;> decide

/-- Crossing-turn permutation (opposite slot at the same crossing) preserves `halfEdgeIsOver`. -/
@[simp] theorem halfEdgeIsOver_crossingTurn (D : PDCode n) (h : Fin (4 * n)) :
    D.halfEdgeIsOver (D.crossingTurn h) = D.halfEdgeIsOver h := by
  obtain ⟨i, s, rfl⟩ := D.exists_crossing_eq h
  rw [crossing_apply, crossingTurn_crossing, halfEdgeIsOver_crossing,
    halfEdgeIsOver_halfEdge_crossingSlotEquiv, isOver_oppositeCrossingSlot]

/-- Mirror reflection complements the over/under indicator at every half-edge. -/
@[simp] theorem halfEdgeIsOver_mirror (D : PDCode n) (h : Fin (4 * n)) :
    D.mirror.halfEdgeIsOver h = !D.halfEdgeIsOver h := by
  obtain ⟨i, s, rfl⟩ := D.exists_crossing_eq h
  rw [← D.crossing_mirror, halfEdgeIsOver_crossing, crossing_mirror, halfEdgeIsOver_crossing,
    isOver_mirror]

/-- Relabelling half-edges and crossings transports `halfEdgeIsOver` along `half`. -/
@[simp] theorem halfEdgeIsOver_relabel (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (h : Fin (4 * n)) :
    (D.relabel half cross).halfEdgeIsOver (half h) = D.halfEdgeIsOver h := by
  obtain ⟨i, s, rfl⟩ := D.exists_crossing_eq h
  have hc := D.crossing_relabel half cross (cross i) s; rw [symm_apply_apply] at hc
  rw [← hc, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, isOver_relabel, symm_apply_apply]

/-- Rotating the starting slot of a crossing preserves `halfEdgeIsOver` on every half-edge. -/
@[simp] theorem halfEdgeIsOver_rotateCrossing (D : PDCode n) (i : Fin n) (h : Fin (4 * n)) :
    (D.rotateCrossing i).halfEdgeIsOver h = D.halfEdgeIsOver h := by
  obtain ⟨z, rfl⟩ := (D.rotateCrossing i).halfEdge.surjective h
  obtain ⟨⟨j, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
  rw [halfEdgeIsOver_halfEdge_crossingSlotEquiv]
  by_cases hji : j = i
  · subst hji
    rw [rotateCrossing_crossing_self, halfEdgeIsOver_halfEdge_crossingSlotEquiv, isOver_def,
      isOver_def, rotateCrossing_overPair_self]; fin_cases s <;> cases D.overPair j <;> decide
  · rw [rotateCrossing_crossing_of_ne D i hji, halfEdgeIsOver_halfEdge_crossingSlotEquiv,
      isOver_def, isOver_def, rotateCrossing_overPair_of_ne D i hji]

/-- A PD-code is **alternating** when every arc joins an over-slot to an under-slot. -/
def IsAlternating (D : PDCode n) : Prop :=
  ∀ h : Fin (4 * n), D.halfEdgeIsOver (D.edgePair.val h) = !D.halfEdgeIsOver h

/-- Definitional equality characterizing `TauCeti.PDCode.IsAlternating`. -/
theorem isAlternating_def (D : PDCode n) :
    D.IsAlternating = ∀ h : Fin (4 * n),
      D.halfEdgeIsOver (D.edgePair.val h) = !D.halfEdgeIsOver h := (rfl)

/-- A PD-code is alternating iff `edgePair` complements `halfEdgeIsOver` on every half-edge. -/
@[grind =] theorem isAlternating_iff {D : PDCode n} :
    D.IsAlternating ↔ ∀ h : Fin (4 * n),
      D.halfEdgeIsOver (D.edgePair.val h) = !D.halfEdgeIsOver h := Iff.rfl

/-- Decidability of `TauCeti.PDCode.IsAlternating`. -/
instance instDecidablePredIsAlternating : DecidablePred (IsAlternating (n := n)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ h : Fin (4 * n),
    D.halfEdgeIsOver (D.edgePair.val h) = !D.halfEdgeIsOver h))

/-- Every crossing-free PD-code is vacuously alternating. -/
@[simp] theorem isAlternating_of_zero (D : PDCode 0) : D.IsAlternating := fun h ↦ h.elim0

/-- Mirror reflection preserves and reflects alternation of a PD-code. -/
@[simp] theorem isAlternating_mirror_iff (D : PDCode n) :
    D.mirror.IsAlternating ↔ D.IsAlternating := by
  simp only [isAlternating_iff, mirror_edgePair, halfEdgeIsOver_mirror, Bool.not_not]
  exact ⟨fun h x ↦ by simpa using congrArg Bool.not (h x), fun h x ↦ by rw [h x, Bool.not_not]⟩

/-- Relabelling half-edges and crossings preserves and reflects alternation. -/
@[simp] theorem isAlternating_relabel_iff (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : (D.relabel half cross).IsAlternating ↔ D.IsAlternating := by
  simp only [isAlternating_iff, relabel_edgePair]
  exact ⟨fun h x ↦ by simpa [PerfectMatching.congr_val_apply_apply] using h (half x), fun h y ↦ by
    obtain ⟨x, rfl⟩ := half.surjective y; simpa [PerfectMatching.congr_val_apply_apply] using h x⟩

/-- Rotating the starting slot of a crossing preserves and reflects alternation. -/
@[simp] theorem isAlternating_rotateCrossing_iff (D : PDCode n) (i : Fin n) :
    (D.rotateCrossing i).IsAlternating ↔ D.IsAlternating := by
  simp only [isAlternating_iff, rotateCrossing_edgePair, halfEdgeIsOver_rotateCrossing]
end Definitions
section TuraevTaitAndKMT
variable {n m : ℕ}
private theorem slotSmoothing_flips_parity (b o : Bool) (s : Fin 4) :
    (o == decide (slotSmoothing b s = 1 ∨ slotSmoothing b s = 3)) =
      !(o == decide (s = 1 ∨ s = 3)) := by
  revert s o; cases b <;> simp only [slotSmoothing_true, slotSmoothing_false] <;> decide

private theorem slot_add_one_eq_slotSmoothing (b o : Bool) (s : Fin 4)
    (hs : (o == decide (s = 1 ∨ s = 3)) = b) :
    s + 1 = slotSmoothing (bif b then !o else o) s := by
  revert s o hs; cases b <;> intro o <;> cases o <;>
    simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
      slotSmoothing_true, slotSmoothing_false] <;> decide

private theorem orbitCount_eq_add_subtypePerm {α : Type*} [Finite α]
    (π : Perm α) (P : α → Bool) (hP : ∀ x, P (π x) = P x) :
    orbitCount π = orbitCount (π.subtypePerm (p := (P · = true)) fun x ↦ by rw [hP]) +
      orbitCount (π.subtypePerm (p := (¬ P · = true)) fun x ↦ by rw [hP]) := by
  classical
  let e := Equiv.sumCompl (P · = true)
  have hπ : π = e.permCongr (Perm.sumCongr (π.subtypePerm (fun x ↦ by rw [hP]))
      (π.subtypePerm (fun x ↦ by rw [hP]))) := Equiv.ext fun x ↦ by
    obtain ⟨a | b, rfl⟩ := e.surjective x <;>
      rw [permCongr_apply, symm_apply_apply, Perm.sumCongr_apply] <;> rfl
  exact (congrArg orbitCount hπ).trans (by rw [orbitCount_permCongr, Perm.orbitCount_sumCongr])

private theorem halfEdgeIsOver_smoothingTurn_const (D : PDCode n) (b : Bool) (h : Fin (4 * n)) :
    D.halfEdgeIsOver (D.smoothingTurn (D.smoothingChoice (fun _ ↦ b)) h) = !D.halfEdgeIsOver h := by
  obtain ⟨i, s, rfl⟩ := D.exists_crossing_eq h
  rw [crossing_apply, smoothingTurn_crossing, halfEdgeIsOver_crossing,
    halfEdgeIsOver_halfEdge_crossingSlotEquiv, isOver_def, isOver_def]
  exact slotSmoothing_flips_parity _ _ s

private theorem facePerm_eq_statePerm_inv_of_halfEdgeIsOver (D : PDCode n) (b : Bool)
    {h : Fin (4 * n)} (hh : D.halfEdgeIsOver h = b) :
    D.facePerm h = (D.statePerm (fun _ ↦ !b))⁻¹ h := by
  obtain ⟨i, s, rfl⟩ := D.exists_crossing_eq h
  rw [halfEdgeIsOver_crossing, isOver_def] at hh
  have hinv : (D.statePerm (fun _ ↦ !b))⁻¹ (D.crossing i s) =
      D.edgePair.val (D.smoothingTurn (D.smoothingChoice (fun _ ↦ !b)) (D.crossing i s)) := by
    rw [statePerm_def, mul_inv_rev, Perm.mul_apply,
      inv_eq_of_mul_eq_one_right (Equiv.ext fun x ↦ D.edgePair.apply_apply x),
      inv_eq_of_mul_eq_one_right (Equiv.ext fun x ↦ D.smoothingTurn_apply_apply _ x)]
  have hch : D.smoothingChoice (fun _ ↦ !b) i = bif b then !D.overPair i else D.overPair i := by
    cases b; exacts [D.smoothingChoice_of_true rfl, D.smoothingChoice_of_false rfl]
  rw [facePerm_apply, hinv, crossing_apply, crossingRotation_crossing, smoothingTurn_crossing, hch,
    slot_add_one_eq_slotSmoothing b (D.overPair i) s hh]

/-- On any PD-code `D`, `D.facePerm h = (D.statePerm (fun _ ↦ false))⁻¹ h` whenever
`D.halfEdgeIsOver h = true`. -/
theorem facePerm_of_halfEdgeIsOver_eq_true (D : PDCode n) {h : Fin (4 * n)}
    (hh : D.halfEdgeIsOver h = true) : D.facePerm h = (D.statePerm (fun _ ↦ false))⁻¹ h :=
  D.facePerm_eq_statePerm_inv_of_halfEdgeIsOver true hh

/-- On any PD-code `D`, `D.facePerm h = (D.statePerm (fun _ ↦ true))⁻¹ h` whenever
`D.halfEdgeIsOver h = false`. -/
theorem facePerm_of_halfEdgeIsOver_eq_false (D : PDCode n) {h : Fin (4 * n)}
    (hh : D.halfEdgeIsOver h = false) : D.facePerm h = (D.statePerm (fun _ ↦ true))⁻¹ h :=
  D.facePerm_eq_statePerm_inv_of_halfEdgeIsOver false hh

/-- On an alternating PD-code `D`, `D.facePerm` preserves `D.halfEdgeIsOver`. -/
theorem IsAlternating.halfEdgeIsOver_facePerm {D : PDCode n} (hAlt : D.IsAlternating)
    (h : Fin (4 * n)) : D.halfEdgeIsOver (D.facePerm h) = D.halfEdgeIsOver h := by
  rw [facePerm_apply, hAlt, halfEdgeIsOver_crossingRotation, Bool.not_not]

/-- On an alternating PD-code `D`, constant-state traversals preserve `D.halfEdgeIsOver`. -/
theorem IsAlternating.halfEdgeIsOver_statePerm_const {D : PDCode n} (hAlt : D.IsAlternating)
    (b : Bool) (h : Fin (4 * n)) :
    D.halfEdgeIsOver (D.statePerm (fun _ ↦ b) h) = D.halfEdgeIsOver h := by
  rw [statePerm_apply, halfEdgeIsOver_smoothingTurn_const, hAlt, Bool.not_not]

/-- On alternating `D`, `D.facePerm` preserves `halfEdgeIsOver = true` and agrees with
`(D.statePerm (fun _ ↦ false))⁻¹`. -/
theorem IsAlternating.facePerm_of_halfEdgeIsOver_eq_true {D : PDCode n} (hAlt : D.IsAlternating)
    {h : Fin (4 * n)} (hh : D.halfEdgeIsOver h = true) :
    D.facePerm h = (D.statePerm (fun _ ↦ false))⁻¹ h ∧ D.halfEdgeIsOver (D.facePerm h) = true :=
  ⟨D.facePerm_of_halfEdgeIsOver_eq_true hh, (hAlt.halfEdgeIsOver_facePerm h).trans hh⟩

/-- On alternating `D`, `D.facePerm` preserves `halfEdgeIsOver = false` and agrees with
`(D.statePerm (fun _ ↦ true))⁻¹`. -/
theorem IsAlternating.facePerm_of_halfEdgeIsOver_eq_false {D : PDCode n} (hAlt : D.IsAlternating)
    {h : Fin (4 * n)} (hh : D.halfEdgeIsOver h = false) :
    D.facePerm h = (D.statePerm (fun _ ↦ true))⁻¹ h ∧ D.halfEdgeIsOver (D.facePerm h) = false :=
  ⟨D.facePerm_of_halfEdgeIsOver_eq_false hh, (hAlt.halfEdgeIsOver_facePerm h).trans hh⟩

/-- **Turaev–Tait state–face identity**: for every alternating PD-code `D`,
`D.allALoopCount + D.allBLoopCount = D.faceCount + 2 * D.crossinglessComponentCount`. -/
theorem IsAlternating.allALoopCount_add_allBLoopCount {D : PDCode n} (hAlt : D.IsAlternating) :
    D.allALoopCount + D.allBLoopCount = D.faceCount + 2 * D.crossinglessComponentCount := by
  have hinv_over (b : Bool) (h : Fin (4 * n)) :
      D.halfEdgeIsOver ((D.statePerm (fun _ ↦ b))⁻¹ h) = D.halfEdgeIsOver h :=
    (hAlt.halfEdgeIsOver_statePerm_const b ((D.statePerm (fun _ ↦ b))⁻¹ h)).symm.trans
      (congrArg D.halfEdgeIsOver (apply_symm_apply (D.statePerm (fun _ ↦ b)) h))
  have hsplit_face := orbitCount_eq_add_subtypePerm _ _ hAlt.halfEdgeIsOver_facePerm
  have hsplit_B := orbitCount_eq_add_subtypePerm _ _ (hinv_over false)
  have hsplit_A := orbitCount_eq_add_subtypePerm _ _ (hinv_over true)
  rw [orbitCount_inv] at hsplit_B hsplit_A
  have heq_t : D.facePerm.subtypePerm (p := (D.halfEdgeIsOver · = true))
        (fun x ↦ by rw [hAlt.halfEdgeIsOver_facePerm]) =
      (D.statePerm (fun _ ↦ false))⁻¹.subtypePerm (p := (D.halfEdgeIsOver · = true))
        (fun x ↦ by rw [hinv_over]) :=
    Equiv.ext fun x ↦ Subtype.ext (D.facePerm_of_halfEdgeIsOver_eq_true x.property)
  have heq_f : D.facePerm.subtypePerm (p := (¬ D.halfEdgeIsOver · = true))
        (fun x ↦ by rw [hAlt.halfEdgeIsOver_facePerm]) =
      (D.statePerm (fun _ ↦ true))⁻¹.subtypePerm (p := (¬ D.halfEdgeIsOver · = true))
        (fun x ↦ by rw [hinv_over]) :=
    Equiv.ext fun x ↦ Subtype.ext
      (D.facePerm_of_halfEdgeIsOver_eq_false (Bool.eq_false_iff.mpr x.property))
  have hconj (b : Bool) :
      orbitCount ((D.statePerm (fun _ ↦ b))⁻¹.subtypePerm
        (p := (D.halfEdgeIsOver · = true)) (fun x ↦ by rw [hinv_over])) =
      orbitCount ((D.statePerm (fun _ ↦ b))⁻¹.subtypePerm
        (p := (¬ D.halfEdgeIsOver · = true)) (fun x ↦ by rw [hinv_over])) := by
    let eSub : {x // D.halfEdgeIsOver x = true} ≃ {x // ¬ D.halfEdgeIsOver x = true} :=
      D.edgePair.val.subtypeEquiv fun x ↦ by simp [hAlt x]
    have hperm : ((D.statePerm (fun _ ↦ b))⁻¹.subtypePerm
          (p := (¬ D.halfEdgeIsOver · = true)) (fun x ↦ by rw [hinv_over])) =
        eSub.permCongr ((D.statePerm (fun _ ↦ b)).subtypePerm
          (p := (D.halfEdgeIsOver · = true))
          (fun x ↦ by rw [hAlt.halfEdgeIsOver_statePerm_const])) := by
      refine Equiv.ext fun y ↦ Subtype.ext ?_
      change (D.statePerm (fun _ ↦ b))⁻¹ y.val =
        D.edgePair.val (D.statePerm (fun _ ↦ b) (D.edgePair.val.symm y.val))
      rw [(symm_apply_eq _).mpr (D.edgePair.apply_apply y.val).symm, statePerm_def, mul_inv_rev,
        Perm.mul_apply, Perm.mul_apply,
        inv_eq_of_mul_eq_one_right (Equiv.ext fun x ↦ D.edgePair.apply_apply x),
        inv_eq_of_mul_eq_one_right (Equiv.ext fun x ↦ D.smoothingTurn_apply_apply _ x),
        D.edgePair.apply_apply]
    have hinv_sub : ((D.statePerm (fun _ ↦ b))⁻¹.subtypePerm
          (p := (D.halfEdgeIsOver · = true)) (fun x ↦ by rw [hinv_over])) =
        ((D.statePerm (fun _ ↦ b)).subtypePerm (p := (D.halfEdgeIsOver · = true))
          (fun x ↦ by rw [hAlt.halfEdgeIsOver_statePerm_const]))⁻¹ := Equiv.ext fun _ ↦ rfl
    rw [hperm, orbitCount_permCongr, hinv_sub, orbitCount_inv]
  have hB := hconj false; have hA := hconj true
  rw [allALoopCount_def, allBLoopCount_def, stateLoopCount_def, stateLoopCount_def, faceCount_def,
    hsplit_face, heq_t, heq_f]; omega

/-- An alternating PD-code `D` is planar iff
`D.allALoopCount + D.allBLoopCount = n + 2 * c_gr(D) + 2 * c₀(D)`. -/
theorem IsAlternating.isPlanar_iff_allALoopCount_add_allBLoopCount_eq {D : PDCode n}
    (hAlt : D.IsAlternating) :
    D.IsPlanar ↔ D.allALoopCount + D.allBLoopCount =
      n + 2 * Nat.card D.toPermutationTriple.MonodromyOrbit + 2 * D.crossinglessComponentCount := by
  rw [isPlanar_iff_faceCount_eq, hAlt.allALoopCount_add_allBLoopCount]; omega

private theorem IsAlternating.halfEdgeIsOver_eq_of_sameCycle_statePerm {D : PDCode n}
    (hAlt : D.IsAlternating) (b : Bool) {x y : Fin (4 * n)}
    (hxy : (D.statePerm (fun _ ↦ b)).SameCycle x y) :
    D.halfEdgeIsOver x = D.halfEdgeIsOver y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq; clear hxy
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, hAlt.halfEdgeIsOver_statePerm_const, ih]

private theorem IsAlternating.sameCycle_facePerm_iff_of_halfEdgeIsOver {D : PDCode n}
    (hAlt : D.IsAlternating) (b : Bool) {x y : Fin (4 * n)} (hx : D.halfEdgeIsOver x = b) :
    D.facePerm.SameCycle x y ↔ (D.statePerm (fun _ ↦ !b)).SameCycle x y := by
  have hf_pow (k : ℕ) : (D.facePerm ^ k) x = ((D.statePerm (fun _ ↦ !b))⁻¹ ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_over : D.halfEdgeIsOver ((D.facePerm ^ k) x) = b := by
        clear ih; induction k with
        | zero => exact hx
        | succ m ihm => rw [pow_succ', Perm.mul_apply, hAlt.halfEdgeIsOver_facePerm, ihm]
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply,
        D.facePerm_eq_statePerm_inv_of_halfEdgeIsOver b hk_over, ih]
  rw [← sameCycle_inv (f := D.statePerm (fun _ ↦ !b))]
  exact ⟨fun h ↦ by obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; rw [hf_pow]; exact ⟨k, by simp⟩,
    fun h ↦ by obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; rw [← hf_pow]; exact ⟨k, by simp⟩⟩

private theorem IsAlternating.crossingCircle_mk_eq_mk_iff_face_eq {D : PDCode n}
    (hAlt : D.IsAlternating) (b : Bool) (c : Fin n) {u₁ u₂ : Fin 4}
    (hu₁ : D.isOver c u₁ = b) (hu₂ : D.isOver c u₂ = b) :
    ((⟦D.crossing c u₁⟧ : D.CrossingCircle (fun _ ↦ !b)) = ⟦D.crossing c u₂⟧) ↔
      D.face (D.crossing c u₁) = D.face (D.crossing c u₂) := by
  rw [CrossingCircle.mk_eq_mk_iff, face_eq_face_iff,
    hAlt.sameCycle_facePerm_iff_of_halfEdgeIsOver b (by simpa using hu₁)]
  refine ⟨fun h ↦ h.resolve_right fun h' ↦ ?_, Or.inl⟩
  have hover := hAlt.halfEdgeIsOver_eq_of_sameCycle_statePerm (!b) h'
  rw [hAlt, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing, hu₁, hu₂] at hover
  cases b <;> simp at hover

private theorem circlesAt_eq_pair_one_three (D : PDCode n) (s : Fin n → Bool) (c : Fin n) :
    D.circlesAt s c = {⟦D.crossing c 1⟧, ⟦D.crossing c 3⟧} := by
  have key (b : Bool) (k : Fin 4) :
      k = 1 ∨ k = 3 ∨ slotSmoothing b k = 1 ∨ slotSmoothing b k = 3 := by
    revert k; cases b <;> simp only [slotSmoothing_true, slotSmoothing_false] <;> decide
  ext C; rw [mem_circlesAt, mem_insert, mem_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (· ▸ ⟨1, rfl⟩) (· ▸ ⟨3, rfl⟩)⟩
  subst hk; rcases key (D.smoothingChoice s c) k with h | h | h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h])
  · exact .inl (by rw [← CrossingCircle.mk_crossing_slotSmoothing, h])
  · exact .inr (by rw [← CrossingCircle.mk_crossing_slotSmoothing, h])

/-- On alternating `D`, `#(D.circlesAt (fun _ ↦ true) c) = 2` iff opposite under-slots at `c` lie
in distinct faces of `D`. -/
theorem IsAlternating.card_circlesAt_true_eq_two_iff {D : PDCode n}
    (hAlt : D.IsAlternating) (c : Fin n) :
    #(D.circlesAt (fun _ ↦ true) c) = 2 ↔
      (if D.overPair c then D.face (D.crossing c 0) ≠ D.face (D.crossing c 2)
        else D.face (D.crossing c 1) ≠ D.face (D.crossing c 3)) := by
  cases ho : D.overPair c
  · simp only [Bool.false_eq_true, ↓reduceIte, circlesAt_eq_pair_one_three, card_pair_eq_two_iff]
    exact not_congr (hAlt.crossingCircle_mk_eq_mk_iff_face_eq false c (by simp [ho]) (by simp [ho]))
  · simp only [↓reduceIte, card_circlesAt_eq_two_iff]
    exact not_congr (hAlt.crossingCircle_mk_eq_mk_iff_face_eq false c (by simp [ho]) (by simp [ho]))

/-- On alternating `D`, `#(D.circlesAt (fun _ ↦ false) c) = 2` iff opposite over-slots at `c` lie
in distinct faces of `D`. -/
theorem IsAlternating.card_circlesAt_false_eq_two_iff {D : PDCode n}
    (hAlt : D.IsAlternating) (c : Fin n) :
    #(D.circlesAt (fun _ ↦ false) c) = 2 ↔
      (if D.overPair c then D.face (D.crossing c 1) ≠ D.face (D.crossing c 3)
        else D.face (D.crossing c 0) ≠ D.face (D.crossing c 2)) := by
  cases ho : D.overPair c
  · simp only [Bool.false_eq_true, ↓reduceIte, card_circlesAt_eq_two_iff]
    exact not_congr (hAlt.crossingCircle_mk_eq_mk_iff_face_eq true c (by simp [ho]) (by simp [ho]))
  · simp only [↓reduceIte, circlesAt_eq_pair_one_three, card_pair_eq_two_iff]
    exact not_congr (hAlt.crossingCircle_mk_eq_mk_iff_face_eq true c (by simp [ho]) (by simp [ho]))

/-- **Adequacy equivalence on alternating diagrams**: an alternating PD-code `D` is adequate if and
only if `D` is reduced. -/
theorem IsAlternating.isAdequate_iff_isReduced {D : PDCode n} (hAlt : D.IsAlternating) :
    D.IsAdequate ↔ D.IsReduced := by
  rw [isAdequate_iff, isPlusAdequate_iff, isMinusAdequate_iff, isReduced_iff, ← forall_and]
  refine forall_congr' fun c ↦ ?_
  rw [hAlt.card_circlesAt_true_eq_two_iff c, hAlt.card_circlesAt_false_eq_two_iff c,
    isNugatoryCrossing_iff, not_or]
  cases D.overPair c <;> simp [and_comm]

/-- **Kauffman–Murasugi–Thistlethwaite spread theorem**: if `D : PDCode n` is alternating, reduced,
planar, has `c₀(D) = 0`, and `Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1`, then
`D.kauffmanSpread = 4 * n`. -/
theorem IsAlternating.kauffmanSpread_eq_four_mul {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1) :
    D.kauffmanSpread = 4 * n := by
  by_cases hn : n = 0
  · subst hn
    rw [kauffmanSpread_eq_zero_of_componentCount_eq_zero (by simp [componentCount_eq, hc₀]),
      Nat.mul_zero]
  · have hc_pos : 0 < D.componentCount := D.componentCount_pos hn
    have hAdq : D.IsAdequate := hAlt.isAdequate_iff_isReduced.mpr hRed
    have : Nonempty D.toPermutationTriple.MonodromyOrbit := ⟨Quotient.mk'' ⟨0, by omega⟩⟩
    have hcard_pos : 0 < Nat.card D.toPermutationTriple.MonodromyOrbit := Nat.card_pos
    have hcard_one : Nat.card D.toPermutationTriple.MonodromyOrbit = 1 := by omega
    have hsum := (hAlt.isPlanar_iff_allALoopCount_add_allBLoopCount_eq).mp hPlan
    rw [hcard_one, hc₀] at hsum; rw [hAdq.kauffmanSpread_eq hc_pos]; omega

/-- Specialization of `IsAlternating.kauffmanSpread_eq_four_mul` taking
`n ≠ 0 → D.toPermutationTriple.IsConnected`. -/
theorem IsAlternating.kauffmanSpread_eq_four_mul_of_isConnected {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0) (hConn : n ≠ 0 → D.toPermutationTriple.IsConnected) :
    D.kauffmanSpread = 4 * n := by
  refine hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ ?_
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty D.toPermutationTriple.MonodromyOrbit := ⟨Quotient.ind fun x ↦ x.elim0⟩
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le 1
  · have := (hConn hn).isPretransitive
    have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
    rw [MulAction.card_orbitRelQuotient_eq_one]

/-- **KMT Jones $T$-spread theorem**: for any orientation `E` of connected reduced planar
alternating `D` (`c₀(D) = 0`), `E.jonesSpread = 2 * n`. -/
theorem IsAlternating.jonesSpread_eq_two_mul {D : PDCode n}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1)
    (E : OrientedPDCode n) (hE : E.toPDCode = D) : E.jonesSpread = 2 * n := by
  have h2 := E.kauffmanSpread_toPDCode
  rw [hE, hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn] at h2; omega

/-- **KMT crossing-minimality theorem (connected diagram class)**: connected reduced planar
alternating `D` (`c₀(D) = 0`) minimizes crossings among `D' ∼_R D` with `c_gr(D') + c₀(D') ≤ 1`. -/
theorem IsAlternating.le_crossing_of_reidemeisterEquiv_of_monodromyOrbit_add_le_one
    {D : PDCode n} {D' : PDCode m}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0)
    (hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1)
    (hEq : ReidemeisterEquiv D D')
    (hD' : Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1) :
    n ≤ m := by
  have h1 := hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn
  have h2 := hEq.kauffmanSpread_eq
  have h3 := kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hD'; omega

/-- **KMT knot crossing-minimality theorem (unoriented)**: reduced planar alternating `D` with
`c₀(D) = 0` and `D.componentCount ≤ 1` minimizes crossings across its `ReidemeisterEquiv` class. -/
theorem IsAlternating.le_crossing_of_reidemeisterEquiv_of_componentCount_le_one
    {D : PDCode n} {D' : PDCode m}
    (hAlt : D.IsAlternating) (hRed : D.IsReduced) (hPlan : D.IsPlanar)
    (hc₀ : D.crossinglessComponentCount = 0) (hc : D.componentCount ≤ 1)
    (hEq : ReidemeisterEquiv D D') : n ≤ m := by
  have hConn : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1 := by
    have hmono := card_monodromyOrbit_le_crossingComponentCount D
    rw [componentCount_eq] at hc; omega
  have hc' : D'.componentCount ≤ 1 := hEq.componentCount_eq ▸ hc
  have h1 := hAlt.kauffmanSpread_eq_four_mul hRed hPlan hc₀ hConn
  have h2 := hEq.kauffmanSpread_eq
  have h3 := kauffmanSpread_le_four_mul_of_componentCount_le_one hc'; omega
end TuraevTaitAndKMT
end PDCode
namespace OrientedPDCode
/-- **KMT knot crossing-minimality theorem (oriented)**: if `E : OrientedPDCode n` has reduced
planar alternating `E.toPDCode`, `c₀(E) = 0`, and `E.componentCount ≤ 1`, every `E' ∼_R E` has
`n ≤ m`. -/
theorem le_crossing_of_reidemeisterEquiv_of_isAlternating {n m : ℕ}
    {E : OrientedPDCode n} {E' : OrientedPDCode m}
    (hAlt : E.toPDCode.IsAlternating) (hRed : E.toPDCode.IsReduced)
    (hPlan : E.toPDCode.IsPlanar) (hc₀ : E.crossinglessComponentCount = 0)
    (hc : E.componentCount ≤ 1) (hEq : ReidemeisterEquiv E E') : n ≤ m :=
  hAlt.le_crossing_of_reidemeisterEquiv_of_componentCount_le_one hRed hPlan hc₀ hc hEq.toPDCode
end OrientedPDCode
private def trefoilFaceForest : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
  [((0, 0), (2, 2)), ((1, 0), (0, 2)), ((2, 0), (1, 2)),
    ((1, 1), (2, 1)), ((0, 1), (1, 1)),
    ((2, 3), (1, 3)), ((0, 3), (2, 3))]

private theorem trefoilFaceForest_isForest : trefoilFaceForest.IsSwapForest := by
  simp [trefoilFaceForest, Equiv.swap_apply_def]

private theorem trefoilFaceSlotPerm_eq_prod_swap :
    rightHandedTrefoilArcPair.val *
        (Equiv.prodCongrRight fun _ : Fin 3 ↦ finRotate 4) =
      (trefoilFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
  apply Equiv.ext
  rintro ⟨i, slot⟩
  fin_cases i <;> fin_cases slot <;>
    simp [trefoilFaceForest, Equiv.swap_apply_def, finRotate_apply]

/-- The underlying `4`-valent graph of `rightHandedTrefoilPDCode` has `5` faces (`3 + 2`). -/
@[simp]
theorem faceCount_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.faceCount = 5 := by
  have hface :
      rightHandedTrefoilPDCode.toPDCode.facePerm =
        (PDCode.crossingSlotEquiv 3).permCongr
          (trefoilFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    rw [PDCode.facePerm_def, PDCode.crossingRotation_def, rightHandedTrefoilPDCode_halfEdge]
    change rightHandedTrefoilPDCode.toPDCode.edgePair.val *
        (PDCode.crossingSlotEquiv 3).permCongr
          (Equiv.prodCongrRight fun _ : Fin 3 ↦ finRotate 4) = _
    have hedge :
        rightHandedTrefoilPDCode.toPDCode.edgePair.val =
          (PDCode.crossingSlotEquiv 3).permCongr rightHandedTrefoilArcPair.val := by
      apply Equiv.ext
      intro h
      obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective h
      simpa using rightHandedTrefoilPDCode_edgePair_apply i s
    rw [hedge, ← Equiv.permCongr_mul, trefoilFaceSlotPerm_eq_prod_swap]
  rw [PDCode.faceCount_def, hface, Equiv.orbitCount_permCongr]
  have hcount := trefoilFaceForest_isForest.orbitCount_add_length
  norm_num [trefoilFaceForest] at hcount ⊢
  omega

/-- The underlying permutation triple of `rightHandedTrefoilPDCode` is connected. -/
theorem isConnected_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.toPermutationTriple.IsConnected := by
  let D := rightHandedTrefoilPDCode.toPDCode
  have hrot : D.crossingRotation ∈ D.toPermutationTriple.monodromyGroup :=
    D.crossingRotation_mem_monodromyGroup
  have hep : D.edgePair.val ∈ D.toPermutationTriple.monodromyGroup :=
    D.edgePair_mem_monodromyGroup
  have hreach (p : Fin 3 × Fin 4) :
      PDCode.crossingSlotEquiv 3 p ∈
        MulAction.orbit D.toPermutationTriple.monodromyGroup
          (PDCode.crossingSlotEquiv 3 (0, 0)) := by
    rcases p with ⟨i, s⟩
    let r : D.toPermutationTriple.monodromyGroup := ⟨D.crossingRotation, hrot⟩
    let e : D.toPermutationTriple.monodromyGroup := ⟨D.edgePair.val, hep⟩
    let g : D.toPermutationTriple.monodromyGroup :=
      if i = 0 then r ^ s.val
      else if i = 1 then r ^ s.val * e * r ^ 3
      else r ^ (s.val + 1) * e
    refine ⟨g, ?_⟩
    have hrot_apply (j : Fin 3) (t : Fin 4) :
        D.crossingRotation (PDCode.crossingSlotEquiv 3 (j, t)) =
          PDCode.crossingSlotEquiv 3 (j, t + 1) := by
      simpa [D] using D.crossingRotation_crossing j t
    have hep_apply (j : Fin 3) (t : Fin 4) :
        D.edgePair.val (PDCode.crossingSlotEquiv 3 (j, t)) =
          PDCode.crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (j, t)) :=
      rightHandedTrefoilPDCode_edgePair_apply j t
    fin_cases i <;> fin_cases s <;>
      simp [g, r, e, Subgroup.mk_smul, Perm.smul_def, pow_succ, Perm.mul_apply,
        hrot_apply, hep_apply]
  refine PermutationTriple.isConnected_iff.mpr ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
  obtain ⟨q, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective y
  exact MulAction.mem_orbit_trans (hreach q) (MulAction.mem_orbit_symm.mp (hreach p))

/-- The standard three-crossing right-handed trefoil diagram `rightHandedTrefoilPDCode`
is planar. -/
@[simp]
theorem isPlanar_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected isConnected_rightHandedTrefoilPDCode,
    faceCount_rightHandedTrefoilPDCode]

/-- The mirror (left-handed trefoil) diagram `rightHandedTrefoilPDCode.mirror` is planar. -/
theorem isPlanar_mirror_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar := by
  simp

namespace PDCode
section Witnesses
/-- The standard `3`-crossing right-handed trefoil PD-code is alternating. -/
theorem isAlternating_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.IsAlternating := by
  rw [isAlternating_iff]; intro h; obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 3).surjective h
  have hcr (j : Fin 3) (t : Fin 4) :
      rightHandedTrefoilPDCode.toPDCode.crossing j t = crossingSlotEquiv 3 (j, t) := by
    simp [crossing_apply]
  change rightHandedTrefoilPDCode.toPDCode.halfEdgeIsOver (rightHandedTrefoilPDCode.edgePair.val _)
    = !rightHandedTrefoilPDCode.toPDCode.halfEdgeIsOver _
  rw [rightHandedTrefoilPDCode_edgePair_apply, ← hcr, ← hcr, halfEdgeIsOver_crossing,
    halfEdgeIsOver_crossing, isOver_def, isOver_def, rightHandedTrefoilPDCode_overPair,
    rightHandedTrefoilPDCode_overPair]
  fin_cases i <;> fin_cases s <;> simp

/-- The standard `3`-crossing right-handed trefoil PD-code is reduced. -/
theorem isReduced_rightHandedTrefoilPDCode : rightHandedTrefoilPDCode.toPDCode.IsReduced :=
  isAlternating_rightHandedTrefoilPDCode.isAdequate_iff_isReduced.mp
    isAdequate_rightHandedTrefoilPDCode

/-- The standard `3`-crossing right-handed trefoil PD-code has Kauffman bracket spread `12`. -/
@[simp] theorem kauffmanSpread_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.toPDCode.kauffmanSpread = 12 := by
  have hle : Nat.card rightHandedTrefoilPDCode.toPDCode.toPermutationTriple.MonodromyOrbit ≤ 1 := by
    have hmono := card_monodromyOrbit_le_crossingComponentCount rightHandedTrefoilPDCode.toPDCode
    have hcc := rightHandedTrefoilPDCode_componentCount
    rw [componentCount_eq, rightHandedTrefoilPDCode_crossinglessComponentCount] at hcc; omega
  exact isAlternating_rightHandedTrefoilPDCode.kauffmanSpread_eq_four_mul
    isReduced_rightHandedTrefoilPDCode isPlanar_rightHandedTrefoilPDCode
    rightHandedTrefoilPDCode_crossinglessComponentCount hle

/-- The `1`-crossing kink `PDCode.kink` is alternating. -/
theorem isAlternating_kink : kink.IsAlternating := by
  rw [isAlternating_iff]; intro h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv 1).surjective h
  rw [kink_edgePair_apply, ← kink_crossing, ← kink_crossing, halfEdgeIsOver_crossing,
    halfEdgeIsOver_crossing, isOver_def, isOver_def, kink_overPair, slotSmoothing_true]
  fin_cases i; fin_cases s <;> decide

/-- The unique crossing `0` of `PDCode.kink` is nugatory (`face (0, 1) = face (0, 3)`). -/
theorem isNugatoryCrossing_kink : kink.IsNugatoryCrossing 0 := by
  rw [isNugatoryCrossing_iff]; right; rw [face_eq_face_iff, kink_crossing, kink_crossing]
  have hrot (s : Fin 4) :
      kink.crossingRotation (crossingSlotEquiv 1 (0, s)) = crossingSlotEquiv 1 (0, s + 1) := by
    simpa [kink_crossing] using kink.crossingRotation_crossing 0 s
  refine ⟨1, ?_⟩
  change kink.facePerm (crossingSlotEquiv 1 (0, 1)) = crossingSlotEquiv 1 (0, 3)
  rw [facePerm_apply, hrot, kink_edgePair_apply, slotSmoothing_true]
  exact congrArg (crossingSlotEquiv 1) (Prod.ext rfl (by decide))

/-- The `1`-crossing kink `PDCode.kink` is not reduced. -/
theorem not_isReduced_kink : ¬ kink.IsReduced := fun h ↦ h 0 isNugatoryCrossing_kink

/-- Sharpness of reducedness in KMT: `PDCode.kink` has `kauffmanSpread < 4 * 1`. -/
theorem kauffmanSpread_kink_lt_four : kink.kauffmanSpread < 4 * 1 := by simp

/-- The `2`-crossing Reidemeister-II clasp `twoCircleClasp b` is non-alternating. -/
theorem not_isAlternating_twoCircleClasp (b : Bool) : ¬ (twoCircleClasp b).IsAlternating := by
  rw [isAlternating_iff]; push Not; refine ⟨crossingSlotEquiv 2 (0, 0), ?_⟩
  have hcr (i : Fin 2) (s : Fin 4) :
      (twoCircleClasp b).crossing i s = crossingSlotEquiv 2 (i, s) := by simp [crossing_apply]
  have hep : (twoCircleClasp b).edgePair.val (crossingSlotEquiv 2 (0, 0)) =
      crossingSlotEquiv 2 (1, 3) := by
    rw [twoCircleClasp_edgePair_val, permCongr_apply, symm_apply_apply]
    exact congrArg (crossingSlotEquiv 2) (by decide)
  rw [hep, ← hcr 1 3, ← hcr 0 0, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing,
    isOver_def, isOver_def, twoCircleClasp_overPair, twoCircleClasp_overPair]
  cases b <;> decide
end Witnesses
end PDCode
namespace OrientedPDCode
/-- The standard `3`-crossing right-handed trefoil PD-code has Jones $T$-spread `6`. -/
@[simp] theorem jonesSpread_rightHandedTrefoilPDCode :
    rightHandedTrefoilPDCode.jonesSpread = 6 := by
  have h := rightHandedTrefoilPDCode.kauffmanSpread_toPDCode
  rw [PDCode.kauffmanSpread_rightHandedTrefoilPDCode] at h; omega

/-- The arc-matching involution on `Fin 4 × Fin 4` defining `toroidalGridLink`: slot `0` at
crossing `c` pairs with `(c + 1, 1)` and slot `2` at crossing `c` pairs with `(c + 1, 3)`. -/
def toroidalMatchingPerm : Perm (Fin 4 × Fin 4) :=
  let f : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p ↦ match p.2 with
    | 0 => (p.1 + 1, 1) | 1 => (p.1 - 1, 0) | 2 => (p.1 + 1, 3) | 3 => (p.1 - 1, 2)
  ⟨f, f, by decide, by decide⟩

/-- Definitional unfolding of `TauCeti.OrientedPDCode.toroidalMatchingPerm`. -/
theorem toroidalMatchingPerm_def (p : Fin 4 × Fin 4) :
    toroidalMatchingPerm p = match p.2 with
      | 0 => (p.1 + 1, 1) | 1 => (p.1 - 1, 0) | 2 => (p.1 + 1, 3) | 3 => (p.1 - 1, 2) := (rfl)

/-- `toroidalMatchingPerm` is an involution (`symm = id`). -/
@[simp] theorem toroidalMatchingPerm_symm :
    toroidalMatchingPerm.symm = toroidalMatchingPerm := (rfl)

/-- Evaluating `toroidalMatchingPerm` on slot `0` at crossing `c`. -/
@[simp] theorem toroidalMatchingPerm_zero (c : Fin 4) :
    toroidalMatchingPerm (c, 0) = (c + 1, 1) := (rfl)

/-- Evaluating `toroidalMatchingPerm` on slot `1` at crossing `c`. -/
@[simp] theorem toroidalMatchingPerm_one (c : Fin 4) :
    toroidalMatchingPerm (c, 1) = (c - 1, 0) := (rfl)

/-- Evaluating `toroidalMatchingPerm` on slot `2` at crossing `c`. -/
@[simp] theorem toroidalMatchingPerm_two (c : Fin 4) :
    toroidalMatchingPerm (c, 2) = (c + 1, 3) := (rfl)

/-- Evaluating `toroidalMatchingPerm` on slot `3` at crossing `c`. -/
@[simp] theorem toroidalMatchingPerm_three (c : Fin 4) :
    toroidalMatchingPerm (c, 3) = (c - 1, 2) := (rfl)

/-- The $4$-crossing $2 \times 2$ toroidal grid link $\vec{T}_{2,2}$: connected, alternating, and
reduced (adequate), yet non-planar ($F = 4 < 6$, $s_A = s_B = 2$, spread $12 < 16$). -/
def toroidalGridLink : OrientedPDCode 4 where
  halfEdge := 1
  edgePair := PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
    (PerfectMatching.mk toroidalMatchingPerm (by decide) (by decide))
  crossinglessComponentCount := 0
  overPair _ := false
  orientation h := let s := ((PDCode.crossingSlotEquiv 4).symm h).2; decide (s = 0 ∨ s = 3)
  orientation_edgePair h := by
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
    rw [PerfectMatching.congr_val_apply]; simp only [symm_apply_apply, PerfectMatching.val_mk]
    fin_cases c <;> fin_cases s <;> decide
  orientation_oppositeCrossingSlot _ s := by
    simp only [Perm.coe_one, id_eq, symm_apply_apply, PDCode.oppositeCrossingSlot_apply]
    fin_cases s <;> decide
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The half-edge permutation of `toroidalGridLink` is the identity. -/
@[simp] theorem halfEdge_toroidalGridLink : toroidalGridLink.halfEdge = 1 := (rfl)

/-- `toroidalGridLink` has zero crossing-free circle components. -/
@[simp] theorem crossinglessComponentCount_toroidalGridLink :
    toroidalGridLink.crossinglessComponentCount = 0 := (rfl)

/-- At every crossing of `toroidalGridLink`, `overPair` is `false` (slots `0` and `2` are over). -/
@[simp] theorem overPair_toroidalGridLink (c : Fin 4) : toroidalGridLink.overPair c = false := (rfl)

/-- The crossing-free circle orientation multiset of `toroidalGridLink` is empty. -/
@[simp] theorem crossinglessComponents_toroidalGridLink :
    toroidalGridLink.crossinglessComponents = 0 := (rfl)

/-- Slot `s` at crossing `c` of `toroidalGridLink` is outgoing iff `s = 0` or `s = 3`. -/
@[simp] theorem orientation_toroidalGridLink (c : Fin 4) (s : Fin 4) :
    toroidalGridLink.orientation (PDCode.crossingSlotEquiv 4 (c, s)) = decide (s = 0 ∨ s = 3) := by
  change decide (((PDCode.crossingSlotEquiv 4).symm _).2 = _ ∨
    ((PDCode.crossingSlotEquiv 4).symm _).2 = _) = _; rw [symm_apply_apply]

/-- Arc pairing of `toroidalGridLink` at crossing `c` and slot `s` via `toroidalMatchingPerm`. -/
@[simp] theorem edgePair_toroidalGridLink (c : Fin 4) (s : Fin 4) :
    toroidalGridLink.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (toroidalMatchingPerm (c, s)) := by
  simp [toroidalGridLink, PerfectMatching.congr_val]

private theorem crossing_toroidalGridLink (c : Fin 4) (s : Fin 4) :
    toroidalGridLink.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) := by
  simp [PDCode.crossing_apply]

/-- The crossing graph of `toroidalGridLink` is connected. -/
theorem isConnected_toroidalGridLink :
    toroidalGridLink.toPDCode.toPermutationTriple.IsConnected := by
  let D := toroidalGridLink.toPDCode
  have hrot : D.crossingRotation ∈ D.toPermutationTriple.monodromyGroup :=
    D.crossingRotation_mem_monodromyGroup
  have hep : D.edgePair.val ∈ D.toPermutationTriple.monodromyGroup :=
    D.edgePair_mem_monodromyGroup
  have hr (j : Fin 4) (t : Fin 4) : D.crossingRotation (PDCode.crossingSlotEquiv 4 (j, t)) =
      PDCode.crossingSlotEquiv 4 (j, t + 1) := by simpa [D] using D.crossingRotation_crossing j t
  have he (j : Fin 4) (t : Fin 4) : D.edgePair.val (PDCode.crossingSlotEquiv 4 (j, t)) =
      PDCode.crossingSlotEquiv 4 (toroidalMatchingPerm (j, t)) := edgePair_toroidalGridLink j t
  have hreach (p : Fin 4 × Fin 4) : PDCode.crossingSlotEquiv 4 p ∈
      MulAction.orbit D.toPermutationTriple.monodromyGroup (PDCode.crossingSlotEquiv 4 (0, 0)) := by
    let r : D.toPermutationTriple.monodromyGroup := ⟨D.crossingRotation, hrot⟩
    let step : D.toPermutationTriple.monodromyGroup := r ^ 3 * ⟨D.edgePair.val, hep⟩
    refine ⟨r ^ p.2.val * step ^ p.1.val, ?_⟩
    rcases p with ⟨c, s⟩; fin_cases c <;> fin_cases s <;>
      simp [r, step, Subgroup.mk_smul, Perm.smul_def, pow_succ, Perm.mul_apply, hr, he]
  refine PermutationTriple.isConnected_iff.mpr ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective x
  obtain ⟨q, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective y
  exact MulAction.mem_orbit_trans (hreach q) (MulAction.mem_orbit_symm.mp (hreach p))

/-- `toroidalGridLink` is alternating. -/
theorem isAlternating_toroidalGridLink : toroidalGridLink.toPDCode.IsAlternating := by
  rw [PDCode.isAlternating_iff]; intro h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  rw [edgePair_toroidalGridLink, ← crossing_toroidalGridLink, ← crossing_toroidalGridLink,
    PDCode.halfEdgeIsOver_crossing, PDCode.halfEdgeIsOver_crossing,
    PDCode.isOver_def, PDCode.isOver_def, overPair_toroidalGridLink, overPair_toroidalGridLink]
  fin_cases c <;> fin_cases s <;> decide

private def toroidalFaceRelabel : Perm (Fin 4 × Fin 4) :=
  ⟨fun p ↦ match p.1 with
    | 0 => (0 - p.2, 0) | 1 => (0 - p.2, 2)
    | 2 => (p.2, if p.2.val % 2 = 0 then 1 else 3) | 3 => (p.2, if p.2.val % 2 = 0 then 3 else 1),
   fun q ↦ match q.2 with
    | 0 => (0, 0 - q.1) | 2 => (1, 0 - q.1)
    | 1 => (if q.1.val % 2 = 0 then 2 else 3, q.1) | 3 => (if q.1.val % 2 = 1 then 2 else 3, q.1),
   by decide, by decide⟩

private theorem facePerm_toroidalGridLink_eq :
    toroidalGridLink.toPDCode.facePerm =
      (PDCode.crossingSlotEquiv 4).permCongr
        (toroidalFaceRelabel.permCongr (prodCongrRight fun _ : Fin 4 ↦ finRotate 4)) := by
  have hlocal : toroidalMatchingPerm * prodCongrRight (fun _ : Fin 4 ↦ finRotate 4) =
      toroidalFaceRelabel.permCongr (prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by decide
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  have hr : toroidalGridLink.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (c, s + 1) := by
    simpa using toroidalGridLink.toPDCode.crossingRotation_crossing c s
  rw [PDCode.facePerm_apply, hr, edgePair_toroidalGridLink, permCongr_apply, symm_apply_apply,
    ← hlocal, Perm.mul_apply, prodCongrRight_apply, finRotate_apply]

/-- `toroidalGridLink` has `4` faces (`F = 4 < 4 + 2 = 6`). -/
@[simp] theorem faceCount_toroidalGridLink : toroidalGridLink.toPDCode.faceCount = 4 := by
  rw [PDCode.faceCount_def, facePerm_toroidalGridLink_eq, orbitCount_permCongr,
    orbitCount_permCongr, orbitCount_prodCongrRight_const, orbitCount_finRotate]; simp

/-- `toroidalGridLink` is non-planar (`F = 4 ≠ 6`). -/
theorem not_isPlanar_toroidalGridLink : ¬ toroidalGridLink.toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected isConnected_toroidalGridLink,
    faceCount_toroidalGridLink]; decide

/-- `toroidalGridLink` is reduced (no crossing has two opposite corners on the same face). -/
theorem isReduced_toroidalGridLink : toroidalGridLink.toPDCode.IsReduced := by
  rw [PDCode.isReduced_iff]; intro c hc
  rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff,
    crossing_toroidalGridLink, crossing_toroidalGridLink, crossing_toroidalGridLink,
    crossing_toroidalGridLink, facePerm_toroidalGridLink_eq, sameCycle_permCongr,
    sameCycle_permCongr] at hc
  let rot4 : Perm (Fin 4 × Fin 4) := prodCongrRight fun _ : Fin 4 ↦ finRotate 4
  have hfst {p q : Fin 4 × Fin 4} (h : rot4.SameCycle p q) : p.1 = q.1 := by
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; clear h
    induction k with
    | zero => rfl | succ _ ih => rw [pow_succ', Perm.mul_apply, prodCongrRight_apply, ih]
  have hpull {p q : Fin 4 × Fin 4} (h : (toroidalFaceRelabel.permCongr rot4).SameCycle p q) :
      (toroidalFaceRelabel.symm p).1 = (toroidalFaceRelabel.symm q).1 :=
    hfst ((sameCycle_permCongr rot4 toroidalFaceRelabel).mp (by simpa [apply_symm_apply] using h))
  rcases hc with h | h <;> (have := hpull h; revert c this; decide)

/-- `toroidalGridLink` is adequate. -/
theorem isAdequate_toroidalGridLink : toroidalGridLink.toPDCode.IsAdequate :=
  isAlternating_toroidalGridLink.isAdequate_iff_isReduced.mpr isReduced_toroidalGridLink

private def toroidalStateARelabel : Perm (Fin 4 × Fin 4) :=
  ⟨fun p ↦ match p.1 with
    | 0 => (p.2, if p.2.val % 2 = 0 then 0 else 2)
    | 1 => (p.2 + 1, if p.2.val % 2 = 0 then 0 else 2)
    | 2 => (0 - p.2, if p.2.val % 2 = 0 then 1 else 3)
    | 3 => (1 - p.2, if p.2.val % 2 = 0 then 1 else 3),
   fun q ↦ match q.2 with
    | 0 => (if q.1.val % 2 = 0 then 0 else 1, if q.1.val % 2 = 0 then q.1 else q.1 - 1)
    | 2 => (if q.1.val % 2 = 1 then 0 else 1, if q.1.val % 2 = 1 then q.1 else q.1 - 1)
    | 1 => (if q.1.val % 2 = 0 then 2 else 3, if q.1.val % 2 = 0 then 0 - q.1 else 1 - q.1)
    | 3 => (if q.1.val % 2 = 1 then 2 else 3, if q.1.val % 2 = 1 then 0 - q.1 else 1 - q.1),
   by decide, by decide⟩

/-- The all-`A` smoothing of `toroidalGridLink` has `2` circles (`s_A = 2`). -/
@[simp] theorem allALoopCount_toroidalGridLink :
    toroidalGridLink.toPDCode.allALoopCount = 2 := by
  have hlocal : prodCongrRight (fun _ : Fin 4 ↦ PDCode.slotSmoothing false) * toroidalMatchingPerm =
      toroidalStateARelabel.permCongr (prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by
    simp only [PDCode.slotSmoothing_false]; decide
  have hstate : toroidalGridLink.toPDCode.statePerm (fun _ ↦ true) =
      (PDCode.crossingSlotEquiv 4).permCongr
        (toroidalStateARelabel.permCongr (prodCongrRight fun _ : Fin 4 ↦ finRotate 4)) :=
    Equiv.ext fun h ↦ by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
      rw [PDCode.statePerm_apply, edgePair_toroidalGridLink, permCongr_apply, symm_apply_apply,
        ← hlocal, Perm.mul_apply, prodCongrRight_apply]
      obtain ⟨c', s'⟩ := toroidalMatchingPerm (c, s)
      have hch : toroidalGridLink.toPDCode.smoothingChoice (fun _ ↦ true) c' = false := by
        rw [PDCode.smoothingChoice_of_true _ (rfl : (fun _ : Fin 4 ↦ true) c' = true),
          overPair_toroidalGridLink]
      simpa only [halfEdge_toroidalGridLink, Perm.coe_one, id_eq, crossing_toroidalGridLink, hch]
        using toroidalGridLink.toPDCode.smoothingTurn_crossing
          (toroidalGridLink.toPDCode.smoothingChoice (fun _ ↦ true)) c' s'
  rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def, hstate, orbitCount_permCongr,
    orbitCount_permCongr, orbitCount_prodCongrRight_const, orbitCount_finRotate]; simp

/-- The all-`B` smoothing of `toroidalGridLink` has `2` circles (`s_B = 2`). -/
@[simp] theorem allBLoopCount_toroidalGridLink :
    toroidalGridLink.toPDCode.allBLoopCount = 2 := by
  have h := isAlternating_toroidalGridLink.allALoopCount_add_allBLoopCount
  rw [allALoopCount_toroidalGridLink, faceCount_toroidalGridLink,
    crossinglessComponentCount_toroidalGridLink] at h; omega

/-- Sharpness of planarity in KMT: `toroidalGridLink` has `kauffmanSpread = 12 < 16 = 4 * 4`. -/
@[simp] theorem kauffmanSpread_toroidalGridLink :
    toroidalGridLink.toPDCode.kauffmanSpread = 12 := by
  rw [isAdequate_toroidalGridLink.kauffmanSpread_eq
    (toroidalGridLink.toPDCode.componentCount_pos (by decide)),
    allALoopCount_toroidalGridLink, allBLoopCount_toroidalGridLink]
end OrientedPDCode
end TauCeti
