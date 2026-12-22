module

public import PaperLib.KnotTheory.PDCode.Alternating
public import PaperLib.KnotTheory.PDCode.LinkingNumber.Basic
public import TauCeti.KnotTheory.BraidWord.PDCode

import PaperLib.KnotTheory.BraidWord.Planarity
import PaperLib.KnotTheory.BraidWord.StrandPerm
import PaperLib.KnotTheory.Burau.AlexanderDuality.Evaluations
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.KnotTheory.BraidWord.Alexander.Ideal
import TauCeti.KnotTheory.Markov.Closure

/-!
# Disjoint-Union Structural Laws and Hopf Link and Figure-Eight Knot Benchmarks

This module establishes the structural disjoint-union laws on `TauCeti.PDCode` (additivity of
all-`A` and all-`B` state loop counts and preservation of plus-adequacy, minus-adequacy, adequacy,
nugatory crossings, reducedness, half-edge over/under indicators, and alternation) and develops
comprehensive diagram-level benchmark suites for the positive and negative Hopf link PD-codes
(`hopfLinkPDCode` and `hopfLinkPDCode.mirror`) and the amphicheiral figure-eight knot PD-code
(`figureEightPDCode`).

## Main declarations

* `TauCeti.PDCode.allALoopCount_disjointUnion`, `TauCeti.PDCode.allBLoopCount_disjointUnion`,
  `TauCeti.PDCode.isPlusAdequate_disjointUnion_iff`,
  `TauCeti.PDCode.isMinusAdequate_disjointUnion_iff`, `TauCeti.PDCode.isAdequate_disjointUnion_iff`,
  `TauCeti.PDCode.isReduced_disjointUnion_iff`, `TauCeti.PDCode.isAlternating_disjointUnion_iff`.
* `TauCeti.OrientedPDCode.hopfLinkPDCode`: connectedness, planarity, alternation, reducedness,
  adequacy, loop/face/component counts, writhe, doubled total linking numbers,
  Kauffman/Jones spreads, Jones polynomials of
  `hopfLinkPDCode` and `hopfLinkPDCode.mirror`, pairwise oriented Reidemeister inequivalence with
  each other and `2`-component unlinks, and `2`-crossing minimality.
* `TauCeti.OrientedPDCode.figureEightPDCode`: connectedness, planarity, alternation, reducedness,
  adequacy, loop/face/component counts, writhe `0`, Jones polynomial, self-dual Kauffman brackets,
  first Alexander ideal `(-T + 3 - T⁻¹)`, oriented and unoriented amphicheirality, unconditional
  `4`-crossing minimality, and inequivalence with the unknot and both trefoils.
-/
public section
open scoped Finset LaurentPolynomial
namespace TauCeti
open BraidGroup Equiv Equiv.Perm Finset LaurentPolynomial TemperleyLieb _root_.TauCeti.KnotTheory
/-! ### Structural predicates and extremal smoothing circle counts on `PDCode.disjointUnion` -/
namespace PDCode
section DisjointUnion
variable {n m : ℕ} (D : PDCode n) (E : PDCode m)
/-- The all-`A` smoothing circle count is additive under disjoint union:
`s_A(D ⊔ E) = s_A(D) + s_A(E)`. -/
@[simp] theorem allALoopCount_disjointUnion :
    (D.disjointUnion E).allALoopCount = D.allALoopCount + E.allALoopCount := by
  simp [allALoopCount_def, Function.comp_def]

/-- The all-`B` smoothing circle count is additive under disjoint union:
`s_B(D ⊔ E) = s_B(D) + s_B(E)`. -/
@[simp] theorem allBLoopCount_disjointUnion :
    (D.disjointUnion E).allBLoopCount = D.allBLoopCount + E.allBLoopCount := by
  simp [allBLoopCount_def, Function.comp_def]

private theorem card_circlesAt_disjointUnion_castAdd_eq_two_iff
    (s : Fin (n + m) → Bool) (c : Fin n) :
    #((D.disjointUnion E).circlesAt s (Fin.castAdd m c)) = 2 ↔
      #(D.circlesAt (s ∘ Fin.castAdd m) c) = 2 := by
  rw [card_circlesAt_eq_two_iff, card_circlesAt_eq_two_iff, crossing_disjointUnion_castAdd,
    crossing_disjointUnion_castAdd, ne_eq, ne_eq,
    ← (D.disjointUnionCrossingCircleEquiv E s).apply_eq_iff_eq,
    disjointUnionCrossingCircleEquiv_mk_inl, disjointUnionCrossingCircleEquiv_mk_inl, Sum.inl.injEq]

private theorem card_circlesAt_disjointUnion_natAdd_eq_two_iff
    (s : Fin (n + m) → Bool) (c : Fin m) :
    #((D.disjointUnion E).circlesAt s (Fin.natAdd n c)) = 2 ↔
      #(E.circlesAt (s ∘ Fin.natAdd n) c) = 2 := by
  rw [card_circlesAt_eq_two_iff, card_circlesAt_eq_two_iff, crossing_disjointUnion_natAdd,
    crossing_disjointUnion_natAdd, ne_eq, ne_eq,
    ← (D.disjointUnionCrossingCircleEquiv E s).apply_eq_iff_eq,
    disjointUnionCrossingCircleEquiv_mk_inr, disjointUnionCrossingCircleEquiv_mk_inr, Sum.inr.injEq]

/-- A disjoint union of PD-codes is plus-adequate iff both summands are plus-adequate. -/
@[simp] theorem isPlusAdequate_disjointUnion_iff :
    (D.disjointUnion E).IsPlusAdequate ↔ D.IsPlusAdequate ∧ E.IsPlusAdequate := by
  rw [isPlusAdequate_iff, isPlusAdequate_iff, isPlusAdequate_iff]
  refine ⟨fun h ↦ ⟨fun c ↦ ?_, fun c ↦ ?_⟩, fun ⟨hD, hE⟩ c ↦ ?_⟩
  · exact (card_circlesAt_disjointUnion_castAdd_eq_two_iff D E (fun _ ↦ true) c).mp
      (h (Fin.castAdd m c))
  · exact (card_circlesAt_disjointUnion_natAdd_eq_two_iff D E (fun _ ↦ true) c).mp
      (h (Fin.natAdd n c))
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) c
    · exact (card_circlesAt_disjointUnion_castAdd_eq_two_iff D E (fun _ ↦ true) i).mpr (hD i)
    · exact (card_circlesAt_disjointUnion_natAdd_eq_two_iff D E (fun _ ↦ true) j).mpr (hE j)

/-- A disjoint union of PD-codes is minus-adequate iff both summands are minus-adequate. -/
@[simp] theorem isMinusAdequate_disjointUnion_iff :
    (D.disjointUnion E).IsMinusAdequate ↔ D.IsMinusAdequate ∧ E.IsMinusAdequate := by
  rw [← isPlusAdequate_mirror_iff, mirror_disjointUnion, isPlusAdequate_disjointUnion_iff,
    isPlusAdequate_mirror_iff, isPlusAdequate_mirror_iff]

/-- A disjoint union of PD-codes is adequate iff both summands are adequate. -/
@[simp] theorem isAdequate_disjointUnion_iff :
    (D.disjointUnion E).IsAdequate ↔ D.IsAdequate ∧ E.IsAdequate := by
  simp only [isAdequate_iff, isPlusAdequate_disjointUnion_iff, isMinusAdequate_disjointUnion_iff]
  tauto

/-- A crossing in the first summand of `D.disjointUnion E` is nugatory iff it is nugatory in `D`. -/
@[simp] theorem isNugatoryCrossing_disjointUnion_castAdd_iff (c : Fin n) :
    (D.disjointUnion E).IsNugatoryCrossing (Fin.castAdd m c) ↔ D.IsNugatoryCrossing c := by
  simp only [isNugatoryCrossing_iff, face_eq_face_iff, crossing_disjointUnion_castAdd,
    facePerm_disjointUnion, sameCycle_permCongr, sameCycle_sumCongr_inl]

/-- A crossing in the second summand of `D.disjointUnion E` is nugatory iff it is nugatory in
`E`. -/
@[simp] theorem isNugatoryCrossing_disjointUnion_natAdd_iff (c : Fin m) :
    (D.disjointUnion E).IsNugatoryCrossing (Fin.natAdd n c) ↔ E.IsNugatoryCrossing c := by
  simp only [isNugatoryCrossing_iff, face_eq_face_iff, crossing_disjointUnion_natAdd,
    facePerm_disjointUnion, sameCycle_permCongr, sameCycle_sumCongr_inr]

/-- A disjoint union of PD-codes is reduced iff both summands are reduced. -/
@[simp] theorem isReduced_disjointUnion_iff :
    (D.disjointUnion E).IsReduced ↔ D.IsReduced ∧ E.IsReduced := by
  rw [isReduced_iff, isReduced_iff, isReduced_iff]
  refine ⟨fun h ↦ ⟨fun c ↦ ?_, fun c ↦ ?_⟩, fun ⟨hD, hE⟩ c ↦ ?_⟩
  · simpa using h (Fin.castAdd m c)
  · simpa using h (Fin.natAdd n c)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) c
    · simpa using hD i
    · simpa using hE j

/-- The over-strand indicator on the first half-edge block of `D.disjointUnion E` agrees with
`D.halfEdgeIsOver`. -/
@[simp] theorem halfEdgeIsOver_disjointUnion_inl (h : Fin (4 * n)) :
    (D.disjointUnion E).halfEdgeIsOver (disjointUnionHalfEdgeEquiv n m (.inl h)) =
      D.halfEdgeIsOver h := by
  obtain ⟨z, rfl⟩ := D.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective z
  rw [← D.crossing_apply, ← crossing_disjointUnion_castAdd, halfEdgeIsOver_crossing,
    halfEdgeIsOver_crossing, isOver_def, isOver_def, disjointUnion_overPair_castAdd]

/-- The over-strand indicator on the second half-edge block of `D.disjointUnion E` agrees with
`E.halfEdgeIsOver`. -/
@[simp] theorem halfEdgeIsOver_disjointUnion_inr (h : Fin (4 * m)) :
    (D.disjointUnion E).halfEdgeIsOver (disjointUnionHalfEdgeEquiv n m (.inr h)) =
      E.halfEdgeIsOver h := by
  obtain ⟨z, rfl⟩ := E.halfEdge.surjective h
  obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv m).surjective z
  rw [← E.crossing_apply, ← crossing_disjointUnion_natAdd, halfEdgeIsOver_crossing,
    halfEdgeIsOver_crossing, isOver_def, isOver_def, disjointUnion_overPair_natAdd]

/-- A disjoint union of PD-codes is alternating iff both summands are alternating. -/
@[simp] theorem isAlternating_disjointUnion_iff :
    (D.disjointUnion E).IsAlternating ↔ D.IsAlternating ∧ E.IsAlternating := by
  simp only [isAlternating_iff, disjointUnion_edgePair_val]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hD, hE⟩ z ↦ ?_⟩
  · simpa [permCongr_apply] using h (disjointUnionHalfEdgeEquiv n m (.inl x))
  · simpa [permCongr_apply] using h (disjointUnionHalfEdgeEquiv n m (.inr y))
  · obtain ⟨x | y, rfl⟩ := (disjointUnionHalfEdgeEquiv n m).surjective z
    · simpa [permCongr_apply] using hD x
    · simpa [permCongr_apply] using hE y
end DisjointUnion
end PDCode
/-! ### Positive and negative Hopf link PD-codes -/
namespace OrientedPDCode
section HopfLink
private abbrev hopfWord : BraidWord 2 := [(0, 1), (0, 1)]

/-- The standard `2`-crossing oriented planar-diagram code of the positive Hopf link, obtained as
the closure of the two-strand braid word `[(0, 1), (0, 1)]` representing `σ₀² ∈ B₂`. -/
def hopfLinkPDCode : OrientedPDCode 2 :=
  BraidWord.closure (n := 2) [(0, 1), (0, 1)]

/-- Defining equation for `TauCeti.OrientedPDCode.hopfLinkPDCode`. -/
theorem hopfLinkPDCode_def :
    hopfLinkPDCode = BraidWord.closure (n := 2) [(0, 1), (0, 1)] := (rfl)

private theorem toBraid_hopfWord : hopfWord.toBraid = sigma 0 ^ (2 : ℤ) := by
  rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_nil,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq]
  simp

private theorem usesAllLevels_hopfWord : hopfWord.UsesAllLevels := by
  rw [BraidWord.usesAllLevels_iff]; decide

private theorem crossingsAt_hopfWord (p : Fin 2) : hopfWord.crossingsAt p = [0, 1] := by
  rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]
  fin_cases p <;> simp [Fin.ext_iff]

private def hopfMatchingMap : Fin 2 × Fin 4 → Fin 2 × Fin 4 := fun p ↦
  (p.1 + 1, if p.2 = 0 then 1 else if p.2 = 1 then 0 else if p.2 = 2 then 3 else 2)

private def hopfMatchingPerm : Perm (Fin 2 × Fin 4) :=
  ⟨hopfMatchingMap, hopfMatchingMap, by decide, by decide⟩

private theorem edgePair_hopfLinkPDCode :
    hopfLinkPDCode.edgePair = PerfectMatching.congr (PDCode.crossingSlotEquiv 2)
      (PerfectMatching.mk hopfMatchingPerm (by decide) (by decide)) := by
  refine hopfWord.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have hlhs := hopfWord.edgePair_closure_outgoingSlot hj
  simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
  change (PDCode.crossingSlotEquiv 2)
      ((hopfWord.nextCrossing p) j, hopfWord.incomingSlot ((hopfWord.nextCrossing p) j) p) =
    (PerfectMatching.congr (PDCode.crossingSlotEquiv 2)
      (PerfectMatching.mk hopfMatchingPerm (by decide) (by decide))).val
      ((PDCode.crossingSlotEquiv 2) (j, hopfWord.outgoingSlot j p))
  rw [PerfectMatching.congr_val_apply, symm_apply_apply, PerfectMatching.val_mk]
  have hnext (q : Fin 2) : hopfWord.nextCrossing q = swap 0 1 := by
    rw [BraidWord.nextCrossing_def, crossingsAt_hopfWord]; decide
  rw [hnext]
  have hj_cases : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hopfWord.mem_crossingsAt.mp hj with rfl | rfl
  · rw [hopfWord.outgoingSlot_strand]; rcases hj_cases with rfl | rfl <;>
      exact congrArg (PDCode.crossingSlotEquiv 2)
        (Prod.ext (by decide) (hopfWord.incomingSlot_strand _))
  · rw [hopfWord.outgoingSlot_strandSucc]; rcases hj_cases with rfl | rfl <;>
      exact congrArg (PDCode.crossingSlotEquiv 2)
        (Prod.ext (by decide) (hopfWord.incomingSlot_strandSucc _))

/-- Explicit formula for the edge-pairing involution of `hopfLinkPDCode` in crossing-slot
coordinates. -/
theorem edgePair_hopfLinkPDCode_apply (c : Fin 2) (s : Fin 4) :
    hopfLinkPDCode.edgePair.val (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2
        (c + 1, if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2) := by
  rw [edgePair_hopfLinkPDCode, PerfectMatching.congr_val_apply, symm_apply_apply,
    PerfectMatching.val_mk]
  rfl

private theorem crossing_hopfLinkPDCode (c : Fin 2) (s : Fin 4) :
    hopfLinkPDCode.crossing c s = PDCode.crossingSlotEquiv 2 (c, s) :=
  hopfWord.crossing_closure c s

private theorem overPair_hopfLinkPDCode (c : Fin 2) : hopfLinkPDCode.overPair c = true := by
  rw [hopfLinkPDCode_def, BraidWord.overPair_closure]; fin_cases c <;> decide

/-- The crossing graph of the positive Hopf link PD-code is connected. -/
theorem isConnected_hopfLinkPDCode : hopfLinkPDCode.toPDCode.toPermutationTriple.IsConnected :=
  usesAllLevels_hopfWord.isConnected_closure

/-- The crossing graph of the negative Hopf link PD-code `hopfLinkPDCode.mirror` is connected. -/
theorem isConnected_mirror_hopfLinkPDCode :
    hopfLinkPDCode.mirror.toPDCode.toPermutationTriple.IsConnected := by
  rw [mirror_toPDCode, PDCode.toPermutationTriple_mirror]
  exact isConnected_hopfLinkPDCode

/-- The positive Hopf link PD-code is planar. -/
theorem isPlanar_hopfLinkPDCode : hopfLinkPDCode.toPDCode.IsPlanar :=
  hopfWord.isPlanar_closure

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` is planar. -/
theorem isPlanar_mirror_hopfLinkPDCode : hopfLinkPDCode.mirror.toPDCode.IsPlanar := by
  rw [mirror_toPDCode, PDCode.isPlanar_mirror]
  exact isPlanar_hopfLinkPDCode

/-- The positive Hopf link PD-code is alternating. -/
theorem isAlternating_hopfLinkPDCode : hopfLinkPDCode.toPDCode.IsAlternating := by
  rw [PDCode.isAlternating_iff]; intro h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
  rw [edgePair_hopfLinkPDCode_apply, ← crossing_hopfLinkPDCode, ← crossing_hopfLinkPDCode,
    PDCode.halfEdgeIsOver_crossing, PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def,
    PDCode.isOver_def, overPair_hopfLinkPDCode, overPair_hopfLinkPDCode]
  fin_cases c <;> fin_cases s <;> decide

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` is alternating. -/
theorem isAlternating_mirror_hopfLinkPDCode : hopfLinkPDCode.mirror.toPDCode.IsAlternating := by
  rw [mirror_toPDCode, PDCode.isAlternating_mirror_iff]
  exact isAlternating_hopfLinkPDCode

private theorem facePerm_hopfLinkPDCode_eq :
    hopfLinkPDCode.toPDCode.facePerm = (PDCode.crossingSlotEquiv 2).permCongr
      (hopfMatchingPerm * prodCongrRight fun _ : Fin 2 ↦ finRotate 4) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
  have hr : hopfLinkPDCode.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 2 (c, s)) =
      PDCode.crossingSlotEquiv 2 (c, s + 1) := by
    simpa [hopfLinkPDCode_def, BraidWord.halfEdge_closure, crossing_hopfLinkPDCode] using
      hopfLinkPDCode.toPDCode.crossingRotation_crossing c s
  rw [PDCode.facePerm_apply, hr, permCongr_apply, symm_apply_apply, Perm.mul_apply,
    prodCongrRight_apply, finRotate_apply]
  exact edgePair_hopfLinkPDCode_apply c (s + 1)

/-- The positive Hopf link PD-code is reduced (has no nugatory crossings). -/
theorem isReduced_hopfLinkPDCode : hopfLinkPDCode.toPDCode.IsReduced := by
  rw [PDCode.isReduced_iff]; intro c
  rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff,
    crossing_hopfLinkPDCode, crossing_hopfLinkPDCode, crossing_hopfLinkPDCode,
    crossing_hopfLinkPDCode, facePerm_hopfLinkPDCode_eq, sameCycle_permCongr, sameCycle_permCongr]
  revert c; decide

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` is reduced. -/
theorem isReduced_mirror_hopfLinkPDCode : hopfLinkPDCode.mirror.toPDCode.IsReduced := by
  rw [mirror_toPDCode, PDCode.isReduced_mirror_iff]
  exact isReduced_hopfLinkPDCode

/-- The positive Hopf link PD-code is adequate. -/
theorem isAdequate_hopfLinkPDCode : hopfLinkPDCode.toPDCode.IsAdequate :=
  isAlternating_hopfLinkPDCode.isAdequate_iff_isReduced.mpr isReduced_hopfLinkPDCode

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` is adequate. -/
theorem isAdequate_mirror_hopfLinkPDCode : hopfLinkPDCode.mirror.toPDCode.IsAdequate := by
  rw [mirror_toPDCode, PDCode.isAdequate_mirror_iff]
  exact isAdequate_hopfLinkPDCode

/-- The positive Hopf link PD-code has no crossing-free circles. -/
@[simp] theorem crossinglessComponentCount_hopfLinkPDCode :
    hopfLinkPDCode.crossinglessComponentCount = 0 := by
  rw [hopfLinkPDCode_def, BraidWord.crossinglessComponentCount_closure, card_eq_zero,
    filter_eq_empty_iff]
  intro p _; rw [crossingsAt_hopfWord]; simp

/-- The positive Hopf link PD-code has `2` link components. -/
@[simp] theorem componentCount_hopfLinkPDCode : hopfLinkPDCode.toPDCode.componentCount = 2 := by
  change hopfWord.closure.componentCount = 2
  rw [hopfWord.componentCount_closure_eq_markov, toBraid_hopfWord,
    ← MarkovBraid.twoStrand_def, MarkovBraid.componentCount_twoStrand]
  decide

/-- The positive Hopf link PD-code has `4` planar faces. -/
@[simp] theorem faceCount_hopfLinkPDCode : hopfLinkPDCode.toPDCode.faceCount = 4 :=
  usesAllLevels_hopfWord.faceCount_closure

private def hopfStateAForest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2)), ((0, 3), (1, 3))]

/-- The all-`A` smoothing of `hopfLinkPDCode` has `2` circles (`s_A = 2`). -/
@[simp] theorem allALoopCount_hopfLinkPDCode : hopfLinkPDCode.toPDCode.allALoopCount = 2 := by
  have hfor : hopfStateAForest.IsSwapForest := by simp [hopfStateAForest, swap_apply_def]
  have hlocal : prodCongrRight (fun _ : Fin 2 ↦ PDCode.slotSmoothing true) * hopfMatchingPerm =
      (hopfStateAForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    simp only [PDCode.slotSmoothing_true, hopfStateAForest]; decide
  have hstate : hopfLinkPDCode.toPDCode.statePerm (fun _ ↦ true) =
      (PDCode.crossingSlotEquiv 2).permCongr
        (hopfStateAForest.reverse.map (Function.uncurry Equiv.swap)).prod :=
    Equiv.ext fun h ↦ by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
      rw [PDCode.statePerm_apply]
      rw [edgePair_hopfLinkPDCode_apply, permCongr_apply, symm_apply_apply, ← hlocal,
        Perm.mul_apply, prodCongrRight_apply]
      let c' : Fin 2 := c + 1
      let s' : Fin 4 := if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2
      have hch : hopfLinkPDCode.toPDCode.smoothingChoice (fun _ ↦ true) c' = true := by
        rw [PDCode.smoothingChoice_of_true _ (rfl : (fun _ : Fin 2 ↦ true) c' = true),
          overPair_hopfLinkPDCode]
      have hturn := hopfLinkPDCode.toPDCode.smoothingTurn_crossing
        (hopfLinkPDCode.toPDCode.smoothingChoice (fun _ ↦ true)) c' s'
      rw [hopfLinkPDCode_def, BraidWord.halfEdge_closure, Perm.coe_one, id_eq] at hturn
      rw [← hopfLinkPDCode_def, crossing_hopfLinkPDCode, hch] at hturn
      exact hturn
  have hcount := hfor.orbitCount_add_length
  have hlen : hopfStateAForest.length = 4 := rfl
  have hcard : Nat.card (Fin 2 × Fin 4) = 8 := by simp
  rw [hlen, hcard] at hcount
  rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def, hstate, orbitCount_permCongr,
    crossinglessComponentCount_hopfLinkPDCode]
  omega

/-- The all-`B` smoothing of `hopfLinkPDCode` has `2` circles (`s_B = 2`). -/
@[simp] theorem allBLoopCount_hopfLinkPDCode : hopfLinkPDCode.toPDCode.allBLoopCount = 2 := by
  have h := isAlternating_hopfLinkPDCode.allALoopCount_add_allBLoopCount
  rw [allALoopCount_hopfLinkPDCode, faceCount_hopfLinkPDCode,
    crossinglessComponentCount_hopfLinkPDCode] at h
  omega

/-- The positive Hopf link PD-code has writhe `2`. -/
@[simp] theorem writhe_hopfLinkPDCode : hopfLinkPDCode.writhe = 2 := by
  rw [hopfLinkPDCode_def, BraidWord.writhe_closure, toBraid_hopfWord, map_zpow, exponentSum_sigma]
  rfl

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` has writhe `-2`. -/
theorem writhe_mirror_hopfLinkPDCode : hopfLinkPDCode.mirror.writhe = -2 := by
  simp [writhe_hopfLinkPDCode]

private theorem componentPerm_hopfLinkPDCode_eq :
    hopfLinkPDCode.toPDCode.componentPerm = (PDCode.crossingSlotEquiv 2).permCongr
      (prodCongrRight (fun _ : Fin 2 ↦ PDCode.oppositeCrossingSlot) * hopfMatchingPerm) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective h
  rw [PDCode.componentPerm_apply, edgePair_hopfLinkPDCode_apply, permCongr_apply, symm_apply_apply,
    Perm.mul_apply, prodCongrRight_apply]
  let c' : Fin 2 := c + 1
  let s' : Fin 4 := if s = 0 then 1 else if s = 1 then 0 else if s = 2 then 3 else 2
  have hturn := hopfLinkPDCode.toPDCode.crossingTurn_crossing c' s'
  rw [hopfLinkPDCode_def, BraidWord.halfEdge_closure, Perm.coe_one, id_eq] at hturn
  rw [← hopfLinkPDCode_def, crossing_hopfLinkPDCode] at hturn
  exact hturn

/-- Every crossing of `hopfLinkPDCode` joins distinct link components (`totalSelfWrithe = 0`). -/
@[simp] theorem totalSelfWrithe_hopfLinkPDCode : hopfLinkPDCode.totalSelfWrithe = 0 := by
  rw [totalSelfWrithe_def]
  refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun hEq ↦ ?_
  have ho1 : hopfLinkPDCode.orientation (PDCode.crossingSlotEquiv 2 (c, 1)) = true := by
    simpa [hopfLinkPDCode_def] using hopfWord.orientation_closure c 1
  have ho2 : hopfLinkPDCode.orientation (PDCode.crossingSlotEquiv 2 (c, 2)) = true := by
    simpa [hopfLinkPDCode_def] using hopfWord.orientation_closure c 2
  have hov : hopfLinkPDCode.overComponent c =
      hopfLinkPDCode.componentOfOutgoing ⟨PDCode.crossingSlotEquiv 2 (c, 1), ho1⟩ := by
    rw [← hopfLinkPDCode.componentOfHalfEdge_crossing_of_isOver (s := 1)
      (by rw [PDCode.isOver_def, overPair_hopfLinkPDCode]; decide),
      crossing_hopfLinkPDCode, hopfLinkPDCode.componentOfHalfEdge_of_orientation_true ho1]
  have hun : hopfLinkPDCode.underComponent c =
      hopfLinkPDCode.componentOfOutgoing ⟨PDCode.crossingSlotEquiv 2 (c, 2), ho2⟩ := by
    rw [← hopfLinkPDCode.componentOfHalfEdge_crossing_of_isOver_eq_false (s := 2)
      (by rw [PDCode.isOver_def, overPair_hopfLinkPDCode]; decide),
      crossing_hopfLinkPDCode, hopfLinkPDCode.componentOfHalfEdge_of_orientation_true ho2]
  rw [hov, hun, componentOfOutgoing_eq_iff] at hEq
  have hsc : hopfLinkPDCode.toPDCode.componentPerm.SameCycle
      (PDCode.crossingSlotEquiv 2 (c, 1)) (PDCode.crossingSlotEquiv 2 (c, 2)) := by
    obtain ⟨m, hm⟩ := hEq.exists_nat_pow_eq
    have hpow : ∀ r : ℕ, ((hopfLinkPDCode.componentPermOutgoing ^ r)
        ⟨PDCode.crossingSlotEquiv 2 (c, 1), ho1⟩).val =
        (hopfLinkPDCode.toPDCode.componentPerm ^ r) (PDCode.crossingSlotEquiv 2 (c, 1)) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', Perm.mul_apply, componentPermOutgoing_apply]
        dsimp only; rw [pow_succ', Perm.mul_apply, ih]
    exact ⟨m, by rw [zpow_natCast, ← hpow m, hm]⟩
  rw [componentPerm_hopfLinkPDCode_eq, sameCycle_permCongr,
    PDCode.oppositeCrossingSlot_eq_swap_mul_swap] at hsc
  clear hov hun hEq ho1 ho2
  revert c hsc; decide

/-- The positive Hopf link PD-code has doubled total linking number `2` (linking number `+1`). -/
@[simp] theorem doubledTotalLinkingNumber_hopfLinkPDCode :
    hopfLinkPDCode.doubledTotalLinkingNumber = 2 := by
  have h := hopfLinkPDCode.writhe_eq_totalSelfWrithe_add_doubledTotalLinkingNumber
  rw [writhe_hopfLinkPDCode, totalSelfWrithe_hopfLinkPDCode, zero_add] at h
  exact h.symm

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` has doubled total linking number `-2`. -/
theorem doubledTotalLinkingNumber_mirror_hopfLinkPDCode :
    hopfLinkPDCode.mirror.doubledTotalLinkingNumber = -2 := by
  simp [doubledTotalLinkingNumber_hopfLinkPDCode]

/-- The positive Hopf link PD-code has Kauffman bracket spread `8`. -/
@[simp] theorem kauffmanSpread_hopfLinkPDCode : hopfLinkPDCode.toPDCode.kauffmanSpread = 8 :=
  isAlternating_hopfLinkPDCode.kauffmanSpread_eq_four_mul_of_isConnected isReduced_hopfLinkPDCode
    isPlanar_hopfLinkPDCode crossinglessComponentCount_hopfLinkPDCode
    (fun _ ↦ isConnected_hopfLinkPDCode)

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` has Kauffman bracket spread `8`. -/
theorem kauffmanSpread_mirror_hopfLinkPDCode :
    hopfLinkPDCode.mirror.toPDCode.kauffmanSpread = 8 := by
  simp [kauffmanSpread_hopfLinkPDCode]

/-- The positive Hopf link PD-code has Jones polynomial `-T - T⁵`. -/
@[simp] theorem jonesPolynomial_hopfLinkPDCode :
    hopfLinkPDCode.jonesPolynomial = -T 1 - T 5 := by
  rw [hopfLinkPDCode_def, ← MarkovBraid.jonesPolynomial_mk, toBraid_hopfWord,
    ← MarkovBraid.twoStrand_def, MarkovBraid.jonesPolynomial_twoStrand_two]

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` has Jones polynomial `-T⁻¹ - T⁻⁵`. -/
theorem jonesPolynomial_mirror_hopfLinkPDCode :
    hopfLinkPDCode.mirror.jonesPolynomial = -T (-1) - T (-5) := by
  rw [jonesPolynomial_mirror, jonesPolynomial_hopfLinkPDCode]
  simp

/-- The positive Hopf link PD-code has Jones $T$-spread `4`. -/
@[simp] theorem jonesSpread_hopfLinkPDCode : hopfLinkPDCode.jonesSpread = 4 := by
  have h := hopfLinkPDCode.kauffmanSpread_toPDCode
  rw [kauffmanSpread_hopfLinkPDCode] at h
  omega

/-- The positive and negative Hopf link PD-codes are not oriented Reidemeister equivalent
(chiral two-component link). -/
theorem not_reidemeisterEquiv_hopfLinkPDCode_mirror :
    ¬ ReidemeisterEquiv hopfLinkPDCode hopfLinkPDCode.mirror := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 5) h.jonesPolynomial_eq
  rw [jonesPolynomial_hopfLinkPDCode, jonesPolynomial_mirror_hopfLinkPDCode] at hc
  simp [T_apply] at hc

/-- The positive Hopf link PD-code is not oriented Reidemeister equivalent to any two-component
unlink `(empty.adjoinCircle o₁).adjoinCircle o₂`. -/
theorem not_reidemeisterEquiv_hopfLinkPDCode_two_unlink (o₁ o₂ : Bool) :
    ¬ ReidemeisterEquiv hopfLinkPDCode ((empty.adjoinCircle o₁).adjoinCircle o₂) := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 5) h.jonesPolynomial_eq
  rw [jonesPolynomial_hopfLinkPDCode, jonesPolynomial_eq_pow] at hc
  have hcnt : ((empty.adjoinCircle o₁).adjoinCircle o₂).crossinglessComponentCount = 2 := by
    simp [← (unknot o₁).card_crossinglessComponents]
  rw [hcnt] at hc
  simp [T_apply] at hc

/-- `hopfLinkPDCode` is not oriented Reidemeister equivalent to `unlink (o₂ ::ₘ {o₁})`. -/
theorem not_reidemeisterEquiv_hopfLinkPDCode_unlink_two (o₁ o₂ : Bool) :
    ¬ ReidemeisterEquiv hopfLinkPDCode (unlink (o₂ ::ₘ {o₁})) := by
  have hun : (empty.adjoinCircle o₁).adjoinCircle o₂ = unlink (o₂ ::ₘ {o₁}) := by
    rw [eq_unlink ((empty.adjoinCircle o₁).adjoinCircle o₂)]; simp
  rw [← hun]
  exact not_reidemeisterEquiv_hopfLinkPDCode_two_unlink o₁ o₂

/-- The negative Hopf link PD-code `hopfLinkPDCode.mirror` is not oriented Reidemeister equivalent
to any two-component unlink `(empty.adjoinCircle o₁).adjoinCircle o₂`. -/
theorem not_reidemeisterEquiv_mirror_hopfLinkPDCode_two_unlink (o₁ o₂ : Bool) :
    ¬ ReidemeisterEquiv hopfLinkPDCode.mirror ((empty.adjoinCircle o₁).adjoinCircle o₂) := by
  intro h
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff (-5)) h.jonesPolynomial_eq
  rw [jonesPolynomial_mirror_hopfLinkPDCode, jonesPolynomial_eq_pow] at hc
  have hcnt : ((empty.adjoinCircle o₁).adjoinCircle o₂).crossinglessComponentCount = 2 := by
    simp [← (unknot o₁).card_crossinglessComponents]
  rw [hcnt] at hc
  simp [T_apply] at hc

/-- `hopfLinkPDCode.mirror` is not oriented Reidemeister equivalent to `unlink (o₂ ::ₘ {o₁})`. -/
theorem not_reidemeisterEquiv_mirror_hopfLinkPDCode_unlink_two (o₁ o₂ : Bool) :
    ¬ ReidemeisterEquiv hopfLinkPDCode.mirror (unlink (o₂ ::ₘ {o₁})) := by
  have hun : (empty.adjoinCircle o₁).adjoinCircle o₂ = unlink (o₂ ::ₘ {o₁}) := by
    rw [eq_unlink ((empty.adjoinCircle o₁).adjoinCircle o₂)]; simp
  rw [← hun]
  exact not_reidemeisterEquiv_mirror_hopfLinkPDCode_two_unlink o₁ o₂

/-- **Crossing minimality of the positive Hopf link**: every diagram `D' : PDCode m` in the
unoriented Reidemeister class of `hopfLinkPDCode.toPDCode` with connected crossing graph and no
crossing-free circles (`c_gr(D') + c₀(D') ≤ 1`) has at least `2` crossings. -/
theorem le_crossing_of_reidemeisterEquiv_hopfLinkPDCode {m : ℕ} {D' : PDCode m}
    (hEq : PDCode.ReidemeisterEquiv hopfLinkPDCode.toPDCode D')
    (hD' : Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1) :
    2 ≤ m := by
  have h1 := kauffmanSpread_hopfLinkPDCode
  have h2 := hEq.kauffmanSpread_eq
  have h3 := PDCode.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hD'
  omega

/-- **Crossing minimality of the negative Hopf link**: every diagram `D' : PDCode m` in the
unoriented Reidemeister class of `hopfLinkPDCode.mirror.toPDCode` with `c_gr(D') + c₀(D') ≤ 1` has
at least `2` crossings. -/
theorem le_crossing_of_reidemeisterEquiv_mirror_hopfLinkPDCode {m : ℕ} {D' : PDCode m}
    (hEq : PDCode.ReidemeisterEquiv hopfLinkPDCode.mirror.toPDCode D')
    (hD' : Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount ≤ 1) :
    2 ≤ m := by
  have h1 := kauffmanSpread_mirror_hopfLinkPDCode
  have h2 := hEq.kauffmanSpread_eq
  have h3 := PDCode.kauffmanSpread_le_four_mul_of_monodromyOrbit_add_le_one hD'
  omega
end HopfLink
/-! ### The amphicheiral figure-eight knot PD-code -/
section FigureEight
private abbrev figureEightWord : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- The standard `4`-crossing oriented planar-diagram code of the amphicheiral figure-eight knot
$4_1$, obtained as the closure of the homogeneous alternating three-strand braid word
`[(0, 1), (1, -1), (0, 1), (1, -1)]` representing `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹ ∈ B₃`. -/
def figureEightPDCode : OrientedPDCode 4 :=
  BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- Defining equation for `TauCeti.OrientedPDCode.figureEightPDCode`. -/
theorem figureEightPDCode_def :
    figureEightPDCode = BraidWord.closure (n := 3) [(0, 1), (1, -1), (0, 1), (1, -1)] := (rfl)

private theorem toBraid_figureEightWord :
    figureEightWord.toBraid = sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹ := by
  rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
    BraidWord.toBraid_cons, BraidWord.toBraid_nil]
  simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, mul_one]
  group

private theorem usesAllLevels_figureEightWord : figureEightWord.UsesAllLevels := by
  rw [BraidWord.usesAllLevels_iff]; decide

private theorem crossingsAt_figureEightWord :
    figureEightWord.crossingsAt 0 = [0, 2] ∧
      figureEightWord.crossingsAt 1 = [0, 1, 2, 3] ∧
      figureEightWord.crossingsAt 2 = [1, 3] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
       BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]; simp [Fin.ext_iff])

private def figureEightMatchingMap : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p ↦
  if p.1 = 0 then
    if p.2 = 0 then (3, 2) else if p.2 = 1 then (1, 3) else if p.2 = 2 then (2, 3) else (2, 2)
  else if p.1 = 1 then
    if p.2 = 0 then (3, 1) else if p.2 = 1 then (3, 0) else if p.2 = 2 then (2, 0) else (0, 1)
  else if p.1 = 2 then
    if p.2 = 0 then (1, 2) else if p.2 = 1 then (3, 3) else if p.2 = 2 then (0, 3) else (0, 2)
  else
    if p.2 = 0 then (1, 1) else if p.2 = 1 then (1, 0) else if p.2 = 2 then (0, 0) else (2, 1)

private def figureEightMatchingPerm : Perm (Fin 4 × Fin 4) :=
  ⟨figureEightMatchingMap, figureEightMatchingMap, by decide, by decide⟩

private theorem edgePair_figureEightPDCode :
    figureEightPDCode.edgePair = PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk figureEightMatchingPerm (by decide) (by decide)) := by
  obtain ⟨hcr0, hcr1, hcr2⟩ := crossingsAt_figureEightWord
  refine figureEightWord.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
  have hlhs := figureEightWord.edgePair_closure_outgoingSlot hj
  simp only [BraidWord.crossing_closure] at hlhs; rw [hlhs]
  change (PDCode.crossingSlotEquiv 4)
      ((figureEightWord.nextCrossing p) j,
        figureEightWord.incomingSlot ((figureEightWord.nextCrossing p) j) p) =
    (PerfectMatching.congr (PDCode.crossingSlotEquiv 4)
      (PerfectMatching.mk figureEightMatchingPerm (by decide) (by decide))).val
      ((PDCode.crossingSlotEquiv 4) (j, figureEightWord.outgoingSlot j p))
  rw [PerfectMatching.congr_val_apply, symm_apply_apply, PerfectMatching.val_mk]
  have hs0 (k : Fin 4) (hk : figureEightWord[k.val].1 = 0) : strand figureEightWord[k.val].1 = 0 :=
    Fin.ext (by simp [hk])
  have hs1 (k : Fin 4) (hk : figureEightWord[k.val].1 = 1) : strand figureEightWord[k.val].1 = 1 :=
    Fin.ext (by simp [hk])
  have hss0 (k : Fin 4) (hk : figureEightWord[k.val].1 =
      0) : strandSucc figureEightWord[k.val].1 = 1 :=
    Fin.ext (by simp [hk])
  have hss1 (k : Fin 4) (hk : figureEightWord[k.val].1 =
      1) : strandSucc figureEightWord[k.val].1 = 2 :=
    Fin.ext (by simp [hk])
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases figureEightWord.mem_crossingsAt.mp hj with rfl | rfl
  · rw [figureEightWord.outgoingSlot_strand]
    rcases hj_cases with rfl | rfl | rfl | rfl
    · have hn : figureEightWord.nextCrossing 0 0 = 2 := by
        rw [BraidWord.nextCrossing_def, hcr0]; decide
      rw [hs0 0 rfl, hn, ← hs0 2 rfl, figureEightWord.incomingSlot_strand]; rfl
    · have hn : figureEightWord.nextCrossing 1 1 = 2 := by
        rw [BraidWord.nextCrossing_def, hcr1]; decide
      rw [hs1 1 rfl, hn, ← hss0 2 rfl, figureEightWord.incomingSlot_strandSucc]; rfl
    · have hn : figureEightWord.nextCrossing 0 2 = 0 := by
        rw [BraidWord.nextCrossing_def, hcr0]; decide
      rw [hs0 2 rfl, hn, ← hs0 0 rfl, figureEightWord.incomingSlot_strand]; rfl
    · have hn : figureEightWord.nextCrossing 1 3 = 0 := by
        rw [BraidWord.nextCrossing_def, hcr1]; decide
      rw [hs1 3 rfl, hn, ← hss0 0 rfl, figureEightWord.incomingSlot_strandSucc]; rfl
  · rw [figureEightWord.outgoingSlot_strandSucc]
    rcases hj_cases with rfl | rfl | rfl | rfl
    · have hn : figureEightWord.nextCrossing 1 0 = 1 := by
        rw [BraidWord.nextCrossing_def, hcr1]; decide
      rw [hss0 0 rfl, hn, ← hs1 1 rfl, figureEightWord.incomingSlot_strand]; rfl
    · have hn : figureEightWord.nextCrossing 2 1 = 3 := by
        rw [BraidWord.nextCrossing_def, hcr2]; decide
      rw [hss1 1 rfl, hn, ← hss1 3 rfl, figureEightWord.incomingSlot_strandSucc]; rfl
    · have hn : figureEightWord.nextCrossing 1 2 = 3 := by
        rw [BraidWord.nextCrossing_def, hcr1]; decide
      rw [hss0 2 rfl, hn, ← hs1 3 rfl, figureEightWord.incomingSlot_strand]; rfl
    · have hn : figureEightWord.nextCrossing 2 3 = 1 := by
        rw [BraidWord.nextCrossing_def, hcr2]; decide
      rw [hss1 3 rfl, hn, ← hss1 1 rfl, figureEightWord.incomingSlot_strandSucc]; rfl

private theorem edgePair_figureEightPDCode_apply (c : Fin 4) (s : Fin 4) :
    figureEightPDCode.edgePair.val (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (figureEightMatchingPerm (c, s)) := by
  rw [edgePair_figureEightPDCode, PerfectMatching.congr_val_apply, symm_apply_apply,
    PerfectMatching.val_mk]

private theorem crossing_figureEightPDCode (c : Fin 4) (s : Fin 4) :
    figureEightPDCode.crossing c s = PDCode.crossingSlotEquiv 4 (c, s) :=
  figureEightWord.crossing_closure c s

private theorem overPair_figureEightPDCode (c : Fin 4) :
    figureEightPDCode.overPair c = decide (c.val % 2 = 0) := by
  rw [figureEightPDCode_def, BraidWord.overPair_closure]; fin_cases c <;> decide

/-- The crossing graph of `figureEightPDCode` is connected. -/
theorem isConnected_figureEightPDCode :
    figureEightPDCode.toPDCode.toPermutationTriple.IsConnected :=
  usesAllLevels_figureEightWord.isConnected_closure

/-- `figureEightPDCode` is planar. -/
theorem isPlanar_figureEightPDCode : figureEightPDCode.toPDCode.IsPlanar :=
  figureEightWord.isPlanar_closure

/-- `figureEightPDCode` is alternating. -/
theorem isAlternating_figureEightPDCode : figureEightPDCode.toPDCode.IsAlternating := by
  rw [PDCode.isAlternating_iff]; intro h
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  rw [edgePair_figureEightPDCode_apply, ← crossing_figureEightPDCode, ← crossing_figureEightPDCode,
    PDCode.halfEdgeIsOver_crossing, PDCode.halfEdgeIsOver_crossing, PDCode.isOver_def,
    PDCode.isOver_def, overPair_figureEightPDCode, overPair_figureEightPDCode]
  fin_cases c <;> fin_cases s <;> decide

private theorem facePerm_figureEightPDCode_eq :
    figureEightPDCode.toPDCode.facePerm = (PDCode.crossingSlotEquiv 4).permCongr
      (figureEightMatchingPerm * prodCongrRight fun _ : Fin 4 ↦ finRotate 4) := by
  refine Equiv.ext fun h ↦ ?_
  obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
  have hr : figureEightPDCode.toPDCode.crossingRotation (PDCode.crossingSlotEquiv 4 (c, s)) =
      PDCode.crossingSlotEquiv 4 (c, s + 1) := by
    simpa [figureEightPDCode_def, BraidWord.halfEdge_closure, crossing_figureEightPDCode] using
      figureEightPDCode.toPDCode.crossingRotation_crossing c s
  rw [PDCode.facePerm_apply, hr, permCongr_apply, symm_apply_apply, Perm.mul_apply,
    prodCongrRight_apply, finRotate_apply]
  exact edgePair_figureEightPDCode_apply c (s + 1)

/-- `figureEightPDCode` is reduced (has no nugatory crossings). -/
theorem isReduced_figureEightPDCode : figureEightPDCode.toPDCode.IsReduced := by
  rw [PDCode.isReduced_iff]; intro c
  rw [PDCode.isNugatoryCrossing_iff, PDCode.face_eq_face_iff, PDCode.face_eq_face_iff,
    crossing_figureEightPDCode, crossing_figureEightPDCode, crossing_figureEightPDCode,
    crossing_figureEightPDCode, facePerm_figureEightPDCode_eq, sameCycle_permCongr,
    sameCycle_permCongr]
  revert c; decide

/-- `figureEightPDCode` is adequate. -/
theorem isAdequate_figureEightPDCode : figureEightPDCode.toPDCode.IsAdequate :=
  isAlternating_figureEightPDCode.isAdequate_iff_isReduced.mpr isReduced_figureEightPDCode

/-- `figureEightPDCode` has no crossing-free circles. -/
@[simp] theorem crossinglessComponentCount_figureEightPDCode :
    figureEightPDCode.crossinglessComponentCount = 0 := by
  obtain ⟨h0, h1, h2⟩ := crossingsAt_figureEightWord
  rw [figureEightPDCode_def, BraidWord.crossinglessComponentCount_closure, card_eq_zero,
    filter_eq_empty_iff]
  intro p _; fin_cases p <;> simp [h0, h1, h2]

/-- `figureEightPDCode` has `1` link component (it presents a knot). -/
@[simp] theorem componentCount_figureEightPDCode :
    figureEightPDCode.toPDCode.componentCount = 1 := by
  change figureEightWord.closure.componentCount = 1
  rw [figureEightWord.componentCount_closure_eq_markov, toBraid_figureEightWord,
    ← MarkovBraid.figureEightBraid_def, MarkovBraid.componentCount_figureEightBraid]

/-- `figureEightPDCode` has `6` planar faces. -/
@[simp] theorem faceCount_figureEightPDCode : figureEightPDCode.toPDCode.faceCount = 6 :=
  usesAllLevels_figureEightWord.faceCount_closure

private def figureEightStateAForest : List ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  [((3, 1), (1, 3)), ((0, 0), (3, 1)), ((1, 0), (3, 2)), ((0, 1), (1, 0)), ((0, 2), (2, 2)),
    ((0, 3), (2, 3)), ((3, 3), (2, 0)), ((1, 1), (3, 3)), ((2, 1), (3, 0)), ((1, 2), (2, 1))]

/-- The all-`A` smoothing of `figureEightPDCode` has `3` circles (`s_A = 3`). -/
@[simp] theorem allALoopCount_figureEightPDCode : figureEightPDCode.toPDCode.allALoopCount = 3 := by
  have hfor : figureEightStateAForest.IsSwapForest := by
    simp [figureEightStateAForest, swap_apply_def]
  have hlocal : prodCongrRight (fun c : Fin 4 ↦ PDCode.slotSmoothing (decide (c.val % 2 = 0))) *
      figureEightMatchingPerm =
      (figureEightStateAForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    refine Equiv.ext fun ⟨c, s⟩ ↦ ?_
    fin_cases c <;> fin_cases s <;>
      simp [figureEightStateAForest, figureEightMatchingPerm, figureEightMatchingMap,
        PDCode.slotSmoothing_true, PDCode.slotSmoothing_false, swap_apply_def]
  have hstate : figureEightPDCode.toPDCode.statePerm (fun _ ↦ true) =
      (PDCode.crossingSlotEquiv 4).permCongr
        (figureEightStateAForest.reverse.map (Function.uncurry Equiv.swap)).prod :=
    Equiv.ext fun h ↦ by
      obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective h
      rw [PDCode.statePerm_apply]
      rw [edgePair_figureEightPDCode_apply, permCongr_apply, symm_apply_apply, ← hlocal,
        Perm.mul_apply, prodCongrRight_apply]
      obtain ⟨c', s'⟩ := figureEightMatchingPerm (c, s)
      have hch : figureEightPDCode.toPDCode.smoothingChoice (fun _ ↦ true) c' =
          decide (c'.val % 2 = 0) := by
        rw [PDCode.smoothingChoice_of_true _ (rfl : (fun _ : Fin 4 ↦ true) c' = true),
          overPair_figureEightPDCode]
      have hturn := figureEightPDCode.toPDCode.smoothingTurn_crossing
        (figureEightPDCode.toPDCode.smoothingChoice (fun _ ↦ true)) c' s'
      rw [figureEightPDCode_def, BraidWord.halfEdge_closure, Perm.coe_one, id_eq] at hturn
      rw [← figureEightPDCode_def, crossing_figureEightPDCode, hch] at hturn
      exact hturn
  have hcount := hfor.orbitCount_add_length
  have hlen : figureEightStateAForest.length = 10 := rfl
  have hcard : Nat.card (Fin 4 × Fin 4) = 16 := by simp
  rw [hlen, hcard] at hcount
  rw [PDCode.allALoopCount_def, PDCode.stateLoopCount_def, hstate, orbitCount_permCongr,
    crossinglessComponentCount_figureEightPDCode]
  omega

/-- The all-`B` smoothing of `figureEightPDCode` has `3` circles (`s_B = 3`). -/
@[simp] theorem allBLoopCount_figureEightPDCode : figureEightPDCode.toPDCode.allBLoopCount = 3 := by
  have h := isAlternating_figureEightPDCode.allALoopCount_add_allBLoopCount
  rw [allALoopCount_figureEightPDCode, faceCount_figureEightPDCode,
    crossinglessComponentCount_figureEightPDCode] at h
  omega

/-- `figureEightPDCode` has writhe `0`. -/
@[simp] theorem writhe_figureEightPDCode : figureEightPDCode.writhe = 0 := by
  rw [figureEightPDCode_def, BraidWord.writhe_closure, toBraid_figureEightWord]
  simp only [map_mul, map_inv, exponentSum_sigma]
  rfl

/-- `figureEightPDCode` has palindromic Jones polynomial `T⁻⁴ - T⁻² + 1 - T² + T⁴`. -/
@[simp] theorem jonesPolynomial_figureEightPDCode :
    figureEightPDCode.jonesPolynomial = T (-4) - T (-2) + 1 - T 2 + T 4 := by
  rw [figureEightPDCode_def, ← MarkovBraid.jonesPolynomial_mk, toBraid_figureEightWord,
    ← MarkovBraid.figureEightBraid_def, MarkovBraid.jonesPolynomial_figureEightBraid]

/-- Evaluated at the Laurent generator `T`, the normalized Kauffman bracket of `figureEightPDCode`
is `T⁻⁸ - T⁻⁴ + 1 - T⁴ + T⁸`. -/
@[simp] theorem normalizedKauffmanBracket_figureEightPDCode :
    figureEightPDCode.normalizedKauffmanBracket (isUnit_T (R := ℤ) 1).unit =
      T (-8) - T (-4) + 1 - T 4 + T 8 := by
  let u := (isUnit_T (R := ℤ) 1).unit
  have hu : ((u⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
    simpa using val_isUnit_T_unit_inv_pow (R := ℤ) 1 2
  have hu_inv : (((u⁻¹ ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := by
    rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]; norm_num
  have hev := figureEightPDCode.eval₂_jonesPolynomial u
  rw [← hev, jonesPolynomial_figureEightPDCode]
  simp only [map_add, map_sub, map_one, eval₂_T]
  have h1 : (((u⁻¹ ^ 2) ^ (4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-8) := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hu, T_pow]; norm_num
  have h2 : (((u⁻¹ ^ 2) ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-4) := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hu, T_pow]; norm_num
  have h3 : (((u⁻¹ ^ 2) ^ (-4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 8 := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, hu_inv, T_pow]; norm_num
  have h4 : (((u⁻¹ ^ 2) ^ (-2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 4 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, hu_inv, T_pow]; norm_num
  rw [h1, h2, h3, h4]
  ring

/-- The integer Kauffman bracket of `figureEightPDCode` is self-dual:
`⟨E₄⟩_ℤ(T) = T⁻⁸ - T⁻⁴ + 1 - T⁴ + T⁸`. -/
@[simp] theorem intKauffmanBracket_figureEightPDCode :
    figureEightPDCode.toPDCode.intKauffmanBracket = T (-8) - T (-4) + 1 - T 4 + T 8 := by
  have hn := normalizedKauffmanBracket_figureEightPDCode
  rwa [normalizedKauffmanBracket_def, writhe_figureEightPDCode, neg_zero, zpow_zero,
    Units.val_one, one_mul, ← PDCode.intKauffmanBracket_def] at hn

/-- `figureEightPDCode` has Kauffman bracket spread `16`. -/
@[simp] theorem kauffmanSpread_figureEightPDCode :
    figureEightPDCode.toPDCode.kauffmanSpread = 16 :=
  isAlternating_figureEightPDCode.kauffmanSpread_eq_four_mul_of_isConnected
    isReduced_figureEightPDCode isPlanar_figureEightPDCode
    crossinglessComponentCount_figureEightPDCode (fun _ ↦ isConnected_figureEightPDCode)

/-- `figureEightPDCode` has Jones $T$-spread `8`. -/
@[simp] theorem jonesSpread_figureEightPDCode : figureEightPDCode.jonesSpread = 8 := by
  have h := figureEightPDCode.kauffmanSpread_toPDCode
  rw [kauffmanSpread_figureEightPDCode] at h
  omega

/-- The first elementary Alexander ideal of `figureEightPDCode` is generated by `-T + 3 - T⁻¹`. -/
@[simp] theorem elementaryIdeal_figureEightPDCode_one :
    figureEightPDCode.elementaryIdeal 1 = Ideal.span {(-T 1 + 3 - T (-1) : ℤ[T;T⁻¹])} := by
  let u := (isUnit_T (R := ℤ) 1).unit
  have hu : (u : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  rw [figureEightPDCode_def, BraidWord.elementaryIdeal_closure_one_eq_span_burauAlexander,
    toBraid_figureEightWord, ← MarkovBraid.figureEightBraid_def,
    MarkovBraid.burauAlexander_figureEightBraid]
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have hgen : -(u : ℤ[T;T⁻¹]) ^ 2 + 3 * (u : ℤ[T;T⁻¹]) - 1 =
      (u : ℤ[T;T⁻¹]) * (-T 1 + 3 - T (-1)) := by
    rw [hu]; linear_combination hT
  rw [hgen, Ideal.span_singleton_mul_left_unit u.isUnit]

/-- **Amphicheirality of the figure-eight knot PD-code (oriented)**: `figureEightPDCode` is
oriented Reidemeister equivalent to its mirror image `figureEightPDCode.mirror`. -/
theorem reidemeisterEquiv_figureEightPDCode_mirror :
    ReidemeisterEquiv figureEightPDCode figureEightPDCode.mirror := by
  have hM : MarkovEquiv ⟨2, sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹⟩
      ⟨2, BraidGroup.mirror (sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹)⟩ := by
    simpa only [MarkovBraid.figureEightBraid_def, MarkovBraid.mirror_mk] using
      (MarkovBraid.isAmphicheiral_iff _).mp MarkovBraid.isAmphicheiral_figureEightBraid
  have hw' : figureEightWord.mirror.toBraid =
      BraidGroup.mirror (sigma 0 * (sigma 1)⁻¹ * sigma 0 * (sigma 1)⁻¹) := by
    rw [BraidWord.toBraid_mirror, toBraid_figureEightWord]
  have hcl := hM.reidemeisterEquiv_closure (w := figureEightWord) (w' := figureEightWord.mirror)
    toBraid_figureEightWord hw'
  rw [BraidWord.closure_mirror figureEightWord, ← figureEightPDCode_def] at hcl
  exact hcl.trans (reidemeisterEquiv_relabel _ _ _).symm

/-- **Amphicheirality of the figure-eight knot PD-code (unoriented)**: `figureEightPDCode.toPDCode`
is unoriented Reidemeister equivalent to `figureEightPDCode.mirror.toPDCode`. -/
theorem reidemeisterEquiv_toPDCode_figureEightPDCode_mirror :
    PDCode.ReidemeisterEquiv figureEightPDCode.toPDCode figureEightPDCode.mirror.toPDCode :=
  reidemeisterEquiv_figureEightPDCode_mirror.toPDCode

/-- **Unconditional `4`-crossing minimality of `figureEightPDCode` (unoriented)**: every unoriented
PD-code `D' : PDCode m` Reidemeister equivalent to `figureEightPDCode.toPDCode` has `4 ≤ m`. -/
theorem le_crossing_of_reidemeisterEquiv_toPDCode_figureEightPDCode {m : ℕ} {D' : PDCode m}
    (h : PDCode.ReidemeisterEquiv figureEightPDCode.toPDCode D') : 4 ≤ m :=
  isAlternating_figureEightPDCode.le_crossing_of_reidemeisterEquiv_of_componentCount_le_one
    isReduced_figureEightPDCode isPlanar_figureEightPDCode
    crossinglessComponentCount_figureEightPDCode (by simp [componentCount_figureEightPDCode]) h

/-- **Unconditional `4`-crossing minimality of `figureEightPDCode` (oriented)**: every oriented
PD-code `D' : OrientedPDCode m` Reidemeister equivalent to `figureEightPDCode` has `4 ≤ m`. -/
theorem le_crossing_of_reidemeisterEquiv_figureEightPDCode {m : ℕ} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv figureEightPDCode D') : 4 ≤ m :=
  le_crossing_of_reidemeisterEquiv_toPDCode_figureEightPDCode h.toPDCode

/-- `figureEightPDCode.toPDCode` is not unoriented Reidemeister equivalent to
`(unknot o).toPDCode`. -/
theorem not_reidemeisterEquiv_toPDCode_figureEightPDCode_unknot (o : Bool) :
    ¬ PDCode.ReidemeisterEquiv figureEightPDCode.toPDCode (unknot o).toPDCode := fun h ↦
  absurd (le_crossing_of_reidemeisterEquiv_toPDCode_figureEightPDCode h) (by decide)

/-- `figureEightPDCode` is not oriented Reidemeister equivalent to `unknot o`. -/
theorem not_reidemeisterEquiv_figureEightPDCode_unknot (o : Bool) :
    ¬ ReidemeisterEquiv figureEightPDCode (unknot o) := fun h ↦
  not_reidemeisterEquiv_toPDCode_figureEightPDCode_unknot o h.toPDCode

/-- `figureEightPDCode.toPDCode` is not unoriented Reidemeister equivalent to the `3`-crossing
right-handed trefoil `rightHandedTrefoilPDCode.toPDCode`. -/
theorem not_reidemeisterEquiv_toPDCode_figureEightPDCode_rightHandedTrefoilPDCode :
    ¬ PDCode.ReidemeisterEquiv figureEightPDCode.toPDCode rightHandedTrefoilPDCode.toPDCode :=
  fun h ↦ absurd (le_crossing_of_reidemeisterEquiv_toPDCode_figureEightPDCode h) (by decide)

/-- `figureEightPDCode` is not oriented Reidemeister equivalent to `rightHandedTrefoilPDCode`. -/
theorem not_reidemeisterEquiv_figureEightPDCode_rightHandedTrefoilPDCode :
    ¬ ReidemeisterEquiv figureEightPDCode rightHandedTrefoilPDCode := fun h ↦
  not_reidemeisterEquiv_toPDCode_figureEightPDCode_rightHandedTrefoilPDCode h.toPDCode

/-- `figureEightPDCode.toPDCode` is not unoriented Reidemeister equivalent to the `3`-crossing
left-handed trefoil `rightHandedTrefoilPDCode.mirror.toPDCode`. -/
theorem not_reidemeisterEquiv_toPDCode_figureEightPDCode_mirror_rightHandedTrefoilPDCode :
    ¬ PDCode.ReidemeisterEquiv figureEightPDCode.toPDCode
        rightHandedTrefoilPDCode.mirror.toPDCode :=
  fun h ↦ absurd (le_crossing_of_reidemeisterEquiv_toPDCode_figureEightPDCode h) (by decide)

/-- `figureEightPDCode` is not oriented Reidemeister equivalent to
`rightHandedTrefoilPDCode.mirror`. -/
theorem not_reidemeisterEquiv_figureEightPDCode_mirror_rightHandedTrefoilPDCode :
    ¬ ReidemeisterEquiv figureEightPDCode rightHandedTrefoilPDCode.mirror := fun h ↦
  not_reidemeisterEquiv_toPDCode_figureEightPDCode_mirror_rightHandedTrefoilPDCode h.toPDCode
end FigureEight
end OrientedPDCode
end TauCeti
