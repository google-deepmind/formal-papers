module

public import PaperLib.KnotTheory.PDCode.Alternating
public import TauCeti.KnotTheory.PDCode.Visit

import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar

/-!
# Planar Regions, Oriented Crossing Corners, and Reidemeister I / Symmetry Face Actions

This module lays the foundations for planar regions and oriented crossing corners on
`TauCeti.OrientedPDCode n`. It equips `D.Face` with its computable `Fintype` instance, defines
planar knot diagrams (`IsPlanarKnot`) and topological regions on $S^2$ (`DiagramRegion`), proves
Reidemeister invariance of `IsPlanarKnot` and the $n + 2$ region count, defines the outgoing
over-strand slot `overOutgoingSlot` and the four oriented corner faces `(cornerA, cornerB,
cornerC, cornerD)`, proves the equivalence with `PDCode.IsNugatoryCrossing` and the mirror/reversal
corner laws, and builds explicit face bijections and corner transport theorems for `relabel`,
`rotateCrossing`, `reidemeisterOne`, and `adjoinKink`.

## Main declarations

* `TauCeti.PDCode.instFintypeFace`, `TauCeti.PDCode.card_face_eq_faceCount`,
  `TauCeti.PDCode.faceCast`, `TauCeti.PDCode.faceLift`, `TauCeti.PDCode.faceEquivOfConj`,
  `TauCeti.PDCode.faceEquivOfPerm`.
* `TauCeti.OrientedPDCode.IsPlanarKnot`,
  `TauCeti.OrientedPDCode.IsPlanarKnot.isConnected_toPermutationTriple`,
  `TauCeti.OrientedPDCode.IsPlanarKnot.faceCount_eq`,
  `TauCeti.OrientedPDCode.IsPlanarKnot.crossinglessComponentCount_eq_one`,
  `TauCeti.OrientedPDCode.IsReidemeisterMove.isPlanarKnot_iff`,
  `TauCeti.OrientedPDCode.ReidemeisterEquiv.isPlanarKnot_iff`,
  `TauCeti.OrientedPDCode.DiagramRegion`, `TauCeti.OrientedPDCode.DiagramRegion.equivFace`,
  `TauCeti.OrientedPDCode.IsPlanarKnot.card_diagramRegion`.
* `TauCeti.OrientedPDCode.overOutgoingSlot`, `TauCeti.OrientedPDCode.cornerSlot`,
  `TauCeti.OrientedPDCode.cornerFace`, `TauCeti.OrientedPDCode.cornerA`,
  `TauCeti.OrientedPDCode.cornerB`, `TauCeti.OrientedPDCode.cornerC`,
  `TauCeti.OrientedPDCode.cornerD`, `TauCeti.OrientedPDCode.isNugatoryCrossing_iff_corners`,
  `TauCeti.OrientedPDCode.mirrorFaceEquiv`, `TauCeti.OrientedPDCode.reverseFaceEquiv`,
  `TauCeti.OrientedPDCode.cornerFace_mirror`, `TauCeti.OrientedPDCode.cornerFace_reverse`.
* `TauCeti.PDCode.relabelFaceEquiv`, `TauCeti.PDCode.rotateCrossingFaceEquiv`,
  `TauCeti.PDCode.reidemeisterOneMonogon`, `TauCeti.PDCode.reidemeisterOneFaceEquiv`,
  `TauCeti.PDCode.adjoinKinkFaceEquiv`, and their `OrientedPDCode` counterparts with exact
  corner-face equations (`cornerFace_relabel`, `cornerFace_rotateCrossing`,
  `cornerFace_reidemeisterOne_castSucc`, `corners_reidemeisterOne_last`,
  `cornerFace_adjoinKink_castSucc`, `corners_adjoinKink_last`).
-/
public section

namespace TauCeti

open Equiv Equiv.Perm

/-! ### Face finiteness and quotient-lift helpers -/

namespace PDCode

variable {n m : ℕ}

/-- Computable `Fintype` instance on the faces `D.Face` of `D : PDCode n`. -/
instance instFintypeFace (D : PDCode n) : Fintype D.Face :=
  @Quotient.fintype (Fin (4 * n)) (inferInstanceAs (Fintype (Fin (4 * n))))
    (SameCycle.setoid D.facePerm) (inferInstanceAs (DecidableRel D.facePerm.SameCycle))

/-- The `Fintype.card` of `D.Face` agrees with `D.faceCount`. -/
@[simp] theorem card_face_eq_faceCount (D : PDCode n) : Fintype.card D.Face = D.faceCount := by
  rw [← Nat.card_eq_fintype_card, D.card_face]

/-- Transport `D₁.Face ≃ D₂.Face` along a propositional equality `D₁ = D₂`. -/
def faceCast {D₁ D₂ : PDCode n} (h : D₁ = D₂) : D₁.Face ≃ D₂.Face :=
  Equiv.cast (congrArg PDCode.Face h)

@[simp] theorem faceCast_face {D₁ D₂ : PDCode n} (h : D₁ = D₂) (x : Fin (4 * n)) :
    faceCast h (D₁.face x) = D₂.face x := by cases h; rfl

@[simp] theorem faceCast_symm_face {D₁ D₂ : PDCode n} (h : D₁ = D₂) (x : Fin (4 * n)) :
    (faceCast h).symm (D₂.face x) = D₁.face x := by cases h; rfl

/-- Descend a `D.facePerm`-invariant function on half-edges to `D.Face`. -/
noncomputable def faceLift (D : PDCode n) {β : Type*} (f : Fin (4 * n) → β)
    (hf : ∀ x y, D.facePerm.SameCycle x y → f x = f y) (c : D.Face) : β :=
  Quotient.lift f (fun _ _ h ↦ hf _ _ ((D.face_eq_face_iff).mp h))
    ((Setoid.quotientKerEquivOfSurjective D.face D.face_surjective).symm c)

/-- Evaluating `faceLift` on `D.face x` recovers `f x`. -/
@[simp] theorem faceLift_face (D : PDCode n) {β : Type*} (f : Fin (4 * n) → β)
    (hf : ∀ x y, D.facePerm.SameCycle x y → f x = f y) (x : Fin (4 * n)) :
    faceLift D f hf (D.face x) = f x := by
  have h : (Setoid.quotientKerEquivOfSurjective D.face D.face_surjective).symm (D.face x) =
      Quotient.mk (Setoid.ker D.face) x :=
    (Setoid.quotientKerEquivOfSurjective D.face D.face_surjective).symm_apply_eq.mpr rfl
  rw [faceLift, h]
  rfl

/-- `SameCycle` for a conjugated permutation `e.permCongr σ` pulls back along `e.symm`. -/
theorem sameCycle_permCongr_symm {α β : Type*} (e : α ≃ β) (σ : Perm α) (x y : β) :
    (e.permCongr σ).SameCycle x y ↔ σ.SameCycle (e.symm x) (e.symm y) := by
  conv_lhs => rw [← e.apply_symm_apply x, ← e.apply_symm_apply y]
  exact sameCycle_permCongr σ e

/-- Conjugacy of face permutations induces an explicit bijection `D.Face ≃ D'.Face`. -/
noncomputable def faceEquivOfConj (D : PDCode n) (D' : PDCode m)
    (e : Fin (4 * n) ≃ Fin (4 * m)) (he : D'.facePerm = e.permCongr D.facePerm) :
    D.Face ≃ D'.Face where
  toFun := faceLift D (fun x ↦ D'.face (e x)) fun _ _ hab ↦
    (D'.face_eq_face_iff).mpr (by rw [he, sameCycle_permCongr]; exact hab)
  invFun := faceLift D' (fun y ↦ D.face (e.symm y)) fun _ _ hab ↦
    (D.face_eq_face_iff).mpr (by rw [he, sameCycle_permCongr_symm] at hab; exact hab)
  left_inv c := by
    obtain ⟨x, rfl⟩ := D.face_surjective c
    simp [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨y, rfl⟩ := D'.face_surjective c
    simp [e.apply_symm_apply]

/-- Action of `faceEquivOfConj` on `D.face x`. -/
@[simp] theorem faceEquivOfConj_face (D : PDCode n) (D' : PDCode m)
    (e : Fin (4 * n) ≃ Fin (4 * m)) (he : D'.facePerm = e.permCongr D.facePerm) (x : Fin (4 * n)) :
    faceEquivOfConj D D' e he (D.face x) = D'.face (e x) := by
  simp [faceEquivOfConj]

/-- Action of `(faceEquivOfConj).symm` on `D'.face y`. -/
@[simp] theorem faceEquivOfConj_symm_face (D : PDCode n) (D' : PDCode m)
    (e : Fin (4 * n) ≃ Fin (4 * m)) (he : D'.facePerm = e.permCongr D.facePerm) (y : Fin (4 * m)) :
    (faceEquivOfConj D D' e he).symm (D'.face y) = D.face (e.symm y) := by
  simp [faceEquivOfConj]

/-- Build a bijection `β ≃ D.Face` from a conjugate permutation `σ`, orbit representatives `rep`,
and a `σ`-invariant labelling `lab`. -/
noncomputable def faceEquivOfPerm (D : PDCode n) {α β : Type*}
    (e : α ≃ Fin (4 * n)) (σ : Perm α) (hσ : D.facePerm = e.permCongr σ)
    (rep : β → α) (lab : α → β) (hinv : ∀ a, lab (σ a) = lab a) (hlr : ∀ b, lab (rep b) = b)
    (hreach : ∀ a, σ.SameCycle (rep (lab a)) a) : β ≃ D.Face where
  toFun b := D.face (e (rep b))
  invFun := faceLift D (fun x ↦ lab (e.symm x)) fun _ _ hxy ↦ by
    rw [hσ, sameCycle_permCongr_symm] at hxy
    exact hxy.apply_eq_of_apply_eq hinv
  left_inv b := by simp [hlr]
  right_inv c := by
    obtain ⟨x, rfl⟩ := D.face_surjective c
    rw [faceLift_face, D.face_eq_face_iff, hσ, sameCycle_permCongr_symm, e.symm_apply_apply]
    exact hreach (e.symm x)

/-- Action of `faceEquivOfPerm` on a label `b`. -/
@[simp] theorem faceEquivOfPerm_apply (D : PDCode n) {α β : Type*}
    (e : α ≃ Fin (4 * n)) (σ : Perm α) (hσ : D.facePerm = e.permCongr σ)
    (rep : β → α) (lab : α → β) (hinv : ∀ a, lab (σ a) = lab a) (hlr : ∀ b, lab (rep b) = b)
    (hreach : ∀ a, σ.SameCycle (rep (lab a)) a) (b : β) :
    faceEquivOfPerm D e σ hσ rep lab hinv hlr hreach b = D.face (e (rep b)) := (rfl)

/-- Action of `(faceEquivOfPerm).symm` on `D.face (e a)`. -/
@[simp] theorem faceEquivOfPerm_symm_face (D : PDCode n) {α β : Type*}
    (e : α ≃ Fin (4 * n)) (σ : Perm α) (hσ : D.facePerm = e.permCongr σ)
    (rep : β → α) (lab : α → β) (hinv : ∀ a, lab (σ a) = lab a) (hlr : ∀ b, lab (rep b) = b)
    (hreach : ∀ a, σ.SameCycle (rep (lab a)) a) (a : α) :
    (faceEquivOfPerm D e σ hσ rep lab hinv hlr hreach).symm (D.face (e a)) = lab a := by
  simp [faceEquivOfPerm]

end PDCode

/-! ### Planar knots and topological regions on $S^2$ -/

namespace OrientedPDCode

variable {n m : ℕ}

/-- An oriented PD-code is a **planar knot diagram** when it is planar and has one component. -/
def IsPlanarKnot (D : OrientedPDCode n) : Prop := D.toPDCode.IsPlanar ∧ D.componentCount = 1

theorem isPlanarKnot_def (D : OrientedPDCode n) :
    D.IsPlanarKnot = (D.toPDCode.IsPlanar ∧ D.componentCount = 1) := (rfl)

@[grind =] theorem isPlanarKnot_iff {D : OrientedPDCode n} :
    D.IsPlanarKnot ↔ D.toPDCode.IsPlanar ∧ D.componentCount = 1 := Iff.rfl

@[simp] theorem isPlanarKnot_mirror_iff (D : OrientedPDCode n) :
    D.mirror.IsPlanarKnot ↔ D.IsPlanarKnot := by simp [isPlanarKnot_iff, PDCode.isPlanar_mirror]

@[simp] theorem isPlanarKnot_reverse_iff (D : OrientedPDCode n) :
    D.reverse.IsPlanarKnot ↔ D.IsPlanarKnot := by simp [isPlanarKnot_iff]

@[simp] theorem isPlanarKnot_relabel_iff (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    (D.relabel half cross).IsPlanarKnot ↔ D.IsPlanarKnot := by
  simp [isPlanarKnot_iff, PDCode.isPlanar_relabel]

@[simp] theorem isPlanarKnot_rotateCrossing_iff (D : OrientedPDCode n) (i : Fin n) :
    (D.rotateCrossing i).IsPlanarKnot ↔ D.IsPlanarKnot := by simp [isPlanarKnot_iff]

/-- A planar knot diagram with `n ≠ 0` crossings is connected and has no crossing-free circles. -/
theorem IsPlanarKnot.isConnected_toPermutationTriple {D : OrientedPDCode n} (h : D.IsPlanarKnot)
    (hn : n ≠ 0) :
    D.toPDCode.toPermutationTriple.IsConnected ∧ D.crossinglessComponentCount = 0 := by
  have hcc : D.toPDCode.crossingComponentCount + D.crossinglessComponentCount = 1 := by
    simpa [PDCode.componentCount_eq] using h.2
  have hpos : 0 < D.toPDCode.crossingComponentCount := D.toPDCode.crossingComponentCount_pos hn
  have hle := PDCode.card_monodromyOrbit_le_crossingComponentCount D.toPDCode
  have h4n : 4 * n ≠ 0 := by omega
  have hne : Nonempty D.toPDCode.toPermutationTriple.MonodromyOrbit :=
    ⟨Quotient.mk _ ⟨0, Nat.pos_of_ne_zero h4n⟩⟩
  have hmpos : 0 < Nat.card D.toPDCode.toPermutationTriple.MonodromyOrbit := Nat.card_pos
  have hsub : Subsingleton D.toPDCode.toPermutationTriple.MonodromyOrbit :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  refine ⟨PermutationTriple.isConnected_iff.mpr ⟨h4n, ⟨fun x y ↦ ?_⟩⟩, by omega⟩
  exact Quotient.exact (hsub.elim (Quotient.mk _ y) (Quotient.mk _ x))

/-- A planar knot diagram with `n ≠ 0` crossings has `n + 2` faces. -/
theorem IsPlanarKnot.faceCount_eq {D : OrientedPDCode n} (h : D.IsPlanarKnot) (hn : n ≠ 0) :
    D.toPDCode.faceCount = n + 2 :=
  (D.toPDCode.isPlanar_iff_faceCount_eq_of_isConnected
    (h.isConnected_toPermutationTriple hn).1).mp h.1

/-- A crossing-free planar knot diagram has exactly one crossing-free circle component. -/
theorem IsPlanarKnot.crossinglessComponentCount_eq_one {D : OrientedPDCode 0}
    (h : D.IsPlanarKnot) : D.crossinglessComponentCount = 1 := by
  simpa [PDCode.componentCount_eq] using h.2

/-- Every oriented Reidemeister move preserves and reflects `IsPlanarKnot`. -/
theorem IsReidemeisterMove.isPlanarKnot_iff {x y : Σ n, OrientedPDCode n}
    (h : IsReidemeisterMove x y) : x.2.IsPlanarKnot ↔ y.2.IsPlanarKnot :=
  ⟨fun hD ↦ ⟨h.toPDCode.isPlanar_iff.mp hD.1, h.componentCount_eq.symm.trans hD.2⟩,
   fun hD' ↦ ⟨h.toPDCode.isPlanar_iff.mpr hD'.1, h.componentCount_eq.trans hD'.2⟩⟩

/-- Oriented Reidemeister equivalence preserves and reflects `IsPlanarKnot`. -/
theorem ReidemeisterEquiv.isPlanarKnot_iff {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : ReidemeisterEquiv D D') : D.IsPlanarKnot ↔ D'.IsPlanarKnot :=
  ⟨fun hD ↦ ⟨h.toPDCode.isPlanar_iff.mp hD.1, h.componentCount_eq.symm.trans hD.2⟩,
   fun hD' ↦ ⟨h.toPDCode.isPlanar_iff.mpr hD'.1, h.componentCount_eq.trans hD'.2⟩⟩

/-- Topological regions of `D : OrientedPDCode n` on $S^2$. -/
abbrev DiagramRegion (D : OrientedPDCode n) : Type :=
  D.toPDCode.Face ⊕ Fin (if n = 0 then D.crossinglessComponentCount + 1
    else D.crossinglessComponentCount)

/-- When `n ≠ 0` and `D` has no crossing-free circles, `D.DiagramRegion ≃ D.toPDCode.Face`. -/
def DiagramRegion.equivFace (D : OrientedPDCode n) (hn : n ≠ 0)
    (hc : D.crossinglessComponentCount = 0) : D.DiagramRegion ≃ D.toPDCode.Face :=
  (Equiv.sumCongr (Equiv.refl _)
    ((finCongr (show (if n = 0 then D.crossinglessComponentCount + 1
      else D.crossinglessComponentCount) = 0 by simp [hn, hc])).trans finZeroEquiv)).trans
    (Equiv.sumEmpty _ _)

@[simp] theorem DiagramRegion.equivFace_inl (D : OrientedPDCode n) (hn : n ≠ 0)
    (hc : D.crossinglessComponentCount = 0) (f : D.toPDCode.Face) :
    DiagramRegion.equivFace D hn hc (.inl f) = f := (rfl)

@[simp] theorem DiagramRegion.equivFace_symm_apply (D : OrientedPDCode n) (hn : n ≠ 0)
    (hc : D.crossinglessComponentCount = 0) (f : D.toPDCode.Face) :
    (DiagramRegion.equivFace D hn hc).symm f = .inl f := (rfl)

/-- Every planar knot diagram with `n` crossings has `n + 2` topological regions on $S^2$. -/
theorem IsPlanarKnot.card_diagramRegion {D : OrientedPDCode n} (h : D.IsPlanarKnot) :
    Fintype.card D.DiagramRegion = n + 2 := by
  by_cases hn : n = 0
  · subst hn
    have hcard0 : Fintype.card D.toPDCode.Face = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun c ↦ (D.toPDCode.face_surjective c).choose.elim0⟩
    simp [hcard0, h.crossinglessComponentCount_eq_one]
  · obtain ⟨_, hc⟩ := h.isConnected_toPermutationTriple hn
    simp [hn, hc, h.faceCount_eq hn]

/-! ### Oriented crossing corner slots and corner faces -/

/-- The unique outgoing over-strand slot at crossing `i` of `D : OrientedPDCode n`. -/
def overOutgoingSlot (D : OrientedPDCode n) (i : Fin n) : Fin 4 :=
  if D.overPair i then (if D.orientation (D.crossing i 1) then 1 else 3)
  else (if D.orientation (D.crossing i 0) then 0 else 2)

theorem overOutgoingSlot_def (D : OrientedPDCode n) (i : Fin n) :
    D.overOutgoingSlot i =
      if D.overPair i then (if D.orientation (D.crossing i 1) then 1 else 3)
      else (if D.orientation (D.crossing i 0) then 0 else 2) := (rfl)

@[simp] theorem isOver_overOutgoingSlot (D : OrientedPDCode n) (i : Fin n) :
    D.isOver i (D.overOutgoingSlot i) = true := by
  rw [overOutgoingSlot_def, PDCode.isOver_def]
  cases hop : D.overPair i <;> cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> decide

theorem orientation_overOutgoingSlot (D : OrientedPDCode n) (i : Fin n) :
    D.orientation (D.crossing i (D.overOutgoingSlot i)) = true := by
  rw [overOutgoingSlot_def]
  have h2 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
  have h3 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
  cases hop : D.overPair i <;> cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> simp_all

/-- Characterization of `D.overOutgoingSlot i` as the unique outgoing over-strand slot. -/
theorem eq_overOutgoingSlot_iff (D : OrientedPDCode n) (i : Fin n) (s : Fin 4) :
    s = D.overOutgoingSlot i ↔ D.isOver i s = true ∧ D.orientation (D.crossing i s) = true := by
  constructor
  · rintro rfl; exact ⟨D.isOver_overOutgoingSlot i, D.orientation_overOutgoingSlot i⟩
  · rintro ⟨ho, hd⟩
    have h2 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
    have h3 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
    rw [overOutgoingSlot_def]; rw [PDCode.isOver_def] at ho
    cases hop : D.overPair i <;> cases h0 : D.orientation (D.crossing i 0) <;>
      cases h1 : D.orientation (D.crossing i 1) <;> fin_cases s <;> simp_all

/-- `D.overOutgoingSlot i` matches the outgoing over-strand half-edge in
`outgoingHalfEdgeDataEquiv`. -/
theorem outgoingHalfEdgeDataEquiv_symm_true (D : OrientedPDCode n) (i : Fin n) :
    (D.outgoingHalfEdgeDataEquiv.symm (i, true)).val = D.crossing i (D.overOutgoingSlot i) := by
  have heq : D.outgoingHalfEdgeDataEquiv ⟨D.crossing i (D.overOutgoingSlot i),
      D.orientation_overOutgoingSlot i⟩ = (i, true) := by simp [PDCode.crossing_apply]
  exact congrArg Subtype.val ((D.outgoingHalfEdgeDataEquiv.symm_apply_eq).mpr heq.symm)

/-- Slot of crossing `i` carrying corner `k : Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
def cornerSlot (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) : Fin 4 :=
  D.overOutgoingSlot i + if D.crossingSign i = 1 then k else ![1, 0, 3, 2] k

theorem cornerSlot_def (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.cornerSlot i k =
      D.overOutgoingSlot i + if D.crossingSign i = 1 then k else ![1, 0, 3, 2] k := (rfl)

/-- Corner `k : Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`) face at crossing `i`. -/
def cornerFace (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) : D.toPDCode.Face :=
  D.toPDCode.face (D.crossing i (D.cornerSlot i k))

theorem cornerFace_def (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.cornerFace i k = D.toPDCode.face (D.crossing i (D.cornerSlot i k)) := (rfl)

/-- Corner `a` (index `0`) face at crossing `i`. -/
def cornerA (D : OrientedPDCode n) (i : Fin n) : D.toPDCode.Face := D.cornerFace i 0

/-- Corner `b` (index `1`) face at crossing `i`. -/
def cornerB (D : OrientedPDCode n) (i : Fin n) : D.toPDCode.Face := D.cornerFace i 1

/-- Corner `c` (index `2`) face at crossing `i`. -/
def cornerC (D : OrientedPDCode n) (i : Fin n) : D.toPDCode.Face := D.cornerFace i 2

/-- Corner `d` (index `3`) face at crossing `i`. -/
def cornerD (D : OrientedPDCode n) (i : Fin n) : D.toPDCode.Face := D.cornerFace i 3

theorem cornerA_def (D : OrientedPDCode n) (i : Fin n) : D.cornerA i = D.cornerFace i 0 := (rfl)

theorem cornerB_def (D : OrientedPDCode n) (i : Fin n) : D.cornerB i = D.cornerFace i 1 := (rfl)

theorem cornerC_def (D : OrientedPDCode n) (i : Fin n) : D.cornerC i = D.cornerFace i 2 := (rfl)

theorem cornerD_def (D : OrientedPDCode n) (i : Fin n) : D.cornerD i = D.cornerFace i 3 := (rfl)

/-- Opposite corners `k` and `k + 2` occupy opposite slots `s` and `s + 2`. -/
theorem cornerSlot_add_two (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.cornerSlot i (k + 2) = D.cornerSlot i k + 2 := by
  rw [cornerSlot_def, cornerSlot_def]; split_ifs
  · abel
  · fin_cases k <;> simp [add_assoc]

/-- Opposite corner faces witness `PDCode.IsNugatoryCrossing`. -/
theorem isNugatoryCrossing_iff_corners (D : OrientedPDCode n) (i : Fin n) :
    D.toPDCode.IsNugatoryCrossing i ↔ D.cornerA i = D.cornerC i ∨ D.cornerB i = D.cornerD i := by
  have h2 : D.cornerSlot i 2 = D.cornerSlot i 0 + 2 := D.cornerSlot_add_two i 0
  have h3 : D.cornerSlot i 3 = D.cornerSlot i 1 + 2 := D.cornerSlot_add_two i 1
  rw [PDCode.isNugatoryCrossing_iff, cornerA_def, cornerB_def, cornerC_def, cornerD_def,
    cornerFace_def, cornerFace_def, cornerFace_def, cornerFace_def, h2, h3,
    cornerSlot_def, cornerSlot_def]
  rcases D.crossingSign_eq_one_or_neg_one i with hs | hs
  · simp only [hs, ↓reduceIte]
    generalize D.overOutgoingSlot i = s
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals dsimp; tauto
  · simp only [hs, (by decide : (-1 : ℤ) ≠ 1), ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    generalize D.overOutgoingSlot i = s
    obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    all_goals dsimp; tauto

/-- Mirroring swaps corner slots `0 ↔ 2` (`a ↔ c`) while fixing `1` (`b`) and `3` (`d`). -/
theorem cornerSlot_mirror (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.mirror.cornerSlot i k = D.cornerSlot i ((![2, 1, 0, 3] : Fin 4 → Fin 4) k) := by
  rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
    crossingSign_mirror, crossingSign_def]
  simp only [mirror_toPDCode, PDCode.mirror_overPair, PDCode.crossing_mirror, mirror_orientation]
  cases hop : D.overPair i <;> cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> fin_cases k <;> decide

/-- Orientation reversal shifts corner slots by `2`, swapping `a ↔ c` and `b ↔ d`. -/
theorem cornerSlot_reverse (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.reverse.cornerSlot i k = D.cornerSlot i (k + 2) := by
  rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
    crossingSign_reverse, crossingSign_def]
  simp only [reverse_toPDCode, reverse_orientation]
  cases hop : D.overPair i <;> cases h0 : D.orientation (D.crossing i 0) <;>
    cases h1 : D.orientation (D.crossing i 1) <;> fin_cases k <;> decide

/-- Canonical face bijection between `D` and its mirror image `D.mirror`. -/
noncomputable def mirrorFaceEquiv (D : OrientedPDCode n) :
    D.toPDCode.Face ≃ D.mirror.toPDCode.Face :=
  PDCode.faceEquivOfConj D.toPDCode D.mirror.toPDCode (Equiv.refl _)
    (by ext x; simp [PDCode.facePerm_mirror])

@[simp] theorem mirrorFaceEquiv_face (D : OrientedPDCode n) (h : Fin (4 * n)) :
    D.mirrorFaceEquiv (D.toPDCode.face h) = D.mirror.toPDCode.face h :=
  PDCode.faceEquivOfConj_face _ _ _ _ h

/-- Canonical face bijection between `D` and its orientation reversal `D.reverse`. -/
def reverseFaceEquiv (D : OrientedPDCode n) :
    D.toPDCode.Face ≃ D.reverse.toPDCode.Face :=
  PDCode.faceCast D.reverse_toPDCode.symm

@[simp] theorem reverseFaceEquiv_face (D : OrientedPDCode n) (h : Fin (4 * n)) :
    D.reverseFaceEquiv (D.toPDCode.face h) = D.reverse.toPDCode.face h :=
  PDCode.faceCast_face _ h

/-- Mirroring swaps corners `a ↔ c` and preserves corners `b` and `d`. -/
theorem cornerFace_mirror (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.mirror.cornerFace i k =
      D.mirrorFaceEquiv (D.cornerFace i ((![2, 1, 0, 3] : Fin 4 → Fin 4) k)) := by
  simp [cornerFace_def, cornerSlot_mirror]

/-- Orientation reversal swaps opposite corners `a ↔ c` and `b ↔ d`. -/
theorem cornerFace_reverse (D : OrientedPDCode n) (i : Fin n) (k : Fin 4) :
    D.reverse.cornerFace i k = D.reverseFaceEquiv (D.cornerFace i (k + 2)) := by
  simp [cornerFace_def, cornerSlot_reverse]

end OrientedPDCode

/-! ### Face bijections under `relabel`, `rotateCrossing`, `reidemeisterOne`, and `adjoinKink` -/

namespace PDCode

variable {n m : ℕ}

/-- Canonical face bijection induced by relabelling half-edges and crossings. -/
noncomputable def relabelFaceEquiv (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : D.Face ≃ (D.relabel half cross).Face :=
  faceEquivOfConj D (D.relabel half cross) half (D.facePerm_relabel half cross)

@[simp] theorem relabelFaceEquiv_face (D : PDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (h : Fin (4 * n)) :
    D.relabelFaceEquiv half cross (D.face h) = (D.relabel half cross).face (half h) :=
  faceEquivOfConj_face _ _ _ _ h

/-- Canonical face bijection induced by rotating the starting slot of crossing `j`. -/
noncomputable def rotateCrossingFaceEquiv (D : PDCode n) (j : Fin n) :
    D.Face ≃ (D.rotateCrossing j).Face :=
  faceEquivOfConj D (D.rotateCrossing j) (Equiv.refl _)
    (by ext x; simp [D.facePerm_rotateCrossing j])

@[simp] theorem rotateCrossingFaceEquiv_face (D : PDCode n) (j : Fin n) (h : Fin (4 * n)) :
    D.rotateCrossingFaceEquiv j (D.face h) = (D.rotateCrossing j).face h :=
  faceEquivOfConj_face _ _ _ _ h

/-! #### Reidemeister I (`reidemeisterOne`) and isolated kink (`adjoinKink`) -/

private theorem facePerm_reidemeisterOne_eq (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    (D.reidemeisterOne h b).facePerm = (halfEdgeSuccEquiv n).permCongr
      (Perm.sumCongr D.facePerm (1 : Perm (Fin 4)) *
        swap (.inl (D.crossingRotation⁻¹ h)) (.inr 0) *
        swap (.inl (D.crossingRotation⁻¹ (D.edgePair.val h))) (.inr 3) *
        swap (.inl (D.crossingRotation⁻¹ (D.edgePair.val h))) (.inr 1)) := by
  refine Perm.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (halfEdgeSuccEquiv n).surjective x
  have hrot (w : Fin (4 * n) ⊕ Fin 4) :
      (D.reidemeisterOne h b).crossingRotation (halfEdgeSuccEquiv n w) =
        halfEdgeSuccEquiv n (Perm.sumCongr D.crossingRotation (finRotate 4) w) := by
    simp [crossingRotation_reidemeisterOne]
  rw [facePerm_apply, hrot, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hne : D.crossingRotation.symm h ≠ D.crossingRotation.symm (D.edgePair.val h) :=
    D.crossingRotation.symm.injective.ne (D.edgePair.apply_ne h).symm
  rcases z with x | s
  · simp only [Perm.sumCongr_apply, Sum.map_inl]
    by_cases hx1 : D.crossingRotation x = h
    · have hx : x = D.crossingRotation.symm h := D.crossingRotation.injective (by simpa using hx1)
      subst hx
      rw [D.crossingRotation.apply_symm_apply, D.reidemeisterOne_edgePair_inl_self]
      apply congrArg (halfEdgeSuccEquiv n)
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne, hne]
    · by_cases hx2 : D.crossingRotation x = D.edgePair.val h
      · have hx : x = D.crossingRotation.symm (D.edgePair.val h) :=
          D.crossingRotation.injective (by simpa using hx2)
        subst hx
        rw [D.crossingRotation.apply_symm_apply, D.reidemeisterOne_edgePair_inl_edgePair]
        apply congrArg (halfEdgeSuccEquiv n)
        simp [Perm.mul_apply, swap_apply_of_ne_of_ne]
      · have hx1' : x ≠ D.crossingRotation.symm h := fun h' ↦ hx1 (by simp [h'])
        have hx2' : x ≠ D.crossingRotation.symm (D.edgePair.val h) := fun h' ↦ hx2 (by simp [h'])
        rw [D.reidemeisterOne_edgePair_inl_of_ne h b hx1 hx2]
        apply congrArg (halfEdgeSuccEquiv n)
        simp [Perm.mul_apply, swap_apply_of_ne_of_ne, hx1', hx2', facePerm_apply]
  · obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
    · simp only [Perm.sumCongr_apply, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        D.reidemeisterOne_edgePair_inr_one]
      apply congrArg (halfEdgeSuccEquiv n)
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply]
    · simp only [Perm.sumCongr_apply, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        D.reidemeisterOne_edgePair_inr_two]
      apply congrArg (halfEdgeSuccEquiv n)
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne]
    · simp only [Perm.sumCongr_apply, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        D.reidemeisterOne_edgePair_inr_three]
      apply congrArg (halfEdgeSuccEquiv n)
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne]
    · simp only [Perm.sumCongr_apply, Sum.map_inr, finRotate_apply, Fin.reduceAdd,
        D.reidemeisterOne_edgePair_inr_zero]
      apply congrArg (halfEdgeSuccEquiv n)
      simp [Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply, D.edgePair.apply_apply,
        hne.symm]

/-- The unique monogon face created by `D.reidemeisterOne h b` at slot `2` of `Fin.last n`. -/
def reidemeisterOneMonogon (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    (D.reidemeisterOne h b).Face :=
  (D.reidemeisterOne h b).face ((D.reidemeisterOne h b).crossing (Fin.last n) 2)

@[simp] theorem facePerm_reidemeisterOne_monogon (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    (D.reidemeisterOne h b).facePerm (halfEdgeSuccEquiv n (.inr 2)) =
      halfEdgeSuccEquiv n (.inr 2) := by
  rw [facePerm_reidemeisterOne_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  simp [Perm.mul_apply, swap_apply_of_ne_of_ne]

/-- Faces of slots `0, 1, 3` at the new kink crossing `Fin.last n` of `D.reidemeisterOne h b`. -/
theorem face_reidemeisterOne_last (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    let D' := D.reidemeisterOne h b
    D'.face (D'.crossing (Fin.last n) 0) = D'.face (halfEdgeSuccEquiv n (.inl (D.edgePair.val h))) ∧
    D'.face (D'.crossing (Fin.last n) 1) = D'.face (halfEdgeSuccEquiv n (.inl h)) ∧
    D'.face (D'.crossing (Fin.last n) 3) = D'.face (halfEdgeSuccEquiv n (.inl h)) := by
  intro D'
  have hcr (s : Fin 4) : D'.crossing (Fin.last n) s = halfEdgeSuccEquiv n (.inr s) := by
    simp [D', crossing_apply, crossingSlotEquiv_succ_last]
  have h3 : D'.face (halfEdgeSuccEquiv n (.inr 3)) = D'.face (halfEdgeSuccEquiv n (.inl h)) := by
    rw [← D'.face_facePerm (halfEdgeSuccEquiv n (.inr 3)), facePerm_reidemeisterOne_eq,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply, D.edgePair.apply_apply]
  refine ⟨?_, ?_, by rw [hcr 3]; exact h3⟩
  · rw [hcr 0, ← D'.face_facePerm (halfEdgeSuccEquiv n (.inr 0)), facePerm_reidemeisterOne_eq,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne, facePerm_apply]
  · rw [hcr 1, ← h3, ← D'.face_facePerm (halfEdgeSuccEquiv n (.inr 1)),
      facePerm_reidemeisterOne_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne]

/-- Peeling a right-multiplied swap `(σ * swap a b)` at a fixed point `b` off a `SameCycle`
relation on elements away from `b`. -/
theorem sameCycle_peel_swap {α : Type*} [DecidableEq α] {σ : Perm α} {a b u v : α}
    (hb : σ b = b) (hu : u ≠ b) (hv : v ≠ b) :
    (σ * swap a b).SameCycle u v ↔ σ.SameCycle u v :=
  sameCycle_mul_swap_iff_of_apply_eq_self hb hu hv

/-- Old half-edges stay in the same face cycle across `reidemeisterOne` iff they did in `D`. -/
theorem sameCycle_facePerm_reidemeisterOne_inl (D : PDCode n) (h : Fin (4 * n)) (b : Bool)
    (x y : Fin (4 * n)) :
    (D.reidemeisterOne h b).facePerm.SameCycle (halfEdgeSuccEquiv n (.inl x))
        (halfEdgeSuccEquiv n (.inl y)) ↔ D.facePerm.SameCycle x y := by
  rw [facePerm_reidemeisterOne_eq, sameCycle_permCongr,
    sameCycle_peel_swap (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne]) (by simp) (by simp),
    sameCycle_peel_swap (by simp [Perm.mul_apply, swap_apply_of_ne_of_ne]) (by simp) (by simp),
    sameCycle_peel_swap (by simp) (by simp) (by simp), Perm.sameCycle_sumCongr_inl]

private theorem reidemeisterOne_old_face_inv (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    ∀ x y, D.facePerm.SameCycle x y →
      (D.reidemeisterOne h b).face (halfEdgeSuccEquiv n (.inl x)) =
        (D.reidemeisterOne h b).face (halfEdgeSuccEquiv n (.inl y)) :=
  fun x y hxy ↦ ((D.reidemeisterOne h b).face_eq_face_iff).mpr
    ((sameCycle_facePerm_reidemeisterOne_inl D h b x y).mpr hxy)

private theorem reidemeisterOneFaceMap_bijective (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    Function.Bijective
      (Option.elim' (D.reidemeisterOneMonogon h b)
        (faceLift D (fun x ↦ (D.reidemeisterOne h b).face (halfEdgeSuccEquiv n (.inl x)))
          (reidemeisterOne_old_face_inv D h b))) := by
  let D' := D.reidemeisterOne h b
  have hcr (s : Fin 4) : D'.crossing (Fin.last n) s = halfEdgeSuccEquiv n (.inr s) := by
    simp [D', crossing_apply, crossingSlotEquiv_succ_last]
  refine ⟨?_, ?_⟩
  · have hne (x : Fin (4 * n)) :
        D.reidemeisterOneMonogon h b ≠ D'.face (halfEdgeSuccEquiv n (.inl x)) := by
      intro heq; rw [reidemeisterOneMonogon, hcr 2, face_eq_face_iff] at heq
      exact Sum.inr_ne_inl ((halfEdgeSuccEquiv n).injective
        (heq.eq_of_left (facePerm_reidemeisterOne_monogon D h b)))
    rintro (_ | u) (_ | v) huv
    · rfl
    · obtain ⟨x, rfl⟩ := D.face_surjective v
      simp only [Option.elim'_none, Option.elim'_some, faceLift_face] at huv
      exact absurd huv (hne x)
    · obtain ⟨x, rfl⟩ := D.face_surjective u
      simp only [Option.elim'_none, Option.elim'_some, faceLift_face] at huv
      exact absurd huv.symm (hne x)
    · obtain ⟨x, rfl⟩ := D.face_surjective u; obtain ⟨y, rfl⟩ := D.face_surjective v
      simp only [Option.elim'_some, faceLift_face] at huv
      rw [face_eq_face_iff, sameCycle_facePerm_reidemeisterOne_inl] at huv
      exact congrArg some ((D.face_eq_face_iff).mpr huv)
  · have hlast := D.face_reidemeisterOne_last h b
    intro f; obtain ⟨y, rfl⟩ := D'.face_surjective f
    obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
    · exact ⟨some (D.face x), by simp [D']⟩
    · rw [← hcr s]
      obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
      · exact ⟨some (D.face (D.edgePair.val h)), by
          rw [Option.elim'_some, faceLift_face]; exact hlast.1.symm⟩
      · exact ⟨some (D.face h), by
          rw [Option.elim'_some, faceLift_face]; exact hlast.2.1.symm⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (D.face h), by
          rw [Option.elim'_some, faceLift_face]; exact hlast.2.2.symm⟩

/-- Explicit face bijection `Option D.Face ≃ (D.reidemeisterOne h b).Face`. -/
noncomputable def reidemeisterOneFaceEquiv (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    Option D.Face ≃ (D.reidemeisterOne h b).Face :=
  Equiv.ofBijective _ (reidemeisterOneFaceMap_bijective D h b)

@[simp] theorem reidemeisterOneFaceEquiv_none (D : PDCode n) (h : Fin (4 * n)) (b : Bool) :
    D.reidemeisterOneFaceEquiv h b none = D.reidemeisterOneMonogon h b := (rfl)

@[simp] theorem reidemeisterOneFaceEquiv_some_face (D : PDCode n) (h : Fin (4 * n)) (b : Bool)
    (x : Fin (4 * n)) :
    D.reidemeisterOneFaceEquiv h b (some (D.face x)) =
      (D.reidemeisterOne h b).face (halfEdgeSuccEquiv n (.inl x)) := by
  simp [reidemeisterOneFaceEquiv]

/-- The newly created monogon face is distinct from every transported old face. -/
theorem reidemeisterOneMonogon_ne_some (D : PDCode n) (h : Fin (4 * n)) (b : Bool) (f : D.Face) :
    D.reidemeisterOneMonogon h b ≠ D.reidemeisterOneFaceEquiv h b (some f) := by
  intro heq
  rw [← D.reidemeisterOneFaceEquiv_none h b] at heq
  cases (D.reidemeisterOneFaceEquiv h b).injective heq

private theorem facePerm_adjoinKink (D : PDCode n) (b : Bool) :
    (D.adjoinKink b).facePerm = (halfEdgeSuccEquiv n).permCongr
      (Perm.sumCongr D.facePerm (slotSmoothing true * finRotate 4)) := by
  have hrot : (D.adjoinKink b).crossingRotation =
      (halfEdgeSuccEquiv n).permCongr (Perm.sumCongr D.crossingRotation (finRotate 4)) :=
    eq_permCongr_sumCongr_of_halfEdge_eq (adjoinKink_halfEdge D b) (fun _ ↦ finRotate 4)
      (fun i s ↦ by rw [crossingRotation_crossing, finRotate_apply])
      (fun i s ↦ by rw [crossingRotation_crossing, finRotate_apply])
  rw [facePerm_def, adjoinKink_edgePair_val, hrot, ← Equiv.permCongr_mul, Perm.sumCongr_mul,
    facePerm_def]

private theorem slotSmoothing_true_mul_finRotate :
    slotSmoothing true * finRotate 4 = Equiv.swap (1 : Fin 4) 3 := by
  ext s; simp only [Perm.mul_apply, finRotate_apply, slotSmoothing_true]; fin_cases s <;> decide

private theorem adjoinKink_old_inv (D : PDCode n) (b : Bool) :
    ∀ x y, D.facePerm.SameCycle x y →
      (D.adjoinKink b).face (halfEdgeSuccEquiv n (.inl x)) =
        (D.adjoinKink b).face (halfEdgeSuccEquiv n (.inl y)) :=
  fun _ _ hxy ↦ ((D.adjoinKink b).face_eq_face_iff).mpr (by
    rw [facePerm_adjoinKink, sameCycle_permCongr, Perm.sameCycle_sumCongr_inl]; exact hxy)

private theorem adjoinKink_back_inv (D : PDCode n) (b : Bool) :
    ∀ x y, (D.adjoinKink b).facePerm.SameCycle x y →
      Sum.map D.face (![0, 1, 2, 1] : Fin 4 → Fin 3) ((halfEdgeSuccEquiv n).symm x) =
        Sum.map D.face (![0, 1, 2, 1] : Fin 4 → Fin 3) ((halfEdgeSuccEquiv n).symm y) := by
  intro x y hxy
  rw [facePerm_adjoinKink, sameCycle_permCongr_symm] at hxy
  rcases h1 : (halfEdgeSuccEquiv n).symm x with a | s <;>
    rcases h2 : (halfEdgeSuccEquiv n).symm y with a' | s' <;> rw [h1, h2] at hxy
  · exact congrArg Sum.inl ((D.face_eq_face_iff).mpr (Perm.sameCycle_sumCongr_inl.mp hxy))
  · exact absurd hxy (Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _)
  · exact absurd hxy.symm (Perm.not_sameCycle_sumCongr_inl_inr _ _ _ _)
  · have hs := Perm.sameCycle_sumCongr_inr.mp hxy
    rw [slotSmoothing_true_mul_finRotate] at hs
    exact congrArg Sum.inr (hs.apply_eq_of_apply_eq (by decide))

/-- Explicit face bijection `D.Face ⊕ Fin 3 ≃ (D.adjoinKink b).Face`. -/
noncomputable def adjoinKinkFaceEquiv (D : PDCode n) (b : Bool) :
    D.Face ⊕ Fin 3 ≃ (D.adjoinKink b).Face where
  toFun := Sum.elim
    (faceLift D (fun x ↦ (D.adjoinKink b).face (halfEdgeSuccEquiv n (.inl x)))
      (adjoinKink_old_inv D b))
    (fun k ↦ (D.adjoinKink b).face ((D.adjoinKink b).crossing (Fin.last n) (![0, 1, 2] k)))
  invFun := faceLift (D.adjoinKink b)
    (fun y ↦ Sum.map D.face (![0, 1, 2, 1] : Fin 4 → Fin 3) ((halfEdgeSuccEquiv n).symm y))
    (adjoinKink_back_inv D b)
  left_inv u := by
    rcases u with c | k
    · obtain ⟨x, rfl⟩ := D.face_surjective c
      simp
    · rw [Sum.elim_inr, faceLift_face, adjoinKink_crossing_last, symm_apply_apply, Sum.map_inr]
      fin_cases k <;> rfl
  right_inv c := by
    obtain ⟨y, rfl⟩ := (D.adjoinKink b).face_surjective c
    obtain ⟨x | s, rfl⟩ := (halfEdgeSuccEquiv n).surjective y
    · simp
    · rw [faceLift_face, symm_apply_apply, Sum.map_inr, Sum.elim_inr, adjoinKink_crossing_last,
        face_eq_face_iff, facePerm_adjoinKink, sameCycle_permCongr, Perm.sameCycle_sumCongr_inr,
        slotSmoothing_true_mul_finRotate]
      fin_cases s
      · exact SameCycle.refl _ _
      · exact SameCycle.refl _ _
      · exact SameCycle.refl _ _
      · exact ⟨1, by decide⟩

@[simp] theorem adjoinKinkFaceEquiv_inl_face (D : PDCode n) (b : Bool) (x : Fin (4 * n)) :
    D.adjoinKinkFaceEquiv b (.inl (D.face x)) =
      (D.adjoinKink b).face (halfEdgeSuccEquiv n (.inl x)) := by
  simp [adjoinKinkFaceEquiv]

@[simp] theorem adjoinKinkFaceEquiv_inr (D : PDCode n) (b : Bool) (k : Fin 3) :
    D.adjoinKinkFaceEquiv b (.inr k) =
      (D.adjoinKink b).face ((D.adjoinKink b).crossing (Fin.last n) (![0, 1, 2] k)) := (rfl)

/-- Every slot `s : Fin 4` of the adjoined kink maps to `![0, 1, 2, 1] s` under
`adjoinKinkFaceEquiv`. -/
theorem face_adjoinKink_last (D : PDCode n) (b : Bool) (s : Fin 4) :
    (D.adjoinKink b).face ((D.adjoinKink b).crossing (Fin.last n) s) =
      D.adjoinKinkFaceEquiv b (.inr (![0, 1, 2, 1] s)) := by
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> decide
  · rfl
  · rfl
  · rfl
  · change _ = D.adjoinKinkFaceEquiv b (.inr 1)
    rw [adjoinKinkFaceEquiv_inr, adjoinKink_crossing_last, adjoinKink_crossing_last,
      face_eq_face_iff, facePerm_adjoinKink, sameCycle_permCongr, Perm.sameCycle_sumCongr_inr,
      slotSmoothing_true_mul_finRotate]
    exact ⟨1, by decide⟩

end PDCode

/-! ### Oriented face bijections and corner transport for symmetries and Reidemeister I -/

namespace OrientedPDCode

variable {n m : ℕ}

/-- Canonical face bijection induced by relabelling an oriented PD-code. -/
noncomputable def relabelFaceEquiv (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) : D.toPDCode.Face ≃ (D.relabel half cross).toPDCode.Face :=
  (D.toPDCode.relabelFaceEquiv half cross).trans
    (PDCode.faceCast (D.relabel_toPDCode half cross).symm)

@[simp] theorem relabelFaceEquiv_face (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (h : Fin (4 * n)) :
    D.relabelFaceEquiv half cross (D.toPDCode.face h) =
      (D.relabel half cross).toPDCode.face (half h) := by simp [relabelFaceEquiv]

/-- Relabelling transports every corner face via `relabelFaceEquiv`. -/
theorem cornerFace_relabel (D : OrientedPDCode n) (half : Fin (4 * n) ≃ Fin (4 * m))
    (cross : Fin n ≃ Fin m) (i : Fin m) (k : Fin 4) :
    (D.relabel half cross).cornerFace i k =
      D.relabelFaceEquiv half cross (D.cornerFace (cross.symm i) k) := by
  have hslot : (D.relabel half cross).cornerSlot i k = D.cornerSlot (cross.symm i) k := by
    simp [cornerSlot_def, overOutgoingSlot_def, crossingSign_def]
  rw [cornerFace_def, cornerFace_def, hslot, relabelFaceEquiv_face]
  exact congrArg (D.relabel half cross).toPDCode.face
    (by rw [relabel_toPDCode, PDCode.crossing_relabel])

/-- Canonical face bijection induced by rotating the starting slot of crossing `j`. -/
noncomputable def rotateCrossingFaceEquiv (D : OrientedPDCode n) (j : Fin n) :
    D.toPDCode.Face ≃ (D.rotateCrossing j).toPDCode.Face :=
  (D.toPDCode.rotateCrossingFaceEquiv j).trans (PDCode.faceCast (D.toPDCode_rotateCrossing j).symm)

@[simp] theorem rotateCrossingFaceEquiv_face (D : OrientedPDCode n) (j : Fin n) (h : Fin (4 * n)) :
    D.rotateCrossingFaceEquiv j (D.toPDCode.face h) = (D.rotateCrossing j).toPDCode.face h := by
  simp [rotateCrossingFaceEquiv]

/-- Rotating a crossing preserves every corner face via `rotateCrossingFaceEquiv`. -/
theorem cornerFace_rotateCrossing (D : OrientedPDCode n) (j i : Fin n) (k : Fin 4) :
    (D.rotateCrossing j).cornerFace i k = D.rotateCrossingFaceEquiv j (D.cornerFace i k) := by
  rw [cornerFace_def, cornerFace_def, rotateCrossingFaceEquiv_face]
  by_cases hij : i = j
  · subst hij
    have hrot_slot : (D.rotateCrossing i).cornerSlot i k + 1 = D.cornerSlot i k := by
      rw [cornerSlot_def, cornerSlot_def, overOutgoingSlot_def, overOutgoingSlot_def,
        crossingSign_rotateCrossing, crossingSign_def]
      simp only [toPDCode_rotateCrossing, PDCode.rotateCrossing_overPair_self,
        PDCode.crossing_apply, PDCode.rotateCrossing_crossing_self, rotateCrossing_orientation]
      have h2 := D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) rfl
      have h3 := D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) rfl
      simp only [PDCode.crossing_apply] at h2 h3
      cases hop : D.overPair i <;>
        cases h0 : D.orientation (D.halfEdge (PDCode.crossingSlotEquiv n (i, 0))) <;>
        cases h1 : D.orientation (D.halfEdge (PDCode.crossingSlotEquiv n (i, 1))) <;>
        fin_cases k <;> simp_all
    exact congrArg (D.rotateCrossing i).toPDCode.face (by
      rw [PDCode.crossing_apply, toPDCode_rotateCrossing, PDCode.rotateCrossing_crossing_self,
        ← PDCode.crossing_apply, hrot_slot])
  · have hslot : (D.rotateCrossing j).cornerSlot i k = D.cornerSlot i k := by
      simp [cornerSlot_def, overOutgoingSlot_def, crossingSign_rotateCrossing,
        PDCode.crossing_apply, hij]
    rw [hslot]
    exact congrArg (D.rotateCrossing j).toPDCode.face (by
      rw [PDCode.crossing_apply, toPDCode_rotateCrossing,
        PDCode.rotateCrossing_crossing_of_ne _ _ hij, ← PDCode.crossing_apply])

/-- Explicit face bijection `Option D.toPDCode.Face ≃ (D.reidemeisterOne h b).toPDCode.Face`. -/
noncomputable def reidemeisterOneFaceEquiv (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    Option D.toPDCode.Face ≃ (D.reidemeisterOne h b).toPDCode.Face :=
  (D.toPDCode.reidemeisterOneFaceEquiv h b).trans
    (PDCode.faceCast (D.toPDCode_reidemeisterOne h b).symm)

@[simp] theorem reidemeisterOneFaceEquiv_some_face (D : OrientedPDCode n) (h : Fin (4 * n))
    (b : Bool) (x : Fin (4 * n)) :
    D.reidemeisterOneFaceEquiv h b (some (D.toPDCode.face x)) =
      (D.reidemeisterOne h b).toPDCode.face (PDCode.halfEdgeSuccEquiv n (.inl x)) := by
  simp [reidemeisterOneFaceEquiv]

@[simp] theorem reidemeisterOneFaceEquiv_none (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    D.reidemeisterOneFaceEquiv h b none =
      (D.reidemeisterOne h b).toPDCode.face ((D.reidemeisterOne h b).crossing (Fin.last n) 2) := by
  simp only [reidemeisterOneFaceEquiv, Equiv.trans_apply, PDCode.reidemeisterOneFaceEquiv_none,
    PDCode.reidemeisterOneMonogon, PDCode.faceCast_face, toPDCode_reidemeisterOne]

/-- Old crossings transport every corner face along `reidemeisterOneFaceEquiv ∘ some`. -/
theorem cornerFace_reidemeisterOne_castSucc (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool)
    (i : Fin n) (k : Fin 4) :
    (D.reidemeisterOne h b).cornerFace i.castSucc k =
      D.reidemeisterOneFaceEquiv h b (some (D.cornerFace i k)) := by
  have hslot : (D.reidemeisterOne h b).cornerSlot i.castSucc k = D.cornerSlot i k := by
    simp [cornerSlot_def, overOutgoingSlot_def, crossingSign_reidemeisterOne_castSucc]
  rw [cornerFace_def, cornerFace_def, hslot, reidemeisterOneFaceEquiv_some_face]
  exact congrArg (D.reidemeisterOne h b).toPDCode.face (by
    rw [PDCode.crossing_apply, toPDCode_reidemeisterOne, PDCode.crossingSlotEquiv_succ_castSucc,
      PDCode.reidemeisterOne_crossing_castSucc])

/-- Exact corner-face tuple at `Fin.last n` of `D.reidemeisterOne h b`. -/
theorem corners_reidemeisterOne_last (D : OrientedPDCode n) (h : Fin (4 * n)) (b : Bool) :
    let D' := D.reidemeisterOne h b
    let φ := D.reidemeisterOneFaceEquiv h b
    D'.cornerA (Fin.last n) = φ (some (D.toPDCode.face h)) ∧
    D'.cornerC (Fin.last n) = φ (some (D.toPDCode.face h)) ∧
    D'.cornerB (Fin.last n) =
      (if D.orientation h then φ none else φ (some (D.toPDCode.face (D.edgePair.val h)))) ∧
    D'.cornerD (Fin.last n) =
      (if D.orientation h then φ (some (D.toPDCode.face (D.edgePair.val h))) else φ none) := by
  intro D' φ
  let hcast := PDCode.faceCast (D.toPDCode_reidemeisterOne h b).symm
  have hlast := D.toPDCode.face_reidemeisterOne_last h b
  have hl0 : D'.toPDCode.face (D'.crossing (Fin.last n) 0) =
      φ (some (D.toPDCode.face (D.edgePair.val h))) := by
    rw [reidemeisterOneFaceEquiv_some_face]
    simpa [D', hcast, toPDCode_reidemeisterOne] using congrArg hcast hlast.1
  have hl1 : D'.toPDCode.face (D'.crossing (Fin.last n) 1) = φ (some (D.toPDCode.face h)) := by
    rw [reidemeisterOneFaceEquiv_some_face]
    simpa [D', hcast, toPDCode_reidemeisterOne] using congrArg hcast hlast.2.1
  have hl2 : D'.toPDCode.face (D'.crossing (Fin.last n) 2) = φ none :=
    (reidemeisterOneFaceEquiv_none D h b).symm
  have hl3 : D'.toPDCode.face (D'.crossing (Fin.last n) 3) = φ (some (D.toPDCode.face h)) := by
    rw [reidemeisterOneFaceEquiv_some_face]
    simpa [D', hcast, toPDCode_reidemeisterOne] using congrArg hcast hlast.2.2
  have hslot (k : Fin 4) :
      D'.cornerSlot (Fin.last n) k =
        (if b then (if D.orientation h then 1 else 3) else (if D.orientation h then 2 else 0)) +
          if b then k else ![1, 0, 3, 2] k := by
    rw [cornerSlot_def, overOutgoingSlot_def, crossingSign_reidemeisterOne_last]
    cases ho : D.orientation h <;> cases b <;>
      simp [D', PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_last,
        toPDCode_reidemeisterOne, ho]
  simp only [cornerA_def, cornerB_def, cornerC_def, cornerD_def, cornerFace_def, hslot]
  cases ho : D.orientation h <;> cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceAdd, hl0, hl1, hl2, hl3, and_self]

/-- Explicit face bijection `D.toPDCode.Face ⊕ Fin 3 ≃ (D.adjoinKink o b).toPDCode.Face`. -/
noncomputable def adjoinKinkFaceEquiv (D : OrientedPDCode n) (o b : Bool) :
    D.toPDCode.Face ⊕ Fin 3 ≃ (D.adjoinKink o b).toPDCode.Face :=
  (D.toPDCode.adjoinKinkFaceEquiv b).trans (PDCode.faceCast (D.toPDCode_adjoinKink o b).symm)

@[simp] theorem adjoinKinkFaceEquiv_inl_face (D : OrientedPDCode n) (o b : Bool) (x : Fin (4 * n)) :
    D.adjoinKinkFaceEquiv o b (.inl (D.toPDCode.face x)) =
      (D.adjoinKink o b).toPDCode.face (PDCode.halfEdgeSuccEquiv n (.inl x)) := by
  simp [adjoinKinkFaceEquiv]

@[simp] theorem adjoinKinkFaceEquiv_inr (D : OrientedPDCode n) (o b : Bool) (k : Fin 3) :
    D.adjoinKinkFaceEquiv o b (.inr k) =
      (D.adjoinKink o b).toPDCode.face
        ((D.adjoinKink o b).crossing (Fin.last n) (![0, 1, 2] k)) := by
  simp [adjoinKinkFaceEquiv, toPDCode_adjoinKink]

/-- Old crossings transport every corner face along `adjoinKinkFaceEquiv ∘ .inl`. -/
theorem cornerFace_adjoinKink_castSucc (D : OrientedPDCode n) (o b : Bool) (i : Fin n)
    (k : Fin 4) :
    (D.adjoinKink o b).cornerFace i.castSucc k =
      D.adjoinKinkFaceEquiv o b (.inl (D.cornerFace i k)) := by
  have hslot : (D.adjoinKink o b).cornerSlot i.castSucc k = D.cornerSlot i k := by
    simp [cornerSlot_def, overOutgoingSlot_def, crossingSign_adjoinKink_castSucc]
  rw [cornerFace_def, cornerFace_def, hslot, adjoinKinkFaceEquiv_inl_face]
  exact congrArg (D.adjoinKink o b).toPDCode.face
    (by rw [toPDCode_adjoinKink, PDCode.adjoinKink_crossing_castSucc])

/-- Exact corner-face tuple at `Fin.last n` of `D.adjoinKink o b`. -/
theorem corners_adjoinKink_last (D : OrientedPDCode n) (o b : Bool) :
    let D' := D.adjoinKink o b
    let φ := D.adjoinKinkFaceEquiv o b
    D'.cornerA (Fin.last n) = φ (.inr 1) ∧ D'.cornerC (Fin.last n) = φ (.inr 1) ∧
    D'.cornerB (Fin.last n) = φ (.inr (if o then 2 else 0)) ∧
    D'.cornerD (Fin.last n) = φ (.inr (if o then 0 else 2)) := by
  intro D' φ
  have hl (s : Fin 4) :
      D'.toPDCode.face (D'.crossing (Fin.last n) s) = φ (.inr (![0, 1, 2, 1] s)) := by
    simpa [D', φ, adjoinKinkFaceEquiv, toPDCode_adjoinKink] using
      congrArg (PDCode.faceCast (D.toPDCode_adjoinKink o b).symm)
        (D.toPDCode.face_adjoinKink_last b s)
  have hslot (k : Fin 4) :
      D'.cornerSlot (Fin.last n) k =
        (if b then (if o then 1 else 3) else (if o then 2 else 0)) +
          if b then k else ![1, 0, 3, 2] k := by
    rw [cornerSlot_def, overOutgoingSlot_def, crossingSign_adjoinKink_last]
    cases b <;> cases o <;> simp [D']
  simp only [cornerA_def, cornerB_def, cornerC_def, cornerD_def, cornerFace_def, hslot]
  cases o <;> cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceAdd, hl, and_self]

end OrientedPDCode

end TauCeti
