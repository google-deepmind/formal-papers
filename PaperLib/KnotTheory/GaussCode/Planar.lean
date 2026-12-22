module

public import PaperLib.KnotTheory.GaussCode.Canonical
public import PaperLib.KnotTheory.GaussCode.Interlace
public import PaperLib.KnotTheory.PDCode.Region.Basic
public import TauCeti.KnotTheory.GaussCode.PDCode.Basic

import TauCeti.Combinatorics.RibbonGraph.Contraction
import TauCeti.KnotTheory.GaussCode.PDCode.Basepoint
import TauCeti.KnotTheory.GaussCode.PDCode.Components
import TauCeti.KnotTheory.GaussCode.PDCode.Kink
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation

/-!
# Planar Realizability, Strand Switching, Gauss's Parity Theorem, and Non-Sufficiency

This module develops planar realizability for abstract Gauss codes via their canonical oriented
planar-diagram conversion `BasedOrientedGaussCode.toOrientedPDCode`, establishes connectedness and
the Euler `n + 2` face criterion for `0 < n`, introduces single-crossing (`switchCrossing`) and
subset (`switchCrossings`) strand switching alongside the planar-diagram symmetry laws of mirroring,
strand switching, and orientation reversal, descends `IsPlanar` and `IsEven` across the full
dihedral quotient square, proves **Gauss's 1844 Parity Theorem** (`IsPlanar.isEven`) in Lean with
standard axioms via checkerboard dart coloring and spanning-tree contraction of planar ribbon
graphs, and establishes the **Gauss–Nagy Non-Sufficiency Theorem** via the `5`-crossing canonical
alternating non-planar witness `gaussNagyFiveCrossing`.

## Main declarations

* `BasedOrientedGaussCode`: `IsPlanar`, `instDecidablePredIsPlanar`, `isPlanar_iff_isPlanarKnot`,
  `isConnected_toPermutationTriple_toOrientedPDCode`, `isPlanar_iff_faceCount_eq`,
  `isPlanar_of_zero`, `switchCrossing`, `switchCrossings`,
  `toPermutationTriple_toOrientedPDCode_switchCrossing`,
  `toPermutationTriple_toOrientedPDCode_switchCrossings`,
  `reidemeisterEquiv_toOrientedPDCode_switchAll`, `KnotTheory.GaussCode.visitHalfEdgeRev`,
  `reidemeisterEquiv_toOrientedPDCode_reverse`, `isPlanar_switchCrossing_iff`,
  `isPlanar_switchCrossings_iff`, `isPlanar_mirror_iff`, `isPlanar_switchAll_iff`,
  `isPlanar_reverse_iff`, `isPlanar_relabel_iff`, `isPlanar_rotateBasepoint_iff`,
  `isPlanar_insertKink_iff`, `IsPlanar.isEven`, `IsPlanar.even_degree`,
  `not_isPlanar_nonEvenTwoCrossing`, `gaussNagyFiveCrossing`,
  `not_isPlanar_gaussNagyFiveCrossing`.
* Quotients: `OrientedGaussCode.IsPlanar`, `OrientedGaussCode.IsPlanar.isEven`,
  `BasedUnorientedGaussCode.IsPlanar`, `BasedUnorientedGaussCode.IsPlanar.isEven`,
  `UnorientedGaussCode.IsPlanar`, `UnorientedGaussCode.IsEven`,
  `UnorientedGaussCode.IsPlanar.isEven`.
* `PaperLib.KnotTheory.GaussCode`: `isPlanar_of_visitFaceSurjection`.

## References

* Bo Chen, Jinbo Geng, Zerui Wu, *Reachability under arc crossing changes*, arXiv:2608.07319
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Equiv Equiv.Perm TauCeti
/-! ### Part 1: Planarity Predicate, Connectedness, Decidability, and Euler Criterion -/
namespace TauCeti.BasedOrientedGaussCode
section PlanarityCriterion
variable {n : ℕ}
/-- A based oriented Gauss code `D` is **planar** when the underlying unoriented planar-diagram code
of `D.toOrientedPDCode` is planar (cellularly embedded on spheres). -/
def IsPlanar (D : BasedOrientedGaussCode n) : Prop := D.toOrientedPDCode.toPDCode.IsPlanar
theorem isPlanar_def (D : BasedOrientedGaussCode n) :
    D.IsPlanar = D.toOrientedPDCode.toPDCode.IsPlanar := by rfl
@[grind =] theorem isPlanar_iff {D : BasedOrientedGaussCode n} :
    D.IsPlanar ↔ D.toOrientedPDCode.toPDCode.IsPlanar := by rfl
/-- `D` is planar iff `D.toOrientedPDCode` is a single-component planar knot diagram. -/
theorem isPlanar_iff_isPlanarKnot (D : BasedOrientedGaussCode n) :
    D.IsPlanar ↔ D.toOrientedPDCode.IsPlanarKnot := by
  rw [OrientedPDCode.isPlanarKnot_iff, isPlanar_iff, D.toOrientedPDCode_componentCount]; simp
/-- Every zero-crossing based oriented Gauss code is planar. -/
@[simp] theorem isPlanar_of_zero (D : BasedOrientedGaussCode 0) : D.IsPlanar :=
  PDCode.isPlanar_of_zero D.toOrientedPDCode.toPDCode
/-- Whenever `0 < n`, the underlying `4`-valent ribbon graph of `D.toOrientedPDCode` is connected:
its monodromy group acts transitively on all `4 * n` half-edges. -/
theorem isConnected_toPermutationTriple_toOrientedPDCode (D : BasedOrientedGaussCode n)
    (hn : 0 < n) : D.toOrientedPDCode.toPDCode.toPermutationTriple.IsConnected := by
  have hcc : D.toOrientedPDCode.toPDCode.crossingComponentCount = 1 := by simp [hn.ne']
  have hle := PDCode.card_monodromyOrbit_le_crossingComponentCount D.toOrientedPDCode.toPDCode
  rw [hcc] at hle
  have h4n : 4 * n ≠ 0 := by omega
  have : Nonempty D.toOrientedPDCode.toPDCode.toPermutationTriple.MonodromyOrbit :=
    ⟨Quotient.mk _ ⟨0, Nat.pos_of_ne_zero h4n⟩⟩
  have hsub : Subsingleton D.toOrientedPDCode.toPDCode.toPermutationTriple.MonodromyOrbit :=
    Finite.card_le_one_iff_subsingleton.mp hle
  exact PermutationTriple.isConnected_iff.mpr
    ⟨h4n, ⟨fun x y ↦ Quotient.exact (hsub.elim (Quotient.mk _ y) (Quotient.mk _ x))⟩⟩
/-- **Euler Face Criterion**: for `0 < n`, `D` is planar iff `D.toOrientedPDCode` has `n + 2`
faces. -/
theorem isPlanar_iff_faceCount_eq {D : BasedOrientedGaussCode n} (hn : 0 < n) :
    D.IsPlanar ↔ D.toOrientedPDCode.toPDCode.faceCount = n + 2 :=
  D.toOrientedPDCode.toPDCode.isPlanar_iff_faceCount_eq_of_isConnected
    (D.isConnected_toPermutationTriple_toOrientedPDCode hn)
/-- Decidability of `BasedOrientedGaussCode.IsPlanar` via the finite face count `n + 2`. -/
noncomputable instance instDecidablePredIsPlanar : DecidablePred (@IsPlanar n) :=
  match n with
  | 0 => fun D ↦ isTrue (isPlanar_of_zero D)
  | n + 1 => fun D ↦ decidable_of_iff (Fintype.card D.toOrientedPDCode.toPDCode.Face = n + 1 + 2)
      (by rw [PDCode.card_face_eq_faceCount, D.isPlanar_iff_faceCount_eq (Nat.succ_pos n)])
private def visitCrossingRot (D : BasedOrientedGaussCode n) : Perm (Fin (2 * n) × Bool) where
  toFun p := (D.partner.val p.1, if (D.sign (D.visit p.1) == 1) == D.over p.1 then p.2 else !p.2)
  invFun q := (D.partner.val q.1, if (D.sign (D.visit q.1) == 1) == !D.over q.1 then q.2 else !q.2)
  left_inv := fun ⟨i, _⟩ ↦ by
    simp only [D.partner.apply_apply, D.visit_partner, D.over_partner, Bool.not_not, Prod.mk.injEq,
      true_and]
    cases (D.sign (D.visit i) == 1) == D.over i <;> simp
  right_inv := fun ⟨i, _⟩ ↦ by
    simp only [D.partner.apply_apply, D.visit_partner, D.over_partner, Prod.mk.injEq, true_and]
    cases (D.sign (D.visit i) == 1) == !D.over i <;> simp
private def visitArcPerm (n : ℕ) : Perm (Fin (2 * n) × Bool) where
  toFun p := if p.2 then (finRotate (2 * n) p.1, false) else ((finRotate (2 * n)).symm p.1, true)
  invFun p := if p.2 then (finRotate (2 * n) p.1, false) else ((finRotate (2 * n)).symm p.1, true)
  left_inv := fun ⟨_, b⟩ ↦ by
    cases b <;> [exact Prod.ext (Equiv.apply_symm_apply _ _) rfl;
      exact Prod.ext (Equiv.symm_apply_apply _ _) rfl]
  right_inv := fun ⟨_, b⟩ ↦ by
    cases b <;> [exact Prod.ext (Equiv.apply_symm_apply _ _) rfl;
      exact Prod.ext (Equiv.symm_apply_apply _ _) rfl]
/-- Computable face-boundary permutation on visit half-edges `Fin (2 * n) × Bool`. -/
@[expose] def visitFacePerm (D : BasedOrientedGaussCode n) : Perm (Fin (2 * n) × Bool) where
  toFun p :=
    let b' := if (D.sign (D.visit p.1) == 1) == D.over p.1 then p.2 else !p.2
    let j := D.partner.val p.1
    if b' then (finRotate (2 * n) j, false) else ((finRotate (2 * n)).symm j, true)
  invFun q :=
    let j := if q.2 then finRotate (2 * n) q.1 else (finRotate (2 * n)).symm q.1
    (D.partner.val j, if (D.sign (D.visit j) == 1) == !D.over j then !q.2 else q.2)
  left_inv := fun ⟨i, b⟩ ↦ by
    dsimp only; split_ifs with h₁ <;>
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, D.partner.apply_apply,
        D.visit_partner, D.over_partner, Bool.not_not, Bool.not_false, Bool.not_true] at * <;>
      cases b <;> cases h : ((D.sign (D.visit i) == 1) == D.over i) <;> simp_all
  right_inv := fun ⟨k, c⟩ ↦ by
    have : NeZero (2 * n) := ⟨(Fin.pos k).ne'⟩
    dsimp only; cases c <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
        D.partner.apply_apply, D.visit_partner, D.over_partner] <;>
      split_ifs <;> simp_all [sub_add_cancel, add_sub_cancel_right]
private lemma visitFacePerm_eq (D : BasedOrientedGaussCode n) :
    D.visitFacePerm = visitArcPerm n * D.visitCrossingRot := Equiv.ext fun ⟨_, _⟩ ↦ rfl
private def outAt (ε : ℤˣ) (s : Fin 4) : Bool :=
  if ε = 1 then decide (s = 2 ∨ s = 3) else decide (s = 1 ∨ s = 2)
private lemma outAt_rot (ε : ℤˣ) (hε : ε = 1 ∨ ε = -1) (s : Fin 4) :
    outAt ε (s + 1) =
      if (ε == 1) == decide (s = 0 ∨ s = 2) then outAt ε s else !outAt ε s := by
  rcases hε with rfl | rfl <;> revert s <;> decide
private lemma faceCount_eq_orbitCount_visitFace (D : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.toPDCode.faceCount = orbitCount D.visitFacePerm := by
  have hrot (i : Fin (2 * n)) (b : Bool) :
      D.toOrientedPDCode.toPDCode.crossingRotation (visitHalfEdgeEquiv n (i, b)) =
        visitHalfEdgeEquiv n (D.visitCrossingRot (i, b)) := by
    obtain ⟨z, hz⟩ := D.toOrientedPDCode.halfEdge.surjective (visitHalfEdgeEquiv n (i, b))
    obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    obtain ⟨hi, hb⟩ := Prod.ext_iff.mp
      ((visitHalfEdgeEquiv n).injective ((D.toOrientedPDCode_crossing c slot).symm.trans hz))
    dsimp only at hi hb
    have hadd : D.crossingVisit c (slot + 1) = D.partner.val (D.crossingVisit c slot) := by
      apply D.visitDataEquiv.injective
      simp only [visitDataEquiv_apply, visit_crossingVisit, over_crossingVisit, visit_partner,
        over_partner, Prod.mk.injEq, true_and]
      exact (show ∀ s : Fin 4, (decide (s + 1 = 0 ∨ s + 1 = 2)) = (!decide (s = 0 ∨ s = 2)) by
        decide) slot
    rw [← hz, PDCode.crossingRotation_crossing, PDCode.crossing_apply, toOrientedPDCode_crossing,
      hadd, hi, ← hb]
    congr 1; simp only [visitCrossingRot, coe_fn_mk, Prod.mk.injEq, true_and, ← hi,
      visit_crossingVisit, over_crossingVisit, crossingOutgoing_def]
    exact outAt_rot (D.sign c) (Int.units_eq_one_or (D.sign c)) slot
  have hface : D.toOrientedPDCode.toPDCode.facePerm =
      (visitHalfEdgeEquiv n).permCongr D.visitFacePerm := by
    ext x; obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x
    rw [PDCode.facePerm_apply, hrot, permCongr_apply, symm_apply_apply, visitFacePerm_eq,
      Perm.mul_apply]
    rcases D.visitCrossingRot (i, b) with ⟨j, b'⟩
    rw [toOrientedPDCode_edgePair_visitHalfEdge]; rfl
  rw [PDCode.faceCount_def, hface, Equiv.orbitCount_permCongr]
/-- Finite face-coloring certificate for `BasedOrientedGaussCode.IsPlanar`. -/
theorem isPlanar_of_visitFaceColoring {D : BasedOrientedGaussCode n} (hn : 0 < n) {B : ℕ}
    (lab : Fin (2 * n) × Bool → Fin (n + 2)) (rep : Fin (n + 2) → Fin (2 * n) × Bool)
    (hstep : ∀ p, lab (D.visitFacePerm p) = lab p) (hrep : ∀ c, lab (rep c) = c)
    (hreach : ∀ p, ∃ k : Fin B, (D.visitFacePerm ^ k.val) (rep (lab p)) = p) : D.IsPlanar := by
  rw [D.isPlanar_iff_faceCount_eq hn, faceCount_eq_orbitCount_visitFace, orbitCount_def]
  have hequiv : Quotient (SameCycle.setoid D.visitFacePerm) ≃ Fin (n + 2) :=
    { toFun := Quotient.lift lab fun _ _ h ↦ h.apply_eq_of_apply_eq hstep
      invFun := fun c ↦ Quotient.mk _ (rep c)
      left_inv := fun q ↦ Quotient.inductionOn q fun p ↦ by
        obtain ⟨k, hk⟩ := hreach p
        exact Quotient.sound ⟨k.val, by simpa only [zpow_natCast, Quotient.lift_mk] using hk⟩
      right_inv := hrep }
  rw [Nat.card_congr hequiv, Nat.card_fin]
end PlanarityCriterion
end TauCeti.BasedOrientedGaussCode

namespace PaperLib.KnotTheory.GaussCode
open TauCeti.BasedOrientedGaussCode
/-- Any `visitFacePerm`-invariant surjection onto a finite type of cardinality at least `n + 2`
certifies `BasedOrientedGaussCode.IsPlanar` when `0 < n`. -/
theorem isPlanar_of_visitFaceSurjection {n : ℕ} {D : BasedOrientedGaussCode n} (hn : 0 < n)
    {R : Type*} [Finite R] (hR : n + 2 ≤ Nat.card R)
    (lab : Fin (2 * n) × Bool → R) (hstep : ∀ p, lab (D.visitFacePerm p) = lab p)
    (hsurj : Function.Surjective lab) : D.IsPlanar := by
  rw [D.isPlanar_iff_faceCount_eq hn]
  have hle : D.toOrientedPDCode.toPDCode.faceCount ≤ n + 2 := by
    have hconn := D.isConnected_toPermutationTriple_toOrientedPDCode hn
    have hsub : Subsingleton D.toOrientedPDCode.toPDCode.toPermutationTriple.MonodromyOrbit := by
      refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ ?_⟩
      obtain ⟨_, ⟨h⟩⟩ := PermutationTriple.isConnected_iff.mp hconn
      exact Quotient.sound (h y x)
    have hne : Nonempty D.toOrientedPDCode.toPDCode.toPermutationTriple.MonodromyOrbit :=
      ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have hcard : Nat.card D.toOrientedPDCode.toPDCode.toPermutationTriple.MonodromyOrbit = 1 :=
      Nat.card_unique
    have hle' := D.toOrientedPDCode.toPDCode.faceCount_le
    rwa [hcard, mul_one] at hle'
  have hge : Nat.card R ≤ D.toOrientedPDCode.toPDCode.faceCount := by
    classical
    rw [faceCount_eq_orbitCount_visitFace, orbitCount_def]
    let f : Quotient (SameCycle.setoid D.visitFacePerm) → R :=
      Quotient.lift lab fun _ _ h ↦ h.apply_eq_of_apply_eq hstep
    have hf : Function.Surjective f := fun r ↦
      let ⟨p, hp⟩ := hsurj r
      ⟨Quotient.mk _ p, hp⟩
    let : Fintype R := Fintype.ofFinite R
    let : Fintype (Quotient (SameCycle.setoid D.visitFacePerm)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective f hf
  omega
end PaperLib.KnotTheory.GaussCode

namespace TauCeti.BasedOrientedGaussCode
/-! ### Part 2: Single-Crossing and Subset Strand Switching -/
section StrandSwitching
variable {n : ℕ}
/-- Switch over- and under-strands at a single crossing `c : Fin n`: complement `D.over i` on visits
of `c` and negate `D.sign c`, leaving `visit`, `partner`, and all other crossings unchanged. -/
def switchCrossing (D : BasedOrientedGaussCode n) (c : Fin n) : BasedOrientedGaussCode n where
  visit := D.visit
  over i := if D.visit i = c then !D.over i else D.over i
  sign d := if d = c then -D.sign d else D.sign d
  partner := D.partner
  visit_eq_iff := D.visit_eq_iff
  over_partner i := by rw [D.visit_partner, D.over_partner]; split_ifs <;> rfl
theorem switchCrossing_def (D : BasedOrientedGaussCode n) (c : Fin n) :
    D.switchCrossing c =
      ⟨D.visit, fun i ↦ if D.visit i = c then !D.over i else D.over i,
        fun d ↦ if d = c then -D.sign d else D.sign d, D.partner, D.visit_eq_iff,
        fun i ↦ by rw [D.visit_partner, D.over_partner]; split_ifs <;> rfl⟩ := by rfl
@[simp, grind =] theorem visit_switchCrossing (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).visit = D.visit := by rfl
@[simp, grind =] theorem over_switchCrossing (D : BasedOrientedGaussCode n) (c : Fin n)
    (i : Fin (2 * n)) :
    (D.switchCrossing c).over i = if D.visit i = c then !D.over i else D.over i := by rfl
@[simp, grind =] theorem sign_switchCrossing (D : BasedOrientedGaussCode n) (c d : Fin n) :
    (D.switchCrossing c).sign d = if d = c then -D.sign d else D.sign d := by rfl
@[simp, grind =] theorem partner_switchCrossing (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).partner = D.partner := by rfl
@[simp, grind =] theorem overVisit_switchCrossing (D : BasedOrientedGaussCode n) (c d : Fin n) :
    (D.switchCrossing c).overVisit d = if d = c then D.underVisit d else D.overVisit d := by
  symm; rw [eq_overVisit_iff]; by_cases h : d = c <;> simp [h]
@[simp, grind =] theorem underVisit_switchCrossing (D : BasedOrientedGaussCode n) (c d : Fin n) :
    (D.switchCrossing c).underVisit d = if d = c then D.overVisit d else D.underVisit d := by
  symm; rw [eq_underVisit_iff]; by_cases h : d = c <;> simp [h]
@[simp, grind =] theorem firstVisit_switchCrossing (D : BasedOrientedGaussCode n) (c d : Fin n) :
    (D.switchCrossing c).firstVisit d = D.firstVisit d := by
  rw [firstVisit_def, firstVisit_def, overVisit_switchCrossing, underVisit_switchCrossing]
  split_ifs <;> simp [min_comm]
@[simp, grind =] theorem secondVisit_switchCrossing (D : BasedOrientedGaussCode n) (c d : Fin n) :
    (D.switchCrossing c).secondVisit d = D.secondVisit d := by
  rw [secondVisit_def, secondVisit_def, overVisit_switchCrossing, underVisit_switchCrossing]
  split_ifs <;> simp [max_comm]
@[simp, grind =] theorem switchCrossing_switchCrossing (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).switchCrossing c = D := by
  refine ext rfl (funext fun i ↦ ?_) (funext fun d ↦ ?_) <;>
    simp only [over_switchCrossing, visit_switchCrossing, sign_switchCrossing] <;>
    split_ifs <;> simp
theorem switchCrossing_comm (D : BasedOrientedGaussCode n) (c d : Fin n) :
    (D.switchCrossing c).switchCrossing d = (D.switchCrossing d).switchCrossing c := by
  refine ext rfl (funext fun i ↦ ?_) (funext fun x ↦ ?_) <;>
    simp only [over_switchCrossing, visit_switchCrossing, sign_switchCrossing] <;>
    split_ifs <;> simp_all
/-- Switch over- and under-strands simultaneously across a subset `S : Finset (Fin n)` of crossings:
complement `D.over i` when `D.visit i ∈ S` and negate `D.sign d` when `d ∈ S`. -/
def switchCrossings (D : BasedOrientedGaussCode n) (S : Finset (Fin n)) :
    BasedOrientedGaussCode n where
  visit := D.visit
  over i := if D.visit i ∈ S then !D.over i else D.over i
  sign d := if d ∈ S then -D.sign d else D.sign d
  partner := D.partner
  visit_eq_iff := D.visit_eq_iff
  over_partner i := by rw [D.visit_partner, D.over_partner]; split_ifs <;> rfl
theorem switchCrossings_def (D : BasedOrientedGaussCode n) (S : Finset (Fin n)) :
    D.switchCrossings S =
      ⟨D.visit, fun i ↦ if D.visit i ∈ S then !D.over i else D.over i,
        fun d ↦ if d ∈ S then -D.sign d else D.sign d, D.partner, D.visit_eq_iff,
        fun i ↦ by rw [D.visit_partner, D.over_partner]; split_ifs <;> rfl⟩ := by rfl
@[simp, grind =] theorem visit_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).visit = D.visit := by rfl
@[simp, grind =] theorem over_switchCrossings (D : BasedOrientedGaussCode n) (S : Finset (Fin n))
    (i : Fin (2 * n)) :
    (D.switchCrossings S).over i = if D.visit i ∈ S then !D.over i else D.over i := by rfl
@[simp, grind =] theorem sign_switchCrossings (D : BasedOrientedGaussCode n) (S : Finset (Fin n))
    (d : Fin n) : (D.switchCrossings S).sign d = if d ∈ S then -D.sign d else D.sign d := by rfl
@[simp, grind =] theorem partner_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).partner = D.partner := by rfl
@[simp, grind =] theorem overVisit_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) (d : Fin n) :
    (D.switchCrossings S).overVisit d = if d ∈ S then D.underVisit d else D.overVisit d := by
  symm; rw [eq_overVisit_iff]; by_cases h : d ∈ S <;> simp [h]
@[simp, grind =] theorem underVisit_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) (d : Fin n) :
    (D.switchCrossings S).underVisit d = if d ∈ S then D.overVisit d else D.underVisit d := by
  symm; rw [eq_underVisit_iff]; by_cases h : d ∈ S <;> simp [h]
@[simp, grind =] theorem firstVisit_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) (d : Fin n) :
    (D.switchCrossings S).firstVisit d = D.firstVisit d := by
  rw [firstVisit_def, firstVisit_def, overVisit_switchCrossings, underVisit_switchCrossings]
  split_ifs <;> simp [min_comm]
@[simp, grind =] theorem secondVisit_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) (d : Fin n) :
    (D.switchCrossings S).secondVisit d = D.secondVisit d := by
  rw [secondVisit_def, secondVisit_def, overVisit_switchCrossings, underVisit_switchCrossings]
  split_ifs <;> simp [max_comm]
@[simp, grind =] theorem switchCrossings_empty (D : BasedOrientedGaussCode n) :
    D.switchCrossings ∅ = D := by apply ext <;> funext x <;> simp
@[simp, grind =] theorem switchCrossings_singleton (D : BasedOrientedGaussCode n) (c : Fin n) :
    D.switchCrossings {c} = D.switchCrossing c := by apply ext <;> funext x <;> simp
theorem switchCrossings_insert (D : BasedOrientedGaussCode n) (c : Fin n) (S : Finset (Fin n))
    (hc : c ∉ S) :
    D.switchCrossings (insert c S) = (D.switchCrossings S).switchCrossing c := by
  refine ext rfl (funext fun i ↦ ?_) (funext fun d ↦ ?_)
  · simp only [over_switchCrossings, over_switchCrossing, visit_switchCrossings, Finset.mem_insert]
    by_cases h1 : D.visit i = c <;> by_cases h2 : D.visit i ∈ S <;> simp_all
  · simp only [sign_switchCrossings, sign_switchCrossing, Finset.mem_insert]
    by_cases h1 : d = c <;> by_cases h2 : d ∈ S <;> simp_all
@[simp, grind =] theorem switchCrossings_univ (D : BasedOrientedGaussCode n) :
    D.switchCrossings Finset.univ = D.switchAll := by apply ext <;> funext x <;> simp
@[grind =] theorem switchCrossings_symmDiff (D : BasedOrientedGaussCode n)
    (S T : Finset (Fin n)) :
    (D.switchCrossings S).switchCrossings T = D.switchCrossings (symmDiff S T) := by
  refine ext rfl (funext fun i ↦ ?_) (funext fun d ↦ ?_)
  · simp only [over_switchCrossings, visit_switchCrossings, Finset.mem_symmDiff]
    by_cases hS : D.visit i ∈ S <;> by_cases hT : D.visit i ∈ T <;> simp [hS, hT]
  · simp only [sign_switchCrossings, Finset.mem_symmDiff]
    by_cases hS : d ∈ S <;> by_cases hT : d ∈ T <;> simp [hS, hT]
@[simp, grind =] theorem switchCrossings_switchCrossings_self (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).switchCrossings S = D := by
  rw [switchCrossings_symmDiff, symmDiff_self, Finset.bot_eq_empty, switchCrossings_empty]
@[simp, grind =] theorem interlaceGraph_switchCrossing (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).interlaceGraph = D.interlaceGraph := by
  ext u v; simp [interlaceGraph_adj, interlaces_def]
@[simp, grind =] theorem interlaceGraph_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).interlaceGraph = D.interlaceGraph := by
  ext u v; simp [interlaceGraph_adj, interlaces_def]
@[simp, grind =] theorem interlaceGraph_switchAll (D : BasedOrientedGaussCode n) :
    D.switchAll.interlaceGraph = D.interlaceGraph := by
  rw [← switchCrossings_univ, interlaceGraph_switchCrossings]
@[simp, grind =] theorem isEven_switchCrossing_iff (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).IsEven ↔ D.IsEven := by simp [isEven_def]
@[simp, grind =] theorem isEven_switchCrossings_iff (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).IsEven ↔ D.IsEven := by simp [isEven_def]
@[simp, grind =] theorem isEven_switchAll_iff (D : BasedOrientedGaussCode n) :
    D.switchAll.IsEven ↔ D.IsEven := by simp [isEven_def]
@[simp, grind =] theorem isAlternating_switchAll_iff (D : BasedOrientedGaussCode n) :
    D.switchAll.IsAlternating ↔ D.IsAlternating := by
  simp only [isAlternating_def, over_switchAll, Bool.not_inj_iff]
@[simp, grind =] theorem isCanonical_switchCrossing_iff (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).IsCanonical ↔ D.IsCanonical := by simp [isCanonical_iff, StrictMono]
@[simp, grind =] theorem isCanonical_switchCrossings_iff (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).IsCanonical ↔ D.IsCanonical := by
  simp [isCanonical_iff, StrictMono]
end StrandSwitching
/-! ### Part 3: Planar-Diagram Naturality under Reflection, Strand Switching, and Reversal -/
section PDSymmetries
variable {n : ℕ}
private lemma toOrientedPDCode_edgePair_eq (D E : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.edgePair = E.toOrientedPDCode.edgePair := Subtype.ext <| Equiv.ext fun x ↦ by
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x; simp
private lemma toOrientedPDCode_orientation_eq (D E : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.orientation = E.toOrientedPDCode.orientation := funext fun x ↦ by
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x; simp
private def rotBy (c : Fin n) (r : Fin 4) (P : OrientedPDCode n) : OrientedPDCode n :=
  (fun Q : OrientedPDCode n ↦ Q.rotateCrossing c)^[r.val] P
private lemma reidemeisterEquiv_rotBy (c : Fin n) (r : Fin 4) (P : OrientedPDCode n) :
    OrientedPDCode.ReidemeisterEquiv P (rotBy c r P) := by
  have h1 := OrientedPDCode.reidemeisterEquiv_rotateCrossing (n := n)
  fin_cases r <;> simp only [rotBy, Function.iterate_zero, Function.iterate_succ',
    Function.comp_apply, id_eq]
  exacts [.refl _, h1 _ _, (h1 _ _).trans (h1 _ _), ((h1 _ _).trans (h1 _ _)).trans (h1 _ _)]
private lemma rotBy_invariants (c : Fin n) (r : Fin 4) (P : OrientedPDCode n) :
    (rotBy c r P).edgePair = P.edgePair ∧ (rotBy c r P).orientation = P.orientation ∧
    (rotBy c r P).crossinglessComponents = P.crossinglessComponents ∧
    (rotBy c r P).crossinglessComponentCount = P.crossinglessComponentCount ∧
    (rotBy c r P).toPDCode.toPermutationTriple = P.toPDCode.toPermutationTriple ∧
    (rotBy c r P).toPDCode.facePerm = P.toPDCode.facePerm ∧
    ∀ s, (rotBy c r P).toPDCode.stateLoopCount s = P.toPDCode.stateLoopCount s := by
  fin_cases r <;> simp [rotBy]
private lemma rotBy_halfEdge (c : Fin n) (r : Fin 4) (P : OrientedPDCode n) (d : Fin n)
    (s : Fin 4) : (rotBy c r P).halfEdge (PDCode.crossingSlotEquiv n (d, s)) =
      P.halfEdge (PDCode.crossingSlotEquiv n (d, if d = c then s + r else s)) := by
  by_cases hdc : d = c
  · subst hdc; fin_cases r <;> simp [rotBy, add_assoc]
  · fin_cases r <;> simp [rotBy, hdc]
private lemma rotBy_overPair (c : Fin n) (r : Fin 4) (P : OrientedPDCode n) (d : Fin n) :
    (rotBy c r P).overPair d =
      if d = c then (P.overPair c ^^ decide (r = 1 ∨ r = 3)) else P.overPair d := by
  by_cases hdc : d = c
  · subst hdc; fin_cases r <;> simp [rotBy]
  · fin_cases r <;> simp [rotBy, hdc]
private def rotatePrefix (f : Fin n → Fin 4) : (k : ℕ) → k ≤ n → OrientedPDCode n → OrientedPDCode n
  | 0, _, P => P
  | k + 1, hk, P => rotBy ⟨k, hk⟩ (f ⟨k, hk⟩) (rotatePrefix f k (Nat.le_of_succ_le hk) P)
private lemma reidemeisterEquiv_rotatePrefix (f : Fin n → Fin 4) (k : ℕ) (hk : k ≤ n)
    (P : OrientedPDCode n) : OrientedPDCode.ReidemeisterEquiv P (rotatePrefix f k hk P) := by
  induction k with
  | zero => exact .refl _
  | succ _ ih => exact (ih _).trans (reidemeisterEquiv_rotBy _ _ _)
private lemma rotatePrefix_invariants (f : Fin n → Fin 4) (k : ℕ) (hk : k ≤ n)
    (P : OrientedPDCode n) :
    (rotatePrefix f k hk P).edgePair = P.edgePair ∧
    (rotatePrefix f k hk P).orientation = P.orientation ∧
    (rotatePrefix f k hk P).crossinglessComponents = P.crossinglessComponents ∧
    (rotatePrefix f k hk P).crossinglessComponentCount = P.crossinglessComponentCount ∧
    (rotatePrefix f k hk P).toPDCode.toPermutationTriple = P.toPDCode.toPermutationTriple ∧
    (rotatePrefix f k hk P).toPDCode.facePerm = P.toPDCode.facePerm ∧
    ∀ s, (rotatePrefix f k hk P).toPDCode.stateLoopCount s = P.toPDCode.stateLoopCount s := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := rotBy_invariants ⟨k, hk⟩ (f ⟨k, hk⟩)
      (rotatePrefix f k (Nat.le_of_succ_le hk) P)
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (Nat.le_of_succ_le hk)
    exact ⟨h1.trans i1, h2.trans i2, h3.trans i3, h4.trans i4, h5.trans i5, h6.trans i6,
      fun s ↦ (h7 s).trans (i7 s)⟩
private lemma rotatePrefix_halfEdge (f : Fin n → Fin 4) (k : ℕ) (hk : k ≤ n) (P : OrientedPDCode n)
    (d : Fin n) (slot : Fin 4) :
    (rotatePrefix f k hk P).halfEdge (PDCode.crossingSlotEquiv n (d, slot)) =
      P.halfEdge (PDCode.crossingSlotEquiv n (d, if d.val < k then slot + f d else slot)) := by
  induction k generalizing slot with
  | zero => simp [rotatePrefix]
  | succ k ih =>
    rw [rotatePrefix, rotBy_halfEdge, ih]
    by_cases hdk : d = ⟨k, hk⟩
    · subst hdk; simp
    · have hne : d.val ≠ k := fun hv ↦ hdk (Fin.ext hv)
      simp only [hdk, ↓reduceIte, show (d.val < k + 1) = (d.val < k) from propext (by omega)]
private lemma rotatePrefix_overPair (f : Fin n → Fin 4) (k : ℕ) (hk : k ≤ n) (P : OrientedPDCode n)
    (d : Fin n) :
    (rotatePrefix f k hk P).overPair d =
      if d.val < k then (P.overPair d ^^ decide (f d = 1 ∨ f d = 3)) else P.overPair d := by
  induction k with
  | zero => simp [rotatePrefix]
  | succ k ih =>
    rw [rotatePrefix, rotBy_overPair]
    by_cases hdk : d = ⟨k, hk⟩
    · subst hdk; rw [ih]; simp
    · have hne : d.val ≠ k := fun hv ↦ hdk (Fin.ext hv)
      rw [ih]; simp only [hdk, ↓reduceIte,
        show (d.val < k + 1) = (d.val < k) from propext (by omega)]
private lemma outAt_mirror (ε : ℤˣ) (hε : ε = 1 ∨ ε = -1) (s : Fin 4) :
    outAt (-ε) s = outAt ε (Equiv.swap 1 3 s) := by rcases hε with rfl | rfl <;> revert s <;> decide
private lemma overSlot_switch (ε : ℤˣ) (hε : ε = 1 ∨ ε = -1) (s : Fin 4) :
    (!decide (s = 0 ∨ s = 2)) =
      decide ((s + if ε = 1 then 1 else 3) = 0 ∨ (s + if ε = 1 then 1 else 3) = 2) := by
  rcases hε with rfl | rfl <;> revert s <;> decide
private lemma outAt_switch (ε : ℤˣ) (hε : ε = 1 ∨ ε = -1) (s : Fin 4) :
    outAt (-ε) s = outAt ε (s + if ε = 1 then 1 else 3) := by
  rcases hε with rfl | rfl <;> revert s <;> decide
private lemma swap_slotSmoothing (b : Bool) (t : Fin 4) :
    (Equiv.swap (1 : Fin 4) 3) (PDCode.slotSmoothing (!b) ((Equiv.swap 1 3) t)) =
      PDCode.slotSmoothing b t := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, PDCode.slotSmoothing_true,
    PDCode.slotSmoothing_false] <;> revert t <;> decide
theorem toOrientedPDCode_crossing_mirror (D : BasedOrientedGaussCode n) (c : Fin n) (slot : Fin 4) :
    D.mirror.toOrientedPDCode.crossing c slot =
      D.toOrientedPDCode.crossing c (Equiv.swap (1 : Fin 4) 3 slot) := by
  have hvis : D.mirror.crossingVisit c slot = D.crossingVisit c (Equiv.swap 1 3 slot) := by
    apply D.visitDataEquiv.injective
    simp only [visitDataEquiv_apply, ← visit_mirror D, ← over_mirror D,
      D.mirror.visit_crossingVisit, D.mirror.over_crossingVisit]
    simp only [visit_mirror, over_mirror, visit_crossingVisit, over_crossingVisit, Prod.mk.injEq,
      true_and]
    exact (show ∀ s : Fin 4, (decide (s = 0 ∨ s = 2)) =
      decide ((Equiv.swap (1 : Fin 4) 3) s = 0 ∨ (Equiv.swap 1 3) s = 2) by decide) slot
  have hout : D.mirror.crossingOutgoing c slot = D.crossingOutgoing c (Equiv.swap 1 3 slot) := by
    rw [crossingOutgoing_def, crossingOutgoing_def, sign_mirror]
    exact outAt_mirror (D.sign c) (Int.units_eq_one_or (D.sign c)) slot
  simp only [PDCode.crossing_apply, toOrientedPDCode_crossing, hvis, hout]
theorem toOrientedPDCode_edgePair_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode.edgePair = D.toOrientedPDCode.edgePair :=
  toOrientedPDCode_edgePair_eq D.mirror D
theorem crossingRotation_toOrientedPDCode_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode.toPDCode.crossingRotation =
      (D.toOrientedPDCode.toPDCode.crossingRotation)⁻¹ := Equiv.ext fun h ↦ by
  obtain ⟨z, rfl⟩ := D.toOrientedPDCode.halfEdge.surjective h
  obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
  rw [← PDCode.crossing_apply]
  have h1 : D.toOrientedPDCode.crossing c slot =
      D.mirror.toOrientedPDCode.crossing c (Equiv.swap 1 3 slot) := by
    rw [toOrientedPDCode_crossing_mirror, Equiv.swap_apply_self]
  have hinv : (D.toOrientedPDCode.toPDCode.crossingRotation)⁻¹
      (D.toOrientedPDCode.crossing c slot) = D.toOrientedPDCode.crossing c (slot - 1) := by
    rw [Perm.inv_eq_iff_eq, PDCode.crossing_apply D.toOrientedPDCode.toPDCode c (slot - 1),
      PDCode.crossingRotation_crossing]; simp
  rw [hinv, h1, PDCode.crossing_apply, PDCode.crossingRotation_crossing,
    toOrientedPDCode_crossing_mirror]
  exact congrArg (D.toOrientedPDCode.crossing c)
    ((show ∀ s : Fin 4, (Equiv.swap (1 : Fin 4) 3) ((Equiv.swap 1 3) s + 1) = s - 1 by
      decide) slot)
/-- Mirroring a Gauss code preserves the face count of `D.toOrientedPDCode`. -/
theorem faceCount_toOrientedPDCode_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode.toPDCode.faceCount = D.toOrientedPDCode.toPDCode.faceCount := by
  have hconj : D.mirror.toOrientedPDCode.toPDCode.facePerm =
      D.toOrientedPDCode.edgePair.val.permCongr (D.toOrientedPDCode.toPDCode.facePerm)⁻¹ := by
    have hsymm (y : Fin (4 * n)) :
        D.toOrientedPDCode.edgePair.val.symm y = D.toOrientedPDCode.edgePair.val y :=
      D.toOrientedPDCode.edgePair.val.symm_apply_eq.mpr
        (D.toOrientedPDCode.edgePair.apply_apply y).symm
    ext x; simp only [PDCode.facePerm_def, crossingRotation_toOrientedPDCode_mirror,
      toOrientedPDCode_edgePair_mirror, permCongr_apply, mul_inv_rev, Perm.mul_apply,
      Perm.inv_def, hsymm, D.toOrientedPDCode.edgePair.apply_apply]
  rw [PDCode.faceCount_def, hconj, Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_inv,
    ← PDCode.faceCount_def]
theorem statePerm_toOrientedPDCode_mirror (D : BasedOrientedGaussCode n)
    (s : Fin n → Bool) :
    D.mirror.toOrientedPDCode.toPDCode.statePerm s =
      D.toOrientedPDCode.toPDCode.statePerm (fun i ↦ !s i) := by
  have hch (E : BasedOrientedGaussCode n) (t : Fin n → Bool) (c : Fin n) :
      E.toOrientedPDCode.toPDCode.smoothingChoice t c = !t c := by
    cases ht : t c <;> simp [ht, PDCode.smoothingChoice_of_true, PDCode.smoothingChoice_of_false]
  have hturn : D.mirror.toOrientedPDCode.toPDCode.smoothingTurn
      (D.mirror.toOrientedPDCode.toPDCode.smoothingChoice s) =
      D.toOrientedPDCode.toPDCode.smoothingTurn
        (D.toOrientedPDCode.toPDCode.smoothingChoice (fun i ↦ !s i)) := Equiv.ext fun h ↦ by
    obtain ⟨z, rfl⟩ := D.toOrientedPDCode.halfEdge.surjective h
    obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [← PDCode.crossing_apply]
    have h1 : D.toOrientedPDCode.crossing c slot =
        D.mirror.toOrientedPDCode.crossing c (Equiv.swap 1 3 slot) := by
      rw [toOrientedPDCode_crossing_mirror, Equiv.swap_apply_self]
    conv_lhs => rw [h1, PDCode.crossing_apply, PDCode.smoothingTurn_crossing,
      toOrientedPDCode_crossing_mirror]
    conv_rhs => rw [PDCode.crossing_apply, PDCode.smoothingTurn_crossing]
    rw [hch D.mirror s c, hch D (fun i ↦ !s i) c, Bool.not_not]
    exact congrArg (D.toOrientedPDCode.crossing c) (swap_slotSmoothing (s c) slot)
  rw [PDCode.statePerm_def, PDCode.statePerm_def, hturn, toOrientedPDCode_edgePair_mirror]
/-- Mirroring a Gauss code exchanges `A`- and `B`-smoothings in `stateLoopCount`. -/
theorem stateLoopCount_toOrientedPDCode_mirror (D : BasedOrientedGaussCode n)
    (s : Fin n → Bool) :
    D.mirror.toOrientedPDCode.toPDCode.stateLoopCount s =
      D.toOrientedPDCode.toPDCode.stateLoopCount (fun i ↦ !s i) := by
  simp [PDCode.stateLoopCount_def, statePerm_toOrientedPDCode_mirror]
/-- Mirroring a Gauss code inverts the unit `a` in the Kauffman bracket of `D.toOrientedPDCode`. -/
theorem kauffmanBracket_toOrientedPDCode_mirror {R : Type*} [CommRing R]
    (D : BasedOrientedGaussCode n) (a : Rˣ) :
    D.mirror.toOrientedPDCode.toPDCode.kauffmanBracket a =
      D.toOrientedPDCode.toPDCode.kauffmanBracket a⁻¹ := by
  rw [PDCode.kauffmanBracket_def, PDCode.kauffmanBracket_def]
  refine Fintype.sum_bijective (fun s i ↦ !s i)
    (Function.Involutive.bijective fun s ↦ by funext i; simp) _ _ fun s ↦ ?_
  rw [stateLoopCount_toOrientedPDCode_mirror, PDCode.stateWeight_inv, PDCode.stateWeight_not,
    inv_inv, TemperleyLieb.jonesDelta_inv]
/-- Mirroring a Gauss code inverts the unit `a` in the writhe-normalized Kauffman bracket of
`D.toOrientedPDCode`. -/
theorem normalizedKauffmanBracket_toOrientedPDCode_mirror {R : Type*} [CommRing R]
    (D : BasedOrientedGaussCode n) (a : Rˣ) :
    D.mirror.toOrientedPDCode.normalizedKauffmanBracket a =
      D.toOrientedPDCode.normalizedKauffmanBracket a⁻¹ := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, OrientedPDCode.normalizedKauffmanBracket_def,
    toOrientedPDCode_writhe, writhe_mirror, neg_neg, toOrientedPDCode_writhe,
    kauffmanBracket_toOrientedPDCode_mirror]
  congr 1; apply Units.val_inj.mpr; rw [inv_pow, ← inv_neg, inv_zpow', neg_neg]
private lemma normalizedKauffmanBracket_pdMirror {R : Type*} [CommRing R]
    (P : OrientedPDCode n) (a : Rˣ) :
    P.mirror.normalizedKauffmanBracket a = P.normalizedKauffmanBracket a⁻¹ := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, OrientedPDCode.normalizedKauffmanBracket_def,
    OrientedPDCode.writhe_mirror, neg_neg, OrientedPDCode.mirror_toPDCode,
    PDCode.kauffmanBracket_mirror]
  congr 1; apply Units.val_inj.mpr; rw [inv_pow, ← inv_neg, inv_zpow', neg_neg]
theorem jonesPolynomial_toOrientedPDCode_mirror (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode.jonesPolynomial =
      LaurentPolynomial.invert D.toOrientedPDCode.jonesPolynomial := by
  rw [← OrientedPDCode.jonesPolynomial_mirror,
    OrientedPDCode.jonesPolynomial_eq_jonesPolynomial_iff,
    normalizedKauffmanBracket_toOrientedPDCode_mirror, normalizedKauffmanBracket_pdMirror]
/-- `D.mirror.toOrientedPDCode` and `D.toOrientedPDCode.mirror` have identical Jones polynomials. -/
theorem jonesPolynomial_toOrientedPDCode_mirror_eq (D : BasedOrientedGaussCode n) :
    D.mirror.toOrientedPDCode.jonesPolynomial = D.toOrientedPDCode.mirror.jonesPolynomial := by
  rw [jonesPolynomial_toOrientedPDCode_mirror, OrientedPDCode.jonesPolynomial_mirror]
theorem toOrientedPDCode_crossing_switchCrossing (D : BasedOrientedGaussCode n) (c d : Fin n)
    (slot : Fin 4) :
    (D.switchCrossing c).toOrientedPDCode.crossing d slot =
      D.toOrientedPDCode.crossing d
        (if d = c then slot + (if D.sign c = 1 then 1 else 3) else slot) := by
  set t := if d = c then slot + (if D.sign c = 1 then 1 else 3) else slot
  have hv : D.visit ((D.switchCrossing c).crossingVisit d slot) = d :=
    (D.switchCrossing c).visit_crossingVisit d slot
  have hvis : (D.switchCrossing c).crossingVisit d slot = D.crossingVisit d t := by
    apply D.visitDataEquiv.injective
    have ho := (D.switchCrossing c).over_crossingVisit d slot
    rw [over_switchCrossing, hv] at ho
    rw [visitDataEquiv_apply, visitDataEquiv_apply, hv, D.visit_crossingVisit, D.over_crossingVisit]
    congr 1; by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte] at ho
      have ho' : D.over ((D.switchCrossing d).crossingVisit d slot) =
          !decide (slot = 0 ∨ slot = 2) := by rw [← ho, Bool.not_not]
      have ht : t = slot + if D.sign d = 1 then 1 else 3 := by simp [t]
      rw [ho', ht]; exact overSlot_switch (D.sign d) (Int.units_eq_one_or (D.sign d)) slot
    · simp only [hdc, ↓reduceIte, t] at ho ⊢; exact ho
  have hout : (D.switchCrossing c).crossingOutgoing d slot = D.crossingOutgoing d t := by
    rw [crossingOutgoing_def, crossingOutgoing_def, sign_switchCrossing]
    by_cases hdc : d = c
    · subst hdc; simp only [↓reduceIte, t]
      exact outAt_switch (D.sign d) (Int.units_eq_one_or (D.sign d)) slot
    · simp [hdc, t]
  simp only [PDCode.crossing_apply, toOrientedPDCode_crossing, hvis, hout]
@[simp] theorem toOrientedPDCode_edgePair_switchCrossing (D : BasedOrientedGaussCode n)
    (c : Fin n) : (D.switchCrossing c).toOrientedPDCode.edgePair = D.toOrientedPDCode.edgePair :=
  toOrientedPDCode_edgePair_eq (D.switchCrossing c) D
/-- Single-crossing strand switching leaves the underlying permutation triple of
`D.toOrientedPDCode` literally unchanged. -/
@[simp] theorem toPermutationTriple_toOrientedPDCode_switchCrossing (D : BasedOrientedGaussCode n)
    (c : Fin n) :
    (D.switchCrossing c).toOrientedPDCode.toPDCode.toPermutationTriple =
      D.toOrientedPDCode.toPDCode.toPermutationTriple := by
  let r : Fin 4 := if D.sign c = 1 then 1 else 3
  have hh : (D.switchCrossing c).toOrientedPDCode.halfEdge =
      (rotBy c r D.toOrientedPDCode).halfEdge := Equiv.ext fun x ↦ by
    obtain ⟨⟨d, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
    rw [← PDCode.crossing_apply, toOrientedPDCode_crossing_switchCrossing, rotBy_halfEdge,
      ← PDCode.crossing_apply]
  have htr : (D.switchCrossing c).toOrientedPDCode.toPDCode.toPermutationTriple =
      (rotBy c r D.toOrientedPDCode).toPDCode.toPermutationTriple :=
    PermutationTriple.ext_of_two
      (by rw [PDCode.toPermutationTriple_σ0, PDCode.toPermutationTriple_σ0,
            PDCode.crossingRotation_def, PDCode.crossingRotation_def, hh])
      (by rw [PDCode.toPermutationTriple_σ1, PDCode.toPermutationTriple_σ1,
            toOrientedPDCode_edgePair_switchCrossing, (rotBy_invariants c r D.toOrientedPDCode).1])
  exact htr.trans (rotBy_invariants c r D.toOrientedPDCode).2.2.2.2.1
@[simp] theorem crossingRotation_toOrientedPDCode_switchCrossing (D : BasedOrientedGaussCode n)
    (c : Fin n) :
    (D.switchCrossing c).toOrientedPDCode.toPDCode.crossingRotation =
      D.toOrientedPDCode.toPDCode.crossingRotation := by
  simpa only [PDCode.toPermutationTriple_σ0] using
    congrArg PermutationTriple.σ0 (D.toPermutationTriple_toOrientedPDCode_switchCrossing c)
@[simp] theorem facePerm_toOrientedPDCode_switchCrossing (D : BasedOrientedGaussCode n)
    (c : Fin n) :
    (D.switchCrossing c).toOrientedPDCode.toPDCode.facePerm =
      D.toOrientedPDCode.toPDCode.facePerm := by simp [PDCode.facePerm_def]
@[simp, grind =] theorem faceCount_toOrientedPDCode_switchCrossing (D : BasedOrientedGaussCode n)
    (c : Fin n) :
    (D.switchCrossing c).toOrientedPDCode.toPDCode.faceCount =
      D.toOrientedPDCode.toPDCode.faceCount := by simp [PDCode.faceCount_def]

/-- Subset strand switching leaves the underlying permutation triple of `D.toOrientedPDCode`
literally unchanged. -/
@[simp] theorem toPermutationTriple_toOrientedPDCode_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) :
    (D.switchCrossings S).toOrientedPDCode.toPDCode.toPermutationTriple =
      D.toOrientedPDCode.toPDCode.toPermutationTriple := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    rw [D.switchCrossings_insert c S hc, toPermutationTriple_toOrientedPDCode_switchCrossing, ih]
@[simp] theorem facePerm_toOrientedPDCode_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) :
    (D.switchCrossings S).toOrientedPDCode.toPDCode.facePerm =
      D.toOrientedPDCode.toPDCode.facePerm := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    rw [D.switchCrossings_insert c S hc, facePerm_toOrientedPDCode_switchCrossing, ih]
@[simp, grind =] theorem faceCount_toOrientedPDCode_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) :
    (D.switchCrossings S).toOrientedPDCode.toPDCode.faceCount =
      D.toOrientedPDCode.toPDCode.faceCount := by simp [PDCode.faceCount_def]
@[simp] theorem toPermutationTriple_toOrientedPDCode_switchAll (D : BasedOrientedGaussCode n) :
    D.switchAll.toOrientedPDCode.toPDCode.toPermutationTriple =
      D.toOrientedPDCode.toPDCode.toPermutationTriple := by
  rw [← switchCrossings_univ, toPermutationTriple_toOrientedPDCode_switchCrossings]
@[simp, grind =] theorem faceCount_toOrientedPDCode_switchAll (D : BasedOrientedGaussCode n) :
    D.switchAll.toOrientedPDCode.toPDCode.faceCount = D.toOrientedPDCode.toPDCode.faceCount := by
  rw [← switchCrossings_univ, faceCount_toOrientedPDCode_switchCrossings]

private lemma toOrientedPDCode_crossing_switchCrossings (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) (d : Fin n) (slot : Fin 4) :
    (D.switchCrossings S).toOrientedPDCode.crossing d slot =
      D.toOrientedPDCode.crossing d
        (if d ∈ S then slot + (if D.sign d = 1 then 1 else 3) else slot) := by
  induction S using Finset.induction_on generalizing slot with
  | empty => simp
  | insert c S hc ih =>
    rw [D.switchCrossings_insert c S hc, toOrientedPDCode_crossing_switchCrossing, ih]
    by_cases hdc : d = c
    · subst hdc; simp [hc]
    · simp [hdc]

/-- Global strand switching `D.switchAll.toOrientedPDCode` is Reidemeister equivalent to
`D.toOrientedPDCode.mirror` via slot rotations at every crossing. -/
theorem reidemeisterEquiv_toOrientedPDCode_switchAll (D : BasedOrientedGaussCode n) :
    OrientedPDCode.ReidemeisterEquiv D.switchAll.toOrientedPDCode D.toOrientedPDCode.mirror := by
  let f : Fin n → Fin 4 := fun c ↦ if D.sign c = 1 then 1 else 3
  obtain ⟨he, ho, hcc, hcnt, -, -, -⟩ :=
    rotatePrefix_invariants f n le_rfl D.toOrientedPDCode.mirror
  have heq : D.switchAll.toOrientedPDCode = rotatePrefix f n le_rfl D.toOrientedPDCode.mirror := by
    apply OrientedPDCode.ext
    · apply PDCode.ext
      · refine Equiv.ext fun x ↦ ?_
        obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
        rw [← PDCode.crossing_apply, ← switchCrossings_univ,
          toOrientedPDCode_crossing_switchCrossings, rotatePrefix_halfEdge,
          OrientedPDCode.mirror_toPDCode, PDCode.mirror_halfEdge, ← PDCode.crossing_apply]
        simp only [Finset.mem_univ, c.isLt, ↓reduceIte, f]
      · rw [he, OrientedPDCode.mirror_toPDCode, PDCode.mirror_edgePair]
        exact toOrientedPDCode_edgePair_eq D.switchAll D
      · rw [hcnt]; simp
      · funext c
        rw [rotatePrefix_overPair, OrientedPDCode.mirror_toPDCode, PDCode.mirror_overPair,
          toOrientedPDCode_overPair, toOrientedPDCode_overPair]
        simp only [c.isLt, ↓reduceIte]; dsimp only [f]; split_ifs <;> decide
    · rw [ho, OrientedPDCode.mirror_orientation]; exact toOrientedPDCode_orientation_eq _ _
    · rw [hcc]; simp
  rw [heq]; exact (reidemeisterEquiv_rotatePrefix f n le_rfl D.toOrientedPDCode.mirror).symm
@[simp] theorem normalizedKauffmanBracket_toOrientedPDCode_switchAll {R : Type*} [CommRing R]
    (D : BasedOrientedGaussCode n) (a : Rˣ) :
    D.switchAll.toOrientedPDCode.normalizedKauffmanBracket a =
      D.toOrientedPDCode.normalizedKauffmanBracket a⁻¹ := by
  rw [(reidemeisterEquiv_toOrientedPDCode_switchAll D).normalizedKauffmanBracket_eq a,
    normalizedKauffmanBracket_pdMirror]
@[simp] theorem jonesPolynomial_toOrientedPDCode_switchAll (D : BasedOrientedGaussCode n) :
    D.switchAll.toOrientedPDCode.jonesPolynomial =
      LaurentPolynomial.invert D.toOrientedPDCode.jonesPolynomial := by
  rw [(reidemeisterEquiv_toOrientedPDCode_switchAll D).jonesPolynomial_eq,
    OrientedPDCode.jonesPolynomial_mirror]
/-- `D.switchAll.toOrientedPDCode` and `D.toOrientedPDCode.mirror` have identical Jones
polynomials. -/
theorem jonesPolynomial_toOrientedPDCode_switchAll_eq (D : BasedOrientedGaussCode n) :
    D.switchAll.toOrientedPDCode.jonesPolynomial = D.toOrientedPDCode.mirror.jonesPolynomial :=
  (reidemeisterEquiv_toOrientedPDCode_switchAll D).jonesPolynomial_eq
end PDSymmetries
end TauCeti.BasedOrientedGaussCode
namespace KnotTheory.GaussCode
/-- Half-edge involution sending `(i, b)` to `(Fin.rev i, !b)`, transporting `D.toOrientedPDCode`
to `D.reverse.toOrientedPDCode` with a half-turn (`+2` mod `4`) at every crossing. -/
def visitHalfEdgeRev (n : ℕ) : Perm (Fin (4 * n)) :=
  (visitHalfEdgeEquiv n).permCongr
    (Equiv.prodCongr Fin.revPerm ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩)
@[simp] theorem visitHalfEdgeRev_visitHalfEdgeEquiv (n : ℕ) (i : Fin (2 * n)) (b : Bool) :
    visitHalfEdgeRev n (visitHalfEdgeEquiv n (i, b)) = visitHalfEdgeEquiv n (i.rev, !b) := by
  simp [visitHalfEdgeRev, permCongr_apply]
@[simp] theorem visitHalfEdgeRev_apply_apply (n : ℕ) (h : Fin (4 * n)) :
    visitHalfEdgeRev n (visitHalfEdgeRev n h) = h := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h; simp
@[simp] theorem visitHalfEdgeRev_symm (n : ℕ) :
    (visitHalfEdgeRev n).symm = visitHalfEdgeRev n :=
  Equiv.ext fun h ↦ (visitHalfEdgeRev n).symm_apply_eq.mpr (visitHalfEdgeRev_apply_apply n h).symm
end KnotTheory.GaussCode
namespace TauCeti.BasedOrientedGaussCode
section PDSymmetriesReverse
variable {n : ℕ}
open KnotTheory.GaussCode (visitHalfEdgeRev visitHalfEdgeRev_visitHalfEdgeEquiv)
private lemma toOrientedPDCode_crossing_reverse (D : BasedOrientedGaussCode n) (c : Fin n)
    (slot : Fin 4) :
    D.reverse.toOrientedPDCode.crossing c slot =
      visitHalfEdgeRev n (D.toOrientedPDCode.crossing c (slot + 2)) := by
  have hvis : D.reverse.crossingVisit c slot = (D.crossingVisit c (slot + 2)).rev := by
    apply D.reverse.visitDataEquiv.injective
    simp only [visitDataEquiv_apply, D.reverse.visit_crossingVisit, D.reverse.over_crossingVisit,
      visit_reverse, over_reverse, Fin.rev_rev, D.visit_crossingVisit, D.over_crossingVisit,
      Prod.mk.injEq, true_and]
    exact (show ∀ s : Fin 4, (decide (s = 0 ∨ s = 2)) = decide (s + 2 = 0 ∨ s + 2 = 2) by
      decide) slot
  have hout : D.reverse.crossingOutgoing c slot = !(D.crossingOutgoing c (slot + 2)) := by
    rw [← PDCode.oppositeCrossingSlot_apply slot, D.crossingOutgoing_oppositeCrossingSlot,
      Bool.not_not, crossingOutgoing_def, crossingOutgoing_def, sign_reverse]
  simp only [PDCode.crossing_apply, toOrientedPDCode_crossing, hvis, hout,
    visitHalfEdgeRev_visitHalfEdgeEquiv]
private lemma toOrientedPDCode_edgePair_reverse (D : BasedOrientedGaussCode n) (h : Fin (4 * n)) :
    D.reverse.toOrientedPDCode.edgePair.val (visitHalfEdgeRev n h) =
      visitHalfEdgeRev n (D.toOrientedPDCode.edgePair.val h) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective h
  rw [visitHalfEdgeRev_visitHalfEdgeEquiv, toOrientedPDCode_edgePair_visitHalfEdge,
    toOrientedPDCode_edgePair_visitHalfEdge]
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, visitHalfEdgeRev_visitHalfEdgeEquiv,
      Bool.not_true]
    exact congrArg (visitHalfEdgeEquiv n)
      (Prod.ext (by simpa only [finRotate_symm_apply] using (Fin.rev_finRotate_symm i).symm) rfl)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, visitHalfEdgeRev_visitHalfEdgeEquiv,
      Bool.not_false]
    have h := congrArg Fin.rev (Fin.rev_finRotate_symm i.rev)
    exact congrArg (visitHalfEdgeEquiv n)
      (Prod.ext (by simpa only [Fin.rev_rev, finRotate_symm_apply] using h) rfl)
private lemma toPDCode_reverse_eq_rotatePrefix (D : BasedOrientedGaussCode n) :
    D.reverse.toOrientedPDCode.toPDCode = (rotatePrefix (fun _ ↦ 2) n le_rfl
      (D.toOrientedPDCode.reverse.relabel (visitHalfEdgeRev n) (Equiv.refl (Fin n)))).toPDCode := by
  let P₀ := D.toOrientedPDCode.reverse.relabel (visitHalfEdgeRev n) (Equiv.refl (Fin n))
  obtain ⟨he, -, -, hcnt, -, -, -⟩ := rotatePrefix_invariants (fun _ ↦ 2) n le_rfl P₀
  apply PDCode.ext
  · refine Equiv.ext fun x ↦ ?_
    obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective x
    rw [← PDCode.crossing_apply, toOrientedPDCode_crossing_reverse, rotatePrefix_halfEdge]
    simp only [c.isLt, ↓reduceIte, OrientedPDCode.relabel_toPDCode, ← PDCode.crossing_apply,
      PDCode.crossing_relabel, Equiv.refl_symm, Equiv.refl_apply, OrientedPDCode.reverse_toPDCode]
  · rw [he]; refine Subtype.ext (Equiv.ext fun x ↦ ?_)
    obtain ⟨h, rfl⟩ := (visitHalfEdgeRev n).surjective x
    simp [P₀, toOrientedPDCode_edgePair_reverse]
  · rw [hcnt]; simp [P₀]
  · funext c; rw [rotatePrefix_overPair]; simp [c.isLt]
/-- Orientation reversal transports the permutation triple of `D.toOrientedPDCode` along
`visitHalfEdgeRev n`. -/
theorem toPermutationTriple_toOrientedPDCode_reverse (D : BasedOrientedGaussCode n) :
    D.reverse.toOrientedPDCode.toPDCode.toPermutationTriple =
      PermutationTriple.transport (visitHalfEdgeRev n)
        D.toOrientedPDCode.toPDCode.toPermutationTriple := by
  obtain ⟨-, -, -, -, htr, -, -⟩ := rotatePrefix_invariants (fun _ ↦ 2) n le_rfl
    (D.toOrientedPDCode.reverse.relabel (visitHalfEdgeRev n) (Equiv.refl (Fin n)))
  rw [toPDCode_reverse_eq_rotatePrefix, htr]; simp
/-- Orientation reversal preserves the face count of `D.toOrientedPDCode`. -/
theorem faceCount_toOrientedPDCode_reverse (D : BasedOrientedGaussCode n) :
    D.reverse.toOrientedPDCode.toPDCode.faceCount = D.toOrientedPDCode.toPDCode.faceCount := by
  obtain ⟨-, -, -, -, -, hfp, -⟩ := rotatePrefix_invariants (fun _ ↦ 2) n le_rfl
    (D.toOrientedPDCode.reverse.relabel (visitHalfEdgeRev n) (Equiv.refl (Fin n)))
  rw [PDCode.faceCount_def, toPDCode_reverse_eq_rotatePrefix, hfp, ← PDCode.faceCount_def]; simp
/-- Orientation reversal preserves all state loop counts on `D.toOrientedPDCode`. -/
theorem stateLoopCount_toOrientedPDCode_reverse (D : BasedOrientedGaussCode n)
    (s : Fin n → Bool) :
    D.reverse.toOrientedPDCode.toPDCode.stateLoopCount s =
      D.toOrientedPDCode.toPDCode.stateLoopCount s := by
  obtain ⟨-, -, -, -, -, -, hsl⟩ := rotatePrefix_invariants (fun _ ↦ 2) n le_rfl
    (D.toOrientedPDCode.reverse.relabel (visitHalfEdgeRev n) (Equiv.refl (Fin n)))
  rw [toPDCode_reverse_eq_rotatePrefix, hsl]; simp
/-- `D.reverse.toOrientedPDCode` is Reidemeister equivalent to `D.toOrientedPDCode.reverse`. -/
theorem reidemeisterEquiv_toOrientedPDCode_reverse (D : BasedOrientedGaussCode n) :
    OrientedPDCode.ReidemeisterEquiv D.reverse.toOrientedPDCode D.toOrientedPDCode.reverse := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 (E : BasedOrientedGaussCode 0) : E = empty :=
      ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i) (funext fun c ↦ Fin.elim0 c)
    rw [h0 D.reverse, h0 D, toOrientedPDCode_empty]
    have hu1 : OrientedPDCode.unknot true = OrientedPDCode.empty.adjoinCircle true :=
      OrientedPDCode.unlinkEquiv.symm.injective (by simp)
    have hu2 : (OrientedPDCode.unknot true).reverse = OrientedPDCode.empty.adjoinCircle false :=
      OrientedPDCode.unlinkEquiv.symm.injective (by simp)
    rw [hu2, hu1]
    exact OrientedPDCode.reidemeisterEquiv_adjoinCircle_not OrientedPDCode.empty true
  · let P₀ := D.toOrientedPDCode.reverse.relabel (visitHalfEdgeRev n) (Equiv.refl (Fin n))
    obtain ⟨-, ho, hcc, -, -, -, -⟩ := rotatePrefix_invariants (fun _ ↦ 2) n le_rfl P₀
    have heq : D.reverse.toOrientedPDCode = rotatePrefix (fun _ ↦ 2) n le_rfl P₀ := by
      refine OrientedPDCode.ext (toPDCode_reverse_eq_rotatePrefix D) ?_ ?_
      · rw [ho]; funext x; obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x; simp [P₀]
      · rw [hcc]; simp [P₀, hn.ne']
    rw [heq]
    exact ((OrientedPDCode.reidemeisterEquiv_relabel D.toOrientedPDCode.reverse
      (visitHalfEdgeRev n) (Equiv.refl _)).trans
      (reidemeisterEquiv_rotatePrefix (fun _ ↦ 2) n le_rfl P₀)).symm

theorem normalizedKauffmanBracket_toOrientedPDCode_reverse {R : Type*} [CommRing R]
    (D : BasedOrientedGaussCode n) (a : Rˣ) :
    D.reverse.toOrientedPDCode.normalizedKauffmanBracket a =
      D.toOrientedPDCode.normalizedKauffmanBracket a := by
  rw [(reidemeisterEquiv_toOrientedPDCode_reverse D).normalizedKauffmanBracket_eq a]
  simp [OrientedPDCode.normalizedKauffmanBracket_def]
/-- Orientation reversal preserves the Jones polynomial of `D.toOrientedPDCode`. -/
theorem jonesPolynomial_toOrientedPDCode_reverse (D : BasedOrientedGaussCode n) :
    D.reverse.toOrientedPDCode.jonesPolynomial = D.toOrientedPDCode.jonesPolynomial := by
  rw [(reidemeisterEquiv_toOrientedPDCode_reverse D).jonesPolynomial_eq,
    OrientedPDCode.jonesPolynomial_reverse]
end PDSymmetriesReverse
/-! ### Part 4: Planarity Invariance and Descent Across the Dihedral Quotient Square -/
section PlanarityInvariance
variable {n : ℕ}
@[simp, grind =] theorem isPlanar_switchCrossing_iff (D : BasedOrientedGaussCode n) (c : Fin n) :
    (D.switchCrossing c).IsPlanar ↔ D.IsPlanar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rw [(D.switchCrossing c).isPlanar_iff_faceCount_eq hn, D.isPlanar_iff_faceCount_eq hn,
    faceCount_toOrientedPDCode_switchCrossing]
@[simp, grind =] theorem isPlanar_switchCrossings_iff (D : BasedOrientedGaussCode n)
    (S : Finset (Fin n)) : (D.switchCrossings S).IsPlanar ↔ D.IsPlanar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rw [(D.switchCrossings S).isPlanar_iff_faceCount_eq hn, D.isPlanar_iff_faceCount_eq hn,
    faceCount_toOrientedPDCode_switchCrossings]
@[simp, grind =] theorem isPlanar_mirror_iff (D : BasedOrientedGaussCode n) :
    D.mirror.IsPlanar ↔ D.IsPlanar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rw [D.mirror.isPlanar_iff_faceCount_eq hn, D.isPlanar_iff_faceCount_eq hn,
    faceCount_toOrientedPDCode_mirror]
@[simp, grind =] theorem isPlanar_switchAll_iff (D : BasedOrientedGaussCode n) :
    D.switchAll.IsPlanar ↔ D.IsPlanar := by
  rw [← switchCrossings_univ, isPlanar_switchCrossings_iff]
@[simp, grind =] theorem isPlanar_reverse_iff (D : BasedOrientedGaussCode n) :
    D.reverse.IsPlanar ↔ D.IsPlanar := by
  rw [isPlanar_iff_isPlanarKnot, isPlanar_iff_isPlanarKnot,
    (reidemeisterEquiv_toOrientedPDCode_reverse D).isPlanarKnot_iff,
    OrientedPDCode.isPlanarKnot_reverse_iff]
@[simp, grind =] theorem isPlanar_relabel_iff (D : BasedOrientedGaussCode n) (e : Perm (Fin n)) :
    (D.relabel e).IsPlanar ↔ D.IsPlanar := by rw [isPlanar_iff, isPlanar_iff]; simp
@[simp, grind =] theorem isPlanar_rotateBasepoint_iff (D : BasedOrientedGaussCode n) :
    (rotateBasepoint n D).IsPlanar ↔ D.IsPlanar := by rw [isPlanar_iff, isPlanar_iff]; simp
/-- Inserting a kink preserves and reflects planarity of a based oriented Gauss code. -/
@[simp, grind =] theorem isPlanar_insertKink_iff (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (s : ℤˣ) : (D.insertKink k o s).IsPlanar ↔ D.IsPlanar := by
  rw [isPlanar_iff_isPlanarKnot, isPlanar_iff_isPlanarKnot,
    ← (D.reidemeisterEquiv_toOrientedPDCode_insertKink k o s).isPlanarKnot_iff]
end PlanarityInvariance
end TauCeti.BasedOrientedGaussCode

namespace TauCeti.OrientedGaussCode
variable {n : ℕ}
/-- An unbased oriented Gauss code is planar if its based representatives are planar. -/
def IsPlanar (D : OrientedGaussCode n) : Prop :=
  D.lift BasedOrientedGaussCode.IsPlanar (fun E ↦ propext E.isPlanar_rotateBasepoint_iff)
theorem isPlanar_def (D : OrientedGaussCode n) : D.IsPlanar ↔
    D.lift BasedOrientedGaussCode.IsPlanar (fun E ↦ propext E.isPlanar_rotateBasepoint_iff) :=
  Iff.rfl
@[simp, grind =] theorem isPlanar_forgetBasepoint_iff (D : BasedOrientedGaussCode n) :
    D.forgetBasepoint.IsPlanar ↔ D.IsPlanar := (OrientedGaussCode.lift_forgetBasepoint _ _ D).to_iff
/-- Planarity of an unbased oriented Gauss code is decidable. -/
noncomputable instance instDecidablePredIsPlanar : DecidablePred (@IsPlanar n) := fun D ↦
  decidable_of_iff (D.lift (fun E ↦ decide E.IsPlanar) (fun E ↦ by simp) = true)
    (D.inductionOn fun E ↦ by simp)
@[simp] theorem isPlanar_of_zero (D : OrientedGaussCode 0) : D.IsPlanar :=
  D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_mirror_iff (D : OrientedGaussCode n) :
    D.mirror.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_switchAll_iff (D : OrientedGaussCode n) :
    D.switchAll.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_reverse_iff (D : OrientedGaussCode n) :
    D.reverse.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_relabel_iff (D : OrientedGaussCode n) (e : Perm (Fin n)) :
    (D.relabel e).IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
end TauCeti.OrientedGaussCode

namespace TauCeti.BasedUnorientedGaussCode
variable {n : ℕ}
/-- A based unoriented Gauss code is planar if its oriented representatives are planar. -/
def IsPlanar (D : BasedUnorientedGaussCode n) : Prop :=
  D.lift BasedOrientedGaussCode.IsPlanar (fun E ↦ propext E.isPlanar_reverse_iff)
theorem isPlanar_def (D : BasedUnorientedGaussCode n) : D.IsPlanar ↔
    D.lift BasedOrientedGaussCode.IsPlanar (fun E ↦ propext E.isPlanar_reverse_iff) := Iff.rfl
@[simp, grind =] theorem isPlanar_forgetOrientation_iff (D : BasedOrientedGaussCode n) :
    D.forgetOrientation.IsPlanar ↔ D.IsPlanar :=
  (BasedUnorientedGaussCode.lift_forgetOrientation _ _ D).to_iff
/-- Planarity of a based unoriented Gauss code is decidable. -/
noncomputable instance instDecidablePredIsPlanar : DecidablePred (@IsPlanar n) := fun D ↦
  decidable_of_iff (D.lift (fun E ↦ decide E.IsPlanar) (fun E ↦ by simp) = true)
    (D.inductionOn fun E ↦ by simp)
@[simp] theorem isPlanar_of_zero (D : BasedUnorientedGaussCode 0) : D.IsPlanar :=
  D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_mirror_iff (D : BasedUnorientedGaussCode n) :
    D.mirror.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_switchAll_iff (D : BasedUnorientedGaussCode n) :
    D.switchAll.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_relabel_iff (D : BasedUnorientedGaussCode n) (e : Perm (Fin n)) :
    (D.relabel e).IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
end TauCeti.BasedUnorientedGaussCode

namespace TauCeti.UnorientedGaussCode
variable {n : ℕ}
/-- An unbased unoriented Gauss code is planar if its based oriented representatives are planar. -/
def IsPlanar (D : UnorientedGaussCode n) : Prop :=
  UnorientedGaussCode.lift BasedOrientedGaussCode.IsPlanar
    (fun E ↦ propext E.isPlanar_rotateBasepoint_iff)
    (fun E ↦ propext E.isPlanar_reverse_iff) D
theorem isPlanar_def (D : UnorientedGaussCode n) : D.IsPlanar ↔
    UnorientedGaussCode.lift BasedOrientedGaussCode.IsPlanar
      (fun E ↦ propext E.isPlanar_rotateBasepoint_iff)
      (fun E ↦ propext E.isPlanar_reverse_iff) D := Iff.rfl
@[simp, grind =] theorem isPlanar_toUnorientedGaussCode_iff (D : BasedOrientedGaussCode n) :
    D.toUnorientedGaussCode.IsPlanar ↔ D.IsPlanar :=
  (UnorientedGaussCode.lift_toUnorientedGaussCode _ _ _ D).to_iff
@[simp, grind =] theorem isPlanar_forgetOrientation_iff (D : OrientedGaussCode n) :
    D.forgetOrientation.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_forgetBasepoint_iff (D : BasedUnorientedGaussCode n) :
    D.forgetBasepoint.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
/-- Planarity of an unbased unoriented Gauss code is decidable. -/
noncomputable instance instDecidablePredIsPlanar : DecidablePred (@IsPlanar n) := fun D ↦
  decidable_of_iff (UnorientedGaussCode.lift (fun E ↦ decide E.IsPlanar)
    (fun E ↦ by simp) (fun E ↦ by simp) D = true) (D.inductionOn fun E ↦ by simp)
@[simp] theorem isPlanar_of_zero (D : UnorientedGaussCode 0) : D.IsPlanar :=
  D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_mirror_iff (D : UnorientedGaussCode n) :
    D.mirror.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_switchAll_iff (D : UnorientedGaussCode n) :
    D.switchAll.IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isPlanar_relabel_iff (D : UnorientedGaussCode n) (e : Perm (Fin n)) :
    (D.relabel e).IsPlanar ↔ D.IsPlanar := D.inductionOn fun _ ↦ by simp
/-- An unbased unoriented Gauss code is even if its based oriented representatives are even. -/
def IsEven (D : UnorientedGaussCode n) : Prop :=
  UnorientedGaussCode.lift BasedOrientedGaussCode.IsEven
    (fun E ↦ propext E.isEven_rotateBasepoint_iff)
    (fun E ↦ propext E.isEven_reverse_iff) D
theorem isEven_def (D : UnorientedGaussCode n) : D.IsEven ↔
    UnorientedGaussCode.lift BasedOrientedGaussCode.IsEven
      (fun E ↦ propext E.isEven_rotateBasepoint_iff)
      (fun E ↦ propext E.isEven_reverse_iff) D := Iff.rfl
@[simp, grind =] theorem isEven_toUnorientedGaussCode_iff (D : BasedOrientedGaussCode n) :
    D.toUnorientedGaussCode.IsEven ↔ D.IsEven :=
  (UnorientedGaussCode.lift_toUnorientedGaussCode _ _ _ D).to_iff
@[simp, grind =] theorem isEven_forgetOrientation_iff (D : OrientedGaussCode n) :
    D.forgetOrientation.IsEven ↔ D.IsEven := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isEven_forgetBasepoint_iff (D : BasedUnorientedGaussCode n) :
    D.forgetBasepoint.IsEven ↔ D.IsEven := D.inductionOn fun _ ↦ by simp
/-- Evenness of an unbased unoriented Gauss code is decidable. -/
instance instDecidablePredIsEven : DecidablePred (@IsEven n) := fun D ↦
  decidable_of_iff (UnorientedGaussCode.lift (fun E ↦ decide E.IsEven)
    (fun E ↦ by simp) (fun E ↦ by simp) D = true) (D.inductionOn fun E ↦ by simp)
@[simp, grind =] theorem isEven_mirror_iff (D : UnorientedGaussCode n) :
    D.mirror.IsEven ↔ D.IsEven := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isEven_switchAll_iff (D : UnorientedGaussCode n) :
    D.switchAll.IsEven ↔ D.IsEven := D.inductionOn fun _ ↦ by simp
@[simp, grind =] theorem isEven_relabel_iff (D : UnorientedGaussCode n) (e : Perm (Fin n)) :
    (D.relabel e).IsEven ↔ D.IsEven := D.inductionOn fun _ ↦ by simp
end TauCeti.UnorientedGaussCode

/-! ### Part 5: Checkerboard Coloring of Planar Ribbon Graphs & Gauss's 1844 Parity Theorem -/

section CheckerboardRibbonGraph

private lemma zmod2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by revert x; decide
private lemma zmod2_symm_add_one {x y : ZMod 2} (h : y = x + 1) : x = y + 1 := by
  revert x y h; decide
private lemma zmod2_sub_add_one_eq_zero {x y : ZMod 2} (h : (x - y) + 1 = 0) : y = x + 1 := by
  revert x y h; decide
private lemma natCast_zmod2_zero {m : ℕ} (hm : Even m) : (m : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := hm; push_cast; generalize (k : ZMod 2) = z; revert z; decide
private lemma natCast_zmod2_one {m : ℕ} (hm : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hm; push_cast; generalize (k : ZMod 2) = z; revert z; decide
private lemma odd_of_natCast_zmod2_one {m : ℕ} (hm : (m : ZMod 2) = 1) : Odd m :=
  m.even_or_odd.elim (fun he ↦ by rw [natCast_zmod2_zero he] at hm; exact absurd hm (by decide)) id

private lemma even_card_of_involutive_mapsTo {α : Type*} [LinearOrder α] {σ : Perm α}
    (hinv : Function.Involutive σ) {s : Finset α} (hs : ∀ x ∈ s, σ x ∈ s)
    (hne : ∀ x ∈ s, σ x ≠ x) : Even s.card := by
  have hpart := s.card_filter_add_card_filter_not (fun x ↦ x < σ x)
  have hbij : (s.filter (fun x ↦ ¬ x < σ x)).card = (s.filter (fun x ↦ x < σ x)).card :=
    Finset.card_bij (fun x _ ↦ σ x)
      (fun x hx ↦ by
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hs x hx.1, (lt_of_le_of_ne (not_lt.mp hx.2) (hne x hx.1)).trans_eq (hinv x).symm⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun y hy ↦ by
        simp only [Finset.mem_filter] at hy
        exact ⟨σ y, Finset.mem_filter.mpr ⟨hs y hy.1, by rw [hinv y]; exact not_lt.mpr hy.2.le⟩,
          hinv y⟩)
  exact ⟨(s.filter (fun x ↦ x < σ x)).card, by omega⟩
private lemma exists_checkerboard_noncrossing {m : ℕ} [NeZero m] {σ : Perm (Fin m)}
    (hinv : Function.Involutive σ) (hσ : σ.IsNoncrossingMatching) :
    ∃ f : Fin m → ZMod 2, (∀ y : Fin m, f (σ (finRotate m y)) = f y) ∧
      (∀ z : Fin m, σ z ≠ z → f (σ z) = f z + 1) := by
  let pref (k : Fin m) : Finset (Fin m) := (Finset.Iic k).filter (fun j ↦ σ j ≠ j)
  let f : Fin m → ZMod 2 := fun k ↦ ((pref k).card : ZMod 2)
  have hact_lt {a : Fin m} (ha : a < σ a) : f (σ a) = f a + 1 := by
    let S : Finset (Fin m) := (Finset.Ioo a (σ a)).filter (fun j ↦ σ j ≠ j)
    have hS_even : Even S.card := even_card_of_involutive_mapsTo hinv
      (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
        exact ⟨hσ.apply_mem_Ioo hinv hj.1.1 hj.1.2, fun hc ↦ hj.2 (σ.injective hc)⟩)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    have hIic : Finset.Iic (σ a) = insert (σ a) (Finset.Iic a ∪ Finset.Ioo a (σ a)) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo,
        Fin.le_def, Fin.lt_def, Fin.ext_iff]; have := Fin.lt_def.mp ha; omega
    have hnotMem : σ a ∉ pref a ∪ S := by
      simp only [pref, S, Finset.mem_union, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioo]
      rintro (⟨hle, -⟩ | ⟨⟨_, hlt⟩, -⟩); exacts [not_lt_of_ge hle ha, lt_irrefl _ hlt]
    have hdisj : Disjoint (pref a) S := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      not_lt_of_ge (Finset.mem_Iic.mp (Finset.mem_filter.mp hj1).1)
        (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj2).1).1
    have hpref : pref (σ a) = insert (σ a) (pref a ∪ S) := by
      dsimp only [pref, S]; rw [hIic, Finset.filter_insert]
      split_ifs with hc
      · rw [Finset.filter_union]
      · push Not at hc; rw [hinv a] at hc; exact absurd hc ha.ne
    dsimp only [f]
    rw [hpref, Finset.card_insert_of_notMem hnotMem, Finset.card_union_of_disjoint hdisj,
      Nat.cast_add, Nat.cast_add, Nat.cast_one, natCast_zmod2_zero hS_even]; ring
  have hact (z : Fin m) (hz : σ z ≠ z) : f (σ z) = f z + 1 :=
    (lt_or_gt_of_ne hz.symm).elim hact_lt fun _ ↦
      zmod2_symm_add_one (by simpa only [hinv z] using hact_lt (a := σ z) (by rwa [hinv]))
  have hrot (y : Fin m) :
      f (finRotate m y) = f y + if σ (finRotate m y) ≠ finRotate m y then 1 else 0 := by
    by_cases hwrap : y.val + 1 = m
    · have hfy : f y = 0 := by
        have hIic : Finset.Iic y = Finset.univ := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
          have := j.isLt; omega
        have hev : Even (Finset.univ.filter (fun j : Fin m ↦ σ j ≠ j)).card :=
          even_card_of_involutive_mapsTo hinv
            (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun hc ↦ (Finset.mem_filter.mp hj).2 (σ.injective hc)⟩)
            (fun j hj ↦ (Finset.mem_filter.mp hj).2)
        dsimp only [f, pref]; rw [hIic, natCast_zmod2_zero hev]
      have h0 : finRotate m y = ⟨0, NeZero.pos m⟩ :=
        Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hwrap])
      have hIic0 : Finset.Iic (⟨0, NeZero.pos m⟩ : Fin m) = {⟨0, NeZero.pos m⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hfy, zero_add, h0]; dsimp only [f, pref]
      rw [hIic0, Finset.filter_singleton]; split_ifs <;> simp
    · have hval : (finRotate m y).val = y.val + 1 :=
        Fin.coe_finRotate_of_add_one_lt (by have := y.isLt; omega)
      have hIic : Finset.Iic (finRotate m y) = insert (finRotate m y) (Finset.Iic y) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, hval]; omega
      have hnotMem : finRotate m y ∉ pref y := by
        simp only [pref, Finset.mem_filter, Finset.mem_Iic, Fin.le_def, hval]; omega
      dsimp only [f, pref]; rw [hIic, Finset.filter_insert]
      split_ifs
      exacts [by rw [Finset.card_insert_of_notMem hnotMem, Nat.cast_add, Nat.cast_one],
        by rw [add_zero]]
  refine ⟨f, fun y ↦ ?_, hact⟩
  have hry := hrot y
  by_cases hz : σ (finRotate m y) = finRotate m y
  · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] at hry; rw [hz, hry]
  · rw [hact _ hz, hry]; split_ifs with hc
    exacts [zmod2_add_one_add_one (f y), absurd hz hc]
private lemma sameCycle_swap_mul_iff {X : Type*} [Finite X] [DecidableEq X] {ρ : Perm X}
    {a b : X} (hab : ¬ ρ.SameCycle a b) (u w : X) :
    (Equiv.swap a b * ρ).SameCycle u w ↔ ρ.SameCycle u w ∨
      ((ρ.SameCycle u a ∨ ρ.SameCycle u b) ∧ (ρ.SameCycle w a ∨ ρ.SameCycle w b)) := by
  have hmerge := sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
    (ρ.injective.mem_periodicPts b) hab
  refine ⟨fun h ↦ h.sameCycle_or_of_swap_mul, fun h ↦ h.elim hmerge.swap_mul_of_sameCycle ?_⟩
  rintro ⟨hu, hw⟩
  exact (hu.elim hmerge.swap_mul_of_sameCycle
    (fun h ↦ (hmerge.swap_mul_of_sameCycle h).trans hmerge.symm)).trans
    (hw.elim hmerge.swap_mul_of_sameCycle
      (fun h ↦ (hmerge.swap_mul_of_sameCycle h).trans hmerge.symm)).symm
private lemma swap_mul_involutive_ne_self_iff {X : Type*} [DecidableEq X] {α : Perm X}
    (hα : Function.Involutive α) (x w : X) :
    (Equiv.swap x (α x) * α) w ≠ w ↔ α w ≠ w ∧ w ≠ x ∧ w ≠ α x := by
  rcases eq_or_ne w x with rfl | hwx; · simp
  rcases eq_or_ne w (α x) with rfl | hwα; · simp [hα x]
  rw [Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwα (by rw [← h, hα w])) (fun h ↦ hwx (α.injective h))]
  simp [hwx, hwα]
private lemma even_active_contractEdge {X : Type*} [Fintype X] [DecidableEq X] {ρ α : Perm X}
    (hα : Function.Involutive α) {x : X} (hx : ¬ ρ.SameCycle x (α x))
    (heven : ∀ z : X, Even (Finset.univ.filter (fun w ↦ ρ.SameCycle z w ∧ α w ≠ w)).card)
    (u : X) : Even (Finset.univ.filter (fun w ↦ (Equiv.swap x (α x) * ρ).SameCycle u w ∧
      (Equiv.swap x (α x) * α) w ≠ w)).card := by
  classical
  have hxne : α x ≠ x := fun h ↦ hx (by rw [h])
  by_cases hux : ρ.SameCycle u x ∨ ρ.SameCycle u (α x)
  · let S₁ : Finset X := Finset.univ.filter (fun w ↦ ρ.SameCycle x w ∧ α w ≠ w)
    let S₂ : Finset X := Finset.univ.filter (fun w ↦ ρ.SameCycle (α x) w ∧ α w ≠ w)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
      hx ((Finset.mem_filter.mp hw1).2.1.trans (Finset.mem_filter.mp hw2).2.1.symm)
    have hx_mem : x ∈ S₁ ∪ S₂ := Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl ρ x, hxne⟩)
    have hαx_mem : α x ∈ (S₁ ∪ S₂).erase x := Finset.mem_erase.mpr ⟨hxne, Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl ρ (α x),
        fun h ↦ hxne.symm (by rwa [hα x] at h)⟩)⟩
    have hset : Finset.univ.filter (fun w ↦ (Equiv.swap x (α x) * ρ).SameCycle u w ∧
        (Equiv.swap x (α x) * α) w ≠ w) = ((S₁ ∪ S₂).erase x).erase (α x) := by
      ext w; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_union, sameCycle_swap_mul_iff hx u w, swap_mul_involutive_ne_self_iff hα x w]
      refine ⟨fun ⟨hsc, ha, hwx, hwα⟩ ↦ ⟨hwα, hwx, ?_⟩,
        fun ⟨hwα, hwx, hsc⟩ ↦ ⟨Or.inr ⟨hux, hsc.elim (fun h1 ↦ Or.inl h1.1.symm)
          (fun h2 ↦ Or.inr h2.1.symm)⟩, hsc.elim And.right And.right, hwx, hwα⟩⟩
      rcases hsc with huw | ⟨-, hw⟩
      · exact hux.elim (fun h1 ↦ Or.inl ⟨h1.symm.trans huw, ha⟩)
          (fun h2 ↦ Or.inr ⟨h2.symm.trans huw, ha⟩)
      · exact hw.elim (fun h1 ↦ Or.inl ⟨h1.symm, ha⟩) (fun h2 ↦ Or.inr ⟨h2.symm, ha⟩)
    have hc1 := Finset.card_erase_add_one hx_mem
    have hc2 := Finset.card_erase_add_one hαx_mem
    have hu_card := Finset.card_union_of_disjoint hdisj
    obtain ⟨k₁, hk₁⟩ := heven x; obtain ⟨k₂, hk₂⟩ := heven (α x)
    rw [hset]; refine ⟨k₁ + k₂ - 1, ?_⟩
    change S₁.card = k₁ + k₁ at hk₁; change S₂.card = k₂ + k₂ at hk₂; omega
  · push Not at hux
    have hset : Finset.univ.filter (fun w ↦ (Equiv.swap x (α x) * ρ).SameCycle u w ∧
        (Equiv.swap x (α x) * α) w ≠ w) =
        Finset.univ.filter (fun w ↦ ρ.SameCycle u w ∧ α w ≠ w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        sameCycle_swap_mul_iff hx u w, swap_mul_involutive_ne_self_iff hα x w]
      exact ⟨fun ⟨hsc, ha, _, _⟩ ↦ ⟨hsc.resolve_right fun ⟨hu, _⟩ ↦ hu.elim hux.1 hux.2, ha⟩,
        fun ⟨huw, ha⟩ ↦ ⟨Or.inl huw, ha, fun hwx ↦ hux.1 (hwx ▸ huw), fun hwα ↦ hux.2 (hwα ▸ huw)⟩⟩
    rw [hset]; exact heven u
private lemma exists_checkerboard_ribbonGraph {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {ρ α : Perm X} (hα : Function.Involutive α)
    (hconn : MulAction.IsPretransitive (Subgroup.closure ({ρ, α} : Set (Perm X))) X)
    (heuler : orbitCount (α * ρ) + orbitCount ρ + orbitCount α = Fintype.card X + 2)
    (heven : ∀ x : X, Even (Finset.univ.filter (fun w ↦ ρ.SameCycle x w ∧ α w ≠ w)).card) :
    ∃ f : X → ZMod 2, (∀ y : X, f (α (ρ y)) = f y) ∧ (∀ z : X, α z ≠ z → f (α z) = f z + 1) := by
  classical
  induction hk : orbitCount ρ using Nat.strong_induction_on generalizing ρ α with
  | _ k ih =>
  by_cases hρ : orbitCount ρ = 1
  · obtain ⟨e, he⟩ := exists_equiv_permCongr_eq_finRotate hρ
    have hm : NeZero (Fintype.card X) := ⟨Fintype.card_ne_zero⟩
    let c := SpanningTreeContraction.ofOrbitCountEqOne hα hρ
    have he' : e.permCongr c.rotation = finRotate (Fintype.card X) := by
      rwa [SpanningTreeContraction.ofOrbitCountEqOne_rotation]
    have hnc : (e.permCongr α).IsNoncrossingMatching := by
      simpa only [c, SpanningTreeContraction.ofOrbitCountEqOne_matching] using
        (c.isNoncrossingMatching_permCongr_matching_iff e he').mpr heuler
    obtain ⟨f₀, hf₀_face, hf₀_act⟩ :=
      exists_checkerboard_noncrossing (fun y ↦ by simp [hα _]) hnc
    refine ⟨fun x ↦ f₀ (e x), fun y ↦ by
      simpa only [← he, permCongr_apply, symm_apply_apply] using hf₀_face (e y), fun z hz ↦ ?_⟩
    simpa only [permCongr_apply, symm_apply_apply] using hf₀_act (e z) (by
      rw [permCongr_apply, symm_apply_apply]; exact e.injective.ne hz)
  · obtain ⟨g, hg, x, hx⟩ := exists_not_sameCycle_apply_of_isPretransitive_closure hconn hρ
    rw [Set.mem_singleton_iff] at hg; rw [hg] at hx
    have hxne : α x ≠ x := fun h ↦ hx (by rw [h])
    let ρ' := Equiv.swap x (α x) * ρ; let α' := Equiv.swap x (α x) * α
    have hprod : α' * ρ' = α * ρ := by
      change (Equiv.swap x (α x) * α) * (Equiv.swap x (α x) * ρ) = α * ρ
      rw [← mul_assoc, hα.swap_mul_mul_swap x]
    have horb_ρ : orbitCount ρ' + 1 = orbitCount ρ :=
      orbitCount_swap_mul_add_one_of_not_sameCycle hx
    have horb_α : orbitCount α' = orbitCount α + 1 :=
      orbitCount_swap_mul_of_sameCycle hxne.symm ⟨1, rfl⟩
    obtain ⟨f, hf_face', hf_act'⟩ := ih (orbitCount ρ') (by omega) (ρ := ρ') (α := α')
      (hα.swap_mul x) (isPretransitive_closure_swap_mul_swap_mul hx hconn)
      (by rw [hprod, horb_α]; omega) (even_active_contractEdge hα hx heven) rfl
    have hf_face (y : X) : f (α (ρ y)) = f y := by
      have h := hf_face' y; rwa [← Perm.mul_apply, hprod, Perm.mul_apply] at h
    have hf_other {w : X} (hwx : w ≠ x) (hwα : w ≠ α x) (hwa : α w ≠ w) : f (α w) = f w + 1 := by
      have h := hf_act' w ((swap_mul_involutive_ne_self_iff hα x w).mpr ⟨hwa, hwx, hwα⟩)
      rwa [show α' w = α w from (Perm.mul_apply _ _ _).trans <| Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hwα (by rw [← h, hα w])) (fun h ↦ hwx (α.injective h))] at h
    have hfx : f (α x) = f x + 1 := by
      let C : Finset X := Finset.univ.filter (fun w ↦ ρ.SameCycle x w)
      have hsum_zero : ∑ w ∈ C, (f w - f (α w)) = 0 := by
        have hinv_eq (w : X) : f (α w) = f (ρ⁻¹ w) := by
          have h := hf_face (ρ⁻¹ w); rwa [Perm.inv_def, Equiv.apply_symm_apply] at h
        simp_rw [hinv_eq, Finset.sum_sub_distrib, sub_eq_zero]; symm
        exact Finset.sum_bij (fun w _ ↦ ρ⁻¹ w)
          (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hw).2.trans ⟨-1, by simp⟩⟩)
          (fun _ _ _ _ h ↦ ρ⁻¹.injective h)
          (fun y hy ↦ ⟨ρ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hy).2.trans ⟨1, by simp⟩⟩, by simp⟩) (fun _ _ ↦ rfl)
      rw [← Finset.add_sum_erase C _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl ρ x⟩)] at hsum_zero
      have hterm (w : X) (hw : w ∈ C.erase x) :
          f w - f (α w) = if α w ≠ w then 1 else 0 := by
        obtain ⟨hwx, hwC⟩ := Finset.mem_erase.mp hw
        have hwα : w ≠ α x := fun hwα ↦ hx (hwα ▸ (Finset.mem_filter.mp hwC).2)
        by_cases hwa : α w = w
        · simp [hwa]
        · rw [hf_other hwx hwα hwa, (show ∀ u : ZMod 2, u - (u + 1) = 1 by decide) (f w)]
          split_ifs with hc; exacts [rfl, absurd hwa hc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole] at hsum_zero
      have hfilter_eq : (C.erase x).filter (fun w ↦ α w ≠ w) =
          (Finset.univ.filter (fun w ↦ ρ.SameCycle x w ∧ α w ≠ w)).erase x := by
        ext w; simp [C, and_assoc]
      have hx_act : x ∈ Finset.univ.filter (fun w ↦ ρ.SameCycle x w ∧ α w ≠ w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl ρ x, hxne⟩
      have hcard_er := Finset.card_erase_add_one hx_act
      obtain ⟨m, hm⟩ := heven x
      have hodd : Odd (((C.erase x).filter (fun w ↦ α w ≠ w)).card) := by
        rw [hfilter_eq]; refine ⟨m - 1, ?_⟩
        change (Finset.univ.filter _).card = m + m at hm; omega
      rw [natCast_zmod2_one hodd] at hsum_zero
      exact zmod2_sub_add_one_eq_zero hsum_zero
    refine ⟨f, hf_face, fun z hz ↦ ?_⟩
    rcases eq_or_ne z x with rfl | hzx; · exact hfx
    rcases eq_or_ne z (α x) with rfl | hzα; · rw [hα x]; exact zmod2_symm_add_one hfx
    exact hf_other hzx hzα hz
end CheckerboardRibbonGraph

namespace TauCeti.BasedOrientedGaussCode
section GaussParity
variable {n : ℕ}
private lemma card_crossingRotation_cycle_eq_four (P : PDCode n) (x : Fin (4 * n)) :
    (Finset.univ.filter (fun w ↦ P.crossingRotation.SameCycle x w ∧ P.edgePair.val w ≠ w)).card =
      4 := by
  obtain ⟨z, rfl⟩ := P.halfEdge.surjective x
  obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
  rw [← P.crossing_apply]
  have hpow (k : ℕ) : (P.crossingRotation ^ k) (P.crossing c slot) =
      P.crossing c (slot + k • (1 : Fin 4)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih, PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        succ_nsmul']; congr 1; abel
  have heq : Finset.univ.filter
      (fun w ↦ P.crossingRotation.SameCycle (P.crossing c slot) w ∧ P.edgePair.val w ≠ w) =
      Finset.univ.image (P.crossing c) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hsc, _⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      exact ⟨slot + k • (1 : Fin 4), (hpow k).symm.trans hk⟩
    · rw [← ht]; refine ⟨⟨((t - slot).val : ℤ), ?_⟩, P.edgePair.apply_ne _⟩
      rw [zpow_natCast, hpow]; congr 1
      exact (show ∀ s u : Fin 4, s + (u - s).val • (1 : Fin 4) = u by decide) slot t
  rw [heq, Finset.card_image_of_injective _ (fun s t h ↦ (P.crossing_eq_crossing_iff.mp h).2),
    Finset.card_fin]
/-- **Gauss's Parity Theorem (1844)**: every planar based oriented Gauss code is even. -/
theorem IsPlanar.isEven {D : BasedOrientedGaussCode n} (hD : D.IsPlanar) : D.IsEven := by
  rw [isEven_def]; intro i; have hn : 0 < n := by have := i.isLt; omega
  let P := D.toOrientedPDCode.toPDCode
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  have hconn := (D.isConnected_toPermutationTriple_toOrientedPDCode hn).isPretransitive
  rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
    PDCode.toPermutationTriple_σ1] at hconn
  have hface : orbitCount (P.edgePair.val * P.crossingRotation) = n + 2 := by
    have hf := (D.isPlanar_iff_faceCount_eq hn).mp hD
    rwa [PDCode.faceCount_def, PDCode.facePerm_def] at hf
  have heuler : orbitCount (P.edgePair.val * P.crossingRotation) +
      orbitCount P.crossingRotation + orbitCount P.edgePair.val =
      Fintype.card (Fin (4 * n)) + 2 := by
    rw [hface, P.orbitCount_crossingRotation, P.orbitCount_edgePair, Fintype.card_fin]; omega
  obtain ⟨f, hf_face, hf_edge⟩ := exists_checkerboard_ribbonGraph P.edgePair.prop.involutive
    hconn heuler (fun x ↦ by rw [card_crossingRotation_cycle_eq_four]; exact ⟨2, rfl⟩)
  have hf_rot (y : Fin (4 * n)) : f (P.crossingRotation y) = f y + 1 := by
    have h1 := hf_edge (P.edgePair.val (P.crossingRotation y)) (P.edgePair.apply_ne _)
    rwa [P.edgePair.apply_apply, hf_face y] at h1
  have hf_turn (y : Fin (4 * n)) : f (P.crossingTurn y) = f y := by
    obtain ⟨z, rfl⟩ := P.halfEdge.surjective y
    obtain ⟨⟨c, slot⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective z
    rw [PDCode.crossingTurn_crossing, PDCode.oppositeCrossingSlot_apply, ← P.crossing_apply]
    have h1 := hf_rot (P.crossing c slot); have h2 := hf_rot (P.crossing c (slot + 1))
    rw [PDCode.crossing_apply, PDCode.crossingRotation_crossing, ← P.crossing_apply] at h1 h2
    rw [show slot + 2 = slot + 1 + 1 by abel, h2, h1, zmod2_add_one_add_one]
  let g : Fin (2 * n) → ZMod 2 := fun j ↦ f (visitHalfEdgeEquiv n (j, true))
  have hg_step (j : Fin (2 * n)) : g (finRotate (2 * n) j) = g j + 1 := by
    have hturn := D.toOrientedPDCode_crossingTurn_visitHalfEdge (finRotate (2 * n) j) false
    have hedge := D.toOrientedPDCode_edgePair_visitHalfEdge j true
    simp only [↓reduceIte] at hedge; dsimp only [g]
    rw [show visitHalfEdgeEquiv n (finRotate (2 * n) j, true) =
        P.crossingTurn (P.edgePair.val (visitHalfEdgeEquiv n (j, true))) by
      rw [hedge]; exact hturn.symm, hf_turn, hf_edge _ (P.edgePair.apply_ne _)]
  have hg_val (j : Fin (2 * n)) : g j = g ⟨0, by omega⟩ + (j.val : ZMod 2) := by
    rcases j with ⟨m, hm⟩; induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < 2 * n := by omega
      have hrot : finRotate (2 * n) ⟨m, hm'⟩ = ⟨m + 1, hm⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt hm)
      have hstep := hg_step ⟨m, hm'⟩; rw [hrot, ih hm'] at hstep; rw [hstep, add_assoc]; simp
  have hg_over_under (c : Fin n) : g (D.underVisit c) = g (D.overVisit c) + 1 := by
    have h2 : P.crossing c 2 = visitHalfEdgeEquiv n (D.overVisit c, true) := by
      rw [PDCode.crossing_apply, D.toOrientedPDCode_crossing]; congr 1
      refine Prod.ext
        (eq_overVisit_iff.mpr ⟨D.visit_crossingVisit c 2, D.over_crossingVisit c 2⟩) ?_
      dsimp only; rw [crossingOutgoing_def]; split_ifs <;> decide
    have mkU (s : Fin 4) (ho : D.over (D.crossingVisit c s) = false)
        (hout : D.crossingOutgoing c s = true) :
        P.crossing c s = visitHalfEdgeEquiv n (D.underVisit c, true) := by
      rw [PDCode.crossing_apply, D.toOrientedPDCode_crossing]
      exact congrArg (visitHalfEdgeEquiv n)
        (Prod.ext (eq_underVisit_iff.mpr ⟨D.visit_crossingVisit c s, ho⟩) hout)
    rcases Int.units_eq_one_or (D.sign c) with hs | hs
    · have h3 := mkU 3 (by simp) (by simp [crossingOutgoing_def, hs])
      have hr := hf_rot (P.crossing c 2)
      rwa [PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        show (2 : Fin 4) + 1 = 3 by decide, h3, ← PDCode.crossing_apply, h2] at hr
    · have h1 := mkU 1 (by simp) (by simp [crossingOutgoing_def, hs])
      have hr := hf_rot (P.crossing c 1)
      rw [PDCode.crossing_apply, PDCode.crossingRotation_crossing,
        show (1 : Fin 4) + 1 = 2 by decide, h2, ← PDCode.crossing_apply, h1] at hr
      exact zmod2_symm_add_one hr
  have hg_part : g (D.partner.val i) = g i + 1 := by
    have h := hg_over_under (D.visit i)
    cases ho : D.over i
    · have hi := eq_underVisit_iff.mpr ⟨rfl, ho⟩
      rw [← D.partner_underVisit, ← hi] at h; exact zmod2_symm_add_one h
    · have hi := eq_overVisit_iff.mpr ⟨rfl, ho⟩
      rw [← D.partner_overVisit, ← hi] at h; exact h
  rw [hg_val (D.partner.val i), hg_val i] at hg_part
  exact odd_of_natCast_zmod2_one <| by
    rw [Nat.cast_add]
    exact (show ∀ a b c : ZMod 2, a + c = a + b + 1 → b + c = 1 by decide)
      (g ⟨0, by omega⟩) (i.val : ZMod 2) ((D.partner.val i).val : ZMod 2) hg_part
/-- Every vertex in the chord interlacing graph of a planar based oriented Gauss code has even
degree. -/
theorem IsPlanar.even_degree {D : BasedOrientedGaussCode n} (hD : D.IsPlanar) (c : Fin n) :
    Even (D.interlaceGraph.degree c) := (D.isEven_iff_forall_even_degree).mp hD.isEven c
end GaussParity
end TauCeti.BasedOrientedGaussCode

namespace TauCeti.OrientedGaussCode
variable {n : ℕ}
/-- **Gauss's Parity Theorem (unbased oriented)**: every planar unbased oriented Gauss code is
even. -/
theorem IsPlanar.isEven {D : OrientedGaussCode n} (hD : D.IsPlanar) : D.IsEven :=
  D.inductionOn (fun E hE ↦
    (isEven_forgetBasepoint_iff E).mpr ((isPlanar_forgetBasepoint_iff E).mp hE).isEven) hD
/-- Every vertex of the chord interlacing graph of a planar unbased oriented Gauss code has even
degree. -/
theorem IsPlanar.even_degree {D : OrientedGaussCode n} (hD : D.IsPlanar) (c : Fin n) :
    Even (D.interlaceGraph.degree c) := (D.isEven_iff_forall_even_degree).mp hD.isEven c
end TauCeti.OrientedGaussCode

namespace TauCeti.BasedUnorientedGaussCode
variable {n : ℕ}
/-- **Gauss's Parity Theorem (based unoriented)**: every planar based unoriented Gauss code is
even. -/
theorem IsPlanar.isEven {D : BasedUnorientedGaussCode n} (hD : D.IsPlanar) : D.IsEven :=
  D.inductionOn (fun E hE ↦
    (isEven_forgetOrientation_iff E).mpr ((isPlanar_forgetOrientation_iff E).mp hE).isEven) hD
/-- Every vertex of the chord interlacing graph of a planar based unoriented Gauss code has even
degree. -/
theorem IsPlanar.even_degree {D : BasedUnorientedGaussCode n} (hD : D.IsPlanar) (c : Fin n) :
    Even (D.interlaceGraph.degree c) := (D.isEven_iff_forall_even_degree).mp hD.isEven c
end TauCeti.BasedUnorientedGaussCode

namespace TauCeti.UnorientedGaussCode
variable {n : ℕ}
/-- **Gauss's Parity Theorem (unbased unoriented)**: every planar unbased unoriented Gauss code is
even. -/
theorem IsPlanar.isEven {D : UnorientedGaussCode n} (hD : D.IsPlanar) : D.IsEven :=
  D.inductionOn (fun E hE ↦ (isEven_toUnorientedGaussCode_iff E).mpr
    ((isPlanar_toUnorientedGaussCode_iff E).mp hE).isEven) hD
end TauCeti.UnorientedGaussCode

/-! ### Part 6: Non-Planar Two-Crossing Obstruction & the Gauss–Nagy Non-Sufficiency Theorem -/

namespace TauCeti.BasedOrientedGaussCode
/-- Every vertex of `nonEvenTwoCrossing.interlaceGraph` has odd degree `1`. -/
theorem degree_nonEvenTwoCrossing (c : Fin 2) : nonEvenTwoCrossing.interlaceGraph.degree c = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h0 : nonEvenTwoCrossing.interlaceGraph.neighborFinset 0 = {1} := by
    ext d; fin_cases d <;> simp [interlaces_nonEvenTwoCrossing_zero_one]
  have h1 : nonEvenTwoCrossing.interlaceGraph.neighborFinset 1 = {0} := by
    ext d; fin_cases d <;> simp [interlaces_nonEvenTwoCrossing_zero_one, interlaces_comm]
  fin_cases c <;> simp [h0, h1]
/-- The `2`-crossing code `nonEvenTwoCrossing` (`O₀, O₁, U₀, U₁`) is not planar, obstructed by
Gauss's Parity Theorem. -/
theorem not_isPlanar_nonEvenTwoCrossing : ¬ nonEvenTwoCrossing.IsPlanar :=
  fun h ↦ not_isEven_nonEvenTwoCrossing h.isEven
private def gaussNagyVisit : Fin (2 * 5) → Fin 5 := ![0, 1, 2, 0, 1, 3, 4, 2, 3, 4]
private def gaussNagyPartnerPerm : Perm (Fin (2 * 5)) :=
  ⟨![3, 4, 7, 0, 1, 8, 9, 2, 5, 6], ![3, 4, 7, 0, 1, 8, 9, 2, 5, 6], by decide, by decide⟩
/-- **The `5`-crossing Gauss–Nagy code** with traversal word
`O₀, U₁, O₂, U₀, O₁, U₃, O₄, U₂, O₃, U₄` and all crossing signs `+1`: a canonical alternating
(hence even) Gauss code that is not planar. -/
def gaussNagyFiveCrossing : BasedOrientedGaussCode 5 where
  visit := gaussNagyVisit
  over i := decide (i.val % 2 = 0)
  sign _ := 1
  partner := ⟨gaussNagyPartnerPerm, isPerfectMatching_iff.mpr ⟨by decide, by decide⟩⟩
  visit_eq_iff := by decide
  over_partner := by decide
/-- The `5`-crossing Gauss–Nagy code is canonical (`firstVisit = ![0, 1, 2, 5, 6]`). -/
theorem isCanonical_gaussNagyFiveCrossing : gaussNagyFiveCrossing.IsCanonical := by
  rw [isCanonical_iff_visit_lt_visit_iff]
  change ∀ i j : Fin 10, gaussNagyVisit i < gaussNagyVisit j ↔
    min i (gaussNagyPartnerPerm i) < min j (gaussNagyPartnerPerm j); decide
/-- The `5`-crossing Gauss–Nagy code is alternating. -/
theorem isAlternating_gaussNagyFiveCrossing : gaussNagyFiveCrossing.IsAlternating := by
  rw [isAlternating_def]; intro i
  change decide ((finRotate 10 i).val % 2 = 0) = !decide (i.val % 2 = 0)
  rw [Fin.coe_finRotate_eq_ite]; revert i; decide
/-- The `5`-crossing Gauss–Nagy code is even. -/
theorem isEven_gaussNagyFiveCrossing : gaussNagyFiveCrossing.IsEven :=
  isAlternating_gaussNagyFiveCrossing.isEven
private def gaussNagyFaceStep : Perm (Fin 10 × Bool) :=
  ⟨fun p ↦
      let j := gaussNagyPartnerPerm p.1
      if (if p.1.val % 2 = 0 then p.2 else !p.2) then (⟨(j.val + 1) % 10, by omega⟩, false)
      else (⟨(j.val + 9) % 10, by omega⟩, true),
    fun q ↦
      let j : Fin 10 := if q.2 then ⟨(q.1.val + 1) % 10, by omega⟩
        else ⟨(q.1.val + 9) % 10, by omega⟩
      let i := gaussNagyPartnerPerm j
      (i, if i.val % 2 = 0 then !q.2 else q.2),
    by decide, by decide⟩
private def gaussNagyRep : Fin 5 → Fin 10 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true), (6, false)]
private def gaussNagyLab (p : Fin 10 × Bool) : Fin 5 :=
  if p.1.val % 2 = 1 then (if p.2 then 3 else 2)
  else if p = (0, true) ∨ p = (4, false) then 1
  else if p = (6, false) ∨ p = (8, true) then 4 else 0
private lemma visitFacePerm_gaussNagy_eq :
    gaussNagyFiveCrossing.visitFacePerm = gaussNagyFaceStep := Equiv.ext (by decide)
/-- The planar-diagram conversion of `gaussNagyFiveCrossing` has `5` faces (strictly fewer than
the planar Euler count `5 + 2 = 7`, corresponding to a genus-`1` toroidal embedding). -/
theorem faceCount_gaussNagyFiveCrossing :
    gaussNagyFiveCrossing.toOrientedPDCode.toPDCode.faceCount = 5 := by
  have hreach : ∀ p, ∃ k : Fin 6,
      (gaussNagyFaceStep ^ k.val) (gaussNagyRep (gaussNagyLab p)) = p := by decide
  rw [faceCount_eq_orbitCount_visitFace, visitFacePerm_gaussNagy_eq, orbitCount_def]
  have hequiv : Quotient (SameCycle.setoid gaussNagyFaceStep) ≃ Fin 5 :=
    ⟨Quotient.lift gaussNagyLab fun _ _ h ↦ h.apply_eq_of_apply_eq (by decide),
      fun c ↦ Quotient.mk _ (gaussNagyRep c), fun q ↦ Quotient.inductionOn q fun p ↦ by
        obtain ⟨k, hk⟩ := hreach p
        exact Quotient.sound ⟨k.val, by simpa only [zpow_natCast, Quotient.lift_mk] using hk⟩,
      by decide⟩
  rw [Nat.card_congr hequiv, Nat.card_fin]
/-- **Gauss–Nagy Non-Sufficiency Theorem**: `gaussNagyFiveCrossing` is not planar despite being
canonical, alternating, and even. -/
theorem not_isPlanar_gaussNagyFiveCrossing : ¬ gaussNagyFiveCrossing.IsPlanar := by
  rw [gaussNagyFiveCrossing.isPlanar_iff_faceCount_eq (by decide), faceCount_gaussNagyFiveCrossing]
  decide
/-- Evenness — even strengthened simultaneously by canonicity and the alternating property — does
not imply planar realizability. -/
theorem exists_isCanonical_and_isAlternating_and_isEven_and_not_isPlanar :
    ∃ D : BasedOrientedGaussCode 5, D.IsCanonical ∧ D.IsAlternating ∧ D.IsEven ∧ ¬ D.IsPlanar :=
  ⟨gaussNagyFiveCrossing, isCanonical_gaussNagyFiveCrossing, isAlternating_gaussNagyFiveCrossing,
    isEven_gaussNagyFiveCrossing, not_isPlanar_gaussNagyFiveCrossing⟩
end TauCeti.BasedOrientedGaussCode
