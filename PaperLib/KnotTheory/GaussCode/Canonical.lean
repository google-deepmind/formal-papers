module

public import TauCeti.KnotTheory.GaussCode.Grid
public import TauCeti.KnotTheory.GaussCode.Polygon.Basic
public import TauCeti.KnotTheory.GaussCode.Unbased

/-!
# Dihedral Quotients, Canonical Normalization, Enumeration, and Connected Sums of Gauss Codes

This module extends `TauCeti.KnotTheory.GaussCode` with the dihedral quotient square, canonical
first-visit normalization, exact enumeration, global strand switching, and connected sums:

1. **Global strand switching and the dihedral quotient square**: `BasedOrientedGaussCode.switchAll`,
   `BasedOrientedGaussCode.dihedralSetoid`, `TauCeti.UnorientedGaussCode`, surjective projections
   (`toUnorientedGaussCode`, `OrientedGaussCode.forgetOrientation`,
   `BasedUnorientedGaussCode.forgetBasepoint`), and descent of `writhe`, `mirror`, `switchAll`, and
   `relabel`.
2. **Visits, canonical normalization, and exact enumeration**: `overVisit`, `underVisit`,
   `firstVisit`, `secondVisit`, decidable `IsCanonical`, `canonicalPerm`, `canonicalize` as a
   complete relabeling invariant (`exists_relabel_eq_iff_canonicalize_eq`), canonicity of
   `ofPerfectMatching`, `GridDiagram.IsKnot.gaussCode`, and `Polygon.gaussCode`, bijections
   `dataEquiv` and `canonicalOrbitEquiv`, and exact counts `(2 * n)! * 2 ^ n` and
   `(2 * n - 1)‼ * 4 ^ n`.
3. **Diagrammatic connected sum**: `visitAppendEquiv`, `BasedOrientedGaussCode.append`, monoid laws
   in `Σ r, BasedOrientedGaussCode r`, `isCanonical_append_iff`, and `canonicalize_append`.

## Main declarations

* **Dihedral quotients & strand switching**: `BasedOrientedGaussCode.switchAll`,
  `BasedOrientedGaussCode.dihedralSetoid`, `UnorientedGaussCode`,
  `BasedOrientedGaussCode.toUnorientedGaussCode`, `OrientedGaussCode.forgetOrientation`,
  `BasedUnorientedGaussCode.forgetBasepoint`, `UnorientedGaussCode.lift`,
  `UnorientedGaussCode.writhe`, `UnorientedGaussCode.mirror`, `UnorientedGaussCode.switchAll`,
  `UnorientedGaussCode.relabel`.
* **Canonical normalization & enumeration**: `BasedOrientedGaussCode.overVisit`,
  `BasedOrientedGaussCode.underVisit`, `BasedOrientedGaussCode.firstVisit`,
  `BasedOrientedGaussCode.secondVisit`, `BasedOrientedGaussCode.IsCanonical`,
  `BasedOrientedGaussCode.canonicalPerm`, `BasedOrientedGaussCode.canonicalize`,
  `BasedOrientedGaussCode.exists_relabel_eq_iff_canonicalize_eq`,
  `BasedOrientedGaussCode.isCanonical_ofPerfectMatching`,
  `GridDiagram.IsKnot.isCanonical_gaussCode`, `Polygon.isCanonical_gaussCode`,
  `BasedOrientedGaussCode.dataEquiv`, `BasedOrientedGaussCode.canonicalOrbitEquiv`,
  `BasedOrientedGaussCode.card_basedOrientedGaussCode`, `BasedOrientedGaussCode.card_isCanonical`.
* **Connected sum**: `BasedOrientedGaussCode.visitAppendEquiv`, `BasedOrientedGaussCode.append`,
  `BasedOrientedGaussCode.sigma_empty_append`, `BasedOrientedGaussCode.sigma_append_empty`,
  `BasedOrientedGaussCode.sigma_append_assoc`, `BasedOrientedGaussCode.isCanonical_append_iff`,
  `BasedOrientedGaussCode.canonicalize_append`.
-/

public section

open scoped Nat

namespace TauCeti

/-! ### Part 1: Global Strand Switching and the Dihedral Quotient Square -/

namespace BasedOrientedGaussCode

section SwitchAll
variable {n : ℕ} (D : BasedOrientedGaussCode n)
/-- Switch over- and under-strands globally: complement `over` and negate `sign`. -/
def switchAll : BasedOrientedGaussCode n :=
  ⟨D.visit, fun i ↦ !D.over i, fun c ↦ -D.sign c, D.partner, D.visit_eq_iff,
    fun i ↦ by rw [D.over_partner]⟩

/-- Explicit structure expansion of `BasedOrientedGaussCode.switchAll`. -/
theorem switchAll_def :
    D.switchAll = ⟨D.visit, fun i ↦ !D.over i, fun c ↦ -D.sign c, D.partner, D.visit_eq_iff,
      fun i ↦ by rw [D.over_partner]⟩ := by rfl

/-- Global strand switching leaves the crossing-label sequence unchanged. -/
@[simp] theorem visit_switchAll : D.switchAll.visit = D.visit := by rfl

/-- Global strand switching complements the over/under indicator at every visit. -/
@[simp] theorem over_switchAll (i : Fin (2 * n)) : D.switchAll.over i = !D.over i := by rfl

/-- Global strand switching negates the sign of every crossing. -/
@[simp] theorem sign_switchAll (c : Fin n) : D.switchAll.sign c = -D.sign c := by rfl

/-- Global strand switching leaves the visit partner matching unchanged. -/
@[simp] theorem partner_switchAll : D.switchAll.partner = D.partner := by rfl

/-- Global strand switching is an involution. -/
@[simp] theorem switchAll_switchAll : D.switchAll.switchAll = D := by
  apply ext <;> funext i <;> simp

/-- Global strand switching negates the writhe. -/
@[simp] theorem writhe_switchAll : D.switchAll.writhe = -D.writhe := by
  simp only [writhe_def, sign_switchAll, Units.val_neg, Finset.sum_neg_distrib]

/-- Mirroring and global strand switching commute. -/
@[simp] theorem mirror_switchAll : D.switchAll.mirror = D.mirror.switchAll := by
  apply ext <;> funext i <;> simp

/-- Orientation reversal and global strand switching commute. -/
@[simp] theorem reverse_switchAll : D.switchAll.reverse = D.reverse.switchAll := by
  apply ext <;> funext i <;> simp

/-- Crossing relabeling and global strand switching commute. -/
@[simp] theorem relabel_switchAll (e : Fin n ≃ Fin n) :
    D.switchAll.relabel e = (D.relabel e).switchAll := by apply ext <;> funext i <;> simp

/-- Forward basepoint rotation and global strand switching commute. -/
@[simp] theorem switchAll_rotateBasepoint :
    (rotateBasepoint n D).switchAll = rotateBasepoint n D.switchAll := by
  apply ext <;> funext i <;> simp

/-- Orientation reversal conjugates integer basepoint rotations to opposite powers. -/
@[simp] theorem reverse_rotateBasepoint_zpow (k : ℤ) :
    ((rotateBasepoint n ^ k) D).reverse = (rotateBasepoint n ^ (-k)) D.reverse := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hexp : -(1 + (m : ℤ)) = -1 + -(m : ℤ) := by omega
    rw [add_comm (m : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, reverse_rotateBasepoint, ih, hexp,
      zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  | pred m ih =>
    have hsub : -(m : ℤ) - 1 = -1 + -(m : ℤ) := by omega
    have hexp : -(-1 + -(m : ℤ)) = 1 + (m : ℤ) := by omega
    rw [hsub, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      reverse_rotateBasepoint_symm, ih, neg_neg, hexp, zpow_one_add, Equiv.Perm.mul_apply]

end SwitchAll

/-- Dihedral setoid on `BasedOrientedGaussCode n` modulo basepoint rotation and reversal. -/
def dihedralSetoid (n : ℕ) : Setoid (BasedOrientedGaussCode n) where
  r D E := ∃ k : ℤ, (rotateBasepoint n ^ k) D = E ∨ (rotateBasepoint n ^ k) D = E.reverse
  iseqv := by
    refine ⟨fun D ↦ ⟨0, Or.inl (by simp)⟩, ?_, ?_⟩
    · rintro D E ⟨k, hk | hk⟩
      · exact ⟨-k, Or.inl (by rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
          zpow_zero, Equiv.Perm.one_apply])⟩
      · have hrev : (rotateBasepoint n ^ (-k)) D.reverse = E := by simpa using congrArg reverse hk
        exact ⟨k, Or.inr (by rw [← hrev, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
          zpow_zero, Equiv.Perm.one_apply])⟩
    · rintro D E F ⟨k₁, h₁ | h₁⟩ ⟨k₂, h₂ | h₂⟩
      · exact ⟨k₂ + k₁, Or.inl (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, h₂])⟩
      · exact ⟨k₂ + k₁, Or.inr (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, h₂])⟩
      · have hE : (rotateBasepoint n ^ (-k₂)) E.reverse = F.reverse := by
          simpa using congrArg reverse h₂
        exact ⟨-k₂ + k₁, Or.inr (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, hE])⟩
      · have hE : (rotateBasepoint n ^ (-k₂)) E.reverse = F := by simpa using congrArg reverse h₂
        exact ⟨-k₂ + k₁, Or.inl (by rw [zpow_add, Equiv.Perm.mul_apply, h₁, hE])⟩

/-- Two based oriented Gauss codes are related in `dihedralSetoid n` iff they agree up to integer
basepoint rotation and optional orientation reversal. -/
theorem dihedralSetoid_r_iff {n : ℕ} {D E : BasedOrientedGaussCode n} :
    (dihedralSetoid n).r D E ↔
      ∃ k : ℤ, (rotateBasepoint n ^ k) D = E ∨ (rotateBasepoint n ^ k) D = E.reverse := by rfl

end BasedOrientedGaussCode

/-- Unbased unoriented Gauss codes with `n` crossings (the dihedral quotient). -/
def UnorientedGaussCode (n : ℕ) : Type := Quotient (BasedOrientedGaussCode.dihedralSetoid n)

namespace BasedOrientedGaussCode

section QuotientMap
variable {n : ℕ}
/-- Forget both the basepoint and the orientation of a based oriented Gauss code. -/
def toUnorientedGaussCode (D : BasedOrientedGaussCode n) : UnorientedGaussCode n :=
  Quotient.mk (dihedralSetoid n) D

/-- Equality in `UnorientedGaussCode n` holds iff codes agree up to rotation and reversal. -/
theorem toUnorientedGaussCode_eq_iff {D E : BasedOrientedGaussCode n} :
    D.toUnorientedGaussCode = E.toUnorientedGaussCode ↔
      ∃ k : ℤ, (rotateBasepoint n ^ k) D = E ∨ (rotateBasepoint n ^ k) D = E.reverse := Quotient.eq

/-- Forward basepoint rotation preserves the unbased unoriented Gauss code. -/
@[simp] theorem toUnorientedGaussCode_rotateBasepoint (D : BasedOrientedGaussCode n) :
    (rotateBasepoint n D).toUnorientedGaussCode = D.toUnorientedGaussCode :=
  toUnorientedGaussCode_eq_iff.mpr ⟨-1, Or.inl (by simp)⟩

/-- Backward basepoint rotation preserves the unbased unoriented Gauss code. -/
@[simp] theorem toUnorientedGaussCode_rotateBasepoint_symm (D : BasedOrientedGaussCode n) :
    ((rotateBasepoint n).symm D).toUnorientedGaussCode = D.toUnorientedGaussCode :=
  toUnorientedGaussCode_eq_iff.mpr ⟨1, Or.inl (by simp)⟩

/-- Orientation reversal preserves the unbased unoriented Gauss code. -/
@[simp] theorem toUnorientedGaussCode_reverse (D : BasedOrientedGaussCode n) :
    D.reverse.toUnorientedGaussCode = D.toUnorientedGaussCode :=
  toUnorientedGaussCode_eq_iff.mpr ⟨0, Or.inr (by simp)⟩

/-- `BasedOrientedGaussCode.forgetBasepoint` is surjective. -/
theorem forgetBasepoint_surjective : Function.Surjective (forgetBasepoint (n := n)) :=
  fun q ↦ q.inductionOn fun D ↦ ⟨D, rfl⟩

/-- `BasedOrientedGaussCode.forgetOrientation` is surjective. -/
theorem forgetOrientation_surjective : Function.Surjective (forgetOrientation (n := n)) :=
  fun q ↦ q.inductionOn fun D ↦ ⟨D, rfl⟩

/-- `BasedOrientedGaussCode.toUnorientedGaussCode` is surjective. -/
theorem toUnorientedGaussCode_surjective : Function.Surjective (toUnorientedGaussCode (n := n)) :=
  Quotient.mk_surjective

end QuotientMap

end BasedOrientedGaussCode

namespace OrientedGaussCode

variable {n : ℕ} (D : OrientedGaussCode n)
/-- Switch over- and under-strands globally on an unbased oriented Gauss code. -/
def switchAll : OrientedGaussCode n :=
  OrientedGaussCode.lift (fun E ↦ E.switchAll.forgetBasepoint) (fun E ↦ by simp) D

/-- Forget the orientation of an unbased oriented Gauss code. -/
def forgetOrientation : UnorientedGaussCode n :=
  OrientedGaussCode.lift BasedOrientedGaussCode.toUnorientedGaussCode
    BasedOrientedGaussCode.toUnorientedGaussCode_rotateBasepoint D


/-- Global strand switching commutes with `BasedOrientedGaussCode.forgetBasepoint`. -/
@[simp] theorem switchAll_forgetBasepoint (E : BasedOrientedGaussCode n) :
    E.forgetBasepoint.switchAll = E.switchAll.forgetBasepoint :=
  OrientedGaussCode.lift_forgetBasepoint _ _ E

/-- Forgetting the basepoint and then the orientation equals `toUnorientedGaussCode`. -/
@[simp] theorem forgetOrientation_forgetBasepoint (E : BasedOrientedGaussCode n) :
    E.forgetBasepoint.forgetOrientation = E.toUnorientedGaussCode :=
  OrientedGaussCode.lift_forgetBasepoint _ _ E

/-- Global strand switching on an unbased oriented Gauss code is an involution. -/
@[simp] theorem switchAll_switchAll : D.switchAll.switchAll = D := D.inductionOn fun _ ↦ by simp

/-- Global strand switching on an unbased oriented Gauss code negates its writhe. -/
@[simp] theorem writhe_switchAll : D.switchAll.writhe = -D.writhe := D.inductionOn fun _ ↦ by simp

/-- Mirroring and global strand switching commute on an unbased oriented Gauss code. -/
@[simp] theorem mirror_switchAll : D.switchAll.mirror = D.mirror.switchAll :=
  D.inductionOn fun _ ↦ by simp

/-- Orientation reversal and global strand switching commute on an unbased oriented Gauss code. -/
@[simp] theorem reverse_switchAll : D.switchAll.reverse = D.reverse.switchAll :=
  D.inductionOn fun _ ↦ by simp

/-- Crossing relabeling and global strand switching commute on an unbased oriented Gauss code. -/
@[simp] theorem relabel_switchAll (e : Fin n ≃ Fin n) :
    D.switchAll.relabel e = (D.relabel e).switchAll := D.inductionOn fun _ ↦ by simp

/-- Orientation reversal leaves the unbased unoriented quotient of an oriented Gauss code fixed. -/
@[simp] theorem forgetOrientation_reverse : D.reverse.forgetOrientation = D.forgetOrientation :=
  D.inductionOn fun _ ↦ by simp


/-- Two unbased oriented Gauss codes have the same unoriented quotient iff they are equal or
reverses of one another. -/
@[simp] theorem forgetOrientation_eq_iff {D₁ D₂ : OrientedGaussCode n} :
    D₁.forgetOrientation = D₂.forgetOrientation ↔ D₁ = D₂ ∨ D₁ = D₂.reverse := by
  refine D₁.inductionOn fun D₀ ↦ D₂.inductionOn fun E₀ ↦ ?_
  simp only [forgetOrientation_forgetBasepoint, BasedOrientedGaussCode.toUnorientedGaussCode_eq_iff,
    reverse_forgetBasepoint, BasedOrientedGaussCode.forgetBasepoint_eq_iff, exists_or]

/-- `OrientedGaussCode.forgetOrientation` is surjective. -/
theorem forgetOrientation_surjective : Function.Surjective (forgetOrientation (n := n)) := fun q ↦
  let ⟨D, hD⟩ := BasedOrientedGaussCode.toUnorientedGaussCode_surjective q
  ⟨D.forgetBasepoint, hD ▸ forgetOrientation_forgetBasepoint D⟩

end OrientedGaussCode

namespace BasedUnorientedGaussCode

variable {n : ℕ} (D : BasedUnorientedGaussCode n)
/-- Switch over- and under-strands globally on a based unoriented Gauss code. -/
def switchAll : BasedUnorientedGaussCode n :=
  BasedUnorientedGaussCode.lift (fun E ↦ E.switchAll.forgetOrientation)
    (fun E ↦ by rw [← BasedOrientedGaussCode.reverse_switchAll,
      BasedOrientedGaussCode.forgetOrientation_reverse]) D

/-- Forget the basepoint of a based unoriented Gauss code. -/
def forgetBasepoint : UnorientedGaussCode n :=
  BasedUnorientedGaussCode.lift BasedOrientedGaussCode.toUnorientedGaussCode
    BasedOrientedGaussCode.toUnorientedGaussCode_reverse D


/-- Global strand switching commutes with `BasedOrientedGaussCode.forgetOrientation`. -/
@[simp] theorem switchAll_forgetOrientation (E : BasedOrientedGaussCode n) :
    E.forgetOrientation.switchAll = E.switchAll.forgetOrientation :=
  BasedUnorientedGaussCode.lift_forgetOrientation _ _ E

/-- Forgetting the orientation and then the basepoint equals `toUnorientedGaussCode`. -/
@[simp] theorem forgetBasepoint_forgetOrientation (E : BasedOrientedGaussCode n) :
    E.forgetOrientation.forgetBasepoint = E.toUnorientedGaussCode :=
  BasedUnorientedGaussCode.lift_forgetOrientation _ _ E

/-- Global strand switching on a based unoriented Gauss code is an involution. -/
@[simp] theorem switchAll_switchAll : D.switchAll.switchAll = D := D.inductionOn fun _ ↦ by simp

/-- Global strand switching on a based unoriented Gauss code negates its writhe. -/
@[simp] theorem writhe_switchAll : D.switchAll.writhe = -D.writhe := D.inductionOn fun _ ↦ by simp

/-- Mirroring and global strand switching commute on a based unoriented Gauss code. -/
@[simp] theorem mirror_switchAll : D.switchAll.mirror = D.mirror.switchAll :=
  D.inductionOn fun _ ↦ by simp

/-- Crossing relabeling and global strand switching commute on a based unoriented Gauss code. -/
@[simp] theorem relabel_switchAll (e : Fin n ≃ Fin n) :
    D.switchAll.relabel e = (D.relabel e).switchAll := D.inductionOn fun _ ↦ by simp


/-- `BasedUnorientedGaussCode.forgetBasepoint` is surjective. -/
theorem forgetBasepoint_surjective : Function.Surjective (forgetBasepoint (n := n)) := fun q ↦
  let ⟨D, hD⟩ := BasedOrientedGaussCode.toUnorientedGaussCode_surjective q
  ⟨D.forgetOrientation, hD ▸ forgetBasepoint_forgetOrientation D⟩

end BasedUnorientedGaussCode

namespace UnorientedGaussCode

variable {n : ℕ}
/-- Universal descent of rotation- and reversal-invariant maps to `UnorientedGaussCode n`. -/
protected def lift {α : Sort*} (f : BasedOrientedGaussCode n → α)
    (hrot : ∀ D, f (BasedOrientedGaussCode.rotateBasepoint n D) = f D)
    (hrev : ∀ D, f D.reverse = f D) : UnorientedGaussCode n → α :=
  Quotient.lift f fun _ E hDE ↦ by
    rcases hDE with ⟨k, hk | hk⟩
    · exact Equiv.Perm.SameCycle.apply_eq_of_apply_eq ⟨k, hk⟩ hrot
    · exact (Equiv.Perm.SameCycle.apply_eq_of_apply_eq ⟨k, hk⟩ hrot).trans (hrev E)

/-- Evaluation of `UnorientedGaussCode.lift` on a quotient class `D.toUnorientedGaussCode`. -/
@[simp] protected theorem lift_toUnorientedGaussCode {α : Sort*} (f : BasedOrientedGaussCode n → α)
    (hrot : ∀ D, f (BasedOrientedGaussCode.rotateBasepoint n D) = f D)
    (hrev : ∀ D, f D.reverse = f D) (D : BasedOrientedGaussCode n) :
    UnorientedGaussCode.lift f hrot hrev D.toUnorientedGaussCode = f D := by rfl

/-- Induction principle for `UnorientedGaussCode` via based oriented representatives. -/
@[elab_as_elim]
protected theorem inductionOn {motive : UnorientedGaussCode n → Prop} (D : UnorientedGaussCode n)
    (h : ∀ E : BasedOrientedGaussCode n, motive E.toUnorientedGaussCode) : motive D :=
  Quotient.inductionOn D h
variable (D : UnorientedGaussCode n)
/-- The writhe of an unbased unoriented Gauss code. -/
def writhe : ℤ := UnorientedGaussCode.lift BasedOrientedGaussCode.writhe
  BasedOrientedGaussCode.writhe_rotateBasepoint BasedOrientedGaussCode.writhe_reverse D

/-- Mirror an unbased unoriented Gauss code. -/
def mirror : UnorientedGaussCode n :=
  UnorientedGaussCode.lift (fun E ↦ E.mirror.toUnorientedGaussCode) (fun E ↦ by simp)
    (fun E ↦ by rw [BasedOrientedGaussCode.mirror_reverse,
      BasedOrientedGaussCode.toUnorientedGaussCode_reverse]) D

/-- Switch over- and under-strands globally on an unbased unoriented Gauss code. -/
def switchAll : UnorientedGaussCode n :=
  UnorientedGaussCode.lift (fun E ↦ E.switchAll.toUnorientedGaussCode) (fun E ↦ by simp)
    (fun E ↦ by rw [← BasedOrientedGaussCode.reverse_switchAll,
      BasedOrientedGaussCode.toUnorientedGaussCode_reverse]) D

/-- Relabel the crossings of an unbased unoriented Gauss code. -/
def relabel (e : Fin n ≃ Fin n) : UnorientedGaussCode n :=
  UnorientedGaussCode.lift (fun E ↦ (E.relabel e).toUnorientedGaussCode) (fun E ↦ by simp)
    (fun E ↦ by rw [← BasedOrientedGaussCode.reverse_relabel,
      BasedOrientedGaussCode.toUnorientedGaussCode_reverse]) D


/-- Writhe of `E.toUnorientedGaussCode` agrees with `E.writhe`. -/
@[simp] theorem writhe_toUnorientedGaussCode (E : BasedOrientedGaussCode n) :
    E.toUnorientedGaussCode.writhe = E.writhe := by rfl

/-- Forgetting the orientation of an unbased oriented Gauss code preserves its writhe. -/
@[simp] theorem writhe_forgetOrientation (E : OrientedGaussCode n) :
    E.forgetOrientation.writhe = E.writhe := E.inductionOn fun _ ↦ by simp

/-- Forgetting the basepoint of a based unoriented Gauss code preserves its writhe. -/
@[simp] theorem writhe_forgetBasepoint (E : BasedUnorientedGaussCode n) :
    E.forgetBasepoint.writhe = E.writhe := E.inductionOn fun _ ↦ by simp

/-- Mirroring commutes with `BasedOrientedGaussCode.toUnorientedGaussCode`. -/
@[simp] theorem mirror_toUnorientedGaussCode (E : BasedOrientedGaussCode n) :
    E.toUnorientedGaussCode.mirror = E.mirror.toUnorientedGaussCode := by rfl

/-- Global strand switching commutes with `BasedOrientedGaussCode.toUnorientedGaussCode`. -/
@[simp] theorem switchAll_toUnorientedGaussCode (E : BasedOrientedGaussCode n) :
    E.toUnorientedGaussCode.switchAll = E.switchAll.toUnorientedGaussCode := by rfl

/-- Crossing relabeling commutes with `BasedOrientedGaussCode.toUnorientedGaussCode`. -/
@[simp] theorem relabel_toUnorientedGaussCode (E : BasedOrientedGaussCode n) (e : Fin n ≃ Fin n) :
    E.toUnorientedGaussCode.relabel e = (E.relabel e).toUnorientedGaussCode := by rfl

/-- Mirroring an unbased unoriented Gauss code is an involution. -/
@[simp] theorem mirror_mirror : D.mirror.mirror = D := D.inductionOn fun _ ↦ by simp

/-- Mirroring an unbased unoriented Gauss code negates its writhe. -/
@[simp] theorem writhe_mirror : D.mirror.writhe = -D.writhe := D.inductionOn fun _ ↦ by simp

/-- Global strand switching on an unbased unoriented Gauss code is an involution. -/
@[simp] theorem switchAll_switchAll : D.switchAll.switchAll = D := D.inductionOn fun _ ↦ by simp

/-- Global strand switching on an unbased unoriented Gauss code negates its writhe. -/
@[simp] theorem writhe_switchAll : D.switchAll.writhe = -D.writhe := D.inductionOn fun _ ↦ by simp

/-- Mirroring and global strand switching commute on an unbased unoriented Gauss code. -/
@[simp] theorem mirror_switchAll : D.switchAll.mirror = D.mirror.switchAll :=
  D.inductionOn fun _ ↦ by simp

/-- Relabeling an unbased unoriented Gauss code by the identity permutation leaves it unchanged. -/
@[simp] theorem relabel_refl : D.relabel (Equiv.refl (Fin n)) = D := D.inductionOn fun _ ↦ by simp

/-- Successive crossing relabelings on an unbased unoriented Gauss code compose. -/
@[simp] theorem relabel_relabel (e f : Fin n ≃ Fin n) : (D.relabel e).relabel f =
    D.relabel (e.trans f) := D.inductionOn fun _ ↦ by simp

/-- Crossing relabeling on an unbased unoriented Gauss code preserves its writhe. -/
@[simp] theorem writhe_relabel (e : Fin n ≃ Fin n) : (D.relabel e).writhe = D.writhe :=
  D.inductionOn fun _ ↦ by simp

/-- Mirroring and crossing relabeling commute on an unbased unoriented Gauss code. -/
@[simp] theorem mirror_relabel (e : Fin n ≃ Fin n) : (D.relabel e).mirror = D.mirror.relabel e :=
  D.inductionOn fun _ ↦ by simp

/-- Crossing relabeling and global strand switching commute on an unbased unoriented Gauss code. -/
@[simp] theorem relabel_switchAll (e : Fin n ≃ Fin n) :
    D.switchAll.relabel e = (D.relabel e).switchAll := D.inductionOn fun _ ↦ by simp


end UnorientedGaussCode

/-! ### Part 2: Over/Under Visits, First/Second Visits, Canonical Normalization, and Enumeration -/

namespace BasedOrientedGaussCode

/-- **Commutative dihedral quotient square**: both factorizations to `UnorientedGaussCode` agree. -/
theorem forgetOrientation_forgetBasepoint_eq {n : ℕ} (D : BasedOrientedGaussCode n) :
    D.forgetBasepoint.forgetOrientation = D.forgetOrientation.forgetBasepoint := by simp
section OverUnderVisits
variable {n : ℕ} (D : BasedOrientedGaussCode n)
/-- The unique visit index at which crossing `c` is traversed along the over-strand. -/
noncomputable def overVisit (c : Fin n) : Fin (2 * n) := D.visitDataEquiv.symm (c, true)

/-- Definitional formula for `BasedOrientedGaussCode.overVisit`. -/
theorem overVisit_def (c : Fin n) : D.overVisit c = D.visitDataEquiv.symm (c, true) := by rfl

/-- The unique visit index at which crossing `c` is traversed along the under-strand. -/
noncomputable def underVisit (c : Fin n) : Fin (2 * n) := D.visitDataEquiv.symm (c, false)

/-- Definitional formula for `BasedOrientedGaussCode.underVisit`. -/
theorem underVisit_def (c : Fin n) : D.underVisit c = D.visitDataEquiv.symm (c, false) := by rfl

private theorem visitData_overVisit (c : Fin n) :
    (D.visit (D.overVisit c), D.over (D.overVisit c)) = (c, true) := by
  rw [← D.visitDataEquiv_apply, overVisit_def, D.visitDataEquiv.apply_symm_apply]

private theorem visitData_underVisit (c : Fin n) :
    (D.visit (D.underVisit c), D.over (D.underVisit c)) = (c, false) := by
  rw [← D.visitDataEquiv_apply, underVisit_def, D.visitDataEquiv.apply_symm_apply]

/-- The over-visit of crossing `c` carries crossing label `c`. -/
@[simp] theorem visit_overVisit (c : Fin n) : D.visit (D.overVisit c) = c :=
  congrArg Prod.fst (D.visitData_overVisit c)

/-- The over-visit of crossing `c` has over/under indicator `true`. -/
@[simp] theorem over_overVisit (c : Fin n) : D.over (D.overVisit c) = true :=
  congrArg Prod.snd (D.visitData_overVisit c)

/-- The under-visit of crossing `c` carries crossing label `c`. -/
@[simp] theorem visit_underVisit (c : Fin n) : D.visit (D.underVisit c) = c :=
  congrArg Prod.fst (D.visitData_underVisit c)

/-- The under-visit of crossing `c` has over/under indicator `false`. -/
@[simp] theorem over_underVisit (c : Fin n) : D.over (D.underVisit c) = false :=
  congrArg Prod.snd (D.visitData_underVisit c)

end OverUnderVisits

/-- Characterization of `i = D.overVisit c` by crossing label `c` and over-strand status `true`. -/
theorem eq_overVisit_iff {n : ℕ} {D : BasedOrientedGaussCode n} {i : Fin (2 * n)} {c : Fin n} :
    i = D.overVisit c ↔ D.visit i = c ∧ D.over i = true := by
  rw [overVisit_def, Equiv.eq_symm_apply, D.visitDataEquiv_apply, Prod.mk.injEq]

/-- Characterization of `i = D.underVisit c` by crossing label `c` and over-strand status
`false`. -/
theorem eq_underVisit_iff {n : ℕ} {D : BasedOrientedGaussCode n} {i : Fin (2 * n)} {c : Fin n} :
    i = D.underVisit c ↔ D.visit i = c ∧ D.over i = false := by
  rw [underVisit_def, Equiv.eq_symm_apply, D.visitDataEquiv_apply, Prod.mk.injEq]
section VisitsAndCanonicity
variable {n : ℕ} (D : BasedOrientedGaussCode n)
/-- The partner of the over-visit of crossing `c` is its under-visit. -/
@[simp] theorem partner_overVisit (c : Fin n) : D.partner.val (D.overVisit c) = D.underVisit c :=
  eq_underVisit_iff.mpr ⟨by simp, by simp⟩

/-- The partner of the under-visit of crossing `c` is its over-visit. -/
@[simp] theorem partner_underVisit (c : Fin n) : D.partner.val (D.underVisit c) = D.overVisit c :=
  eq_overVisit_iff.mpr ⟨by simp, by simp⟩

/-- For every crossing `c`, its over-visit and under-visit are distinct visit indices. -/
@[simp] theorem overVisit_ne_underVisit (c : Fin n) : D.overVisit c ≠ D.underVisit c :=
  fun h ↦ by have := congrArg D.over h; simp at this

/-- Mirroring leaves the over-visit of every crossing unchanged. -/
@[simp] theorem overVisit_mirror (c : Fin n) : D.mirror.overVisit c = D.overVisit c :=
  (eq_overVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Mirroring leaves the under-visit of every crossing unchanged. -/
@[simp] theorem underVisit_mirror (c : Fin n) : D.mirror.underVisit c = D.underVisit c :=
  (eq_underVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Global strand switching turns the over-visit of crossing `c` into its former under-visit. -/
@[simp] theorem overVisit_switchAll (c : Fin n) : D.switchAll.overVisit c = D.underVisit c :=
  (eq_overVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Global strand switching turns the under-visit of crossing `c` into its former over-visit. -/
@[simp] theorem underVisit_switchAll (c : Fin n) : D.switchAll.underVisit c = D.overVisit c :=
  (eq_underVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Orientation reversal reverses the index of the over-visit of every crossing. -/
@[simp] theorem overVisit_reverse (c : Fin n) : D.reverse.overVisit c = Fin.rev (D.overVisit c) :=
  (eq_overVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Orientation reversal reverses the index of the under-visit of every crossing. -/
@[simp] theorem underVisit_reverse (c : Fin n) :
    D.reverse.underVisit c = Fin.rev (D.underVisit c) :=
  (eq_underVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Crossing relabeling by `e` reindexes `overVisit` by `e.symm`. -/
@[simp] theorem overVisit_relabel (e : Fin n ≃ Fin n) (c : Fin n) :
    (D.relabel e).overVisit c = D.overVisit (e.symm c) :=
  (eq_overVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Crossing relabeling by `e` reindexes `underVisit` by `e.symm`. -/
@[simp] theorem underVisit_relabel (e : Fin n ≃ Fin n) (c : Fin n) :
    (D.relabel e).underVisit c = D.underVisit (e.symm c) :=
  (eq_underVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- The earlier of the two visits to crossing `c` along the traversal. -/
noncomputable def firstVisit (c : Fin n) : Fin (2 * n) := min (D.overVisit c) (D.underVisit c)

/-- Definitional formula for `BasedOrientedGaussCode.firstVisit`. -/
theorem firstVisit_def (c : Fin n) : D.firstVisit c = min (D.overVisit c) (D.underVisit c) := by rfl

/-- The later of the two visits to crossing `c` along the traversal. -/
noncomputable def secondVisit (c : Fin n) : Fin (2 * n) := max (D.overVisit c) (D.underVisit c)

/-- Definitional formula for `BasedOrientedGaussCode.secondVisit`. -/
theorem secondVisit_def (c : Fin n) :
    D.secondVisit c = max (D.overVisit c) (D.underVisit c) := by rfl

/-- For every crossing `c`, its first visit strictly precedes its second visit. -/
theorem firstVisit_lt_secondVisit (c : Fin n) : D.firstVisit c < D.secondVisit c :=
  min_lt_max.mpr (D.overVisit_ne_underVisit c)

/-- The first visit of crossing `c` carries crossing label `c`. -/
@[simp] theorem visit_firstVisit (c : Fin n) : D.visit (D.firstVisit c) = c := by
  rcases min_choice (D.overVisit c) (D.underVisit c) with h | h <;> simp [firstVisit_def, h]

/-- The second visit of crossing `c` carries crossing label `c`. -/
@[simp] theorem visit_secondVisit (c : Fin n) : D.visit (D.secondVisit c) = c := by
  rcases max_choice (D.overVisit c) (D.underVisit c) with h | h <;> simp [secondVisit_def, h]

/-- The partner of `D.firstVisit c` is `D.secondVisit c`. -/
@[simp] theorem partner_firstVisit (c : Fin n) : D.partner.val (D.firstVisit c) = D.secondVisit c :=
  by
  rw [firstVisit_def, secondVisit_def]
  rcases le_total (D.overVisit c) (D.underVisit c) with h | h
  · rw [min_eq_left h, max_eq_right h, partner_overVisit]
  · rw [min_eq_right h, max_eq_left h, partner_underVisit]

/-- The partner of `D.secondVisit c` is `D.firstVisit c`. -/
@[simp] theorem partner_secondVisit (c : Fin n) :
    D.partner.val (D.secondVisit c) = D.firstVisit c := by
  rw [← D.partner_firstVisit, D.partner.apply_apply]

/-- A visit `i` has crossing label `c` iff `i = D.firstVisit c` or `i = D.secondVisit c`. -/
theorem visit_eq_iff_eq_firstVisit_or_secondVisit (i : Fin (2 * n)) (c : Fin n) :
    D.visit i = c ↔ i = D.firstVisit c ∨ i = D.secondVisit c := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hfib := (D.visit_eq_iff (D.firstVisit c) i).mp (by rw [D.visit_firstVisit, h])
  rwa [D.partner_firstVisit] at hfib

/-- `min i (D.partner.val i)` equals the first visit of `D.visit i`. -/
theorem min_visit_partner_eq_firstVisit (i : Fin (2 * n)) :
    min i (D.partner.val i) = D.firstVisit (D.visit i) := by
  rcases (D.visit_eq_iff_eq_firstVisit_or_secondVisit i (D.visit i)).mp rfl with h | h
  · conv_lhs => rw [h]; rw [D.partner_firstVisit, min_eq_left (D.firstVisit_lt_secondVisit _).le]
  · conv_lhs => rw [h]; rw [D.partner_secondVisit, min_eq_right (D.firstVisit_lt_secondVisit _).le]

/-- `max i (D.partner.val i)` equals the second visit of `D.visit i`. -/
theorem max_visit_partner_eq_secondVisit (i : Fin (2 * n)) :
    max i (D.partner.val i) = D.secondVisit (D.visit i) := by
  rcases (D.visit_eq_iff_eq_firstVisit_or_secondVisit i (D.visit i)).mp rfl with h | h
  · conv_lhs => rw [h]; rw [D.partner_firstVisit, max_eq_right (D.firstVisit_lt_secondVisit _).le]
  · conv_lhs => rw [h]; rw [D.partner_secondVisit, max_eq_left (D.firstVisit_lt_secondVisit _).le]

/-- `firstVisit` is injective. -/
theorem firstVisit_injective : Function.Injective D.firstVisit :=
  fun _ _ h ↦ by simpa using congrArg D.visit h

/-- `secondVisit` is injective. -/
theorem secondVisit_injective : Function.Injective D.secondVisit :=
  fun _ _ h ↦ by simpa using congrArg D.visit h

/-- Mirroring leaves the first visit of every crossing unchanged. -/
@[simp] theorem firstVisit_mirror (c : Fin n) : D.mirror.firstVisit c = D.firstVisit c := by
  simp [firstVisit_def]

/-- Global strand switching leaves the first visit of every crossing unchanged. -/
@[simp] theorem firstVisit_switchAll (c : Fin n) : D.switchAll.firstVisit c = D.firstVisit c := by
  simp [firstVisit_def, min_comm]

/-- Crossing relabeling by `e` reindexes `firstVisit` by `e.symm`. -/
@[simp] theorem firstVisit_relabel (e : Fin n ≃ Fin n) (c : Fin n) :
    (D.relabel e).firstVisit c = D.firstVisit (e.symm c) := by simp [firstVisit_def]

/-- Crossing relabeling by `e` reindexes `secondVisit` by `e.symm`. -/
@[simp] theorem secondVisit_relabel (e : Fin n ≃ Fin n) (c : Fin n) :
    (D.relabel e).secondVisit c = D.secondVisit (e.symm c) := by simp [secondVisit_def]

/-- `D` is **canonical** when `D.firstVisit` is strictly increasing on `Fin n`. -/
def IsCanonical : Prop := StrictMono D.firstVisit

/-- Characterization of `BasedOrientedGaussCode.IsCanonical` as strict monotonicity of
`firstVisit`. -/
theorem isCanonical_iff : D.IsCanonical ↔ StrictMono D.firstVisit := Iff.rfl

/-- `D` is canonical iff crossing labels compare on visits exactly as earlier partner endpoints. -/
theorem isCanonical_iff_visit_lt_visit_iff : D.IsCanonical ↔ ∀ i j : Fin (2 * n),
    D.visit i < D.visit j ↔ min i (D.partner.val i) < min j (D.partner.val j) := by
  rw [isCanonical_iff]
  refine ⟨fun h i j ↦ ?_, fun h c d hcd ↦ ?_⟩
  · rw [D.min_visit_partner_eq_firstVisit i, D.min_visit_partner_eq_firstVisit j, h.lt_iff_lt]
  · have hmin := (h (D.firstVisit c) (D.firstVisit d)).mp (by simpa using hcd)
    rwa [D.min_visit_partner_eq_firstVisit, D.min_visit_partner_eq_firstVisit,
      D.visit_firstVisit, D.visit_firstVisit] at hmin

/-- Mirroring preserves canonicity of a based oriented Gauss code. -/
@[simp] theorem isCanonical_mirror_iff : D.mirror.IsCanonical ↔ D.IsCanonical := by
  simp [isCanonical_iff, StrictMono]

/-- Global strand switching preserves canonicity of a based oriented Gauss code. -/
@[simp] theorem isCanonical_switchAll_iff : D.switchAll.IsCanonical ↔ D.IsCanonical := by
  simp [isCanonical_iff, StrictMono]

/-- The set of first visits of `D` has cardinality `n`. -/
theorem card_image_firstVisit : (Finset.univ.image D.firstVisit).card = n := by
  rw [Finset.card_image_of_injective Finset.univ D.firstVisit_injective, Finset.card_fin]

/-- Canonical relabeling permutation `σ_D ∈ Perm (Fin n)` sorting crossings by `D.firstVisit`. -/
noncomputable def canonicalPerm : Equiv.Perm (Fin n) :=
  (Equiv.ofBijective
    (fun c ↦ (⟨D.firstVisit c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩ :
      Finset.univ.image D.firstVisit))
    ⟨fun _ _ h ↦ D.firstVisit_injective (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨c, rfl⟩⟩).trans
    ((Finset.univ.image D.firstVisit).orderIsoOfFin D.card_image_firstVisit).symm.toEquiv

/-- Definitional formula for `BasedOrientedGaussCode.canonicalPerm`. -/
theorem canonicalPerm_def (c : Fin n) : D.canonicalPerm c =
    ((Finset.univ.image D.firstVisit).orderIsoOfFin D.card_image_firstVisit).symm
      ⟨D.firstVisit c, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩ := by rfl

/-- `D.canonicalPerm` orders crossings identically to `D.firstVisit`. -/
@[simp] theorem canonicalPerm_lt_iff (c d : Fin n) :
    D.canonicalPerm c < D.canonicalPerm d ↔ D.firstVisit c < D.firstVisit d := by
  rw [canonicalPerm_def, canonicalPerm_def, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

/-- Canonicalization `D.relabel D.canonicalPerm` numbering crossings by first-visit order. -/
noncomputable def canonicalize : BasedOrientedGaussCode n := D.relabel D.canonicalPerm

/-- Definitional formula for `BasedOrientedGaussCode.canonicalize`. -/
theorem canonicalize_def : D.canonicalize = D.relabel D.canonicalPerm := by rfl

/-- For every based oriented Gauss code `D`, `D.canonicalize` is canonical. -/
@[simp] theorem isCanonical_canonicalize : D.canonicalize.IsCanonical := fun c d hcd ↦ by
  rwa [canonicalize_def, firstVisit_relabel, firstVisit_relabel, ← D.canonicalPerm_lt_iff,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem perm_eq_refl_of_strictMono {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : StrictMono σ) :
    σ = Equiv.refl (Fin m) :=
  Equiv.ext (congrFun ((hσ.range_inj_of_wellFoundedLT strictMono_id).mp (by simp)))

/-- `D.canonicalPerm = Equiv.refl (Fin n)` iff `D` is canonical. -/
theorem canonicalPerm_eq_refl_iff : D.canonicalPerm = Equiv.refl (Fin n) ↔ D.IsCanonical := by
  refine ⟨fun h ↦ by
      have hcan := D.isCanonical_canonicalize; rwa [canonicalize_def, h, relabel_refl] at hcan,
    fun h ↦ perm_eq_refl_of_strictMono fun c d hcd ↦ (D.canonicalPerm_lt_iff c d).mpr (h hcd)⟩

/-- The crossing-relabeling action of `Perm (Fin n)` on `BasedOrientedGaussCode n` is free. -/
theorem relabel_injective_right : Function.Injective D.relabel := fun e f h ↦ Equiv.ext fun c ↦ by
  obtain ⟨i, rfl⟩ := D.visit_surjective c; simpa using congrArg (fun C ↦ C.visit i) h

/-- Relabeling `D` by `e` fixes `D` iff `e` is the identity permutation. -/
@[simp] theorem relabel_eq_self_iff (e : Equiv.Perm (Fin n)) :
    D.relabel e = D ↔ e = Equiv.refl (Fin n) :=
  ⟨fun h ↦ D.relabel_injective_right (by simpa using h), fun h ↦ by simp [h]⟩

/-- Canonicalization fixes `D` iff `D` is canonical. -/
theorem canonicalize_eq_self_iff : D.canonicalize = D ↔ D.IsCanonical := by
  rw [canonicalize_def, relabel_eq_self_iff, canonicalPerm_eq_refl_iff]

/-- Relabeling `D` by `e` precomposes `canonicalPerm` by `e.symm`. -/
@[simp] theorem canonicalPerm_relabel (e : Equiv.Perm (Fin n)) :
    (D.relabel e).canonicalPerm = e.symm.trans D.canonicalPerm := by
  have hmono : StrictMono ((e.symm.trans D.canonicalPerm).symm.trans (D.relabel e).canonicalPerm) :=
    fun c d hcd ↦ by
      simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, canonicalPerm_lt_iff,
        firstVisit_relabel, Equiv.symm_apply_apply]
      rwa [← D.canonicalPerm_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hid := perm_eq_refl_of_strictMono hmono
  exact Equiv.ext fun c ↦ by
    simpa using congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (D.canonicalPerm (e.symm c))) hid

/-- Canonicalization is invariant under arbitrary crossing relabelings. -/
@[simp] theorem canonicalize_relabel (e : Equiv.Perm (Fin n)) :
    (D.relabel e).canonicalize = D.canonicalize := by
  rw [canonicalize_def, canonicalize_def, canonicalPerm_relabel, relabel_relabel,
    ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

/-- Canonicalization preserves the writhe of a based oriented Gauss code. -/
@[simp] theorem writhe_canonicalize : D.canonicalize.writhe = D.writhe := by
  rw [canonicalize_def, writhe_relabel]

end VisitsAndCanonicity

/-- If `D` is canonical, then `D.canonicalize = D`. -/
theorem IsCanonical.canonicalize_eq_self {n : ℕ} {D : BasedOrientedGaussCode n}
    (h : D.IsCanonical) : D.canonicalize = D := D.canonicalize_eq_self_iff.mpr h

/-- Canonicalization is idempotent. -/
@[simp] theorem canonicalize_canonicalize {n : ℕ} (D : BasedOrientedGaussCode n) :
    D.canonicalize.canonicalize = D.canonicalize := D.isCanonical_canonicalize.canonicalize_eq_self

/-- **Complete crossing-relabeling invariant**: `D` and `E` are relabelings iff their
canonicalizations agree. -/
theorem exists_relabel_eq_iff_canonicalize_eq {n : ℕ} {D E : BasedOrientedGaussCode n} :
    (∃ e : Equiv.Perm (Fin n), D.relabel e = E) ↔ D.canonicalize = E.canonicalize := by
  refine ⟨fun ⟨e, h⟩ ↦ h ▸ (D.canonicalize_relabel e).symm,
    fun h ↦ ⟨D.canonicalPerm.trans E.canonicalPerm.symm, ?_⟩⟩
  rw [← relabel_relabel, ← canonicalize_def, h, canonicalize_def, relabel_relabel,
    Equiv.self_trans_symm, relabel_refl]

/-- Computable decidability of `BasedOrientedGaussCode.IsCanonical` via visit-pair minima. -/
instance instDecidableIsCanonical (n : ℕ) : DecidablePred (IsCanonical (n := n)) := fun D ↦
  decidable_of_iff (∀ i j : Fin (2 * n), D.visit i < D.visit j ↔
    min i (D.partner.val i) < min j (D.partner.val j)) D.isCanonical_iff_visit_lt_visit_iff.symm

/-- The empty `0`-crossing Gauss code is vacuously canonical. -/
@[simp] theorem isCanonical_empty : (empty : BasedOrientedGaussCode 0).IsCanonical :=
  fun c ↦ Fin.elim0 c

/-- The single-crossing positive kink Gauss code is canonical. -/
@[simp] theorem isCanonical_positiveKink : positiveKink.IsCanonical :=
  fun _ _ hcd ↦ absurd hcd (by omega)

/-- Every Gauss code constructed via `ofPerfectMatching` is canonical. -/
theorem isCanonical_ofPerfectMatching {α : Type*} [LinearOrder α] [Fintype α] {m : ℕ}
    (hα : Fintype.card α = 2 * m) (p : PerfectMatching α) (over : α → Bool)
    (hover : ∀ a, over (p.val a) = !over a) (sign : α → ℤˣ) :
    (ofPerfectMatching hα p over hover sign).IsCanonical := by
  rw [isCanonical_iff_visit_lt_visit_iff]; intro i j
  rw [ofPerfectMatching_visit_lt_visit_iff, ← orderIsoFinOfCardEq_ofPerfectMatching_partner,
    ← orderIsoFinOfCardEq_ofPerfectMatching_partner,
    ← (Fintype.orderIsoFinOfCardEq α hα).monotone.map_min,
    ← (Fintype.orderIsoFinOfCardEq α hα).monotone.map_min, OrderIso.lt_iff_lt]

private def prodBoolPartner (n : ℕ) : PerfectMatching (Fin n × Bool) :=
  PerfectMatching.mk ⟨fun v ↦ (v.1, !v.2), fun v ↦ (v.1, !v.2), fun v ↦ by simp, fun v ↦ by simp⟩
    (fun v ↦ by simp) (fun v h ↦ Bool.not_ne_self v.2 (congrArg Prod.snd h))

private theorem prodBoolPartner_apply {n : ℕ} (v : Fin n × Bool) :
    (prodBoolPartner n).val v = (v.1, !v.2) := by simp [prodBoolPartner]

/-- Equivalence `BasedOrientedGaussCode n ≃ (Fin (2 * n) ≃ Fin n × Bool) × (Fin n → ℤˣ)`. -/
noncomputable def dataEquiv (n : ℕ) :
    BasedOrientedGaussCode n ≃ (Fin (2 * n) ≃ Fin n × Bool) × (Fin n → ℤˣ) where
  toFun D := (D.visitDataEquiv, D.sign)
  invFun p :=
    { visit := fun i ↦ (p.1 i).1, over := fun i ↦ (p.1 i).2, sign := p.2
      partner := PerfectMatching.congr p.1.symm (prodBoolPartner n)
      visit_eq_iff := fun i j ↦ by
        rw [PerfectMatching.congr_val_apply, Equiv.symm_symm, prodBoolPartner_apply]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ rfl)
          (fun h ↦ h ▸ by rw [p.1.apply_symm_apply])⟩
        by_cases hb : (p.1 j).2 = (p.1 i).2
        · exact Or.inl (p.1.injective (Prod.ext h.symm hb))
        · exact Or.inr ((Equiv.eq_symm_apply _).mpr (Prod.ext h.symm
            (by cases hbi : (p.1 i).2 <;> cases hbj : (p.1 j).2 <;> simp_all)))
      over_partner := fun i ↦ by
        rw [PerfectMatching.congr_val_apply, Equiv.symm_symm, prodBoolPartner_apply,
          p.1.apply_symm_apply] }
  left_inv D := ext (funext fun i ↦ congrArg Prod.fst (D.visitDataEquiv_apply i))
    (funext fun i ↦ congrArg Prod.snd (D.visitDataEquiv_apply i)) rfl
  right_inv p := Prod.ext (Equiv.ext fun i ↦ by simp [visitDataEquiv_apply]) rfl

/-- Evaluation of `dataEquiv n` on a based oriented Gauss code `D`. -/
@[simp] theorem dataEquiv_apply {n : ℕ} (D : BasedOrientedGaussCode n) :
    dataEquiv n D = (D.visitDataEquiv, D.sign) := by rfl

/-- The crossing-label map of `(dataEquiv n).symm (Φ, ε)` at visit `i` is `(Φ i).1`. -/
@[simp] theorem visit_dataEquiv_symm {n : ℕ} (Φ : Fin (2 * n) ≃ Fin n × Bool) (ε : Fin n → ℤˣ)
    (i : Fin (2 * n)) : ((dataEquiv n).symm (Φ, ε)).visit i = (Φ i).1 := by rfl

/-- The over/under indicator of `(dataEquiv n).symm (Φ, ε)` at visit `i` is `(Φ i).2`. -/
@[simp] theorem over_dataEquiv_symm {n : ℕ} (Φ : Fin (2 * n) ≃ Fin n × Bool) (ε : Fin n → ℤˣ)
    (i : Fin (2 * n)) : ((dataEquiv n).symm (Φ, ε)).over i = (Φ i).2 := by rfl

/-- The crossing-sign map of `(dataEquiv n).symm (Φ, ε)` is `ε`. -/
@[simp] theorem sign_dataEquiv_symm {n : ℕ} (Φ : Fin (2 * n) ≃ Fin n × Bool) (ε : Fin n → ℤˣ) :
    ((dataEquiv n).symm (Φ, ε)).sign = ε := by rfl

/-- Computable decidable equality on `BasedOrientedGaussCode n` via `visit`, `over`, and `sign`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (BasedOrientedGaussCode n) :=
  fun D E ↦ decidable_of_iff (D.visit = E.visit ∧ D.over = E.over ∧ D.sign = E.sign)
    ⟨fun ⟨hv, ho, hs⟩ ↦ ext hv ho hs, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- Canonical `Fintype` instance on `BasedOrientedGaussCode n` transported along `dataEquiv`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (BasedOrientedGaussCode n) :=
  Fintype.ofEquiv _ (dataEquiv n).symm

private def finTwoMulEquivProdBool (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun i := (⟨i.val / 2, by have := i.isLt; omega⟩, decide (i.val % 2 = 0))
  invFun | (c, true) => ⟨2 * c.val, by omega⟩ | (c, false) => ⟨2 * c.val + 1, by omega⟩
  left_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [decide_eq_true h]; ext; dsimp; omega
    · simp only [decide_eq_false h]; ext; dsimp; omega
  right_inv
    | (c, true) => Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; simp)
    | (c, false) => Prod.ext (Fin.ext (by dsimp; omega))
        (by dsimp; simp only [decide_eq_false_iff_not]; omega)

/-- For any positive crossing count `n`, `BasedOrientedGaussCode n` is nontrivial. -/
instance instNontrivial {n : ℕ} [NeZero n] : Nontrivial (BasedOrientedGaussCode n) := by
  let D := (dataEquiv n).symm (finTwoMulEquivProdBool n, fun _ ↦ 1)
  refine ⟨D, D.mirror, fun h ↦ ?_⟩
  have hs := congrArg (fun C ↦ C.sign ⟨0, NeZero.pos n⟩) h; simp [D] at hs

/-- Exact count of `BasedOrientedGaussCode n`: `(2 * n)! * 2 ^ n`. -/
theorem card_basedOrientedGaussCode (n : ℕ) :
    Fintype.card (BasedOrientedGaussCode n) = (2 * n).factorial * 2 ^ n := by
  rw [Fintype.card_congr (dataEquiv n), Fintype.card_prod,
    Fintype.card_equiv (finTwoMulEquivProdBool n), Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_fin, Fintype.card_fin]

/-- Free-orbit equivalence `{D : BasedOrientedGaussCode n // D.IsCanonical} × Perm (Fin n) ≃
BasedOrientedGaussCode n`. -/
noncomputable def canonicalOrbitEquiv (n : ℕ) :
    {D : BasedOrientedGaussCode n // D.IsCanonical} × Equiv.Perm (Fin n) ≃
      BasedOrientedGaussCode n where
  toFun p := p.1.val.relabel p.2
  invFun D := (⟨D.canonicalize, D.isCanonical_canonicalize⟩, D.canonicalPerm.symm)
  left_inv := fun ⟨⟨C, hC⟩, e⟩ ↦ Prod.ext
    (Subtype.ext (by dsimp only; rw [canonicalize_relabel, hC.canonicalize_eq_self]))
    (by dsimp only; rw [canonicalPerm_relabel, C.canonicalPerm_eq_refl_iff.mpr hC,
      Equiv.trans_refl, Equiv.symm_symm])
  right_inv D := by
    dsimp only; rw [canonicalize_def, relabel_relabel, Equiv.self_trans_symm, relabel_refl]

/-- Forward evaluation of `canonicalOrbitEquiv n` relabels `C.1` by `e`. -/
@[simp] theorem canonicalOrbitEquiv_apply {n : ℕ}
    (C : {D : BasedOrientedGaussCode n // D.IsCanonical}) (e : Equiv.Perm (Fin n)) :
    canonicalOrbitEquiv n (C, e) = C.val.relabel e := by rfl

/-- The canonical representative component of `(canonicalOrbitEquiv n).symm D` is
`D.canonicalize`. -/
@[simp] theorem canonicalOrbitEquiv_symm_fst_coe {n : ℕ} (D : BasedOrientedGaussCode n) :
    (((canonicalOrbitEquiv n).symm D).1 : BasedOrientedGaussCode n) = D.canonicalize := by rfl

/-- The permutation component of `(canonicalOrbitEquiv n).symm D` is `D.canonicalPerm.symm`. -/
@[simp] theorem canonicalOrbitEquiv_symm_snd {n : ℕ} (D : BasedOrientedGaussCode n) :
    ((canonicalOrbitEquiv n).symm D).2 = D.canonicalPerm.symm := by rfl

private theorem factorial_two_mul_mul_two_pow (n : ℕ) :
    (2 * n).factorial * 2 ^ n = (2 * n - 1)‼ * 4 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hmul : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hsub, hmul, Nat.factorial_succ, Nat.factorial_succ (2 * m)]
    calc (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) * 2 ^ (m + 1)
        = 2 * (m + 1) * (2 * m + 1) * ((2 * m).factorial * 2 ^ m) * 2 := by rw [pow_succ]; ring
      _ = ((2 * m + 1) * (2 * m - 1)‼) * (4 ^ m * 4) * ((m + 1) * m.factorial) := by rw [ih]; ring
      _ = (2 * m + 1)‼ * 4 ^ (m + 1) * (m + 1).factorial := by
            rw [Nat.doubleFactorial_add_one, ← pow_succ, Nat.factorial_succ]

/-- Exact count of canonical based oriented Gauss codes: `(2 * n - 1)‼ * 4 ^ n`. -/
theorem card_isCanonical (n : ℕ) :
    Fintype.card {D : BasedOrientedGaussCode n // D.IsCanonical} = (2 * n - 1)‼ * 4 ^ n := by
  refine Nat.mul_right_cancel (Nat.factorial_pos n) ?_
  calc Fintype.card {D : BasedOrientedGaussCode n // D.IsCanonical} * n.factorial
      = Fintype.card ({D : BasedOrientedGaussCode n // D.IsCanonical} × Equiv.Perm (Fin n)) := by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    _ = (2 * n).factorial * 2 ^ n :=
          (Fintype.card_congr (canonicalOrbitEquiv n)).trans (card_basedOrientedGaussCode n)
    _ = (2 * n - 1)‼ * 4 ^ n * n.factorial := factorial_two_mul_mul_two_pow n

/-! ### Part 3: Diagrammatic Connected Sum -/

/-- Visit-concatenation equivalence `Fin (2 * n) ⊕ Fin (2 * m) ≃ Fin (2 * (n + m))`. -/
def visitAppendEquiv (n m : ℕ) : Fin (2 * n) ⊕ Fin (2 * m) ≃ Fin (2 * (n + m)) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional formula for `BasedOrientedGaussCode.visitAppendEquiv`. -/
theorem visitAppendEquiv_def (n m : ℕ) :
    visitAppendEquiv n m = finSumFinEquiv.trans (finCongr (by omega)) := by rfl

/-- Left summand index value under `visitAppendEquiv n m`. -/
@[simp] theorem visitAppendEquiv_apply_inl_val (n m : ℕ) (i : Fin (2 * n)) :
    (visitAppendEquiv n m (.inl i)).val = i.val := by simp [visitAppendEquiv_def]

/-- Right summand index value under `visitAppendEquiv n m`. -/
@[simp] theorem visitAppendEquiv_apply_inr_val (n m : ℕ) (j : Fin (2 * m)) :
    (visitAppendEquiv n m (.inr j)).val = 2 * n + j.val := by simp [visitAppendEquiv_def]
section ConnectedSum
variable {n m : ℕ}
/-- `visitAppendEquiv n m` is order-preserving on the left summand. -/
@[simp] theorem visitAppendEquiv_inl_lt_inl_iff {i i' : Fin (2 * n)} :
    visitAppendEquiv n m (.inl i) < visitAppendEquiv n m (.inl i') ↔ i < i' := by
  rw [Fin.lt_def, Fin.lt_def, visitAppendEquiv_apply_inl_val, visitAppendEquiv_apply_inl_val]

/-- `visitAppendEquiv n m` is order-preserving on the right summand. -/
@[simp] theorem visitAppendEquiv_inr_lt_inr_iff {j j' : Fin (2 * m)} :
    visitAppendEquiv n m (.inr j) < visitAppendEquiv n m (.inr j') ↔ j < j' := by
  rw [Fin.lt_def, Fin.lt_def, visitAppendEquiv_apply_inr_val, visitAppendEquiv_apply_inr_val]; omega

/-- Every left-summand index precedes every right-summand index under `visitAppendEquiv n m`. -/
@[simp] theorem visitAppendEquiv_inl_lt_inr (i : Fin (2 * n)) (j : Fin (2 * m)) :
    visitAppendEquiv n m (.inl i) < visitAppendEquiv n m (.inr j) := by
  rw [Fin.lt_def, visitAppendEquiv_apply_inl_val, visitAppendEquiv_apply_inr_val]
  have := i.isLt; omega

private def appendPartner (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m) :
    PerfectMatching (Fin (2 * n) ⊕ Fin (2 * m)) :=
  PerfectMatching.mk (Equiv.sumCongr D.partner.val E.partner.val)
    (by rintro (i | j) <;> simp)
    (by rintro (i | j) <;> simp [D.partner.apply_ne, E.partner.apply_ne])

/-- **Diagrammatic connected sum** (linear concatenation) of two based oriented Gauss codes. -/
def append (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m) :
    BasedOrientedGaussCode (n + m) where
  visit k := Sum.elim (fun i ↦ Fin.castAdd m (D.visit i)) (fun j ↦ Fin.natAdd n (E.visit j))
    ((visitAppendEquiv n m).symm k)
  over k := Sum.elim D.over E.over ((visitAppendEquiv n m).symm k)
  sign := Fin.addCases D.sign E.sign
  partner := PerfectMatching.congr (visitAppendEquiv n m) (appendPartner D E)
  visit_eq_iff k₁ k₂ := by
    obtain ⟨i₁ | j₁, rfl⟩ := (visitAppendEquiv n m).surjective k₁ <;>
      obtain ⟨i₂ | j₂, rfl⟩ := (visitAppendEquiv n m).surjective k₂ <;>
      rw [PerfectMatching.congr_val_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        (visitAppendEquiv n m).injective.eq_iff, (visitAppendEquiv n m).injective.eq_iff]
    · simp [appendPartner, D.visit_eq_iff]
    · simp [appendPartner, Fin.ne_of_val_ne (by simp; omega :
        (Fin.castAdd m (D.visit i₁)).val ≠ (Fin.natAdd n (E.visit j₂)).val)]
    · simp [appendPartner, Fin.ne_of_val_ne (by simp; omega :
        (Fin.natAdd n (E.visit j₁)).val ≠ (Fin.castAdd m (D.visit i₂)).val)]
    · simp [appendPartner, E.visit_eq_iff]
  over_partner k := by
    obtain ⟨i | j, rfl⟩ := (visitAppendEquiv n m).surjective k <;> simp [appendPartner]
section AppendAPI
variable (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
/-- Crossing label of `D.append E` at a left-summand visit. -/
@[simp] theorem visit_append_inl (i : Fin (2 * n)) :
    (D.append E).visit (visitAppendEquiv n m (.inl i)) = Fin.castAdd m (D.visit i) := by
  simp [append]

/-- Crossing label of `D.append E` at a right-summand visit. -/
@[simp] theorem visit_append_inr (j : Fin (2 * m)) :
    (D.append E).visit (visitAppendEquiv n m (.inr j)) = Fin.natAdd n (E.visit j) := by
  simp [append]

/-- Over/under indicator of `D.append E` at a left-summand visit. -/
@[simp] theorem over_append_inl (i : Fin (2 * n)) :
    (D.append E).over (visitAppendEquiv n m (.inl i)) = D.over i := by simp [append]

/-- Over/under indicator of `D.append E` at a right-summand visit. -/
@[simp] theorem over_append_inr (j : Fin (2 * m)) :
    (D.append E).over (visitAppendEquiv n m (.inr j)) = E.over j := by simp [append]

/-- Crossing sign of `D.append E` at a left-summand crossing `Fin.castAdd m c`. -/
@[simp] theorem sign_append_castAdd (c : Fin n) :
    (D.append E).sign (Fin.castAdd m c) = D.sign c := by simp [append]

/-- Crossing sign of `D.append E` at a right-summand crossing `Fin.natAdd n d`. -/
@[simp] theorem sign_append_natAdd (d : Fin m) :
    (D.append E).sign (Fin.natAdd n d) = E.sign d := by simp [append]

/-- Partner visit of a left-summand visit in `D.append E`. -/
@[simp] theorem partner_append_inl (i : Fin (2 * n)) :
    (D.append E).partner.val (visitAppendEquiv n m (.inl i)) =
      visitAppendEquiv n m (.inl (D.partner.val i)) := by simp [append, appendPartner]

/-- Partner visit of a right-summand visit in `D.append E`. -/
@[simp] theorem partner_append_inr (j : Fin (2 * m)) :
    (D.append E).partner.val (visitAppendEquiv n m (.inr j)) =
      visitAppendEquiv n m (.inr (E.partner.val j)) := by simp [append, appendPartner]

/-- Over-visit of a left-summand crossing in `D.append E`. -/
@[simp] theorem overVisit_append_castAdd (c : Fin n) :
    (D.append E).overVisit (Fin.castAdd m c) = visitAppendEquiv n m (.inl (D.overVisit c)) :=
  (eq_overVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Over-visit of a right-summand crossing in `D.append E`. -/
@[simp] theorem overVisit_append_natAdd (d : Fin m) :
    (D.append E).overVisit (Fin.natAdd n d) = visitAppendEquiv n m (.inr (E.overVisit d)) :=
  (eq_overVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Under-visit of a left-summand crossing in `D.append E`. -/
@[simp] theorem underVisit_append_castAdd (c : Fin n) :
    (D.append E).underVisit (Fin.castAdd m c) = visitAppendEquiv n m (.inl (D.underVisit c)) :=
  (eq_underVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- Under-visit of a right-summand crossing in `D.append E`. -/
@[simp] theorem underVisit_append_natAdd (d : Fin m) :
    (D.append E).underVisit (Fin.natAdd n d) = visitAppendEquiv n m (.inr (E.underVisit d)) :=
  (eq_underVisit_iff.mpr ⟨by simp, by simp⟩).symm

/-- First visit of a left-summand crossing in `D.append E`. -/
@[simp] theorem firstVisit_append_castAdd (c : Fin n) :
    (D.append E).firstVisit (Fin.castAdd m c) = visitAppendEquiv n m (.inl (D.firstVisit c)) := by
  rw [firstVisit_def, firstVisit_def, overVisit_append_castAdd, underVisit_append_castAdd]
  rcases lt_or_gt_of_ne (D.overVisit_ne_underVisit c) with h | h
  · rw [min_eq_left h.le, min_eq_left (visitAppendEquiv_inl_lt_inl_iff.mpr h).le]
  · rw [min_eq_right h.le, min_eq_right (visitAppendEquiv_inl_lt_inl_iff.mpr h).le]

/-- First visit of a right-summand crossing in `D.append E`. -/
@[simp] theorem firstVisit_append_natAdd (d : Fin m) :
    (D.append E).firstVisit (Fin.natAdd n d) = visitAppendEquiv n m (.inr (E.firstVisit d)) := by
  rw [firstVisit_def, firstVisit_def, overVisit_append_natAdd, underVisit_append_natAdd]
  rcases lt_or_gt_of_ne (E.overVisit_ne_underVisit d) with h | h
  · rw [min_eq_left h.le, min_eq_left (visitAppendEquiv_inr_lt_inr_iff.mpr h).le]
  · rw [min_eq_right h.le, min_eq_right (visitAppendEquiv_inr_lt_inr_iff.mpr h).le]

/-- Writhe is additive under the diagrammatic connected sum. -/
@[simp] theorem writhe_append : (D.append E).writhe = D.writhe + E.writhe := by
  simp only [writhe_def, Fin.sum_univ_add, sign_append_castAdd, sign_append_natAdd]

private theorem ext_append_blocks {X Y : BasedOrientedGaussCode (n + m)}
    (hvl : ∀ i, X.visit (visitAppendEquiv n m (.inl i)) = Y.visit (visitAppendEquiv n m (.inl i)))
    (hvr : ∀ j, X.visit (visitAppendEquiv n m (.inr j)) = Y.visit (visitAppendEquiv n m (.inr j)))
    (hol : ∀ i, X.over (visitAppendEquiv n m (.inl i)) = Y.over (visitAppendEquiv n m (.inl i)))
    (hor : ∀ j, X.over (visitAppendEquiv n m (.inr j)) = Y.over (visitAppendEquiv n m (.inr j)))
    (hsl : ∀ c, X.sign (Fin.castAdd m c) = Y.sign (Fin.castAdd m c))
    (hsr : ∀ d, X.sign (Fin.natAdd n d) = Y.sign (Fin.natAdd n d)) : X = Y := by
  refine ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) (funext fun c ↦ ?_)
  · obtain ⟨i | j, rfl⟩ := (visitAppendEquiv n m).surjective k; exacts [hvl i, hvr j]
  · obtain ⟨i | j, rfl⟩ := (visitAppendEquiv n m).surjective k; exacts [hol i, hor j]
  · induction c using Fin.addCases with | left c => exact hsl c | right d => exact hsr d

/-- Mirroring distributes over the diagrammatic connected sum. -/
@[simp] theorem mirror_append : (D.append E).mirror = D.mirror.append E.mirror :=
  ext_append_blocks (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Global strand switching distributes over the diagrammatic connected sum. -/
@[simp] theorem switchAll_append : (D.append E).switchAll = D.switchAll.append E.switchAll :=
  ext_append_blocks (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Blockwise crossing relabeling distributes over `BasedOrientedGaussCode.append`. -/
theorem relabel_append (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m)) :
    (D.append E).relabel (finSumFinEquiv.permCongr (Equiv.sumCongr e f)) =
      (D.relabel e).append (E.relabel f) := by
  set σ := finSumFinEquiv.permCongr (Equiv.sumCongr e f)
  have hinl (c : Fin n) : finSumFinEquiv.symm (Fin.castAdd m c) = Sum.inl c :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  have hinr (d : Fin m) : finSumFinEquiv.symm (Fin.natAdd n d) = Sum.inr d :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  have hsl (c : Fin n) : σ.symm (Fin.castAdd m c) = Fin.castAdd m (e.symm c) :=
    σ.symm_apply_eq.mpr (by simp [σ, Equiv.permCongr_apply, hinl])
  have hsr (d : Fin m) : σ.symm (Fin.natAdd n d) = Fin.natAdd n (f.symm d) :=
    σ.symm_apply_eq.mpr (by simp [σ, Equiv.permCongr_apply, hinr])
  exact ext_append_blocks (by simp [σ, Equiv.permCongr_apply, hinl])
    (by simp [σ, Equiv.permCongr_apply, hinr]) (by simp) (by simp) (by simp [hsl]) (by simp [hsr])

end AppendAPI

private theorem fin_cast_eq {a b : ℕ} (h : a = b) {x : Fin a} (y : Fin b) (hv : x.val = y.val) :
    Fin.cast h x = y := Fin.ext hv

private theorem sigma_mk_eq_of_val {a b : ℕ} (h : a = b) {X : BasedOrientedGaussCode a}
    {Y : BasedOrientedGaussCode b}
    (hvo : ∀ k : Fin (2 * a), ((X.visit k).val, X.over k) =
      ((Y.visit (Fin.cast (by omega) k)).val, Y.over (Fin.cast (by omega) k)))
    (hsign : ∀ c : Fin a, X.sign c = Y.sign (Fin.cast h c)) :
    (⟨a, X⟩ : Σ r, BasedOrientedGaussCode r) = ⟨b, Y⟩ := by
  subst h; congr 1
  exact ext (funext fun k ↦ Fin.ext (congrArg Prod.fst (hvo k)))
    (funext fun k ↦ congrArg Prod.snd (hvo k)) (funext hsign)

/-- Left identity law for `empty` under `append` in `Σ r, BasedOrientedGaussCode r`. -/
theorem sigma_empty_append (D : BasedOrientedGaussCode n) :
    (⟨0 + n, empty.append D⟩ : Σ r, BasedOrientedGaussCode r) = ⟨n, D⟩ := by
  refine sigma_mk_eq_of_val (Nat.zero_add n) (fun k ↦ ?_) (fun c ↦ ?_)
  · obtain ⟨i | j, rfl⟩ := (visitAppendEquiv 0 n).surjective k
    · exact Fin.elim0 i
    · rw [visit_append_inr, over_append_inr,
        fin_cast_eq _ j (by rw [visitAppendEquiv_apply_inr_val 0 n j]; omega)]; simp
  · induction c using Fin.addCases with
    | left c => exact Fin.elim0 c
    | right d => rw [sign_append_natAdd, fin_cast_eq _ d (by simp)]

/-- Right identity law for `empty` under `append` in `Σ r, BasedOrientedGaussCode r`. -/
theorem sigma_append_empty (D : BasedOrientedGaussCode n) :
    (⟨n + 0, D.append empty⟩ : Σ r, BasedOrientedGaussCode r) = ⟨n, D⟩ := by
  refine sigma_mk_eq_of_val (Nat.add_zero n) (fun k ↦ ?_) (fun c ↦ ?_)
  · obtain ⟨i | j, rfl⟩ := (visitAppendEquiv n 0).surjective k
    · rw [visit_append_inl, over_append_inl,
        fin_cast_eq _ i (visitAppendEquiv_apply_inl_val n 0 i)]; simp
    · exact Fin.elim0 j
  · induction c using Fin.addCases with
    | left c => rw [sign_append_castAdd, fin_cast_eq _ c (by simp)]
    | right d => exact Fin.elim0 d

/-- Associativity of `BasedOrientedGaussCode.append` in `Σ r, BasedOrientedGaussCode r`. -/
theorem sigma_append_assoc {k : ℕ} (D : BasedOrientedGaussCode n) (E : BasedOrientedGaussCode m)
    (F : BasedOrientedGaussCode k) :
    (⟨(n + m) + k, (D.append E).append F⟩ : Σ r, BasedOrientedGaussCode r) =
      ⟨n + (m + k), D.append (E.append F)⟩ := by
  refine sigma_mk_eq_of_val (Nat.add_assoc n m k) (fun idx ↦ ?_) (fun c ↦ ?_)
  · obtain ⟨xy | z, rfl⟩ := (visitAppendEquiv (n + m) k).surjective idx
    · obtain ⟨i | j, rfl⟩ := (visitAppendEquiv n m).surjective xy
      · rw [visit_append_inl, visit_append_inl, over_append_inl, over_append_inl,
          fin_cast_eq _ (visitAppendEquiv n (m + k) (.inl i)) (by simp)]; simp
      · rw [visit_append_inl, visit_append_inr, over_append_inl, over_append_inr,
          fin_cast_eq _ (visitAppendEquiv n (m + k) (.inr (visitAppendEquiv m k (.inl j))))
            (by simp)]; simp
    · rw [visit_append_inr, over_append_inr,
        fin_cast_eq _ (visitAppendEquiv n (m + k) (.inr (visitAppendEquiv m k (.inr z))))
          (by simp; omega)]; simp [Nat.add_assoc]
  · induction c using Fin.addCases with
    | left cm =>
      induction cm using Fin.addCases with
      | left c => rw [sign_append_castAdd, sign_append_castAdd,
          fin_cast_eq _ (Fin.castAdd (m + k) c) (by simp), sign_append_castAdd]
      | right d => rw [sign_append_castAdd, sign_append_natAdd,
          fin_cast_eq _ (Fin.natAdd n (Fin.castAdd k d)) (by simp),
          sign_append_natAdd, sign_append_castAdd]
    | right e => rw [sign_append_natAdd, fin_cast_eq _ (Fin.natAdd n (Fin.natAdd m e))
        (by simp [Nat.add_assoc]), sign_append_natAdd, sign_append_natAdd]

/-- `D.append E` is canonical iff both `D` and `E` are canonical. -/
@[simp] theorem isCanonical_append_iff (D : BasedOrientedGaussCode n)
    (E : BasedOrientedGaussCode m) :
    (D.append E).IsCanonical ↔ D.IsCanonical ∧ E.IsCanonical := by
  refine ⟨fun h ↦ ⟨fun c₁ c₂ hc ↦ ?_, fun d₁ d₂ hd ↦ ?_⟩, fun ⟨hD, hE⟩ x y hxy ↦ ?_⟩
  · simpa using h (show Fin.castAdd m c₁ < Fin.castAdd m c₂ by rw [Fin.lt_def]; exact hc)
  · simpa using h (show Fin.natAdd n d₁ < Fin.natAdd n d₂ by
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; exact Nat.add_lt_add_left hd n)
  · induction x using Fin.addCases with
    | left c₁ =>
      induction y using Fin.addCases with
      | left c₂ =>
        rw [firstVisit_append_castAdd, firstVisit_append_castAdd, visitAppendEquiv_inl_lt_inl_iff]
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hxy; exact hD hxy
      | right _ =>
        rw [firstVisit_append_castAdd, firstVisit_append_natAdd]
        exact visitAppendEquiv_inl_lt_inr _ _
    | right d₁ =>
      induction y using Fin.addCases with
      | left c₂ => rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy; have := c₂.isLt; omega
      | right d₂ =>
        rw [firstVisit_append_natAdd, firstVisit_append_natAdd, visitAppendEquiv_inr_lt_inr_iff]
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hxy
        exact hE (Nat.lt_of_add_lt_add_left hxy)

/-- Canonicalization distributes over the diagrammatic connected sum. -/
@[simp] theorem canonicalize_append (D : BasedOrientedGaussCode n)
    (E : BasedOrientedGaussCode m) :
    (D.append E).canonicalize = D.canonicalize.append E.canonicalize := by
  have hrel : ∃ τ : Equiv.Perm (Fin (n + m)),
      (D.append E).relabel τ = D.canonicalize.append E.canonicalize :=
    ⟨finSumFinEquiv.permCongr (Equiv.sumCongr D.canonicalPerm E.canonicalPerm),
      relabel_append D E D.canonicalPerm E.canonicalPerm⟩
  rw [exists_relabel_eq_iff_canonicalize_eq.mp hrel]
  exact ((isCanonical_append_iff D.canonicalize E.canonicalize).mpr
    ⟨D.isCanonical_canonicalize, E.isCanonical_canonicalize⟩).canonicalize_eq_self

end ConnectedSum

/-! ### Non-vacuity and Non-tautology Witnesses on `BasedOrientedGaussCode 2` -/

/-- Positive `[Nontrivial]` witness: a canonical based oriented Gauss code on `2` crossings. -/
theorem exists_isCanonical_two : ∃ D : BasedOrientedGaussCode 2, D.IsCanonical :=
  ⟨positiveKink.append positiveKink, by simp⟩

/-- Negative `[Nontrivial]` witness: a non-canonical based oriented Gauss code on `2` crossings. -/
theorem exists_not_isCanonical_two : ∃ D : BasedOrientedGaussCode 2, ¬ D.IsCanonical := by
  refine ⟨(positiveKink.append positiveKink).relabel (Equiv.swap 0 1), fun h ↦ ?_⟩
  have hrel : (positiveKink.append positiveKink).relabel (Equiv.swap 0 1) =
      positiveKink.append positiveKink := by
    rw [← h.canonicalize_eq_self, canonicalize_relabel]
    exact ((isCanonical_append_iff positiveKink positiveKink).mpr
      ⟨isCanonical_positiveKink, isCanonical_positiveKink⟩).canonicalize_eq_self
  have hswap : Equiv.swap (0 : Fin 2) 1 = Equiv.refl (Fin 2) := (relabel_eq_self_iff _ _).mp hrel
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) hswap)

end BasedOrientedGaussCode

namespace GridDiagram

/-- The based oriented Gauss code of any knot grid diagram is canonical. -/
theorem IsKnot.isCanonical_gaussCode {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot) (c₀ : Fin n) :
    (hG.gaussCode c₀).IsCanonical := by
  rw [BasedOrientedGaussCode.isCanonical_iff_visit_lt_visit_iff]; intro i j
  have hmono := hG.strictMono_visitTime_visitEquiv c₀
  rw [hG.gaussCode_visit_lt_visit_iff, ← hmono.monotone.map_min, ← hmono.monotone.map_min,
    hmono.lt_iff_lt]

end GridDiagram

end TauCeti

namespace Polygon

/-- The based oriented Gauss code of any regular projection of a simple polygonal knot is
canonical. -/
theorem isCanonical_gaussCode {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {n : ℕ} [NeZero n] {poly : Polygon P n} {p₀ : P} {d : V} (hs : poly.IsSimple ℝ)
    (hπ : poly.IsRegularProjection ℝ (projAlong ℝ p₀ d)) (b : Module.Basis (Fin 3) ℝ V) :
    (poly.gaussCode hs hπ b).IsCanonical := by
  rw [TauCeti.BasedOrientedGaussCode.isCanonical_iff_visit_lt_visit_iff]; intro i j
  have hmono := strictMono_visitTime hs hπ
  rw [gaussCode_visit_lt_visit_iff, ← hmono.monotone.map_min, ← hmono.monotone.map_min,
    hmono.lt_iff_lt]

end Polygon
