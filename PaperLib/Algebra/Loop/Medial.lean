module

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.OfMap

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel

/-!
# Medial Quasigroups and the Bruck--Murdoch--Toyoda Theorem

Building on `PaperLib.Algebra.Loop.Basic`, this module develops medial (entropic) quasigroups
and loops, proves the Eckmann--Hilton promotion of medial loops to commutative groups, constructs
affine quasigroups `Quasigroup.Affine A φ ψ z` (`x * y = φ x + ψ y + z`) over additive commutative
groups together with their mediality criterion `φ ∘ ψ = ψ ∘ φ`, and proves the
Bruck--Murdoch--Toyoda representation theorem: every nonempty medial quasigroup `Q` is isomorphic
(around any chosen basepoint `e : Q`) to an affine quasigroup on the Toyoda abelian group
`Quasigroup.ToyodaGroup Q e` with commuting automorphisms. Both non-associative and empty sharpness
witnesses (`Loop.CommLoop6` and `PEmpty`) are included.

## Main declarations

- `Quasigroup.Medial`, `Quasigroup.medial_iff`, `Prod.instMedialQuasigroup`, `Pi.instQuasigroup`,
  `Pi.instMedialQuasigroup`, `Quasigroup.Medial.of_mulEquiv`, `Quasigroup.medial_congr`,
  `PEmpty.instQuasigroup`, `PEmpty.instMedialQuasigroup`: mediality mixin class for quasigroups,
  closure under binary and indexed products, isomorphism invariance, and empty quasigroup instance.
- `Loop.mul_comm_of_medial`, `Loop.mul_assoc_of_medial`, `Loop.commGroupOfMedial`,
  `Loop.CommLoop6.not_medial`: Eckmann--Hilton commutativity and associativity for medial loops,
  promotion to `CommGroup`, and nontrivial non-medial finite witness `Loop.CommLoop6`.
- `Quasigroup.Affine`, `Quasigroup.Affine.equiv`, `Quasigroup.Affine.instQuasigroup`,
  `Quasigroup.Affine.mapEquiv`, `Quasigroup.medial_affine_iff`,
  `Quasigroup.Affine.medial_of_commute`: affine quasigroups `x * y = φ x + ψ y + z` over additive
  commutative groups and characterization of mediality via commutation of `φ` and `ψ`.
- `Quasigroup.ToyodaGroup`, `Quasigroup.ToyodaGroup.instAddCommGroup`, `Quasigroup.toyodaLeftAut`,
  `Quasigroup.toyodaRightAut`, `Quasigroup.toyodaConst`, `Quasigroup.toyodaLeftAut_commute`,
  `Quasigroup.toyodaEquiv`, `Quasigroup.exists_affine_of_medial`,
  `Quasigroup.not_exists_affine_pempty`: Toyoda abelian group construction around a basepoint,
  commuting automorphisms, the Bruck--Murdoch--Toyoda representation theorem, and emptiness
  sharpness witness.

## References

* Luc Ta, *On medial Latin quandles and affine modules*, arXiv:2602.08875 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### Medial Quasigroups, Products, and Medial Loops -/

namespace Quasigroup

/-- A quasigroup `Q` is medial (also called entropic or abelian) if
`(w * x) * (y * z) = (w * y) * (x * z)` holds for all `w, x, y, z : Q`. -/
class Medial (Q : Type*) [Quasigroup Q] : Prop where
  /-- The medial (entropic) law `(w * x) * (y * z) = (w * y) * (x * z)`. -/
  medial : ∀ w x y z : Q, (w * x) * (y * z) = (w * y) * (x * z)

/-- Characterization of `Quasigroup.Medial Q` via the four-variable entropic identity. -/
@[simp, grind =] theorem medial_iff {Q : Type*} [Quasigroup Q] :
    Medial Q ↔ ∀ w x y z : Q, (w * x) * (y * z) = (w * y) * (x * z) :=
  ⟨fun h ↦ h.medial, fun h ↦ ⟨h⟩⟩

/-- Mediality transfers along multiplicative equivalences between quasigroups. -/
theorem Medial.of_mulEquiv {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] [Medial Q₁]
    (e : Q₁ ≃* Q₂) : Medial Q₂ where
  medial w x y z := by
    obtain ⟨w, rfl⟩ := e.surjective w
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := e.surjective z
    simp only [← map_mul]
    exact congrArg e (Medial.medial w x y z)

/-- Mediality is invariant under multiplicative equivalence of quasigroups. -/
theorem medial_congr {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] (e : Q₁ ≃* Q₂) :
    Medial Q₁ ↔ Medial Q₂ :=
  ⟨fun _ ↦ Medial.of_mulEquiv e, fun _ ↦ Medial.of_mulEquiv e.symm⟩

end Quasigroup

/-- Binary product of medial quasigroups is medial. -/
instance Prod.instMedialQuasigroup {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂]
    [Quasigroup.Medial Q₁] [Quasigroup.Medial Q₂] : Quasigroup.Medial (Q₁ × Q₂) where
  medial w x y z :=
    Prod.ext (Quasigroup.Medial.medial w.1 x.1 y.1 z.1)
      (Quasigroup.Medial.medial w.2 x.2 y.2 z.2)

/-- Indexed direct product of quasigroups, with coordinatewise multiplication and divisions. -/
instance Pi.instQuasigroup {ι : Type*} {Q : ι → Type*} [∀ i, Quasigroup (Q i)] :
    Quasigroup (∀ i, Q i) where
  mul f g i := f i * g i
  ldiv f g i := Quasigroup.ldiv (f i) (g i)
  rdiv f g i := Quasigroup.rdiv (f i) (g i)
  mul_ldiv_cancel f g := funext fun i ↦ Quasigroup.mul_ldiv_cancel (f i) (g i)
  ldiv_mul_cancel f g := funext fun i ↦ Quasigroup.ldiv_mul_cancel (f i) (g i)
  rdiv_mul_cancel f g := funext fun i ↦ Quasigroup.rdiv_mul_cancel (f i) (g i)
  mul_rdiv_cancel f g := funext fun i ↦ Quasigroup.mul_rdiv_cancel (f i) (g i)

/-- Indexed direct product of medial quasigroups is medial. -/
instance Pi.instMedialQuasigroup {ι : Type*} {Q : ι → Type*} [∀ i, Quasigroup (Q i)]
    [∀ i, Quasigroup.Medial (Q i)] : Quasigroup.Medial (∀ i, Q i) where
  medial w x y z := funext fun i ↦ Quasigroup.Medial.medial (w i) (x i) (y i) (z i)

/-- Unique quasigroup structure on the empty type `PEmpty`. -/
instance PEmpty.instQuasigroup : Quasigroup PEmpty.{u + 1} where
  mul x := x.elim
  ldiv x := x.elim
  rdiv x := x.elim
  mul_ldiv_cancel x := x.elim
  ldiv_mul_cancel x := x.elim
  rdiv_mul_cancel x := x.elim
  mul_rdiv_cancel x := x.elim

/-- `PEmpty` is vacuously a medial quasigroup. -/
instance PEmpty.instMedialQuasigroup : Quasigroup.Medial PEmpty.{u + 1} where
  medial w := w.elim

namespace Loop

section MedialLoop
variable {L : Type*} [Loop L] [Quasigroup.Medial L]

/-- Every medial loop is commutative (`x * y = (1 * x) * (y * 1) = (1 * y) * (x * 1) = y * x`). -/
theorem mul_comm_of_medial (x y : L) : x * y = y * x := by
  calc x * y = (1 * x) * (y * 1) := by rw [one_mul, mul_one]
    _ = (1 * y) * (x * 1) := Quasigroup.Medial.medial 1 x y 1
    _ = y * x := by rw [one_mul, mul_one]

/-- Every medial loop is associative (`(x * y) * (1 * z) = (x * 1) * (y * z)`). -/
theorem mul_assoc_of_medial (x y z : L) : (x * y) * z = x * (y * z) := by
  calc (x * y) * z = (x * y) * (1 * z) := by rw [one_mul]
    _ = (x * 1) * (y * z) := Quasigroup.Medial.medial x y 1 z
    _ = x * (y * z) := by rw [mul_one]

end MedialLoop

/-- Canonical `CommGroup` structure on a medial loop `L` via Eckmann--Hilton. -/
@[implicit_reducible]
def commGroupOfMedial (L : Type*) [Loop L] [Quasigroup.Medial L] : CommGroup L :=
  { Loop.groupOfMulAssoc (mul_assoc_of_medial (L := L)) with
    mul_comm := mul_comm_of_medial }

/-- The 6-element commutative loop `Loop.CommLoop6` is a `[Nontrivial]` finite quasigroup that is
not medial. -/
theorem CommLoop6.not_medial : ¬ Quasigroup.Medial CommLoop6 :=
  fun _ ↦ CommLoop6.not_mul_assoc mul_assoc_of_medial

end Loop

/-! ### Affine Quasigroups over Abelian Groups -/

namespace Quasigroup

/-- Type wrapper equipping an additive commutative group `A`, two additive automorphisms
`φ ψ : AddAut A`, and a translation element `z : A` with the affine quasigroup operation
`x * y = φ x + ψ y + z`. -/
@[ext]
structure Affine (A : Type*) [AddCommGroup A] (φ ψ : AddAut A) (z : A) where
  /-- Wraps an element of `A` into `Quasigroup.Affine A φ ψ z`. -/
  ofVal ::
  /-- Underlying element of `A`. -/
  val : A

namespace Affine
/-- Canonical bijection between `Quasigroup.Affine A φ ψ z` and `A`. -/
def equiv (A : Type*) [AddCommGroup A] (φ ψ : AddAut A) (z : A) : Affine A φ ψ z ≃ A :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

section AddCommGroup
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

@[simp] theorem val_ofVal {φ ψ : AddAut A} {z : A} (a : A) :
    (ofVal a : Affine A φ ψ z).val = a := rfl

@[simp] theorem ofVal_val {φ ψ : AddAut A} {z : A} (x : Affine A φ ψ z) :
    ofVal x.val = x := rfl

@[simp, grind =] theorem equiv_apply {φ ψ : AddAut A} {z : A} (x : Affine A φ ψ z) :
    equiv A φ ψ z x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {φ ψ : AddAut A} {z : A} (a : A) :
    (equiv A φ ψ z).symm a = ofVal a := rfl

/-- Every affine quasigroup `Quasigroup.Affine A φ ψ z` is nonempty (`ofVal 0`). -/
instance instNonempty (φ ψ : AddAut A) (z : A) : Nonempty (Affine A φ ψ z) := ⟨ofVal 0⟩

/-- Default element `ofVal 0` of `Quasigroup.Affine A φ ψ z`. -/
instance instInhabited (φ ψ : AddAut A) (z : A) : Inhabited (Affine A φ ψ z) := ⟨ofVal 0⟩

/-- `Quasigroup.Affine A φ ψ z` is a subsingleton when `A` is. -/
instance instSubsingleton (φ ψ : AddAut A) (z : A) [Subsingleton A] :
    Subsingleton (Affine A φ ψ z) :=
  (equiv A φ ψ z).injective.subsingleton

/-- `Quasigroup.Affine A φ ψ z` is nontrivial when `A` is. -/
instance instNontrivial (φ ψ : AddAut A) (z : A) [Nontrivial A] :
    Nontrivial (Affine A φ ψ z) :=
  (equiv A φ ψ z).symm.injective.nontrivial

/-- `Quasigroup.Affine A φ ψ z` is finite when `A` is. -/
instance instFinite (φ ψ : AddAut A) (z : A) [Finite A] : Finite (Affine A φ ψ z) :=
  Finite.of_equiv A (equiv A φ ψ z).symm

/-- `Quasigroup.Affine A φ ψ z` inherits a `Fintype` structure from `A`. -/
instance instFintype (φ ψ : AddAut A) (z : A) [Fintype A] : Fintype (Affine A φ ψ z) :=
  Fintype.ofEquiv A (equiv A φ ψ z).symm

/-- `Quasigroup.Affine A φ ψ z` inherits decidable equality from `A`. -/
instance instDecidableEq (φ ψ : AddAut A) (z : A) [DecidableEq A] :
    DecidableEq (Affine A φ ψ z) :=
  (equiv A φ ψ z).decidableEq

/-- Affine quasigroup structure on `Quasigroup.Affine A φ ψ z` with multiplication
`x * y = φ x + ψ y + z`, left division `ψ⁻¹ (y - φ x - z)`, and right division
`φ⁻¹ (x - ψ y - z)`. -/
instance instQuasigroup (φ ψ : AddAut A) (z : A) : Quasigroup (Affine A φ ψ z) where
  mul x y := ofVal (φ x.val + ψ y.val + z)
  ldiv x y := ofVal (ψ.symm (y.val - φ x.val - z))
  rdiv x y := ofVal (φ.symm (x.val - ψ y.val - z))
  mul_ldiv_cancel x y := Affine.ext <| by
    change φ x.val + ψ (ψ.symm (y.val - φ x.val - z)) + z = y.val
    rw [ψ.apply_symm_apply]; abel
  ldiv_mul_cancel x y := Affine.ext <| by
    change ψ.symm (φ x.val + ψ y.val + z - φ x.val - z) = y.val
    have h : φ x.val + ψ y.val + z - φ x.val - z = ψ y.val := by abel
    rw [h, ψ.symm_apply_apply]
  rdiv_mul_cancel x y := Affine.ext <| by
    change φ (φ.symm (x.val - ψ y.val - z)) + ψ y.val + z = x.val
    rw [φ.apply_symm_apply]; abel
  mul_rdiv_cancel x y := Affine.ext <| by
    change φ.symm (φ x.val + ψ y.val + z - ψ y.val - z) = x.val
    have h : φ x.val + ψ y.val + z - ψ y.val - z = φ x.val := by abel
    rw [h, φ.symm_apply_apply]

@[simp, grind =] theorem val_mul {φ ψ : AddAut A} {z : A} (x y : Affine A φ ψ z) :
    (x * y).val = φ x.val + ψ y.val + z := rfl

@[simp, grind =] theorem ofVal_mul_ofVal {φ ψ : AddAut A} {z : A} (x y : A) :
    (ofVal x * ofVal y : Affine A φ ψ z) = ofVal (φ x + ψ y + z) := rfl

@[simp, grind =] theorem val_ldiv {φ ψ : AddAut A} {z : A} (x y : Affine A φ ψ z) :
    (ldiv x y).val = ψ.symm (y.val - φ x.val - z) := rfl

@[simp, grind =] theorem val_rdiv {φ ψ : AddAut A} {z : A} (x y : Affine A φ ψ z) :
    (rdiv x y).val = φ.symm (x.val - ψ y.val - z) := rfl

/-- Any additive equivalence `e : A ≃+ B` intertwining `(φ₁, ψ₁, z₁)` and `(φ₂, ψ₂, z₂)` induces a
multiplicative isomorphism `Affine A φ₁ ψ₁ z₁ ≃* Affine B φ₂ ψ₂ z₂`. -/
def mapEquiv {φ₁ ψ₁ : AddAut A} {z₁ : A} {φ₂ ψ₂ : AddAut B} {z₂ : B} (e : A ≃+ B)
    (hφ : ∀ a, e (φ₁ a) = φ₂ (e a)) (hψ : ∀ a, e (ψ₁ a) = ψ₂ (e a)) (hz : e z₁ = z₂) :
    Affine A φ₁ ψ₁ z₁ ≃* Affine B φ₂ ψ₂ z₂ where
  toFun x := ofVal (e x.val)
  invFun y := ofVal (e.symm y.val)
  left_inv x := Affine.ext (e.symm_apply_apply x.val)
  right_inv y := Affine.ext (e.apply_symm_apply y.val)
  map_mul' x y := Affine.ext <| by simp only [val_mul, map_add, hφ, hψ, hz]

@[simp, grind =] theorem mapEquiv_apply {φ₁ ψ₁ : AddAut A} {z₁ : A} {φ₂ ψ₂ : AddAut B} {z₂ : B}
    (e : A ≃+ B) (hφ : ∀ a, e (φ₁ a) = φ₂ (e a)) (hψ : ∀ a, e (ψ₁ a) = ψ₂ (e a))
    (hz : e z₁ = z₂) (x : Affine A φ₁ ψ₁ z₁) :
    mapEquiv e hφ hψ hz x = ofVal (e x.val) := rfl

@[simp, grind =] theorem mapEquiv_symm_apply {φ₁ ψ₁ : AddAut A} {z₁ : A} {φ₂ ψ₂ : AddAut B}
    {z₂ : B} (e : A ≃+ B) (hφ : ∀ a, e (φ₁ a) = φ₂ (e a)) (hψ : ∀ a, e (ψ₁ a) = ψ₂ (e a))
    (hz : e z₁ = z₂) (y : Affine B φ₂ ψ₂ z₂) :
    (mapEquiv e hφ hψ hz).symm y = ofVal (e.symm y.val) := rfl

end AddCommGroup
end Affine

/-- `Quasigroup.Affine A φ ψ z` is medial if and only if the automorphisms `φ` and `ψ` commute
pointwise (`∀ a : A, φ (ψ a) = ψ (φ a)`). -/
theorem medial_affine_iff {A : Type*} [AddCommGroup A] (φ ψ : AddAut A) (z : A) :
    Medial (Affine A φ ψ z) ↔ ∀ a : A, φ (ψ a) = ψ (φ a) := by
  rw [medial_iff]
  refine ⟨fun h a ↦ ?_, fun hcomm w x y u ↦ Affine.ext ?_⟩
  · have ha := congrArg Affine.val (h (.ofVal 0) (.ofVal a) (.ofVal 0) (.ofVal 0))
    simp only [Affine.val_mul, map_zero, map_add] at ha
    have hsub :
        (0 + φ (ψ a) + φ z + (0 + 0 + ψ z) + z) - (φ z + ψ z + z) = φ (ψ a) := by abel
    have hsub' :
        (0 + 0 + φ z + (ψ (φ a) + 0 + ψ z) + z) - (φ z + ψ z + z) = ψ (φ a) := by abel
    rw [← hsub, ha, hsub']
  · simp only [Affine.val_mul, map_add]
    rw [hcomm x.val, hcomm y.val]
    abel

/-- Commuting automorphisms `φ` and `ψ` make `Quasigroup.Affine A φ ψ z` a medial quasigroup. -/
theorem Affine.medial_of_commute {A : Type*} [AddCommGroup A] {φ ψ : AddAut A} (z : A)
    (hcomm : ∀ a : A, φ (ψ a) = ψ (φ a)) : Medial (Affine A φ ψ z) :=
  (medial_affine_iff φ ψ z).mpr hcomm

/-! ### The Bruck--Murdoch--Toyoda Theorem -/

/-- Carrier of the Toyoda abelian group associated to a medial quasigroup `Q` and a chosen
basepoint `e : Q`, with addition `x + y = rdiv x e * ldiv e y` and zero `e * e`. -/
@[ext]
structure ToyodaGroup (Q : Type*) (e : Q) where
  /-- Wraps an element of `Q` into `Quasigroup.ToyodaGroup Q e`. -/
  ofVal ::
  /-- Underlying element of `Q`. -/
  val : Q

namespace ToyodaGroup

section Carrier
variable {Q : Type*} {e : Q}

@[simp] theorem val_ofVal (x : Q) : (ofVal x : ToyodaGroup Q e).val = x := rfl

@[simp] theorem ofVal_val (x : ToyodaGroup Q e) : ofVal x.val = x := rfl

/-- Canonical bijection between `Quasigroup.ToyodaGroup Q e` and `Q`. -/
def equiv (Q : Type*) (e : Q) : ToyodaGroup Q e ≃ Q :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : ToyodaGroup Q e) : equiv Q e x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (x : Q) : (equiv Q e).symm x = ofVal x := rfl

end Carrier

section QuasigroupOps
variable {Q : Type*} [Quasigroup Q] (e : Q)

/-- Zero element `⟨e * e⟩` of `Quasigroup.ToyodaGroup Q e`. -/
instance instZero : Zero (ToyodaGroup Q e) where
  zero := ofVal (e * e)

/-- Toyoda addition `x + y = ⟨rdiv x.val e * ldiv e y.val⟩` on `Quasigroup.ToyodaGroup Q e`. -/
instance instAdd : Add (ToyodaGroup Q e) where
  add x y := ofVal (rdiv x.val e * ldiv e y.val)

/-- Toyoda negation `-x = ⟨e * ldiv (rdiv x.val e) (e * e)⟩` on `Quasigroup.ToyodaGroup Q e`. -/
instance instNeg : Neg (ToyodaGroup Q e) where
  neg x := ofVal (e * ldiv (rdiv x.val e) (e * e))

@[simp, grind =] theorem val_zero : (0 : ToyodaGroup Q e).val = e * e := rfl

@[simp, grind =] theorem val_add (x y : ToyodaGroup Q e) :
    (x + y).val = rdiv x.val e * ldiv e y.val := rfl

@[simp, grind =] theorem val_neg (x : ToyodaGroup Q e) :
    (-x).val = e * ldiv (rdiv x.val e) (e * e) := rfl

private lemma toyoda_add_zero_left (y : Q) : rdiv (e * e) e * ldiv e y = y := by
  rw [mul_rdiv_cancel, mul_ldiv_cancel]

private lemma toyoda_add_zero_right (x : Q) : rdiv x e * ldiv e (e * e) = x := by
  rw [ldiv_mul_cancel, rdiv_mul_cancel]

/-- Fundamental Toyoda factorization `⟨u * v⟩ = ⟨u * e⟩ + ⟨e * v⟩` in `ToyodaGroup Q e`. -/
theorem ofVal_mul_eq_add (u v : Q) :
    (ofVal (e := e) (u * v)) = ofVal (e := e) (u * e) + ofVal (e := e) (e * v) :=
  ToyodaGroup.ext <| by dsimp; rw [mul_rdiv_cancel, ldiv_mul_cancel]

end QuasigroupOps

section Medial
variable {Q : Type*} [Quasigroup Q] [Medial Q] (e : Q)

private lemma rightMul_mul_eq (p q : Q) :
    (p * q) * e = (p * e) * (q * ldiv e e) := by
  calc (p * q) * e = (p * q) * (e * ldiv e e) := by rw [mul_ldiv_cancel]
    _ = (p * e) * (q * ldiv e e) := Medial.medial p q e (ldiv e e)

private lemma leftMul_mul_eq (p q : Q) :
    e * (p * q) = (rdiv e e * p) * (e * q) := by
  calc e * (p * q) = (rdiv e e * e) * (p * q) := by rw [rdiv_mul_cancel]
    _ = (rdiv e e * p) * (e * q) := Medial.medial (rdiv e e) e p q

private lemma rdiv_mul_e_eq (u v : Q) :
    rdiv (u * v) e = rdiv u e * rdiv v (ldiv e e) := by
  apply mul_right_cancel (x := e)
  rw [rdiv_mul_cancel, rightMul_mul_eq e, rdiv_mul_cancel, rdiv_mul_cancel]

private lemma ldiv_e_mul_eq (u v : Q) :
    ldiv e (u * v) = ldiv (rdiv e e) u * ldiv e v := by
  apply mul_left_cancel (x := e)
  rw [mul_ldiv_cancel, leftMul_mul_eq e, mul_ldiv_cancel, mul_ldiv_cancel]

private lemma cross_mul_eq (x : Q) :
    (rdiv e e * x) * e = e * (x * ldiv e e) := by
  calc (rdiv e e * x) * e = (rdiv e e * x) * (e * ldiv e e) := by rw [mul_ldiv_cancel]
    _ = (rdiv e e * e) * (x * ldiv e e) := Medial.medial (rdiv e e) x e (ldiv e e)
    _ = e * (x * ldiv e e) := by rw [rdiv_mul_cancel]

private lemma cross_div_eq (x : Q) :
    ldiv (rdiv e e) (rdiv x e) = rdiv (ldiv e x) (ldiv e e) := by
  let x' := ldiv (rdiv e e) (rdiv x e)
  have hx : (rdiv e e * x') * e = x := by
    dsimp [x']; rw [mul_ldiv_cancel, rdiv_mul_cancel]
  have hx' : e * (x' * ldiv e e) = x := by rw [← cross_mul_eq e x', hx]
  have hldiv : x' * ldiv e e = ldiv e x := (ldiv_eq_iff.mpr hx').symm
  exact (rdiv_eq_iff.mpr hldiv).symm

private lemma toyoda_add_medial (a b c d : Q) :
    rdiv (rdiv a e * ldiv e b) e * ldiv e (rdiv c e * ldiv e d) =
      rdiv (rdiv a e * ldiv e c) e * ldiv e (rdiv b e * ldiv e d) := by
  rw [rdiv_mul_e_eq e, ldiv_e_mul_eq e, rdiv_mul_e_eq e, ldiv_e_mul_eq e,
    Medial.medial, cross_div_eq e c, ← cross_div_eq e b]

private lemma toyoda_add_comm (x y : Q) :
    rdiv x e * ldiv e y = rdiv y e * ldiv e x := by
  calc rdiv x e * ldiv e y
      = rdiv (rdiv (e * e) e * ldiv e x) e * ldiv e (rdiv y e * ldiv e (e * e)) := by
        rw [toyoda_add_zero_left e x, toyoda_add_zero_right e y]
    _ = rdiv (rdiv (e * e) e * ldiv e y) e * ldiv e (rdiv x e * ldiv e (e * e)) :=
        toyoda_add_medial e (e * e) x y (e * e)
    _ = rdiv y e * ldiv e x := by
        rw [toyoda_add_zero_left e y, toyoda_add_zero_right e x]

private lemma toyoda_add_assoc (x y z : Q) :
    rdiv (rdiv x e * ldiv e y) e * ldiv e z =
      rdiv x e * ldiv e (rdiv y e * ldiv e z) := by
  calc rdiv (rdiv x e * ldiv e y) e * ldiv e z
      = rdiv (rdiv x e * ldiv e y) e * ldiv e (rdiv (e * e) e * ldiv e z) := by
        rw [toyoda_add_zero_left e z]
    _ = rdiv (rdiv x e * ldiv e (e * e)) e * ldiv e (rdiv y e * ldiv e z) :=
        toyoda_add_medial e x y (e * e) z
    _ = rdiv x e * ldiv e (rdiv y e * ldiv e z) := by
        rw [toyoda_add_zero_right e x]

/-- Canonical `AddCommGroup` structure on `Quasigroup.ToyodaGroup Q e` with zero `⟨e * e⟩`,
addition `⟨rdiv x.val e * ldiv e y.val⟩`, and negation `⟨e * ldiv (rdiv x.val e) (e * e)⟩`. -/
instance instAddCommGroup : AddCommGroup (ToyodaGroup Q e) where
  add_assoc x y z := ToyodaGroup.ext (by exact toyoda_add_assoc e x.val y.val z.val)
  zero_add x := ToyodaGroup.ext (by exact toyoda_add_zero_left e x.val)
  add_zero x := ToyodaGroup.ext (by exact toyoda_add_zero_right e x.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := ToyodaGroup.ext <| by
    change rdiv (e * ldiv (rdiv x.val e) (e * e)) e * ldiv e x.val = e * e
    rw [toyoda_add_comm e, ldiv_mul_cancel, mul_ldiv_cancel]
  add_comm x y := ToyodaGroup.ext (by exact toyoda_add_comm e x.val y.val)

end Medial
end ToyodaGroup

section ToyodaConst
variable {Q : Type*} [Quasigroup Q] (e : Q)

/-- Translation constant `z = ⟨(e * e) * e⟩ + ⟨e * (e * e)⟩` in `ToyodaGroup Q e`. -/
def toyodaConst : ToyodaGroup Q e :=
  ToyodaGroup.ofVal (e := e) ((e * e) * e) + ToyodaGroup.ofVal (e := e) (e * (e * e))

theorem toyodaConst_def :
    toyodaConst e =
      ToyodaGroup.ofVal (e := e) ((e * e) * e) + ToyodaGroup.ofVal (e := e) (e * (e * e)) := rfl

end ToyodaConst

section BruckMurdochToyoda
variable {Q : Type*} [Quasigroup Q] [Medial Q] (e : Q)

private lemma toyodaLeftMap_add (a b : ToyodaGroup Q e) :
    ToyodaGroup.ofVal (e := e) ((a + b).val * e) -
        ToyodaGroup.ofVal (e := e) ((e * e) * e) =
      (ToyodaGroup.ofVal (e := e) (a.val * e) - ToyodaGroup.ofVal (e := e) ((e * e) * e)) +
        (ToyodaGroup.ofVal (e := e) (b.val * e) - ToyodaGroup.ofVal (e := e) ((e * e) * e)) := by
  have hstep : ∀ x y : ToyodaGroup Q e,
      ToyodaGroup.ofVal (e := e) ((x + y).val * e) =
        ToyodaGroup.ofVal (e := e) (x.val * e) +
          ToyodaGroup.ofVal (e := e) (e * (ldiv e y.val * ldiv e e)) := fun x y ↦ by
    rw [ToyodaGroup.val_add, ToyodaGroup.rightMul_mul_eq e, rdiv_mul_cancel,
      ToyodaGroup.ofVal_mul_eq_add e]
  have h0 : ToyodaGroup.ofVal (e := e) (e * (ldiv e b.val * ldiv e e)) =
      ToyodaGroup.ofVal (e := e) (b.val * e) - ToyodaGroup.ofVal (e := e) ((e * e) * e) := by
    have h0b := hstep 0 b
    rw [zero_add, ToyodaGroup.val_zero] at h0b
    exact eq_sub_of_add_eq' h0b.symm
  rw [hstep a b, h0]
  abel

private lemma toyodaRightMap_add (a b : ToyodaGroup Q e) :
    ToyodaGroup.ofVal (e := e) (e * (a + b).val) -
        ToyodaGroup.ofVal (e := e) (e * (e * e)) =
      (ToyodaGroup.ofVal (e := e) (e * a.val) - ToyodaGroup.ofVal (e := e) (e * (e * e))) +
        (ToyodaGroup.ofVal (e := e) (e * b.val) - ToyodaGroup.ofVal (e := e) (e * (e * e))) := by
  have hstep : ∀ x y : ToyodaGroup Q e,
      ToyodaGroup.ofVal (e := e) (e * (x + y).val) =
        ToyodaGroup.ofVal (e := e) ((rdiv e e * rdiv x.val e) * e) +
          ToyodaGroup.ofVal (e := e) (e * y.val) := fun x y ↦ by
    rw [ToyodaGroup.val_add, ToyodaGroup.leftMul_mul_eq e, mul_ldiv_cancel,
      ToyodaGroup.ofVal_mul_eq_add e]
  have h0 : ToyodaGroup.ofVal (e := e) ((rdiv e e * rdiv a.val e) * e) =
      ToyodaGroup.ofVal (e := e) (e * a.val) - ToyodaGroup.ofVal (e := e) (e * (e * e)) := by
    have ha0 := hstep a 0
    rw [add_zero, ToyodaGroup.val_zero] at ha0
    exact eq_sub_of_add_eq ha0.symm
  rw [hstep a b, h0]
  abel

/-- Left Toyoda automorphism `φ(x) = ⟨x.val * e⟩ - ⟨(e * e) * e⟩` of `ToyodaGroup Q e`. -/
def toyodaLeftAut : AddAut (ToyodaGroup Q e) where
  toFun x := ToyodaGroup.ofVal (e := e) (x.val * e) - ToyodaGroup.ofVal (e := e) ((e * e) * e)
  invFun y :=
    ToyodaGroup.ofVal (e := e) (rdiv (y + ToyodaGroup.ofVal (e := e) ((e * e) * e)).val e)
  left_inv x := ToyodaGroup.ext <| by simp [sub_add_cancel]
  right_inv y := by
    dsimp only
    have h : ToyodaGroup.ofVal (e := e) ((ToyodaGroup.ofVal (e := e)
        (rdiv (y + ToyodaGroup.ofVal (e := e) ((e * e) * e)).val e)).val * e) =
        y + ToyodaGroup.ofVal (e := e) ((e * e) * e) :=
      ToyodaGroup.ext (rdiv_mul_cancel _ e)
    rw [h, add_sub_cancel_right]
  map_add' a b := by exact toyodaLeftMap_add e a b

/-- Right Toyoda automorphism `ψ(y) = ⟨e * y.val⟩ - ⟨e * (e * e)⟩` of `ToyodaGroup Q e`. -/
def toyodaRightAut : AddAut (ToyodaGroup Q e) where
  toFun y := ToyodaGroup.ofVal (e := e) (e * y.val) - ToyodaGroup.ofVal (e := e) (e * (e * e))
  invFun x :=
    ToyodaGroup.ofVal (e := e) (ldiv e (x + ToyodaGroup.ofVal (e := e) (e * (e * e))).val)
  left_inv y := ToyodaGroup.ext <| by simp [sub_add_cancel]
  right_inv x := by
    dsimp only
    have h : ToyodaGroup.ofVal (e := e) (e * (ToyodaGroup.ofVal (e := e)
        (ldiv e (x + ToyodaGroup.ofVal (e := e) (e * (e * e))).val)).val) =
        x + ToyodaGroup.ofVal (e := e) (e * (e * e)) :=
      ToyodaGroup.ext (mul_ldiv_cancel e _)
    rw [h, add_sub_cancel_right]
  map_add' a b := by exact toyodaRightMap_add e a b

@[simp, grind =] theorem toyodaLeftAut_apply (x : ToyodaGroup Q e) :
    toyodaLeftAut e x =
      ToyodaGroup.ofVal (e := e) (x.val * e) - ToyodaGroup.ofVal (e := e) ((e * e) * e) := rfl

@[simp, grind =] theorem toyodaRightAut_apply (y : ToyodaGroup Q e) :
    toyodaRightAut e y =
      ToyodaGroup.ofVal (e := e) (e * y.val) - ToyodaGroup.ofVal (e := e) (e * (e * e)) := rfl

/-- Canonical multiplicative isomorphism `Q ≃* Affine (ToyodaGroup Q e) φ ψ z` representing a
medial quasigroup around `e : Q`. -/
def toyodaEquiv :
    Q ≃* Affine (ToyodaGroup Q e) (toyodaLeftAut e) (toyodaRightAut e) (toyodaConst e) where
  toFun x := Affine.ofVal (ToyodaGroup.ofVal (e := e) x)
  invFun y := y.val.val
  left_inv _ := rfl
  right_inv y := Affine.ext (ToyodaGroup.ofVal_val y.val)
  map_mul' u v := Affine.ext <| by
    dsimp only
    rw [Affine.val_mul]
    simp only [toyodaLeftAut_apply, toyodaRightAut_apply, toyodaConst_def,
      ToyodaGroup.ofVal_mul_eq_add e u v]
    abel

@[simp, grind =] theorem toyodaEquiv_apply (x : Q) :
    toyodaEquiv e x = Affine.ofVal (ToyodaGroup.ofVal (e := e) x) := rfl

@[simp, grind =] theorem toyodaEquiv_symm_apply
    (y : Affine (ToyodaGroup Q e) (toyodaLeftAut e) (toyodaRightAut e) (toyodaConst e)) :
    (toyodaEquiv e).symm y = y.val.val := rfl

/-- The Toyoda automorphisms `toyodaLeftAut e` and `toyodaRightAut e` commute pointwise. -/
theorem toyodaLeftAut_commute (a : ToyodaGroup Q e) :
    toyodaLeftAut e (toyodaRightAut e a) = toyodaRightAut e (toyodaLeftAut e a) :=
  (medial_affine_iff (toyodaLeftAut e) (toyodaRightAut e) (toyodaConst e)).mp
    (Medial.of_mulEquiv (toyodaEquiv e)) a

end BruckMurdochToyoda

/-- **Bruck--Murdoch--Toyoda Theorem**: every nonempty medial quasigroup `Q` is isomorphic to an
affine quasigroup `Quasigroup.Affine A φ ψ z` (`x * y = φ x + ψ y + z`) over an additive
commutative group `A` in the same universe, with commuting automorphisms `φ, ψ : AddAut A`. -/
theorem exists_affine_of_medial (Q : Type u) [Quasigroup Q] [Medial Q] [Nonempty Q] :
    ∃ (A : Type u) (_ : AddCommGroup A) (φ ψ : AddAut A) (z : A),
      (∀ a : A, φ (ψ a) = ψ (φ a)) ∧ Nonempty (Q ≃* Affine A φ ψ z) := by
  obtain ⟨e⟩ := ‹Nonempty Q›
  exact ⟨ToyodaGroup Q e, inferInstance, toyodaLeftAut e, toyodaRightAut e, toyodaConst e,
    toyodaLeftAut_commute e, ⟨toyodaEquiv e⟩⟩

/-- Sharpness of `[Nonempty Q]` in `Quasigroup.exists_affine_of_medial`: `PEmpty` is a medial
quasigroup, yet no affine quasigroup `Quasigroup.Affine A φ ψ z` can be isomorphic to `PEmpty`
because every additive group contains `0`. -/
theorem not_exists_affine_pempty :
    ¬ ∃ (A : Type u) (_ : AddCommGroup A) (φ ψ : AddAut A) (z : A),
      Nonempty (PEmpty.{v + 1} ≃* Affine A φ ψ z) := by
  rintro ⟨A, _, φ, ψ, z, ⟨e⟩⟩
  exact (e.symm (.ofVal 0)).elim

end Quasigroup

end
