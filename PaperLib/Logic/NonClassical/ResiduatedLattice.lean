module

public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.Completion
public import Mathlib.Order.Lattice.Congruence

/-!
# Residuated Lattices, Congruence Filters, and Dedekind–MacNeille Completion

This module develops the algebraic semantics of substructural logics via residuated and commutative
residuated lattices, their equational characterization and supremum preservation, the Blok–Pigozzi
order isomorphism between residuated-lattice congruences and normal deductive filters, and the
Dedekind–MacNeille completion of commutative residuated lattices into commutative unital quantales.

## Main declarations

- `ResiduatedLattice`, `CommResiduatedLattice`, `CommResiduatedLattice.toResiduatedLattice`,
  `ResiduatedLattice.biresid`, `ResiduatedLattice.negTrunc`, `ResiduatedLattice.leftConj`,
  `ResiduatedLattice.rightConj`.
- `ResiduatedLattice.residuation_iff_equational`, `ResiduatedLattice.ofEquational`,
  `ResiduatedLattice.isLUB_image_mul_left`, `ResiduatedLattice.isLUB_image_mul_right`,
  `ResiduatedLattice.mul_sup`, `ResiduatedLattice.sup_mul`.
- `NormalDeductiveFilter`, `ResiduatedCon`, `ResiduatedCon.toFilter`,
  `NormalDeductiveFilter.toCon`, `residuatedConOrderIso`.
- `DedekindCut.instCommMonoid`, `DedekindCut.instCommResiduatedLattice`,
  `DedekindCut.instIsQuantale`, `DedekindCut.principal_one`, `DedekindCut.principal_mul`,
  `DedekindCut.principal_himp`, `IsLUB.dedekindCut_principal`, `IsGLB.dedekindCut_principal`.
- `Multiplicative.instCommResiduatedLatticeInt`, `Multiplicative.exists_mul_self_ne_int`,
  `Multiplicative.bot_ne_top_normalDeductiveFilter`,
  `ResiduatedLattice.exists_nontrivial_commResiduatedLattice_and_nonresiduated`.

## References

* Willem J. Blok and Don Pigozzi (1989), Algebraizable Logics (Memoirs of the AMS 396),
  referenced only in prose without citation details.
* Morgan Ward and R. P. Dilworth (1939), Residuated lattices, Transactions of the AMS 45(3),
  335-354, missing classical origin citation for residuated lattices.
-/

public section

/-! ### Section 1: Residuated Lattices, Commutative Specialization, and Truncated Conjugates -/

/-- A commutative residuated lattice is a lattice and commutative monoid equipped with `⇨` (`HImp`)
satisfying `x * y ≤ z ↔ y ≤ x ⇨ z`. -/
class CommResiduatedLattice (L : Type*) extends Lattice L, CommMonoid L, HImp L where
  /-- Commutative residuation law: `x * y ≤ z` if and only if `y ≤ x ⇨ z`. -/
  mul_le_iff_le_himp {x y z : L} : x * y ≤ z ↔ y ≤ x ⇨ z

namespace CommResiduatedLattice
variable {L : Type*} [CommResiduatedLattice L]

/-- Every commutative residuated lattice is a residuated lattice with `ldiv x z = x ⇨ z` and
`rdiv z y = y ⇨ z`. -/
instance (priority := 100) toResiduatedLattice : ResiduatedLattice L where
  ldiv x z := x ⇨ z
  rdiv z y := y ⇨ z
  mul_le_iff_le_rdiv _ _ _ := by rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]
  mul_le_iff_le_ldiv _ _ _ := CommResiduatedLattice.mul_le_iff_le_himp

/-- In a commutative residuated lattice, left division `ldiv x z` coincides with `x ⇨ z`. -/
@[simp, grind =] lemma ldiv_eq_himp (x z : L) : ldiv x z = x ⇨ z := by rfl

/-- In a commutative residuated lattice, right division `rdiv z y` coincides with `y ⇨ z`. -/
@[simp, grind =] lemma rdiv_eq_himp (z y : L) : rdiv z y = y ⇨ z := by rfl

/-- Left modus ponens `x * (x ⇨ z) ≤ z` in a commutative residuated lattice. -/
theorem mul_himp_le (x z : L) : x * (x ⇨ z) ≤ z := mul_le_iff_le_himp.mpr le_rfl

/-- Right modus ponens `(x ⇨ z) * x ≤ z` in a commutative residuated lattice. -/
theorem himp_mul_le (x z : L) : (x ⇨ z) * x ≤ z := mul_comm (x ⇨ z) x ▸ mul_himp_le x z

/-- Unit inequality `y ≤ x ⇨ (x * y)` for commutative residuation. -/
theorem le_himp_mul (x y : L) : y ≤ x ⇨ (x * y) := mul_le_iff_le_himp.mp le_rfl

/-- Left identity law `1 ⇨ x = x` in a commutative residuated lattice. -/
@[simp, grind =] theorem one_himp (x : L) : (1 : L) ⇨ x = x :=
  le_antisymm (by simpa using mul_himp_le 1 x) (by simpa using le_himp_mul 1 x)

/-- Characterization of `x ≤ y` via `1 ≤ x ⇨ y` in a commutative residuated lattice. -/
@[simp, grind =] theorem one_le_himp_iff {x y : L} : 1 ≤ x ⇨ y ↔ x ≤ y := by
  rw [← mul_le_iff_le_himp, mul_one]

/-- Reflexivity inequality `1 ≤ x ⇨ x` in a commutative residuated lattice. -/
theorem himp_self_ge_one (x : L) : 1 ≤ x ⇨ x := one_le_himp_iff.mpr le_rfl

end CommResiduatedLattice

namespace ResiduatedLattice
section Calculus
variable {L : Type*} [ResiduatedLattice L]

/-- Left multiplication `(x * ·)` and left division `ldiv x` form a Galois connection. -/
theorem gc_mul_ldiv (x : L) : GaloisConnection (x * ·) (ldiv x) := galoisConnection_mul_left x

/-- Right multiplication `(· * y)` and right division `(rdiv · y)` form a Galois connection. -/
theorem gc_mul_rdiv (y : L) : GaloisConnection (· * y) (rdiv · y) := galoisConnection_mul_right y

/-- Left multiplication in a residuated lattice is order-preserving. -/
instance instMulLeftMono : MulLeftMono L := ⟨fun x _ _ h ↦ (gc_mul_ldiv x).monotone_l h⟩

/-- Right multiplication in a residuated lattice is order-preserving. -/
instance instMulRightMono : MulRightMono L := ⟨fun y _ _ h ↦ (gc_mul_rdiv y).monotone_l h⟩

/-- Monotonicity of multiplication in both arguments in a residuated lattice. -/
theorem mul_mono {w x y z : L} (hwx : w ≤ x) (hyz : y ≤ z) : w * y ≤ x * z :=
  ((gc_mul_rdiv y).monotone_l hwx).trans ((gc_mul_ldiv x).monotone_l hyz)

/-- The monoid unit lies below every self-left-residual `ldiv x x`. -/
theorem ldiv_self_ge_one (x : L) : 1 ≤ ldiv x x := one_le_ldiv_iff.mpr le_rfl

/-- The monoid unit lies below every self-right-residual `rdiv x x`. -/
theorem rdiv_self_ge_one (x : L) : 1 ≤ rdiv x x := one_le_rdiv_iff.mpr le_rfl

/-- Left bi-residuation `x ⇔ y := ldiv x y ⊓ ldiv y x` in a residuated lattice. -/
def biresid (x y : L) : L := ldiv x y ⊓ ldiv y x

/-- Definitional unfolding of `ResiduatedLattice.biresid`. -/
theorem biresid_def (x y : L) : biresid x y = ldiv x y ⊓ ldiv y x := by rfl

/-- Symmetry of left bi-residuation. -/
theorem biresid_comm (x y : L) : biresid x y = biresid y x := inf_comm _ _

/-- Characterization of `x = y` via `1 ≤ biresid x y`. -/
@[simp, grind =] theorem one_le_biresid_iff {x y : L} : 1 ≤ biresid x y ↔ x = y := by
  rw [biresid_def, le_inf_iff, one_le_ldiv_iff, one_le_ldiv_iff, le_antisymm_iff]

/-- Reflexivity inequality `1 ≤ biresid x x`. -/
theorem one_le_biresid_self (x : L) : 1 ≤ biresid x x := one_le_biresid_iff.mpr rfl

/-- Truncating `biresid x x` at `1` yields `1`. -/
theorem biresid_self_inf_one (x : L) : biresid x x ⊓ 1 = 1 :=
  inf_eq_right.mpr (one_le_biresid_self x)

/-- Left cancellation inequality `x * biresid x y ≤ y`. -/
theorem mul_biresid_le_right (x y : L) : x * biresid x y ≤ y :=
  (mul_mono le_rfl inf_le_left).trans (mul_ldiv_le x y)

/-- Symmetric cancellation inequality `y * biresid x y ≤ x`. -/
theorem mul_biresid_le_left (x y : L) : y * biresid x y ≤ x :=
  (mul_mono le_rfl inf_le_right).trans (mul_ldiv_le y x)

/-- Negative-cone truncation `negTrunc x := x ⊓ 1` in a residuated lattice. -/
def negTrunc (x : L) : L := x ⊓ 1

/-- Definitional unfolding of `ResiduatedLattice.negTrunc`. -/
theorem negTrunc_def (x : L) : negTrunc x = x ⊓ 1 := by rfl

/-- Negative-cone truncation fixes the monoid identity `1`. -/
@[simp, grind =] theorem negTrunc_one : negTrunc (1 : L) = 1 := inf_idem 1

/-- Negative-cone truncation is idempotent. -/
@[simp, grind =] theorem negTrunc_idem (x : L) : negTrunc (negTrunc x) = negTrunc x := by
  simp [negTrunc_def]

/-- Negative-cone truncation `negTrunc x` lies below `x`. -/
theorem negTrunc_le_self (x : L) : negTrunc x ≤ x := inf_le_left

/-- Negative-cone truncation `negTrunc x` lies below `1`. -/
theorem negTrunc_le_one (x : L) : negTrunc x ≤ 1 := inf_le_right

/-- Characterization of `negTrunc x = x` as `x ≤ 1`. -/
@[simp] theorem negTrunc_eq_self_iff {x : L} : negTrunc x = x ↔ x ≤ 1 := inf_eq_left

/-- Characterization of `negTrunc x = 1` as `1 ≤ x`. -/
@[simp] theorem negTrunc_eq_one_iff {x : L} : negTrunc x = 1 ↔ 1 ≤ x := inf_eq_right

/-- Negative-cone truncation distributes over binary meets. -/
@[simp, grind =] theorem negTrunc_inf (x y : L) : negTrunc (x ⊓ y) = negTrunc x ⊓ negTrunc y := by
  simp [negTrunc_def, inf_inf_distrib_right]

/-- Negative-cone truncation is order-preserving. -/
theorem negTrunc_mono : Monotone (negTrunc : L → L) := fun _ _ h ↦ inf_le_inf_right 1 h

/-- Left truncated conjugate `leftConj a x := ldiv a (x * a) ⊓ 1`. -/
def leftConj (a x : L) : L := ldiv a (x * a) ⊓ 1

/-- Right truncated conjugate `rightConj a x := rdiv (a * x) a ⊓ 1`. -/
def rightConj (a x : L) : L := rdiv (a * x) a ⊓ 1

/-- Definitional unfolding of `ResiduatedLattice.leftConj`. -/
theorem leftConj_def (a x : L) : leftConj a x = ldiv a (x * a) ⊓ 1 := by rfl

/-- Definitional unfolding of `ResiduatedLattice.rightConj`. -/
theorem rightConj_def (a x : L) : rightConj a x = rdiv (a * x) a ⊓ 1 := by rfl

/-- Left truncated conjugation fixes `1`. -/
@[simp, grind =] theorem leftConj_one_right (a : L) : leftConj a 1 = 1 := by
  rw [leftConj_def, one_mul]; exact inf_eq_right.mpr (ldiv_self_ge_one a)

/-- Left truncated conjugation by `1` is negative-cone truncation `x ⊓ 1`. -/
@[simp, grind =] theorem leftConj_one_left (x : L) : leftConj 1 x = x ⊓ 1 := by
  rw [leftConj_def, mul_one, ldiv_one_left]

/-- Right truncated conjugation fixes `1`. -/
@[simp, grind =] theorem rightConj_one_right (a : L) : rightConj a 1 = 1 := by
  rw [rightConj_def, mul_one]; exact inf_eq_right.mpr (rdiv_self_ge_one a)

/-- Right truncated conjugation by `1` is negative-cone truncation `x ⊓ 1`. -/
@[simp, grind =] theorem rightConj_one_left (x : L) : rightConj 1 x = x ⊓ 1 := by
  rw [rightConj_def, one_mul, rdiv_one_right]

/-- Every left truncated conjugate lies below `1`. -/
theorem leftConj_le_one (a x : L) : leftConj a x ≤ 1 := inf_le_right

/-- Every right truncated conjugate lies below `1`. -/
theorem rightConj_le_one (a x : L) : rightConj a x ≤ 1 := inf_le_right

/-- Left truncated conjugation `leftConj a` is monotone in its second argument. -/
theorem leftConj_mono (a : L) : Monotone (leftConj a) :=
  fun _ _ h ↦ inf_le_inf_right 1 (ldiv_mono_right a (mul_mono h le_rfl))

/-- Right truncated conjugation `rightConj a` is monotone in its second argument. -/
theorem rightConj_mono (a : L) : Monotone (rightConj a) :=
  fun _ _ h ↦ inf_le_inf_right 1 (rdiv_mono_left (mul_mono le_rfl h) a)

/-- Key left conjugate cancellation inequality: `a * leftConj a x ≤ x * a`. -/
theorem mul_leftConj_le (a x : L) : a * leftConj a x ≤ x * a :=
  (mul_mono le_rfl inf_le_left).trans (mul_ldiv_le a (x * a))

/-- Key right conjugate cancellation inequality: `rightConj a x * a ≤ a * x`. -/
theorem rightConj_mul_le (a x : L) : rightConj a x * a ≤ a * x :=
  (mul_mono inf_le_left le_rfl).trans (rdiv_mul_le a (a * x))
end Calculus

/-! ### Section 2: Equational Characterization and Preservation of Existing Suprema -/

section EquationalAndSuprema

private lemma galoisConnection_iff_equational {L : Type*} [Lattice L] (f g : L → L) :
    GaloisConnection f g ↔
      (∀ y z : L, f (g z ⊓ y) ≤ z) ∧ (∀ y z : L, y ≤ g (f y ⊔ z)) where
  mp hgc := ⟨fun y z ↦ (hgc _ _).mpr inf_le_left, fun y z ↦ (hgc _ _).mp le_sup_left⟩
  mpr := by
    rintro ⟨h₁, h₂⟩ y z
    have hcou : ∀ w : L, f (g w) ≤ w := fun w ↦ by simpa using h₁ (g w) w
    have hunit : ∀ w : L, w ≤ g (f w) := fun w ↦ by simpa using h₂ w (f w)
    have hg : Monotone g := fun z₁ z₂ hz ↦ by
      simpa [sup_eq_right.mpr ((hcou z₁).trans hz)] using h₂ (g z₁) z₂
    have hf : Monotone f := fun y₁ y₂ hy ↦ by
      simpa [inf_eq_right.mpr (hy.trans (hunit y₂))] using h₁ y₁ (f y₂)
    exact ⟨fun h ↦ (hunit y).trans (hg h), fun h ↦ (hf h).trans (hcou z)⟩

/-- Equational characterization of residuated lattices: on a lattice-ordered monoid `L` equipped
with binary operations `ldiv` and `rdiv`, the left and right residuation equivalences hold if and
only if the four lattice-monoid inequalities hold universally. -/
theorem residuation_iff_equational {L : Type*} [Lattice L] [Monoid L] (ldiv rdiv : L → L → L) :
    (∀ x y z : L, (x * y ≤ z ↔ y ≤ ldiv x z) ∧ (x * y ≤ z ↔ x ≤ rdiv z y)) ↔
      (∀ x y z : L, x * (ldiv x z ⊓ y) ≤ z) ∧ (∀ x y z : L, y ≤ ldiv x (x * y ⊔ z)) ∧
        (∀ x y z : L, (rdiv z y ⊓ x) * y ≤ z) ∧ (∀ x y z : L, x ≤ rdiv (x * y ⊔ z) y) := by
  have hleft : (∀ x : L, GaloisConnection (x * ·) (ldiv x)) ↔
      (∀ x y z : L, x * (ldiv x z ⊓ y) ≤ z) ∧ (∀ x y z : L, y ≤ ldiv x (x * y ⊔ z)) := by
    simp_rw [galoisConnection_iff_equational, forall_and]
  have hright : (∀ y : L, GaloisConnection (· * y) (rdiv · y)) ↔
      (∀ x y z : L, (rdiv z y ⊓ x) * y ≤ z) ∧ (∀ x y z : L, x ≤ rdiv (x * y ⊔ z) y) := by
    rw [forall_congr' fun y ↦ galoisConnection_iff_equational (· * y) (rdiv · y), forall_and]
    exact and_congr ⟨fun h x y z ↦ h y x z, fun h y x z ↦ h x y z⟩
      ⟨fun h x y z ↦ h y x z, fun h y x z ↦ h x y z⟩
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, h₃, h₄⟩ x y z ↦
    ⟨hleft.mpr ⟨h₁, h₂⟩ x y z, hright.mpr ⟨h₃, h₄⟩ y x z⟩⟩
  exact ⟨(hleft.mp fun x y z ↦ (h x y z).1).1, (hleft.mp fun x y z ↦ (h x y z).1).2,
    (hright.mp fun y x z ↦ (h x y z).2).1, (hright.mp fun y x z ↦ (h x y z).2).2⟩

/-- Construct a `ResiduatedLattice` structure from a lattice, a monoid, binary operations `ldiv`
and `rdiv`, and the four equational residuation inequalities. -/
@[instance_reducible]
def ofEquational {L : Type*} [Lattice L] [Monoid L] (ldiv rdiv : L → L → L)
    (h₁ : ∀ x y z : L, x * (ldiv x z ⊓ y) ≤ z) (h₂ : ∀ x y z : L, y ≤ ldiv x (x * y ⊔ z))
    (h₃ : ∀ x y z : L, (rdiv z y ⊓ x) * y ≤ z) (h₄ : ∀ x y z : L, x ≤ rdiv (x * y ⊔ z) y) :
    ResiduatedLattice L where
  ldiv := ldiv
  rdiv := rdiv
  mul_le_iff_le_rdiv x y z :=
    ((residuation_iff_equational ldiv rdiv).mpr ⟨h₁, h₂, h₃, h₄⟩ x y z).2
  mul_le_iff_le_ldiv x y z :=
    ((residuation_iff_equational ldiv rdiv).mpr ⟨h₁, h₂, h₃, h₄⟩ x y z).1

variable {L : Type*} [ResiduatedLattice L]

/-- Left multiplication in a residuated lattice preserves all existing least upper bounds. -/
theorem isLUB_image_mul_left {S : Set L} {s : L} (hS : IsLUB S s) (x : L) :
    IsLUB ((x * ·) '' S) (x * s) := (gc_mul_ldiv x).isLUB_l_image hS

/-- Right multiplication in a residuated lattice preserves all existing least upper bounds. -/
theorem isLUB_image_mul_right {S : Set L} {s : L} (hS : IsLUB S s) (x : L) :
    IsLUB ((· * x) '' S) (s * x) := (gc_mul_rdiv x).isLUB_l_image hS
end EquationalAndSuprema
end ResiduatedLattice

/-! ### Section 3: Blok–Pigozzi Isomorphism Between Congruences and Normal Deductive Filters -/

/-- A normal deductive filter of a residuated lattice `L` is an upward-closed subset containing `1`
and closed under `*`, `⊓`, `leftConj`, and `rightConj`. -/
structure NormalDeductiveFilter (L : Type*) [ResiduatedLattice L] where
  /-- The underlying set of elements of the filter. -/
  carrier : Set L
  /-- The monoid identity `1` belongs to the filter. -/
  one_mem' : (1 : L) ∈ carrier
  /-- Upward closure: if `x ∈ carrier` and `x ≤ y`, then `y ∈ carrier`. -/
  mem_of_le' : ∀ {x y : L}, x ∈ carrier → x ≤ y → y ∈ carrier
  /-- Multiplicative closure: if `x, y ∈ carrier`, then `x * y ∈ carrier`. -/
  mul_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Lattice-meet closure: if `x, y ∈ carrier`, then `x ⊓ y ∈ carrier`. -/
  inf_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier
  /-- Left conjugate normality: if `x ∈ carrier`, then `leftConj a x ∈ carrier` for every `a`. -/
  leftConj_mem' : ∀ (a : L) {x : L}, x ∈ carrier → ResiduatedLattice.leftConj a x ∈ carrier
  /-- Right conjugate normality: if `x ∈ carrier`, then `rightConj a x ∈ carrier` for every `a`. -/
  rightConj_mem' : ∀ (a : L) {x : L}, x ∈ carrier → ResiduatedLattice.rightConj a x ∈ carrier

namespace NormalDeductiveFilter
variable {L : Type*} [ResiduatedLattice L]

/-- Coercion of a normal deductive filter to its underlying set. -/
instance instSetLike : SetLike (NormalDeductiveFilter L) L where
  coe F := F.carrier
  coe_injective | ⟨_, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, rfl => rfl

/-- Normal deductive filters are partially ordered by set inclusion `F ≤ G ↔ (F : Set L) ⊆ G`. -/
instance instPartialOrder : PartialOrder (NormalDeductiveFilter L) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Order on `NormalDeductiveFilter L` is inclusion of underlying sets. -/
theorem le_def {F G : NormalDeductiveFilter L} : F ≤ G ↔ (F : Set L) ⊆ G := Iff.rfl

/-- Two normal deductive filters are equal iff they have the same elements. -/
@[ext] theorem ext {F G : NormalDeductiveFilter L} (h : ∀ x, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

/-- Membership in `F.carrier` coincides with membership in `F`. -/
@[simp] theorem mem_carrier {F : NormalDeductiveFilter L} {x : L} : x ∈ F.carrier ↔ x ∈ F := Iff.rfl

/-- Membership in a constructed normal deductive filter coincides with membership in its carrier. -/
@[simp] theorem mem_mk {s : Set L} {h₁ h₂ h₃ h₄ h₅ h₆} {x : L} :
    x ∈ (⟨s, h₁, h₂, h₃, h₄, h₅, h₆⟩ : NormalDeductiveFilter L) ↔ x ∈ s := Iff.rfl

/-- Every normal deductive filter contains `1`. -/
@[simp] theorem one_mem (F : NormalDeductiveFilter L) : (1 : L) ∈ F := F.one_mem'

/-- Normal deductive filters are upward closed. -/
theorem mem_of_le (F : NormalDeductiveFilter L) {x y : L} (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F :=
  F.mem_of_le' hx hxy

/-- Normal deductive filters are closed under multiplication `*`. -/
theorem mul_mem (F : NormalDeductiveFilter L) {x y : L} (hx : x ∈ F) (hy : y ∈ F) : x * y ∈ F :=
  F.mul_mem' hx hy

/-- Normal deductive filters are closed under binary meets `⊓`. -/
theorem inf_mem (F : NormalDeductiveFilter L) {x y : L} (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  F.inf_mem' hx hy

/-- Normal deductive filters are closed under left truncated conjugation. -/
theorem leftConj_mem (F : NormalDeductiveFilter L) (a : L) {x : L} (hx : x ∈ F) :
    ResiduatedLattice.leftConj a x ∈ F := F.leftConj_mem' a hx

/-- Normal deductive filters are closed under right truncated conjugation. -/
theorem rightConj_mem (F : NormalDeductiveFilter L) (a : L) {x : L} (hx : x ∈ F) :
    ResiduatedLattice.rightConj a x ∈ F := F.rightConj_mem' a hx

/-- An element belongs to a normal deductive filter iff its truncation `x ⊓ 1` does. -/
@[simp, grind =] theorem inf_one_mem_iff (F : NormalDeductiveFilter L) {x : L} :
    x ⊓ 1 ∈ F ↔ x ∈ F :=
  ⟨fun h ↦ F.mem_of_le h inf_le_left, fun h ↦ F.inf_mem h F.one_mem⟩

/-- An element belongs to a normal deductive filter iff `negTrunc x` does. -/
@[simp, grind =] theorem negTrunc_mem_iff (F : NormalDeductiveFilter L) {x : L} :
    ResiduatedLattice.negTrunc x ∈ F ↔ x ∈ F := F.inf_one_mem_iff

/-- Left detachment (modus ponens) for normal deductive filters. -/
theorem mem_of_ldiv_mem (F : NormalDeductiveFilter L) {x y : L}
    (hx : x ∈ F) (hxy : ldiv x y ∈ F) : y ∈ F :=
  F.mem_of_le (F.mul_mem hx hxy) (ResiduatedLattice.mul_ldiv_le x y)

/-- Right detachment for normal deductive filters. -/
theorem mem_of_rdiv_mem (F : NormalDeductiveFilter L) {x y : L}
    (hx : x ∈ F) (hyx : rdiv y x ∈ F) : y ∈ F :=
  F.mem_of_le (F.mul_mem hyx hx) (ResiduatedLattice.rdiv_mul_le x y)

/-- The least normal deductive filter is the positive cone `{x : L | 1 ≤ x}`. -/
instance instOrderBot : OrderBot (NormalDeductiveFilter L) where
  bot :=
    { carrier := {x : L | 1 ≤ x}
      one_mem' := le_rfl
      mem_of_le' := fun hx hxy ↦ hx.trans hxy
      mul_mem' := fun hx hy ↦ by simpa using ResiduatedLattice.mul_mono hx hy
      inf_mem' := fun hx hy ↦ le_inf hx hy
      leftConj_mem' := fun a _ hx ↦ by
        simpa [ResiduatedLattice.leftConj_one_right] using ResiduatedLattice.leftConj_mono a hx
      rightConj_mem' := fun a _ hx ↦ by
        simpa [ResiduatedLattice.rightConj_one_right] using ResiduatedLattice.rightConj_mono a hx }
  bot_le F _ hx := F.mem_of_le F.one_mem hx

/-- Membership in the least normal deductive filter `⊥` is `1 ≤ x`. -/
@[simp, grind =] theorem mem_bot {x : L} : x ∈ (⊥ : NormalDeductiveFilter L) ↔ 1 ≤ x := Iff.rfl

/-- Underlying set of the least normal deductive filter `⊥`. -/
@[simp, grind =] theorem coe_bot : ((⊥ : NormalDeductiveFilter L) : Set L) = {x : L | 1 ≤ x} :=
  by rfl

/-- The greatest normal deductive filter is the improper filter `Set.univ`. -/
instance instOrderTop : OrderTop (NormalDeductiveFilter L) where
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  le_top _ _ _ := trivial

/-- Every element belongs to the top normal deductive filter `⊤`. -/
@[simp] theorem mem_top (x : L) : x ∈ (⊤ : NormalDeductiveFilter L) := trivial

/-- Underlying set of the top normal deductive filter `⊤` is `Set.univ`. -/
@[simp, grind =] theorem coe_top : ((⊤ : NormalDeductiveFilter L) : Set L) = Set.univ := by rfl

end NormalDeductiveFilter

/-- A congruence relation on a residuated lattice `L` is a lattice congruence (`LatticeCon L`) that
additionally respects `*`, `ldiv`, and `rdiv`. -/
structure ResiduatedCon (L : Type*) [ResiduatedLattice L] extends LatticeCon L where
  /-- Compatibility of the congruence with multiplication `*`. -/
  mul' : ∀ {w x y z : L}, r w x → r y z → r (w * y) (x * z)
  /-- Compatibility of the congruence with left division `ldiv`. -/
  ldiv' : ∀ {w x y z : L},
    r w x → r y z → r (ldiv w y) (ldiv x z)
  /-- Compatibility of the congruence with right division `rdiv`. -/
  rdiv' : ∀ {w x y z : L},
    r w x → r y z → r (rdiv w y) (rdiv x z)

namespace ResiduatedCon
variable {L : Type*} [ResiduatedLattice L]

/-- Two residuated-lattice congruences are equal iff their underlying relations agree. -/
@[ext] theorem ext {c₁ c₂ : ResiduatedCon L} (h : ∀ x y, c₁.r x y ↔ c₂.r x y) : c₁ = c₂ := by
  obtain ⟨⟨s₁, _, _⟩, _, _, _⟩ := c₁; obtain ⟨⟨s₂, _, _⟩, _, _, _⟩ := c₂
  congr; exact Setoid.ext h

/-- Residuated-lattice congruences are ordered by relational refinement. -/
instance instPartialOrder : PartialOrder (ResiduatedCon L) where
  le c₁ c₂ := ∀ ⦃x y : L⦄, c₁.r x y → c₂.r x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨@h₁ _ _, @h₂ _ _⟩

/-- Order on `ResiduatedCon L` is pointwise implication of the underlying relations. -/
theorem le_def {c₁ c₂ : ResiduatedCon L} : c₁ ≤ c₂ ↔ ∀ ⦃x y : L⦄, c₁.r x y → c₂.r x y := Iff.rfl

/-- Reflexivity of a residuated-lattice congruence `c`. -/
theorem refl (c : ResiduatedCon L) (x : L) : c.r x x := c.iseqv.refl x

/-- Symmetry of a residuated-lattice congruence `c`. -/
theorem symm (c : ResiduatedCon L) {x y : L} (h : c.r x y) : c.r y x := c.iseqv.symm h

/-- Equivalence form of symmetry for a residuated-lattice congruence `c`. -/
theorem r_comm (c : ResiduatedCon L) {x y : L} : c.r x y ↔ c.r y x := ⟨c.symm, c.symm⟩

/-- Transitivity of a residuated-lattice congruence `c`. -/
theorem trans (c : ResiduatedCon L) {x y z : L} (hxy : c.r x y) (hyz : c.r y z) : c.r x z :=
  c.iseqv.trans hxy hyz

/-- Compatibility of a residuated-lattice congruence `c` with multiplication `*`. -/
theorem mul (c : ResiduatedCon L) {w x y z : L} (h₁ : c.r w x) (h₂ : c.r y z) :
    c.r (w * y) (x * z) := c.mul' h₁ h₂

/-- Compatibility of a residuated-lattice congruence `c` with left division `ldiv`. -/
theorem ldiv (c : ResiduatedCon L) {w x y z : L} (h₁ : c.r w x) (h₂ : c.r y z) :
    c.r (ResiduatedLatticeOps.ldiv w y) (ResiduatedLatticeOps.ldiv x z) := c.ldiv' h₁ h₂

/-- Compatibility of a residuated-lattice congruence `c` with right division `rdiv`. -/
theorem rdiv (c : ResiduatedCon L) {w x y z : L} (h₁ : c.r w x) (h₂ : c.r y z) :
    c.r (ResiduatedLatticeOps.rdiv w y) (ResiduatedLatticeOps.rdiv x z) := c.rdiv' h₁ h₂

/-- Compatibility of a residuated-lattice congruence `c` with bi-residuation `biresid`. -/
theorem biresid (c : ResiduatedCon L) {w x y z : L} (h₁ : c.r w x) (h₂ : c.r y z) :
    c.r (ResiduatedLattice.biresid w y) (ResiduatedLattice.biresid x z) :=
  c.inf (c.ldiv h₁ h₂) (c.ldiv h₂ h₁)

/-- Two elements are congruent modulo `c` if and only if their truncated bi-residuation is
congruent to `1`. -/
@[simp] theorem r_biresid_inf_one_iff (c : ResiduatedCon L) {x y : L} :
    c.r (ResiduatedLattice.biresid x y ⊓ 1) 1 ↔ c.r x y where
  mp hd := by
    let d := ResiduatedLattice.biresid x y ⊓ 1
    have hxd : x * d ⊔ y = y := sup_eq_right.mpr ((ResiduatedLattice.mul_mono le_rfl
      inf_le_left).trans (ResiduatedLattice.mul_biresid_le_right x y))
    have hyd : x ⊔ y * d = x := sup_eq_left.mpr ((ResiduatedLattice.mul_mono le_rfl
      inf_le_left).trans (ResiduatedLattice.mul_biresid_le_left x y))
    have hx : c.r x (x * d) := c.symm (by simpa [d] using c.mul (c.refl x) hd)
    have hy : c.r y (y * d) := c.symm (by simpa [d] using c.mul (c.refl y) hd)
    exact c.trans (c.symm (by simpa [hyd] using c.sup (c.refl x) hy))
      (by simpa [hxd] using c.sup hx (c.refl y))
  mpr hxy := by
    simpa [ResiduatedLattice.biresid_self_inf_one] using
      c.inf (c.biresid (c.refl x) (c.symm hxy)) (c.refl 1)

private lemma mem_toFilter_of_le (c : ResiduatedCon L) {x y : L}
    (hx : c.r (x ⊓ 1) 1) (hxy : x ≤ y) : c.r (y ⊓ 1) 1 := by
  simpa [sup_eq_left.mpr (inf_le_inf_right 1 hxy), sup_eq_right.mpr (inf_le_right : y ⊓ 1 ≤ 1)]
    using c.sup (c.refl (y ⊓ 1)) hx

private lemma mem_toFilter_of_r_one (c : ResiduatedCon L) {u y : L}
    (hu1 : u ≤ 1) (hur : c.r u 1) (huy : u ≤ y) : c.r (y ⊓ 1) 1 :=
  mem_toFilter_of_le c (by rwa [inf_eq_left.mpr hu1]) huy

/-- The normal deductive filter `{x : L | c.r (x ⊓ 1) 1}` associated to a congruence `c`. -/
def toFilter (c : ResiduatedCon L) : NormalDeductiveFilter L where
  carrier := {x : L | c.r (x ⊓ 1) 1}
  one_mem' := by simp
  mem_of_le' hx hxy := mem_toFilter_of_le c hx hxy
  mul_mem' {x y} hx hy :=
    mem_toFilter_of_r_one c
      (by simpa using ResiduatedLattice.mul_mono (inf_le_right : x ⊓ 1 ≤ 1) inf_le_right)
      (by simpa using c.mul hx hy) (ResiduatedLattice.mul_mono inf_le_left inf_le_left)
  inf_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq, inf_inf_distrib_right]; simpa using c.inf hx hy
  leftConj_mem' a {x} hx :=
    mem_toFilter_of_r_one c (ResiduatedLattice.leftConj_le_one a (x ⊓ 1))
      (by have h := c.inf (c.ldiv (c.refl a) (by simpa using c.mul hx (c.refl a))) (c.refl 1)
          rwa [← ResiduatedLattice.leftConj_def,
            inf_eq_right.mpr (ResiduatedLattice.ldiv_self_ge_one a)] at h)
      (ResiduatedLattice.leftConj_mono a inf_le_left)
  rightConj_mem' a {x} hx :=
    mem_toFilter_of_r_one c (ResiduatedLattice.rightConj_le_one a (x ⊓ 1))
      (by have h := c.inf (c.rdiv (by simpa using c.mul (c.refl a) hx) (c.refl a)) (c.refl 1)
          rwa [← ResiduatedLattice.rightConj_def,
            inf_eq_right.mpr (ResiduatedLattice.rdiv_self_ge_one a)] at h)
      (ResiduatedLattice.rightConj_mono a inf_le_left)

/-- Membership in `c.toFilter` is equivalent to `c.r (x ⊓ 1) 1`. -/
@[simp] theorem mem_toFilter_iff (c : ResiduatedCon L) {x : L} :
    x ∈ c.toFilter ↔ c.r (x ⊓ 1) 1 := Iff.rfl

/-- Characterization of `c.toFilter` as the upward closure of the congruence class of `1`. -/
theorem mem_toFilter_iff_exists (c : ResiduatedCon L) {x : L} :
    x ∈ c.toFilter ↔ ∃ u, c.r u 1 ∧ u ≤ x where
  mp hx := ⟨x ⊓ 1, hx, inf_le_left⟩
  mpr := fun ⟨u, hu, hux⟩ ↦
    c.toFilter.mem_of_le (by rw [mem_toFilter_iff]; simpa using c.inf hu (c.refl 1)) hux

end ResiduatedCon

namespace NormalDeductiveFilter
section ToCon
variable {L : Type*} [ResiduatedLattice L]

private lemma conRel_symm {F : NormalDeductiveFilter L} {x y : L}
    (h : ResiduatedLattice.biresid x y ⊓ 1 ∈ F) : ResiduatedLattice.biresid y x ⊓ 1 ∈ F := by
  rwa [ResiduatedLattice.biresid_comm]

private lemma conRel_of_exists {F : NormalDeductiveFilter L} {x y : L}
    (h₁ : ∃ u ∈ F, x * u ≤ y) (h₂ : ∃ v ∈ F, y * v ≤ x) :
    ResiduatedLattice.biresid x y ⊓ 1 ∈ F := by
  obtain ⟨u, hu, hxy⟩ := h₁; obtain ⟨v, hv, hyx⟩ := h₂; rw [inf_one_mem_iff]
  exact F.mem_of_le (F.inf_mem hu hv) (le_inf
    (inf_le_left.trans (ResiduatedLattice.le_ldiv_iff.mpr hxy))
    (inf_le_right.trans (ResiduatedLattice.le_ldiv_iff.mpr hyx)))

private lemma exists_mul_le_of_conRel {F : NormalDeductiveFilter L} {x y : L}
    (h : ResiduatedLattice.biresid x y ⊓ 1 ∈ F) : ∃ d ∈ F, d ≤ 1 ∧ x * d ≤ y :=
  ⟨ResiduatedLattice.biresid x y ⊓ 1, h, inf_le_right,
    (ResiduatedLattice.mul_mono le_rfl inf_le_left).trans
      (ResiduatedLattice.mul_biresid_le_right x y)⟩

private lemma conRel_trans {F : NormalDeductiveFilter L} {x y z : L}
    (hxy : ResiduatedLattice.biresid x y ⊓ 1 ∈ F)
    (hyz : ResiduatedLattice.biresid y z ⊓ 1 ∈ F) : ResiduatedLattice.biresid x z ⊓ 1 ∈ F := by
  have step {a b c : L} (hab : ResiduatedLattice.biresid a b ⊓ 1 ∈ F)
      (hbc : ResiduatedLattice.biresid b c ⊓ 1 ∈ F) : ∃ u ∈ F, a * u ≤ c := by
    obtain ⟨d₁, hd₁, _, h₁⟩ := exists_mul_le_of_conRel hab
    obtain ⟨d₂, hd₂, _, h₂⟩ := exists_mul_le_of_conRel hbc
    exact ⟨d₁ * d₂, F.mul_mem hd₁ hd₂,
      (mul_assoc a d₁ d₂).symm ▸ (ResiduatedLattice.mul_mono h₁ le_rfl).trans h₂⟩
  exact conRel_of_exists (step hxy hyz) (step (conRel_symm hyz) (conRel_symm hxy))

private lemma conRel_of_step (F : NormalDeductiveFilter L) (f : L → L)
    (hf : ∀ {p q : L}, ResiduatedLattice.biresid p q ⊓ 1 ∈ F → ∃ u ∈ F, f p * u ≤ f q)
    {x y : L} (hxy : ResiduatedLattice.biresid x y ⊓ 1 ∈ F) :
    ResiduatedLattice.biresid (f x) (f y) ⊓ 1 ∈ F :=
  conRel_of_exists (hf hxy) (hf (conRel_symm hxy))

private lemma exists_mul_le_rdiv_left {F : NormalDeductiveFilter L} {x y : L}
    (a : L) (h : ResiduatedLattice.biresid x y ⊓ 1 ∈ F) :
    ∃ w ∈ F, rdiv x a * w ≤ rdiv y a := by
  obtain ⟨d, hd, _, hxd⟩ := exists_mul_le_of_conRel h
  let c := ResiduatedLattice.rightConj x d
  refine ⟨ResiduatedLattice.leftConj (rdiv x a) c,
    F.leftConj_mem _ (F.rightConj_mem x hd), ResiduatedLattice.le_rdiv_iff.mpr ?_⟩
  exact ((ResiduatedLattice.mul_mono (ResiduatedLattice.mul_leftConj_le _ c) le_rfl).trans_eq
    (mul_assoc _ _ _)).trans ((ResiduatedLattice.mul_mono le_rfl
      (ResiduatedLattice.rdiv_mul_le a x)).trans ((ResiduatedLattice.rightConj_mul_le x d).trans
        hxd))

private lemma exists_mul_le_rdiv_right {F : NormalDeductiveFilter L} {x y : L}
    (a : L) (h : ResiduatedLattice.biresid x y ⊓ 1 ∈ F) :
    ∃ u ∈ F, rdiv a y * u ≤ rdiv a x := by
  obtain ⟨d, hd, _, hxd⟩ := exists_mul_le_of_conRel h
  let c := ResiduatedLattice.rightConj x d
  let r := rdiv a y
  let u := ResiduatedLattice.leftConj r (ResiduatedLattice.rightConj r c)
  refine ⟨u, F.leftConj_mem r (F.rightConj_mem r (F.rightConj_mem x hd)),
    ResiduatedLattice.le_rdiv_iff.mpr ?_⟩
  have hru : r * u ≤ r * c :=
    (ResiduatedLattice.mul_leftConj_le r _).trans (ResiduatedLattice.rightConj_mul_le r c)
  exact (((ResiduatedLattice.mul_mono hru le_rfl).trans_eq (mul_assoc r c x)).trans
    (ResiduatedLattice.mul_mono le_rfl ((ResiduatedLattice.rightConj_mul_le x d).trans hxd))).trans
      (ResiduatedLattice.rdiv_mul_le y a)

/-- The residuated-lattice congruence `{(x, y) | biresid x y ⊓ 1 ∈ F}` associated to `F`. -/
def toCon (F : NormalDeductiveFilter L) : ResiduatedCon L where
  r x y := ResiduatedLattice.biresid x y ⊓ 1 ∈ F
  iseqv := ⟨fun _ ↦ by simp, conRel_symm, conRel_trans⟩
  inf {w x y z} hwx hyz := by
    have hinf (t : L) {p q : L} (hpq : ResiduatedLattice.biresid p q ⊓ 1 ∈ F) :
        ResiduatedLattice.biresid (p ⊓ t) (q ⊓ t) ⊓ 1 ∈ F :=
      conRel_of_step F (· ⊓ t) (fun hp ↦ by
        obtain ⟨d, hd, hd1, hpd⟩ := exists_mul_le_of_conRel hp
        refine ⟨d, hd, le_inf ((ResiduatedLattice.mul_mono inf_le_left le_rfl).trans hpd) ?_⟩
        simpa using ResiduatedLattice.mul_mono (inf_le_right : _ ⊓ t ≤ t) hd1) hpq
    exact conRel_trans (hinf y hwx) (by rw [inf_comm x y, inf_comm x z]; exact hinf x hyz)
  sup {w x y z} hwx hyz := by
    have hsup (t : L) {p q : L} (hpq : ResiduatedLattice.biresid p q ⊓ 1 ∈ F) :
        ResiduatedLattice.biresid (p ⊔ t) (q ⊔ t) ⊓ 1 ∈ F :=
      conRel_of_step F (· ⊔ t) (fun hp ↦ by
        obtain ⟨d, hd, hd1, hpd⟩ := exists_mul_le_of_conRel hp
        refine ⟨d, hd, (ResiduatedLattice.sup_mul _ t d).symm ▸ sup_le_sup hpd ?_⟩
        simpa using ResiduatedLattice.mul_mono (le_rfl : t ≤ t) hd1) hpq
    exact conRel_trans (hsup y hwx) (by rw [sup_comm x y, sup_comm x z]; exact hsup x hyz)
  mul' {w x y z} hwx hyz :=
    conRel_trans
      (conRel_of_step F (· * y) (fun {p q} hp ↦ by
        obtain ⟨d, hd, _, hpd⟩ := exists_mul_le_of_conRel hp
        refine ⟨ResiduatedLattice.leftConj y d, F.leftConj_mem y hd, ?_⟩
        exact ((mul_assoc p y _).trans_le (ResiduatedLattice.mul_mono le_rfl
          (ResiduatedLattice.mul_leftConj_le y d))).trans
          ((mul_assoc p d y).symm.trans_le (ResiduatedLattice.mul_mono hpd le_rfl))) hwx)
      (conRel_of_step F (x * ·) (fun {p q} hp ↦ by
        obtain ⟨d, hd, _, hpd⟩ := exists_mul_le_of_conRel hp
        exact ⟨d, hd, (mul_assoc x p d).symm ▸ ResiduatedLattice.mul_mono le_rfl hpd⟩) hyz)
  ldiv' {w x y z} hwx hyz :=
    conRel_trans
      (conRel_of_step F (ldiv · y) (fun {p q} hp ↦ by
        obtain ⟨d, hd, _, hqp⟩ := exists_mul_le_of_conRel (conRel_symm hp)
        let r := ldiv p y
        refine ⟨ResiduatedLattice.leftConj r d, F.leftConj_mem r hd,
          ResiduatedLattice.le_ldiv_iff.mpr ?_⟩
        exact (ResiduatedLattice.mul_mono le_rfl (ResiduatedLattice.mul_leftConj_le r d)).trans
          (((mul_assoc q d r).symm.trans_le (ResiduatedLattice.mul_mono hqp le_rfl)).trans
            (ResiduatedLattice.mul_ldiv_le p y))) hwx)
      (conRel_of_step F (ldiv x) (fun {p q} hp ↦ by
        obtain ⟨d, hd, _, hpd⟩ := exists_mul_le_of_conRel hp
        exact ⟨d, hd, ResiduatedLattice.le_ldiv_iff.mpr ((mul_assoc x _ d).symm ▸
          (ResiduatedLattice.mul_mono (ResiduatedLattice.mul_ldiv_le x p) le_rfl).trans hpd)⟩) hyz)
  rdiv' {w x y z} hwx hyz :=
    conRel_trans (conRel_of_step F (rdiv · y) (exists_mul_le_rdiv_left y) hwx)
      (conRel_of_step F (rdiv x)
        (fun hp ↦ exists_mul_le_rdiv_right x (conRel_symm hp)) hyz)

/-- Characterization of `F.toCon.r x y` as `biresid x y ⊓ 1 ∈ F`. -/
@[simp] theorem toCon_r_iff (F : NormalDeductiveFilter L) {x y : L} :
    F.toCon.r x y ↔ ResiduatedLattice.biresid x y ⊓ 1 ∈ F := Iff.rfl

/-- Characterization of `F.toCon.r x y` as `biresid x y ∈ F`. -/
theorem toCon_r_iff_biresid_mem (F : NormalDeductiveFilter L) {x y : L} :
    F.toCon.r x y ↔ ResiduatedLattice.biresid x y ∈ F := F.inf_one_mem_iff
end ToCon
end NormalDeductiveFilter

/-- Blok–Pigozzi order isomorphism between the poset of residuated-lattice congruences
`ResiduatedCon L` and the poset of normal deductive filters `NormalDeductiveFilter L`. -/
def residuatedConOrderIso (L : Type*) [ResiduatedLattice L] :
    ResiduatedCon L ≃o NormalDeductiveFilter L where
  toFun := ResiduatedCon.toFilter
  invFun := NormalDeductiveFilter.toCon
  left_inv c := by
    ext x y
    rw [NormalDeductiveFilter.toCon_r_iff, ResiduatedCon.mem_toFilter_iff,
      inf_assoc, inf_idem, c.r_biresid_inf_one_iff]
  right_inv F := by
    ext x
    rw [ResiduatedCon.mem_toFilter_iff, NormalDeductiveFilter.toCon_r_iff,
      NormalDeductiveFilter.inf_one_mem_iff]
    have h1 : 1 ≤ ldiv (x ⊓ 1) 1 :=
      ResiduatedLattice.one_le_ldiv_iff.mpr inf_le_right
    have h2 : ResiduatedLattice.biresid (x ⊓ 1) 1 = x ⊓ 1 := by
      rw [ResiduatedLattice.biresid_def, ResiduatedLattice.ldiv_one_left]
      exact inf_eq_right.mpr (inf_le_right.trans h1)
    rw [h2, NormalDeductiveFilter.inf_one_mem_iff]
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h x y hxy ↦ ?_, fun h x hx ↦ h hx⟩
    have hmem : ResiduatedLattice.biresid x y ⊓ 1 ∈ c₁.toFilter := by
      rwa [ResiduatedCon.mem_toFilter_iff, inf_assoc, inf_idem, c₁.r_biresid_inf_one_iff]
    have hmem₂ : ResiduatedLattice.biresid x y ⊓ 1 ∈ c₂.toFilter := h hmem
    rwa [ResiduatedCon.mem_toFilter_iff, inf_assoc, inf_idem, c₂.r_biresid_inf_one_iff] at hmem₂

/-- Forward evaluation of `residuatedConOrderIso L` equals `ResiduatedCon.toFilter`. -/
@[simp, grind =] theorem residuatedConOrderIso_apply {L : Type*} [ResiduatedLattice L]
    (c : ResiduatedCon L) : residuatedConOrderIso L c = c.toFilter := by rfl

/-- Inverse evaluation of `residuatedConOrderIso L` equals `NormalDeductiveFilter.toCon`. -/
@[simp, grind =] theorem residuatedConOrderIso_symm_apply {L : Type*} [ResiduatedLattice L]
    (F : NormalDeductiveFilter L) : (residuatedConOrderIso L).symm F = F.toCon := by rfl

/-! ### Section 4: Dedekind–MacNeille Completion of Commutative Residuated Lattices -/

section SupremaPreservation
variable {L : Type*} [Preorder L]

/-- The Dedekind–MacNeille principal-cut embedding preserves all existing least upper bounds. -/
theorem IsLUB.dedekindCut_principal {S : Set L} {s : L} (hS : IsLUB S s) :
    sSup (DedekindCut.principal '' S) = DedekindCut.principal s := by
  apply DedekindCut.ext'; ext u
  rw [DedekindCut.right_principal, Set.mem_Ici, isLUB_le_iff hS, mem_upperBounds]
  simp [DedekindCut.right, Concept.intent_sSup]

/-- The Dedekind–MacNeille principal-cut embedding preserves all existing greatest lower bounds. -/
theorem IsGLB.dedekindCut_principal {S : Set L} {m : L} (hS : IsGLB S m) :
    sInf (DedekindCut.principal '' S) = DedekindCut.principal m := by
  apply DedekindCut.ext; ext l
  rw [DedekindCut.left_principal, Set.mem_Iic, le_isGLB_iff hS, mem_lowerBounds]
  simp [DedekindCut.left, Concept.extent_sInf]
end SupremaPreservation

namespace DedekindCut
section CommResiduatedLattice
variable {L : Type*} [CommResiduatedLattice L]

/-- Galois-closure shifting inclusion on `L`: multiplying `lowerBounds (upperBounds X)` with `Y`
stays inside `lowerBounds (upperBounds (image2 (· * ·) X Y))`. -/
theorem lowerBounds_upperBounds_image2_mul_subset (X Y : Set L) :
    Set.image2 (· * ·) (lowerBounds (upperBounds X)) Y ⊆
      lowerBounds (upperBounds (Set.image2 (· * ·) X Y)) := by
  rintro _ ⟨a, ha, y, hy, rfl⟩ u hu; dsimp only
  rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]
  refine ha fun x hx ↦ ?_
  rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_comm]
  exact hu (Set.mem_image2_of_mem hx hy)

private lemma closure_image2_left (X Y : Set L) :
    lowerBounds (upperBounds (Set.image2 (· * ·) (lowerBounds (upperBounds X)) Y)) =
      lowerBounds (upperBounds (Set.image2 (· * ·) X Y)) :=
  Set.Subset.antisymm
    ((Order.isExtent_lowerPolar (r := (· ≤ ·))
      (t := upperBounds (Set.image2 (· * ·) X Y))).lowerPolar_upperPolar_subset
      (lowerBounds_upperBounds_image2_mul_subset X Y))
    (lowerPolar_upperPolar_monotone (· ≤ ·)
      (Set.image2_subset_right (subset_lowerPolar_upperPolar (· ≤ ·) X)))

private lemma closure_image2_right (X Y : Set L) :
    lowerBounds (upperBounds (Set.image2 (· * ·) X (lowerBounds (upperBounds Y)))) =
      lowerBounds (upperBounds (Set.image2 (· * ·) X Y)) := by
  have hswap : ∀ A B : Set L, Set.image2 (· * ·) A B = Set.image2 (· * ·) B A :=
    fun A B ↦ Set.image2_swap (· * ·) A B ▸ by simp_rw [mul_comm]
  rw [hswap X _, closure_image2_left, hswap Y X]

/-- The multiplicative unit of `DedekindCut L` is `DedekindCut.principal 1`. -/
instance instOne : One (DedekindCut L) := ⟨principal 1⟩

/-- Definitional unfolding of `1 : DedekindCut L` as `principal 1`. -/
theorem one_def : (1 : DedekindCut L) = principal 1 := by rfl

/-- Left set of `1 : DedekindCut L` is `Set.Iic 1`. -/
@[simp, grind =] theorem left_one : (1 : DedekindCut L).left = Set.Iic 1 := by rfl

/-- Right set of `1 : DedekindCut L` is `Set.Ici 1`. -/
@[simp, grind =] theorem right_one : (1 : DedekindCut L).right = Set.Ici 1 := by rfl

/-- Closed multiplication on `DedekindCut L`, generated by `{x * y | x ∈ A.left ∧ y ∈ B.left}`. -/
instance instMul : Mul (DedekindCut L) where
  mul A B := Concept.ofObjects (· ≤ ·) (Set.image2 (· * ·) A.left B.left)

/-- Definitional unfolding of multiplication on `DedekindCut L`. -/
theorem mul_def (A B : DedekindCut L) :
    A * B = Concept.ofObjects (· ≤ ·) (Set.image2 (· * ·) A.left B.left) := by rfl

/-- Left set of a product `A * B` in `DedekindCut L`. -/
@[simp, grind =] theorem left_mul (A B : DedekindCut L) :
    (A * B).left = lowerBounds (upperBounds (Set.image2 (· * ·) A.left B.left)) := by rfl

/-- Right set of a product `A * B` in `DedekindCut L`. -/
@[simp, grind =] theorem right_mul (A B : DedekindCut L) :
    (A * B).right = upperBounds (Set.image2 (· * ·) A.left B.left) := by rfl

/-- Products of elements from `A.left` and `B.left` belong to `(A * B).left`. -/
theorem mul_mem_left_mul {A B : DedekindCut L} {x y : L} (hx : x ∈ A.left) (hy : y ∈ B.left) :
    x * y ∈ (A * B).left :=
  subset_lowerPolar_upperPolar (· ≤ ·) _ (Set.mem_image2_of_mem hx hy)

private lemma isExtent_himpSet (A B : DedekindCut L) :
    Order.IsExtent (· ≤ ·) {y : L | ∀ x ∈ A.left, x * y ∈ B.left} := by
  refine ⟨Set.image2 (· ⇨ ·) A.left B.right, ?_⟩
  ext y; rw [lowerPolar_le, mem_lowerBounds, Set.forall_mem_image2]
  simp_rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  refine ⟨fun hy x hx ↦ ?_, fun hy x hx u hu ↦ ?_⟩
  · rw [← B.lowerBounds_right]; exact fun u hu ↦ hy x hx u hu
  · have hxy := hy x hx; rw [← B.lowerBounds_right] at hxy; exact hxy hu

/-- Residual implication `A ⇨ B` on `DedekindCut L`, with left set
`{y : L | ∀ x ∈ A.left, x * y ∈ B.left}`. -/
instance instHImp : HImp (DedekindCut L) where
  himp A B := Concept.ofIsExtent (· ≤ ·) {y : L | ∀ x ∈ A.left, x * y ∈ B.left}
    (by exact isExtent_himpSet A B)

/-- Left set of residual implication `A ⇨ B` in `DedekindCut L`. -/
@[simp, grind =] theorem left_himp (A B : DedekindCut L) :
    (A ⇨ B).left = {y : L | ∀ x ∈ A.left, x * y ∈ B.left} := by rfl

/-- Membership characterization for the left set of `A ⇨ B` in `DedekindCut L`. -/
@[grind =] theorem mem_left_himp_iff {A B : DedekindCut L} {y : L} :
    y ∈ (A ⇨ B).left ↔ ∀ x ∈ A.left, x * y ∈ B.left := by rfl

private lemma cut_mul_comm (A B : DedekindCut L) : A * B = B * A := by
  apply DedekindCut.ext
  have hswap : Set.image2 (· * ·) A.left B.left = Set.image2 (· * ·) B.left A.left :=
    Set.image2_swap (· * ·) A.left B.left ▸ by simp_rw [mul_comm]
  simp [hswap]

private lemma cut_one_mul (A : DedekindCut L) : 1 * A = A := by
  have himg : Set.image2 (· * ·) (Set.Iic (1 : L)) A.left = A.left := by
    ext z; refine ⟨?_, fun hz ↦ ⟨1, Set.self_mem_Iic, z, hz, one_mul z⟩⟩
    rintro ⟨d, hd, a, ha, rfl⟩
    exact A.isLowerSet_left (by simpa using ResiduatedLattice.mul_mono hd (le_rfl : a ≤ a)) ha
  change Concept.ofObjects (· ≤ ·) (Set.image2 (· * ·) (Set.Iic (1 : L)) A.left) = A
  rw [himg, Concept.ofObjects_extent]

/-- `DedekindCut L` forms a commutative monoid under closed cut multiplication. -/
instance instCommMonoid : CommMonoid (DedekindCut L) where
  mul_assoc A B C := by
    apply DedekindCut.ext; simp only [left_mul]
    rw [closure_image2_left, closure_image2_right, Set.image2_assoc mul_assoc]
  one_mul A := by exact cut_one_mul A
  mul_comm A B := by exact cut_mul_comm A B
  mul_one A := by exact (cut_mul_comm A 1).trans (cut_one_mul A)

/-- The Dedekind–MacNeille completion `DedekindCut L` of a commutative residuated lattice is a
commutative residuated lattice. -/
instance instCommResiduatedLattice : CommResiduatedLattice (DedekindCut L) where
  mul_le_iff_le_himp {A B C} := by
    rw [mul_def, Concept.ofObjects_le_iff, ← left_subset_left_iff]
    refine ⟨fun h y hy ↦ ?_, ?_⟩
    · rw [mem_left_himp_iff]; exact fun x hx ↦ h (Set.mem_image2_of_mem hx hy)
    · rintro h _ ⟨x, hx, y, hy, rfl⟩; exact (mem_left_himp_iff.mp (h hy)) x hx

/-- The Dedekind–MacNeille completion `DedekindCut L` of a commutative residuated lattice is a
commutative unital quantale. -/
instance instIsQuantale : IsQuantale (DedekindCut L) where
  mul_sSup_distrib x s := (ResiduatedLattice.gc_mul_ldiv x).l_sSup (s := s)
  sSup_mul_distrib s y := (ResiduatedLattice.gc_mul_rdiv y).l_sSup (s := s)

/-- `DedekindCut.principal` preserves the monoid identity `1`. -/
@[simp, grind =] theorem principal_one : principal (1 : L) = 1 := by rfl

/-- `DedekindCut.principal` preserves multiplication. -/
@[simp, grind =] theorem principal_mul (x y : L) :
    principal (x * y) = principal x * principal y := by
  apply ext'; ext u
  rw [right_principal, right_mul, Set.mem_Ici, mem_upperBounds, Set.forall_mem_image2]
  exact ⟨fun h x' hx' y' hy' ↦ (ResiduatedLattice.mul_mono hx' hy').trans h,
    fun h ↦ h x Set.self_mem_Iic y Set.self_mem_Iic⟩

/-- `DedekindCut.principal` preserves residuated implication `⇨`. -/
@[simp, grind =] theorem principal_himp (x y : L) :
    principal (x ⇨ y) = principal x ⇨ principal y := by
  ext z; rw [left_principal, left_himp, Set.mem_Iic, Set.mem_ofPred_eq]
  refine ⟨fun hz x' hx' ↦ ?_, fun hz ↦ ?_⟩
  · rw [left_principal, Set.mem_Iic]
    exact (ResiduatedLattice.mul_mono hx' le_rfl).trans
      ((CommResiduatedLattice.mul_le_iff_le_himp).mpr hz)
  · have hxz := hz x Set.self_mem_Iic
    rwa [left_principal, Set.mem_Iic, CommResiduatedLattice.mul_le_iff_le_himp] at hxz
end CommResiduatedLattice
end DedekindCut

/-! ### Section 5: Non-Vacuity and Separation Witnesses on `Multiplicative ℤ` -/

namespace Multiplicative

/-- Implication on `Multiplicative ℤ` given by group division `x ⇨ z := z / x`. -/
instance instHImpInt : HImp (Multiplicative ℤ) := ⟨fun x z ↦ z / x⟩

/-- Definitional unfolding of `x ⇨ z` on `Multiplicative ℤ` as `z / x`. -/
@[simp, grind =] theorem himp_int_def (x z : Multiplicative ℤ) : x ⇨ z = z / x := by rfl

/-- `Multiplicative ℤ` under the standard integer lattice order and `x ⇨ z = z / x` is a
commutative residuated lattice. -/
instance instCommResiduatedLatticeInt : CommResiduatedLattice (Multiplicative ℤ) where
  mul_le_iff_le_himp {x y z} := by
    change x.toAdd + y.toAdd ≤ z.toAdd ↔ y.toAdd ≤ z.toAdd - x.toAdd; omega

/-- `Multiplicative ℤ` is not bounded below as a commutative residuated lattice. -/
theorem not_bddBelow_univ_int : ¬ BddBelow (Set.univ : Set (Multiplicative ℤ)) := by
  rintro ⟨b, hb⟩; have h := hb (Set.mem_univ (ofAdd (b.toAdd - 1)))
  change b.toAdd ≤ b.toAdd - 1 at h; omega

/-- `Multiplicative ℤ` is not bounded above as a commutative residuated lattice. -/
theorem not_bddAbove_univ_int : ¬ BddAbove (Set.univ : Set (Multiplicative ℤ)) := by
  rintro ⟨t, ht⟩; have h := ht (Set.mem_univ (ofAdd (t.toAdd + 1)))
  change t.toAdd + 1 ≤ t.toAdd at h; omega

/-- Multiplication on the commutative residuated lattice `Multiplicative ℤ` is not idempotent. -/
theorem exists_mul_self_ne_int : ∃ x : Multiplicative ℤ, x * x ≠ x :=
  ⟨ofAdd 1, fun h ↦ by have h' : (1 : ℤ) + 1 = 1 := congrArg toAdd h; omega⟩

/-- The least and greatest normal deductive filters on `Multiplicative ℤ` are distinct (`⊥ ≠ ⊤`). -/
theorem bot_ne_top_normalDeductiveFilter :
    (⊥ : NormalDeductiveFilter (Multiplicative ℤ)) ≠ ⊤ := by
  intro h
  have hmem : ofAdd (-1 : ℤ) ∈ (⊥ : NormalDeductiveFilter (Multiplicative ℤ)) :=
    h.symm ▸ NormalDeductiveFilter.mem_top _
  rw [NormalDeductiveFilter.mem_bot] at hmem; change (0 : ℤ) ≤ -1 at hmem; omega

/-- `Multiplicative ℤ` admits distinct residuated-lattice congruences. -/
theorem exists_ne_residuatedCon_int :
    ∃ c₁ c₂ : ResiduatedCon (Multiplicative ℤ), c₁ ≠ c₂ :=
  ⟨(residuatedConOrderIso (Multiplicative ℤ)).symm ⊥,
    (residuatedConOrderIso (Multiplicative ℤ)).symm ⊤,
    fun h ↦ bot_ne_top_normalDeductiveFilter
      ((residuatedConOrderIso (Multiplicative ℤ)).symm.injective h)⟩

end Multiplicative

namespace ResiduatedLattice

/-- The linearly ordered commutative lattice-ordered monoid `(ℕ, ≤, *, 1)` admits no left residual
`ldiv : ℕ → ℕ → ℕ`, because `0 * y ≤ 0` for all `y` would force `ldiv 0 0` to be a top element. -/
theorem not_exists_ldiv_nat :
    ¬ ∃ ldiv : ℕ → ℕ → ℕ, ∀ x y z : ℕ, x * y ≤ z ↔ y ≤ ldiv x z := by
  rintro ⟨ldiv, h⟩
  have hle : ldiv 0 0 + 1 ≤ ldiv 0 0 := (h 0 (ldiv 0 0 + 1) 0).mp (by simp)
  omega

/-- Nontrivial witnesses separating commutative residuated lattices (via `Multiplicative ℤ`, with
non-idempotent multiplication and distinct congruences) from nontrivial commutative monotone
lattice-ordered monoids admitting no residuation (via `ℕ`). -/
theorem exists_nontrivial_commResiduatedLattice_and_nonresiduated :
    (∃ (L : Type) (_ : CommResiduatedLattice L) (_ : Nontrivial L),
        (∃ x : L, x * x ≠ x) ∧ ∃ c₁ c₂ : ResiduatedCon L, c₁ ≠ c₂) ∧
      ∃ (M : Type) (_ : Lattice M) (_ : CommMonoid M) (_ : MulLeftMono M) (_ : Nontrivial M),
        ¬ ∃ ldiv : M → M → M, ∀ x y z : M, x * y ≤ z ↔ y ≤ ldiv x z :=
  ⟨⟨Multiplicative ℤ, inferInstance,
      ⟨Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ), fun h ↦ by
        have h' : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h
        omega⟩,
      Multiplicative.exists_mul_self_ne_int, Multiplicative.exists_ne_residuatedCon_int⟩,
    ⟨ℕ, inferInstance,
      { mul_assoc := Nat.mul_assoc, one_mul := Nat.one_mul, mul_one := Nat.mul_one,
        mul_comm := Nat.mul_comm },
      ⟨fun a _ _ h ↦ Nat.mul_le_mul_left a h⟩, ⟨0, 1, by decide⟩, not_exists_ldiv_nat⟩⟩

end ResiduatedLattice
