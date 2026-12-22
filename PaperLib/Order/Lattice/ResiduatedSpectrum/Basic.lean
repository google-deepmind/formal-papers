module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.ResiduatedCongruence
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.WithBot

/-!
# Bounded Commutative Integral Residuated Lattices, Morphisms, Filters, and Quotients

Foundations of bounded commutative integral residuated lattices: integrality, residuation calculus
`(R_1)`–`(R_7)`, homomorphisms and isomorphisms, filter-congruence bridges, cosets, filter joins,
quotient algebras, and the First Isomorphism Theorem.

## Main declarations

- `IsIntegralResiduated`, `ResiduatedLattice.isIntegral_of_isIntegralResiduated`,
  `IsIntegralResiduated.one_eq_top`: integrality (`x ≤ 1`), bridge to `IsIntegral`, and `1 = ⊤`.
- Concrete models & negative witnesses: `Bool.instCommResiduatedLattice`,
  `Bool.instIsIntegralResiduated`, `Godel`, `Godel.instCommResiduatedLattice`,
  `Godel.instIsIntegralResiduated`, `Prod.instCommResiduatedLattice`,
  `Prod.instIsIntegralResiduated`, `Pi.instCommResiduatedLattice`, `Pi.instIsIntegralResiduated`,
  `ResiduatedLattice.IntRL.not_isIntegralResiduated`, `Multiplicative.not_isIntegralResiduated_int`.
- Residuation calculus `(R_1)`–`(R_7)` in `CommResiduatedLattice`: `himp_one`,
  `le_iff_himp_eq_one`, `mul_le_mul`, `mul_le_inf`, `le_himp_self`, `himp_himp_comm`,
  `mul_himp_eq_himp_himp`, `himp_mul_himp_le`, `sup_mul_sup_le`, `pow_mul_le_sup_pow`
  (alongside `CommResiduatedLattice.one_himp` and `CommResiduatedLattice.mul_himp_le`).
- `IsRLHom`, `RLHom`, `RLIso`, `RLFilter.comap`, `RLHom.ker`: morphisms, pullbacks, and kernels.
- `RLFilter` & `RLCon` bridges: `RLFilter.toNormalRLFilter`, `RLFilter.toCon`,
  `RLFilter.rlFilterOrderIsoRLCon`, `RLFilter.isMultiplicativeOneFilter_iff_deductive`,
  `RLFilter.ofDeductive`, `RLFilter.coset`, `RLFilter.mem_coset_iff`, `RLFilter.one_coset`,
  `RLFilter.mem_coset_iff_mem_cTheta`, `RLFilter.coset_eq_coset_iff`,
  `RLFilter.coset_disjoint_or_eq`, `RLFilter.coset_mono`, `RLFilter.mem_sup_iff`,
  `RLFilter.mem_sSup_iff`, `RLFilter.principal`, `RLFilter.mem_sup_principal_iff`.
- `QuotientRL` & First Isomorphism Theorem: `QuotientRL.instCommResiduatedLattice`,
  `QuotientRL.instBoundedOrder`, `QuotientRL.instIsIntegralResiduated`, `QuotientRL.mkRLHom`,
  `QuotientRL.liftRLHom`, `RLHom.range`, `RLHom.quotientKerIsoRange`.

## References

* Jiang Yang, Pengfei He, Juntao Wang, *On profiniteness and Hausdorffness of topological
  residuated lattices*, arXiv:2302.11333 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section IntegralClass
/-- An ordered monoid or residuated lattice `L` is integral if `∀ x : L, x ≤ 1`. -/
class IsIntegralResiduated (L : Type*) [LE L] [One L] : Prop where
  /-- Integrality axiom: every element lies below `1`. -/
  le_one : ∀ x : L, x ≤ 1

attribute [simp] IsIntegralResiduated.le_one
@[simp, grind =] lemma isIntegralResiduated_iff {L : Type*} [LE L] [One L] :
    IsIntegralResiduated L ↔ ∀ x : L, x ≤ 1 := ⟨fun h ↦ h.le_one, fun h ↦ ⟨h⟩⟩

namespace IsIntegralResiduated
/-- In a bounded-above integral poset, `1 = ⊤`. -/
theorem one_eq_top {L : Type*} [PartialOrder L] [OrderTop L] [One L] [IsIntegralResiduated L] :
    (1 : L) = ⊤ := le_antisymm le_top (le_one ⊤)

/-- In a bounded-above integral poset, `⊤ = 1`. -/
theorem top_eq_one {L : Type*} [PartialOrder L] [OrderTop L] [One L] [IsIntegralResiduated L] :
    (⊤ : L) = 1 := one_eq_top.symm

@[simp, grind =] theorem one_le_iff {L : Type*} [PartialOrder L] [One L] [IsIntegralResiduated L]
    {x : L} : 1 ≤ x ↔ x = 1 := ⟨fun h ↦ le_antisymm (le_one x) h, fun h ↦ h ▸ le_rfl⟩

/-- A bounded-above poset with `1` is integral if and only if `1 = ⊤`. -/
theorem iff_one_eq_top {L : Type*} [PartialOrder L] [OrderTop L] [One L] :
    IsIntegralResiduated L ↔ (1 : L) = ⊤ := ⟨fun _ ↦ one_eq_top, fun h ↦ ⟨fun _ ↦ h ▸ le_top⟩⟩
end IsIntegralResiduated

namespace ResiduatedLattice
/-- Bridge from `IsIntegralResiduated L` to `ResiduatedLattice.IsIntegral L`. -/
theorem isIntegral_of_isIntegralResiduated (L : Type*) [ResiduatedLatticeOps L]
    [IsIntegralResiduated L] : IsIntegral L := IsIntegralResiduated.le_one

lemma isIntegralResiduated_iff_isIntegral (L : Type*) [ResiduatedLatticeOps L] :
    IsIntegralResiduated L ↔ IsIntegral L := ⟨fun h ↦ h.le_one, fun h ↦ ⟨h⟩⟩

/-- Negative witness: `ResiduatedLattice.IntRL` fails `IsIntegralResiduated` (and `IsIntegral`). -/
theorem IntRL.not_isIntegralResiduated : ¬ IsIntegralResiduated IntRL :=
  fun _ ↦ IntRL.not_isIntegral (isIntegral_of_isIntegralResiduated IntRL)
end ResiduatedLattice

/-- Negative witness: `Multiplicative ℤ` fails `IsIntegralResiduated`. -/
theorem Multiplicative.not_isIntegralResiduated_int :
    ¬ IsIntegralResiduated (Multiplicative ℤ) := fun h ↦ by
  have hle : (1 : ℤ) ≤ 0 := h.le_one (Multiplicative.ofAdd (1 : ℤ)); omega
end IntegralClass

section ResiduationCalculus
namespace CommResiduatedLattice
section General
variable {L : Type*} [CommResiduatedLattice L]
/-- Joint monotonicity of multiplication in a commutative residuated lattice. -/
theorem mul_le_mul {w x y z : L} (hwx : w ≤ x) (hyz : y ≤ z) : w * y ≤ x * z :=
  ResiduatedLattice.mul_mono hwx hyz

lemma pow_le_pow_left {x y : L} (h : x ≤ y) : ∀ n : ℕ, x ^ n ≤ y ^ n
  | 0 => by simp
  | n + 1 => by simpa [pow_succ] using mul_le_mul (pow_le_pow_left h n) h

/-- Exchange law `x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z)`. -/
theorem himp_himp_comm (x y z : L) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [← rdiv_eq_himp, ← ldiv_eq_himp, ← ldiv_eq_himp, ← rdiv_eq_himp,
    ResiduatedLattice.rdiv_ldiv_comm]

/-- Currying law `(x * y) ⇨ z = x ⇨ (y ⇨ z)`. -/
theorem mul_himp_eq_himp_himp (x y z : L) : (x * y) ⇨ z = x ⇨ (y ⇨ z) := by
  rw [himp_himp_comm, ← ldiv_eq_himp, ← ldiv_eq_himp, ← ldiv_eq_himp, ResiduatedLattice.ldiv_ldiv]

/-- Syllogism inequality `(x ⇨ y) * (y ⇨ z) ≤ x ⇨ z`. -/
theorem himp_mul_himp_le (x y z : L) : (x ⇨ y) * (y ⇨ z) ≤ x ⇨ z :=
  ResiduatedLattice.ldiv_mul_ldiv_le x y z

/-- Internal transitivity `x ⇨ y ≤ (y ⇨ z) ⇨ (x ⇨ z)`. -/
theorem himp_le_himp_himp (x y z : L) : x ⇨ y ≤ (y ⇨ z) ⇨ (x ⇨ z) :=
  mul_le_iff_le_himp.mp (by rw [mul_comm]; exact himp_mul_himp_le x y z)

/-- Compatibility of residuation with products `(x₁ ⇨ y₁) * (x₂ ⇨ y₂) ≤ (x₁ * x₂) ⇨ (y₁ * y₂)`. -/
theorem himp_mul_himp_le_mul_himp_mul (x₁ y₁ x₂ y₂ : L) :
    (x₁ ⇨ y₁) * (x₂ ⇨ y₂) ≤ (x₁ * x₂) ⇨ (y₁ * y₂) := by
  rw [← mul_le_iff_le_himp]
  calc (x₁ * x₂) * ((x₁ ⇨ y₁) * (x₂ ⇨ y₂))
      = (x₁ * (x₁ ⇨ y₁)) * (x₂ * (x₂ ⇨ y₂)) := by ac_rfl
    _ ≤ y₁ * y₂ := mul_le_mul (mul_himp_le x₁ y₁) (mul_himp_le x₂ y₂)

/-- Double-implication introduction `x ≤ (x ⇨ y) ⇨ y`. -/
theorem le_himp_himp (x y : L) : x ≤ (x ⇨ y) ⇨ y := mul_le_iff_le_himp.mp (himp_mul_le x y)
end General

section Integral
variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
/-- Right unit law `x ⇨ 1 = 1` in an integral commutative residuated lattice. -/
@[simp, grind =] theorem himp_one (x : L) : x ⇨ 1 = 1 :=
  le_antisymm (IsIntegralResiduated.le_one _) (one_le_himp_iff.mpr (IsIntegralResiduated.le_one x))

/-- Characterization of order via residuated implication: `x ≤ y ↔ x ⇨ y = 1`. -/
theorem le_iff_himp_eq_one {x y : L} : x ≤ y ↔ x ⇨ y = 1 := by
  rw [← IsIntegralResiduated.one_le_iff, one_le_himp_iff]

@[simp, grind =] theorem himp_eq_one_iff {x y : L} : x ⇨ y = 1 ↔ x ≤ y := le_iff_himp_eq_one.symm

@[simp, grind =] theorem himp_self (x : L) : x ⇨ x = 1 := le_iff_himp_eq_one.mp le_rfl

/-- Multiplication is bounded above by the left factor `x * y ≤ x`. -/
theorem mul_le_left (x y : L) : x * y ≤ x :=
  (mul_le_mul le_rfl (IsIntegralResiduated.le_one y)).trans_eq (mul_one x)

/-- Multiplication is bounded above by the right factor `x * y ≤ y`. -/
theorem mul_le_right (x y : L) : x * y ≤ y :=
  (mul_le_mul (IsIntegralResiduated.le_one x) le_rfl).trans_eq (one_mul y)

/-- Multiplication is bounded above by the meet `x * y ≤ x ⊓ y`. -/
theorem mul_le_inf (x y : L) : x * y ≤ x ⊓ y := le_inf (mul_le_left x y) (mul_le_right x y)

/-- Weakening law `y ≤ x ⇨ y` in an integral commutative residuated lattice. -/
theorem le_himp_self (x y : L) : y ≤ x ⇨ y := mul_le_iff_le_himp.mp (mul_le_right x y)

@[simp, grind =] theorem mul_eq_one_iff {x y : L} : x * y = 1 ↔ x = 1 ∧ y = 1 :=
  ⟨fun h ↦ ⟨IsIntegralResiduated.one_le_iff.mp (h ▸ mul_le_left x y),
      IsIntegralResiduated.one_le_iff.mp (h ▸ mul_le_right x y)⟩,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy, one_mul]⟩

/-- Join--product absorption `(R_6)`: `(x ⊔ z) * (y ⊔ z) ≤ x * y ⊔ z`. -/
theorem sup_mul_sup_le (x y z : L) : (x ⊔ z) * (y ⊔ z) ≤ x * y ⊔ z := by
  rw [ResiduatedLattice.sup_mul, ResiduatedLattice.mul_sup, ResiduatedLattice.mul_sup]
  exact sup_le (sup_le le_sup_left ((mul_le_right x z).trans le_sup_right))
    (sup_le ((mul_le_left z y).trans le_sup_right) ((mul_le_left z z).trans le_sup_right))

/-- Power--join absorption `(x ⊔ z) ^ m ≤ x ^ m ⊔ z` for all `m : ℕ`. -/
theorem sup_pow_le_pow_sup (x z : L) : ∀ m : ℕ, (x ⊔ z) ^ m ≤ x ^ m ⊔ z
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ]
    exact (mul_le_mul (sup_pow_le_pow_sup x z m) le_rfl).trans (sup_mul_sup_le (x ^ m) x z)

/-- Power--join inequality `(R_7)`: `(x ⊔ y) ^ (m * n) ≤ x ^ m ⊔ y ^ n` for all `m, n : ℕ`. -/
theorem pow_mul_le_sup_pow (x y : L) (m n : ℕ) : (x ⊔ y) ^ (m * n) ≤ x ^ m ⊔ y ^ n := by
  rw [pow_mul]
  exact ((pow_le_pow_left (sup_pow_le_pow_sup x y m) n).trans_eq (by rw [sup_comm])).trans
    ((sup_pow_le_pow_sup y (x ^ m) n).trans_eq (sup_comm _ _))
end Integral

section BoundedIntegral
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
/-- Bottom implication `⊥ ⇨ x = 1` in a bounded integral commutative residuated lattice. -/
theorem bot_himp_eq_one (x : L) : (⊥ : L) ⇨ x = 1 := le_iff_himp_eq_one.mp bot_le

@[simp, grind =] theorem bot_himp (x : L) : (⊥ : L) ⇨ x = ⊤ := by
  rw [bot_himp_eq_one, IsIntegralResiduated.one_eq_top]

@[simp, grind =] theorem himp_top (x : L) : x ⇨ ⊤ = ⊤ := by
  rw [IsIntegralResiduated.top_eq_one, himp_one]

@[simp, grind =] theorem top_himp (x : L) : (⊤ : L) ⇨ x = x := by
  rw [IsIntegralResiduated.top_eq_one, one_himp]

@[simp, grind =] theorem mul_bot (x : L) : x * ⊥ = ⊥ := le_antisymm (mul_le_right x ⊥) bot_le

@[simp, grind =] theorem bot_mul (x : L) : ⊥ * x = ⊥ := le_antisymm (mul_le_left ⊥ x) bot_le
end BoundedIntegral
end CommResiduatedLattice
end ResiduationCalculus

section ConcreteModels
namespace Bool
/-- Canonical bounded commutative integral residuated lattice on `Bool`. -/
instance instCommResiduatedLattice : CommResiduatedLattice Bool where
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- `Bool` is an integral residuated lattice. -/
instance instIsIntegralResiduated : IsIntegralResiduated Bool where
  le_one x := by cases x <;> decide
end Bool

/-- Construct a `CommResiduatedLattice` on a `HeytingAlgebra` with `* = ⊓` and `1 = ⊤`. -/
@[instance_reducible]
def HeytingAlgebra.toCommResiduatedLattice (H : Type*) [HeytingAlgebra H] :
    CommResiduatedLattice H where
  mul := (· ⊓ ·); one := ⊤; mul_assoc := inf_assoc; one_mul := top_inf_eq
  mul_one := inf_top_eq; mul_comm := inf_comm
  mul_le_iff_le_himp {x y z} := by change x ⊓ y ≤ z ↔ y ≤ x ⇨ z; rw [inf_comm, le_himp_iff]

/-- Construct a Gödel `CommResiduatedLattice` on any bounded linear order `α`. -/
@[instance_reducible]
def LinearOrder.toCommResiduatedLattice (α : Type*) [LinearOrder α] [BoundedOrder α] :
    CommResiduatedLattice α :=
  @HeytingAlgebra.toCommResiduatedLattice α (LinearOrder.toBiheytingAlgebra α).toHeytingAlgebra

/-- Wrapper equipping a bounded linear order `α` (such as `WithTop ℕ`) with Gödel residuated
lattice operations `* = ⊓`, `1 = ⊤`, `x ⇨ y = if x ≤ y then ⊤ else y`. -/
@[ext] structure Godel (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α

namespace Godel
section LinearBounded
variable {α : Type*} [LinearOrder α] [BoundedOrder α]
/-- Linear order on `Godel α` inherited from `α`. -/
instance instLinearOrder : LinearOrder (Godel α) :=
  LinearOrder.lift' Godel.val (fun _ _ h ↦ Godel.ext h)

/-- Bounded order on `Godel α` inherited from `α`. -/
instance instBoundedOrder : BoundedOrder (Godel α) where
  top := ⟨⊤⟩; le_top x := le_top (a := x.val); bot := ⟨⊥⟩; bot_le x := bot_le (a := x.val)

/-- Canonical Gödel commutative residuated lattice on `Godel α` (e.g. `Godel (WithTop ℕ)`). -/
instance instCommResiduatedLattice : CommResiduatedLattice (Godel α) where
  mul x y := ⟨x.val ⊓ y.val⟩; one := ⟨⊤⟩; himp x y := ⟨if x.val ≤ y.val then ⊤ else y.val⟩
  mul_assoc _ _ _ := Godel.ext (inf_assoc _ _ _); one_mul _ := Godel.ext (top_inf_eq _)
  mul_one _ := Godel.ext (inf_top_eq _); mul_comm _ _ := Godel.ext (inf_comm _ _)
  mul_le_iff_le_himp {x y z} := by
    change x.val ⊓ y.val ≤ z.val ↔ y.val ≤ (if x.val ≤ z.val then (⊤ : α) else z.val)
    split_ifs with h
    · exact iff_of_true (inf_le_left.trans h) le_top
    · exact ⟨fun hinf ↦ (inf_le_iff.mp hinf).resolve_left h, fun hyz ↦ inf_le_right.trans hyz⟩

/-- Every `Godel α` is an integral residuated lattice. -/
instance instIsIntegralResiduated : IsIntegralResiduated (Godel α) := ⟨fun x ↦ le_top (a := x.val)⟩

@[simp, grind =] lemma mk_le_mk {a b : α} : (⟨a⟩ : Godel α) ≤ ⟨b⟩ ↔ a ≤ b := Iff.rfl

@[simp, grind =] lemma val_one : (1 : Godel α).val = ⊤ := rfl

@[simp, grind =] lemma val_bot : (⊥ : Godel α).val = ⊥ := rfl

@[simp, grind =] lemma val_top : (⊤ : Godel α).val = ⊤ := rfl

@[simp, grind =] lemma val_mul (x y : Godel α) : (x * y).val = x.val ⊓ y.val := rfl

@[simp, grind =] lemma val_himp (x y : Godel α) :
    (x ⇨ y).val = if x.val ≤ y.val then (⊤ : α) else y.val := rfl
end LinearBounded
/-- `Godel α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (Godel α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α; ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg Godel.val h)⟩

/-- Positive infinite witness: `Godel (WithTop ℕ)` is an infinite integral residuated lattice. -/
theorem infinite_withTop_nat : Infinite (Godel (WithTop ℕ)) :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨(n : WithTop ℕ)⟩ : Godel (WithTop ℕ))) fun _ _ h ↦
    WithTop.coe_inj.mp (congrArg Godel.val h)
end Godel

namespace Prod
/-- Coordinatewise `CommResiduatedLattice` instance on `L × M`. -/
instance instCommResiduatedLattice {L M : Type*}
    [CommResiduatedLattice L] [CommResiduatedLattice M] : CommResiduatedLattice (L × M) where
  mul_le_iff_le_himp :=
    and_congr CommResiduatedLattice.mul_le_iff_le_himp CommResiduatedLattice.mul_le_iff_le_himp

/-- Binary product of integral residuated lattices is integral. -/
instance instIsIntegralResiduated {L M : Type*} [LE L] [One L] [LE M] [One M]
    [IsIntegralResiduated L] [IsIntegralResiduated M] : IsIntegralResiduated (L × M) :=
  ⟨fun x ↦ ⟨IsIntegralResiduated.le_one x.1, IsIntegralResiduated.le_one x.2⟩⟩
end Prod

namespace Pi
/-- Coordinatewise `CommResiduatedLattice` instance on `∀ i, L i`. -/
instance instCommResiduatedLattice {ι : Type*} {L : ι → Type*}
    [∀ i, CommResiduatedLattice (L i)] : CommResiduatedLattice (∀ i, L i) where
  mul_le_iff_le_himp := forall_congr' fun _ ↦ CommResiduatedLattice.mul_le_iff_le_himp

/-- Indexed product of integral residuated lattices is integral. -/
instance instIsIntegralResiduated {ι : Type*} {L : ι → Type*} [∀ i, LE (L i)] [∀ i, One (L i)]
    [∀ i, IsIntegralResiduated (L i)] : IsIntegralResiduated (∀ i, L i) :=
  ⟨fun x i ↦ IsIntegralResiduated.le_one (x i)⟩
end Pi
end ConcreteModels

section HomomorphismsAndIsomorphisms
/-- Predicate stating that a map `f : L → M` preserves `⊔, ⊓, *, ⇨, ⊥, ⊤`. -/
def IsRLHom {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] (f : L → M) : Prop :=
  (∀ x y : L, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧
    (∀ x y : L, f (x * y) = f x * f y) ∧ (∀ x y : L, f (x ⇨ y) = f x ⇨ f y) ∧ f ⊥ = ⊥ ∧ f ⊤ = ⊤

@[simp, grind =] lemma isRLHom_iff {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] {f : L → M} :
    IsRLHom f ↔
      (∀ x y : L, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧
      (∀ x y : L, f (x * y) = f x * f y) ∧ (∀ x y : L, f (x ⇨ y) = f x ⇨ f y) ∧
      f ⊥ = ⊥ ∧ f ⊤ = ⊤ := Iff.rfl

lemma IsRLHom.monotone {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] {f : L → M} (hf : IsRLHom f) : Monotone f :=
  fun _ _ h ↦ inf_eq_left.mp (by rw [← hf.2.1, inf_eq_left.mpr h])

lemma IsRLHom.map_one {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [IsIntegralResiduated L] [CommResiduatedLattice M] [BoundedOrder M] [IsIntegralResiduated M]
    {f : L → M} (hf : IsRLHom f) : f 1 = 1 := by
  rw [IsIntegralResiduated.one_eq_top, IsIntegralResiduated.one_eq_top, hf.2.2.2.2.2]

/-- Bundled homomorphism `L → M` preserving `⊔, ⊓, *, ⇨, ⊥, ⊤`. -/
structure RLHom (L M : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] where
  /-- Underlying function of the homomorphism. -/
  toFun : L → M
  /-- Preservation of `⊔`. -/
  map_sup' : ∀ x y : L, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of `⊓`. -/
  map_inf' : ∀ x y : L, toFun (x ⊓ y) = toFun x ⊓ toFun y
  /-- Preservation of `*`. -/
  map_mul' : ∀ x y : L, toFun (x * y) = toFun x * toFun y
  /-- Preservation of `⇨`. -/
  map_himp' : ∀ x y : L, toFun (x ⇨ y) = toFun x ⇨ toFun y
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of `⊤`. -/
  map_top' : toFun ⊤ = ⊤

namespace RLHom
section Basic
variable {L M N : Type*} [CommResiduatedLattice L] [BoundedOrder L]
  [CommResiduatedLattice M] [BoundedOrder M] [CommResiduatedLattice N] [BoundedOrder N]
/-- `FunLike` instance for `RLHom L M`. -/
instance instFunLike : FunLike (RLHom L M) L M where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

@[ext] lemma ext {f g : RLHom L M} (h : ∀ x : L, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma mk_apply (f : L → M) (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (hm : ∀ x y, f (x * y) = f x * f y)
    (hh : ∀ x y, f (x ⇨ y) = f x ⇨ f y) (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤) (x : L) :
    (mk f hs hi hm hh hb ht) x = f x := rfl

@[simp, grind =] lemma map_sup (f : RLHom L M) (x y : L) : f (x ⊔ y) = f x ⊔ f y := f.map_sup' x y

@[simp, grind =] lemma map_inf (f : RLHom L M) (x y : L) : f (x ⊓ y) = f x ⊓ f y := f.map_inf' x y

@[simp, grind =] lemma map_mul (f : RLHom L M) (x y : L) : f (x * y) = f x * f y := f.map_mul' x y

@[simp, grind =] lemma map_himp (f : RLHom L M) (x y : L) : f (x ⇨ y) = f x ⇨ f y := f.map_himp' x y

@[simp, grind =] lemma map_bot (f : RLHom L M) : f ⊥ = ⊥ := f.map_bot'

@[simp, grind =] lemma map_top (f : RLHom L M) : f ⊤ = ⊤ := f.map_top'

lemma isRLHom (f : RLHom L M) : IsRLHom (f : L → M) :=
  ⟨f.map_sup, f.map_inf, f.map_mul, f.map_himp, f.map_bot, f.map_top⟩

lemma monotone (f : RLHom L M) : Monotone f := f.isRLHom.monotone

@[simp, grind =] theorem map_one [IsIntegralResiduated L] [IsIntegralResiduated M] (f : RLHom L M) :
    f 1 = 1 := f.isRLHom.map_one

@[simp, grind =] theorem map_pow [IsIntegralResiduated L] [IsIntegralResiduated M] (f : RLHom L M)
    (x : L) : ∀ n : ℕ, f (x ^ n) = f x ^ n
  | 0 => by simp
  | n + 1 => by simp [pow_succ, map_pow f x n]

/-- Underlying `BoundedLatticeHom` of an `RLHom`. -/
def toBoundedLatticeHom (f : RLHom L M) : BoundedLatticeHom L M :=
  ⟨⟨⟨f, f.map_sup⟩, f.map_inf⟩, f.map_top, f.map_bot⟩

@[simp, grind =] lemma toBoundedLatticeHom_apply (f : RLHom L M) (x : L) :
    f.toBoundedLatticeHom x = f x := rfl

variable (L) in
/-- Identity `RLHom` on `L`. -/
def id : RLHom L L :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩

@[simp, grind =] lemma id_apply (x : L) : RLHom.id L x = x := rfl

/-- Composition of `RLHom`s. -/
def comp (g : RLHom M N) (f : RLHom L M) : RLHom L N :=
  ⟨fun x ↦ g (f x), fun x y ↦ by rw [f.map_sup, g.map_sup],
    fun x y ↦ by rw [f.map_inf, g.map_inf], fun x y ↦ by rw [f.map_mul, g.map_mul],
    fun x y ↦ by rw [f.map_himp, g.map_himp], by rw [f.map_bot, g.map_bot],
    by rw [f.map_top, g.map_top]⟩

@[simp, grind =] lemma comp_apply (g : RLHom M N) (f : RLHom L M) (x : L) :
    g.comp f x = g (f x) := rfl

@[simp, grind =] lemma id_comp (f : RLHom L M) : (RLHom.id M).comp f = f := rfl

@[simp, grind =] lemma comp_id (f : RLHom L M) : f.comp (RLHom.id L) = f := rfl

lemma comp_assoc {P : Type*} [CommResiduatedLattice P] [BoundedOrder P]
    (h : RLHom N P) (g : RLHom M N) (f : RLHom L M) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Coordinate projection `(∀ j, Q j) → Q i` as an `RLHom`. -/
def proj {ι : Type*} (Q : ι → Type*) [∀ j, CommResiduatedLattice (Q j)] [∀ j, BoundedOrder (Q j)]
    (i : ι) : RLHom (∀ j, Q j) (Q i) :=
  ⟨fun x ↦ x i, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩

@[simp, grind =] lemma proj_apply {ι : Type*} {Q : ι → Type*} [∀ j, CommResiduatedLattice (Q j)]
    [∀ j, BoundedOrder (Q j)] (i : ι) (x : ∀ j, Q j) : proj Q i x = x i := rfl

/-- Universal pairing homomorphism `L → ∀ i, Q i` induced by `f : ∀ i, RLHom L (Q i)`. -/
def pi {ι : Type*} {Q : ι → Type*} [∀ j, CommResiduatedLattice (Q j)] [∀ j, BoundedOrder (Q j)]
    (f : ∀ i, RLHom L (Q i)) : RLHom L (∀ i, Q i) :=
  ⟨fun x i ↦ f i x, fun x y ↦ funext fun i ↦ (f i).map_sup x y,
    fun x y ↦ funext fun i ↦ (f i).map_inf x y, fun x y ↦ funext fun i ↦ (f i).map_mul x y,
    fun x y ↦ funext fun i ↦ (f i).map_himp x y, funext fun i ↦ (f i).map_bot,
    funext fun i ↦ (f i).map_top⟩

@[simp, grind =] lemma pi_apply {ι : Type*} {Q : ι → Type*} [∀ j, CommResiduatedLattice (Q j)]
    [∀ j, BoundedOrder (Q j)] (f : ∀ i, RLHom L (Q i)) (x : L) (i : ι) :
    pi f x i = f i x := rfl

@[simp, grind =] lemma proj_comp_pi {ι : Type*} {Q : ι → Type*} [∀ j, CommResiduatedLattice (Q j)]
    [∀ j, BoundedOrder (Q j)] (f : ∀ i, RLHom L (Q i)) (i : ι) : (proj Q i).comp (pi f) = f i := rfl
end Basic
end RLHom

/-- Bundle an `IsRLHom` map as an `RLHom`. -/
def IsRLHom.toRLHom {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] {f : L → M} (hf : IsRLHom f) : RLHom L M :=
  ⟨f, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩

@[simp, grind =]
lemma IsRLHom.toRLHom_apply {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] {f : L → M} (hf : IsRLHom f) (x : L) :
    hf.toRLHom x = f x := rfl

/-- Bundled isomorphism `L ≃ M` preserving `⊔, ⊓, *, ⇨, ⊥, ⊤`. -/
structure RLIso (L M : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    [CommResiduatedLattice M] [BoundedOrder M] extends L ≃ M, RLHom L M

/-- Underlying residuated-lattice homomorphism of an `RLIso`. -/
add_decl_doc RLIso.toRLHom

namespace RLIso
section Basic
variable {L M N : Type*} [CommResiduatedLattice L] [BoundedOrder L]
  [CommResiduatedLattice M] [BoundedOrder M] [CommResiduatedLattice N] [BoundedOrder N]
/-- `EquivLike` instance for `RLIso L M`. -/
instance instEquivLike : EquivLike (RLIso L M) L M where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective'
    | ⟨⟨_, _, _, _⟩, _, _, _, _, _, _⟩, ⟨⟨_, _, _, _⟩, _, _, _, _, _, _⟩, rfl, rfl => rfl

@[ext] lemma ext {e₁ e₂ : RLIso L M} (h : ∀ x : L, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toEquiv (e : RLIso L M) : ⇑e.toEquiv = ⇑e := rfl

@[simp, grind =] lemma coe_toRLHom (e : RLIso L M) : ⇑e.toRLHom = ⇑e := rfl

@[simp, grind =]
lemma map_sup (e : RLIso L M) (x y : L) : e (x ⊔ y) = e x ⊔ e y := e.toRLHom.map_sup x y

@[simp, grind =]
lemma map_inf (e : RLIso L M) (x y : L) : e (x ⊓ y) = e x ⊓ e y := e.toRLHom.map_inf x y

@[simp, grind =]
lemma map_mul (e : RLIso L M) (x y : L) : e (x * y) = e x * e y := e.toRLHom.map_mul x y

@[simp, grind =]
lemma map_himp (e : RLIso L M) (x y : L) : e (x ⇨ y) = e x ⇨ e y := e.toRLHom.map_himp x y

@[simp, grind =] lemma map_bot (e : RLIso L M) : e ⊥ = ⊥ := e.toRLHom.map_bot

@[simp, grind =] lemma map_top (e : RLIso L M) : e ⊤ = ⊤ := e.toRLHom.map_top

@[simp, grind =] lemma map_one [IsIntegralResiduated L] [IsIntegralResiduated M] (e : RLIso L M) :
    e 1 = 1 := e.toRLHom.map_one

/-- Inverse of an `RLIso`. -/
def symm (e : RLIso L M) : RLIso M L :=
  have h₂ : ∀ {op₁ : L → L → L} {op₂ : M → M → M}, (∀ a b, e (op₁ a b) = op₂ (e a) (e b)) →
      ∀ x y : M, e.toEquiv.symm (op₂ x y) = op₁ (e.toEquiv.symm x) (e.toEquiv.symm y) :=
    fun h x y ↦ (EquivLike.injective e) <| (e.right_inv _).trans <|
      (congrArg₂ _ (e.right_inv x) (e.right_inv y)).symm.trans (h _ _).symm
  { toEquiv := e.toEquiv.symm
    map_sup' := h₂ e.map_sup, map_inf' := h₂ e.map_inf
    map_mul' := h₂ e.map_mul, map_himp' := h₂ e.map_himp
    map_bot' := (EquivLike.injective e) ((e.right_inv ⊥).trans e.map_bot.symm)
    map_top' := (EquivLike.injective e) ((e.right_inv ⊤).trans e.map_top.symm) }

@[simp, grind =] lemma symm_symm (e : RLIso L M) : RLIso.symm (RLIso.symm e) = e := by ext; rfl

@[simp, grind =]
lemma symm_apply_apply (e : RLIso L M) (x : L) : RLIso.symm e (e x) = x := e.left_inv x

@[simp, grind =]
lemma apply_symm_apply (e : RLIso L M) (y : M) : e (RLIso.symm e y) = y := e.right_inv y

@[simp, grind =] theorem map_le_map_iff (e : RLIso L M) {x y : L} : e x ≤ e y ↔ x ≤ y :=
  ⟨fun h ↦ by simpa using (RLIso.symm e).toRLHom.monotone h, fun h ↦ e.toRLHom.monotone h⟩

/-- Underlying order isomorphism of an `RLIso`. -/
def toOrderIso (e : RLIso L M) : L ≃o M := ⟨e.toEquiv, e.map_le_map_iff⟩

@[simp, grind =] lemma toOrderIso_apply (e : RLIso L M) (x : L) : e.toOrderIso x = e x := rfl

@[simp, grind =]
lemma toOrderIso_symm_apply (e : RLIso L M) (y : M) : e.toOrderIso.symm y = RLIso.symm e y := rfl

variable (L) in
/-- Identity `RLIso` on `L`. -/
def refl : RLIso L L := { Equiv.refl L, RLHom.id L with }

@[simp, grind =] lemma refl_apply (x : L) : RLIso.refl L x = x := rfl

/-- Composition of `RLIso`s. -/
def trans (e₁ : RLIso L M) (e₂ : RLIso M N) : RLIso L N :=
  { e₁.toEquiv.trans e₂.toEquiv, e₂.toRLHom.comp e₁.toRLHom with }

@[simp, grind =]
lemma trans_apply (e₁ : RLIso L M) (e₂ : RLIso M N) (x : L) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =] lemma toRLHom_refl : (RLIso.refl L).toRLHom = RLHom.id L := rfl

@[simp, grind =] lemma toRLHom_trans (e₁ : RLIso L M) (e₂ : RLIso M N) :
    (e₁.trans e₂).toRLHom = e₂.toRLHom.comp e₁.toRLHom := rfl

@[simp, grind =]
lemma symm_comp_toRLHom (e : RLIso L M) : (RLIso.symm e).toRLHom.comp e.toRLHom = RLHom.id L :=
  RLHom.ext (symm_apply_apply e)

@[simp, grind =]
lemma toRLHom_comp_symm (e : RLIso L M) : e.toRLHom.comp (RLIso.symm e).toRLHom = RLHom.id M :=
  RLHom.ext (apply_symm_apply e)
end Basic
end RLIso
end HomomorphismsAndIsomorphisms

section FiltersAndCongruencesBridge
namespace ResiduatedLattice.RLFilter
section Commutative
variable {L : Type*} [CommResiduatedLattice L]
/-- Every multiplicative `1`-filter on a commutative residuated lattice is normal. -/
def toNormalRLFilter (F : RLFilter L) : NormalRLFilter L :=
  have hcomm : IsComm L := fun x y ↦ mul_comm x y
  ⟨F.val, hcomm.isNormalRLFilter_of_isMultiplicativeOneFilter F.property⟩

lemma toNormalRLFilter_def (F : RLFilter L) : (F.toNormalRLFilter : Set L) = (F : Set L) := rfl

@[simp, grind =]
lemma mem_toNormalRLFilter {F : RLFilter L} {x : L} : x ∈ F.toNormalRLFilter ↔ x ∈ F := Iff.rfl

@[simp, grind =]
lemma toNormalRLFilter_toRLFilter (F : NormalRLFilter L) : F.toRLFilter.toNormalRLFilter = F := rfl

@[simp, grind =]
lemma toRLFilter_toNormalRLFilter (F : RLFilter L) : F.toNormalRLFilter.toRLFilter = F := rfl

/-- Congruence relation associated to an `RLFilter` on a commutative residuated lattice. -/
def toCon (F : RLFilter L) : RLCon L := cTheta F.toNormalRLFilter

lemma toCon_def (F : RLFilter L) : F.toCon = cTheta F.toNormalRLFilter := rfl

@[simp, grind =] theorem mem_toCon_iff {F : RLFilter L} {x y : L} :
    (x, y) ∈ F.toCon ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := by
  rw [toCon_def, mem_cTheta_iff, CommResiduatedLattice.ldiv_eq_himp,
    CommResiduatedLattice.ldiv_eq_himp, mem_toNormalRLFilter, mem_toNormalRLFilter]

/-- Canonical order isomorphism `RLFilter L ≃o RLCon L` on a commutative residuated lattice. -/
def rlFilterOrderIsoRLCon : RLFilter L ≃o RLCon L where
  toFun := toCon; invFun θ := (upOneOfRLCon θ).toRLFilter
  left_inv F := by simp [toCon_def]
  right_inv θ := by simp [toCon_def]
  map_rel_iff' {F G} :=
    cThetaOrderIso.map_rel_iff' (a := F.toNormalRLFilter) (b := G.toNormalRLFilter)

@[simp, grind =]
lemma rlFilterOrderIsoRLCon_apply (F : RLFilter L) : rlFilterOrderIsoRLCon F = F.toCon := rfl

@[simp, grind =] lemma rlFilterOrderIsoRLCon_symm_apply (θ : RLCon L) :
    rlFilterOrderIsoRLCon.symm θ = (upOneOfRLCon θ).toRLFilter := rfl

/-- Explicit membership characterization for the join `F ⊔ G` of two filters. -/
theorem mem_sup_iff {F G : RLFilter L} {x : L} :
    x ∈ F ⊔ G ↔ ∃ a ∈ F, ∃ b ∈ G, a * b ≤ x := by
  let H : RLFilter L :=
    ⟨{y : L | ∃ a ∈ F, ∃ b ∈ G, a * b ≤ y}, ⟨1, F.one_mem, 1, G.one_mem, by simp⟩,
     fun _ _ ⟨a, ha, b, hb, hle⟩ hxy ↦ ⟨a, ha, b, hb, hle.trans hxy⟩,
     fun _ _ ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
       ⟨a₁ ⊓ a₂, F.inf_mem ha₁ ha₂, b₁ ⊓ b₂, G.inf_mem hb₁ hb₂,
        le_inf ((CommResiduatedLattice.mul_le_mul inf_le_left inf_le_left).trans h₁)
          ((CommResiduatedLattice.mul_le_mul inf_le_right inf_le_right).trans h₂)⟩,
     fun _ _ ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
       ⟨a₁ * a₂, F.mul_mem ha₁ ha₂, b₁ * b₂, G.mul_mem hb₁ hb₂, by
         calc (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by ac_rfl
           _ ≤ _ := CommResiduatedLattice.mul_le_mul h₁ h₂⟩⟩
  have hsup : F ⊔ G = H := le_antisymm
    (sup_le (fun a ha ↦ ⟨a, ha, 1, G.one_mem, (mul_one a).le⟩)
      (fun b hb ↦ ⟨1, F.one_mem, b, hb, (one_mul b).le⟩))
    (fun _ ⟨a, ha, b, hb, hle⟩ ↦ (F ⊔ G).mem_of_le
      ((F ⊔ G).mul_mem ((le_sup_left : F ≤ F ⊔ G) ha) ((le_sup_right : G ≤ F ⊔ G) hb)) hle)
  rw [hsup]; rfl

private lemma list_prod_mem {F : RLFilter L} : ∀ {l : List L}, (∀ a ∈ l, a ∈ F) → l.prod ∈ F
  | [], _ => F.one_mem
  | a :: _t, hl => F.mul_mem (hl a List.mem_cons_self)
      (list_prod_mem fun b hb ↦ hl b (List.mem_cons_of_mem a hb))

private lemma map_one_inf_prod_le : ∀ l : List L, (l.map (1 ⊓ ·)).prod ≤ l.prod
  | [] => le_rfl
  | d :: ds => by
    simpa using CommResiduatedLattice.mul_le_mul (inf_le_right : 1 ⊓ d ≤ d) (map_one_inf_prod_le ds)

private lemma map_one_inf_prod_le_one : ∀ l : List L, (l.map (1 ⊓ ·)).prod ≤ 1
  | [] => le_rfl
  | d :: ds => by
    simpa using CommResiduatedLattice.mul_le_mul (inf_le_left : 1 ⊓ d ≤ 1)
      (map_one_inf_prod_le_one ds)

/-- Explicit membership characterization for an arbitrary supremum `sSup 𝒮` of filters:
`x ∈ sSup 𝒮` iff some finite product of elements drawn from filters in `𝒮` lies below `x`. -/
theorem mem_sSup_iff {𝒮 : Set (RLFilter L)} {x : L} :
    x ∈ sSup 𝒮 ↔ ∃ l : List L, (∀ a ∈ l, ∃ F ∈ 𝒮, a ∈ F) ∧ l.prod ≤ x := by
  let S : Set L := {y : L | ∃ l : List L, (∀ a ∈ l, ∃ F ∈ 𝒮, a ∈ F) ∧ l.prod ≤ y}
  have hmul : ∀ ⦃y₁ y₂ : L⦄, y₁ ∈ S → y₂ ∈ S → y₁ * y₂ ∈ S := fun _ _ ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ ↦
    ⟨l₁ ++ l₂, fun a ha ↦ (List.mem_append.mp ha).elim (hl₁ a) (hl₂ a), by
      rw [List.prod_append]; exact CommResiduatedLattice.mul_le_mul h₁ h₂⟩
  have hinf_prod : ∀ (m₁ m₂ : List L), (∀ a ∈ m₁, ∃ F ∈ 𝒮, a ∈ F) → (∀ b ∈ m₂, ∃ F ∈ 𝒮, b ∈ F) →
      ∃ l : List L, (∀ c ∈ l, ∃ F ∈ 𝒮, c ∈ F) ∧ l.prod ≤ m₁.prod ⊓ m₂.prod := by
    intro m₁; induction m₁ with
    | nil =>
      refine fun m₂ _ hm₂ ↦ ⟨m₂.map (1 ⊓ ·), fun c hc ↦ ?_,
        le_inf (map_one_inf_prod_le_one m₂) (map_one_inf_prod_le m₂)⟩
      rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
      obtain ⟨F, hF, hbF⟩ := hm₂ b hb; exact ⟨F, hF, F.inf_mem F.one_mem hbF⟩
    | cons a t ih =>
      intro m₂ hm₁ hm₂
      obtain ⟨F₀, hF₀, haF₀⟩ := hm₁ a List.mem_cons_self
      obtain ⟨l', hl', hle'⟩ := ih m₂ (fun u hu ↦ hm₁ u (List.mem_cons_of_mem a hu)) hm₂
      refine ⟨(a ⊓ 1) :: l'.map (1 ⊓ ·), fun c hc ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨F₀, hF₀, F₀.inf_mem haF₀ F₀.one_mem⟩
        · rcases List.mem_map.mp hc' with ⟨d, hd, rfl⟩
          obtain ⟨F, hF, hdF⟩ := hl' d hd; exact ⟨F, hF, F.inf_mem F.one_mem hdF⟩
      · have hp := (map_one_inf_prod_le l').trans hle'
        rw [List.prod_cons, List.prod_cons]
        exact le_inf (CommResiduatedLattice.mul_le_mul inf_le_left (hp.trans inf_le_left))
          ((CommResiduatedLattice.mul_le_mul inf_le_right (hp.trans inf_le_right)).trans_eq
            (one_mul _))
  let H : RLFilter L := ⟨S, ⟨[], by simp, by simp⟩,
    fun _ _ ⟨l, hl, hle⟩ hxy ↦ ⟨l, hl, hle.trans hxy⟩,
    fun _ _ ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ ↦ let ⟨l, hl, hle⟩ := hinf_prod l₁ l₂ hl₁ hl₂
      ⟨l, hl, hle.trans (inf_le_inf h₁ h₂)⟩, hmul⟩
  have hsup : sSup 𝒮 = H := le_antisymm
    (sSup_le fun F hF a ha ↦ ⟨[a], fun b hb ↦ by
      rw [List.mem_singleton.mp hb]; exact ⟨F, hF, ha⟩, by simp⟩)
    (fun _ ⟨l, hl, hle⟩ ↦ (sSup 𝒮).mem_of_le
      (list_prod_mem fun a ha ↦ let ⟨F, hF, haF⟩ := hl a ha; le_sSup hF haF) hle)
  rw [hsup]; rfl

/-- Coset `{x : L | (a ⇨ x) * (x ⇨ a) ∈ F}` of `a : L` modulo an `RLFilter` `F`. -/
def coset (F : RLFilter L) (a : L) : Set L := {x : L | (a ⇨ x) * (x ⇨ a) ∈ F}

@[simp, grind =]
lemma mem_coset_iff {F : RLFilter L} {a x : L} : x ∈ F.coset a ↔ (a ⇨ x) * (x ⇨ a) ∈ F := Iff.rfl

/-- Cosets are monotone with respect to filter inclusion. -/
theorem coset_mono {F G : RLFilter L} (h : F ≤ G) (a : L) : F.coset a ⊆ G.coset a :=
  fun _ hx ↦ h hx
end Commutative

section Integral
variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
private lemma mem_bot_iff_one_le {x : L} : x ∈ (⊥ : RLFilter L) ↔ 1 ≤ x :=
  ⟨fun h ↦ h ⟨{y : L | 1 ≤ y}, le_rfl, fun _ _ ha hab ↦ ha.trans hab, fun _ _ ha hb ↦ le_inf ha hb,
    fun _ _ ha hb ↦ by simpa using CommResiduatedLattice.mul_le_mul ha hb⟩,
   fun hx F ↦ F.mem_of_le F.one_mem hx⟩

/-- In an integral commutative residuated lattice, membership in `⊥ : RLFilter L` is `x = 1`. -/
@[grind =] theorem mem_bot_iff_eq_one {x : L} : x ∈ (⊥ : RLFilter L) ↔ x = 1 := by
  rw [mem_bot_iff_one_le, IsIntegralResiduated.one_le_iff]

/-- Equivalence between multiplicative `1`-filters and deductive systems in an integral
commutative residuated lattice. -/
theorem isMultiplicativeOneFilter_iff_deductive {F : Set L} :
    IsMultiplicativeOneFilter F ↔ (1 : L) ∈ F ∧ ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F := by
  refine ⟨fun ⟨h1, hup, _, hmul⟩ ↦ ⟨h1, fun x y hx hxy ↦
      hup (hmul hx hxy) (CommResiduatedLattice.mul_himp_le x y)⟩, fun ⟨h1, hmp⟩ ↦ ?_⟩
  have hup : ∀ ⦃x y : L⦄, x ∈ F → x ≤ y → y ∈ F := fun x y hx hxy ↦
    hmp hx (by rwa [CommResiduatedLattice.le_iff_himp_eq_one.mp hxy])
  have hmul : ∀ ⦃x y : L⦄, x ∈ F → y ∈ F → x * y ∈ F := fun x y hx hy ↦
    hmp hx (hup hy (CommResiduatedLattice.le_himp_mul x y))
  exact ⟨h1, hup, fun x y hx hy ↦ hup (hmul hx hy) (CommResiduatedLattice.mul_le_inf x y), hmul⟩

/-- Construct an `RLFilter` from a deductive system (containing `1` and closed under modus
ponens). -/
def ofDeductive (F : Set L) (h1 : (1 : L) ∈ F)
    (hmp : ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F) : RLFilter L :=
  ⟨F, isMultiplicativeOneFilter_iff_deductive.mpr ⟨h1, hmp⟩⟩

@[simp, grind =] lemma mem_ofDeductive (F : Set L) (h1 : (1 : L) ∈ F)
    (hmp : ∀ ⦃x y : L⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F) {x : L} :
    x ∈ ofDeductive F h1 hmp ↔ x ∈ F := Iff.rfl

/-- Membership in `F.coset a` coincides with `(a, x) ∈ cTheta F.toNormalRLFilter`. -/
theorem mem_coset_iff_mem_cTheta {F : RLFilter L} {a x : L} :
    x ∈ F.coset a ↔ (a, x) ∈ cTheta F.toNormalRLFilter := by
  rw [mem_coset_iff, mem_cTheta_iff, CommResiduatedLattice.ldiv_eq_himp,
    CommResiduatedLattice.ldiv_eq_himp, mem_toNormalRLFilter]
  exact ⟨fun h ↦ ⟨F.mem_of_le h (CommResiduatedLattice.mul_le_left _ _),
      F.mem_of_le h (CommResiduatedLattice.mul_le_right _ _)⟩, fun ⟨h₁, h₂⟩ ↦ F.mul_mem h₁ h₂⟩

/-- Every element belongs to its own filter coset `F.coset a`. -/
theorem self_mem_coset (F : RLFilter L) (a : L) : a ∈ F.coset a := by
  rw [mem_coset_iff, CommResiduatedLattice.himp_self, one_mul]; exact F.one_mem

/-- The coset of `1` modulo `F` is `F` itself. -/
@[simp, grind =] theorem one_coset (F : RLFilter L) : F.coset 1 = (F : Set L) := by
  ext x; simp [mem_coset_iff, CommResiduatedLattice.one_himp, CommResiduatedLattice.himp_one]

/-- Two cosets `F.coset a` and `F.coset b` coincide if and only if `(a, b) ∈ F.toCon`. -/
theorem coset_eq_coset_iff {F : RLFilter L} {a b : L} :
    F.coset a = F.coset b ↔ (a, b) ∈ F.toCon := by
  refine ⟨fun heq ↦ F.toCon.isLatticeCongruence.symm
    (mem_coset_iff_mem_cTheta.mp (heq ▸ F.self_mem_coset a)), fun hab ↦ ?_⟩
  ext x; rw [mem_coset_iff_mem_cTheta, mem_coset_iff_mem_cTheta]
  exact ⟨fun hax ↦ F.toCon.isLatticeCongruence.trans (F.toCon.isLatticeCongruence.symm hab) hax,
    fun hbx ↦ F.toCon.isLatticeCongruence.trans hab hbx⟩

/-- Any two cosets modulo `F` are either disjoint or equal. -/
theorem coset_disjoint_or_eq (F : RLFilter L) (a b : L) :
    Disjoint (F.coset a) (F.coset b) ∨ F.coset a = F.coset b := by
  by_cases h : ∃ x, x ∈ F.coset a ∧ x ∈ F.coset b
  · obtain ⟨x, hxa, hxb⟩ := h
    exact Or.inr (coset_eq_coset_iff.mpr <| F.toCon.isLatticeCongruence.trans
      (mem_coset_iff_mem_cTheta.mp hxa)
      (F.toCon.isLatticeCongruence.symm (mem_coset_iff_mem_cTheta.mp hxb)))
  · exact Or.inl (Set.disjoint_left.mpr fun x hxa hxb ↦ h ⟨x, hxa, hxb⟩)

/-- Principal multiplicative `1`-filter `{x : L | ∃ n : ℕ, a ^ n ≤ x}` generated by `a`. -/
def principal (a : L) : RLFilter L :=
  ⟨{x : L | ∃ n : ℕ, a ^ n ≤ x}, ⟨0, by simp⟩, fun _ _ ⟨n, hn⟩ hxy ↦ ⟨n, hn.trans hxy⟩,
    fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, pow_add a m n ▸
      (CommResiduatedLattice.mul_le_inf _ _).trans (inf_le_inf hm hn)⟩,
    fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, pow_add a m n ▸ CommResiduatedLattice.mul_le_mul hm hn⟩⟩

@[simp, grind =]
theorem mem_principal_iff {a x : L} : x ∈ principal a ↔ ∃ n : ℕ, a ^ n ≤ x := Iff.rfl

/-- Every element `a` belongs to the principal multiplicative `1`-filter `principal a`. -/
theorem self_mem_principal (a : L) : a ∈ principal a := ⟨1, by simp⟩

@[simp, grind =] theorem principal_le_iff {a : L} {F : RLFilter L} : principal a ≤ F ↔ a ∈ F := by
  refine ⟨fun h ↦ h (self_mem_principal a), fun ha x ⟨n, hn⟩ ↦ ?_⟩
  have hpow : ∀ k : ℕ, a ^ k ∈ F := fun k ↦ by
    induction k with
    | zero => simpa using F.one_mem
    | succ k ih => simpa [pow_succ] using F.mul_mem ih ha
  exact F.mem_of_le (hpow n) hn

/-- Membership criterion for `F ⊔ principal a`: `x ∈ F ⊔ principal a ↔ ∃ n : ℕ, a ^ n ⇨ x ∈ F`. -/
theorem mem_sup_principal_iff {F : RLFilter L} {a x : L} :
    x ∈ F ⊔ principal a ↔ ∃ n : ℕ, a ^ n ⇨ x ∈ F := by
  rw [mem_sup_iff]
  exact ⟨fun ⟨b, hb, _, ⟨n, hn⟩, hbc⟩ ↦ ⟨n, F.mem_of_le hb <|
      CommResiduatedLattice.mul_le_iff_le_himp.mp <|
        (CommResiduatedLattice.mul_le_mul hn le_rfl).trans (mul_comm b _ ▸ hbc)⟩,
    fun ⟨n, hn⟩ ↦ ⟨a ^ n ⇨ x, hn, a ^ n, ⟨n, le_rfl⟩,
      mul_comm (a ^ n ⇨ x) (a ^ n) ▸ CommResiduatedLattice.mul_himp_le _ _⟩⟩

/-- Pullback of an `RLFilter` along an `RLHom`. -/
def comap {M : Type*} [BoundedOrder L] [CommResiduatedLattice M] [BoundedOrder M]
    [IsIntegralResiduated M] (f : RLHom L M) (G : RLFilter M) : RLFilter L :=
  ⟨f ⁻¹' (G : Set M), by change f 1 ∈ G; rw [f.map_one]; exact G.one_mem,
    fun _ _ ha hab ↦ G.mem_of_le ha (f.monotone hab),
    fun x y hx hy ↦ by change f (x ⊓ y) ∈ G; rw [f.map_inf]; exact G.inf_mem hx hy,
    fun x y hx hy ↦ by change f (x * y) ∈ G; rw [f.map_mul]; exact G.mul_mem hx hy⟩

@[simp, norm_cast] lemma coe_comap {M : Type*} [BoundedOrder L] [CommResiduatedLattice M]
    [BoundedOrder M] [IsIntegralResiduated M] (f : RLHom L M) (G : RLFilter M) :
    ((comap f G : RLFilter L) : Set L) = f ⁻¹' (G : Set M) := rfl

@[simp, grind =] lemma mem_comap_iff {M : Type*} [BoundedOrder L] [CommResiduatedLattice M]
    [BoundedOrder M] [IsIntegralResiduated M] (f : RLHom L M) (G : RLFilter M) {x : L} :
    x ∈ comap f G ↔ f x ∈ G := Iff.rfl

@[simp, grind =] lemma comap_id [BoundedOrder L] (F : RLFilter L) : comap (RLHom.id L) F = F := rfl

@[simp, grind =] lemma comap_comp {M N : Type*} [BoundedOrder L] [CommResiduatedLattice M]
    [BoundedOrder M] [IsIntegralResiduated M] [CommResiduatedLattice N] [BoundedOrder N]
    [IsIntegralResiduated N] (g : RLHom M N) (f : RLHom L M) (H : RLFilter N) :
    comap (g.comp f) H = comap f (comap g H) := rfl
end Integral
end ResiduatedLattice.RLFilter
end FiltersAndCongruencesBridge

section KernelsAndQuotients
open ResiduatedLattice
namespace RLHom
section Ker
variable {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]
  [CommResiduatedLattice M] [BoundedOrder M] [IsIntegralResiduated M]
/-- Deductive kernel `{x : L | f x = 1}` of an `RLHom`. -/
def ker (f : RLHom L M) : RLFilter L :=
  RLFilter.ofDeductive {x : L | f x = 1} f.map_one fun {x y} hx hxy ↦ by
    have hle : f x ≤ f y := CommResiduatedLattice.le_iff_himp_eq_one.mpr (f.map_himp x y ▸ hxy)
    exact IsIntegralResiduated.one_le_iff.mp (hx ▸ hle)

lemma ker_def (f : RLHom L M) : (f.ker : Set L) = {x : L | f x = 1} := rfl

@[simp, grind =] lemma mem_ker_iff {f : RLHom L M} {x : L} : x ∈ f.ker ↔ f x = 1 := Iff.rfl

theorem ker_eq_comap_bot (f : RLHom L M) : f.ker = RLFilter.comap f ⊥ := by
  ext x; simp [RLFilter.mem_bot_iff_eq_one]

/-- Congruence associated to `f.ker` is the kernel equivalence relation `f x = f y`. -/
@[grind =]
theorem mem_ker_toCon_iff (f : RLHom L M) {x y : L} : (x, y) ∈ f.ker.toCon ↔ f x = f y := by
  rw [RLFilter.mem_toCon_iff, mem_ker_iff, mem_ker_iff, f.map_himp, f.map_himp,
    CommResiduatedLattice.himp_eq_one_iff, CommResiduatedLattice.himp_eq_one_iff, le_antisymm_iff]

/-- An `RLHom` is injective if and only if its kernel is `⊥`. -/
theorem injective_iff_ker_eq_bot (f : RLHom L M) : Function.Injective f ↔ f.ker = ⊥ := by
  refine ⟨fun hinj ↦ RLFilter.ext fun x ↦ ?_, fun hker x y hxy ↦ ?_⟩
  · simp only [mem_ker_iff, RLFilter.mem_bot_iff_eq_one]
    exact ⟨fun h ↦ hinj (h.trans f.map_one.symm), fun h ↦ h ▸ f.map_one⟩
  · have hmem : (x, y) ∈ f.ker.toCon := (f.mem_ker_toCon_iff).mpr hxy
    rw [hker, RLFilter.mem_toCon_iff, RLFilter.mem_bot_iff_eq_one, RLFilter.mem_bot_iff_eq_one,
      CommResiduatedLattice.himp_eq_one_iff, CommResiduatedLattice.himp_eq_one_iff] at hmem
    exact le_antisymm hmem.1 hmem.2

@[simp, grind =] lemma ker_id : (RLHom.id L).ker = ⊥ :=
  (injective_iff_ker_eq_bot (RLHom.id L)).mp Function.injective_id
end Ker
end RLHom

namespace ResiduatedLattice.QuotientRL
section Commutative
variable {L : Type*} [CommResiduatedLattice L] (θ : RLCon L)
/-- Canonical `CommResiduatedLattice` instance on `QuotientRL θ`. -/
instance instCommResiduatedLattice : CommResiduatedLattice (QuotientRL θ) where
  __ := instResiduatedLattice θ
  mul_comm := Quotient.ind₂ fun x y ↦ Quotient.sound (by
    change (x * y, y * x) ∈ θ; rw [mul_comm]; exact θ.isLatticeCongruence.refl _)
  himp := Quotient.map₂ (· ⇨ ·) fun _ _ h₁ _ _ h₂ ↦ θ.isRLCongruence.2.2.1 h₁ h₂
  mul_le_iff_le_himp {x y z} := (instResiduatedLattice θ).mul_le_iff_le_ldiv x y z

@[simp, grind =] theorem mk_himp (x y : L) : mk θ (x ⇨ y) = mk θ x ⇨ mk θ y := rfl
end Commutative

section BoundedAndIntegral
/-- Canonical `BoundedOrder` instance on `QuotientRL θ` when `A` is bounded. -/
instance instBoundedOrder {A : Type*} [ResiduatedLattice A] [BoundedOrder A] (θ : RLCon A) :
    BoundedOrder (QuotientRL θ) where
  bot := mk θ ⊥; top := mk θ ⊤
  bot_le := Quotient.ind fun _ ↦ θ.isLatticeCongruence.leModCon_of_le bot_le
  le_top := Quotient.ind fun _ ↦ θ.isLatticeCongruence.leModCon_of_le le_top

@[simp, grind =] theorem mk_bot {A : Type*} [ResiduatedLattice A] [BoundedOrder A] (θ : RLCon A) :
    mk θ (⊥ : A) = ⊥ := rfl

@[simp, grind =] theorem mk_top {A : Type*} [ResiduatedLattice A] [BoundedOrder A] (θ : RLCon A) :
    mk θ (⊤ : A) = ⊤ := rfl

/-- Quotient of an integral residuated lattice is integral. -/
instance instIsIntegralResiduated {A : Type*} [ResiduatedLattice A] [IsIntegralResiduated A]
    (θ : RLCon A) : IsIntegralResiduated (QuotientRL θ) where
  le_one := Quotient.ind fun x ↦
    θ.isLatticeCongruence.leModCon_of_le (IsIntegralResiduated.le_one x)

@[simp, grind =]
theorem mk_eq_one_iff {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]
    (θ : RLCon L) {x : L} : mk θ x = 1 ↔ x ∈ upOneOfRLCon θ := by
  rw [← mk_one (θ := θ), mk_eq_mk_iff, mem_upOneOfRLCon_iff]
  exact ⟨fun h ↦ (θ.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mp h).2,
    fun h ↦ θ.isLatticeCongruence.mem_iff_leModCon_and_leModCon.mpr
      ⟨θ.isLatticeCongruence.leModCon_of_le (IsIntegralResiduated.le_one x), h⟩⟩
end BoundedAndIntegral

section Homomorphisms
variable {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
/-- Canonical surjective quotient projection `RLHom L (QuotientRL θ)`. -/
def mkRLHom (θ : RLCon L) : RLHom L (QuotientRL θ) :=
  ⟨mk θ, mk_sup θ, mk_inf θ, mk_mul θ, mk_himp θ, mk_bot θ, mk_top θ⟩

lemma mkRLHom_def (θ : RLCon L) : (mkRLHom θ : L → QuotientRL θ) = mk θ := rfl

@[simp, grind =] lemma mkRLHom_apply (θ : RLCon L) (x : L) : mkRLHom θ x = mk θ x := rfl

theorem mkRLHom_surjective (θ : RLCon L) : Function.Surjective (mkRLHom θ) :=
  Quotient.mk_surjective
variable [IsIntegralResiduated L]
@[simp, grind =]
theorem ker_mkRLHom (θ : RLCon L) : (mkRLHom θ).ker = (upOneOfRLCon θ).toRLFilter := by
  ext x; exact mk_eq_one_iff θ

/-- The congruence induced by `(mkRLHom θ).ker` recovers `θ`. -/
@[grind =] theorem ker_mkRLHom_toCon (θ : RLCon L) : (mkRLHom θ).ker.toCon = θ := by
  rw [ker_mkRLHom, RLFilter.toCon_def, RLFilter.toNormalRLFilter_toRLFilter, cTheta_upOneOfRLCon]
variable [CommResiduatedLattice M] [BoundedOrder M] [IsIntegralResiduated M]
/-- Universal quotient lift: any `f : RLHom L M` with `θ ≤ f.ker.toCon` descends to
`QuotientRL θ`. -/
def liftRLHom (θ : RLCon L) (f : RLHom L M) (hθ : θ ≤ f.ker.toCon) :
    RLHom (QuotientRL θ) M where
  toFun := Quotient.lift f fun x y h ↦ (f.mem_ker_toCon_iff (x := x) (y := y)).mp (hθ h)
  map_sup' := Quotient.ind₂ f.map_sup; map_inf' := Quotient.ind₂ f.map_inf
  map_mul' := Quotient.ind₂ f.map_mul; map_himp' := Quotient.ind₂ f.map_himp
  map_bot' := f.map_bot; map_top' := f.map_top

@[simp, grind =] lemma liftRLHom_mk (θ : RLCon L) (f : RLHom L M) (hθ : θ ≤ f.ker.toCon) (x : L) :
    liftRLHom θ f hθ (mk θ x) = f x := rfl

@[simp, grind =]
lemma liftRLHom_comp_mkRLHom (θ : RLCon L) (f : RLHom L M) (hθ : θ ≤ f.ker.toCon) :
    (liftRLHom θ f hθ).comp (mkRLHom θ) = f := rfl

theorem liftRLHom_unique (θ : RLCon L) (f : RLHom L M) (hθ : θ ≤ f.ker.toCon)
    {g : RLHom (QuotientRL θ) M} (hg : g.comp (mkRLHom θ) = f) : g = liftRLHom θ f hθ :=
  RLHom.ext (Quotient.ind fun x ↦ DFunLike.congr_fun hg x)

/-- The descended homomorphism `liftRLHom θ f hθ` is injective if and only if `f.ker.toCon = θ`. -/
theorem injective_liftRLHom_iff (θ : RLCon L) (f : RLHom L M) (hθ : θ ≤ f.ker.toCon) :
    Function.Injective (liftRLHom θ f hθ) ↔ f.ker.toCon = θ := by
  refine ⟨fun hinj ↦ le_antisymm ?_ hθ, fun heq q₁ q₂ hq ↦ ?_⟩
  · rintro ⟨x, y⟩ hxy
    exact (mk_eq_mk_iff θ).mp (hinj (by simpa using (f.mem_ker_toCon_iff).mp hxy))
  · induction q₁ using Quotient.ind with | _ x =>
    induction q₂ using Quotient.ind with | _ y =>
      rw [← mk_def, ← mk_def, liftRLHom_mk, liftRLHom_mk] at hq
      exact (mk_eq_mk_iff θ).mpr (heq ▸ (f.mem_ker_toCon_iff).mpr hq)
end Homomorphisms
end ResiduatedLattice.QuotientRL

namespace RLHom
section FirstIsomorphism
variable {L M : Type*} [CommResiduatedLattice L] [BoundedOrder L]
  [CommResiduatedLattice M] [BoundedOrder M]
/-- Image subalgebra `{y : M // y ∈ Set.range f}` of an `RLHom`. -/
@[ext] structure range (f : RLHom L M) where
  /-- Underlying element of `M`. -/
  val : M
  /-- Witness that `val` lies in `Set.range f`. -/
  property : val ∈ Set.range f

namespace range
/-- Lattice structure on `RLHom.range f` inherited from `M`. -/
instance instLattice (f : RLHom L M) : Lattice f.range where
  le a b := a.val ≤ b.val; lt a b := a.val < b.val; le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := range.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.val ⊔ b.val, by
    rcases a with ⟨_, x, rfl⟩; rcases b with ⟨_, y, rfl⟩; exact ⟨x ⊔ y, f.map_sup x y⟩⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le a b c := sup_le (a := a.val) (b := b.val) (c := c.val)
  inf a b := ⟨a.val ⊓ b.val, by
    rcases a with ⟨_, x, rfl⟩; rcases b with ⟨_, y, rfl⟩; exact ⟨x ⊓ y, f.map_inf x y⟩⟩
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val)
  le_inf a b c := le_inf (a := b.val) (b := c.val) (c := a.val)

/-- Bounded order structure on `RLHom.range f`. -/
instance instBoundedOrder (f : RLHom L M) : BoundedOrder f.range where
  bot := ⟨⊥, ⊥, f.map_bot⟩; bot_le a := bot_le (a := a.val)
  top := ⟨⊤, ⊤, f.map_top⟩; le_top a := le_top (a := a.val)

/-- Commutative residuated lattice structure on `RLHom.range f`. -/
instance instCommResiduatedLattice [IsIntegralResiduated L] [IsIntegralResiduated M]
    (f : RLHom L M) : CommResiduatedLattice f.range where
  mul a b := ⟨a.val * b.val, by
    rcases a with ⟨_, x, rfl⟩; rcases b with ⟨_, y, rfl⟩; exact ⟨x * y, f.map_mul x y⟩⟩
  one := ⟨1, 1, f.map_one⟩
  himp a b := ⟨a.val ⇨ b.val, by
    rcases a with ⟨_, x, rfl⟩; rcases b with ⟨_, y, rfl⟩; exact ⟨x ⇨ y, f.map_himp x y⟩⟩
  mul_assoc _ _ _ := range.ext (mul_assoc _ _ _); one_mul _ := range.ext (one_mul _)
  mul_one _ := range.ext (mul_one _); mul_comm _ _ := range.ext (mul_comm _ _)
  mul_le_iff_le_himp := CommResiduatedLattice.mul_le_iff_le_himp

/-- `RLHom.range f` is integral. -/
instance instIsIntegralResiduated [IsIntegralResiduated L] [IsIntegralResiduated M]
    (f : RLHom L M) : IsIntegralResiduated f.range := ⟨fun a ↦ IsIntegralResiduated.le_one a.val⟩

@[simp, grind =] lemma val_bot (f : RLHom L M) : (⊥ : f.range).val = ⊥ := rfl

@[simp, grind =] lemma val_top (f : RLHom L M) : (⊤ : f.range).val = ⊤ := rfl

@[simp, grind =] lemma val_one [IsIntegralResiduated L] [IsIntegralResiduated M] (f : RLHom L M) :
    (1 : f.range).val = 1 := rfl

@[simp, grind =] lemma val_sup (f : RLHom L M) (a b : f.range) : (a ⊔ b).val = a.val ⊔ b.val := rfl

@[simp, grind =] lemma val_inf (f : RLHom L M) (a b : f.range) : (a ⊓ b).val = a.val ⊓ b.val := rfl

@[simp, grind =]
lemma val_mul [IsIntegralResiduated L] [IsIntegralResiduated M] (f : RLHom L M) (a b : f.range) :
    (a * b).val = a.val * b.val := rfl

@[simp, grind =]
lemma val_himp [IsIntegralResiduated L] [IsIntegralResiduated M] (f : RLHom L M) (a b : f.range) :
    (a ⇨ b).val = a.val ⇨ b.val := rfl
end range

variable [IsIntegralResiduated L] [IsIntegralResiduated M]
/-- Corestriction of `f : RLHom L M` to its image `f.range`. -/
def rangeRestrict (f : RLHom L M) : RLHom L f.range :=
  ⟨fun x ↦ ⟨f x, x, rfl⟩, fun x y ↦ range.ext (f.map_sup x y), fun x y ↦ range.ext (f.map_inf x y),
    fun x y ↦ range.ext (f.map_mul x y), fun x y ↦ range.ext (f.map_himp x y),
    range.ext f.map_bot, range.ext f.map_top⟩

@[simp, grind =]
lemma val_rangeRestrict (f : RLHom L M) (x : L) : (f.rangeRestrict x).val = f x := rfl

theorem rangeRestrict_surjective (f : RLHom L M) : Function.Surjective f.rangeRestrict :=
  fun ⟨_, x, hx⟩ ↦ ⟨x, range.ext hx⟩

@[simp, grind =] lemma ker_rangeRestrict (f : RLHom L M) : f.rangeRestrict.ker = f.ker :=
  RLFilter.ext fun x ↦ by
    rw [mem_ker_iff, mem_ker_iff, range.ext_iff, val_rangeRestrict, range.val_one]

/-- First Isomorphism Theorem: `QuotientRL f.ker.toCon` is isomorphic to `f.range`. -/
noncomputable def quotientKerIsoRange (f : RLHom L M) : RLIso (QuotientRL f.ker.toCon) f.range :=
  have hle : f.ker.toCon ≤ f.rangeRestrict.ker.toCon := by rw [ker_rangeRestrict]
  { toFun := QuotientRL.liftRLHom f.ker.toCon f.rangeRestrict hle
    invFun := fun y ↦ QuotientRL.mk f.ker.toCon (Classical.choose y.property)
    left_inv := Quotient.ind fun x ↦ (QuotientRL.mk_eq_mk_iff _).mpr <|
      (f.mem_ker_toCon_iff).mpr <| Classical.choose_spec (⟨x, rfl⟩ : f x ∈ Set.range f)
    right_inv := fun y ↦ range.ext (Classical.choose_spec y.property)
    __ := QuotientRL.liftRLHom f.ker.toCon f.rangeRestrict hle }

@[simp, grind =] theorem val_quotientKerIsoRange_mk (f : RLHom L M) (x : L) :
    (f.quotientKerIsoRange (QuotientRL.mk f.ker.toCon x)).val = f x := rfl

@[simp, grind =] theorem quotientKerIsoRange_symm_apply (f : RLHom L M) (x : L) :
    RLIso.symm f.quotientKerIsoRange ⟨f x, x, rfl⟩ = QuotientRL.mk f.ker.toCon x :=
  (EquivLike.injective f.quotientKerIsoRange) <| by
    rw [RLIso.apply_symm_apply]; exact range.ext (val_quotientKerIsoRange_mk f x).symm
end FirstIsomorphism
end RLHom
end KernelsAndQuotients
