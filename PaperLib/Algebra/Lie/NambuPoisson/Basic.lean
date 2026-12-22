module

public import PaperLib.Algebra.Lie.NambuPoisson.Lie3
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Nambu--Poisson (Poisson $(2\text{-}3)$) Algebras
Algebraic theory of Nambu--Poisson (Poisson $(2\text{-}3)$) algebras: Leibniz calculus, subobjects,
morphisms, nominal quotients, `Unitization`, center, product/power rules, and Zorn maximal ideals.

## Main definitions

* `PaperLib.IsNambuPoissonAlgebra`, `PaperLib.NambuPoissonSubalgebra`, `PaperLib.NambuPoissonIdeal`,
  `PaperLib.IsNambuPoissonSimple`, `PaperLib.NambuPoissonHom`, `PaperLib.NambuPoissonEquiv`,
  `PaperLib.NambuPoissonIdeal.Quotient`, `PaperLib.NambuPoissonAlgebra.center`,
  `PaperLib.Unitization.instIsNambuPoissonAlgebra`, `PaperLib.Unitization.inrNambuPoissonHom`,
  `PaperLib.Unitization.liftNambuPoissonHom`, `PaperLib.NambuPoissonAlgebra.nonUnitalProd`,
  `PaperLib.NambuPoissonAlgebra.mulSubmodule`,
  `PaperLib.NambuPoissonAlgebra.principalMulSubalgebra`.

## Main results

* `PaperLib.leibniz_lie3`, `PaperLib.leibniz_lie3_mid`, `PaperLib.leibniz_lie3_right`,
  `PaperLib.IsIdempotentElem.mem_nambuPoissonCenter`, `PaperLib.NambuPoissonAlgebra.lie3_prod_left`,
  `PaperLib.NambuPoissonAlgebra.lie3_pow_pow_pow`, `PaperLib.NambuPoissonAlgebra.lie3_nonUnitalPow`,
  `PaperLib.NambuPoissonIdeal.exists_maximal_proper_nonzero`.

## References

* L. Takhtajan, *On foundation of the generalized Nambu mechanics*, Comm. Math. Phys. 160 (1994).
* P. Gautheron, *Some remarks concerning Nambu mechanics*, Lett. Math. Phys. 37 (1996), 103–116.
* R. Ibáñez, M. de León, J. C. Marrero, D. Martín de Diego, J. Math. Phys. 38 (1997), 2332–2344.
* C. Laurent-Gengoux, A. Pichereau, P. Vanhaecke, *Poisson Structures*, Springer, 2013.
* P. Ye. Minaiev, O. O. Pypka, I. V. Shyshenko, *On some relationships between the center and
  the derived subalgebra in Poisson (2-3)-algebras*, arXiv:2404.17741 (2024) (CC BY 4.0). -/

public section

namespace PaperLib

open scoped TernaryBracket

/-! ### 1. Core Typeclass and Three-Slot Leibniz Calculus -/

/-- A Nambu--Poisson (or Poisson $(2\text{-}3)$) algebra over a commutative semiring `R` is a
not-necessarily-unital commutative associative `R`-algebra `P` equipped with a Filippov $3$-Lie
`R`-algebra bracket satisfying the ternary Leibniz rule in the first slot. -/
class IsNambuPoissonAlgebra (R : Type*) (P : Type*) [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] : Prop extends IsLie3Algebra R P where
  /-- Associativity of scalar multiplication with algebra multiplication. -/
  protected isScalarTower : IsScalarTower R P P := by infer_instance
  /-- Commutativity of scalar multiplication with algebra multiplication. -/
  protected smulCommClass : SMulCommClass R P P := by infer_instance
  /-- The ternary Leibniz $(2\text{-}3)$-identity in the first argument. -/
  protected leibniz_lie3 :
    ∀ a₁ a₂ b c : P, ⁅a₁ * a₂, b, c⁆ = a₂ * ⁅a₁, b, c⁆ + a₁ * ⁅a₂, b, c⁆

namespace IsNambuPoissonAlgebra
/-- Scoped `IsScalarTower R P P` instance extracted from `IsNambuPoissonAlgebra R P`. -/
scoped instance toIsScalarTower {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [h : IsNambuPoissonAlgebra R P] : IsScalarTower R P P :=
  h.isScalarTower
/-- Scoped `SMulCommClass R P P` instance extracted from `IsNambuPoissonAlgebra R P`. -/
scoped instance toSMulCommClass {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [h : IsNambuPoissonAlgebra R P] : SMulCommClass R P P :=
  h.smulCommClass
end IsNambuPoissonAlgebra

open scoped IsNambuPoissonAlgebra

section LeibnizCalculus
variable {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
include R

/-- The ternary Leibniz $(2\text{-}3)$-identity in the first slot of a Nambu--Poisson algebra. -/
theorem leibniz_lie3 (a₁ a₂ b c : P) : ⁅a₁ * a₂, b, c⁆ = a₂ * ⁅a₁, b, c⁆ + a₁ * ⁅a₂, b, c⁆ :=
  IsNambuPoissonAlgebra.leibniz_lie3 (R := R) a₁ a₂ b c
/-- The ternary Leibniz $(2\text{-}3)$-identity in the middle slot of a Nambu--Poisson algebra. -/
theorem leibniz_lie3_mid (a b₁ b₂ c : P) :
    ⁅a, b₁ * b₂, c⁆ = b₂ * ⁅a, b₁, c⁆ + b₁ * ⁅a, b₂, c⁆ := by
  rw [← lie3_cyclic a (b₁ * b₂) c, leibniz_lie3 (R := R) b₁ b₂ c a,
    lie3_cyclic a b₁ c, lie3_cyclic a b₂ c]
/-- The ternary Leibniz $(2\text{-}3)$-identity in the third slot of a Nambu--Poisson algebra. -/
theorem leibniz_lie3_right (a b c₁ c₂ : P) :
    ⁅a, b, c₁ * c₂⁆ = c₂ * ⁅a, b, c₁⁆ + c₁ * ⁅a, b, c₂⁆ := by
  rw [← lie3_cyclic_twice a b (c₁ * c₂), leibniz_lie3 (R := R) c₁ c₂ a b,
    lie3_cyclic_twice a b c₁, lie3_cyclic_twice a b c₂]
end LeibnizCalculus

/-- Constructs `IsNambuPoissonAlgebra ℤ P` from a Filippov $3$-Lie ring satisfying Leibniz. -/
theorem instIsNambuPoissonAlgebraInt {P : Type*} [NonUnitalCommRing P] [TernaryBracket P]
    [IsLie3Ring P]
    (hleib : ∀ a₁ a₂ b c : P, ⁅a₁ * a₂, b, c⁆ = a₂ * ⁅a₁, b, c⁆ + a₁ * ⁅a₂, b, c⁆) :
    IsNambuPoissonAlgebra ℤ P := { leibniz_lie3 := hleib }
/-- Any Nambu--Poisson `R`-algebra forgets scalars to a Nambu--Poisson `ℤ`-algebra. -/
theorem IsNambuPoissonAlgebra.toInt (R : Type*) {P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] : IsNambuPoissonAlgebra ℤ P :=
  instIsNambuPoissonAlgebraInt (leibniz_lie3 (R := R))
/-- Every commutative associative `R`-algebra with an abelian ternary bracket is Nambu--Poisson. -/
theorem IsNambuPoissonAlgebra.of_isLie3Abelian {R P : Type*} [CommSemiring R]
    [NonUnitalCommRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
    [TernaryBracket P] [IsLie3Abelian P] : IsNambuPoissonAlgebra R P := by
  have : IsLie3Ring P :=
    { add_lie3 := fun _ _ _ _ ↦ by simp, lie3_add_mid := fun _ _ _ _ ↦ by simp
      lie3_add := fun _ _ _ _ ↦ by simp, lie3_self_left_mid := fun _ _ ↦ by simp
      lie3_self_left_right := fun _ _ ↦ by simp, lie3_self_mid_right := fun _ _ ↦ by simp
      filippov_lie3 := fun _ _ _ _ _ ↦ by simp }
  have : IsLie3Algebra R P := IsLie3Algebra.of_smul_left fun _ _ _ _ ↦ by simp
  exact { leibniz_lie3 := fun _ _ _ _ ↦ by simp }
/-- `PUnit` is a Nambu--Poisson algebra over any commutative semiring `R`. -/
instance PUnit.instIsNambuPoissonAlgebra (R : Type*) [CommSemiring R] :
    IsNambuPoissonAlgebra R PUnit := { leibniz_lie3 := fun _ _ _ _ ↦ rfl }

/-! ### 2. Subalgebras, Ideals, Simplicity, Morphisms, Equivalences, and Nominal Quotients -/

/-- A Nambu--Poisson subalgebra of `P` over `R` is an `R`-submodule closed under multiplication
and the ternary bracket. -/
structure NambuPoissonSubalgebra (R P : Type*) [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] extends Submodule R P where
  /-- Closure of the carrier under binary multiplication. -/
  mul_mem' : ∀ {a b : P}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure of the carrier under the ternary bracket. -/
  lie3_mem' : ∀ {a b c : P}, a ∈ carrier → b ∈ carrier → c ∈ carrier → ⁅a, b, c⁆ ∈ carrier
/-- The underlying `R`-submodule of a `NambuPoissonSubalgebra`. -/
add_decl_doc NambuPoissonSubalgebra.toSubmodule

namespace NambuPoissonSubalgebra
section Semiring
variable {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]

/-- `SetLike` instance viewing a `NambuPoissonSubalgebra` as a subset of `P`. -/
instance instSetLike : SetLike (NambuPoissonSubalgebra R P) P where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩, _, _⟩; rcases S₂ with ⟨⟨⟩, _, _⟩; congr; exact SetLike.coe_injective h
/-- Inclusion partial order on `NambuPoissonSubalgebra R P`. -/
instance instPartialOrder : PartialOrder (NambuPoissonSubalgebra R P) := .ofSetLike _
/-- `AddSubmonoidClass` instance for `NambuPoissonSubalgebra R P`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (NambuPoissonSubalgebra R P) P where
  zero_mem S := S.zero_mem'; add_mem {S} := S.add_mem'
/-- `MulMemClass` instance for `NambuPoissonSubalgebra R P`. -/
instance instMulMemClass : MulMemClass (NambuPoissonSubalgebra R P) P where
  mul_mem {S} := S.mul_mem'
/-- `NonUnitalSubsemiringClass` instance for `NambuPoissonSubalgebra R P`. -/
instance instNonUnitalSubsemiringClass :
    NonUnitalSubsemiringClass (NambuPoissonSubalgebra R P) P where
  mul_mem {S} := S.mul_mem'
/-- `SMulMemClass` instance for `NambuPoissonSubalgebra R P`. -/
instance instSMulMemClass : SMulMemClass (NambuPoissonSubalgebra R P) R P where
  smul_mem {S} := S.smul_mem'
/-- Coercion from a `NambuPoissonSubalgebra` to its underlying `Submodule`. -/
scoped instance instCoeToSubmodule : Coe (NambuPoissonSubalgebra R P) (Submodule R P) :=
  ⟨toSubmodule⟩

section SubAPI
variable (S : NambuPoissonSubalgebra R P)
@[simp, grind =] theorem mem_toSubmodule {x : P} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl
@[simp] theorem coe_toSubmodule : (S.toSubmodule : Set P) = S := rfl
/-- `NambuPoissonSubalgebra.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : NambuPoissonSubalgebra R P → Submodule R P) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : Submodule R P → Set P) h)
@[simp] theorem toSubmodule_inj {S₁ S₂ : NambuPoissonSubalgebra R P} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ := toSubmodule_injective.eq_iff
@[ext] theorem ext {S₁ S₂ : NambuPoissonSubalgebra R P} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
/-- Closure of a `NambuPoissonSubalgebra` under binary multiplication. -/
theorem mul_mem {a b : P} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := S.mul_mem' ha hb
/-- Closure of a `NambuPoissonSubalgebra` under the ternary bracket. -/
theorem lie3_mem {a b c : P} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : ⁅a, b, c⁆ ∈ S :=
  S.lie3_mem' ha hb hc
/-- Underlying `Lie3Subalgebra` of a `NambuPoissonSubalgebra`. -/
@[expose, coe] def toLie3Subalgebra : Lie3Subalgebra R P := ⟨S.toSubmodule, S.lie3_mem'⟩
/-- Coercion from `NambuPoissonSubalgebra R P` to `Lie3Subalgebra R P`. -/
instance instCoeToLie3Subalgebra : Coe (NambuPoissonSubalgebra R P) (Lie3Subalgebra R P) :=
  ⟨toLie3Subalgebra⟩
@[simp, grind =] theorem mem_toLie3Subalgebra {x : P} : x ∈ S.toLie3Subalgebra ↔ x ∈ S := Iff.rfl
@[simp] theorem toLie3Subalgebra_toSubmodule : S.toLie3Subalgebra.toSubmodule = S.toSubmodule := rfl
/-- Underlying `NonUnitalSubalgebra` of a `NambuPoissonSubalgebra`. -/
@[expose, coe] def toNonUnitalSubalgebra : NonUnitalSubalgebra R P :=
  { S.toSubmodule with mul_mem' := S.mul_mem' }
/-- Coercion from `NambuPoissonSubalgebra R P` to `NonUnitalSubalgebra R P`. -/
scoped instance instCoeToNonUnitalSubalgebra :
    Coe (NambuPoissonSubalgebra R P) (NonUnitalSubalgebra R P) := ⟨toNonUnitalSubalgebra⟩
@[simp, grind =] theorem mem_toNonUnitalSubalgebra {x : P} :
    x ∈ S.toNonUnitalSubalgebra ↔ x ∈ S := Iff.rfl
@[simp] theorem toNonUnitalSubalgebra_toSubmodule :
    S.toNonUnitalSubalgebra.toSubmodule = S.toSubmodule := rfl
/-- Induced `R`-module structure on a `NambuPoissonSubalgebra`. -/
instance instModule : Module R S := SMulMemClass.toModule S
/-- Induced `IsScalarTower` on a `NambuPoissonSubalgebra`. -/
instance instIsScalarTower [IsScalarTower R P P] : IsScalarTower R S S :=
  ⟨fun r x y ↦ Subtype.ext (smul_assoc r (x : P) (y : P))⟩
/-- Induced `SMulCommClass` on a `NambuPoissonSubalgebra`. -/
instance instSMulCommClass [SMulCommClass R P P] : SMulCommClass R S S :=
  ⟨fun r x y ↦ Subtype.ext (smul_comm r (x : P) (y : P))⟩
/-- Induced ternary bracket on a `NambuPoissonSubalgebra`. -/
instance instTernaryBracket : TernaryBracket S :=
  ⟨fun a b c ↦ ⟨⁅a.val, b.val, c.val⁆, S.lie3_mem a.property b.property c.property⟩⟩
@[simp, norm_cast, grind =] theorem coe_lie3 (a b c : S) :
    (↑⁅a, b, c⁆ : P) = ⁅(a : P), (b : P), (c : P)⁆ := rfl
end SubAPI

/-- Top `NambuPoissonSubalgebra` consisting of the whole ambient algebra `P`. -/
instance instTop : Top (NambuPoissonSubalgebra R P) :=
  ⟨{ (⊤ : Submodule R P) with mul_mem' := fun _ _ ↦ trivial, lie3_mem' := fun _ _ _ ↦ trivial }⟩
/-- `NambuPoissonSubalgebra R P` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (NambuPoissonSubalgebra R P) := ⟨⊤⟩
@[simp] theorem mem_top (x : P) : x ∈ (⊤ : NambuPoissonSubalgebra R P) := trivial
@[simp] theorem top_toSubmodule : (⊤ : NambuPoissonSubalgebra R P).toSubmodule = ⊤ := rfl
/-- Binary intersection (`⊓`) of `NambuPoissonSubalgebra`s. -/
instance instMin : Min (NambuPoissonSubalgebra R P) where
  min S₁ S₂ :=
    { S₁.toSubmodule ⊓ S₂.toSubmodule with
      mul_mem' := fun ha hb ↦ ⟨S₁.mul_mem ha.1 hb.1, S₂.mul_mem ha.2 hb.2⟩
      lie3_mem' := fun ha hb hc ↦ ⟨S₁.lie3_mem ha.1 hb.1 hc.1, S₂.lie3_mem ha.2 hb.2 hc.2⟩ }
@[simp, grind =] theorem mem_inf {S₁ S₂ : NambuPoissonSubalgebra R P} {x : P} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl
@[simp] theorem inf_toSubmodule (S₁ S₂ : NambuPoissonSubalgebra R P) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl
/-- Arbitrary intersection (`sInf`) of a set of `NambuPoissonSubalgebra`s. -/
instance instInfSet : InfSet (NambuPoissonSubalgebra R P) where
  sInf s :=
    { ⨅ S ∈ s, S.toSubmodule with
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_iInf] at ha hb ⊢
        exact fun S hS ↦ S.mul_mem (ha S hS) (hb S hS)
      lie3_mem' := fun {a b c} ha hb hc ↦ by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_iInf] at ha hb hc ⊢
        exact fun S hS ↦ S.lie3_mem (ha S hS) (hb S hS) (hc S hS) }
@[simp, grind =] theorem mem_sInf {s : Set (NambuPoissonSubalgebra R P)} {x : P} :
    x ∈ sInf s ↔ ∀ S ∈ s, x ∈ S := by
  change x ∈ (⨅ S ∈ s, S.toSubmodule : Submodule R P) ↔ ∀ S ∈ s, x ∈ S; simp
@[simp] theorem sInf_toSubmodule (s : Set (NambuPoissonSubalgebra R P)) :
    (sInf s).toSubmodule = ⨅ S ∈ s, S.toSubmodule := rfl
/-- Zero (`⊥`) `NambuPoissonSubalgebra` when `P` is a $3$-Lie ring. -/
instance instBot [IsLie3Ring P] : Bot (NambuPoissonSubalgebra R P) where
  bot :=
    { (⊥ : Submodule R P) with
      mul_mem' := fun {a _} ha _ ↦ by
        change a * _ ∈ (⊥ : Submodule R P); simp [(Submodule.mem_bot R).mp ha]
      lie3_mem' := fun {a _ _} ha _ _ ↦ by
        change ⁅a, _, _⁆ ∈ (⊥ : Submodule R P); simp [(Submodule.mem_bot R).mp ha] }
@[simp, grind =] theorem mem_bot [IsLie3Ring P] {x : P} :
    x ∈ (⊥ : NambuPoissonSubalgebra R P) ↔ x = 0 := Submodule.mem_bot R
@[simp] theorem bot_toSubmodule [IsLie3Ring P] :
    (⊥ : NambuPoissonSubalgebra R P).toSubmodule = ⊥ := rfl
/-- Complete lattice structure on `NambuPoissonSubalgebra R P`. -/
instance instCompleteLattice [IsLie3Ring P] :
    CompleteLattice (NambuPoissonSubalgebra R P) :=
  { completeLatticeOfInf _ fun _ ↦
      ⟨fun S hS _ hx ↦ (mem_sInf.mp hx) S hS, fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩ with
    bot := ⊥, bot_le := fun S _ hx ↦ (mem_bot.mp hx) ▸ zero_mem S, top := ⊤,
    le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }
end Semiring

section Ring
variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]
/-- Over a commutative ring `R`, every `NambuPoissonSubalgebra R P` is an additive subgroup. -/
instance instAddSubgroupClass : AddSubgroupClass (NambuPoissonSubalgebra R P) P where
  neg_mem {S} x hx := show -x ∈ S.toSubmodule from neg_mem hx
/-- `NonUnitalSubringClass` instance for `NambuPoissonSubalgebra R P`. -/
instance instNonUnitalSubringClass : NonUnitalSubringClass (NambuPoissonSubalgebra R P) P where
/-- Induced `NonUnitalCommRing` structure on a `NambuPoissonSubalgebra`. -/
instance instNonUnitalCommRing (S : NambuPoissonSubalgebra R P) : NonUnitalCommRing S :=
  inferInstance
/-- Induced Filippov $3$-Lie ring structure on a `NambuPoissonSubalgebra`. -/
instance instIsLie3Ring [IsLie3Ring P] (S : NambuPoissonSubalgebra R P) : IsLie3Ring S where
  add_lie3 _ _ _ _ := Subtype.ext (add_lie3 ..)
  lie3_add_mid _ _ _ _ := Subtype.ext (lie3_add_mid ..)
  lie3_add _ _ _ _ := Subtype.ext (lie3_add ..)
  lie3_self_left_mid _ _ := Subtype.ext (lie3_self_left_mid ..)
  lie3_self_left_right _ _ := Subtype.ext (lie3_self_left_right ..)
  lie3_self_mid_right _ _ := Subtype.ext (lie3_self_mid_right ..)
  filippov_lie3 _ _ _ _ _ := Subtype.ext (filippov_lie3 ..)
/-- Induced Filippov $3$-Lie algebra structure on a `NambuPoissonSubalgebra`. -/
instance instIsLie3Algebra [IsLie3Algebra R P] (S : NambuPoissonSubalgebra R P) :
    IsLie3Algebra R S where
  smul_lie3 _ _ _ _ := Subtype.ext (smul_lie3 ..)
  lie3_smul_mid _ _ _ _ := Subtype.ext (lie3_smul_mid ..)
  lie3_smul _ _ _ _ := Subtype.ext (lie3_smul ..)
/-- Induced Nambu--Poisson algebra structure on a `NambuPoissonSubalgebra`. -/
instance instIsNambuPoissonAlgebra [IsNambuPoissonAlgebra R P] (S : NambuPoissonSubalgebra R P) :
    IsNambuPoissonAlgebra R S where
  leibniz_lie3 a₁ a₂ b c := Subtype.ext (leibniz_lie3 (R := R) a₁.val a₂.val b.val c.val)
end Ring
end NambuPoissonSubalgebra

/-- A Nambu--Poisson ideal of `P` over `R` is an `R`-submodule absorbing both right products
`a * b` and ternary brackets `⁅a, b, c⁆` whenever `a` belongs to the ideal. -/
structure NambuPoissonIdeal (R P : Type*) [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] extends Submodule R P where
  /-- Absorption of binary products on the right. -/
  mul_mem_right' : ∀ {a : P} (b : P), a ∈ carrier → a * b ∈ carrier
  /-- Absorption of ternary brackets when the first argument belongs to the ideal. -/
  lie3_mem' : ∀ {a : P} (b c : P), a ∈ carrier → ⁅a, b, c⁆ ∈ carrier
/-- The underlying `R`-submodule of a `NambuPoissonIdeal`. -/
add_decl_doc NambuPoissonIdeal.toSubmodule

namespace NambuPoissonIdeal
section Semiring
variable {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]

/-- `SetLike` instance viewing a `NambuPoissonIdeal` as a subset of `P`. -/
instance instSetLike : SetLike (NambuPoissonIdeal R P) P where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩, _, _⟩; rcases I₂ with ⟨⟨⟩, _, _⟩; congr; exact SetLike.coe_injective h
/-- Inclusion partial order on `NambuPoissonIdeal R P`. -/
instance instPartialOrder : PartialOrder (NambuPoissonIdeal R P) := .ofSetLike _
/-- `AddSubmonoidClass` instance for `NambuPoissonIdeal R P`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (NambuPoissonIdeal R P) P where
  zero_mem I := I.zero_mem'; add_mem {I} := I.add_mem'
/-- `SMulMemClass` instance for `NambuPoissonIdeal R P`. -/
instance instSMulMemClass : SMulMemClass (NambuPoissonIdeal R P) R P where
  smul_mem {I} := I.smul_mem'
/-- Coercion from a `NambuPoissonIdeal` to its underlying `Submodule`. -/
scoped instance instCoeToSubmodule : Coe (NambuPoissonIdeal R P) (Submodule R P) := ⟨toSubmodule⟩

section IdealAPI
variable (I : NambuPoissonIdeal R P)
@[simp, grind =] theorem mem_toSubmodule {x : P} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl
@[simp] theorem coe_toSubmodule : (I.toSubmodule : Set P) = I := rfl
/-- `NambuPoissonIdeal.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : NambuPoissonIdeal R P → Submodule R P) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : Submodule R P → Set P) h)
@[simp] theorem toSubmodule_inj {I₁ I₂ : NambuPoissonIdeal R P} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ := toSubmodule_injective.eq_iff
@[ext] theorem ext {I₁ I₂ : NambuPoissonIdeal R P} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h
/-- Right multiplicative absorption `a ∈ I → a * b ∈ I` for a `NambuPoissonIdeal`. -/
theorem mul_mem_right {a : P} (b : P) (ha : a ∈ I) : a * b ∈ I := I.mul_mem_right' b ha
/-- Left multiplicative absorption `b ∈ I → a * b ∈ I` for a `NambuPoissonIdeal`. -/
theorem mul_mem_left (a : P) {b : P} (hb : b ∈ I) : a * b ∈ I :=
  mul_comm a b ▸ I.mul_mem_right' a hb
/-- Ideal absorption in the first slot of the ternary bracket. -/
theorem lie3_mem_left {a : P} (ha : a ∈ I) (b c : P) : ⁅a, b, c⁆ ∈ I := I.lie3_mem' b c ha
/-- Ideal absorption in the middle slot of the ternary bracket. -/
theorem lie3_mem_mid [IsLie3Ring P] {b : P} (hb : b ∈ I) (a c : P) : ⁅a, b, c⁆ ∈ I :=
  lie3_cyclic a b c ▸ I.lie3_mem' c a hb
/-- Ideal absorption in the third slot of the ternary bracket. -/
theorem lie3_mem_right [IsLie3Ring P] {c : P} (hc : c ∈ I) (a b : P) : ⁅a, b, c⁆ ∈ I :=
  lie3_cyclic_twice a b c ▸ I.lie3_mem' a b hc

/-- Every `NambuPoissonIdeal` is a `NambuPoissonSubalgebra`. -/
@[expose, coe] def toNambuPoissonSubalgebra : NambuPoissonSubalgebra R P where
  toSubmodule := I.toSubmodule; mul_mem' ha _ := I.mul_mem_right' _ ha
  lie3_mem' ha _ _ := I.lie3_mem' _ _ ha
/-- Coercion from `NambuPoissonIdeal R P` to `NambuPoissonSubalgebra R P`. -/
instance instCoeToNambuPoissonSubalgebra :
    Coe (NambuPoissonIdeal R P) (NambuPoissonSubalgebra R P) := ⟨toNambuPoissonSubalgebra⟩
@[simp, grind =] theorem mem_toNambuPoissonSubalgebra {x : P} :
    x ∈ I.toNambuPoissonSubalgebra ↔ x ∈ I := Iff.rfl
@[simp] theorem toNambuPoissonSubalgebra_toSubmodule :
    I.toNambuPoissonSubalgebra.toSubmodule = I.toSubmodule := rfl

/-- Underlying `Lie3Ideal` of a `NambuPoissonIdeal`. -/
@[expose, coe] def toLie3Ideal : Lie3Ideal R P := ⟨I.toSubmodule, I.lie3_mem'⟩
/-- Coercion from `NambuPoissonIdeal R P` to `Lie3Ideal R P`. -/
instance instCoeToLie3Ideal : Coe (NambuPoissonIdeal R P) (Lie3Ideal R P) := ⟨toLie3Ideal⟩
@[simp, grind =] theorem mem_toLie3Ideal {x : P} : x ∈ I.toLie3Ideal ↔ x ∈ I := Iff.rfl
@[simp] theorem toLie3Ideal_toSubmodule : I.toLie3Ideal.toSubmodule = I.toSubmodule := rfl
end IdealAPI

/-- Top `NambuPoissonIdeal` consisting of the whole ambient algebra `P`. -/
instance instTop : Top (NambuPoissonIdeal R P) :=
  ⟨{ (⊤ : Submodule R P) with mul_mem_right' := fun _ _ ↦ trivial,
                               lie3_mem' := fun _ _ _ ↦ trivial }⟩
/-- `NambuPoissonIdeal R P` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (NambuPoissonIdeal R P) := ⟨⊤⟩
@[simp] theorem mem_top (x : P) : x ∈ (⊤ : NambuPoissonIdeal R P) := trivial
@[simp] theorem top_toSubmodule : (⊤ : NambuPoissonIdeal R P).toSubmodule = ⊤ := rfl

/-- Binary intersection (`⊓`) of `NambuPoissonIdeal`s. -/
instance instMin : Min (NambuPoissonIdeal R P) where
  min I₁ I₂ :=
    { I₁.toSubmodule ⊓ I₂.toSubmodule with
      mul_mem_right' := fun b ha ↦ ⟨I₁.mul_mem_right b ha.1, I₂.mul_mem_right b ha.2⟩
      lie3_mem' := fun b c ha ↦ ⟨I₁.lie3_mem_left ha.1 b c, I₂.lie3_mem_left ha.2 b c⟩ }
@[simp, grind =] theorem mem_inf {I₁ I₂ : NambuPoissonIdeal R P} {x : P} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := Iff.rfl
@[simp] theorem inf_toSubmodule (I₁ I₂ : NambuPoissonIdeal R P) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := rfl

/-- Arbitrary intersection (`sInf`) of a set of `NambuPoissonIdeal`s. -/
instance instInfSet : InfSet (NambuPoissonIdeal R P) where
  sInf s :=
    { ⨅ I ∈ s, I.toSubmodule with
      mul_mem_right' := fun {a} b ha ↦ by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_iInf] at ha ⊢
        exact fun I hI ↦ I.mul_mem_right b (ha I hI)
      lie3_mem' := fun {a} b c ha ↦ by
        simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          Submodule.mem_toAddSubmonoid, Submodule.mem_iInf] at ha ⊢
        exact fun I hI ↦ I.lie3_mem_left (ha I hI) b c }
@[simp, grind =] theorem mem_sInf {s : Set (NambuPoissonIdeal R P)} {x : P} :
    x ∈ sInf s ↔ ∀ I ∈ s, x ∈ I := by
  change x ∈ (⨅ I ∈ s, I.toSubmodule : Submodule R P) ↔ ∀ I ∈ s, x ∈ I; simp
@[simp] theorem sInf_toSubmodule (s : Set (NambuPoissonIdeal R P)) :
    (sInf s).toSubmodule = ⨅ I ∈ s, I.toSubmodule := rfl
/-- Zero (`⊥`) `NambuPoissonIdeal` when `P` is a $3$-Lie ring. -/
instance instBot [IsLie3Ring P] : Bot (NambuPoissonIdeal R P) where
  bot :=
    { (⊥ : Submodule R P) with
      mul_mem_right' := fun {a} b ha ↦ by
        change a * b ∈ (⊥ : Submodule R P); simp [(Submodule.mem_bot R).mp ha]
      lie3_mem' := fun {a} b c ha ↦ by
        change ⁅a, b, c⁆ ∈ (⊥ : Submodule R P); simp [(Submodule.mem_bot R).mp ha] }
@[simp, grind =] theorem mem_bot [IsLie3Ring P] {x : P} :
    x ∈ (⊥ : NambuPoissonIdeal R P) ↔ x = 0 := Submodule.mem_bot R
@[simp] theorem bot_toSubmodule [IsLie3Ring P] : (⊥ : NambuPoissonIdeal R P).toSubmodule = ⊥ := rfl
/-- Supremum (`⊔`) of two `NambuPoissonIdeal`s. -/
instance instMax [IsLie3Ring P] : Max (NambuPoissonIdeal R P) where
  max I J :=
    { I.toSubmodule ⊔ J.toSubmodule with
      mul_mem_right' := fun {a} b ha ↦ by
        change a * b ∈ I.toSubmodule ⊔ J.toSubmodule
        rcases Submodule.mem_sup.mp ha with ⟨y, hy, z, hz, rfl⟩
        exact Submodule.mem_sup.mpr
          ⟨y * b, I.mul_mem_right b hy, z * b, J.mul_mem_right b hz, (add_mul y z b).symm⟩
      lie3_mem' := fun {a} b c ha ↦ by
        change ⁅a, b, c⁆ ∈ I.toSubmodule ⊔ J.toSubmodule
        rcases Submodule.mem_sup.mp ha with ⟨y, hy, z, hz, rfl⟩
        exact Submodule.mem_sup.mpr ⟨⁅y, b, c⁆, I.lie3_mem_left hy b c,
          ⁅z, b, c⁆, J.lie3_mem_left hz b c, (add_lie3 y z b c).symm⟩ }
/-- Sum `I + J` of two `NambuPoissonIdeal`s, coinciding with `I ⊔ J`. -/
instance instAdd [IsLie3Ring P] : Add (NambuPoissonIdeal R P) := ⟨(· ⊔ ·)⟩
/-- Addition of `NambuPoissonIdeal`s equals their supremum. -/
theorem add_eq_sup [IsLie3Ring P] (I J : NambuPoissonIdeal R P) : I + J = I ⊔ J := rfl
@[simp] theorem sup_toSubmodule [IsLie3Ring P] (I J : NambuPoissonIdeal R P) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl
@[simp] theorem add_toSubmodule [IsLie3Ring P] (I J : NambuPoissonIdeal R P) :
    (I + J).toSubmodule = I.toSubmodule + J.toSubmodule := rfl
/-- Complete lattice structure on `NambuPoissonIdeal R P`. -/
instance instCompleteLattice [IsLie3Ring P] : CompleteLattice (NambuPoissonIdeal R P) :=
  { completeLatticeOfInf _ fun _ ↦
      ⟨fun I hI _ hx ↦ (mem_sInf.mp hx) I hI, fun _ hT _ hx ↦ mem_sInf.mpr fun _ hI ↦ hT hI hx⟩ with
    bot := ⊥, bot_le := fun I _ hx ↦ (mem_bot.mp hx) ▸ zero_mem I, top := ⊤,
    le_top := fun _ _ _ ↦ trivial, sup := (· ⊔ ·),
    le_sup_left := fun I J ↦ show I.toSubmodule ≤ I.toSubmodule ⊔ J.toSubmodule from le_sup_left,
    le_sup_right := fun I J ↦ show J.toSubmodule ≤ I.toSubmodule ⊔ J.toSubmodule from le_sup_right,
    sup_le := fun I J K hI hJ ↦
      show I.toSubmodule ⊔ J.toSubmodule ≤ K.toSubmodule from sup_le hI hJ,
    inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }
end Semiring

/-- Over a commutative ring `R`, every `NambuPoissonIdeal R P` is an additive subgroup of `P`. -/
instance instAddSubgroupClass {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] : AddSubgroupClass (NambuPoissonIdeal R P) P where
  neg_mem {I} x hx := show -x ∈ I.toSubmodule from neg_mem hx

section UnitalIdeal
variable {R P : Type*} [CommSemiring R] [CommRing P] [Algebra R P] [TernaryBracket P]
  (I : NambuPoissonIdeal R P)
/-- Views a `NambuPoissonIdeal` of a unital commutative `R`-algebra `P` as a ring `Ideal P`. -/
@[expose] def toIdeal : Ideal P where
  carrier := I.carrier; zero_mem' := I.zero_mem'; add_mem' := I.add_mem'
  smul_mem' c {_} hx := by rw [smul_eq_mul]; exact I.mul_mem_left c hx
@[simp, grind =] theorem mem_toIdeal {x : P} : x ∈ I.toIdeal ↔ x ∈ I := Iff.rfl
@[simp] theorem coe_toIdeal : (I.toIdeal : Set P) = I := rfl
@[simp] theorem eq_top_iff_one_mem : I = ⊤ ↔ (1 : P) ∈ I := by
  refine ⟨fun h ↦ h ▸ trivial, fun h1 ↦ ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩
  simpa only [one_mul] using I.mul_mem_right x h1
/-- Any proper `NambuPoissonIdeal` of a unital commutative `R`-algebra omits `1`. -/
theorem one_notMem_of_ne_top {I : NambuPoissonIdeal R P} (hI : I ≠ ⊤) : (1 : P) ∉ I :=
  mt I.eq_top_iff_one_mem.mpr hI
end UnitalIdeal
end NambuPoissonIdeal

/-- A Nambu--Poisson algebra `P` over `R` is simple if its lattice of `NambuPoissonIdeal`s is a
simple order (that is, `⊥ ≠ ⊤` and every ideal is `⊥` or `⊤`). -/
@[expose] def IsNambuPoissonSimple (R P : Type*) [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsLie3Ring P] : Prop := IsSimpleOrder (NambuPoissonIdeal R P)
/-- Definitional unfolding of `IsNambuPoissonSimple`. -/
theorem isNambuPoissonSimple_def (R P : Type*) [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsLie3Ring P] :
    IsNambuPoissonSimple R P = IsSimpleOrder (NambuPoissonIdeal R P) := rfl
@[grind =] theorem isNambuPoissonSimple_iff {R P : Type*} [CommSemiring R]
    [NonUnitalCommRing P] [Module R P] [TernaryBracket P] [IsLie3Ring P] :
    IsNambuPoissonSimple R P ↔ Nontrivial P ∧ ∀ I : NambuPoissonIdeal R P, I = ⊥ ∨ I = ⊤ := by
  rw [isNambuPoissonSimple_def, isSimpleOrder_iff_isCoatom_bot]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨?_, fun I ↦ or_iff_not_imp_left.mpr fun hI ↦
    hmax I (bot_lt_iff_ne_bot.mpr hI)⟩, fun ⟨_, hdic⟩ ↦ ⟨?_, fun I hI ↦
      (hdic I).resolve_left hI.ne'⟩⟩
  · by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne; ext x; simp [Subsingleton.elim x 0]
  · obtain ⟨x, hx⟩ := exists_ne (0 : P)
    intro h; exact hx (NambuPoissonIdeal.mem_bot.mp (h.symm ▸ NambuPoissonIdeal.mem_top x))

/-- An `R`-linear non-unital algebra homomorphism preserving the ternary bracket. -/
structure NambuPoissonHom (R P₁ P₂ : Type*) [CommSemiring R]
    [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
    [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂] extends P₁ →ₙₐ[R] P₂ where
  /-- Preservation of the ternary bracket. -/
  map_lie3' : ∀ a b c : P₁, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆
/-- The underlying `NonUnitalAlgHom` of a `NambuPoissonHom`. -/
add_decl_doc NambuPoissonHom.toNonUnitalAlgHom

namespace NambuPoissonHom
variable {R P₁ P₂ P₃ : Type*} [CommSemiring R]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]
  [NonUnitalCommRing P₃] [Module R P₃] [TernaryBracket P₃]

/-- `FunLike` instance on `NambuPoissonHom R P₁ P₂`. -/
instance instFunLike : FunLike (NambuPoissonHom R P₁ P₂) P₁ P₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- `NonUnitalAlgHomClass` instance on `NambuPoissonHom R P₁ P₂`. -/
instance instNonUnitalAlgHomClass : NonUnitalAlgHomClass (NambuPoissonHom R P₁ P₂) R P₁ P₂ where
  map_smulₛₗ f := f.map_smul'; map_add f := f.map_add'
  map_zero f := f.map_zero'; map_mul f := f.map_mul'

section HomAPI
variable (f : NambuPoissonHom R P₁ P₂)
@[simp] theorem toFun_eq_coe : f.toFun = ⇑f := rfl
@[simp] theorem coe_toNonUnitalAlgHom : ⇑f.toNonUnitalAlgHom = f := rfl
@[simp] theorem mk_apply (g : P₁ →ₙₐ[R] P₂) (h) (x : P₁) :
    (⟨g, h⟩ : NambuPoissonHom R P₁ P₂) x = g x := rfl
@[simp, grind =] theorem map_lie3 (a b c : P₁) : f ⁅a, b, c⁆ = ⁅f a, f b, f c⁆ := f.map_lie3' a b c
@[ext] theorem ext {f g : NambuPoissonHom R P₁ P₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
/-- Underlying `R`-linear map of a `NambuPoissonHom`. -/
@[expose] def toLinearMap : P₁ →ₗ[R] P₂ := ⟨⟨f, f.map_add'⟩, f.map_smul'⟩
@[simp] theorem coe_toLinearMap : ⇑f.toLinearMap = f := rfl
/-- Underlying `Lie3Hom` of a `NambuPoissonHom`. -/
@[expose, coe] def toLie3Hom : Lie3Hom R P₁ P₂ := ⟨f.toLinearMap, f.map_lie3'⟩
/-- Coercion from `NambuPoissonHom R P₁ P₂` to `Lie3Hom R P₁ P₂`. -/
instance instCoeToLie3Hom : Coe (NambuPoissonHom R P₁ P₂) (Lie3Hom R P₁ P₂) := ⟨toLie3Hom⟩
@[simp, norm_cast] theorem coe_toLie3Hom : ⇑(f : Lie3Hom R P₁ P₂) = f := rfl
/-- The range of a `NambuPoissonHom`, bundled as a `NambuPoissonSubalgebra` of the codomain. -/
@[expose] def range : NambuPoissonSubalgebra R P₂ where
  toSubmodule := LinearMap.range f.toLinearMap
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul f x y⟩
  lie3_mem' := by rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩; exact ⟨⁅x, y, z⁆, f.map_lie3 x y z⟩
@[simp, grind =] theorem mem_range {y : P₂} : y ∈ NambuPoissonHom.range f ↔ ∃ x, f x = y := Iff.rfl
@[simp] theorem range_toSubmodule :
    (NambuPoissonHom.range f).toSubmodule = LinearMap.range f.toLinearMap := rfl
end HomAPI
/-- Identity `NambuPoissonHom` on `P₁`. -/
@[expose] def id : NambuPoissonHom R P₁ P₁ := ⟨NonUnitalAlgHom.id R P₁, fun _ _ _ ↦ rfl⟩
@[simp, norm_cast] theorem coe_id : ⇑(id : NambuPoissonHom R P₁ P₁) = _root_.id := rfl
theorem id_apply (x : P₁) : (id : NambuPoissonHom R P₁ P₁) x = x := rfl
/-- Composition of `NambuPoissonHom`s. -/
@[expose] def comp (g : NambuPoissonHom R P₂ P₃) (f : NambuPoissonHom R P₁ P₂) :
    NambuPoissonHom R P₁ P₃ := ⟨g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom, fun _ _ _ ↦ by simp⟩
@[simp, norm_cast] theorem coe_comp (g : NambuPoissonHom R P₂ P₃) (f : NambuPoissonHom R P₁ P₂) :
    ⇑(g.comp f) = g ∘ f := rfl
theorem comp_apply (g : NambuPoissonHom R P₂ P₃) (f : NambuPoissonHom R P₁ P₂) (x : P₁) :
    g.comp f x = g (f x) := rfl
@[simp] theorem comp_id (f : NambuPoissonHom R P₁ P₂) : f.comp id = f := rfl
@[simp] theorem id_comp (f : NambuPoissonHom R P₁ P₂) : id.comp f = f := rfl
/-- Associativity of composition of `NambuPoissonHom`s. -/
theorem comp_assoc {P₄ : Type*} [NonUnitalCommRing P₄] [Module R P₄] [TernaryBracket P₄]
    (h : NambuPoissonHom R P₃ P₄) (g : NambuPoissonHom R P₂ P₃) (f : NambuPoissonHom R P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl
section ZeroKer
variable [IsLie3Ring P₂]
/-- Zero `NambuPoissonHom` into a $3$-Lie ring. -/
instance instZero : Zero (NambuPoissonHom R P₁ P₂) :=
  ⟨{ (0 : P₁ →ₙₐ[R] P₂) with map_lie3' := fun _ _ _ ↦ (zero_lie3 0 0).symm }⟩
/-- `NambuPoissonHom R P₁ P₂` is inhabited by `0` when `P₂` is a $3$-Lie ring. -/
instance instInhabited : Inhabited (NambuPoissonHom R P₁ P₂) := ⟨0⟩
@[simp] theorem zero_apply (x : P₁) : (0 : NambuPoissonHom R P₁ P₂) x = 0 := rfl
/-- The kernel of a `NambuPoissonHom` into a $3$-Lie ring, bundled as a `NambuPoissonIdeal`. -/
@[expose] def ker (f : NambuPoissonHom R P₁ P₂) : NambuPoissonIdeal R P₁ where
  toSubmodule := LinearMap.ker f.toLinearMap
  mul_mem_right' {a} b ha := by
    change f (a * b) = 0; have h0 : f a = 0 := ha; rw [map_mul, h0, zero_mul]
  lie3_mem' {a} b c ha := by
    change f ⁅a, b, c⁆ = 0; have h0 : f a = 0 := ha; rw [f.map_lie3, h0, zero_lie3]
@[simp, grind =] theorem mem_ker (f : NambuPoissonHom R P₁ P₂) {x : P₁} :
    x ∈ NambuPoissonHom.ker f ↔ f x = 0 := Iff.rfl
@[simp] theorem ker_toSubmodule (f : NambuPoissonHom R P₁ P₂) :
    (NambuPoissonHom.ker f).toSubmodule = LinearMap.ker f.toLinearMap := rfl
@[simp] theorem ker_toLie3Ideal (f : NambuPoissonHom R P₁ P₂) :
    (NambuPoissonHom.ker f).toLie3Ideal = f.toLie3Hom.ker := rfl
end ZeroKer
end NambuPoissonHom

/-- Canonical inclusion of a `NambuPoissonSubalgebra` into the ambient algebra. -/
@[expose] def NambuPoissonSubalgebra.incl {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] (S : NambuPoissonSubalgebra R P) : NambuPoissonHom R S P :=
  ⟨NonUnitalSubalgebraClass.subtype S, fun _ _ _ ↦ rfl⟩
@[simp] theorem NambuPoissonSubalgebra.incl_apply {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] (S : NambuPoissonSubalgebra R P) (x : S) :
    S.incl x = (x : P) := rfl

/-- An `R`-linear ring equivalence preserving the ternary bracket. -/
structure NambuPoissonEquiv (R P₁ P₂ : Type*) [CommSemiring R]
    [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
    [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂] extends P₁ ≃+* P₂ where
  /-- Compatibility with scalar multiplication. -/
  map_smul' : ∀ (r : R) (x : P₁), toFun (r • x) = r • toFun x
  /-- Preservation of the ternary bracket. -/
  map_lie3' : ∀ a b c : P₁, toFun ⁅a, b, c⁆ = ⁅toFun a, toFun b, toFun c⁆
/-- The underlying `RingEquiv` of a `NambuPoissonEquiv`. -/
add_decl_doc NambuPoissonEquiv.toRingEquiv

namespace NambuPoissonEquiv
variable {R P₁ P₂ P₃ : Type*} [CommSemiring R]
  [NonUnitalCommRing P₁] [Module R P₁] [TernaryBracket P₁]
  [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]
  [NonUnitalCommRing P₃] [Module R P₃] [TernaryBracket P₃]

/-- `EquivLike` instance on `NambuPoissonEquiv R P₁ P₂`. -/
instance instEquivLike : EquivLike (NambuPoissonEquiv R P₁ P₂) P₁ P₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact RingEquiv.ext (congrFun h₁)
/-- `RingEquivClass` instance on `NambuPoissonEquiv R P₁ P₂`. -/
instance instRingEquivClass : RingEquivClass (NambuPoissonEquiv R P₁ P₂) P₁ P₂ where
  map_mul e := e.map_mul'; map_add e := e.map_add'
/-- `LinearEquivClass` instance on `NambuPoissonEquiv R P₁ P₂`. -/
instance instLinearEquivClass : LinearEquivClass (NambuPoissonEquiv R P₁ P₂) R P₁ P₂ where
  map_add e := e.map_add'; map_smulₛₗ e := e.map_smul'

section EquivAPI
variable (e : NambuPoissonEquiv R P₁ P₂)
@[simp] theorem toFun_eq_coe : e.toFun = ⇑e := rfl
@[simp] theorem coe_toRingEquiv : ⇑e.toRingEquiv = e := rfl
@[simp] theorem mk_apply (g : P₁ ≃+* P₂) (hs hl) (x : P₁) :
    (⟨g, hs, hl⟩ : NambuPoissonEquiv R P₁ P₂) x = g x := rfl
@[simp, grind =] theorem map_lie3 (a b c : P₁) : e ⁅a, b, c⁆ = ⁅e a, e b, e c⁆ :=
  e.map_lie3' a b c
@[ext] theorem ext {e₁ e₂ : NambuPoissonEquiv R P₁ P₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Reinterprets a `NambuPoissonEquiv` as a `NambuPoissonHom`. -/
@[expose, coe] def toNambuPoissonHom : NambuPoissonHom R P₁ P₂ where
  toFun := e; map_smul' := e.map_smul'; map_zero' := map_zero e
  map_add' := map_add e; map_mul' := map_mul e; map_lie3' := e.map_lie3'
/-- Coercion from `NambuPoissonEquiv R P₁ P₂` to `NambuPoissonHom R P₁ P₂`. -/
instance instCoeToNambuPoissonHom :
    Coe (NambuPoissonEquiv R P₁ P₂) (NambuPoissonHom R P₁ P₂) := ⟨toNambuPoissonHom⟩
@[simp, norm_cast] theorem coe_toNambuPoissonHom : ⇑(e : NambuPoissonHom R P₁ P₂) = e := rfl
/-- Underlying `R`-linear equivalence of a `NambuPoissonEquiv`. -/
@[expose, coe] def toLinearEquiv : P₁ ≃ₗ[R] P₂ :=
  { e.toRingEquiv.toAddEquiv with map_smul' := e.map_smul' }
/-- Coercion from `NambuPoissonEquiv R P₁ P₂` to `P₁ ≃ₗ[R] P₂`. -/
instance instCoeToLinearEquiv :
    CoeOut (NambuPoissonEquiv R P₁ P₂) (P₁ ≃ₗ[R] P₂) := ⟨toLinearEquiv⟩
@[simp, norm_cast] theorem coe_toLinearEquiv : ⇑(e : P₁ ≃ₗ[R] P₂) = e := rfl
/-- Underlying `Lie3Equiv` of a `NambuPoissonEquiv`. -/
@[expose, coe] def toLie3Equiv : Lie3Equiv R P₁ P₂ := ⟨e.toLinearEquiv, e.map_lie3'⟩
/-- Coercion from `NambuPoissonEquiv R P₁ P₂` to `Lie3Equiv R P₁ P₂`. -/
instance instCoeToLie3Equiv : Coe (NambuPoissonEquiv R P₁ P₂) (Lie3Equiv R P₁ P₂) := ⟨toLie3Equiv⟩
@[simp, norm_cast] theorem coe_toLie3Equiv : ⇑(e : Lie3Equiv R P₁ P₂) = e := rfl
/-- Inverse of a `NambuPoissonEquiv`. -/
@[expose, symm] def symm : NambuPoissonEquiv R P₂ P₁ where
  toRingEquiv := e.toRingEquiv.symm; map_smul' := e.toLinearEquiv.symm.map_smul'
  map_lie3' := e.toLie3Equiv.symm.map_lie3'
@[simp] theorem symm_apply_apply (x : P₁) : e.symm (e x) = x := e.toRingEquiv.symm_apply_apply x
@[simp] theorem apply_symm_apply (y : P₂) : e (e.symm y) = y := e.toRingEquiv.apply_symm_apply y
@[simp] theorem symm_symm : e.symm.symm = e := rfl
end EquivAPI

/-- Identity `NambuPoissonEquiv` on `P₁`. -/
@[expose] def refl : NambuPoissonEquiv R P₁ P₁ :=
  ⟨RingEquiv.refl P₁, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
/-- `NambuPoissonEquiv R P₁ P₁` is inhabited by `refl`. -/
instance instInhabited : Inhabited (NambuPoissonEquiv R P₁ P₁) := ⟨refl⟩
@[simp] theorem refl_apply (x : P₁) : (refl : NambuPoissonEquiv R P₁ P₁) x = x := rfl
/-- Composition of `NambuPoissonEquiv`s. -/
@[expose, trans] def trans (e₁ : NambuPoissonEquiv R P₁ P₂) (e₂ : NambuPoissonEquiv R P₂ P₃) :
    NambuPoissonEquiv R P₁ P₃ :=
  ⟨e₁.toRingEquiv.trans e₂.toRingEquiv,
   fun r x ↦ by change e₂ (e₁ (r • x)) = r • e₂ (e₁ x); rw [map_smul, map_smul],
   fun a b c ↦ by change e₂ (e₁ ⁅a, b, c⁆) = ⁅e₂ (e₁ a), e₂ (e₁ b), e₂ (e₁ c)⁆; simp⟩
@[simp] theorem trans_apply (e₁ : NambuPoissonEquiv R P₁ P₂) (e₂ : NambuPoissonEquiv R P₂ P₃)
    (x : P₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl
@[simp] theorem self_trans_symm (e : NambuPoissonEquiv R P₁ P₂) :
    e.trans e.symm = refl := ext e.symm_apply_apply
@[simp] theorem symm_trans_self (e : NambuPoissonEquiv R P₁ P₂) :
    e.symm.trans e = refl := ext e.apply_symm_apply
/-- Promotes a bijective `NambuPoissonHom` to a `NambuPoissonEquiv`. -/
@[expose] noncomputable def ofBijective (f : NambuPoissonHom R P₁ P₂)
    (hf : Function.Bijective f) : NambuPoissonEquiv R P₁ P₂ where
  toRingEquiv := { Equiv.ofBijective f hf with map_mul' := map_mul f, map_add' := map_add f }
  map_smul' := map_smul f; map_lie3' := f.map_lie3'
@[simp] theorem ofBijective_apply (f : NambuPoissonHom R P₁ P₂) (hf : Function.Bijective f)
    (x : P₁) : ofBijective f hf x = f x := rfl
end NambuPoissonEquiv

/-! ### Nominal Quotients by `NambuPoissonIdeal`s -/

/-- Nominal quotient type `P ⧸ I` of `P` by a `NambuPoissonIdeal` `I` over a commutative ring `R`
(defined via `def`, not `abbrev`, to prevent typeclass diamonds with `P ⧸ I.toSubmodule`). -/
@[expose] def NambuPoissonIdeal.Quotient {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] (I : NambuPoissonIdeal R P) : Type _ := P ⧸ I.toSubmodule
/-- `HasQuotient` notation `P ⧸ I` for `NambuPoissonIdeal.Quotient I`. -/
instance NambuPoissonIdeal.instHasQuotient {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] : HasQuotient P (NambuPoissonIdeal R P) := ⟨Quotient⟩

namespace NambuPoissonIdeal.Quotient
section RingAndModuleStructure
variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]
  (I : NambuPoissonIdeal R P)

/-- Induced `NonUnitalCommRing` structure on the nominal quotient `P ⧸ I`. -/
instance instNonUnitalCommRing : NonUnitalCommRing (P ⧸ I) :=
  { Submodule.Quotient.addCommGroup I.toSubmodule with
    mul := fun x y ↦
      Quotient.liftOn₂' x y (fun a b ↦ (Submodule.Quotient.mk (a * b) : P ⧸ I.toSubmodule))
        fun a₁ b₁ a₂ b₂ ha hb ↦ (Submodule.Quotient.eq I.toSubmodule).mpr <| by
          have ha' := (Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' ha)
          have hb' := (Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' hb)
          rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by
            rw [sub_mul, mul_sub]; abel]
          exact add_mem (I.mul_mem_right b₁ ha') (I.mul_mem_left a₂ hb')
    left_distrib := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦
      congrArg Submodule.Quotient.mk (mul_add ..)
    right_distrib := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦
      congrArg Submodule.Quotient.mk (add_mul ..)
    zero_mul := Quotient.ind fun a ↦ congrArg Submodule.Quotient.mk (zero_mul a)
    mul_zero := Quotient.ind fun a ↦ congrArg Submodule.Quotient.mk (mul_zero a)
    mul_assoc := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦
      congrArg Submodule.Quotient.mk (mul_assoc ..)
    mul_comm := Quotient.ind₂ fun _ _ ↦ congrArg Submodule.Quotient.mk (mul_comm ..) }
/-- `P ⧸ I` is inhabited by `0`. -/
instance instInhabited : Inhabited (P ⧸ I) := ⟨0⟩
/-- `R`-module structure on the nominal quotient `P ⧸ I`. -/
instance instModule : Module R (P ⧸ I) := Submodule.Quotient.module I.toSubmodule
/-- `IsScalarTower` on the nominal quotient `P ⧸ I`. -/
instance instIsScalarTower [IsScalarTower R P P] : IsScalarTower R (P ⧸ I) (P ⧸ I) :=
  ⟨fun r ↦ Quotient.ind₂ fun a b ↦ congrArg Submodule.Quotient.mk (smul_mul_assoc r a b)⟩
/-- `SMulCommClass` on the nominal quotient `P ⧸ I`. -/
instance instSMulCommClass [SMulCommClass R P P] : SMulCommClass R (P ⧸ I) (P ⧸ I) :=
  ⟨fun r ↦ Quotient.ind₂ fun a b ↦ congrArg Submodule.Quotient.mk (mul_smul_comm r a b).symm⟩
/-- Canonical `R`-linear equivalence between `P ⧸ I` and `P ⧸ I.toSubmodule`. -/
@[expose] def linearEquiv : (P ⧸ I) ≃ₗ[R] (P ⧸ I.toSubmodule) :=
  LinearEquiv.refl R (P ⧸ I.toSubmodule)
end RingAndModuleStructure

section UnitalQuotientStructure
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] [TernaryBracket P]
  (I : NambuPoissonIdeal R P)
/-- Induced `CommRing` structure on `P ⧸ I` extending `instNonUnitalCommRing` definitionally. -/
instance instCommRing : CommRing (P ⧸ I) :=
  { instNonUnitalCommRing I with
    one := (Submodule.Quotient.mk 1 : P ⧸ I.toSubmodule)
    one_mul := Quotient.ind fun a ↦ congrArg Submodule.Quotient.mk (one_mul a)
    mul_one := Quotient.ind fun a ↦ congrArg Submodule.Quotient.mk (mul_one a) }
/-- Induced unital `Algebra R (P ⧸ I)` structure extending `instModule` definitionally. -/
instance instAlgebra : Algebra R (P ⧸ I) := Algebra.ofModule smul_mul_assoc mul_smul_comm
end UnitalQuotientStructure

section NambuPoissonQuotientStructure
variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]

section QuotientBracketAndLift
variable (I : NambuPoissonIdeal R P)
/-- Induced ternary bracket on the quotient `P ⧸ I` by a `NambuPoissonIdeal`. -/
instance instTernaryBracket : TernaryBracket (P ⧸ I) where
  lie3 x y z :=
    Quotient.liftOn' x (fun a ↦ Quotient.liftOn' y (fun b ↦ Quotient.liftOn' z
      (fun c ↦ (Submodule.Quotient.mk ⁅a, b, c⁆ : P ⧸ I.toSubmodule))
      fun _ _ hc ↦ (Submodule.Quotient.eq I.toSubmodule).mpr <| by
        rw [← lie3_sub]; exact I.lie3_mem_right
          ((Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' hc)) a b)
      fun _ _ hb ↦ by induction z using Quotient.inductionOn with | _ c =>
        exact (Submodule.Quotient.eq I.toSubmodule).mpr <| by
          rw [← lie3_sub_mid]; exact I.lie3_mem_mid
            ((Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' hb)) a c)
      fun _ _ ha ↦ by induction y using Quotient.inductionOn with | _ b =>
        induction z using Quotient.inductionOn with | _ c =>
        exact (Submodule.Quotient.eq I.toSubmodule).mpr <| by
          rw [← sub_lie3]; exact I.lie3_mem_left
            ((Submodule.Quotient.eq I.toSubmodule).mp (Quotient.sound' ha)) b c
/-- Canonical quotient homomorphism `P → P ⧸ I` bundled as a `NambuPoissonHom`. -/
@[expose] def mk : NambuPoissonHom R P (P ⧸ I) where
  toFun := I.toSubmodule.mkQ; map_smul' := I.toSubmodule.mkQ.map_smul'
  map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl; map_lie3' _ _ _ := rfl
@[simp, grind =] theorem mk_eq_zero {I : NambuPoissonIdeal R P} {x : P} : mk I x = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule
@[simp, grind =] theorem mk_eq_mk_iff {I : NambuPoissonIdeal R P} {x y : P} :
    mk I x = mk I y ↔ x - y ∈ I := Submodule.Quotient.eq I.toSubmodule
/-- The canonical projection `NambuPoissonIdeal.Quotient.mk I` is surjective. -/
theorem mk_surjective : Function.Surjective (mk I) := Submodule.Quotient.mk_surjective I.toSubmodule
@[simp] theorem linearEquiv_mk (x : P) : linearEquiv I (mk I x) = Submodule.Quotient.mk x := rfl
@[simp] theorem linearEquiv_symm_mk (x : P) :
    (linearEquiv I).symm (Submodule.Quotient.mk x) = mk I x := rfl
/-- Filippov $3$-Lie ring structure on the quotient `P ⧸ I`. -/
instance instIsLie3Ring : IsLie3Ring (P ⧸ I) where
  add_lie3 := Quotient.ind₂ fun _ _ ↦ Quotient.ind₂ fun _ _ ↦ congrArg (mk I) (add_lie3 ..)
  lie3_add_mid := Quotient.ind₂ fun _ _ ↦ Quotient.ind₂ fun _ _ ↦
    congrArg (mk I) (lie3_add_mid ..)
  lie3_add := Quotient.ind₂ fun _ _ ↦ Quotient.ind₂ fun _ _ ↦ congrArg (mk I) (lie3_add ..)
  lie3_self_left_mid := Quotient.ind₂ fun _ _ ↦ congrArg (mk I) (lie3_self_left_mid ..)
  lie3_self_left_right := Quotient.ind₂ fun _ _ ↦ congrArg (mk I) (lie3_self_left_right ..)
  lie3_self_mid_right := Quotient.ind₂ fun _ _ ↦ congrArg (mk I) (lie3_self_mid_right ..)
  filippov_lie3 := Quotient.ind₂ fun _ _ ↦ Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦
    congrArg (mk I) (filippov_lie3 ..)
/-- Filippov $3$-Lie `R`-algebra structure on the quotient `P ⧸ I`. -/
instance instIsLie3Algebra : IsLie3Algebra R (P ⧸ I) where
  smul_lie3 r := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦ congrArg (mk I) (smul_lie3 r a b c)
  lie3_smul_mid r := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦
    congrArg (mk I) (lie3_smul_mid r a b c)
  lie3_smul r := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦ congrArg (mk I) (lie3_smul r a b c)
/-- Nambu--Poisson `R`-algebra structure on the quotient `P ⧸ I`. -/
instance instIsNambuPoissonAlgebra : IsNambuPoissonAlgebra R (P ⧸ I) where
  leibniz_lie3 := Quotient.ind₂ fun a₁ a₂ ↦ Quotient.ind₂ fun b c ↦
    congrArg (mk I) (leibniz_lie3 (R := R) a₁ a₂ b c)
@[simp] theorem ker_mk : NambuPoissonHom.ker (mk I) = I := NambuPoissonIdeal.ext fun _ ↦ mk_eq_zero
/-- Canonical `Lie3Equiv` identifying `P ⧸ I` with the $3$-Lie quotient `P ⧸ I.toLie3Ideal`. -/
@[expose] def lie3Equiv : Lie3Equiv R (P ⧸ I) (P ⧸ I.toLie3Ideal) :=
  let fwd := I.toSubmodule.liftQ (Lie3Ideal.Quotient.mk I.toLie3Ideal).toLinearMap fun _ ha ↦
    Lie3Ideal.Quotient.mk_eq_zero.mpr ha
  let bwd := Lie3Ideal.Quotient.lift I.toLie3Ideal (mk I).toLie3Hom fun _ ha ↦ mk_eq_zero.mpr ha
  { toFun := fwd, invFun := bwd, map_add' := map_add fwd, map_smul' := fwd.map_smul'
    left_inv := Quotient.ind fun x ↦ Lie3Ideal.Quotient.lift_mk _ _ _ x
    right_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ := Lie3Ideal.Quotient.mk_surjective I.toLie3Ideal y
      have hb : bwd (Lie3Ideal.Quotient.mk I.toLie3Ideal x) = mk I x :=
        Lie3Ideal.Quotient.lift_mk _ _ _ x
      rw [hb]; rfl
    map_lie3' := Quotient.ind₂ fun _ _ ↦ Quotient.ind fun _ ↦ rfl }
@[simp] theorem lie3Equiv_mk (x : P) :
    lie3Equiv I (mk I x) = Lie3Ideal.Quotient.mk I.toLie3Ideal x := rfl
@[simp] theorem lie3Equiv_symm_mk (x : P) :
    (lie3Equiv I).symm (Lie3Ideal.Quotient.mk I.toLie3Ideal x) = mk I x :=
  (lie3Equiv I).symm_apply_eq.mpr (lie3Equiv_mk I x).symm
end QuotientBracketAndLift

section Lift
variable {P₂ : Type*} [NonUnitalCommRing P₂] [Module R P₂] [TernaryBracket P₂]
/-- Universal property of `P ⧸ I`: any `NambuPoissonHom` vanishing on `I` descends to `P ⧸ I`. -/
@[expose] def lift (I : NambuPoissonIdeal R P) (f : NambuPoissonHom R P P₂)
    (hf : ∀ a ∈ I, f a = 0) : NambuPoissonHom R (P ⧸ I) P₂ :=
  let g := I.toSubmodule.liftQ f.toLinearMap fun a ha ↦ hf a ha
  { toFun := g, map_smul' := g.map_smul', map_zero' := map_zero g, map_add' := map_add g
    map_mul' := Quotient.ind₂ fun a b ↦ map_mul f a b
    map_lie3' := Quotient.ind₂ fun a b ↦ Quotient.ind fun c ↦ f.map_lie3 a b c }
@[simp, grind =] theorem lift_mk (I : NambuPoissonIdeal R P) (f : NambuPoissonHom R P P₂)
    (hf : ∀ a ∈ I, f a = 0) (x : P) : lift I f hf (mk I x) = f x := rfl
@[simp] theorem lift_comp_mk (I : NambuPoissonIdeal R P) (f : NambuPoissonHom R P P₂)
    (hf : ∀ a ∈ I, f a = 0) : (lift I f hf).comp (mk I) = f := NambuPoissonHom.ext fun _ ↦ rfl
/-- Two `NambuPoissonHom`s out of `P ⧸ I` agreeing on `mk I x` for all `x : P` are equal. -/
theorem hom_ext {I : NambuPoissonIdeal R P} {g₁ g₂ : NambuPoissonHom R (P ⧸ I) P₂}
    (h : ∀ x : P, g₁ (mk I x) = g₂ (mk I x)) : g₁ = g₂ := NambuPoissonHom.ext (Quotient.ind h)
/-- Uniqueness of the descended homomorphism `NambuPoissonIdeal.Quotient.lift`. -/
theorem lift_unique {I : NambuPoissonIdeal R P} {f : NambuPoissonHom R P P₂}
    {hf : ∀ a ∈ I, f a = 0} {g : NambuPoissonHom R (P ⧸ I) P₂}
    (hg : ∀ x : P, g (mk I x) = f x) : g = lift I f hf := hom_ext hg
end Lift

@[grind =_] theorem isLie3Abelian_quotient_iff {I : NambuPoissonIdeal R P} :
    IsLie3Abelian (P ⧸ I) ↔ (Lie3Algebra.derivedIdeal R P).toSubmodule ≤ I.toSubmodule :=
  (lie3Equiv I).isLie3Abelian_iff.trans Lie3Algebra.isLie3Abelian_quotient_iff
end NambuPoissonQuotientStructure
@[simp] theorem mk_one {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] (I : NambuPoissonIdeal R P) :
    mk I (1 : P) = 1 := rfl
end NambuPoissonIdeal.Quotient

/-! ### 3. Center, Idempotents, and Canonical Unitalization (`Unitization R A`) -/

namespace NambuPoissonAlgebra
/-- The center `{a : P | ∀ b c : P, ⁅a, b, c⁆ = 0}` of a Nambu--Poisson `R`-algebra `P`. -/
@[expose] def center (R P : Type*) [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] : NambuPoissonSubalgebra R P where
  toSubmodule := (Lie3Algebra.center R P).toSubmodule
  mul_mem' {a₁ a₂} ha₁ ha₂ b c := by
    change ⁅a₁ * a₂, b, c⁆ = 0
    rw [leibniz_lie3 (R := R), ha₁ b c, ha₂ b c, mul_zero, mul_zero, add_zero]
  lie3_mem' {a _ _} ha _ _ := (Lie3Algebra.center R P).lie3_mem_left ha _ _
/-- Definitional unfolding of membership in `NambuPoissonAlgebra.center`. -/
theorem center_def (R P : Type*) [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] (a : P) :
    (a ∈ center R P) = ∀ b c : P, ⁅a, b, c⁆ = 0 := rfl
@[simp] theorem center_toSubmodule {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] :
    (center R P).toSubmodule = (Lie3Algebra.center R P).toSubmodule := rfl
@[simp] theorem center_toLie3Subalgebra {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] :
    (center R P).toLie3Subalgebra = (Lie3Algebra.center R P).toLie3Subalgebra := rfl
@[grind =] theorem mem_center_iff {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] {a : P} :
    a ∈ center R P ↔ ∀ b c : P, ⁅a, b, c⁆ = 0 := Iff.rfl
end NambuPoissonAlgebra

/-- Characteristic-free centrality of idempotents: every idempotent element `e` (`e * e = e`) of a
not-necessarily-unital Nambu--Poisson algebra belongs to `NambuPoissonAlgebra.center R P`. -/
theorem IsIdempotentElem.mem_nambuPoissonCenter {R P : Type*} [CommSemiring R]
    [NonUnitalCommRing P] [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] {e : P}
    (he : IsIdempotentElem e) : e ∈ NambuPoissonAlgebra.center R P := by
  rw [NambuPoissonAlgebra.mem_center_iff]; intro b c
  have h1 : ⁅e, b, c⁆ = e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆ := by
    conv_lhs => rw [← he.eq]; exact leibniz_lie3 (R := R) e e b c
  have h2 : e * ⁅e, b, c⁆ + 0 = e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆ := by
    rw [add_zero]; calc e * ⁅e, b, c⁆ = e * (e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆) := congrArg (e * ·) h1
      _ = (e * e) * ⁅e, b, c⁆ + (e * e) * ⁅e, b, c⁆ := by rw [mul_add, mul_assoc]
      _ = e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆ := by rw [he.eq]
  rw [h1, (add_left_cancel h2).symm, add_zero]

section UnitalCenter
variable {R P : Type*} [CommSemiring R] [CommRing P] [Algebra R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
include R
/-- The multiplicative identity `1` of a unital Nambu--Poisson algebra lies in its center. -/
theorem NambuPoissonAlgebra.one_mem_center : (1 : P) ∈ NambuPoissonAlgebra.center R P :=
  IsIdempotentElem.mem_nambuPoissonCenter IsIdempotentElem.one
/-- Every `algebraMap R P r` lies in the center of a unital Nambu--Poisson `R`-algebra. -/
theorem NambuPoissonAlgebra.algebraMap_mem_center (r : R) :
    algebraMap R P r ∈ NambuPoissonAlgebra.center R P := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact SMulMemClass.smul_mem r (NambuPoissonAlgebra.one_mem_center (R := R))
end UnitalCenter

section UnitalOneInt
variable {P : Type*} [CommRing P] [TernaryBracket P] [IsNambuPoissonAlgebra ℤ P]
@[simp, grind =] theorem lie3_one_left (b c : P) : ⁅(1 : P), b, c⁆ = 0 :=
  (IsIdempotentElem.mem_nambuPoissonCenter (R := ℤ) (P := P) IsIdempotentElem.one) b c
@[simp, grind =] theorem lie3_one_mid (a c : P) : ⁅a, (1 : P), c⁆ = 0 :=
  Lie3Algebra.lie3_eq_zero_of_mem_center_mid
    (IsIdempotentElem.mem_nambuPoissonCenter (R := ℤ) (P := P) IsIdempotentElem.one) a c
@[simp, grind =] theorem lie3_one_right (a b : P) : ⁅a, b, (1 : P)⁆ = 0 :=
  Lie3Algebra.lie3_eq_zero_of_mem_center_right
    (IsIdempotentElem.mem_nambuPoissonCenter (R := ℤ) (P := P) IsIdempotentElem.one) a b
end UnitalOneInt
namespace Unitization
open _root_.Unitization
section TernaryBracket
variable {R A : Type*}
/-- Canonical ternary bracket `⁅x, y, z⁆ = inr ⁅x.snd, y.snd, z.snd⁆` on `Unitization R A`. -/
instance instTernaryBracket [Zero R] [TernaryBracket A] :
    TernaryBracket (Unitization R A) := ⟨fun x y z ↦ inr ⁅x.snd, y.snd, z.snd⁆⟩
section BracketLemmas
variable [Zero R] [TernaryBracket A]
@[simp, grind =] theorem fst_lie3 (x y z : Unitization R A) : ⁅x, y, z⁆.fst = 0 := rfl
@[simp, grind =] theorem snd_lie3 (x y z : Unitization R A) :
    ⁅x, y, z⁆.snd = ⁅x.snd, y.snd, z.snd⁆ := rfl
@[simp, norm_cast, grind =] theorem inr_lie3 (a b c : A) :
    (inr ⁅a, b, c⁆ : Unitization R A) =
      ⁅(a : Unitization R A), (b : Unitization R A), (c : Unitization R A)⁆ := rfl
variable [AddCommGroup A] [IsLie3Ring A]
@[simp, grind =] theorem inl_lie3_left (r : R) (y z : Unitization R A) :
    ⁅(inl r : Unitization R A), y, z⁆ = 0 := _root_.Unitization.ext rfl (by simp)
@[simp, grind =] theorem inl_lie3_mid (x : Unitization R A) (r : R) (z : Unitization R A) :
    ⁅x, (inl r : Unitization R A), z⁆ = 0 := _root_.Unitization.ext rfl (by simp)
@[simp, grind =] theorem inl_lie3_right (x y : Unitization R A) (r : R) :
    ⁅x, y, (inl r : Unitization R A)⁆ = 0 := _root_.Unitization.ext rfl (by simp)
end BracketLemmas
/-- Filippov $3$-Lie ring structure on `Unitization R A`. -/
instance instIsLie3Ring [AddCommGroup R] [AddCommGroup A] [TernaryBracket A] [IsLie3Ring A] :
    IsLie3Ring (Unitization R A) where
  add_lie3 _ _ _ _ := _root_.Unitization.ext (add_zero 0).symm (add_lie3 ..)
  lie3_add_mid _ _ _ _ := _root_.Unitization.ext (add_zero 0).symm (lie3_add_mid ..)
  lie3_add _ _ _ _ := _root_.Unitization.ext (add_zero 0).symm (lie3_add ..)
  lie3_self_left_mid _ _ := _root_.Unitization.ext rfl (lie3_self_left_mid ..)
  lie3_self_left_right _ _ := _root_.Unitization.ext rfl (lie3_self_left_right ..)
  lie3_self_mid_right _ _ := _root_.Unitization.ext rfl (lie3_self_mid_right ..)
  filippov_lie3 _ _ _ _ _ := _root_.Unitization.ext (by simp) (filippov_lie3 ..)
/-- Filippov $3$-Lie `R`-algebra structure on `Unitization R A`. -/
instance instIsLie3Algebra [CommRing R] [AddCommGroup A] [Module R A] [TernaryBracket A]
    [IsLie3Algebra R A] : IsLie3Algebra R (Unitization R A) where
  smul_lie3 _ _ _ _ := _root_.Unitization.ext (smul_zero _).symm (smul_lie3 ..)
  lie3_smul_mid _ _ _ _ := _root_.Unitization.ext (smul_zero _).symm (lie3_smul_mid ..)
  lie3_smul _ _ _ _ := _root_.Unitization.ext (smul_zero _).symm (lie3_smul ..)
/-- Canonical unital Nambu--Poisson `R`-algebra structure on `Unitization R A`. -/
instance instIsNambuPoissonAlgebra [CommRing R] [NonUnitalCommRing A] [Module R A]
    [TernaryBracket A] [IsNambuPoissonAlgebra R A] : IsNambuPoissonAlgebra R (Unitization R A) where
  leibniz_lie3 x₁ x₂ y z := _root_.Unitization.ext (by simp) <| by
    simp only [snd_lie3, snd_mul, snd_add, fst_lie3, zero_smul, add_zero, add_lie3, smul_lie3]
    rw [leibniz_lie3 (R := R)]; abel
end TernaryBracket
section EmbeddingAndAugmentationIdeal
section ExplicitRA
variable (R A : Type*) [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [TernaryBracket A]
/-- The canonical embedding `inr : A → Unitization R A` bundled as a `NambuPoissonHom`. -/
@[expose] def inrNambuPoissonHom : NambuPoissonHom R A (Unitization R A) :=
  ⟨inrNonUnitalAlgHom R A, fun _ _ _ ↦ rfl⟩
@[simp] theorem inrNambuPoissonHom_apply (a : A) :
    inrNambuPoissonHom R A a = (a : Unitization R A) := rfl
/-- `Unitization.inrNambuPoissonHom R A` is injective. -/
theorem inrNambuPoissonHom_injective : Function.Injective (inrNambuPoissonHom R A) :=
  inr_injective
/-- The augmentation kernel `{x : Unitization R A | x.fst = 0}` as a `NambuPoissonIdeal`. -/
@[expose] def inrRangeIdeal : NambuPoissonIdeal R (Unitization R A) where
  carrier := {x : Unitization R A | x.fst = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by rw [Set.mem_ofPred_eq] at *; simp [hx, hy]
  smul_mem' r {x} hx := by rw [Set.mem_ofPred_eq] at *; simp [hx]
  mul_mem_right' {x} y hx := by rw [Set.mem_ofPred_eq] at *; simp [hx]
  lie3_mem' {_} _ _ _ := rfl
section
variable {R A}
@[simp, grind =] theorem mem_inrRangeIdeal {x : Unitization R A} :
    x ∈ inrRangeIdeal R A ↔ x.fst = 0 := Iff.rfl
end
@[simp] theorem coe_inrRangeIdeal :
    (inrRangeIdeal R A : Set (Unitization R A)) = Set.range (inrNambuPoissonHom R A) := by
  ext x; rw [SetLike.mem_coe, mem_inrRangeIdeal, Set.mem_range]
  exact ⟨fun hx ↦ ⟨x.snd, _root_.Unitization.ext hx.symm rfl⟩, fun ⟨_, ha⟩ ↦ ha ▸ rfl⟩
end ExplicitRA
section LiftUnital
variable {R A Q : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] [TernaryBracket A] [CommRing Q] [Algebra R Q] [TernaryBracket Q]
  [IsNambuPoissonAlgebra R Q]
/-- Extends `φ : NambuPoissonHom R A Q` into a unital algebra `Q` to `Unitization R A`. -/
@[expose] def liftNambuPoissonHom (φ : NambuPoissonHom R A Q) :
    NambuPoissonHom R (Unitization R A) Q where
  toNonUnitalAlgHom := (_root_.Unitization.lift φ.toNonUnitalAlgHom).toNonUnitalAlgHom
  map_lie3' x y z := by
    have hc : ∀ r : R, algebraMap R Q r ∈ NambuPoissonAlgebra.center R Q :=
      NambuPoissonAlgebra.algebraMap_mem_center
    change algebraMap R Q (0 : R) + φ ⁅x.snd, y.snd, z.snd⁆ = ⁅algebraMap R Q x.fst + φ x.snd,
      algebraMap R Q y.fst + φ y.snd, algebraMap R Q z.fst + φ z.snd⁆
    rw [map_zero, zero_add, add_lie3, (hc x.fst) _ _, zero_add, lie3_add_mid,
      Lie3Algebra.lie3_eq_zero_of_mem_center_mid (hc y.fst) _ _, zero_add, lie3_add,
      Lie3Algebra.lie3_eq_zero_of_mem_center_right (hc z.fst) _ _, zero_add, φ.map_lie3]
@[simp] theorem liftNambuPoissonHom_apply (φ : NambuPoissonHom R A Q) (x : Unitization R A) :
    liftNambuPoissonHom φ x = algebraMap R Q x.fst + φ x.snd := rfl
/-- `liftNambuPoissonHom φ` preserves the multiplicative identity `1`. -/
theorem liftNambuPoissonHom_one (φ : NambuPoissonHom R A Q) : liftNambuPoissonHom φ 1 = 1 := by simp
@[simp] theorem liftNambuPoissonHom_comp_inr (φ : NambuPoissonHom R A Q) :
    (liftNambuPoissonHom φ).comp (inrNambuPoissonHom R A) = φ := by ext a; simp
end LiftUnital
end EmbeddingAndAugmentationIdeal
section CanonicalSelfAction
variable {R A : Type*}
/-- Canonical scalar action `(r, x) • u = r • u + x * u` of `Unitization R A` on `A`. -/
scoped instance instSMulTarget [SMul R A] [Add A] [Mul A] : SMul (Unitization R A) A :=
  ⟨fun x u ↦ x.fst • u + x.snd * u⟩
private lemma smul_target_def [SMul R A] [Add A] [Mul A] (x : Unitization R A) (u : A) :
    x • u = x.fst • u + x.snd * u := rfl
@[simp, grind =] theorem inl_smul_target [NonUnitalNonAssocSemiring A] [SMul R A]
    (r : R) (u : A) : (inl r : Unitization R A) • u = r • u := by
  rw [smul_target_def, fst_inl, snd_inl, zero_mul, add_zero]
section SelfActionSemiring
variable [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
@[simp, grind =] theorem inr_smul_target (a u : A) : (a : Unitization R A) • u = a * u := by
  rw [smul_target_def, fst_inr, snd_inr, zero_smul, zero_add]
@[simp, norm_cast] theorem inr_smul_eq_mul (x : Unitization R A) (u : A) :
    (inr (x • u) : Unitization R A) = x * (u : Unitization R A) :=
  _root_.Unitization.ext (mul_zero x.fst).symm (by simp [smul_target_def])
@[simp, norm_cast] theorem inr_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    (inr (∑ i ∈ s, f i) : Unitization R A) = ∑ i ∈ s, (f i : Unitization R A) :=
  map_sum (inrHom R R A) f s
end SelfActionSemiring
/-- Canonical unital `Module (Unitization R A) A` structure on a non-unital `R`-algebra `A`. -/
scoped instance instModuleTarget [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : Module (Unitization R A) A where
  one_smul _ := inr_injective (R := R) (by rw [inr_smul_eq_mul, one_mul])
  mul_smul _ _ _ := inr_injective (R := R) (by simp only [inr_smul_eq_mul, mul_assoc])
  smul_zero _ := inr_injective (R := R) (by simp only [inr_smul_eq_mul, inr_zero, mul_zero])
  smul_add _ _ _ := inr_injective (R := R) (by simp only [inr_smul_eq_mul, inr_add, mul_add])
  add_smul _ _ _ := inr_injective (R := R) (by simp only [inr_smul_eq_mul, add_mul, inr_add])
  zero_smul _ := inr_injective (R := R) (by simp only [inr_smul_eq_mul, zero_mul, inr_zero])
end CanonicalSelfAction
end Unitization

/-! ### 4. Finite-Product and Positive-Power Derivation Formulas -/

namespace NambuPoissonAlgebra
private lemma prod_univ_erase_last {M : Type*} [CommMonoid M] {d : ℕ} (f : Fin (d + 1) → M) :
    ∏ τ ∈ Finset.univ.erase (Fin.last d), f τ = ∏ i : Fin d, f i.castSucc := by
  have heq : Finset.univ.erase (Fin.last d) = Finset.univ.map Fin.castSuccEmb := by
    ext x; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_map,
      true_and, Fin.castSuccEmb_apply]
    exact ⟨fun hx ↦ ⟨⟨x.val, Nat.lt_of_le_of_ne (Fin.le_last x)
        (Fin.val_ne_of_ne hx)⟩, Fin.ext rfl⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (Fin.castSucc_lt_last i).ne⟩
  rw [heq, Finset.prod_map]; rfl
private lemma prod_univ_erase_castSucc {M : Type*} [CommMonoid M] {d : ℕ} (f : Fin (d + 1) → M)
    (i : Fin d) :
    ∏ τ ∈ Finset.univ.erase i.castSucc, f τ =
      f (Fin.last d) * ∏ τ ∈ Finset.univ.erase i, f τ.castSucc := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne',
    Finset.mem_univ _⟩)]
  congr 1
  have heq : (Finset.univ.erase i.castSucc).erase (Fin.last d) =
      (Finset.univ.erase i).map Fin.castSuccEmb := by
    ext x; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_map,
      Fin.castSuccEmb_apply]
    refine ⟨fun ⟨hl, hi⟩ ↦
      ⟨⟨x.val, Nat.lt_of_le_of_ne (Fin.le_last x) (Fin.val_ne_of_ne hl)⟩, ?_, Fin.ext rfl⟩, ?_⟩
    · intro h; exact hi (by rw [← h]; rfl)
    · rintro ⟨j, hj, rfl⟩; exact ⟨(Fin.castSucc_lt_last j).ne, fun h ↦ hj (Fin.castSucc_inj.mp h)⟩
  rw [heq, Finset.prod_map]; rfl
section UnitalProductAndPower
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
include R
/-- Finite-product derivation rule in the first slot of a unital Nambu--Poisson algebra. -/
theorem lie3_prod_left {k : ℕ} (a : Fin k → P) (b c : P) :
    ⁅∏ i, a i, b, c⁆ = ∑ i, (∏ τ ∈ Finset.univ.erase i, a τ) * ⁅a i, b, c⁆ := by
  induction k with
  | zero => have : IsNambuPoissonAlgebra ℤ P := IsNambuPoissonAlgebra.toInt R; simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc, leibniz_lie3 (R := R), ih, Fin.sum_univ_castSucc, Finset.mul_sum,
      prod_univ_erase_last]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [prod_univ_erase_castSucc, mul_assoc]
/-- Finite-product derivation rule in the middle slot of a unital Nambu--Poisson algebra. -/
theorem lie3_prod_mid (a : P) {s : ℕ} (b : Fin s → P) (c : P) :
    ⁅a, ∏ j, b j, c⁆ = ∑ j, (∏ μ ∈ Finset.univ.erase j, b μ) * ⁅a, b j, c⁆ := by
  rw [← lie3_cyclic a (∏ j, b j) c, lie3_prod_left (R := R)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [lie3_cyclic a (b j) c]
/-- Finite-product derivation rule in the third slot of a unital Nambu--Poisson algebra. -/
theorem lie3_prod_right (a b : P) {t : ℕ} (c : Fin t → P) :
    ⁅a, b, ∏ r, c r⁆ = ∑ r, (∏ ν ∈ Finset.univ.erase r, c ν) * ⁅a, b, c r⁆ := by
  rw [← lie3_cyclic_twice a b (∏ r, c r), lie3_prod_left (R := R)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [lie3_cyclic_twice a b (c r)]
/-- Simultaneous three-slot finite-product derivation formula in a unital Nambu--Poisson algebra. -/
theorem lie3_prod_prod_prod {k s t : ℕ} (a : Fin k → P) (b : Fin s → P) (c : Fin t → P) :
    ⁅∏ i, a i, ∏ j, b j, ∏ r, c r⁆ =
      ∑ i, ∑ j, ∑ r,
        (∏ τ ∈ Finset.univ.erase i, a τ) * (∏ μ ∈ Finset.univ.erase j, b μ) *
        (∏ ν ∈ Finset.univ.erase r, c ν) * ⁅a i, b j, c r⁆ := by
  rw [lie3_prod_left (R := R)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie3_prod_mid (R := R), Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lie3_prod_right (R := R), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, mul_assoc]
private lemma lie3_pow_succ_left (a b c : P) (k : ℕ) :
    ⁅a ^ (k + 1), b, c⁆ = (k + 1) • (a ^ k * ⁅a, b, c⁆) := by
  induction k with
  | zero => simp
  | succ d ih =>
    rw [pow_succ (a := a) (n := d + 1), leibniz_lie3 (R := R), ih, mul_smul_comm, ← mul_assoc,
      ← pow_succ' a d, ← succ_nsmul]
/-- Positive-power derivation rule `⁅a ^ k, b ^ s, c ^ t⁆ = (k * s * t) • (a ^ (k - 1) *
b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆)` in a unital Nambu--Poisson algebra. -/
theorem lie3_pow_pow_pow (a b c : P) {k s t : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ⁅a ^ k, b ^ s, c ^ t⁆ =
      (k * s * t) • (a ^ (k - 1) * b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆) := by
  have hk' := Nat.sub_add_cancel hk; have hs' := Nat.sub_add_cancel hs
  have ht' := Nat.sub_add_cancel ht
  have hm : ∀ u v w : P, ∀ n : ℕ, ⁅u, v ^ (n + 1), w⁆ = (n + 1) • (v ^ n * ⁅u, v, w⁆) :=
    fun u v w n ↦ by rw [← lie3_cyclic u (v ^ (n + 1)) w, lie3_pow_succ_left (R := R), lie3_cyclic]
  have hr : ∀ u v w : P, ∀ n : ℕ, ⁅u, v, w ^ (n + 1)⁆ = (n + 1) • (w ^ n * ⁅u, v, w⁆) :=
    fun u v w n ↦ by
      rw [← lie3_cyclic_twice u v (w ^ (n + 1)), lie3_pow_succ_left (R := R), lie3_cyclic_twice]
  have hpow : ⁅a ^ (k - 1 + 1), b ^ (s - 1 + 1), c ^ (t - 1 + 1)⁆ =
      ((k - 1 + 1) * (s - 1 + 1) * (t - 1 + 1)) •
        (a ^ (k - 1) * b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆) := by
    rw [lie3_pow_succ_left (R := R), hm, hr, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul]
    simp only [mul_assoc]
  simpa only [hk', hs', ht'] using hpow
end UnitalProductAndPower
/-- Non-empty product `a 0 * a 1 * ⋯ * a k` of `k + 1` elements in a type carrying `Mul`. -/
@[expose] def nonUnitalProd {P : Type*} [Mul P] : ∀ {k : ℕ}, (Fin (k + 1) → P) → P
  | 0, a => a 0
  | _ + 1, a => nonUnitalProd (Fin.init a) * a (Fin.last _)
@[simp, grind =] theorem nonUnitalProd_zero {P : Type*} [Mul P] (a : Fin 1 → P) :
    nonUnitalProd a = a 0 := rfl
@[simp, grind =] theorem nonUnitalProd_succ {P : Type*} [Mul P] {d : ℕ} (a : Fin (d + 2) → P) :
    nonUnitalProd a = nonUnitalProd (Fin.init a) * a (Fin.last (d + 1)) := rfl
/-- Positive power `a ^ (k + 1)` (`nonUnitalPow a 0 = a`, `nonUnitalPow a (d + 1) =
nonUnitalPow a d * a`) in a type carrying `Mul`. -/
@[expose] def nonUnitalPow {P : Type*} [Mul P] (a : P) : ℕ → P
  | 0 => a
  | d + 1 => nonUnitalPow a d * a
@[simp, grind =] theorem nonUnitalPow_zero {P : Type*} [Mul P] (a : P) : nonUnitalPow a 0 = a := rfl
@[simp, grind =] theorem nonUnitalPow_succ {P : Type*} [Mul P] (a : P) (d : ℕ) :
    nonUnitalPow a (d + 1) = nonUnitalPow a d * a := rfl
/-- Under `Unitization.inr`, `nonUnitalProd a` maps to `∏ i, (a i : Unitization R P)`. -/
@[simp, norm_cast] theorem inr_nonUnitalProd {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] {k : ℕ} (a : Fin (k + 1) → P) :
    (Unitization.inr (nonUnitalProd a) : Unitization R P) = ∏ i, (a i : Unitization R P) := by
  induction k with
  | zero => simp
  | succ d ih => rw [nonUnitalProd_succ, Unitization.inr_mul, ih (Fin.init a)]
                 symm; rw [Fin.prod_univ_castSucc]; rfl
/-- Under `Unitization.inr`, `nonUnitalPow a k` maps to `(a : Unitization R P) ^ (k + 1)`. -/
@[simp, norm_cast] theorem inr_nonUnitalPow {R P : Type*} [CommSemiring R] [NonUnitalCommRing P]
    [Module R P] [IsScalarTower R P P] [SMulCommClass R P P] (a : P) (k : ℕ) :
    (Unitization.inr (nonUnitalPow a k) : Unitization R P) = (a : Unitization R P) ^ (k + 1) := by
  induction k with
  | zero => exact (pow_one _).symm
  | succ d ih => rw [nonUnitalPow_succ, Unitization.inr_mul, ih, ← pow_succ]
section NonUnitalFormulas
open scoped PaperLib.Unitization
variable (R : Type*) {P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [TernaryBracket P] [IsNambuPoissonAlgebra R P]
/-- Non-unital first-slot finite-product derivation rule via `Unitization R P`. -/
theorem lie3_nonUnitalProd_left {k : ℕ} (a : Fin (k + 1) → P) (b c : P) :
    ⁅nonUnitalProd a, b, c⁆ =
      ∑ i, (∏ τ ∈ Finset.univ.erase i, (a τ : Unitization R P)) • ⁅a i, b, c⁆ :=
  Unitization.inr_injective (R := R) <| by
    rw [Unitization.inr_lie3, inr_nonUnitalProd, lie3_prod_left (R := R), Unitization.inr_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Unitization.inr_smul_eq_mul, Unitization.inr_lie3]
/-- Non-unital middle-slot finite-product derivation rule via `Unitization R P`. -/
theorem lie3_nonUnitalProd_mid (a : P) {s : ℕ} (b : Fin (s + 1) → P) (c : P) :
    ⁅a, nonUnitalProd b, c⁆ =
      ∑ j, (∏ μ ∈ Finset.univ.erase j, (b μ : Unitization R P)) • ⁅a, b j, c⁆ :=
  Unitization.inr_injective (R := R) <| by
    rw [Unitization.inr_lie3, inr_nonUnitalProd, lie3_prod_mid (R := R), Unitization.inr_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Unitization.inr_smul_eq_mul, Unitization.inr_lie3]
/-- Non-unital third-slot finite-product derivation rule via `Unitization R P`. -/
theorem lie3_nonUnitalProd_right (a b : P) {t : ℕ} (c : Fin (t + 1) → P) :
    ⁅a, b, nonUnitalProd c⁆ =
      ∑ r, (∏ ν ∈ Finset.univ.erase r, (c ν : Unitization R P)) • ⁅a, b, c r⁆ :=
  Unitization.inr_injective (R := R) <| by
    rw [Unitization.inr_lie3, inr_nonUnitalProd, lie3_prod_right (R := R), Unitization.inr_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Unitization.inr_smul_eq_mul, Unitization.inr_lie3]
/-- Non-unital simultaneous three-slot finite-product derivation formula via `Unitization R P`. -/
theorem lie3_nonUnitalProd_prod_prod {k s t : ℕ} (a : Fin (k + 1) → P)
    (b : Fin (s + 1) → P) (c : Fin (t + 1) → P) :
    ⁅nonUnitalProd a, nonUnitalProd b, nonUnitalProd c⁆ =
      ∑ i, ∑ j, ∑ r,
        ((∏ τ ∈ Finset.univ.erase i, (a τ : Unitization R P)) *
         (∏ μ ∈ Finset.univ.erase j, (b μ : Unitization R P)) *
         (∏ ν ∈ Finset.univ.erase r, (c ν : Unitization R P))) • ⁅a i, b j, c r⁆ :=
  Unitization.inr_injective (R := R) <| by
    rw [Unitization.inr_lie3, inr_nonUnitalProd, inr_nonUnitalProd, inr_nonUnitalProd,
      lie3_prod_prod_prod (R := R), Unitization.inr_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Unitization.inr_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Unitization.inr_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Unitization.inr_smul_eq_mul, Unitization.inr_lie3]
/-- Non-unital positive-power derivation identity via `Unitization R P`. -/
theorem lie3_nonUnitalPow (a b c : P) (k s t : ℕ) :
    ⁅nonUnitalPow a k, nonUnitalPow b s, nonUnitalPow c t⁆ =
      ((k + 1) * (s + 1) * (t + 1)) •
        (((a : Unitization R P) ^ k * (b : Unitization R P) ^ s * (c : Unitization R P) ^ t) •
          ⁅a, b, c⁆) :=
  Unitization.inr_injective (R := R) <| by
    rw [Unitization.inr_lie3, inr_nonUnitalPow, inr_nonUnitalPow, inr_nonUnitalPow,
      lie3_pow_pow_pow (R := R) _ _ _ (Nat.succ_pos k) (Nat.succ_pos s) (Nat.succ_pos t),
      Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_sub_one,
      Unitization.inr_smul, Unitization.inr_smul_eq_mul, Unitization.inr_lie3]
end NonUnitalFormulas

/-! ### 5. Subalgebra/Ideal Operations and Zorn Maximal Ideals -/

section SubspaceProduct
variable {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
section
variable (R) (A B : Submodule R P)
/-- The `R`-submodule spanned by all binary products `a * b` with `a ∈ A` and `b ∈ B`. -/
@[expose] def mulSubmodule : Submodule R P := Submodule.span R {x : P | ∃ a ∈ A, ∃ b ∈ B, a * b = x}
/-- Definitional unfolding of `NambuPoissonAlgebra.mulSubmodule`. -/
theorem mulSubmodule_def :
    mulSubmodule R A B = Submodule.span R {x : P | ∃ a ∈ A, ∃ b ∈ B, a * b = x} := rfl
variable {R A B} in
/-- Every product `a * b` with `a ∈ A` and `b ∈ B` belongs to `mulSubmodule R A B`. -/
theorem mul_mem_mulSubmodule {a b : P} (ha : a ∈ A) (hb : b ∈ B) :
    a * b ∈ mulSubmodule R A B := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
end
@[simp, grind =] theorem mulSubmodule_le {A B M : Submodule R P} :
    mulSubmodule R A B ≤ M ↔ ∀ a ∈ A, ∀ b ∈ B, a * b ∈ M := by
  rw [mulSubmodule_def, Submodule.span_le]
  exact ⟨fun h a ha b hb ↦ h ⟨a, ha, b, hb, rfl⟩, fun h _ ⟨a, ha, b, hb, hx⟩ ↦ hx ▸ h a ha b hb⟩
/-- Monotonicity of `NambuPoissonAlgebra.mulSubmodule` in both arguments. -/
theorem mulSubmodule_mono {A₁ A₂ B₁ B₂ : Submodule R P} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    mulSubmodule R A₁ B₁ ≤ mulSubmodule R A₂ B₂ :=
  mulSubmodule_le.mpr fun _ ha _ hb ↦ mul_mem_mulSubmodule (hA ha) (hB hb)
@[elab_as_elim]
private lemma mulSubmodule_induction {A B : Submodule R P} {C : P → Prop} {x : P}
    (hx : x ∈ mulSubmodule R A B) (h0 : C 0) (hadd : ∀ u v, C u → C v → C (u + v))
    (hsmul : ∀ (r : R) u, C u → C (r • u)) (hmul : ∀ a ∈ A, ∀ b ∈ B, C (a * b)) : C x := by
  refine Submodule.span_induction (p := fun y _ ↦ C y) ?_ h0 (fun _ _ _ _ ↦ hadd _ _)
    (fun r _ _ ↦ hsmul r _) hx
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact hmul a ha b hb
end SubspaceProduct
/-- In a unital commutative `R`-algebra `P`, `mulSubmodule R A B` coincides with `A * B`. -/
theorem mulSubmodule_eq_mul {R P : Type*} [CommSemiring R] [CommRing P] [Algebra R P]
    (A B : Submodule R P) : mulSubmodule R A B = A * B :=
  le_antisymm (mulSubmodule_le.mpr fun _ ha _ hb ↦ Submodule.mul_mem_mul ha hb)
    (Submodule.mul_le.mpr fun _ ha _ hb ↦ mul_mem_mulSubmodule ha hb)

/-- For any element `a : P` of a Nambu--Poisson `R`-algebra, `aP = {x : P | ∃ b : P, a * b = x}`
is a `NambuPoissonSubalgebra`. -/
@[expose] def principalMulSubalgebra (R : Type*) {P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] (a : P) :
    NambuPoissonSubalgebra R P where
  carrier := {x : P | ∃ b : P, a * b = x}
  zero_mem' := ⟨0, mul_zero a⟩
  add_mem' := by rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨b₁ + b₂, mul_add a b₁ b₂⟩
  smul_mem' := by rintro r _ ⟨b, rfl⟩; exact ⟨r • b, mul_smul_comm r a b⟩
  mul_mem' := by rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨b₁ * (a * b₂), (mul_assoc a b₁ _).symm⟩
  lie3_mem' := by
    rintro _ _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩ ⟨b₃, rfl⟩
    refine ⟨b₁ * ⁅a, b₂, a * b₃⁆ + ⁅b₁, a * b₂, a * b₃⁆, ?_⟩; symm
    rw [leibniz_lie3 (R := R) a b₁ (a * b₂) (a * b₃), leibniz_lie3_mid (R := R) a a b₂ (a * b₃),
      lie3_self_left_mid, mul_zero, zero_add, mul_add, ← mul_assoc b₁ a, mul_comm b₁ a, mul_assoc]
@[grind =] theorem mem_principalMulSubalgebra_iff {R P : Type*} [CommRing R]
    [NonUnitalCommRing P] [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P]
    {a x : P} : x ∈ principalMulSubalgebra R a ↔ ∃ b : P, a * b = x := Iff.rfl
/-- Right associative-ideal absorption `(a * b) * y ∈ principalMulSubalgebra R a`. -/
theorem mul_mem_principalMulSubalgebra_right {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] {a x : P}
    (hx : x ∈ principalMulSubalgebra R a) (y : P) : x * y ∈ principalMulSubalgebra R a := by
  rcases hx with ⟨b, rfl⟩; exact ⟨b * y, (mul_assoc a b y).symm⟩
/-- Left associative-ideal absorption `y * (a * b) ∈ principalMulSubalgebra R a`. -/
theorem mul_mem_principalMulSubalgebra_left {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P] {a x : P}
    (hx : x ∈ principalMulSubalgebra R a) (y : P) : y * x ∈ principalMulSubalgebra R a :=
  mul_comm y x ▸ mul_mem_principalMulSubalgebra_right hx y
end NambuPoissonAlgebra

namespace NambuPoissonSubalgebra
variable {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P] [TernaryBracket P]

/-- The sum `A + B` of a `NambuPoissonSubalgebra` `A` and a `NambuPoissonIdeal` `B`. -/
@[expose] def addIdeal [IsLie3Ring P] (A : NambuPoissonSubalgebra R P) (B : NambuPoissonIdeal R P) :
    NambuPoissonSubalgebra R P where
  toSubmodule := A.toSubmodule + B.toSubmodule
  mul_mem' {x y} hx hy := by
    change x * y ∈ A.toSubmodule ⊔ B.toSubmodule
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact Submodule.mem_sup.mpr ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂,
      add_mem (add_mem (B.mul_mem_left a₁ hb₂) (B.mul_mem_right a₂ hb₁))
        (B.mul_mem_right b₂ hb₁), by rw [add_mul, mul_add, mul_add]; abel⟩
  lie3_mem' {x y z} hx hy hz := by
    change ⁅x, y, z⁆ ∈ A.toSubmodule ⊔ B.toSubmodule
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    rcases Submodule.mem_sup.mp hz with ⟨a₃, ha₃, b₃, hb₃, rfl⟩
    exact Submodule.mem_sup.mpr ⟨⁅a₁, a₂, a₃⁆, A.lie3_mem ha₁ ha₂ ha₃,
      ⁅a₁, a₂, b₃⁆ + ⁅a₁, b₂, a₃ + b₃⁆ + ⁅b₁, a₂ + b₂, a₃ + b₃⁆,
      add_mem (add_mem (B.lie3_mem_right hb₃ a₁ a₂) (B.lie3_mem_mid hb₂ a₁ (a₃ + b₃)))
        (B.lie3_mem_left hb₁ (a₂ + b₂) (a₃ + b₃)),
      by rw [add_lie3, lie3_add_mid a₁ a₂ b₂, lie3_add a₁ a₂ a₃ b₃]; abel⟩
@[simp] theorem addIdeal_toSubmodule [IsLie3Ring P] (A : NambuPoissonSubalgebra R P)
    (B : NambuPoissonIdeal R P) : (A.addIdeal B).toSubmodule = A.toSubmodule + B.toSubmodule := rfl

private lemma mulIdeal_gen_lie3 [IsNambuPoissonAlgebra R P] (A : NambuPoissonSubalgebra R P)
    (B : NambuPoissonIdeal R P) {a₁ a₂ a₃ b₁ b₂ b₃ : P} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (ha₃ : a₃ ∈ A) (hb₁ : b₁ ∈ B) :
    ⁅a₁ * b₁, a₂ * b₂, a₃ * b₃⁆ ∈
      NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule := by
  have hexp : ⁅a₁ * b₁, a₂ * b₂, a₃ * b₃⁆ = ⁅a₁, a₂, a₃⁆ * (b₁ * b₂ * b₃) +
      a₃ * ((b₁ * b₂) * ⁅a₁, a₂, b₃⁆) + a₂ * (b₁ * ⁅a₁, b₂, a₃ * b₃⁆) +
      a₁ * ⁅b₁, a₂ * b₂, a₃ * b₃⁆ := by
    rw [leibniz_lie3 (R := R) a₁ b₁ (a₂ * b₂) (a₃ * b₃),
      leibniz_lie3_mid (R := R) a₁ a₂ b₂ (a₃ * b₃),
      leibniz_lie3_right (R := R) a₁ a₂ a₃ b₃, mul_add, mul_add, mul_add,
      show b₁ * (b₂ * (b₃ * ⁅a₁, a₂, a₃⁆)) = ⁅a₁, a₂, a₃⁆ * (b₁ * b₂ * b₃) by
        rw [← mul_assoc, ← mul_assoc, mul_comm (b₁ * b₂ * b₃)],
      show b₁ * (b₂ * (a₃ * ⁅a₁, a₂, b₃⁆)) = a₃ * ((b₁ * b₂) * ⁅a₁, a₂, b₃⁆) by
        rw [mul_left_comm b₂ a₃, mul_left_comm b₁ a₃, ← mul_assoc b₁ b₂],
      mul_left_comm b₁ a₂ _]
  rw [hexp]
  exact add_mem (add_mem (add_mem (NambuPoissonAlgebra.mul_mem_mulSubmodule (A.lie3_mem ha₁ ha₂ ha₃)
    (B.mul_mem_right b₃ (B.mul_mem_right b₂ hb₁)))
    (NambuPoissonAlgebra.mul_mem_mulSubmodule ha₃ (B.mul_mem_right _ (B.mul_mem_right b₂ hb₁))))
    (NambuPoissonAlgebra.mul_mem_mulSubmodule ha₂ (B.mul_mem_right _ hb₁)))
    (NambuPoissonAlgebra.mul_mem_mulSubmodule ha₁ (B.lie3_mem_left hb₁ _ _))

/-- The subspace product `AB` of a `NambuPoissonSubalgebra` `A` and a `NambuPoissonIdeal` `B`. -/
@[expose] def mulIdeal [IsNambuPoissonAlgebra R P] (A : NambuPoissonSubalgebra R P)
    (B : NambuPoissonIdeal R P) : NambuPoissonSubalgebra R P where
  toSubmodule := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule
  mul_mem' {x y} hx hy := by
    let M := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule; change x * y ∈ M
    refine NambuPoissonAlgebra.mulSubmodule_induction (C := fun u ↦ u * y ∈ M) hx
      (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
      (fun r _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem M r hu) fun a₁ ha₁ b₁ hb₁ ↦
        NambuPoissonAlgebra.mulSubmodule_induction (C := fun v ↦ (a₁ * b₁) * v ∈ M) hy
          (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [mul_add]; exact add_mem hu hv)
          (fun r _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem M r hu) fun a₂ ha₂ b₂ _ ↦ by
            rw [mul_assoc, mul_left_comm b₁ a₂ b₂, ← mul_assoc]
            exact NambuPoissonAlgebra.mul_mem_mulSubmodule (A.mul_mem ha₁ ha₂)
              (B.mul_mem_right b₂ hb₁)
  lie3_mem' {x y z} hx hy hz := by
    let M := NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule; change ⁅x, y, z⁆ ∈ M
    refine NambuPoissonAlgebra.mulSubmodule_induction (C := fun u ↦ ⁅u, y, z⁆ ∈ M) hx
      (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [add_lie3]; exact add_mem hu hv)
      (fun r _ hu ↦ by rw [smul_lie3]; exact Submodule.smul_mem M r hu) fun a₁ ha₁ b₁ hb₁ ↦
        NambuPoissonAlgebra.mulSubmodule_induction (C := fun v ↦ ⁅a₁ * b₁, v, z⁆ ∈ M) hy
          (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [lie3_add_mid]; exact add_mem hu hv)
          (fun r _ hu ↦ by rw [lie3_smul_mid]; exact Submodule.smul_mem M r hu) fun a₂ ha₂ b₂ _ ↦
            NambuPoissonAlgebra.mulSubmodule_induction (C := fun w ↦ ⁅a₁ * b₁, a₂ * b₂, w⁆ ∈ M) hz
              (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [lie3_add]; exact add_mem hu hv)
              (fun r _ hu ↦ by rw [lie3_smul]; exact Submodule.smul_mem M r hu)
              fun a₃ ha₃ b₃ _ ↦ mulIdeal_gen_lie3 A B ha₁ ha₂ ha₃ hb₁
@[simp] theorem mulIdeal_toSubmodule [IsNambuPoissonAlgebra R P] (A : NambuPoissonSubalgebra R P)
    (B : NambuPoissonIdeal R P) :
    (A.mulIdeal B).toSubmodule =
      NambuPoissonAlgebra.mulSubmodule R A.toSubmodule B.toSubmodule := rfl
end NambuPoissonSubalgebra

namespace NambuPoissonIdeal
/-- Product `I * J` of two `NambuPoissonIdeal`s with underlying submodule
`mulSubmodule R I.toSubmodule J.toSubmodule`. -/
instance instMul {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] : Mul (NambuPoissonIdeal R P) where
  mul I J :=
    { toSubmodule := NambuPoissonAlgebra.mulSubmodule R I.toSubmodule J.toSubmodule
      mul_mem_right' := fun {x} c hx ↦ by
        let M := NambuPoissonAlgebra.mulSubmodule R I.toSubmodule J.toSubmodule; change x * c ∈ M
        refine NambuPoissonAlgebra.mulSubmodule_induction (C := fun u ↦ u * c ∈ M) hx
          (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
          (fun r _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem M r hu) fun a ha b hb ↦ by
            rw [mul_assoc]; exact NambuPoissonAlgebra.mul_mem_mulSubmodule ha (J.mul_mem_right c hb)
      lie3_mem' := fun {x} c d hx ↦ by
        let M := NambuPoissonAlgebra.mulSubmodule R I.toSubmodule J.toSubmodule
        change ⁅x, c, d⁆ ∈ M
        refine NambuPoissonAlgebra.mulSubmodule_induction (C := fun u ↦ ⁅u, c, d⁆ ∈ M) hx
          (by simp [zero_mem]) (fun _ _ hu hv ↦ by rw [add_lie3]; exact add_mem hu hv)
          (fun r _ hu ↦ by rw [smul_lie3]; exact Submodule.smul_mem M r hu) fun a ha b hb ↦ by
            rw [leibniz_lie3 (R := R), mul_comm b ⁅a, c, d⁆]
            exact add_mem (NambuPoissonAlgebra.mul_mem_mulSubmodule (I.lie3_mem_left ha c d) hb)
              (NambuPoissonAlgebra.mul_mem_mulSubmodule ha (J.lie3_mem_left hb c d)) }
@[simp] theorem mul_toSubmodule {R P : Type*} [CommSemiring R] [NonUnitalCommRing P] [Module R P]
    [TernaryBracket P] [IsNambuPoissonAlgebra R P] (I J : NambuPoissonIdeal R P) :
    (I * J).toSubmodule = NambuPoissonAlgebra.mulSubmodule R I.toSubmodule J.toSubmodule := rfl

/-- Over any commutative ring `R`, `P ⧸ I` is simple iff `I` is a coatom in `NambuPoissonIdeal`. -/
theorem Quotient.isNambuPoissonSimple_iff_isCoatom {R P : Type*} [CommRing R]
    [NonUnitalCommRing P] [Module R P] [TernaryBracket P] [IsNambuPoissonAlgebra R P]
    {I : NambuPoissonIdeal R P} : IsNambuPoissonSimple R (P ⧸ I) ↔ IsCoatom I := by
  rw [isNambuPoissonSimple_iff, IsCoatom]; constructor
  · rintro ⟨_, hdic⟩
    have hne_top : I ≠ ⊤ := by
      rintro rfl; obtain ⟨q, hq⟩ := exists_ne (0 : P ⧸ (⊤ : NambuPoissonIdeal R P))
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective ⊤ q; exact hq (Quotient.mk_eq_zero.mpr trivial)
    refine ⟨hne_top, fun J hIJ ↦ ?_⟩
    obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hIJ
    let K : NambuPoissonIdeal R (P ⧸ I) :=
      { toSubmodule := J.toSubmodule.map (Quotient.mk I).toLinearMap
        mul_mem_right' := by rintro _ b ⟨y, hyJ, rfl⟩; obtain ⟨z, rfl⟩ := Quotient.mk_surjective I b
                             exact ⟨y * z, J.mul_mem_right z hyJ, map_mul (Quotient.mk I) y z⟩
        lie3_mem' := by rintro _ b c ⟨y, hyJ, rfl⟩; obtain ⟨z₁, rfl⟩ := Quotient.mk_surjective I b
                        obtain ⟨z₂, rfl⟩ := Quotient.mk_surjective I c
                        exact ⟨⁅y, z₁, z₂⁆, J.lie3_mem_left hyJ z₁ z₂,
                          (Quotient.mk I).map_lie3 y z₁ z₂⟩ }
    have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ hxI <| by
      have hmem : Quotient.mk I x ∈ K := ⟨x, hxJ, rfl⟩
      rw [hbot, mem_bot, Quotient.mk_eq_zero] at hmem; exact hmem
    ext u; simp only [mem_top, iff_true]
    rcases ((hdic K).resolve_left hK_ne_bot ▸ mem_top _ : Quotient.mk I u ∈ K) with ⟨y, hyJ, hyu⟩
    rw [show u = y - (y - u) by abel]; exact sub_mem hyJ (hIJ.le (Quotient.mk_eq_mk_iff.mp hyu))
  · rintro ⟨hne_top, hmax⟩
    have hex : ∃ x : P, x ∉ I := by
      by_contra hall; push Not at hall
      exact hne_top (ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
    obtain ⟨x, hx⟩ := hex
    refine ⟨⟨Quotient.mk I x, 0, mt Quotient.mk_eq_zero.mp hx⟩, fun K ↦ ?_⟩
    let J : NambuPoissonIdeal R P :=
      { toSubmodule := K.toSubmodule.comap (Quotient.mk I).toLinearMap
        mul_mem_right' := fun {a} b ha ↦ by
          change Quotient.mk I (a * b) ∈ K; rw [map_mul]; exact K.mul_mem_right (Quotient.mk I b) ha
        lie3_mem' := fun {a} b c ha ↦ by
          change Quotient.mk I ⁅a, b, c⁆ ∈ K; rw [(Quotient.mk I).map_lie3]
          exact K.lie3_mem_left ha _ _ }
    have hIJ : I ≤ J := fun a ha ↦ by
      change Quotient.mk I a ∈ K; rw [Quotient.mk_eq_zero.mpr ha]; exact zero_mem K
    rcases eq_or_lt_of_le hIJ with hJI | hlt
    · left; ext q; obtain ⟨x, rfl⟩ := Quotient.mk_surjective I q
      change Quotient.mk I x ∈ K ↔ Quotient.mk I x = 0
      rw [Quotient.mk_eq_zero]; exact (SetLike.ext_iff.mp hJI x).symm
    · right; have hJtop : J = ⊤ := hmax J hlt
      ext q; obtain ⟨x, rfl⟩ := Quotient.mk_surjective I q
      simp only [mem_top, iff_true]; exact (hJtop ▸ mem_top x : x ∈ J)
/-- Every nontrivial unital non-simple Nambu--Poisson `R`-algebra possesses a proper nonzero
maximal `NambuPoissonIdeal` (whose quotient is simple). -/
theorem exists_maximal_proper_nonzero {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [Nontrivial P] [TernaryBracket P] [IsNambuPoissonAlgebra R P]
    (hns : ¬ IsNambuPoissonSimple R P) :
    ∃ M : NambuPoissonIdeal R P, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsCoatom M := by
  rw [isNambuPoissonSimple_iff] at hns; push Not at hns
  obtain ⟨I₀, hI₀_bot, hI₀_top⟩ := hns inferInstance
  let S : Set (NambuPoissonIdeal R P) := {J | I₀ ≤ J ∧ J ≠ ⊤}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch; rcases c.eq_empty_or_nonempty with rfl | ⟨J₀, hJ₀⟩
    · exact ⟨I₀, ⟨le_rfl, hI₀_top⟩, fun _ h ↦ False.elim h⟩
    · let U : NambuPoissonIdeal R P :=
        { carrier := ⋃ J ∈ c, (J : Set P)
          zero_mem' := Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, zero_mem J₀⟩
          add_mem' := fun {x y} hx hy ↦ by
            rcases Set.mem_iUnion₂.mp hx with ⟨J₁, hJ₁, hx₁⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨J₂, hJ₂, hy₂⟩
            rcases hch.total hJ₁ hJ₂ with hle | hle
            · exact Set.mem_iUnion₂.mpr ⟨J₂, hJ₂, add_mem (hle hx₁) hy₂⟩
            · exact Set.mem_iUnion₂.mpr ⟨J₁, hJ₁, add_mem hx₁ (hle hy₂)⟩
          smul_mem' := fun r {x} hx ↦ by
            rcases Set.mem_iUnion₂.mp hx with ⟨J, hJ, h⟩
            exact Set.mem_iUnion₂.mpr ⟨J, hJ, SMulMemClass.smul_mem r h⟩
          mul_mem_right' := fun {a} b ha ↦ by
            rcases Set.mem_iUnion₂.mp ha with ⟨J, hJ, h⟩
            exact Set.mem_iUnion₂.mpr ⟨J, hJ, J.mul_mem_right b h⟩
          lie3_mem' := fun {a} b c ha ↦ by
            rcases Set.mem_iUnion₂.mp ha with ⟨J, hJ, h⟩
            exact Set.mem_iUnion₂.mpr ⟨J, hJ, J.lie3_mem_left h b c⟩ }
      have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
        rcases Set.mem_iUnion₂.mp (eq_top_iff_one_mem U |>.mp htop) with ⟨J, hJc, h1J⟩
        exact (hcS hJc).2 (J.eq_top_iff_one_mem.mpr h1J)
      exact ⟨U, ⟨(hcS hJ₀).1.trans fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨J₀, hJ₀, hx⟩, hU_ne_top⟩,
        fun J hJc _ hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJc, hx⟩⟩
  obtain ⟨M, hMS, hMmax⟩ := zorn_le₀ S hchain
  refine ⟨M, fun hbot ↦ hI₀_bot (le_bot_iff.mp (hbot ▸ hMS.1)), hMS.2, ⟨hMS.2, fun K hMK ↦ ?_⟩⟩
  by_contra hK_top; exact hMK.ne (le_antisymm hMK.le (hMmax ⟨hMS.1.trans hMK.le, hK_top⟩ hMK.le))
end NambuPoissonIdeal
end PaperLib
