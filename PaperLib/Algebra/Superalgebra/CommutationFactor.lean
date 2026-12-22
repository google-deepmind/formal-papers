module

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.KoszulBraiding
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commutation Factors on Abelian Groups

Foundational theory of bicharacters and Scheunert commutation factors (skew-symmetric bicharacters)
$\varepsilon : \Gamma \times \Gamma \to R^\times$ on an additive abelian group $\Gamma$ with
values in the unit group $R^\times$ of a commutative semiring (or ring) $R$, together with their
minimal axioms, basic algebraic identities, diagonal parity homomorphisms, functoriality in both
$\Gamma$ and $R$, Scheunert's antisymmetrization and factorization on free abelian groups,
canonical examples, and sharp criteria distinguishing symmetric from non-symmetric factors.

## Main declarations

- `ColorAlgebra.Bicharacter`: multiplicative bicharacter $\Gamma \times \Gamma \to R^\times$,
  bridging `IsMulBicharacter`.
- `ColorAlgebra.CommutationFactor`: commutation factor $\Gamma \times \Gamma \to R^\times$
  defined by reciprocity and left multiplicativity, deriving right multiplicativity and bridging
  `IsSkewInvolutiveBicharacter`.
- `ColorAlgebra.CommutationFactor.op`, `ColorAlgebra.CommutationFactor.IsSymmetric`,
  `ColorAlgebra.CommutationFactor.diagParity`, `ColorAlgebra.CommutationFactor.diagParityHom`,
  `ColorAlgebra.CommutationFactor.evenSubgroup`, `ColorAlgebra.CommutationFactor.oddSubset`,
  `ColorAlgebra.CommutationFactor.IsAlternating`: opposite factor, symmetry, diagonal parity
  homomorphism $\chi_\varepsilon : \Gamma \to \mu_2(R)$, even subgroup, odd subset, and alternating
  predicate, plus pointwise `CommGroup` structure.
- `ColorAlgebra.CommutationFactor.comapAddMonoidHom`, `ColorAlgebra.CommutationFactor.mapRingHom`,
  `ColorAlgebra.CommutationFactor.extProd`, `ColorAlgebra.CommutationFactor.ofBicharacter`,
  `ColorAlgebra.CommutationFactor.scheunert_factorization`: functoriality, external products,
  Scheunert's antisymmetrization, and factorization on free abelian groups.
- `ColorAlgebra.CommutationFactor.trivial`, `ColorAlgebra.CommutationFactor.koszulZMod2`,
  `ColorAlgebra.CommutationFactor.ofParityHom`, `ColorAlgebra.CommutationFactor.parityInt`,
  `ColorAlgebra.CommutationFactor.ofSymmBilinearInt`,
  `ColorAlgebra.CommutationFactor.ofSymmBilinearZMod2`,
  `ColorAlgebra.CommutationFactor.parityFinInt`,
  `ColorAlgebra.CommutationFactor.koszulFinZMod2`,
  `ColorAlgebra.CommutationFactor.parityIntProd`,
  `ColorAlgebra.CommutationFactor.skewExp`, `ColorAlgebra.CommutationFactor.skewExpIntProd`,
  `ColorAlgebra.CommutationFactor.heisenbergZMod`,
  `ColorAlgebra.CommutationFactor.symplecticZMod2`: canonical families.
- `ColorAlgebra.CommutationFactor.isSymmetric_of_isAddCyclic`,
  `ColorAlgebra.CommutationFactor.isSymmetric_of_units_sq_eq_one`,
  `ColorAlgebra.CommutationFactor.not_isSymmetric_skewExpIntProd`,
  `ColorAlgebra.CommutationFactor.not_isSymmetric_heisenbergZMod`,
  `ColorAlgebra.CommutationFactor.exists_not_isSymmetric_of_surj_intProd`,
  `ColorAlgebra.CommutationFactor.exists_not_isSymmetric_of_surj_zmodProd`: symmetry
  obstructions and non-symmetric witnesses.

## References

* Othmen Ncib, Sergei Silvestrov, *Kupershmidt operators on $3$-BiHom-Poisson color algebras and
  $3$-BiHom-pre-Poisson color algebras structures*, arXiv:2411.01413 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ColorAlgebra

open PaperLib

/-! ### 1. Multiplicative bicharacters -/

/-- A multiplicative bicharacter on an additive abelian group `Γ` with values in the unit group
`Rˣ` of a commutative semiring `R`. -/
structure Bicharacter (Γ R : Type*) [AddCommGroup Γ] [CommSemiring R] where
  /-- The underlying pairing `Γ → Γ → Rˣ`. -/
  toFun : Γ → Γ → Rˣ
  /-- Multiplicativity in the first grading argument. -/
  map_add_left' : ∀ a b c : Γ, toFun (a + b) c = toFun a c * toFun b c
  /-- Multiplicativity in the second grading argument. -/
  map_add_right' : ∀ a b c : Γ, toFun a (b + c) = toFun a b * toFun a c

namespace Bicharacter

section Basic

variable {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R]

/-- Coercion of a bicharacter to a binary function `Γ → Γ → Rˣ`. -/
instance : CoeFun (Bicharacter Γ R) (fun _ ↦ Γ → Γ → Rˣ) where
  coe := toFun

/-- Evaluating a bundled bicharacter constructed with `Bicharacter.mk` recovers the underlying
function. -/
@[simp]
theorem coe_mk (f : Γ → Γ → Rˣ) (hleft : ∀ a b c, f (a + b) c = f a c * f b c)
    (hright : ∀ a b c, f a (b + c) = f a b * f a c) :
    ⇑(mk f hleft hright) = f := rfl

/-- Two bicharacters are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {β₁ β₂ : Bicharacter Γ R} (h : ∀ a b, β₁ a b = β₂ a b) : β₁ = β₂ := by
  cases β₁; cases β₂; congr; funext a b; exact h a b

variable (β : Bicharacter Γ R)

/-- Multiplicativity of a bicharacter in its first argument. -/
@[simp, grind =]
theorem map_add_left (a b c : Γ) : β (a + b) c = β a c * β b c :=
  β.map_add_left' a b c

/-- Multiplicativity of a bicharacter in its second argument. -/
@[simp, grind =]
theorem map_add_right (a b c : Γ) : β a (b + c) = β a b * β a c :=
  β.map_add_right' a b c

/-- Evaluating a bicharacter at `0` in the first argument yields `1`. -/
@[simp, grind =]
theorem map_zero_left (b : Γ) : β 0 b = 1 :=
  mul_right_cancel (by rw [← β.map_add_left 0 0 b, zero_add, one_mul])

/-- Evaluating a bicharacter at `0` in the second argument yields `1`. -/
@[simp, grind =]
theorem map_zero_right (a : Γ) : β a 0 = 1 :=
  mul_right_cancel (by rw [← β.map_add_right a 0 0, zero_add, one_mul])

/-- Negating the first argument of a bicharacter inverts the value. -/
@[simp, grind =]
theorem map_neg_left (a b : Γ) : β (-a) b = (β a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← β.map_add_left (-a) a b, neg_add_cancel, β.map_zero_left])

/-- Negating the second argument of a bicharacter inverts the value. -/
@[simp, grind =]
theorem map_neg_right (a b : Γ) : β a (-b) = (β a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← β.map_add_right a (-b) b, neg_add_cancel, β.map_zero_right])

/-- Integer scalar multiples in the first argument correspond to integer powers. -/
@[simp, grind =]
theorem map_zsmul_left (n : ℤ) (a b : Γ) : β (n • a) b = β a b ^ n := by
  let f : Γ →+ Additive Rˣ :=
    { toFun := fun x ↦ Additive.ofMul (β x b)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  exact congrArg Additive.toMul (map_zsmul f n a)

/-- Integer scalar multiples in the second argument correspond to integer powers. -/
@[simp, grind =]
theorem map_zsmul_right (a : Γ) (n : ℤ) (b : Γ) : β a (n • b) = β a b ^ n := by
  let f : Γ →+ Additive Rˣ :=
    { toFun := fun x ↦ Additive.ofMul (β a x)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  exact congrArg Additive.toMul (map_zsmul f n b)

/-- A bundled `Bicharacter` satisfies `IsMulBicharacter`. -/
theorem isMulBicharacter : IsMulBicharacter ⇑β where
  map_add_left := β.map_add_left
  map_add_right := β.map_add_right

/-- Scoped `IsMulBicharacter` instance for bundled `ColorAlgebra.Bicharacter` coercions. -/
scoped instance instIsMulBicharacter : IsMulBicharacter ⇑β :=
  β.isMulBicharacter

/-- Package any function satisfying `IsMulBicharacter` as a `ColorAlgebra.Bicharacter`. -/
def ofIsMulBicharacter (σ : Γ → Γ → Rˣ) [IsMulBicharacter σ] : Bicharacter Γ R where
  toFun := σ
  map_add_left' := IsMulBicharacter.map_add_left
  map_add_right' := IsMulBicharacter.map_add_right

/-- Evaluation of `ofIsMulBicharacter` recovers the underlying pairing. -/
@[simp]
theorem ofIsMulBicharacter_apply (σ : Γ → Γ → Rˣ) [IsMulBicharacter σ] (a b : Γ) :
    ofIsMulBicharacter σ a b = σ a b := rfl

variable (Γ R) in
/-- Equivalence between `ColorAlgebra.Bicharacter Γ R` and maps satisfying `IsMulBicharacter`. -/
def equivIsMulBicharacter : Bicharacter Γ R ≃ { σ : Γ → Γ → Rˣ // IsMulBicharacter σ } where
  toFun σ := ⟨⇑σ, σ.isMulBicharacter⟩
  invFun σ := @ofIsMulBicharacter Γ R _ _ σ.val σ.property
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := Subtype.ext rfl

end Basic

end Bicharacter

/-! ### 2. Commutation factors and core identities -/

/-- A Scheunert commutation factor (skew-symmetric bicharacter) on an additive abelian group `Γ`
with values in the unit group `Rˣ` of a commutative semiring `R`, defined by reciprocity and left
multiplicativity. -/
structure CommutationFactor (Γ R : Type*) [AddCommGroup Γ] [CommSemiring R] where
  /-- The underlying map `Γ → Γ → Rˣ`. -/
  toFun : Γ → Γ → Rˣ
  /-- Reciprocity: `ε a b * ε b a = 1`. -/
  mul_swap' : ∀ a b : Γ, toFun a b * toFun b a = 1
  /-- Multiplicativity in the first grading argument. -/
  map_add_left' : ∀ a b c : Γ, toFun (a + b) c = toFun a c * toFun b c

namespace CommutationFactor

section Basic

variable {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R]

/-- Coercion of a commutation factor to a binary function `Γ → Γ → Rˣ`. -/
instance : CoeFun (CommutationFactor Γ R) (fun _ ↦ Γ → Γ → Rˣ) where
  coe := toFun

/-- Evaluating a bundled commutation factor constructed with `CommutationFactor.mk` recovers the
underlying function. -/
@[simp]
theorem coe_mk (f : Γ → Γ → Rˣ) (hswap : ∀ a b, f a b * f b a = 1)
    (hleft : ∀ a b c, f (a + b) c = f a c * f b c) :
    ⇑(mk f hswap hleft) = f := rfl

/-- Two commutation factors are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {ε₁ ε₂ : CommutationFactor Γ R} (h : ∀ a b, ε₁ a b = ε₂ a b) : ε₁ = ε₂ := by
  cases ε₁; cases ε₂; congr; funext a b; exact h a b

/-- Construct a commutation factor from an `R`-valued map satisfying reciprocity and left
multiplicativity over a commutative semiring `R`. -/
def ofRingFun (f : Γ → Γ → R) (hswap : ∀ a b : Γ, f a b * f b a = 1)
    (hleft : ∀ a b c : Γ, f (a + b) c = f a c * f b c) : CommutationFactor Γ R where
  toFun a b := Units.mk (f a b) (f b a) (hswap a b) (hswap b a)
  mul_swap' a b := Units.ext (hswap a b)
  map_add_left' a b c := Units.ext (hleft a b c)

/-- Evaluating `ofRingFun f hswap hleft` in the ambient semiring `R` recovers `f`. -/
@[simp, grind =]
theorem coe_ofRingFun_apply (f : Γ → Γ → R) (hswap : ∀ a b : Γ, f a b * f b a = 1)
    (hleft : ∀ a b c : Γ, f (a + b) c = f a c * f b c) (a b : Γ) :
    (ofRingFun f hswap hleft a b : R) = f a b := rfl

/-- Converse construction: a unit-valued pairing satisfying reciprocity and right multiplicativity
is a commutation factor. -/
def ofRightMul (f : Γ → Γ → Rˣ) (hswap : ∀ a b : Γ, f a b * f b a = 1)
    (hright : ∀ a b c : Γ, f a (b + c) = f a b * f a c) : CommutationFactor Γ R where
  toFun := f
  mul_swap' := hswap
  map_add_left' a b c := by
    have hinv : ∀ u v : Γ, f u v = (f v u)⁻¹ := fun u v ↦
      eq_inv_of_mul_eq_one_left (hswap u v)
    rw [hinv (a + b) c, hright c a b, mul_inv, ← hinv a c, ← hinv b c]

/-- Evaluating `ofRightMul` recovers the underlying function. -/
@[simp, grind =]
theorem ofRightMul_apply (f : Γ → Γ → Rˣ) (hswap : ∀ a b : Γ, f a b * f b a = 1)
    (hright : ∀ a b c : Γ, f a (b + c) = f a b * f a c) (a b : Γ) :
    ofRightMul f hswap hright a b = f a b := rfl

variable (ε : CommutationFactor Γ R)

/-- Skew-symmetry reciprocity of a commutation factor: `ε a b * ε b a = 1`. -/
@[simp, grind =]
theorem mul_swap (a b : Γ) : ε a b * ε b a = 1 :=
  ε.mul_swap' a b

/-- Multiplicativity of a commutation factor in its first argument. -/
@[simp, grind =]
theorem map_add_left (a b c : Γ) : ε (a + b) c = ε a c * ε b c :=
  ε.map_add_left' a b c

/-- The inverse of `ε a b` equals `ε b a`. -/
@[simp, grind =]
theorem inv_eq_swap (a b : Γ) : (ε a b)⁻¹ = ε b a :=
  inv_eq_of_mul_eq_one_right (ε.mul_swap a b)

/-- Multiplicativity of a commutation factor in its second argument, derived from reciprocity and
left multiplicativity. -/
@[simp, grind =]
theorem map_add_right (a b c : Γ) : ε a (b + c) = ε a b * ε a c := by
  calc
    ε a (b + c) = (ε (b + c) a)⁻¹ := (ε.inv_eq_swap (b + c) a).symm
    _ = (ε b a * ε c a)⁻¹ := by rw [ε.map_add_left]
    _ = (ε c a)⁻¹ * (ε b a)⁻¹ := mul_inv_rev (ε b a) (ε c a)
    _ = ε a b * ε a c := by rw [ε.inv_eq_swap c a, ε.inv_eq_swap b a, mul_comm]

/-- View a commutation factor as a multiplicative `Bicharacter`. -/
def toBicharacter : Bicharacter Γ R where
  toFun := ⇑ε
  map_add_left' := ε.map_add_left
  map_add_right' := ε.map_add_right

/-- Evaluating `ε.toBicharacter` recovers `ε`. -/
@[simp]
theorem toBicharacter_apply (a b : Γ) : ε.toBicharacter a b = ε a b := rfl

/-- A commutation factor satisfies `IsSkewInvolutiveBicharacter`. -/
theorem isSkewInvolutiveBicharacter : IsSkewInvolutiveBicharacter ⇑ε where
  map_add_left := ε.map_add_left
  map_add_right := ε.map_add_right
  mul_swap := ε.mul_swap

/-- Scoped `IsSkewInvolutiveBicharacter` instance for `ColorAlgebra.CommutationFactor`. -/
scoped instance instIsSkewInvolutiveBicharacter : IsSkewInvolutiveBicharacter ⇑ε :=
  ε.isSkewInvolutiveBicharacter

/-- Package any function satisfying `IsSkewInvolutiveBicharacter` as a `CommutationFactor`. -/
def ofIsSkewInvolutiveBicharacter (σ : Γ → Γ → Rˣ) [IsSkewInvolutiveBicharacter σ] :
    CommutationFactor Γ R where
  toFun := σ
  mul_swap' := IsSkewInvolutiveBicharacter.mul_swap
  map_add_left' := IsMulBicharacter.map_add_left

/-- Evaluation of `ofIsSkewInvolutiveBicharacter` recovers the underlying function. -/
@[simp]
theorem ofIsSkewInvolutiveBicharacter_apply (σ : Γ → Γ → Rˣ) [IsSkewInvolutiveBicharacter σ]
    (a b : Γ) :
    ofIsSkewInvolutiveBicharacter σ a b = σ a b := rfl

variable (Γ R) in
/-- Equivalence between `CommutationFactor Γ R` and maps satisfying
`IsSkewInvolutiveBicharacter`. -/
def equivIsSkewInvolutiveBicharacter :
    CommutationFactor Γ R ≃ { σ : Γ → Γ → Rˣ // IsSkewInvolutiveBicharacter σ } where
  toFun σ := ⟨⇑σ, σ.isSkewInvolutiveBicharacter⟩
  invFun σ := @ofIsSkewInvolutiveBicharacter Γ R _ _ σ.val σ.property
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluating a commutation factor at `0` in the first argument yields `1`. -/
@[simp, grind =]
theorem map_zero_left (a : Γ) : ε 0 a = 1 :=
  ε.toBicharacter.map_zero_left a

/-- Evaluating a commutation factor at `0` in the second argument yields `1`. -/
@[simp, grind =]
theorem map_zero_right (a : Γ) : ε a 0 = 1 :=
  ε.toBicharacter.map_zero_right a

/-- Negating the first argument inverts the value of a commutation factor. -/
theorem map_neg_left_eq_inv (a b : Γ) : ε (-a) b = (ε a b)⁻¹ :=
  ε.toBicharacter.map_neg_left a b

/-- Negating the first argument swaps the arguments of a commutation factor. -/
@[simp, grind =]
theorem map_neg_left (a b : Γ) : ε (-a) b = ε b a := by
  rw [ε.map_neg_left_eq_inv, ε.inv_eq_swap]

/-- Negating the second argument inverts the value of a commutation factor. -/
theorem map_neg_right_eq_inv (a b : Γ) : ε a (-b) = (ε a b)⁻¹ :=
  ε.toBicharacter.map_neg_right a b

/-- Negating the second argument swaps the arguments of a commutation factor. -/
@[simp, grind =]
theorem map_neg_right (a b : Γ) : ε a (-b) = ε b a := by
  rw [ε.map_neg_right_eq_inv, ε.inv_eq_swap]

/-- Negating both arguments leaves a commutation factor unchanged. -/
@[grind =]
theorem map_neg_neg (a b : Γ) : ε (-a) (-b) = ε a b := by
  rw [ε.map_neg_left, ε.map_neg_left]

/-- Evaluation of a commutation factor at a difference in the first argument. -/
@[simp, grind =]
theorem map_sub_left (a b c : Γ) : ε (a - b) c = ε a c * ε c b := by
  rw [sub_eq_add_neg, ε.map_add_left, ε.map_neg_left]

/-- Evaluation of a commutation factor at a difference in the second argument. -/
@[simp, grind =]
theorem map_sub_right (a b c : Γ) : ε a (b - c) = ε a b * ε c a := by
  rw [sub_eq_add_neg, ε.map_add_right, ε.map_neg_right]

/-- Integer scalar multiples in the first argument correspond to integer powers. -/
@[simp, grind =]
theorem map_zsmul_left (n : ℤ) (a b : Γ) : ε (n • a) b = ε a b ^ n :=
  ε.toBicharacter.map_zsmul_left n a b

/-- Integer scalar multiples in the second argument correspond to integer powers. -/
@[simp, grind =]
theorem map_zsmul_right (a : Γ) (n : ℤ) (b : Γ) : ε a (n • b) = ε a b ^ n :=
  ε.toBicharacter.map_zsmul_right a n b

/-- Finite sums in the first argument expand into finite products. -/
theorem map_finset_sum_left {ι : Type*} (s : Finset ι) (a : ι → Γ) (b : Γ) :
    ε (∑ i ∈ s, a i) b = ∏ i ∈ s, ε (a i) b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ε.map_add_left, ih]

/-- Finite sums in the second argument expand into finite products. -/
theorem map_finset_sum_right {κ : Type*} (a : Γ) (t : Finset κ) (b : κ → Γ) :
    ε a (∑ j ∈ t, b j) = ∏ j ∈ t, ε a (b j) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, ε.map_add_right, ih]

/-- Double finite sums expand bilinearly into double finite products. -/
theorem map_finset_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → Γ) (b : κ → Γ) :
    ε (∑ i ∈ s, a i) (∑ j ∈ t, b j) = ∏ i ∈ s, ∏ j ∈ t, ε (a i) (b j) := by
  rw [ε.map_finset_sum_left]
  exact Finset.prod_congr rfl fun i _ ↦ ε.map_finset_sum_right (a i) t b

/-- Acting successively by `ε b a` and `ε a b` on an `R`-module element recovers the element. -/
@[simp, grind =]
theorem smul_swap_smul {M : Type*} [AddCommMonoid M] [Module R M] (a b : Γ) (x : M) :
    ε a b • (ε b a • x) = x := by
  rw [smul_smul, ε.mul_swap, one_smul]

/-- Moving a commutation factor across an equality in an `R`-module swaps its grading arguments. -/
@[simp]
theorem smul_eq_iff_eq_swap_smul {M : Type*} [AddCommMonoid M] [Module R M]
    (a b : Γ) (x y : M) :
    ε a b • x = y ↔ x = ε b a • y := by
  constructor
  · rintro rfl; rw [ε.smul_swap_smul]
  · rintro rfl; rw [ε.smul_swap_smul]

/-- Skew-symmetry of a commutation factor coerced into the ambient semiring `R`. -/
@[simp, grind =]
theorem coe_mul_swap (a b : Γ) : (ε a b : R) * (ε b a : R) = 1 := by
  rw [← Units.val_mul, ε.mul_swap, Units.val_one]

/-- Every diagonal value `ε a a` squares to `1`. -/
@[simp, grind =]
theorem sq_diag (a : Γ) : ε a a ^ 2 = 1 := by
  rw [sq, ε.mul_swap]

/-- The opposite commutation factor `εᵒᵖ(a, b) = ε(b, a)`. -/
def op : CommutationFactor Γ R where
  toFun a b := ε b a
  mul_swap' a b := ε.mul_swap b a
  map_add_left' a b c := ε.map_add_right c a b

/-- Evaluation of `ε.op` at `(a, b)` swaps the arguments. -/
@[simp, grind =]
theorem op_apply (a b : Γ) : ε.op a b = ε b a := rfl

/-- Taking the opposite commutation factor twice recovers `ε`. -/
@[simp]
theorem op_op : ε.op.op = ε := rfl

/-- The diagonal parity map `χ_ε(a) = ε(a, a)`. -/
def diagParity (a : Γ) : Rˣ := ε a a

/-- Definitional unfolding of `diagParity`. -/
theorem diagParity_def (a : Γ) : ε.diagParity a = ε a a := rfl

/-- Diagonal parity is multiplicative with respect to addition in `Γ`. -/
@[grind =]
theorem diagParity_add (a b : Γ) : ε (a + b) (a + b) = ε a a * ε b b := by
  rw [ε.map_add_left, ε.map_add_right, ε.map_add_right]
  calc
    (ε a a * ε a b) * (ε b a * ε b b)
        = ε a a * (ε a b * ε b a) * ε b b := by simp only [mul_assoc]
    _ = ε a a * ε b b := by rw [ε.mul_swap, mul_one]

/-- Diagonal parity is invariant under negation in `Γ`. -/
theorem diagParity_neg (a : Γ) : ε (-a) (-a) = ε a a :=
  ε.map_neg_neg a a

/-- The diagonal parity homomorphism `χ_ε : Multiplicative Γ →* rootsOfUnity 2 R`. -/
def diagParityHom : Multiplicative Γ →* rootsOfUnity 2 R where
  toFun a := ⟨ε (Multiplicative.toAdd a) (Multiplicative.toAdd a), ε.sq_diag _⟩
  map_one' := Subtype.ext (ε.map_zero_left 0)
  map_mul' a b := Subtype.ext (ε.diagParity_add (Multiplicative.toAdd a) (Multiplicative.toAdd b))

/-- Evaluating `diagParityHom` on `Multiplicative.ofAdd a` yields `ε a a`. -/
@[simp]
theorem coe_diagParityHom (a : Γ) :
    ((ε.diagParityHom (Multiplicative.ofAdd a) : rootsOfUnity 2 R) : Rˣ) = ε a a := rfl

/-- The even subgroup `Γ₀(ε) = {a ∈ Γ | ε(a, a) = 1}`. -/
def evenSubgroup : AddSubgroup Γ where
  carrier := {a | ε a a = 1}
  zero_mem' := ε.map_zero_left 0
  add_mem' {a b} ha hb := by
    change ε (a + b) (a + b) = 1
    rw [ε.diagParity_add, ha, hb, mul_one]
  neg_mem' {a} ha := by
    change ε (-a) (-a) = 1
    rw [ε.diagParity_neg]
    exact ha

/-- Membership in `ε.evenSubgroup` is `ε a a = 1`. -/
@[simp, grind =]
theorem mem_evenSubgroup_iff (a : Γ) : a ∈ ε.evenSubgroup ↔ ε a a = 1 := Iff.rfl

/-- An element `a : Multiplicative Γ` lies in the kernel of `diagParityHom` iff `toAdd a` lies
in `evenSubgroup`. -/
theorem mem_ker_diagParityHom_iff (a : Multiplicative Γ) :
    a ∈ ε.diagParityHom.ker ↔ Multiplicative.toAdd a ∈ ε.evenSubgroup := by
  simp [diagParityHom, Subtype.ext_iff]

/-- A commutation factor is alternating if `ε a a = 1` for all `a : Γ`. -/
def IsAlternating : Prop :=
  ∀ a : Γ, ε a a = 1

/-- Definitional unfolding of `IsAlternating`. -/
theorem isAlternating_def : ε.IsAlternating = (∀ a : Γ, ε a a = 1) := rfl

/-- Characterization of `IsAlternating`. -/
@[simp, grind =]
theorem isAlternating_iff : ε.IsAlternating ↔ ∀ a : Γ, ε a a = 1 := Iff.rfl

/-- `ε` is alternating iff `evenSubgroup` is all of `Γ`. -/
theorem isAlternating_iff_evenSubgroup_eq_top :
    ε.IsAlternating ↔ ε.evenSubgroup = ⊤ :=
  ⟨fun h ↦ eq_top_iff.mpr fun a _ ↦ h a,
    fun h a ↦ (mem_evenSubgroup_iff ε a).mp (h.symm ▸ AddSubgroup.mem_top a)⟩

/-- A commutation factor is symmetric if `ε a b = ε b a` for all `a, b : Γ`. -/
def IsSymmetric : Prop :=
  ∀ a b : Γ, ε a b = ε b a

/-- Definitional unfolding of `IsSymmetric`. -/
theorem isSymmetric_def : ε.IsSymmetric = (∀ a b : Γ, ε a b = ε b a) := rfl

/-- Characterization of `IsSymmetric` as pointwise equality `ε a b = ε b a`. -/
@[simp, grind =]
theorem isSymmetric_iff : ε.IsSymmetric ↔ ∀ a b : Γ, ε a b = ε b a := Iff.rfl

/-- A commutation factor is symmetric iff it equals its opposite. -/
theorem isSymmetric_iff_op_eq : ε.IsSymmetric ↔ ε.op = ε :=
  ⟨fun h ↦ ext fun a b ↦ (h a b).symm,
    fun h a b ↦ (congrArg (fun ε' : CommutationFactor Γ R ↦ ε' a b) h).symm⟩

/-- A commutation factor is symmetric if and only if all of its values square to `1`. -/
theorem isSymmetric_iff_sq_eq_one : ε.IsSymmetric ↔ ∀ a b : Γ, ε a b ^ 2 = 1 := by
  constructor
  · intro h a b
    rw [sq]
    conv_lhs => rhs; rw [h a b]
    exact ε.mul_swap a b
  · intro h a b
    have hsq : ε a b * ε a b = 1 := by simpa [sq] using h a b
    exact (inv_eq_of_mul_eq_one_right hsq).symm.trans (ε.inv_eq_swap a b)

/-- A commutation factor is symmetric iff negating the left argument fixes every value. -/
theorem isSymmetric_iff_map_neg_left : ε.IsSymmetric ↔ ∀ a b : Γ, ε (-a) b = ε a b := by
  simp only [isSymmetric_iff, map_neg_left, eq_comm]

/-- A commutation factor is symmetric iff negating the right argument fixes every value. -/
theorem isSymmetric_iff_map_neg_right : ε.IsSymmetric ↔ ∀ a b : Γ, ε a (-b) = ε a b := by
  simp only [isSymmetric_iff, map_neg_right, eq_comm]

/-- Four-way equivalence for symmetry of a commutation factor. -/
theorem isSymmetric_tfae :
    List.TFAE
      [ ε.IsSymmetric,
        ∀ a b : Γ, ε a b ^ 2 = 1,
        ∀ a b : Γ, ε (-a) b = ε a b,
        ∀ a b : Γ, ε a (-b) = ε a b ] := by
  tfae_have 1 ↔ 2 := ε.isSymmetric_iff_sq_eq_one
  tfae_have 1 ↔ 3 := ε.isSymmetric_iff_map_neg_left
  tfae_have 1 ↔ 4 := ε.isSymmetric_iff_map_neg_right
  tfae_finish

/-- Pointwise abelian group structure on `CommutationFactor Γ R`, with inverse given by `op`. -/
instance instCommGroup : CommGroup (CommutationFactor Γ R) where
  mul ε₁ ε₂ :=
    { toFun := fun a b ↦ ε₁ a b * ε₂ a b
      mul_swap' := fun a b ↦ by
        rw [mul_mul_mul_comm, ε₁.mul_swap, ε₂.mul_swap, mul_one]
      map_add_left' := fun a b c ↦ by
        rw [ε₁.map_add_left, ε₂.map_add_left, mul_mul_mul_comm] }
  one :=
    { toFun := fun _ _ ↦ 1
      mul_swap' := fun _ _ ↦ mul_one 1
      map_add_left' := fun _ _ _ ↦ (mul_one 1).symm }
  inv := op
  mul_assoc ε₁ ε₂ ε₃ := ext fun _ _ ↦ _root_.mul_assoc _ _ _
  one_mul ε := ext fun _ _ ↦ _root_.one_mul _
  mul_one ε := ext fun _ _ ↦ _root_.mul_one _
  mul_comm ε₁ ε₂ := ext fun _ _ ↦ _root_.mul_comm _ _
  inv_mul_cancel ε := ext fun a b ↦ by
    change ε.op a b * ε a b = 1
    rw [op_apply, ε.mul_swap]

/-- Evaluation of the identity commutation factor `1`. -/
@[simp, grind =]
theorem one_apply (a b : Γ) : (1 : CommutationFactor Γ R) a b = 1 := rfl

/-- Evaluation of the product of two commutation factors. -/
@[simp, grind =]
theorem mul_apply (ε₁ ε₂ : CommutationFactor Γ R) (a b : Γ) :
    (ε₁ * ε₂) a b = ε₁ a b * ε₂ a b := rfl

/-- Evaluation of the group inverse of a commutation factor. -/
@[simp, grind =]
theorem inv_apply (a b : Γ) : ε⁻¹ a b = ε b a := rfl

/-- The group inverse of a commutation factor equals its opposite `ε.op`. -/
theorem inv_eq_op : ε⁻¹ = ε.op := rfl

/-- In `CommGroup (CommutationFactor Γ R)`, symmetric commutation factors are precisely the
`2`-torsion elements. -/
theorem isSymmetric_iff_sq_eq_one_group : ε.IsSymmetric ↔ ε ^ 2 = 1 := by
  rw [sq, ε.isSymmetric_iff_sq_eq_one, CommutationFactor.ext_iff]
  simp [sq]

end Basic

section ParityRing

variable {Γ R : Type*} [AddCommGroup Γ] [CommRing R] (ε : CommutationFactor Γ R)

/-- Over a commutative ring `R`, the odd subset `Γ₁(ε) = {a ∈ Γ | ε(a, a) = -1}`. -/
def oddSubset : Set Γ := {a | ε a a = -1}

/-- Membership in `ε.oddSubset` is `ε a a = -1`. -/
@[simp, grind =]
theorem mem_oddSubset_iff (a : Γ) : a ∈ ε.oddSubset ↔ ε a a = -1 := Iff.rfl

/-- Over an integral domain `R`, every diagonal value `ε a a` equals `1` or `-1`. -/
theorem diag_eq_one_or_neg_one [IsDomain R] (a : Γ) : ε a a = 1 ∨ ε a a = -1 := by
  have hsq : ε a a ^ 2 = 1 := ε.sq_diag a
  rw [sq, ← inv_eq_iff_mul_eq_one] at hsq
  exact Units.inv_eq_self_iff (ε a a) |>.mp hsq

/-- Over an integral domain `R`, `Γ` decomposes as the union of its even subgroup and odd subset.
-/
theorem evenSubgroup_union_oddSubset [IsDomain R] :
    (ε.evenSubgroup : Set Γ) ∪ ε.oddSubset = Set.univ := by
  ext a
  simp only [Set.mem_union, SetLike.mem_coe, mem_evenSubgroup_iff, mem_oddSubset_iff,
    Set.mem_univ, iff_true]
  exact ε.diag_eq_one_or_neg_one a

/-- Over an integral domain `R`, the even subgroup `Γ₀(ε)` has index at most `2` in `Γ`. -/
theorem evenSubgroup_index_le_two [IsDomain R] : ε.evenSubgroup.index ≤ 2 := by
  classical
  let f : Γ ⧸ ε.evenSubgroup → Bool :=
    Quotient.lift (fun a : Γ ↦ decide (ε a a = 1)) fun a b hab ↦ by
      have heq : ε (-a + b) (-a + b) = 1 := (QuotientAddGroup.leftRel_apply).mp hab
      rw [ε.diagParity_add, ε.diagParity_neg] at heq
      have hba : ε b b = ε a a := by
        calc
          ε b b = (ε a a * ε a a) * ε b b := by rw [← sq, ε.sq_diag, one_mul]
          _ = ε a a * (ε a a * ε b b) := by rw [mul_assoc]
          _ = ε a a := by rw [heq, mul_one]
      rw [hba]
  have hf : Function.Injective f := by
    rintro ⟨a⟩ ⟨b⟩ hab
    change decide (ε a a = 1) = decide (ε b b = 1) at hab
    have heq : ε a a = ε b b := by
      by_cases ha : ε a a = 1 <;> by_cases hb : ε b b = 1
      · rw [ha, hb]
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab
      · have ha' := (ε.diag_eq_one_or_neg_one a).resolve_left ha
        have hb' := (ε.diag_eq_one_or_neg_one b).resolve_left hb
        rw [ha', hb']
    apply QuotientAddGroup.eq.mpr
    rw [mem_evenSubgroup_iff, ε.diagParity_add, ε.diagParity_neg, ← heq, ← sq, ε.sq_diag]
  let _ : Fintype (Γ ⧸ ε.evenSubgroup) := Fintype.ofInjective f hf
  change Nat.card (Γ ⧸ ε.evenSubgroup) ≤ 2
  rw [Nat.card_eq_fintype_card, ← Fintype.card_bool]
  exact Fintype.card_le_of_injective f hf

end ParityRing

/-! ### 3. Functoriality, external products, and Scheunert factorization -/

section Functorial

variable {Γ Γ' Γ'' R S T : Type*}
  [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup Γ'']
  [CommSemiring R] [CommSemiring S] [CommSemiring T]

/-- Pullback of a commutation factor along an additive group homomorphism `φ : Γ' →+ Γ`. -/
def comapAddMonoidHom (φ : Γ' →+ Γ) (ε : CommutationFactor Γ R) : CommutationFactor Γ' R where
  toFun a b := ε (φ a) (φ b)
  mul_swap' a b := ε.mul_swap (φ a) (φ b)
  map_add_left' a b c := by rw [map_add, ε.map_add_left]

/-- Evaluation of `comapAddMonoidHom φ ε` at `(a, b)`. -/
@[simp, grind =]
theorem comapAddMonoidHom_apply (φ : Γ' →+ Γ) (ε : CommutationFactor Γ R) (a b : Γ') :
    ε.comapAddMonoidHom φ a b = ε (φ a) (φ b) := rfl

/-- Pulling back along `AddMonoidHom.id` leaves a commutation factor unchanged. -/
@[simp]
theorem comapAddMonoidHom_id (ε : CommutationFactor Γ R) :
    ε.comapAddMonoidHom (AddMonoidHom.id Γ) = ε := rfl

/-- Pullback is contravariantly functorial under composition of additive group homomorphisms. -/
theorem comapAddMonoidHom_comp (ψ : Γ →+ Γ'') (φ : Γ' →+ Γ) (ε : CommutationFactor Γ'' R) :
    ε.comapAddMonoidHom (ψ.comp φ) = (ε.comapAddMonoidHom ψ).comapAddMonoidHom φ := rfl

/-- Pullback preserves symmetry of commutation factors. -/
theorem IsSymmetric.comapAddMonoidHom {φ : Γ' →+ Γ} {ε : CommutationFactor Γ R}
    (h : ε.IsSymmetric) : (ε.comapAddMonoidHom φ).IsSymmetric :=
  fun a b ↦ h (φ a) (φ b)

/-- Pullback along a surjective additive group homomorphism preserves and reflects symmetry. -/
theorem isSymmetric_comapAddMonoidHom_iff_of_surjective {φ : Γ' →+ Γ}
    (hφ : Function.Surjective φ) (ε : CommutationFactor Γ R) :
    (ε.comapAddMonoidHom φ).IsSymmetric ↔ ε.IsSymmetric := by
  refine ⟨fun h a b ↦ ?_, IsSymmetric.comapAddMonoidHom⟩
  obtain ⟨a', rfl⟩ := hφ a
  obtain ⟨b', rfl⟩ := hφ b
  exact h a' b'

/-- Base change (pushforward) of a commutation factor along a unital semiring homomorphism
`f : R →+* S`. -/
def mapRingHom (f : R →+* S) (ε : CommutationFactor Γ R) : CommutationFactor Γ S where
  toFun a b := Units.map f.toMonoidHom (ε a b)
  mul_swap' a b := by rw [← map_mul, ε.mul_swap, map_one]
  map_add_left' a b c := by rw [ε.map_add_left, map_mul]

/-- Evaluation of `mapRingHom f ε` at `(a, b)`. -/
@[simp, grind =]
theorem mapRingHom_apply (f : R →+* S) (ε : CommutationFactor Γ R) (a b : Γ) :
    ε.mapRingHom f a b = Units.map f.toMonoidHom (ε a b) := rfl

/-- Base change along `RingHom.id` leaves a commutation factor unchanged. -/
@[simp]
theorem mapRingHom_id (ε : CommutationFactor Γ R) :
    ε.mapRingHom (RingHom.id R) = ε := by
  ext a b; rfl

/-- Base change is functorial under composition of unital semiring homomorphisms. -/
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) (ε : CommutationFactor Γ R) :
    ε.mapRingHom (g.comp f) = (ε.mapRingHom f).mapRingHom g := by
  ext a b; rfl

/-- Base change commutes with pullback along grading-group homomorphisms. -/
theorem mapRingHom_comapAddMonoidHom (f : R →+* S) (φ : Γ' →+ Γ) (ε : CommutationFactor Γ R) :
    (ε.comapAddMonoidHom φ).mapRingHom f = (ε.mapRingHom f).comapAddMonoidHom φ := rfl

/-- Base change preserves symmetry of commutation factors. -/
theorem IsSymmetric.mapRingHom {f : R →+* S} {ε : CommutationFactor Γ R}
    (h : ε.IsSymmetric) : (ε.mapRingHom f).IsSymmetric :=
  fun a b ↦ congrArg (Units.map f.toMonoidHom) (h a b)

/-- Base change along an injective semiring homomorphism preserves and reflects symmetry. -/
theorem isSymmetric_mapRingHom_iff_of_injective {f : R →+* S}
    (hf : Function.Injective f) (ε : CommutationFactor Γ R) :
    (ε.mapRingHom f).IsSymmetric ↔ ε.IsSymmetric := by
  refine ⟨fun h a b ↦ Units.ext (hf ?_), IsSymmetric.mapRingHom⟩
  exact congrArg Units.val (h a b)

/-- External product `ε₁ ⊠ ε₂` on `Γ × Γ'` of commutation factors on `Γ` and `Γ'` over `R`. -/
def extProd (ε₁ : CommutationFactor Γ R) (ε₂ : CommutationFactor Γ' R) :
    CommutationFactor (Γ × Γ') R :=
  ε₁.comapAddMonoidHom (AddMonoidHom.fst Γ Γ') *
    ε₂.comapAddMonoidHom (AddMonoidHom.snd Γ Γ')

/-- Evaluation of `extProd ε₁ ε₂` at `((a₁, a₂), (b₁, b₂))`. -/
@[simp, grind =]
theorem extProd_apply (ε₁ : CommutationFactor Γ R) (ε₂ : CommutationFactor Γ' R)
    (a b : Γ × Γ') :
    ε₁.extProd ε₂ a b = ε₁ a.1 b.1 * ε₂ a.2 b.2 := rfl

/-- An external product `ε₁.extProd ε₂` is symmetric iff both factors are symmetric. -/
theorem isSymmetric_extProd_iff (ε₁ : CommutationFactor Γ R) (ε₂ : CommutationFactor Γ' R) :
    (ε₁.extProd ε₂).IsSymmetric ↔ ε₁.IsSymmetric ∧ ε₂.IsSymmetric := by
  constructor
  · intro h
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have h1 := h (a, 0) (b, 0)
      simpa using h1
    · have h2 := h (0, a) (0, b)
      simpa using h2
  · rintro ⟨h₁, h₂⟩ ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [extProd_apply, h₁ a₁ b₁, h₂ a₂ b₂]

/-- Scheunert's antisymmetrization construction: any multiplicative bicharacter
`β : Bicharacter Γ R` determines a commutation factor `a, b ↦ β a b * (β b a)⁻¹`. -/
def ofBicharacter (β : Bicharacter Γ R) : CommutationFactor Γ R where
  toFun a b := β a b * (β b a)⁻¹
  mul_swap' a b := by
    calc
      (β a b * (β b a)⁻¹) * (β b a * (β a b)⁻¹)
          = β a b * ((β b a)⁻¹ * β b a) * (β a b)⁻¹ := by simp only [mul_assoc]
      _ = 1 := by simp
  map_add_left' a b c := by
    rw [β.map_add_left, β.map_add_right, mul_inv]
    ac_rfl

/-- Evaluation of `ofBicharacter β` at `(a, b)`. -/
@[simp, grind =]
theorem ofBicharacter_apply (β : Bicharacter Γ R) (a b : Γ) :
    ofBicharacter β a b = β a b * (β b a)⁻¹ := rfl

/-- Scheunert's antisymmetrization `ofBicharacter β` is always alternating. -/
theorem isAlternating_ofBicharacter (β : Bicharacter Γ R) :
    (ofBicharacter β).IsAlternating := fun a ↦ by
  simp [ofBicharacter_apply]

/-- `ofBicharacter β` is symmetric iff `β a b ^ 2 = β b a ^ 2` for all `a, b : Γ`. -/
theorem isSymmetric_ofBicharacter_iff (β : Bicharacter Γ R) :
    (ofBicharacter β).IsSymmetric ↔ ∀ a b : Γ, β a b ^ 2 = β b a ^ 2 := by
  constructor
  · intro h a b
    have hab := h a b
    rw [ofBicharacter_apply, ofBicharacter_apply] at hab
    calc
      β a b ^ 2 = β a b * β a b := sq _
      _ = (β a b * (β b a)⁻¹) * (β b a * β a b) := by
          rw [mul_assoc, inv_mul_cancel_left]
      _ = (β b a * (β a b)⁻¹) * (β b a * β a b) := by rw [hab]
      _ = β b a ^ 2 := by
          rw [mul_assoc, mul_comm (β b a) (β a b), ← mul_assoc (β a b)⁻¹, inv_mul_cancel,
            one_mul, sq]
  · intro h a b
    rw [ofBicharacter_apply, ofBicharacter_apply]
    have h2 := h a b
    rw [sq, sq] at h2
    calc
      β a b * (β b a)⁻¹ = (β a b * β a b) * (β a b)⁻¹ * (β b a)⁻¹ := by simp
      _ = (β b a * β b a) * (β a b)⁻¹ * (β b a)⁻¹ := by rw [h2]
      _ = β b a * (β a b)⁻¹ := by simp [mul_assoc, mul_left_comm]

/-- The symmetric diagonal factor `ε₀` in Scheunert's factorization of a commutation factor on the
free abelian group `ι →₀ ℤ`. -/
noncomputable def scheunertSymmFactor {ι : Type*} (ε : CommutationFactor (ι →₀ ℤ) R) :
    CommutationFactor (ι →₀ ℤ) R where
  toFun a b := a.prod fun i m ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (m * b i)
  mul_swap' a b := by
    have hinv : ∀ i (k : ℤ),
        (ε (Finsupp.single i 1) (Finsupp.single i 1) ^ k) ^ 2 = 1 := fun i k ↦ by
      have hz2 : ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (2 : ℤ) = 1 := by
        change ε (Finsupp.single i 1) (Finsupp.single i 1) ^ ((2 : ℕ) : ℤ) = 1
        rw [zpow_natCast, ε.sq_diag]
      rw [sq, ← zpow_add, ← two_mul, zpow_mul, hz2, one_zpow]
    classical
    have hprod_comm :
        (a.prod fun i m ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (m * b i)) *
          (b.prod fun i n ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (n * a i)) =
        ∏ i ∈ a.support ∪ b.support,
          (ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (a i * b i) *
            ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (b i * a i)) := by
      have ha_sub :
          (a.prod fun i m ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (m * b i)) =
          ∏ i ∈ a.support ∪ b.support,
            ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (a i * b i) := by
        rw [Finsupp.prod]
        exact Finset.prod_subset Finset.subset_union_left fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi]
      have hb_sub :
          (b.prod fun i n ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (n * a i)) =
          ∏ i ∈ a.support ∪ b.support,
            ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (b i * a i) := by
        rw [Finsupp.prod]
        exact Finset.prod_subset Finset.subset_union_right fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi]
      rw [ha_sub, hb_sub, Finset.prod_mul_distrib]
    rw [hprod_comm]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [mul_comm (b i) (a i), ← sq]
    exact hinv i (a i * b i)
  map_add_left' a b c := by
    classical
    rw [Finsupp.prod_add_index']
    · intro i; simp
    · intro i m n; rw [add_mul, zpow_add]

/-- The symmetric factor in Scheunert's factorization is symmetric. -/
theorem isSymmetric_scheunertSymmFactor {ι : Type*} (ε : CommutationFactor (ι →₀ ℤ) R) :
    ε.scheunertSymmFactor.IsSymmetric := by
  intro a b
  have hdef : ε.scheunertSymmFactor a b =
      a.prod fun i m ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (m * b i) := rfl
  have hsq : ε.scheunertSymmFactor a b ^ 2 = 1 := by
    have hz2 : ∀ i : ι, ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (2 : ℤ) = 1 := fun i ↦ by
      change ε (Finsupp.single i 1) (Finsupp.single i 1) ^ ((2 : ℕ) : ℤ) = 1
      rw [zpow_natCast, ε.sq_diag]
    rw [sq, hdef, Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← zpow_add, ← two_mul, zpow_mul, hz2 i, one_zpow]
  rw [sq] at hsq
  calc
    ε.scheunertSymmFactor a b = (ε.scheunertSymmFactor a b)⁻¹ :=
      (inv_eq_of_mul_eq_one_right hsq).symm
    _ = ε.scheunertSymmFactor b a := ε.scheunertSymmFactor.inv_eq_swap a b

/-- The upper-triangular bicharacter `β` in Scheunert's factorization on `(ι →₀ ℤ)` relative to a
linear order `<` on `ι`. -/
noncomputable def scheunertBicharacter {ι : Type*} [LinearOrder ι]
    (ε : CommutationFactor (ι →₀ ℤ) R) :
    Bicharacter (ι →₀ ℤ) R where
  toFun a b := a.prod fun i m ↦ b.prod fun j n ↦
    if i < j then ε (Finsupp.single i 1) (Finsupp.single j 1) ^ (m * n) else 1
  map_add_left' a₁ a₂ b := by
    classical
    rw [Finsupp.prod_add_index']
    · intro i
      exact Finset.prod_eq_one fun j _ ↦ by dsimp only; simp
    · intro i m₁ m₂
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [add_mul, zpow_add]
  map_add_right' a b₁ b₂ := by
    classical
    change (a.prod fun i m ↦ (b₁ + b₂).prod fun j n ↦
        if i < j then ε (Finsupp.single i 1) (Finsupp.single j 1) ^ (m * n) else 1) =
      (a.prod fun i m ↦ b₁.prod fun j n ↦
        if i < j then ε (Finsupp.single i 1) (Finsupp.single j 1) ^ (m * n) else 1) *
      (a.prod fun i m ↦ b₂.prod fun j n ↦
        if i < j then ε (Finsupp.single i 1) (Finsupp.single j 1) ^ (m * n) else 1)
    rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finsupp.prod_add_index']
    · intro j; split_ifs <;> simp
    · intro j n₁ n₂; split_ifs <;> simp [mul_add, zpow_add]

private lemma scheunertSymmFactor_single {ι : Type*} [DecidableEq ι]
    (ε : CommutationFactor (ι →₀ ℤ) R) (i j : ι) :
    ε.scheunertSymmFactor (Finsupp.single i 1) (Finsupp.single j 1) =
      if i = j then ε (Finsupp.single i 1) (Finsupp.single i 1) else 1 := by
  have hdef : ε.scheunertSymmFactor (Finsupp.single i 1) (Finsupp.single j 1) =
      (Finsupp.single i (1 : ℤ)).prod fun k m ↦
        ε (Finsupp.single k 1) (Finsupp.single k 1) ^ (m * Finsupp.single j 1 k) := rfl
  rw [hdef, Finsupp.prod_single_index (by simp)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma scheunertBicharacter_single {ι : Type*} [LinearOrder ι]
    (ε : CommutationFactor (ι →₀ ℤ) R) (i j : ι) :
    ε.scheunertBicharacter (Finsupp.single i 1) (Finsupp.single j 1) =
      if i < j then ε (Finsupp.single i 1) (Finsupp.single j 1) else 1 := by
  classical
  have hdef : ε.scheunertBicharacter (Finsupp.single i 1) (Finsupp.single j 1) =
      (Finsupp.single i (1 : ℤ)).prod fun a m ↦ (Finsupp.single j (1 : ℤ)).prod fun b n ↦
        if a < b then ε (Finsupp.single a 1) (Finsupp.single b 1) ^ (m * n) else 1 := rfl
  rw [hdef,
    Finsupp.prod_single_index (by
      rw [Finsupp.prod]
      exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> simp),
    Finsupp.prod_single_index (by split_ifs <;> simp)]
  split_ifs <;> simp

/-- Scheunert factorization on free abelian groups: relative to any linear order on `ι`, every
commutation factor on `ι →₀ ℤ` factors as the product of a symmetric commutation factor and the
antisymmetrization of an upper-triangular bicharacter. -/
theorem scheunert_factorization {ι : Type*} [LinearOrder ι]
    (ε : CommutationFactor (ι →₀ ℤ) R) :
    ε = ε.scheunertSymmFactor * ofBicharacter ε.scheunertBicharacter := by
  classical
  let ε' := ε.scheunertSymmFactor * ofBicharacter ε.scheunertBicharacter
  have hsingle : ∀ i j : ι, ε (Finsupp.single i 1) (Finsupp.single j 1) =
      ε' (Finsupp.single i 1) (Finsupp.single j 1) := by
    intro i j
    simp only [ε', mul_apply, ofBicharacter_apply, scheunertSymmFactor_single,
      scheunertBicharacter_single]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
      simp [hij, ne_of_lt hij, hnot]
    · simp
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hji)
      simp [hji, ne_of_gt hji, hnot]
  apply CommutationFactor.ext
  intro a b
  have ha : a = ∑ i ∈ a.support, a i • Finsupp.single i (1 : ℤ) := by
    have h := Finsupp.sum_single a
    simpa only [Finsupp.sum, smul_eq_mul, mul_one, Finsupp.smul_single] using h.symm
  have hb : b = ∑ j ∈ b.support, b j • Finsupp.single j (1 : ℤ) := by
    have h := Finsupp.sum_single b
    simpa only [Finsupp.sum, smul_eq_mul, mul_one, Finsupp.smul_single] using h.symm
  conv_lhs => rw [ha, hb]
  conv_rhs => rw [ha, hb]
  rw [ε.map_finset_sum_sum, ε'.map_finset_sum_sum]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ε.map_zsmul_left, ε.map_zsmul_right, ε'.map_zsmul_left, ε'.map_zsmul_right, hsingle i j]

/-- Every alternating commutation factor on a free abelian group `ι →₀ ℤ` is the
antisymmetrization `ofBicharacter β` of a bicharacter `β`. -/
theorem exists_bicharacter_of_isAlternating {ι : Type*} [LinearOrder ι]
    {ε : CommutationFactor (ι →₀ ℤ) R} (halt : ε.IsAlternating) :
    ∃ β : Bicharacter (ι →₀ ℤ) R, ε = ofBicharacter β := by
  refine ⟨ε.scheunertBicharacter, ?_⟩
  have hsymm : ε.scheunertSymmFactor = 1 := by
    apply CommutationFactor.ext
    intro a b
    have hdef : ε.scheunertSymmFactor a b =
        a.prod fun i m ↦ ε (Finsupp.single i 1) (Finsupp.single i 1) ^ (m * b i) := rfl
    rw [hdef, Finsupp.prod]
    exact Finset.prod_eq_one fun i _ ↦ by rw [halt (Finsupp.single i 1), one_zpow]
  conv_lhs => rw [ε.scheunert_factorization, hsymm, _root_.one_mul]

end Functorial

/-! ### 4. Canonical examples and symmetry obstructions -/

section Examples

/-- The trivial commutation factor sending every pair of degrees to `1` over any commutative
semiring `R`. -/
def trivial (Γ R : Type*) [AddCommGroup Γ] [CommSemiring R] : CommutationFactor Γ R := 1

/-- Evaluation of the trivial commutation factor yields `1`. -/
@[simp, grind =]
theorem trivial_apply {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R] (a b : Γ) :
    trivial Γ R a b = 1 := rfl

/-- The trivial commutation factor is symmetric. -/
theorem isSymmetric_trivial (Γ R : Type*) [AddCommGroup Γ] [CommSemiring R] :
    (trivial Γ R).IsSymmetric :=
  fun _ _ ↦ rfl

/-- The trivial commutation factor is alternating. -/
theorem isAlternating_trivial (Γ R : Type*) [AddCommGroup Γ] [CommSemiring R] :
    (trivial Γ R).IsAlternating :=
  fun _ ↦ rfl

private lemma unitsMap_intCast_neg_one (R : Type*) [CommRing R] :
    Units.map (Int.castRingHom R).toMonoidHom (-1 : ℤˣ) = (-1 : Rˣ) := by
  apply Units.ext
  simp

/-- The Koszul commutation factor on `ZMod 2` over a commutative ring `R`, given by
`a, b ↦ (-1) ^ (a * b).val`. -/
def koszulZMod2 (R : Type*) [CommRing R] : CommutationFactor (ZMod 2) R where
  toFun a b := Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ (a * b))
  mul_swap' a b := by rw [← map_mul, mul_comm b a, Int.units_mul_self, map_one]
  map_add_left' a b c := by rw [add_mul, uzpow_add, map_mul]

/-- Evaluation of `koszulZMod2 R` at `(a, b)`. -/
@[simp, grind =]
theorem koszulZMod2_apply {R : Type*} [CommRing R] (a b : ZMod 2) :
    koszulZMod2 R a b = (-1 : Rˣ) ^ (a * b).val := by
  have h : ((-1 : ℤˣ) ^ (a * b)) = (-1 : ℤˣ) ^ (a * b).val := by
    rw [← uzpow_natCast (R := ZMod 2), ZMod.natCast_zmod_val]
  change Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ (a * b)) = _
  rw [h, map_pow, unitsMap_intCast_neg_one]

/-- The Koszul commutation factor on `ZMod 2` is symmetric. -/
theorem isSymmetric_koszulZMod2 (R : Type*) [CommRing R] :
    (koszulZMod2 R).IsSymmetric := fun a b ↦ by
  rw [koszulZMod2_apply, koszulZMod2_apply, mul_comm]

/-- Parity pullback commutation factor `a, b ↦ (-1) ^ (p a * p b).val` determined by any
homomorphism `p : Γ →+ ZMod 2`. -/
def ofParityHom {Γ : Type*} [AddCommGroup Γ] (R : Type*) [CommRing R] (p : Γ →+ ZMod 2) :
    CommutationFactor Γ R :=
  (koszulZMod2 R).comapAddMonoidHom p

/-- Evaluation of `ofParityHom R p` at `(a, b)`. -/
@[simp, grind =]
theorem ofParityHom_apply {Γ : Type*} [AddCommGroup Γ] {R : Type*} [CommRing R]
    (p : Γ →+ ZMod 2) (a b : Γ) :
    ofParityHom R p a b = (-1 : Rˣ) ^ (p a * p b).val :=
  koszulZMod2_apply (p a) (p b)

/-- Every parity pullback commutation factor is symmetric. -/
theorem isSymmetric_ofParityHom {Γ : Type*} [AddCommGroup Γ] (R : Type*) [CommRing R]
    (p : Γ →+ ZMod 2) :
    (ofParityHom R p).IsSymmetric :=
  (isSymmetric_koszulZMod2 R).comapAddMonoidHom

/-- The integer parity commutation factor on `ℤ` over a commutative ring `R`, given by
`a, b ↦ (-1) ^ (a * b)`. -/
def parityInt (R : Type*) [CommRing R] : CommutationFactor ℤ R :=
  ofParityHom R (Int.castAddHom (ZMod 2))

/-- Evaluation of `parityInt R` at `(a, b)`. -/
@[simp, grind =]
theorem parityInt_apply {R : Type*} [CommRing R] (a b : ℤ) :
    parityInt R a b = (-1 : Rˣ) ^ (a * b) := by
  rw [parityInt, ofParityHom, comapAddMonoidHom_apply]
  change Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ ((a : ZMod 2) * (b : ZMod 2))) = _
  rw [← Int.cast_mul, uzpow_intCast, map_zpow, unitsMap_intCast_neg_one]

/-- The integer parity commutation factor on `ℤ` is symmetric. -/
theorem isSymmetric_parityInt (R : Type*) [CommRing R] :
    (parityInt R).IsSymmetric := fun a b ↦ by
  rw [parityInt_apply, parityInt_apply, mul_comm]

/-- Symmetric-bilinear sign commutation factor `a, b ↦ (-1) ^ B a b` from an integer-valued
symmetric bi-additive pairing `B : Γ →+ Γ →+ ℤ`. -/
def ofSymmBilinearInt {Γ : Type*} [AddCommGroup Γ] (R : Type*) [CommRing R]
    (B : Γ →+ Γ →+ ℤ) (hB : ∀ a b : Γ, B a b = B b a) : CommutationFactor Γ R where
  toFun a b := (-1 : Rˣ) ^ B a b
  mul_swap' a b := by
    rw [← zpow_add, hB b a, ← two_mul, zpow_mul]
    have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsq, one_zpow]
  map_add_left' a b c := by
    rw [B.map_add a b, AddMonoidHom.add_apply, zpow_add]

/-- Evaluation of `ofSymmBilinearInt R B hB` at `(a, b)`. -/
@[simp, grind =]
theorem ofSymmBilinearInt_apply {Γ : Type*} [AddCommGroup Γ] {R : Type*} [CommRing R]
    (B : Γ →+ Γ →+ ℤ) (hB : ∀ a b : Γ, B a b = B b a) (a b : Γ) :
    ofSymmBilinearInt R B hB a b = (-1 : Rˣ) ^ B a b := rfl

/-- Every symmetric-bilinear integer sign commutation factor is symmetric. -/
theorem isSymmetric_ofSymmBilinearInt {Γ : Type*} [AddCommGroup Γ] (R : Type*) [CommRing R]
    (B : Γ →+ Γ →+ ℤ) (hB : ∀ a b : Γ, B a b = B b a) :
    (ofSymmBilinearInt R B hB).IsSymmetric := fun a b ↦ by
  rw [ofSymmBilinearInt_apply, ofSymmBilinearInt_apply, hB a b]

/-- Symmetric-bilinear sign commutation factor `a, b ↦ (-1) ^ (B a b).val` from a
`ZMod 2`-valued symmetric bi-additive pairing `B : Γ →+ Γ →+ ZMod 2`. -/
def ofSymmBilinearZMod2 {Γ : Type*} [AddCommGroup Γ] (R : Type*) [CommRing R]
    (B : Γ →+ Γ →+ ZMod 2) (hB : ∀ a b : Γ, B a b = B b a) : CommutationFactor Γ R where
  toFun a b := Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ B a b)
  mul_swap' a b := by rw [← map_mul, hB b a, Int.units_mul_self, map_one]
  map_add_left' a b c := by
    rw [B.map_add a b, AddMonoidHom.add_apply, uzpow_add, map_mul]

/-- Evaluation of `ofSymmBilinearZMod2 R B hB` at `(a, b)`. -/
@[simp, grind =]
theorem ofSymmBilinearZMod2_apply {Γ : Type*} [AddCommGroup Γ] {R : Type*} [CommRing R]
    (B : Γ →+ Γ →+ ZMod 2) (hB : ∀ a b : Γ, B a b = B b a) (a b : Γ) :
    ofSymmBilinearZMod2 R B hB a b = (-1 : Rˣ) ^ (B a b).val := by
  have h : ((-1 : ℤˣ) ^ B a b) = (-1 : ℤˣ) ^ (B a b).val := by
    rw [← uzpow_natCast (R := ZMod 2), ZMod.natCast_zmod_val]
  change Units.map (Int.castRingHom R).toMonoidHom ((-1 : ℤˣ) ^ B a b) = _
  rw [h, map_pow, unitsMap_intCast_neg_one]

/-- Every `ZMod 2`-bilinear sign commutation factor is symmetric. -/
theorem isSymmetric_ofSymmBilinearZMod2 {Γ : Type*} [AddCommGroup Γ] (R : Type*) [CommRing R]
    (B : Γ →+ Γ →+ ZMod 2) (hB : ∀ a b : Γ, B a b = B b a) :
    (ofSymmBilinearZMod2 R B hB).IsSymmetric := fun a b ↦ by
  rw [ofSymmBilinearZMod2_apply, ofSymmBilinearZMod2_apply, hB a b]

/-- The dot-product parity commutation factor on `Fin n → ℤ`, given by
`a, b ↦ (-1) ^ (∑ i, a i * b i)`. -/
def parityFinInt (n : ℕ) (R : Type*) [CommRing R] : CommutationFactor (Fin n → ℤ) R :=
  ofSymmBilinearInt R
    { toFun := fun a ↦
        { toFun := fun b ↦ ∑ i : Fin n, a i * b i
          map_zero' := by simp
          map_add' := fun b c ↦ by simp [mul_add, Finset.sum_add_distrib] }
      map_zero' := by ext b; simp
      map_add' := fun a b ↦ by ext c; simp [add_mul, Finset.sum_add_distrib] }
    fun a b ↦ by
      change ∑ i : Fin n, a i * b i = ∑ i : Fin n, b i * a i
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) (b i)

/-- Evaluation of `parityFinInt n R` at `(a, b)`. -/
@[simp, grind =]
theorem parityFinInt_apply {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n → ℤ) :
    parityFinInt n R a b = (-1 : Rˣ) ^ (∑ i : Fin n, a i * b i) := by
  rw [parityFinInt, ofSymmBilinearInt_apply]
  rfl

/-- The dot-product parity commutation factor on `Fin n → ℤ` is symmetric. -/
theorem isSymmetric_parityFinInt (n : ℕ) (R : Type*) [CommRing R] :
    (parityFinInt n R).IsSymmetric := fun a b ↦ by
  rw [parityFinInt_apply, parityFinInt_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (a i) (b i)

/-- The standard product Koszul commutation factor on `Fin n → ZMod 2` over a commutative ring `R`,
given by `a, b ↦ ∏ i, (-1) ^ (a i * b i).val`. -/
def koszulFinZMod2 (n : ℕ) (R : Type*) [CommRing R] :
    CommutationFactor (Fin n → ZMod 2) R where
  toFun a b := ∏ i : Fin n, koszulZMod2 R (a i) (b i)
  mul_swap' a b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ (koszulZMod2 R).mul_swap (a i) (b i)
  map_add_left' a b c := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (koszulZMod2 R).map_add_left (a i) (b i) (c i)

/-- Evaluation of `koszulFinZMod2 n R` at `(a, b)`. -/
@[simp, grind =]
theorem koszulFinZMod2_apply {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n → ZMod 2) :
    koszulFinZMod2 n R a b = ∏ i : Fin n, (-1 : Rˣ) ^ (a i * b i).val := by
  rw [show koszulFinZMod2 n R a b = ∏ i : Fin n, koszulZMod2 R (a i) (b i) from rfl]
  exact Finset.prod_congr rfl fun i _ ↦ koszulZMod2_apply (R := R) (a i) (b i)

/-- The product Koszul commutation factor on `Fin n → ZMod 2` is symmetric. -/
theorem isSymmetric_koszulFinZMod2 (n : ℕ) (R : Type*) [CommRing R] :
    (koszulFinZMod2 n R).IsSymmetric := fun a b ↦ by
  rw [koszulFinZMod2_apply, koszulFinZMod2_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

/-- The product integer parity commutation factor on `ℤ × ℤ` over a commutative ring `R`, given by
`a, b ↦ (-1) ^ (a.1 * b.1 + a.2 * b.2)`. -/
def parityIntProd (R : Type*) [CommRing R] : CommutationFactor (ℤ × ℤ) R :=
  (parityInt R).extProd (parityInt R)

/-- Evaluation of `parityIntProd R` at `(a, b)`. -/
@[simp, grind =]
theorem parityIntProd_apply {R : Type*} [CommRing R] (a b : ℤ × ℤ) :
    parityIntProd R a b = (-1 : Rˣ) ^ (a.1 * b.1 + a.2 * b.2) := by
  rw [parityIntProd, extProd_apply, parityInt_apply, parityInt_apply, zpow_add]

/-- The product integer parity commutation factor on `ℤ × ℤ` is symmetric. -/
theorem isSymmetric_parityIntProd (R : Type*) [CommRing R] :
    (parityIntProd R).IsSymmetric :=
  (isSymmetric_extProd_iff (parityInt R) (parityInt R)).mpr
    ⟨isSymmetric_parityInt R, isSymmetric_parityInt R⟩

/-- The general skew-exponential commutation factor `a, b ↦ q ^ ω a b` associated to a unit
`q : Rˣ` and a skew-symmetric integer-valued bi-additive form `ω : Γ →+ Γ →+ ℤ`. -/
def skewExp {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R] (q : Rˣ)
    (ω : Γ →+ Γ →+ ℤ) (hω : ∀ a b : Γ, ω a b = -ω b a) : CommutationFactor Γ R where
  toFun a b := q ^ ω a b
  mul_swap' a b := by rw [← zpow_add, hω a b, neg_add_cancel, zpow_zero]
  map_add_left' a b c := by
    rw [ω.map_add a b, AddMonoidHom.add_apply, zpow_add]

/-- Evaluation of `skewExp q ω hω` at `(a, b)`. -/
@[simp, grind =]
theorem skewExp_apply {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R] (q : Rˣ)
    (ω : Γ →+ Γ →+ ℤ) (hω : ∀ a b : Γ, ω a b = -ω b a) (a b : Γ) :
    skewExp q ω hω a b = q ^ ω a b := rfl

/-- Every skew-exponential commutation factor `skewExp q ω hω` is alternating. -/
theorem isAlternating_skewExp {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R] (q : Rˣ)
    (ω : Γ →+ Γ →+ ℤ) (hω : ∀ a b : Γ, ω a b = -ω b a) :
    (skewExp q ω hω).IsAlternating := fun a ↦ by
  have h2 := eq_neg_iff_add_eq_zero.mp (hω a a)
  rw [← two_mul] at h2
  have h0 : ω a a = 0 := (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [skewExp_apply, h0, zpow_zero]

/-- `skewExp q ω hω` is symmetric iff `q ^ (2 * ω a b) = 1` for all `a, b : Γ`. -/
theorem isSymmetric_skewExp_iff {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R] (q : Rˣ)
    (ω : Γ →+ Γ →+ ℤ) (hω : ∀ a b : Γ, ω a b = -ω b a) :
    (skewExp q ω hω).IsSymmetric ↔ ∀ a b : Γ, q ^ (2 * ω a b) = 1 := by
  rw [isSymmetric_iff_sq_eq_one]
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · have h' := h a b
    rwa [skewExp_apply, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm (ω a b) 2] at h'
  · rw [skewExp_apply, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, mul_comm (ω a b) 2]
    exact h a b

/-- The quantum-plane skew-exponential commutation factor on `ℤ × ℤ` determined by a unit
`u : Rˣ` over any commutative semiring `R` via `a, b ↦ u ^ (a.1 * b.2 - a.2 * b.1)`, constructed
from Scheunert's antisymmetrization `ofBicharacter`. -/
def skewExpIntProd {R : Type*} [CommSemiring R] (u : Rˣ) : CommutationFactor (ℤ × ℤ) R :=
  ofBicharacter
    { toFun := fun a b : ℤ × ℤ ↦ u ^ (a.1 * b.2)
      map_add_left' := fun a b c ↦ by
        change u ^ ((a.1 + b.1) * c.2) = u ^ (a.1 * c.2) * u ^ (b.1 * c.2)
        rw [add_mul, zpow_add]
      map_add_right' := fun a b c ↦ by
        change u ^ (a.1 * (b.2 + c.2)) = u ^ (a.1 * b.2) * u ^ (a.1 * c.2)
        rw [mul_add, zpow_add] }

/-- Evaluation of `skewExpIntProd u` at `(a, b)`. -/
@[simp, grind =]
theorem skewExpIntProd_apply {R : Type*} [CommSemiring R] (u : Rˣ) (a b : ℤ × ℤ) :
    skewExpIntProd u a b = u ^ (a.1 * b.2 - a.2 * b.1) := by
  rw [skewExpIntProd, ofBicharacter_apply]
  change u ^ (a.1 * b.2) * (u ^ (b.1 * a.2))⁻¹ = _
  rw [← zpow_neg, ← zpow_add, mul_comm b.1 a.2, sub_eq_add_neg]

private lemma units_zpow_zmod_well_def {R : Type*} [CommSemiring R] {m : ℕ}
    {ζ : Rˣ} (hζ : ζ ^ m = 1) {k₁ k₂ : ℤ} (h : (k₁ : ZMod m) = k₂) : ζ ^ k₁ = ζ ^ k₂ := by
  obtain ⟨t, ht⟩ : (m : ℤ) ∣ (k₁ - k₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  have hk : k₁ = k₂ + (m : ℤ) * t := by rw [← ht]; ring
  rw [hk, zpow_add, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

/-- The Heisenberg commutation factor on `ZMod m × ZMod m` determined by an `m`-th root of unity
`ζ : Rˣ` (`ζ ^ m = 1`) over any commutative semiring `R`. -/
def heisenbergZMod {R : Type*} [CommSemiring R] (m : ℕ) [NeZero m] (ζ : Rˣ) (hζ : ζ ^ m = 1) :
    CommutationFactor (ZMod m × ZMod m) R where
  toFun a b := ζ ^ ((a.1 * b.2 - a.2 * b.1).val : ℤ)
  mul_swap' a b := by
    have heq : ((((a.1 * b.2 - a.2 * b.1).val : ℤ) +
        ((b.1 * a.2 - b.2 * a.1).val : ℤ) : ℤ) : ZMod m) = ((0 : ℤ) : ZMod m) := by
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero]; ring
    rw [← zpow_add, units_zpow_zmod_well_def hζ heq, zpow_zero]
  map_add_left' a b c := by
    have heq : ((((a + b).1 * c.2 - (a + b).2 * c.1).val : ℤ) : ZMod m) =
        ((((a.1 * c.2 - a.2 * c.1).val : ℤ) +
          ((b.1 * c.2 - b.2 * c.1).val : ℤ) : ℤ) : ZMod m) := by
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val]; ring
    rw [← zpow_add]; exact units_zpow_zmod_well_def hζ heq

/-- Evaluation of `heisenbergZMod m ζ hζ` at `(a, b)`. -/
@[simp, grind =]
theorem heisenbergZMod_apply {R : Type*} [CommSemiring R] (m : ℕ) [NeZero m] (ζ : Rˣ)
    (hζ : ζ ^ m = 1) (a b : ZMod m × ZMod m) :
    heisenbergZMod m ζ hζ a b = ζ ^ (a.1 * b.2 - a.2 * b.1).val := by
  change ζ ^ ((a.1 * b.2 - a.2 * b.1).val : ℤ) = _; rw [zpow_natCast]

/-- Every Heisenberg commutation factor is alternating. -/
theorem isAlternating_heisenbergZMod {R : Type*} [CommSemiring R] (m : ℕ) [NeZero m] (ζ : Rˣ)
    (hζ : ζ ^ m = 1) : (heisenbergZMod m ζ hζ).IsAlternating := fun a ↦ by
  rw [heisenbergZMod_apply, mul_comm a.2 a.1, sub_self, ZMod.val_zero, pow_zero]

/-- The symplectic / quaternion commutation factor on `ZMod 2 × ZMod 2` over a commutative ring
`R`, given by `a, b ↦ (-1) ^ (a.1 * b.2 + a.2 * b.1).val` (specializing `heisenbergZMod 2 (-1)`).
-/
def symplecticZMod2 (R : Type*) [CommRing R] : CommutationFactor (ZMod 2 × ZMod 2) R :=
  heisenbergZMod 2 (-1 : Rˣ) (by norm_num)

/-- Evaluation of `symplecticZMod2 R` at `(a, b)`. -/
@[simp, grind =]
theorem symplecticZMod2_apply {R : Type*} [CommRing R] (a b : ZMod 2 × ZMod 2) :
    symplecticZMod2 R a b = (-1 : Rˣ) ^ (a.1 * b.2 + a.2 * b.1).val := by
  rw [symplecticZMod2, heisenbergZMod_apply]
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> rfl

/-- Explicit case characterization of `symplecticZMod2 R`: `-1` on pairs of distinct nonzero
elements and `1` on diagonal pairs or pairs involving `(0, 0)`. -/
theorem symplecticZMod2_apply_cases {R : Type*} [CommRing R] (a b : ZMod 2 × ZMod 2) :
    symplecticZMod2 R a b =
      if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then (-1 : Rˣ) else 1 := by
  rw [symplecticZMod2_apply]
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  split_ifs with h
  · have hv : (a1 * b2 + a2 * b1).val = 1 := by
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        first | rfl | exact absurd h (by decide)
    change (-1 : Rˣ) ^ (a1 * b2 + a2 * b1).val = -1
    rw [hv, pow_one]
  · have hv : (a1 * b2 + a2 * b1).val = 0 := by
      fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
        first | rfl | exact absurd (by decide) h
    change (-1 : Rˣ) ^ (a1 * b2 + a2 * b1).val = 1
    rw [hv, pow_zero]

/-- The symplectic commutation factor on `ZMod 2 × ZMod 2` is symmetric. -/
theorem isSymmetric_symplecticZMod2 (R : Type*) [CommRing R] :
    (symplecticZMod2 R).IsSymmetric := fun a b ↦ by
  rw [symplecticZMod2_apply, symplecticZMod2_apply]; congr 2; ring

/-- If the grading group `Γ` is additive cyclic, every commutation factor on `Γ` over `R` is
symmetric. -/
theorem isSymmetric_of_isAddCyclic {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R]
    [IsAddCyclic Γ] (ε : CommutationFactor Γ R) : ε.IsSymmetric := by
  obtain ⟨g, hg⟩ := exists_zsmul_surjective Γ
  intro a b; obtain ⟨m, rfl⟩ := hg a; obtain ⟨n, rfl⟩ := hg b
  rw [ε.map_zsmul_left, ε.map_zsmul_right, ε.map_zsmul_left, ε.map_zsmul_right,
    ← zpow_mul, ← zpow_mul, mul_comm m n]

/-- If every unit of `R` satisfies `u ^ 2 = 1`, then every commutation factor over `R` is
symmetric. -/
theorem isSymmetric_of_units_sq_eq_one {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R]
    (hR : ∀ u : Rˣ, u ^ 2 = 1) (ε : CommutationFactor Γ R) : ε.IsSymmetric :=
  ε.isSymmetric_iff_sq_eq_one.mpr fun a b ↦ hR (ε a b)

/-- Over `ℤ`, every commutation factor on any additive abelian group `Γ` is symmetric. -/
theorem isSymmetric_int {Γ : Type*} [AddCommGroup Γ] (ε : CommutationFactor Γ ℤ) :
    ε.IsSymmetric := isSymmetric_of_units_sq_eq_one Int.units_sq ε

/-- Over `ZMod 2`, every commutation factor on any additive abelian group `Γ` is symmetric. -/
theorem isSymmetric_zmod2 {Γ : Type*} [AddCommGroup Γ] (ε : CommutationFactor Γ (ZMod 2)) :
    ε.IsSymmetric := isSymmetric_of_units_sq_eq_one (fun u ↦ by decide +revert) ε

/-- Over `ZMod 3`, every commutation factor on any additive abelian group `Γ` is symmetric. -/
theorem isSymmetric_zmod3 {Γ : Type*} [AddCommGroup Γ] (ε : CommutationFactor Γ (ZMod 3)) :
    ε.IsSymmetric := isSymmetric_of_units_sq_eq_one (fun u ↦ by decide +revert) ε

/-- Whenever `q ^ 2 ≠ 1` in `Rˣ` (over any commutative semiring `R`), the skew-exponential
commutation factor `skewExpIntProd q` on `ℤ × ℤ` is non-symmetric. -/
theorem not_isSymmetric_skewExpIntProd {R : Type*} [CommSemiring R] {q : Rˣ}
    (hq : q ^ 2 ≠ 1) : ¬ (skewExpIntProd q).IsSymmetric := fun hsym ↦
  hq <| by simpa [skewExpIntProd_apply] using (isSymmetric_iff_sq_eq_one _).mp hsym (1, 0) (0, 1)

/-- There exists a non-symmetric commutation factor on `ℤ × ℤ` over `ℚ` (witnessed by `q = 2`). -/
theorem exists_not_isSymmetric_rat :
    ∃ ε : CommutationFactor (ℤ × ℤ) ℚ, ¬ ε.IsSymmetric := by
  refine ⟨skewExpIntProd (Units.mk0 (2 : ℚ) (by norm_num)), not_isSymmetric_skewExpIntProd ?_⟩
  intro h; have hval : ((Units.mk0 (2 : ℚ) (by norm_num) ^ 2 : ℚˣ) : ℚ) = 1 := congrArg Units.val h
  norm_num at hval

/-- There exists a non-symmetric commutation factor on `ℤ × ℤ` over `ℂ` (witnessed by `q = i`). -/
theorem exists_not_isSymmetric_complex :
    ∃ ε : CommutationFactor (ℤ × ℤ) ℂ, ¬ ε.IsSymmetric := by
  let ui : ℂˣ := Units.mk Complex.I (-Complex.I) (by simp) (by simp)
  refine ⟨skewExpIntProd ui, not_isSymmetric_skewExpIntProd ?_⟩
  intro h; have hval : ((ui ^ 2 : ℂˣ) : ℂ) = 1 := congrArg Units.val h
  change Complex.I ^ 2 = 1 at hval; rw [Complex.I_sq] at hval; norm_num at hval

/-- There exists a non-symmetric commutation factor on `ℤ × ℤ` over the Laurent polynomial ring
`LaurentPolynomial ℤ` (witnessed by `q = T 1`). -/
theorem exists_not_isSymmetric_laurent :
    ∃ ε : CommutationFactor (ℤ × ℤ) (LaurentPolynomial ℤ), ¬ ε.IsSymmetric := by
  let t : (LaurentPolynomial ℤ)ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  refine ⟨skewExpIntProd t, not_isSymmetric_skewExpIntProd ?_⟩
  intro h
  have hval : ((t ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 := congrArg Units.val h
  change (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ 2 = 1 at hval
  rw [LaurentPolynomial.T_pow 1 2, ← LaurentPolynomial.T_zero] at hval
  have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 2) hval
  simp only [Nat.cast_ofNat, mul_one, LaurentPolynomial.T_apply] at hc; norm_num at hc

/-- For `m ≥ 3` and `ζ : Rˣ` with `ζ ^ m = 1` and `ζ ^ 2 ≠ 1`, the Heisenberg commutation factor
`heisenbergZMod m ζ hζ` on `(ZMod m)²` is non-symmetric. -/
theorem not_isSymmetric_heisenbergZMod {R : Type*} [CommSemiring R] {m : ℕ} (hm : 3 ≤ m)
    [NeZero m] {ζ : Rˣ} (hζm : ζ ^ m = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    ¬ (heisenbergZMod m ζ hζm).IsSymmetric := by
  intro hsym
  have h := (isSymmetric_iff_sq_eq_one (heisenbergZMod m ζ hζm)).mp hsym (1, 0) (0, 1)
  rw [heisenbergZMod_apply] at h
  have hval : ((1 : ZMod m) * 1 - 0 * 0).val = 1 := by
    simp only [mul_one, mul_zero, sub_zero]
    let _ : Fact (1 < m) := ⟨by omega⟩
    exact ZMod.val_one m
  rw [hval, pow_one] at h; exact hζ2 h

/-- For every `m ≥ 3`, there exists a non-symmetric commutation factor on `(ZMod m)²` over `ℂ`. -/
theorem exists_not_isSymmetric_heisenberg_complex (m : ℕ) (hm : 3 ≤ m) :
    ∃ ε : CommutationFactor (ZMod m × ZMod m) ℂ, ¬ ε.IsSymmetric := by
  have hm0 : m ≠ 0 := by omega
  let _ : NeZero m := ⟨hm0⟩
  have hprim := Complex.isPrimitiveRoot_exp m hm0
  let ζ : ℂˣ := (hprim.isUnit (by omega)).unit
  have hζm : ζ ^ m = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hprim.pow_eq_one)
  have hζ2 : ζ ^ 2 ≠ 1 := fun h ↦ by
    have hv : (Complex.exp (2 * Real.pi * Complex.I / m)) ^ 2 = 1 := by
      simpa [ζ] using congrArg Units.val h
    exact absurd (Nat.le_of_dvd (by decide) (hprim.dvd_of_pow_eq_one 2 hv)) (by omega)
  exact ⟨heisenbergZMod m ζ hζm, not_isSymmetric_heisenbergZMod hm hζm hζ2⟩

/-- There exists a non-symmetric commutation factor on `(ZMod 3)²` over `GaloisField 2 2`. -/
theorem exists_not_isSymmetric_heisenberg_galoisField :
    ∃ ε : CommutationFactor (ZMod 3 × ZMod 3) (GaloisField 2 2), ¬ ε.IsSymmetric := by
  classical
  let _ : Fintype (GaloisField 2 2)ˣ := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card (p := 2) (n := 2) (by decide)]
    norm_num
  have hne : ∃ ζ : (GaloisField 2 2)ˣ, ζ ≠ 1 := by
    by_contra h; push Not at h
    have hle : Fintype.card (GaloisField 2 2)ˣ ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ by rw [h a, h b]⟩
    omega
  obtain ⟨ζ, hζ1⟩ := hne
  have hζ3 : ζ ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one
  have hζ2 : ζ ^ 2 ≠ 1 := fun hζ2 ↦ by rw [pow_succ', hζ2, mul_one] at hζ3; exact hζ1 hζ3
  exact ⟨heisenbergZMod 3 ζ hζ3, not_isSymmetric_heisenbergZMod (by decide) hζ3 hζ2⟩

/-- There exists a non-symmetric commutation factor on `(ZMod 4)²` over `ZMod 5`. -/
theorem exists_not_isSymmetric_heisenberg_zmod5 :
    ∃ ε : CommutationFactor (ZMod 4 × ZMod 4) (ZMod 5), ¬ ε.IsSymmetric := by
  let ζ : (ZMod 5)ˣ := Units.mk 2 3 (by decide) (by decide)
  have hζ4 : ζ ^ 4 = 1 := by decide
  have hζ2 : ζ ^ 2 ≠ 1 := by decide
  exact ⟨heisenbergZMod 4 ζ hζ4, not_isSymmetric_heisenbergZMod (by decide) hζ4 hζ2⟩

/-- If `Γ` surjects onto `ℤ × ℤ` and `Rˣ` has a non-`2`-torsion unit, then `Γ` admits a
non-symmetric commutation factor over `R`. -/
theorem exists_not_isSymmetric_of_surj_intProd {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R]
    (φ : Γ →+ ℤ × ℤ) (hφ : Function.Surjective φ) {q : Rˣ} (hq : q ^ 2 ≠ 1) :
    ∃ ε : CommutationFactor Γ R, ¬ ε.IsSymmetric := by
  refine ⟨(skewExpIntProd q).comapAddMonoidHom φ, fun hsym ↦ ?_⟩
  exact not_isSymmetric_skewExpIntProd hq
    ((isSymmetric_comapAddMonoidHom_iff_of_surjective hφ _).mp hsym)

/-- If `Γ` surjects onto `(ZMod m)²` for `m ≥ 3` and `Rˣ` contains an `m`-th root of unity `ζ`
with `ζ ^ 2 ≠ 1`, then `Γ` admits a non-symmetric commutation factor over `R`. -/
theorem exists_not_isSymmetric_of_surj_zmodProd {Γ R : Type*} [AddCommGroup Γ] [CommSemiring R]
    {m : ℕ} (hm : 3 ≤ m) [NeZero m] (φ : Γ →+ ZMod m × ZMod m) (hφ : Function.Surjective φ)
    {ζ : Rˣ} (hζm : ζ ^ m = 1) (hζ2 : ζ ^ 2 ≠ 1) :
    ∃ ε : CommutationFactor Γ R, ¬ ε.IsSymmetric := by
  refine ⟨(heisenbergZMod m ζ hζm).comapAddMonoidHom φ, fun hsym ↦ ?_⟩
  exact not_isSymmetric_heisenbergZMod hm hζm hζ2
    ((isSymmetric_comapAddMonoidHom_iff_of_surjective hφ _).mp hsym)

end Examples

end CommutationFactor

end ColorAlgebra
