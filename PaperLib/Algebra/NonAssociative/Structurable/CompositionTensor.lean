module

public import PaperLib.Algebra.NonAssociative.Structurable
public import Mathlib.Algebra.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.CayleyDickson.Imaginary

import PaperLib.Algebra.NonAssociative.Structurable.AdmissibleTriple

/-!
# Composition Algebras, Conic Alternative Algebras, and Tensor-Product Slicing

Over a commutative ring `R`, a unital nonassociative `R`-algebra `A` with `R`-linear involution
`star` is *conic alternative* (`IsConicAlternative R A`) if `A` is alternative and for every
`x : A` both the trace `x + star x` and norm `x * star x` are `R`-multiples of `(1 : A)`; it is a
*composition algebra* (`IsCompositionAlgebra R A`) if moreover the polarized norm pairing
`x * star y + y * star x` has trivial radical.

This module develops:
1. The tensor-product involution compatibility and coordinate-slicing API (`sliceRight`,
   `sliceLeft`, `tensorComm_mul`, `tensorComm_one`, `tensorComm_star`) on `A ⊗[R] B`, building
   directly on Mathlib's `Algebra.TensorProduct.instNonAssocRing`, `TensorProduct.instStarRing`,
   and `TensorProduct.equivFinsuppOfBasisRight` / `TensorProduct.equivFinsuppOfBasisLeft`.
2. The pure-`Prop` mixin classes `IsConicAlternative` and `IsCompositionAlgebra` together with the
   rank-two quadratic identity $x^2 - t x + n \cdot 1 = 0$, conjugate-commutativity
   $\bar{x} x = x \bar{x}$, and scalar anticommutator formulas on skew-hermitian elements.
3. Concrete composition-algebra instances on the base ring `R`, Hamilton's quaternions
   `Quaternion R`, and the Cayley--Dickson octonions `TauCeti.CayleyDickson ℍ[R]` whenever `2` is
   invertible in `R`, structurability of associative and scalar-extended tensor products
   (`Quaternion R ⊗[R] Quaternion R`, `R ⊗[R] A`, `A ⊗[R] R`), and nontrivial positive and negative
   witnesses over `ℚ` (including `Matrix (Fin 2) (Fin 2) ℚ` failing `IsConicAlternative`).

## Main declarations

- `StructurableAlgebra.sliceRight`, `StructurableAlgebra.sliceLeft`,
  `StructurableAlgebra.sliceRight_tmul`, `StructurableAlgebra.sliceLeft_tmul`,
  `StructurableAlgebra.sliceRight_coord_finsupp_sum`,
  `StructurableAlgebra.sliceLeft_coord_finsupp_sum`,
  `StructurableAlgebra.sliceRight_tmul_one_mul`, `StructurableAlgebra.sliceRight_mul_tmul_one`,
  `StructurableAlgebra.sliceLeft_one_tmul_mul`, `StructurableAlgebra.sliceLeft_mul_one_tmul`,
  `StructurableAlgebra.tensorComm_mul`, `StructurableAlgebra.tensorComm_one`,
  `StructurableAlgebra.tensorComm_star`, `StructurableAlgebra.isLinearStar_tensorProduct`
- `StructurableAlgebra.IsConicAlternative`, `StructurableAlgebra.isConicAlternative_iff`,
  `StructurableAlgebra.IsCompositionAlgebra`, `StructurableAlgebra.isCompositionAlgebra_iff`,
  `StructurableAlgebra.exists_sq_sub_smul_add_smul_eq_zero`,
  `StructurableAlgebra.star_mul_self_eq_mul_star`,
  `StructurableAlgebra.exists_skew_mul_self_eq_smul_one`,
  `StructurableAlgebra.exists_skew_anticomm`
- `StructurableAlgebra.instIsCompositionAlgebraSelf`,
  `StructurableAlgebra.instIsCompositionAlgebraQuaternion`,
  `StructurableAlgebra.instIsCompositionAlgebraCayleyDicksonQuaternion`
- `StructurableAlgebra.isStructurable_lid_tensorProduct`,
  `StructurableAlgebra.isStructurable_rid_tensorProduct`,
  `StructurableAlgebra.isStructurable_quaternion_tensor_quaternion`,
  `StructurableAlgebra.isStructurable_of_isConicAlternative`,
  `StructurableAlgebra.isStructurable_tensorProduct_of_isConicAlternative`,
  `StructurableAlgebra.isStructurable_tensorProduct_of_isCompositionAlgebra`,
  `StructurableAlgebra.isStructurable_cayleyDickson_tensor_cayleyDickson`
- `StructurableAlgebra.instNontrivialQuaternionRatTensorQuaternionRat`,
  `StructurableAlgebra.not_commutative_quaternionRat`,
  `StructurableAlgebra.exists_nontrivial_structurable_composition_tensor`,
  `StructurableAlgebra.not_associative_cayleyDicksonQuaternionRat`,
  `StructurableAlgebra.not_isConicAlternative_matrixRat2`,
  `StructurableAlgebra.not_isCompositionAlgebra_matrixRat2`

## References

* Ivan Kaygorodov, Elizaveta Okhapkina, *$δ$-derivations of semisimple finite-dimensional
  structurable algebras*, arXiv:1212.0618 (2012) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace StructurableAlgebra

open PaperLib.StructurableAlgebra

open scoped TensorProduct Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Tensor-product involution and coordinate-slicing API -/

section TensorSlicingLinear

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B]

/-- Right-slicing linear map $(\mathrm{id}_A \otimes \beta) : A \otimes_R B \to_R A$ associated to
an `R`-linear functional `β : B →ₗ[R] R`, sending `a ⊗ₜ b` to `β b • a`. -/
def sliceRight (β : B →ₗ[R] R) : (A ⊗[R] B) →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id β

/-- Operator definition of `sliceRight` via `TensorProduct.rid` and `TensorProduct.map`. -/
theorem sliceRight_def (β : B →ₗ[R] R) :
    sliceRight (A := A) β =
      (TensorProduct.rid R A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id β := rfl

@[simp, grind =]
theorem sliceRight_tmul (β : B →ₗ[R] R) (a : A) (b : B) :
    sliceRight β (a ⊗ₜ[R] b) = β b • a := rfl

/-- Left-slicing linear map $(\alpha \otimes \mathrm{id}_B) : A \otimes_R B \to_R B$ associated to
an `R`-linear functional `α : A →ₗ[R] R`, sending `a ⊗ₜ b` to `α a • b`. -/
def sliceLeft (α : A →ₗ[R] R) : (A ⊗[R] B) →ₗ[R] B :=
  (TensorProduct.lid R B).toLinearMap ∘ₗ TensorProduct.map α LinearMap.id

/-- Operator definition of `sliceLeft` via `TensorProduct.lid` and `TensorProduct.map`. -/
theorem sliceLeft_def (α : A →ₗ[R] R) :
    sliceLeft (B := B) α =
      (TensorProduct.lid R B).toLinearMap ∘ₗ TensorProduct.map α LinearMap.id := rfl

@[simp, grind =]
theorem sliceLeft_tmul (α : A →ₗ[R] R) (a : A) (b : B) :
    sliceLeft α (a ⊗ₜ[R] b) = α a • b := rfl

/-- The `i`-th right-basis coordinate of `z : A ⊗[R] B` under
`TensorProduct.equivFinsuppOfBasisRight` coincides with `sliceRight (b.coord i) z`. -/
theorem equivFinsuppOfBasisRight_apply_eq_sliceRight {κ : Type*} [DecidableEq κ]
    (b : Module.Basis κ R B) (z : A ⊗[R] B) (i : κ) :
    TensorProduct.equivFinsuppOfBasisRight b z i = sliceRight (b.coord i) z :=
  TensorProduct.inductionOn z (fun a x ↦ by simp) (fun z₁ z₂ hz₁ hz₂ ↦ by simp [hz₁, hz₂])

/-- The `j`-th left-basis coordinate of `z : A ⊗[R] B` under
`TensorProduct.equivFinsuppOfBasisLeft` coincides with `sliceLeft (e.coord j) z`. -/
theorem equivFinsuppOfBasisLeft_apply_eq_sliceLeft {ι : Type*} [DecidableEq ι]
    (e : Module.Basis ι R A) (z : A ⊗[R] B) (j : ι) :
    TensorProduct.equivFinsuppOfBasisLeft e z j = sliceLeft (e.coord j) z :=
  TensorProduct.inductionOn z (fun a x ↦ by simp) (fun z₁ z₂ hz₁ hz₂ ↦ by simp [hz₁, hz₂])

/-- Right-slicing `f.sum fun k a ↦ a ⊗ₜ b k` along the dual coordinate `b.coord i` recovers
`f i`. -/
@[simp, grind =]
theorem sliceRight_coord_finsupp_sum {κ : Type*} (b : Module.Basis κ R B) (f : κ →₀ A) (i : κ) :
    sliceRight (b.coord i) (f.sum fun k a ↦ a ⊗ₜ[R] b k) = f i := by
  classical
  rw [← equivFinsuppOfBasisRight_apply_eq_sliceRight,
    ← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.apply_symm_apply]

/-- Left-slicing `g.sum fun k d ↦ e k ⊗ₜ d` along the dual coordinate `e.coord j` recovers `g j`. -/
@[simp, grind =]
theorem sliceLeft_coord_finsupp_sum {ι : Type*} (e : Module.Basis ι R A) (g : ι →₀ B) (j : ι) :
    sliceLeft (e.coord j) (g.sum fun k d ↦ e k ⊗ₜ[R] d) = g j := by
  classical
  rw [← equivFinsuppOfBasisLeft_apply_eq_sliceLeft,
    ← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.apply_symm_apply]

end TensorSlicingLinear

section TensorSlicingMul

variable {R A B : Type*} [CommSemiring R]
  [NonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonAssocSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Right-slicing commutes with left multiplication by `x ⊗ₜ 1`. -/
@[simp, grind =]
theorem sliceRight_tmul_one_mul (β : B →ₗ[R] R) (x : A) (z : A ⊗[R] B) :
    sliceRight β ((x ⊗ₜ[R] (1 : B)) * z) = x * sliceRight β z :=
  TensorProduct.inductionOn z
    (fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm])
    (fun z₁ z₂ hz₁ hz₂ ↦ by simp [mul_add, hz₁, hz₂])

/-- Right-slicing commutes with right multiplication by `x ⊗ₜ 1`. -/
@[simp, grind =]
theorem sliceRight_mul_tmul_one (β : B →ₗ[R] R) (z : A ⊗[R] B) (x : A) :
    sliceRight β (z * (x ⊗ₜ[R] (1 : B))) = sliceRight β z * x :=
  TensorProduct.inductionOn z
    (fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc])
    (fun z₁ z₂ hz₁ hz₂ ↦ by simp [add_mul, hz₁, hz₂])

/-- Left-slicing commutes with left multiplication by `1 ⊗ₜ y`. -/
@[simp, grind =]
theorem sliceLeft_one_tmul_mul (α : A →ₗ[R] R) (y : B) (z : A ⊗[R] B) :
    sliceLeft α (((1 : A) ⊗ₜ[R] y) * z) = y * sliceLeft α z :=
  TensorProduct.inductionOn z
    (fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm])
    (fun z₁ z₂ hz₁ hz₂ ↦ by simp [mul_add, hz₁, hz₂])

/-- Left-slicing commutes with right multiplication by `1 ⊗ₜ y`. -/
@[simp, grind =]
theorem sliceLeft_mul_one_tmul (α : A →ₗ[R] R) (z : A ⊗[R] B) (y : B) :
    sliceLeft α (z * ((1 : A) ⊗ₜ[R] y)) = sliceLeft α z * y :=
  TensorProduct.inductionOn z
    (fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc])
    (fun z₁ z₂ hz₁ hz₂ ↦ by simp [add_mul, hz₁, hz₂])

/-- The canonical linear swap `TensorProduct.comm R A B` preserves multiplication on tensor
products of nonassociative `R`-algebras. -/
theorem tensorComm_mul (z₁ z₂ : A ⊗[R] B) :
    TensorProduct.comm R A B (z₁ * z₂) =
      TensorProduct.comm R A B z₁ * TensorProduct.comm R A B z₂ :=
  TensorProduct.inductionOn z₁
    (fun a₁ b₁ ↦ TensorProduct.inductionOn z₂
      (fun a₂ b₂ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
      (fun v₁ v₂ hv₁ hv₂ ↦ by simp [mul_add, hv₁, hv₂]))
    (fun u₁ u₂ hu₁ hu₂ ↦ by simp [add_mul, hu₁, hu₂])

end TensorSlicingMul

section TensorCommOneStar

/-- `TensorProduct.comm R A B` maps the multiplicative identity `1 ⊗ₜ 1` to `1 ⊗ₜ 1`. -/
@[simp, grind =]
theorem tensorComm_one {R A B : Type*} [CommSemiring R]
    [AddCommMonoidWithOne A] [Module R A] [AddCommMonoidWithOne B] [Module R B] :
    TensorProduct.comm R A B (1 : A ⊗[R] B) = (1 : B ⊗[R] A) := rfl

/-- On a tensor product of star modules over a commutative star semiring, `TensorProduct.comm`
intertwines `star`. -/
@[simp, grind =]
theorem tensorComm_star {R A B : Type*} [CommSemiring R] [StarRing R]
    [AddCommMonoid A] [StarAddMonoid A] [Module R A] [StarModule R A]
    [AddCommMonoid B] [StarAddMonoid B] [Module R B] [StarModule R B] (z : A ⊗[R] B) :
    TensorProduct.comm R A B (star z) = star (TensorProduct.comm R A B z) :=
  TensorProduct.inductionOn z (fun _ _ ↦ rfl) (fun _ _ hz₁ hz₂ ↦ by simp [hz₁, hz₂])

/-- Scalar-linearity of the tensor-product involution `star (a ⊗ₜ b) = star a ⊗ₜ star b` over a
base ring with trivial star. -/
theorem isLinearStar_tensorProduct (R A B : Type*) [CommSemiring R] [StarRing R] [TrivialStar R]
    [AddCommMonoid A] [StarAddMonoid A] [Module R A] [StarModule R A]
    [AddCommMonoid B] [StarAddMonoid B] [Module R B] [StarModule R B] :
    IsLinearStar R (A ⊗[R] B) :=
  inferInstance

end TensorCommOneStar

/-! ### 2. Conic alternative algebras and composition algebras -/

section ConicAndComposition

/-- A unital nonassociative `R`-algebra `A` with `R`-linear involution `star` is *conic
alternative* over `R` if `A` is alternative and for every `x : A` both the trace `x + star x` and
the norm `x * star x` lie in `R • 1`. -/
class IsConicAlternative (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A] : Prop where
  /-- Underlying alternative multiplication law on `A`. -/
  isAlternative : IsAlternative A
  /-- Every element has scalar trace `x + star x = t • 1`. -/
  exists_trace (x : A) : ∃ t : R, x + star x = t • (1 : A)
  /-- Every element has scalar norm `x * star x = n • 1`. -/
  exists_norm (x : A) : ∃ n : R, x * star x = n • (1 : A)

attribute [instance 100] IsConicAlternative.isAlternative

/-- Explicit characterization of `IsConicAlternative R A`. -/
theorem isConicAlternative_iff (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A] :
    IsConicAlternative R A ↔
      IsAlternative A ∧ (∀ x : A, ∃ t : R, x + star x = t • (1 : A)) ∧
        (∀ x : A, ∃ n : R, x * star x = n • (1 : A)) :=
  ⟨fun h ↦ ⟨h.isAlternative, h.exists_trace, h.exists_norm⟩,
   fun ⟨halt, htr, hnm⟩ ↦ ⟨halt, htr, hnm⟩⟩

/-- A *composition algebra* over `R` is a conic alternative `R`-algebra whose polarized norm
pairing `x * star y + y * star x` is nondegenerate (has zero radical). -/
class IsCompositionAlgebra (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A] : Prop
    extends IsConicAlternative R A where
  /-- Nondegeneracy of the polarized norm pairing `x * star y + y * star x`. -/
  nondegenerate (x : A) : (∀ y : A, x * star y + y * star x = 0) → x = 0

/-- Explicit characterization of `IsCompositionAlgebra R A` extending `IsConicAlternative R A`. -/
theorem isCompositionAlgebra_iff (R A : Type*) [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A] :
    IsCompositionAlgebra R A ↔
      IsConicAlternative R A ∧ ∀ x : A, (∀ y : A, x * star y + y * star x = 0) → x = 0 :=
  ⟨fun h ↦ ⟨h.toIsConicAlternative, h.nondegenerate⟩,
   fun ⟨hc, hnd⟩ ↦ { hc with nondegenerate := hnd }⟩

section ConicIdentities

variable (R : Type*) {A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsLinearStar R A]
  [IsConicAlternative R A]

/-- **Rank-two quadratic identity**: in any conic alternative `R`-algebra `A`, every `x : A`
satisfies $x^2 - t x + n \cdot 1 = 0$ where $x + \bar{x} = t \cdot 1$ and
$x \bar{x} = n \cdot 1$. -/
theorem exists_sq_sub_smul_add_smul_eq_zero (x : A) :
    ∃ t n : R, x + star x = t • (1 : A) ∧ x * star x = n • (1 : A) ∧
      x * x - t • x + n • (1 : A) = 0 := by
  obtain ⟨t, ht⟩ := IsConicAlternative.exists_trace (R := R) x
  obtain ⟨n, hn⟩ := IsConicAlternative.exists_norm (R := R) x
  refine ⟨t, n, ht, hn, ?_⟩
  have hbar : star x = t • (1 : A) - x := eq_sub_of_add_eq' ht
  have hmul : x * star x = t • x - x * x := by
    rw [hbar, mul_sub, mul_smul_comm, mul_one]
  rw [hn] at hmul
  rw [hmul]
  abel

include R in
/-- In any conic alternative `R`-algebra, every element commutes with its conjugate:
$\bar{x} x = x \bar{x}$. -/
theorem star_mul_self_eq_mul_star (x : A) : star x * x = x * star x := by
  obtain ⟨t, ht⟩ := IsConicAlternative.exists_trace (R := R) x
  have hbar : star x = t • (1 : A) - x := eq_sub_of_add_eq' ht
  calc
    star x * x = (t • (1 : A) - x) * x := by rw [hbar]
    _ = t • x - x * x := by rw [sub_mul, smul_mul_assoc, one_mul]
    _ = x * (t • (1 : A) - x) := by rw [mul_sub, mul_smul_comm, mul_one]
    _ = x * star x := by rw [← hbar]

/-- Every skew-hermitian element `u` (`star u = -u`) in a conic alternative `R`-algebra has scalar
square `u * u = c • 1` (specifically `c = -n` where `u * star u = n • 1`). -/
theorem exists_skew_mul_self_eq_smul_one {u : A} (hu : star u = -u) :
    ∃ c : R, u * u = c • (1 : A) := by
  obtain ⟨n, hn⟩ := IsConicAlternative.exists_norm (R := R) u
  refine ⟨-n, ?_⟩
  rw [hu, mul_neg, neg_eq_iff_eq_neg] at hn
  rw [hn, neg_smul]

/-- Any two skew-hermitian elements `u, v` (`star u = -u`, `star v = -v`) in a conic alternative
`R`-algebra have scalar anticommutator `u * v + v * u = c • 1`. -/
theorem exists_skew_anticomm {u v : A} (hu : star u = -u) (hv : star v = -v) :
    ∃ c : R, u * v + v * u = c • (1 : A) := by
  have huv : star (u + v) = -(u + v) := by rw [star_add, hu, hv, neg_add]
  obtain ⟨c₁, hc₁⟩ := exists_skew_mul_self_eq_smul_one R hu
  obtain ⟨c₂, hc₂⟩ := exists_skew_mul_self_eq_smul_one R hv
  obtain ⟨c₃, hc₃⟩ := exists_skew_mul_self_eq_smul_one R huv
  refine ⟨c₃ - c₁ - c₂, ?_⟩
  rw [add_mul, mul_add, mul_add, hc₁, hc₂] at hc₃
  calc
    u * v + v * u = c₁ • (1 : A) + u * v + (v * u + c₂ • (1 : A)) - c₁ • (1 : A) - c₂ • (1 : A) :=
      by abel
    _ = c₃ • (1 : A) - c₁ • (1 : A) - c₂ • (1 : A) := by rw [hc₃]
    _ = (c₃ - c₁ - c₂) • (1 : A) := by rw [sub_smul, sub_smul]

end ConicIdentities

end ConicAndComposition

/-! ### 3. Concrete composition-algebra instances and structurable tensor models -/

section ConcreteCompositionInstances

private lemma cancel_two_of_invertible {R : Type*} [Ring R] [Invertible (2 : R)] {a : R}
    (ha : 2 * a = 0) : a = 0 := by
  rw [← invOf_mul_cancel_left (2 : R) a, ha, mul_zero]

/-- Every commutative ring `R` with `2` invertible and trivial `star` is a rank-1 composition
algebra over itself (`x + star x = (2 * x) • 1`, `x * star x = (x * x) • 1`). -/
instance instIsCompositionAlgebraSelf (R : Type*) [CommRing R] [Invertible (2 : R)]
    [StarRing R] [TrivialStar R] : IsCompositionAlgebra R R where
  isAlternative := inferInstance
  exists_trace x := ⟨2 * x, by simp [star_trivial, two_mul]⟩
  exists_norm x := ⟨x * x, by simp [star_trivial]⟩
  nondegenerate x hx := cancel_two_of_invertible <| by
    have h1 := hx 1
    simpa only [mul_one, one_mul, star_trivial, ← two_mul] using h1

/-- Scalar-linearity of conjugation on `Quaternion R` over any commutative ring `R`. -/
instance instIsLinearStarQuaternion (R : Type*) [CommRing R] : IsLinearStar R ℍ[R] where
  star_smul := Quaternion.star_smul

/-- `Quaternion R` is a `StarModule R` when `R` carries a trivial involution. -/
instance instStarModuleQuaternion (R : Type*) [CommRing R] [StarRing R] [TrivialStar R] :
    StarModule R ℍ[R] where
  star_smul r q := by rw [Quaternion.star_smul, @star_trivial R _ _ r]

/-- Over any commutative ring `R` with `2` invertible, Hamilton's quaternion algebra `ℍ[R]` is a
composition algebra over `R` with trace `2 * q.re` and norm `q.normSq`. -/
instance instIsCompositionAlgebraQuaternion (R : Type*) [CommRing R] [Invertible (2 : R)] :
    IsCompositionAlgebra R ℍ[R] where
  isAlternative := inferInstance
  exists_trace q := ⟨2 * q.re, by
    rw [Quaternion.self_add_star', ← Algebra.algebraMap_eq_smul_one, Quaternion.algebraMap_def]⟩
  exists_norm q := ⟨q.normSq, by
    rw [Quaternion.self_mul_star, ← Algebra.algebraMap_eq_smul_one, Quaternion.algebraMap_def]⟩
  nondegenerate q hq := by
    have hre : q.re = 0 := cancel_two_of_invertible <| by
      simpa [two_mul] using congrArg QuaternionAlgebra.re (hq 1)
    have himI : q.imI = 0 := cancel_two_of_invertible <| by
      simpa [two_mul] using congrArg QuaternionAlgebra.re (hq ⟨0, 1, 0, 0⟩)
    have himJ : q.imJ = 0 := cancel_two_of_invertible <| by
      simpa [two_mul] using congrArg QuaternionAlgebra.re (hq ⟨0, 0, 1, 0⟩)
    have himK : q.imK = 0 := cancel_two_of_invertible <| by
      simpa [two_mul] using congrArg QuaternionAlgebra.re (hq ⟨0, 0, 0, 1⟩)
    exact Quaternion.ext q 0 hre himI himJ himK

/-- Scalar-linearity of conjugation on the Cayley--Dickson octonions
`TauCeti.CayleyDickson ℍ[R]`. -/
instance instIsLinearStarCayleyDicksonQuaternion (R : Type*) [CommRing R] :
    IsLinearStar R (TauCeti.CayleyDickson ℍ[R]) where
  star_smul r x := TauCeti.CayleyDickson.star_smul x r

/-- `TauCeti.CayleyDickson ℍ[R]` is a `StarModule R` when `R` carries a trivial involution. -/
instance instStarModuleCayleyDicksonQuaternion (R : Type*) [CommRing R] [StarRing R]
    [TrivialStar R] : StarModule R (TauCeti.CayleyDickson ℍ[R]) where
  star_smul r x := by rw [TauCeti.CayleyDickson.star_smul, @star_trivial R _ _ r]

/-- Over any commutative ring `R` with `2` invertible, the Cayley--Dickson octonion algebra
`TauCeti.CayleyDickson ℍ[R]` is a composition algebra over `R` with trace
`TauCeti.CayleyDickson.trace` and norm `TauCeti.CayleyDickson.normSq`. -/
instance instIsCompositionAlgebraCayleyDicksonQuaternion (R : Type*) [CommRing R]
    [Invertible (2 : R)] : IsCompositionAlgebra R (TauCeti.CayleyDickson ℍ[R]) where
  isAlternative := inferInstance
  exists_trace x := ⟨TauCeti.CayleyDickson.trace x, TauCeti.CayleyDickson.self_add_star x⟩
  exists_norm x := ⟨TauCeti.CayleyDickson.normSq x, TauCeti.CayleyDickson.self_mul_star x⟩
  nondegenerate x hx := by
    have pair_re : ∀ y : TauCeti.CayleyDickson ℍ[R], (x * star y).fst.re = 0 := fun y ↦ by
      have h1 := congrArg (fun z : TauCeti.CayleyDickson ℍ[R] ↦ z.fst.re) (hx y)
      have hcomm : (y * star x).fst.re = (x * star y).fst.re := by
        have hst := congrArg (fun z : TauCeti.CayleyDickson ℍ[R] ↦ z.fst.re) (star_mul x (star y))
        rw [TauCeti.CayleyDickson.star_fst, Quaternion.re_star, star_star] at hst
        exact hst.symm
      rw [TauCeti.CayleyDickson.add_fst, Quaternion.re_add, hcomm, ← two_mul,
        TauCeti.CayleyDickson.zero_fst, Quaternion.re_zero] at h1
      exact cancel_two_of_invertible h1
    have hfst_re : x.fst.re = 0 := by simpa using pair_re ⟨1, 0⟩
    have hfst_imI : x.fst.imI = 0 := by simpa using pair_re ⟨⟨0, 1, 0, 0⟩, 0⟩
    have hfst_imJ : x.fst.imJ = 0 := by simpa using pair_re ⟨⟨0, 0, 1, 0⟩, 0⟩
    have hfst_imK : x.fst.imK = 0 := by simpa using pair_re ⟨⟨0, 0, 0, 1⟩, 0⟩
    have hsnd_re : x.snd.re = 0 := by simpa using pair_re ⟨0, 1⟩
    have hsnd_imI : x.snd.imI = 0 := by simpa using pair_re ⟨0, ⟨0, -1, 0, 0⟩⟩
    have hsnd_imJ : x.snd.imJ = 0 := by simpa using pair_re ⟨0, ⟨0, 0, -1, 0⟩⟩
    have hsnd_imK : x.snd.imK = 0 := by simpa using pair_re ⟨0, ⟨0, 0, 0, -1⟩⟩
    have hfst : x.fst = 0 := Quaternion.ext x.fst 0 hfst_re hfst_imI hfst_imJ hfst_imK
    have hsnd : x.snd = 0 := Quaternion.ext x.snd 0 hsnd_re hsnd_imI hsnd_imJ hsnd_imK
    exact TauCeti.CayleyDickson.ext hfst hsnd

end ConcreteCompositionInstances

section StructurableTensorModels

/-- The canonical left-unit isomorphism `TensorProduct.lid R A : R ⊗[R] A ≃ₗ[R] A` preserves
multiplication and `star`, so `R ⊗[R] A` is structurable whenever `A` is structurable. -/
theorem isStructurable_lid_tensorProduct (R A : Type*) [CommRing R] [StarRing R] [TrivialStar R]
    [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [StarModule R A] [IsStructurable R A] : IsStructurable R (R ⊗[R] A) := by
  refine isStructurable_of_linearEquiv (TensorProduct.lid R A) (fun u v ↦ ?_) (fun u ↦ ?_)
  · refine TensorProduct.inductionOn u
      (fun r₁ a₁ ↦ TensorProduct.inductionOn v
        (fun r₂ a₂ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm])
        (fun v₁ v₂ hv₁ hv₂ ↦ by simp [mul_add, hv₁, hv₂]))
      (fun u₁ u₂ hu₁ hu₂ ↦ by simp [add_mul, hu₁, hu₂])
  · exact TensorProduct.inductionOn u (fun _ _ ↦ by simp)
      (fun _ _ hu₁ hu₂ ↦ by simp [hu₁, hu₂])

/-- Symmetrically, `A ⊗[R] R` is structurable whenever `A` is structurable, via
`TensorProduct.rid R A`. -/
theorem isStructurable_rid_tensorProduct (R A : Type*) [CommRing R] [StarRing R] [TrivialStar R]
    [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [StarModule R A] [IsStructurable R A] : IsStructurable R (A ⊗[R] R) := by
  refine isStructurable_of_linearEquiv (TensorProduct.rid R A) (fun u v ↦ ?_) (fun u ↦ ?_)
  · refine TensorProduct.inductionOn u
      (fun a₁ r₁ ↦ TensorProduct.inductionOn v
        (fun a₂ r₂ ↦ by
          simp [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm])
        (fun v₁ v₂ hv₁ hv₂ ↦ by simp [mul_add, hv₁, hv₂]))
      (fun u₁ u₂ hu₁ hu₂ ↦ by simp [add_mul, hu₁, hu₂])
  · exact TensorProduct.inductionOn u (fun _ _ ↦ by simp)
      (fun _ _ hu₁ hu₂ ↦ by simp [hu₁, hu₂])

/-- The tensor product `ℍ[R] ⊗[R] ℍ[R]` of two quaternion composition algebras over a commutative
ring with trivial `star` is structurable (`IsStructurable R (ℍ[R] ⊗[R] ℍ[R])`), via
`instIsStructurableOfRing` on `Algebra.TensorProduct.instRing`. -/
theorem isStructurable_quaternion_tensor_quaternion (R : Type*) [CommRing R] [StarRing R]
    [TrivialStar R] : IsStructurable R (ℍ[R] ⊗[R] ℍ[R]) :=
  inferInstance

end StructurableTensorModels

/-! ### 4. General structurability of conic alternative algebras and their tensor products -/

section ConicTensorStructurable

private lemma alt_skew_derivation_identity {A : Type*} [NonUnitalNonAssocRing A]
    [IsAlternative A] (s a b c : A) :
    s * ((a * b) * c) + 2 • (((a * b) * c) * s) =
      ((s * a + 2 • (a * s)) * b) * c - (a * (b * s + 2 • (s * b))) * c +
        (a * b) * (s * c + 2 • (c * s)) := by
  have h₁ : s * ((a * b) * c) - ((s * a) * b) * c + (a * (b * s)) * c - (a * b) * (s * c) =
      -2 • associator (a * b) c s + 2 • (associator a s b * c) := by
    calc s * ((a * b) * c) - ((s * a) * b) * c + (a * (b * s)) * c - (a * b) * (s * c)
        = -associator s (a * b) c + associator (a * b) s c -
            associator s a b * c - associator a b s * c := by
          simp only [associator_apply, sub_mul]; abel
      _ = -2 • associator (a * b) c s + 2 • (associator a s b * c) := by
          rw [associator_swap_left (a * b) s c, associator_swap_right (a * b) c s,
            associator_swap_left a s b, associator_swap_right a s b]
          simp only [neg_neg, neg_mul, two_nsmul]; abel
  have h₂ : ((a * b) * c) * s - (a * b) * (c * s) - ((a * s) * b) * c + (a * (s * b)) * c =
      associator (a * b) c s - associator a s b * c := by
    simp only [associator_apply, sub_mul]; abel
  have hsum : (s * ((a * b) * c) - ((s * a) * b) * c + (a * (b * s)) * c - (a * b) * (s * c)) +
      2 • (((a * b) * c) * s - (a * b) * (c * s) - ((a * s) * b) * c + (a * (s * b)) * c) = 0 := by
    rw [h₁, h₂]; abel
  rw [← sub_eq_zero]
  convert hsum using 1
  simp only [add_mul, mul_add, two_nsmul]
  abel

private lemma alt_four_term {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]
    (s w v u : A) :
    s * ((w * v) * u) - ((s * w) * v) * u + (w * v) * (s * u) - (w * (v * s)) * u = 0 := by
  calc s * ((w * v) * u) - ((s * w) * v) * u + (w * v) * (s * u) - (w * (v * s)) * u
      = -(associator s (w * v) u + associator (w * v) s u) +
          (associator w v s - associator s w v) * u := by
        simp only [associator_apply, sub_mul]; abel
    _ = 0 := by
        rw [associator_add_swap_left, associator_cycle_left s w v, sub_self, zero_mul, neg_zero,
          add_zero]

private lemma alt_moufang_polar {A : Type*} [NonUnitalNonAssocRing A] [IsAlternative A]
    (s u v w : A) :
    associator s (u * v) w + associator s u v * w +
      associator s (w * v) u + associator s w v * u = 0 := by
  have diag : ∀ a : A, associator s (a * v) a + associator s a v * a = 0 := fun a ↦ by
    simp only [associator_apply, sub_mul, IsFlexible.flexible a v, moufang_right a s v]; abel
  have h0 : (associator s ((u + w) * v) (u + w) + associator s (u + w) v * (u + w)) -
      (associator s (u * v) u + associator s u v * u) -
      (associator s (w * v) w + associator s w v * w) = 0 := by
    rw [diag (u + w), diag u, diag w, sub_zero, sub_zero]
  convert h0 using 1
  simp only [associator_apply, add_mul, mul_add, sub_mul]; abel

private lemma alt_skew_left_mul_identity {A : Type*} [NonUnitalNonAssocRing A]
    [IsAlternative A] (s u v w : A) :
    s * ((u * v) * w) - (u * v) * (s * w) +
      2 • (s * ((w * v) * u) - ((s * w) * v) * u) =
      ((s * u) * v) * w - (u * (v * s)) * w := by
  have hL : s * ((u * v) * w) - (u * v) * (s * w) - ((s * u) * v) * w + (u * (v * s)) * w =
      -2 • (associator s (u * v) w + associator s u v * w) := by
    calc s * ((u * v) * w) - (u * v) * (s * w) - ((s * u) * v) * w + (u * (v * s)) * w
        = -associator s (u * v) w + associator (u * v) s w -
            associator s u v * w - associator u v s * w := by
          simp only [associator_apply, sub_mul]; abel
      _ = -2 • (associator s (u * v) w + associator s u v * w) := by
          rw [associator_swap_left (u * v) s w, associator_cycle_left s u v]; abel
  have hH : s * ((w * v) * u) - ((s * w) * v) * u =
      -(associator s (w * v) u + associator s w v * u) := by
    simp only [associator_apply, sub_mul]; abel
  have hsum : (s * ((u * v) * w) - (u * v) * (s * w) - ((s * u) * v) * w + (u * (v * s)) * w) +
      2 • (s * ((w * v) * u) - ((s * w) * v) * u) = 0 := by
    rw [hL, hH]
    have hp := alt_moufang_polar s u v w
    calc -2 • (associator s (u * v) w + associator s u v * w) +
          2 • -(associator s (w * v) u + associator s w v * u)
        = -(2 • (associator s (u * v) w + associator s u v * w +
            associator s (w * v) u + associator s w v * u)) := by abel
      _ = 0 := by rw [hp, smul_zero, neg_zero]
  rw [← add_zero (((s * u) * v) * w - (u * (v * s)) * w), ← hsum]; abel

private lemma leftOp_skew_mul_mul {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsAlternative A] {s : A}
    (hs : star s = -s) (a b c : A) :
    leftOp R s ((a * star b) * c) =
      ((leftOp R s a) * star b) * c - (a * star (leftOp R (star s) b)) * c +
        (a * star b) * (leftOp R s c) := by
  have hst : star (leftOp R (star s) b) = star b * s + 2 • (s * star b) := by
    rw [hs, leftOp_neg, LinearMap.neg_apply, leftOp_apply_of_skew R hs, two_smul, star_neg,
      star_add, star_add, star_mul, star_mul, hs, mul_neg, neg_mul, two_nsmul]; abel
  have h := alt_skew_derivation_identity s a (star b) c
  simpa only [leftOp_apply_of_skew R hs, two_smul, two_nsmul, hst] using h

private lemma lie_leftOp_tripleOp_of_skew_alternative {R A : Type*} [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsAlternative A]
    {s : A} (hs : star s = -s) (x y : A) :
    ⁅leftOp R s, tripleOp R x y⁆ =
      tripleOp R (leftOp R s x) y - tripleOp R x (leftOp R (star s) y) := by
  ext w
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, tripleOp_apply,
    map_sub, map_add]
  have h₁ := leftOp_skew_mul_mul (R := R) hs x y w
  have h₂ := leftOp_skew_mul_mul (R := R) hs w y x
  have h₃ := leftOp_skew_mul_mul (R := R) hs w x y
  have hsx : leftOp R (star s) x = -leftOp R s x := by rw [hs, leftOp_neg, LinearMap.neg_apply]
  have hsy : leftOp R s y = -leftOp R (star s) y := by rw [hs, leftOp_neg, LinearMap.neg_apply,
    neg_neg]
  rw [h₁, h₂, h₃, hsx, hsy, star_neg, mul_neg, neg_mul, mul_neg]
  abel

private lemma eq_smul_one_add_skew {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonAssocRing A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsLinearStar R A] [IsConicAlternative R A] (z : A) :
    ∃ (c : R) (s : A), star s = -s ∧ z = c • (1 : A) + s := by
  obtain ⟨t, ht⟩ := IsConicAlternative.exists_trace (R := R) z
  refine ⟨⅟(2 : R) * t, z - (⅟(2 : R) * t) • (1 : A), ?_, by abel⟩
  have hbar : star z = t • (1 : A) - z := eq_sub_of_add_eq' ht
  rw [star_sub, IsLinearStar.star_smul, star_one, hbar]
  have hc : t • (1 : A) = (⅟(2 : R) * t) • (1 : A) + (⅟(2 : R) * t) • (1 : A) := by
    rw [← add_smul, ← two_mul, ← mul_assoc, mul_invOf_self, one_mul]
  rw [hc]; abel

private lemma lie_leftOp_tripleOp_add {R A : Type*} [CommRing R] [NonAssocRing A] [StarRing A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {z₁ z₂ : A}
    (h₁ : ∀ x y : A, ⁅leftOp R z₁, tripleOp R x y⁆ =
      tripleOp R (leftOp R z₁ x) y - tripleOp R x (leftOp R (star z₁) y))
    (h₂ : ∀ x y : A, ⁅leftOp R z₂, tripleOp R x y⁆ =
      tripleOp R (leftOp R z₂ x) y - tripleOp R x (leftOp R (star z₂) y)) (x y : A) :
    ⁅leftOp R (z₁ + z₂), tripleOp R x y⁆ =
      tripleOp R (leftOp R (z₁ + z₂) x) y - tripleOp R x (leftOp R (star (z₁ + z₂)) y) := by
  have hlie : ⁅leftOp R z₁ + leftOp R z₂, tripleOp R x y⁆ =
      ⁅leftOp R z₁, tripleOp R x y⁆ + ⁅leftOp R z₂, tripleOp R x y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]; abel
  rw [leftOp_add, star_add, leftOp_add, LinearMap.add_apply, LinearMap.add_apply,
    tripleOp_add_left, tripleOp_add_right, hlie, h₁ x y, h₂ x y]
  abel

private lemma lie_leftOp_tripleOp_smul_one {R A : Type*} [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [IsLinearStar R A]
    (c : R) (x y : A) :
    ⁅leftOp R (c • (1 : A)), tripleOp R x y⁆ =
      tripleOp R (leftOp R (c • (1 : A)) x) y -
        tripleOp R x (leftOp R (star (c • (1 : A))) y) := by
  rw [IsLinearStar.star_smul, star_one, leftOp_smul, leftOp_one_eq_one]
  ext w
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, tripleOp_smul_left, tripleOp_smul_right, map_smul, sub_self,
    LinearMap.zero_apply]

/-- Every conic alternative `R`-algebra with `2` invertible in `R` is structurable. -/
theorem isStructurable_of_isConicAlternative (R A : Type*) [CommRing R] [Invertible (2 : R)]
    [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [IsLinearStar R A] [IsConicAlternative R A] : IsStructurable R A where
  lie_leftOp_tripleOp x y z := by
    obtain ⟨c, s, hs, rfl⟩ := eq_smul_one_add_skew (R := R) z
    exact lie_leftOp_tripleOp_add (lie_leftOp_tripleOp_smul_one c)
      (lie_leftOp_tripleOp_of_skew_alternative hs) x y

private lemma lie_leftOp_tripleOp_add_left {R A : Type*} [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {z u v y : A}
    (hu : ⁅leftOp R z, tripleOp R u y⁆ =
      tripleOp R (leftOp R z u) y - tripleOp R u (leftOp R (star z) y))
    (hv : ⁅leftOp R z, tripleOp R v y⁆ =
      tripleOp R (leftOp R z v) y - tripleOp R v (leftOp R (star z) y)) :
    ⁅leftOp R z, tripleOp R (u + v) y⁆ =
      tripleOp R (leftOp R z (u + v)) y - tripleOp R (u + v) (leftOp R (star z) y) := by
  have hlie : ⁅leftOp R z, tripleOp R u y + tripleOp R v y⁆ =
      ⁅leftOp R z, tripleOp R u y⁆ + ⁅leftOp R z, tripleOp R v y⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]; abel
  rw [tripleOp_add_left, map_add, tripleOp_add_left, tripleOp_add_left, hlie, hu, hv]; abel

private lemma lie_leftOp_tripleOp_add_right {R A : Type*} [CommRing R] [NonAssocRing A]
    [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] {z x u v : A}
    (hu : ⁅leftOp R z, tripleOp R x u⁆ =
      tripleOp R (leftOp R z x) u - tripleOp R x (leftOp R (star z) u))
    (hv : ⁅leftOp R z, tripleOp R x v⁆ =
      tripleOp R (leftOp R z x) v - tripleOp R x (leftOp R (star z) v)) :
    ⁅leftOp R z, tripleOp R x (u + v)⁆ =
      tripleOp R (leftOp R z x) (u + v) - tripleOp R x (leftOp R (star z) (u + v)) := by
  have hlie : ⁅leftOp R z, tripleOp R x u + tripleOp R x v⁆ =
      ⁅leftOp R z, tripleOp R x u⁆ + ⁅leftOp R z, tripleOp R x v⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]; abel
  rw [tripleOp_add_right, map_add, tripleOp_add_right, tripleOp_add_right, hlie, hu, hv]; abel

section TensorSkewFactor

variable {R A B : Type*} [CommRing R] [StarRing R]
  [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [StarModule R A] [NonAssocRing B] [StarRing B] [Module R B] [SMulCommClass R B B]
  [IsScalarTower R B B] [StarModule R B]

private lemma leftOp_tmul_one_of_skew {s : A} (hs : star s = -s) :
    leftOp R (s ⊗ₜ[R] (1 : B)) = TensorProduct.map (leftOp R s) LinearMap.id := by
  have hst : star (s ⊗ₜ[R] (1 : B)) = -(s ⊗ₜ[R] (1 : B)) := by
    change star s ⊗ₜ[R] star (1 : B) = _; rw [hs, star_one, TensorProduct.neg_tmul]
  apply TensorProduct.ext'; intro a b
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, leftOp_apply_of_skew R hst,
    leftOp_apply_of_skew R hs, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.add_tmul, TensorProduct.smul_tmul']

private lemma lie_leftOp_tmul_one_tripleOp [IsAlternative A] {s : A} (hs : star s = -s)
    (x y : A ⊗[R] B) :
    ⁅leftOp R (s ⊗ₜ[R] (1 : B)), tripleOp R x y⁆ =
      tripleOp R (leftOp R (s ⊗ₜ[R] (1 : B)) x) y -
        tripleOp R x (leftOp R (star (s ⊗ₜ[R] (1 : B))) y) := by
  have hst : star (s ⊗ₜ[R] (1 : B)) = (-s) ⊗ₜ[R] (1 : B) := by
    change star s ⊗ₜ[R] star (1 : B) = _; rw [hs, star_one]
  have hns : star (-s) = -(-s) := by rw [star_neg, hs]
  refine TensorProduct.inductionOn x
    (fun x₁ x₂ ↦ TensorProduct.inductionOn y
      (fun y₁ y₂ ↦ ?_)
      (fun _ _ hu hv ↦ lie_leftOp_tripleOp_add_right hu hv))
    (fun _ _ hu hv ↦ lie_leftOp_tripleOp_add_left hu hv)
  apply TensorProduct.ext'; intro w₁ w₂
  have hstar_tmul : ∀ (a : A) (b : B), star (a ⊗ₜ[R] b) = star a ⊗ₜ[R] star b := fun _ _ ↦ rfl
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hst,
    leftOp_tmul_one_of_skew hs, leftOp_tmul_one_of_skew hns, tripleOp_apply, map_sub, map_add,
    hstar_tmul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  have h₁ := leftOp_skew_mul_mul (R := R) hs x₁ y₁ w₁
  have h₂ := leftOp_skew_mul_mul (R := R) hs w₁ y₁ x₁
  have h₃ := leftOp_skew_mul_mul (R := R) hs w₁ x₁ y₁
  have hsx : leftOp R (star s) x₁ = -leftOp R s x₁ := by rw [hs, leftOp_neg, LinearMap.neg_apply]
  have hsy : leftOp R (star s) y₁ = leftOp R (-s) y₁ := by rw [hs]
  have hsy' : leftOp R s y₁ = -leftOp R (-s) y₁ := by rw [leftOp_neg, LinearMap.neg_apply, neg_neg]
  rw [h₁, h₂, h₃, hsx, hsy, hsy', star_neg, mul_neg, neg_mul, mul_neg]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.neg_tmul]
  abel

private lemma lie_leftOp_one_tmul_tripleOp [IsAlternative B] {s : B} (hs : star s = -s)
    (x y : A ⊗[R] B) :
    ⁅leftOp R ((1 : A) ⊗ₜ[R] s), tripleOp R x y⁆ =
      tripleOp R (leftOp R ((1 : A) ⊗ₜ[R] s) x) y -
        tripleOp R x (leftOp R (star ((1 : A) ⊗ₜ[R] s)) y) := by
  let e := TensorProduct.comm R A B
  apply LinearMap.ext; intro w
  apply e.injective
  have hB := DFunLike.congr_fun
    (lie_leftOp_tmul_one_tripleOp (A := B) (B := A) hs (e x) (e y)) (e w)
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp] at hB ⊢
  have hez : e ((1 : A) ⊗ₜ[R] s) = s ⊗ₜ[R] (1 : A) := rfl
  rw [map_sub, leftOp_map_of_linearEquiv e tensorComm_mul tensorComm_star,
    tripleOp_map_of_linearEquiv e tensorComm_mul tensorComm_star,
    tripleOp_map_of_linearEquiv e tensorComm_mul tensorComm_star,
    leftOp_map_of_linearEquiv e tensorComm_mul tensorComm_star, hez, hB,
    map_sub, tripleOp_map_of_linearEquiv e tensorComm_mul tensorComm_star,
    tripleOp_map_of_linearEquiv e tensorComm_mul tensorComm_star,
    leftOp_map_of_linearEquiv e tensorComm_mul tensorComm_star,
    leftOp_map_of_linearEquiv e tensorComm_mul tensorComm_star, tensorComm_star, hez]

end TensorSkewFactor

section ConicSkewBothFactors

private def normPair {C : Type*} [NonAssocRing C] [StarRing C] (x y : C) : C :=
  x * star y + y * star x

private def skewPair {C : Type*} [NonAssocRing C] [StarRing C] (x y : C) : C :=
  x * star y - y * star x

private def skewTriple {C : Type*} [NonAssocRing C] [StarRing C] (x y w : C) : C :=
  skewPair x y * w + 2 • ((w * star y) * x - (w * star x) * y)

section SingleConicFactor

variable (R : Type*) {C : Type*} [CommRing R] [NonAssocRing C] [StarRing C]
  [Module R C] [IsScalarTower R C C] [SMulCommClass R C C] [IsLinearStar R C]
  [IsConicAlternative R C]
include R

private lemma exists_normPair_eq_smul_one (x y : C) :
    ∃ r : R, normPair x y = r • (1 : C) := by
  obtain ⟨r₁, hr₁⟩ := IsConicAlternative.exists_norm (R := R) x
  obtain ⟨r₂, hr₂⟩ := IsConicAlternative.exists_norm (R := R) y
  obtain ⟨r₃, hr₃⟩ := IsConicAlternative.exists_norm (R := R) (x + y)
  refine ⟨r₃ - r₁ - r₂, ?_⟩
  rw [star_add, add_mul, mul_add, mul_add, hr₁, hr₂] at hr₃
  rw [sub_smul, sub_smul, ← hr₃, normPair]; abel

private lemma mul_star_mul_add_eq_normPair_mul (x y w : C) :
    (w * star y) * x + (w * star x) * y = normPair x y * w := by
  have diag : ∀ a : C, (w * star a) * a = w * (a * star a) := fun a ↦ by
    obtain ⟨t, ht⟩ := IsConicAlternative.exists_trace (R := R) a
    have hbar : star a = t • (1 : C) - a := eq_sub_of_add_eq' ht
    rw [← star_mul_self_eq_mul_star R a, hbar]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      IsRightAlternative.right_alt]
  obtain ⟨r, hr⟩ := exists_normPair_eq_smul_one R x y
  have hcomm : w * normPair x y = normPair x y * w := by
    rw [hr, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [← hcomm, normPair, mul_add, ← sub_eq_zero]
  have h0 : ((w * star (x + y)) * (x + y) - w * ((x + y) * star (x + y))) -
      ((w * star x) * x - w * (x * star x)) -
      ((w * star y) * y - w * (y * star y)) = 0 := by
    rw [sub_eq_zero.mpr (diag (x + y)), sub_eq_zero.mpr (diag x), sub_eq_zero.mpr (diag y),
      sub_zero, sub_zero]
  convert h0 using 1
  simp only [star_add, mul_add, add_mul]; abel

private lemma normPair_skew_mul_add {s : C} (hs : star s = -s) (x y : C) :
    normPair (s * x) y + normPair x (s * y) = 0 := by
  have diag : ∀ a : C, normPair (s * a) a = 0 := fun a ↦ by
    obtain ⟨t, ht⟩ := IsConicAlternative.exists_trace (R := R) a
    obtain ⟨n, hn⟩ := IsConicAlternative.exists_norm (R := R) a
    have hbar : star a = t • (1 : C) - a := eq_sub_of_add_eq' ht
    have h₁ : (s * a) * star a = s * (a * star a) := by
      rw [hbar]
      simp only [mul_sub, mul_smul_comm, mul_one, IsRightAlternative.right_alt]
    have h₂ : a * (star a * s) = (a * star a) * s := by
      rw [hbar]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        IsLeftAlternative.left_alt]
    rw [normPair, star_mul, hs, mul_neg, mul_neg, h₁, h₂, hn, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, add_neg_cancel]
  have h0 : normPair (s * (x + y)) (x + y) - normPair (s * x) x - normPair (s * y) y = 0 := by
    rw [diag (x + y), diag x, diag y, sub_zero, sub_zero]
  convert h0 using 1
  simp only [normPair, mul_add, add_mul, star_add]; abel

private lemma mul_skewPair_mul_add {s : C} (hs : star s = -s) (x y w : C) :
    s * (skewPair x y * w) + skewPair x y * (s * w) = 2 • (normPair (s * x) y * w) := by
  have halt : s * (skewPair x y * w) + skewPair x y * (s * w) =
      (s * skewPair x y + skewPair x y * s) * w := by
    have h := associator_add_swap_left s (skewPair x y) w
    simp only [associator_apply] at h
    rw [add_mul]; apply sub_eq_zero.mp
    have hcomb : (s * (skewPair x y * w) + skewPair x y * (s * w)) -
        ((s * skewPair x y) * w + (skewPair x y * s) * w) =
        -(((s * skewPair x y) * w - s * (skewPair x y * w)) +
          ((skewPair x y * s) * w - skewPair x y * (s * w))) := by abel
    rw [hcomb, h, neg_zero]
  have hanti : s * skewPair x y + skewPair x y * s = 2 • normPair (s * x) y := by
    have hdiff : normPair (s * x) y - normPair x (s * y) =
        s * skewPair x y + skewPair x y * s := by
      have hc₁ := sub_eq_zero.mpr (associator_cycle_left s x (star y))
      have hc₂ := sub_eq_zero.mpr (associator_cycle_left s y (star x))
      simp only [associator_apply] at hc₁ hc₂
      apply sub_eq_zero.mp
      simp only [normPair, skewPair, star_mul, hs, mul_neg, mul_sub, sub_mul]
      have hcomb : (s * x * star y + -(y * (star x * s)) - (-(x * (star y * s)) + s * y * star x)) -
          (s * (x * star y) - s * (y * star x) + (x * star y * s - y * star x * s)) =
          -(x * star y * s - x * (star y * s) - (s * x * star y - s * (x * star y))) +
          (y * star x * s - y * (star x * s) - (s * y * star x - s * (y * star x))) := by abel
      rw [hcomb, hc₁, hc₂, neg_zero, add_zero]
    rw [← hdiff, eq_neg_of_add_eq_zero_right (normPair_skew_mul_add R hs x y),
      sub_neg_eq_add, two_nsmul]
  rw [halt, hanti, two_nsmul, two_nsmul, add_mul]

private lemma skewPair_skew_mul_sub {s : C} (hs : star s = -s) (x y : C) :
    skewPair (s * x) y - skewPair x (s * y) = 2 • (normPair x y * s) := by
  have hdiff : skewPair (s * x) y - skewPair x (s * y) =
      s * normPair x y + normPair x y * s := by
    have hc₁ := sub_eq_zero.mpr (associator_cycle_left s x (star y))
    have hc₂ := sub_eq_zero.mpr (associator_cycle_left s y (star x))
    simp only [associator_apply] at hc₁ hc₂
    apply sub_eq_zero.mp
    simp only [normPair, skewPair, star_mul, hs, mul_neg, mul_add, add_mul]
    have hcomb : (s * x * star y - -(y * (star x * s)) - (-(x * (star y * s)) - s * y * star x)) -
        (s * (x * star y) + s * (y * star x) + (x * star y * s + y * star x * s)) =
        -(x * star y * s - x * (star y * s) - (s * x * star y - s * (x * star y))) -
        (y * star x * s - y * (star x * s) - (s * y * star x - s * (y * star x))) := by abel
    rw [hcomb, hc₁, hc₂, neg_zero, sub_zero]
  obtain ⟨r, hr⟩ := exists_normPair_eq_smul_one R x y
  have hcomm : s * normPair x y = normPair x y * s := by
    rw [hr, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [hdiff, hcomm, two_nsmul]

end SingleConicFactor

private lemma mul_skewTriple_sub {C : Type*} [NonAssocRing C] [StarRing C] [IsAlternative C]
    {s : C} (hs : star s = -s) (x y w : C) :
    s * skewTriple x y w - skewTriple x y (s * w) =
      (skewPair (s * x) y + skewPair x (s * y)) * w := by
  have h₁ := alt_skew_left_mul_identity s x (star y) w
  have h₂ := alt_skew_left_mul_identity s y (star x) w
  have hdiff := sub_eq_zero.mpr (congrArg₂ (· - ·) h₁ h₂)
  rw [← sub_eq_zero]
  convert hdiff using 1
  simp only [skewTriple, skewPair, star_mul, hs, mul_neg, neg_mul, add_mul, sub_mul, mul_sub,
    mul_add, two_nsmul]
  abel

private lemma skewTriple_skew_mul_add {C : Type*} [NonAssocRing C] [StarRing C]
    [IsAlternative C] {s : C} (hs : star s = -s) (x y w : C) :
    skewTriple (s * x) y w + skewTriple x (s * y) w =
      s * (skewPair x y * w) - skewPair x y * (s * w) := by
  have h₁ := sub_eq_zero.mpr (mul_skewTriple_sub hs x y w)
  have hf₁ := alt_four_term s w (star y) x
  have hf₂ := alt_four_term s w (star x) y
  apply sub_eq_zero.mp
  have hcomb : (skewTriple (s * x) y w + skewTriple x (s * y) w) -
      (s * (skewPair x y * w) - skewPair x y * (s * w)) =
      -(s * skewTriple x y w - skewTriple x y (s * w) -
          (skewPair (s * x) y + skewPair x (s * y)) * w) +
        2 • (s * ((w * star y) * x) - ((s * w) * star y) * x +
          (w * star y) * (s * x) - (w * (star y * s)) * x) -
        2 • (s * ((w * star x) * y) - ((s * w) * star x) * y +
          (w * star x) * (s * y) - (w * (star x * s)) * y) := by
    simp only [skewTriple, star_mul, hs, mul_neg, neg_mul, add_mul, mul_add, mul_sub, two_nsmul]
    abel
  rw [hcomb, h₁, hf₁, hf₂, neg_zero, smul_zero, add_zero, sub_zero]

private lemma tmul_sub_tmul_of_add_eq_two_smul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {p₁ q₁ u₁ : M} {p₂ q₂ u₂ : N}
    (h₁ : p₁ + q₁ = 2 • u₁) (h₂ : p₂ + q₂ = 2 • u₂) :
    p₁ ⊗ₜ[R] p₂ - q₁ ⊗ₜ[R] q₂ = (p₁ - q₁) ⊗ₜ[R] u₂ + u₁ ⊗ₜ[R] (p₂ - q₂) := by
  rw [eq_sub_of_add_eq' h₁, eq_sub_of_add_eq' h₂]
  simp only [two_nsmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  abel

private lemma four_smul_tripleOp_tmul (R : Type*) {A B : Type*} [CommRing R] [StarRing R]
    [TrivialStar R] [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [StarModule R A] [IsConicAlternative R A] [NonAssocRing B] [StarRing B]
    [Module R B] [SMulCommClass R B B] [IsScalarTower R B B] [StarModule R B]
    [IsConicAlternative R B] {x₁ y₁ w₁ : A} {x₂ y₂ w₂ : B} {r₁ r₂ : R}
    (hr₁ : normPair x₁ y₁ = r₁ • (1 : A)) (hr₂ : normPair x₂ y₂ = r₂ • (1 : B)) :
    4 • tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂) =
      (r₁ • w₁) ⊗ₜ[R] (r₂ • w₂) +
        (skewPair x₁ y₁ * w₁) ⊗ₜ[R] (skewPair x₂ y₂ * w₂) +
        (r₁ • w₁) ⊗ₜ[R] skewTriple x₂ y₂ w₂ +
        skewTriple x₁ y₁ w₁ ⊗ₜ[R] (r₂ • w₂) := by
  have hmul₁ : 2 • ((x₁ * star y₁) * w₁) = r₁ • w₁ + skewPair x₁ y₁ * w₁ := by
    have h : 2 • (x₁ * star y₁) = normPair x₁ y₁ + skewPair x₁ y₁ := by
      simp only [normPair, skewPair, two_nsmul]; abel
    calc 2 • ((x₁ * star y₁) * w₁) = (2 • (x₁ * star y₁)) * w₁ := by simp only [two_nsmul, add_mul]
      _ = r₁ • w₁ + skewPair x₁ y₁ * w₁ := by rw [h, hr₁, add_mul, smul_mul_assoc, one_mul]
  have hmul₂ : 2 • ((x₂ * star y₂) * w₂) = r₂ • w₂ + skewPair x₂ y₂ * w₂ := by
    have h : 2 • (x₂ * star y₂) = normPair x₂ y₂ + skewPair x₂ y₂ := by
      simp only [normPair, skewPair, two_nsmul]; abel
    calc 2 • ((x₂ * star y₂) * w₂) = (2 • (x₂ * star y₂)) * w₂ := by simp only [two_nsmul, add_mul]
      _ = r₂ • w₂ + skewPair x₂ y₂ * w₂ := by rw [h, hr₂, add_mul, smul_mul_assoc, one_mul]
  have he₁ := mul_star_mul_add_eq_normPair_mul R x₁ y₁ w₁
  have he₂ := mul_star_mul_add_eq_normPair_mul R x₂ y₂ w₂
  rw [hr₁, smul_mul_assoc, one_mul] at he₁
  rw [hr₂, smul_mul_assoc, one_mul] at he₂
  have hp₁ : 2 • ((w₁ * star y₁) * x₁) = r₁ • w₁ + ((w₁ * star y₁) * x₁ - (w₁ * star x₁) * y₁) := by
    rw [← he₁, two_nsmul]; abel
  have hm₁ : 2 • ((w₁ * star x₁) * y₁) = r₁ • w₁ - ((w₁ * star y₁) * x₁ - (w₁ * star x₁) * y₁) := by
    rw [← he₁, two_nsmul]; abel
  have hp₂ : 2 • ((w₂ * star y₂) * x₂) = r₂ • w₂ + ((w₂ * star y₂) * x₂ - (w₂ * star x₂) * y₂) := by
    rw [← he₂, two_nsmul]; abel
  have hm₂ : 2 • ((w₂ * star x₂) * y₂) = r₂ • w₂ - ((w₂ * star y₂) * x₂ - (w₂ * star x₂) * y₂) := by
    rw [← he₂, two_nsmul]; abel
  have h4 : ∀ (a : A) (b : B), 4 • (a ⊗ₜ[R] b) = (2 • a) ⊗ₜ[R] (2 • b) := fun a b ↦ by
    change (2 + 2) • (a ⊗ₜ[R] b) = _
    simp only [add_nsmul, two_nsmul, TensorProduct.add_tmul, TensorProduct.tmul_add]
  have hstar_tmul : ∀ (a : A) (b : B), star (a ⊗ₜ[R] b) = star a ⊗ₜ[R] star b := fun _ _ ↦ rfl
  simp only [tripleOp_apply, hstar_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_sub, smul_add,
    h4, hmul₁, hmul₂, hp₁, hp₂, hm₁, hm₂, skewTriple]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

private lemma lie_leftOp_tmul_skew_tripleOp {R A B : Type*} [CommRing R] [Invertible (2 : R)]
    [StarRing R] [TrivialStar R] [NonAssocRing A] [StarRing A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] [StarModule R A] [IsConicAlternative R A] [NonAssocRing B] [StarRing B]
    [Module R B] [SMulCommClass R B B] [IsScalarTower R B B] [StarModule R B]
    [IsConicAlternative R B] {s₁ : A} {s₂ : B} (hs₁ : star s₁ = -s₁) (hs₂ : star s₂ = -s₂)
    (x y : A ⊗[R] B) :
    ⁅leftOp R (s₁ ⊗ₜ[R] s₂), tripleOp R x y⁆ =
      tripleOp R (leftOp R (s₁ ⊗ₜ[R] s₂) x) y -
        tripleOp R x (leftOp R (star (s₁ ⊗ₜ[R] s₂)) y) := by
  have hst : star (s₁ ⊗ₜ[R] s₂) = s₁ ⊗ₜ[R] s₂ := by
    change star s₁ ⊗ₜ[R] star s₂ = _; rw [hs₁, hs₂, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      neg_neg]
  have hlop : ∀ u : A ⊗[R] B, leftOp R (s₁ ⊗ₜ[R] s₂) u = (s₁ ⊗ₜ[R] s₂) * u := fun u ↦ by
    rw [leftOp_apply, hst, sub_self, mul_zero, add_zero]
  refine TensorProduct.inductionOn x
    (fun x₁ x₂ ↦ TensorProduct.inductionOn y
      (fun y₁ y₂ ↦ ?_)
      (fun _ _ hu hv ↦ lie_leftOp_tripleOp_add_right hu hv))
    (fun _ _ hu hv ↦ lie_leftOp_tripleOp_add_left hu hv)
  apply TensorProduct.ext'; intro w₁ w₂
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, hst, hlop,
    Algebra.TensorProduct.tmul_mul_tmul]
  obtain ⟨r₁, hr₁⟩ := exists_normPair_eq_smul_one R x₁ y₁
  obtain ⟨r₂, hr₂⟩ := exists_normPair_eq_smul_one R x₂ y₂
  obtain ⟨p₁, hp₁⟩ := exists_normPair_eq_smul_one R (s₁ * x₁) y₁
  obtain ⟨p₂, hp₂⟩ := exists_normPair_eq_smul_one R (s₂ * x₂) y₂
  have hq₁ : normPair x₁ (s₁ * y₁) = (-p₁) • (1 : A) := by
    rw [eq_neg_of_add_eq_zero_right (normPair_skew_mul_add R hs₁ x₁ y₁), hp₁, neg_smul]
  have hq₂ : normPair x₂ (s₂ * y₂) = (-p₂) • (1 : B) := by
    rw [eq_neg_of_add_eq_zero_right (normPair_skew_mul_add R hs₂ x₂ y₂), hp₂, neg_smul]
  suffices h4 : 4 • ((s₁ ⊗ₜ[R] s₂) * tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂) -
      tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) ((s₁ * w₁) ⊗ₜ[R] (s₂ * w₂))) =
      4 • (tripleOp R ((s₁ * x₁) ⊗ₜ[R] (s₂ * x₂)) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂) -
        tripleOp R (x₁ ⊗ₜ[R] x₂) ((s₁ * y₁) ⊗ₜ[R] (s₂ * y₂)) (w₁ ⊗ₜ[R] w₂)) by
    have h4R : ∀ z : A ⊗[R] B, 4 • z = ((2 : R) * (2 : R)) • z := fun z ↦ by
      change (2 + 2) • z = _
      rw [add_nsmul, two_nsmul, mul_smul, two_smul R ((2 : R) • z), two_smul R z]
    have hinv4 : (⅟(2 : R) * ⅟(2 : R)) * ((2 : R) * (2 : R)) = 1 := by
      calc (⅟(2 : R) * ⅟(2 : R)) * (2 * 2) = ⅟(2 : R) * (⅟(2 : R) * 2) * 2 := by ring
        _ = 1 := by rw [invOf_mul_self, mul_one, invOf_mul_self]
    have hsub := sub_eq_zero.mpr h4
    rw [← smul_sub, h4R] at hsub
    have hd :
        ((s₁ ⊗ₜ[R] s₂) * tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂) -
          tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) ((s₁ * w₁) ⊗ₜ[R] (s₂ * w₂))) -
        (tripleOp R ((s₁ * x₁) ⊗ₜ[R] (s₂ * x₂)) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂) -
          tripleOp R (x₁ ⊗ₜ[R] x₂) ((s₁ * y₁) ⊗ₜ[R] (s₂ * y₂)) (w₁ ⊗ₜ[R] w₂)) = 0 := by
      simpa only [smul_smul, hinv4, one_smul, smul_zero] using
        congrArg ((⅟(2 : R) * ⅟(2 : R)) • ·) hsub
    exact sub_eq_zero.mp hd
  have hmul4 : 4 • ((s₁ ⊗ₜ[R] s₂) * tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂)) =
      (s₁ ⊗ₜ[R] s₂) * (4 • tripleOp R (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (w₁ ⊗ₜ[R] w₂)) := by
    change (2 + 2) • (_ * _) = _ * ((2 + 2) • _)
    simp only [add_nsmul, two_nsmul, mul_add]
  rw [smul_sub, smul_sub, hmul4, four_smul_tripleOp_tmul R hr₁ hr₂,
    four_smul_tripleOp_tmul R hr₁ hr₂, four_smul_tripleOp_tmul R hp₁ hp₂,
    four_smul_tripleOp_tmul R hq₁ hq₂]
  simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_smul_comm, neg_smul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  have hBsum₁ : s₁ * (skewPair x₁ y₁ * w₁) + skewPair x₁ y₁ * (s₁ * w₁) = 2 • (p₁ • w₁) := by
    simpa only [hp₁, smul_mul_assoc, one_mul] using mul_skewPair_mul_add R hs₁ x₁ y₁ w₁
  have hBsum₂ : s₂ * (skewPair x₂ y₂ * w₂) + skewPair x₂ y₂ * (s₂ * w₂) = 2 • (p₂ • w₂) := by
    simpa only [hp₂, smul_mul_assoc, one_mul] using mul_skewPair_mul_add R hs₂ x₂ y₂ w₂
  have hBtmul := eq_add_of_sub_eq (tmul_sub_tmul_of_add_eq_two_smul (R := R) hBsum₁ hBsum₂)
  have hBdiff₁ : skewPair (s₁ * x₁) y₁ * w₁ + -(skewPair x₁ (s₁ * y₁) * w₁) =
      2 • (r₁ • (s₁ * w₁)) := by
    have h := congrArg (· * w₁) (skewPair_skew_mul_sub R hs₁ x₁ y₁)
    rw [sub_mul] at h
    simp only [hr₁, smul_mul_assoc, one_mul, two_nsmul, add_mul, sub_eq_add_neg] at h ⊢
    exact h
  have hBdiff₂ : skewPair (s₂ * x₂) y₂ * w₂ + -(skewPair x₂ (s₂ * y₂) * w₂) =
      2 • (r₂ • (s₂ * w₂)) := by
    have h := congrArg (· * w₂) (skewPair_skew_mul_sub R hs₂ x₂ y₂)
    rw [sub_mul] at h
    simp only [hr₂, smul_mul_assoc, one_mul, two_nsmul, add_mul, sub_eq_add_neg] at h ⊢
    exact h
  have hB'tmul : (skewPair (s₁ * x₁) y₁ * w₁) ⊗ₜ[R] (skewPair (s₂ * x₂) y₂ * w₂) =
      ((skewPair (s₁ * x₁) y₁ + skewPair x₁ (s₁ * y₁)) * w₁) ⊗ₜ[R] (r₂ • (s₂ * w₂)) +
        (r₁ • (s₁ * w₁)) ⊗ₜ[R] ((skewPair (s₂ * x₂) y₂ + skewPair x₂ (s₂ * y₂)) * w₂) +
        (skewPair x₁ (s₁ * y₁) * w₁) ⊗ₜ[R] (skewPair x₂ (s₂ * y₂) * w₂) := by
    have h := tmul_sub_tmul_of_add_eq_two_smul (R := R) hBdiff₁ hBdiff₂
    simpa only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, sub_neg_eq_add,
      add_mul] using eq_add_of_sub_eq h
  have hsubD₁ : (r₁ • (s₁ * w₁)) ⊗ₜ[R] (s₂ * skewTriple x₂ y₂ w₂) =
      (r₁ • (s₁ * w₁)) ⊗ₜ[R] ((skewPair (s₂ * x₂) y₂ + skewPair x₂ (s₂ * y₂)) * w₂) +
        (r₁ • (s₁ * w₁)) ⊗ₜ[R] skewTriple x₂ y₂ (s₂ * w₂) :=
    eq_add_of_sub_eq <| by rw [← TensorProduct.tmul_sub, mul_skewTriple_sub hs₂ x₂ y₂ w₂]
  have hsubD₂ : (s₁ * skewTriple x₁ y₁ w₁) ⊗ₜ[R] (r₂ • (s₂ * w₂)) =
      ((skewPair (s₁ * x₁) y₁ + skewPair x₁ (s₁ * y₁)) * w₁) ⊗ₜ[R] (r₂ • (s₂ * w₂)) +
        skewTriple x₁ y₁ (s₁ * w₁) ⊗ₜ[R] (r₂ • (s₂ * w₂)) :=
    eq_add_of_sub_eq <| by rw [← TensorProduct.sub_tmul, mul_skewTriple_sub hs₁ x₁ y₁ w₁]
  have haddD'₁ : (p₁ • w₁) ⊗ₜ[R] skewTriple (s₂ * x₂) y₂ w₂ =
      (p₁ • w₁) ⊗ₜ[R] (s₂ * (skewPair x₂ y₂ * w₂) - skewPair x₂ y₂ * (s₂ * w₂)) -
        (p₁ • w₁) ⊗ₜ[R] skewTriple x₂ (s₂ * y₂) w₂ :=
    eq_sub_of_add_eq <| by rw [← TensorProduct.tmul_add, skewTriple_skew_mul_add hs₂ x₂ y₂ w₂]
  have haddD'₂ : skewTriple (s₁ * x₁) y₁ w₁ ⊗ₜ[R] (p₂ • w₂) =
      (s₁ * (skewPair x₁ y₁ * w₁) - skewPair x₁ y₁ * (s₁ * w₁)) ⊗ₜ[R] (p₂ • w₂) -
        skewTriple x₁ (s₁ * y₁) w₁ ⊗ₜ[R] (p₂ • w₂) :=
    eq_sub_of_add_eq <| by rw [← TensorProduct.add_tmul, skewTriple_skew_mul_add hs₁ x₁ y₁ w₁]
  rw [hBtmul, hB'tmul, hsubD₁, hsubD₂, haddD'₁, haddD'₂]
  abel

end ConicSkewBothFactors

/-- **Structurability of conic alternative tensor products** (Allison): over any commutative ring
`R` with `2` invertible and trivial involution, the tensor product `A ⊗[R] B` of any two conic
alternative `R`-algebras is structurable. -/
theorem isStructurable_tensorProduct_of_isConicAlternative (R A B : Type*) [CommRing R]
    [Invertible (2 : R)] [StarRing R] [TrivialStar R] [NonAssocRing A] [StarRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] [StarModule R A] [IsConicAlternative R A]
    [NonAssocRing B] [StarRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
    [StarModule R B] [IsConicAlternative R B] : IsStructurable R (A ⊗[R] B) where
  lie_leftOp_tripleOp x y z := by
    revert x y
    refine TensorProduct.inductionOn z
      (fun z₁ z₂ x y ↦ ?_)
      (fun u v hu hv x y ↦ lie_leftOp_tripleOp_add hu hv x y)
    obtain ⟨c₁, s₁, hs₁, rfl⟩ := eq_smul_one_add_skew (R := R) z₁
    obtain ⟨c₂, s₂, hs₂, rfl⟩ := eq_smul_one_add_skew (R := R) z₂
    have hexp : (c₁ • (1 : A) + s₁) ⊗ₜ[R] (c₂ • (1 : B) + s₂) =
        ((c₁ * c₂) • (1 : A ⊗[R] B) + ((c₂ • s₁) ⊗ₜ[R] (1 : B))) +
          (((1 : A) ⊗ₜ[R] (c₁ • s₂)) + s₁ ⊗ₜ[R] s₂) := by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_smul, Algebra.TensorProduct.one_def,
        mul_comm c₂ c₁]
    have hc₂s₁ : star (c₂ • s₁) = -(c₂ • s₁) := by rw [IsLinearStar.star_smul, hs₁, smul_neg]
    have hc₁s₂ : star (c₁ • s₂) = -(c₁ • s₂) := by rw [IsLinearStar.star_smul, hs₂, smul_neg]
    rw [hexp]
    exact lie_leftOp_tripleOp_add
      (lie_leftOp_tripleOp_add
        (lie_leftOp_tripleOp_smul_one (c₁ * c₂))
        (lie_leftOp_tmul_one_tripleOp hc₂s₁))
      (lie_leftOp_tripleOp_add
        (lie_leftOp_one_tmul_tripleOp hc₁s₂)
        (lie_leftOp_tmul_skew_tripleOp hs₁ hs₂))
      x y

/-- **Structurability of composition tensor products** (Allison): over any commutative ring `R`
with `2` invertible and trivial involution, the tensor product `G₁ ⊗[R] G₂` of any two composition
`R`-algebras is structurable. -/
theorem isStructurable_tensorProduct_of_isCompositionAlgebra (R G₁ G₂ : Type*) [CommRing R]
    [Invertible (2 : R)] [StarRing R] [TrivialStar R] [NonAssocRing G₁] [StarRing G₁]
    [Module R G₁] [SMulCommClass R G₁ G₁] [IsScalarTower R G₁ G₁] [StarModule R G₁]
    [IsCompositionAlgebra R G₁] [NonAssocRing G₂] [StarRing G₂] [Module R G₂]
    [SMulCommClass R G₂ G₂] [IsScalarTower R G₂ G₂] [StarModule R G₂]
    [IsCompositionAlgebra R G₂] : IsStructurable R (G₁ ⊗[R] G₂) :=
  isStructurable_tensorProduct_of_isConicAlternative R G₁ G₂

/-- Over any commutative ring `R` with `2` invertible and trivial involution, the 64-dimensional
bi-octonion algebra `TauCeti.CayleyDickson ℍ[R] ⊗[R] TauCeti.CayleyDickson ℍ[R]` is structurable. -/
theorem isStructurable_cayleyDickson_tensor_cayleyDickson (R : Type*) [CommRing R]
    [Invertible (2 : R)] [StarRing R] [TrivialStar R] :
    IsStructurable R (TauCeti.CayleyDickson ℍ[R] ⊗[R] TauCeti.CayleyDickson ℍ[R]) :=
  isStructurable_tensorProduct_of_isCompositionAlgebra R _ _

end ConicTensorStructurable

/-! ### 5. Nontrivial positive and negative witnesses over `ℚ` -/

section Witnesses

/-- Positive witness: `ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]` is nontrivial (`(1 : ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) ≠ 0`). -/
instance instNontrivialQuaternionRatTensorQuaternionRat : Nontrivial (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun q ↦ q.re)
    (congrArg (sliceRight (QuaternionAlgebra.reₗ (-1 : ℚ) 0 (-1))) h)
  simp [Algebra.TensorProduct.one_def] at h1

/-- `ℍ[ℚ]` is a noncommutative composition algebra over `ℚ` (`i * j ≠ j * i`). -/
theorem not_commutative_quaternionRat :
    ¬ Std.Commutative ((· * ·) : ℍ[ℚ] → ℍ[ℚ] → ℍ[ℚ]) := by
  intro hcomm
  let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
  let qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
  have h := congrArg QuaternionAlgebra.imK (hcomm.comm qi qj)
  norm_num [qi, qj] at h

/-- Positive structurable composition-tensor witness: `ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]` is nontrivial and
structurable over `ℚ`, with both factors `IsCompositionAlgebra ℚ ℍ[ℚ]` and noncommutative. -/
theorem exists_nontrivial_structurable_composition_tensor :
    Nontrivial (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) ∧ IsStructurable ℚ (ℍ[ℚ] ⊗[ℚ] ℍ[ℚ]) ∧
      IsCompositionAlgebra ℚ ℍ[ℚ] ∧ ¬ Std.Commutative ((· * ·) : ℍ[ℚ] → ℍ[ℚ] → ℍ[ℚ]) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  exact ⟨inferInstance, inferInstance, inferInstance, not_commutative_quaternionRat⟩

/-- The Cayley--Dickson octonion algebra `TauCeti.CayleyDickson ℍ[ℚ]` is a composition algebra
over `ℚ` that is genuinely nonassociative. -/
theorem not_associative_cayleyDicksonQuaternionRat :
    IsCompositionAlgebra ℚ (TauCeti.CayleyDickson ℍ[ℚ]) ∧
      ¬ Std.Associative
        ((· * ·) : TauCeti.CayleyDickson ℍ[ℚ] → TauCeti.CayleyDickson ℍ[ℚ] → _) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨inferInstance, fun hassoc ↦ ?_⟩
  let e1 : TauCeti.CayleyDickson ℍ[ℚ] := ⟨⟨0, 1, 0, 0⟩, 0⟩
  let e2 : TauCeti.CayleyDickson ℍ[ℚ] := ⟨⟨0, 0, 1, 0⟩, 0⟩
  let e4 : TauCeti.CayleyDickson ℍ[ℚ] := ⟨0, 1⟩
  have h := congrArg (fun z : TauCeti.CayleyDickson ℍ[ℚ] ↦ z.snd.imK) (hassoc.assoc e1 e2 e4)
  norm_num [e1, e2, e4] at h

/-- Negative witness: `Matrix (Fin 2) (Fin 2) ℚ` equipped with its transpose `StarRing` structure
is NOT conic alternative over `ℚ` (since `diag(1, 0) + star (diag(1, 0)) = diag(2, 0)` is not a
scalar multiple of the identity matrix). -/
theorem not_isConicAlternative_matrixRat2 :
    ¬ IsConicAlternative ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hconic
  let e00 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  obtain ⟨t, ht⟩ := hconic.exists_trace e00
  have h00 := congrFun (congrFun ht 0) 0
  have h11 := congrFun (congrFun ht 1) 1
  simp only [Matrix.add_apply, Matrix.star_apply, star_trivial, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e00] at h00 h11
  norm_num at h00 h11
  linarith

/-- Negative witness: `Matrix (Fin 2) (Fin 2) ℚ` equipped with its transpose `StarRing` structure
is NOT a composition algebra over `ℚ`. -/
theorem not_isCompositionAlgebra_matrixRat2 :
    ¬ IsCompositionAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  fun h ↦ not_isConicAlternative_matrixRat2 h.toIsConicAlternative

end Witnesses

end StructurableAlgebra
