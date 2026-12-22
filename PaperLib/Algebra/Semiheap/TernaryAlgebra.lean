module

public import PaperLib.Algebra.Semiheap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ternary Algebras over Semirings and Commutative Semirings

This module develops linear ternary multiplicative structures (`TernaryAlgebra`), their zero,
negation, subtraction, finite-sum, and scalar calculus, left/middle/right multiplication linear
maps, biunit scaling theorems over commutative semirings and fields, bundled morphisms and
isomorphisms (`TernaryAlgHom`, `TernaryAlgEquiv`), bundled subobjects (`SubternaryAlgebra`), and
canonical realizations via commutative associative algebras (`AssocTernaryAlg`), star algebras
over trivial-star scalars (`StarTernaryAlg`), and rectangular transpose matrices
(`TransposeTernaryMatrix`) together with orthogonal biunit and non-biunit witnesses.

## Main declarations

- `TernaryAlgebra`: `Prop` mixin asserting `R`-trilinearity over `[Semiheap A]`.
- `TernaryAlgebra.add_left`, `TernaryAlgebra.add_mid`, `TernaryAlgebra.add_right`,
  `TernaryAlgebra.smul_left`, `TernaryAlgebra.smul_mid`, `TernaryAlgebra.smul_right`,
  `TernaryAlgebra.zero_left`, `TernaryAlgebra.zero_mid`, `TernaryAlgebra.zero_right`,
  `TernaryAlgebra.neg_left`, `TernaryAlgebra.neg_mid`, `TernaryAlgebra.neg_right`,
  `TernaryAlgebra.sub_left`, `TernaryAlgebra.sub_mid`, `TernaryAlgebra.sub_right`,
  `TernaryAlgebra.sum_left`, `TernaryAlgebra.sum_mid`, `TernaryAlgebra.sum_right`,
  `TernaryAlgebra.br_smul_triple`: linearity, zero, negation, subtraction, finite-sum, and
  triple scalar laws.
- `TernaryAlgebra.brLeftLinearMap`, `TernaryAlgebra.brMidLinearMap`,
  `TernaryAlgebra.brRightLinearMap`: induced `R`-linear endomorphisms in each slot.
- `TernaryAlgebra.isRightBiunit_smul_of_br_self_eq_smul`,
  `TernaryAlgebra.isRightBiunit_smul_of_br_self_eq_smul_pow`,
  `TernaryAlgebra.isRightBiunit_smul_of_br_self_eq_smul_field`,
  `TernaryAlgebra.isRightBiunit_smul_of_br_self_eq_smul_div`,
  `TernaryAlgebra.isLeftBiunit_smul_of_br_self_eq_smul`,
  `TernaryAlgebra.isLeftBiunit_smul_of_br_self_eq_smul_pow`,
  `TernaryAlgebra.isLeftBiunit_smul_of_br_self_eq_smul_field`,
  `TernaryAlgebra.isLeftBiunit_smul_of_br_self_eq_smul_div`: biunit scaling theorems.
- `TernaryAlgHom`, `TernaryAlgEquiv`, `TernarMemClass`, `SubternaryAlgebra`: bundled
  morphisms, isomorphisms preserving biunits, and closed subobjects carrying an induced
  `TernaryAlgebra` structure.
- `AssocTernaryAlg`, `StarTernaryAlg`, `TransposeTernaryMatrix`,
  `TransposeTernaryMatrix.isRightBiunit_of_transpose_mul_eq_one`,
  `TransposeTernaryMatrix.isLeftBiunit_of_mul_transpose_eq_one`,
  `TransposeTernaryMatrix.isBiunit_iff`,
  `TransposeTernaryMatrix.exists_biunit_and_not_biunit`,
  `SubternaryAlgebra.exists_nontrivial_proper_subternaryAlgebra`,
  `TernaryAlgebra.exists_assoc_and_star_ternaryAlg_hom_witness`: canonical ternary algebra
  constructions, orthogonal matrix biunit criteria, and concrete witnesses.

## References

* Viktor Abramov, *Biunits of ternary algebra of hypermatrices*, arXiv:2405.17907 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section CoreClass

open Ternar

/-- A **ternary algebra** over a semiring `R` is an `R`-module `A` carrying a `Semiheap A`
multiplication `Ternar.br` that is `R`-trilinear in all three arguments. -/
class TernaryAlgebra (R : Type*) (A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    [Semiheap A] : Prop where
  /-- Additivity of ternary multiplication in the first argument. -/
  add_left' (a₁ a₂ b c : A) : br (a₁ + a₂) b c = br a₁ b c + br a₂ b c
  /-- Additivity of ternary multiplication in the middle argument. -/
  add_mid' (a b₁ b₂ c : A) : br a (b₁ + b₂) c = br a b₁ c + br a b₂ c
  /-- Additivity of ternary multiplication in the third argument. -/
  add_right' (a b c₁ c₂ : A) : br a b (c₁ + c₂) = br a b c₁ + br a b c₂
  /-- Scalar compatibility in the first argument. -/
  smul_left' (r : R) (a b c : A) : br (r • a) b c = r • br a b c
  /-- Scalar compatibility in the middle argument. -/
  smul_mid' (r : R) (a b c : A) : br a (r • b) c = r • br a b c
  /-- Scalar compatibility in the third argument. -/
  smul_right' (r : R) (a b c : A) : br a b (r • c) = r • br a b c

end CoreClass

namespace TernaryAlgebra

open Ternar

section SemiringLaws

section
variable (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [Semiheap A]
  [TernaryAlgebra R A]
include R

/-- Additivity of ternary multiplication in the first argument. -/
theorem add_left (a₁ a₂ b c : A) : br (a₁ + a₂) b c = br a₁ b c + br a₂ b c :=
  TernaryAlgebra.add_left' R a₁ a₂ b c

/-- Additivity of ternary multiplication in the middle argument. -/
theorem add_mid (a b₁ b₂ c : A) : br a (b₁ + b₂) c = br a b₁ c + br a b₂ c :=
  TernaryAlgebra.add_mid' R a b₁ b₂ c

/-- Additivity of ternary multiplication in the third argument. -/
theorem add_right (a b c₁ c₂ : A) : br a b (c₁ + c₂) = br a b c₁ + br a b c₂ :=
  TernaryAlgebra.add_right' R a b c₁ c₂

/-- Zero annihilation in the first argument of ternary multiplication. -/
theorem zero_left (b c : A) : br (0 : A) b c = 0 := by
  have h : br (0 : A) b c = (0 : R) • br (0 : A) b c := by
    rw [← TernaryAlgebra.smul_left', zero_smul]
  simpa only [zero_smul] using h

/-- Zero annihilation in the middle argument of ternary multiplication. -/
theorem zero_mid (a c : A) : br a (0 : A) c = 0 := by
  have h : br a (0 : A) c = (0 : R) • br a (0 : A) c := by
    rw [← TernaryAlgebra.smul_mid', zero_smul]
  simpa only [zero_smul] using h

/-- Zero annihilation in the third argument of ternary multiplication. -/
theorem zero_right (a b : A) : br a b (0 : A) = 0 := by
  have h : br a b (0 : A) = (0 : R) • br a b (0 : A) := by
    rw [← TernaryAlgebra.smul_right', zero_smul]
  simpa only [zero_smul] using h

end

/-- Scalar compatibility in the first argument. -/
theorem smul_left {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [Semiheap A]
    [TernaryAlgebra R A] (r : R) (a b c : A) : br (r • a) b c = r • br a b c :=
  TernaryAlgebra.smul_left' r a b c

/-- Scalar compatibility in the middle argument. -/
theorem smul_mid {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [Semiheap A]
    [TernaryAlgebra R A] (r : R) (a b c : A) : br a (r • b) c = r • br a b c :=
  TernaryAlgebra.smul_mid' r a b c

/-- Scalar compatibility in the third argument. -/
theorem smul_right {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [Semiheap A]
    [TernaryAlgebra R A] (r : R) (a b c : A) : br a b (r • c) = r • br a b c :=
  TernaryAlgebra.smul_right' r a b c

section
variable (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [Semiheap A]
  [TernaryAlgebra R A]
include R

/-- The `R`-linear endomorphism `a ↦ [a, b, c]` obtained by fixing the middle and right slots. -/
def brLeftLinearMap (b c : A) : A →ₗ[R] A where
  toFun a := br a b c
  map_add' a₁ a₂ := add_left R a₁ a₂ b c
  map_smul' r a := smul_left r a b c

/-- Evaluation of `TernaryAlgebra.brLeftLinearMap`. -/
@[simp, grind =] theorem brLeftLinearMap_apply (b c a : A) :
    brLeftLinearMap R b c a = br a b c := rfl

/-- The `R`-linear endomorphism `b ↦ [a, b, c]` obtained by fixing the outer two slots. -/
def brMidLinearMap (a c : A) : A →ₗ[R] A where
  toFun b := br a b c
  map_add' b₁ b₂ := add_mid R a b₁ b₂ c
  map_smul' r b := smul_mid r a b c

/-- Evaluation of `TernaryAlgebra.brMidLinearMap`. -/
@[simp, grind =] theorem brMidLinearMap_apply (a c b : A) :
    brMidLinearMap R a c b = br a b c := rfl

/-- The `R`-linear endomorphism `c ↦ [a, b, c]` obtained by fixing the left two slots. -/
def brRightLinearMap (a b : A) : A →ₗ[R] A where
  toFun c := br a b c
  map_add' c₁ c₂ := add_right R a b c₁ c₂
  map_smul' r c := smul_right r a b c

/-- Evaluation of `TernaryAlgebra.brRightLinearMap`. -/
@[simp, grind =] theorem brRightLinearMap_apply (a b c : A) :
    brRightLinearMap R a b c = br a b c := rfl

/-- Finite sums distribute through the first argument of ternary multiplication. -/
theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (b c : A) :
    br (∑ i ∈ s, f i) b c = ∑ i ∈ s, br (f i) b c :=
  map_sum (brLeftLinearMap R b c) f s

/-- Finite sums distribute through the middle argument of ternary multiplication. -/
theorem sum_mid {ι : Type*} (a : A) (s : Finset ι) (f : ι → A) (c : A) :
    br a (∑ i ∈ s, f i) c = ∑ i ∈ s, br a (f i) c :=
  map_sum (brMidLinearMap R a c) f s

/-- Finite sums distribute through the third argument of ternary multiplication. -/
theorem sum_right {ι : Type*} (a b : A) (s : Finset ι) (f : ι → A) :
    br a b (∑ i ∈ s, f i) = ∑ i ∈ s, br a b (f i) :=
  map_sum (brRightLinearMap R a b) f s

end

end SemiringLaws

section RingLaws

variable (R : Type*) {A : Type*} [Ring R] [AddCommGroup A] [Module R A] [Semiheap A]
  [TernaryAlgebra R A]
include R

/-- Negation pulls out of the first argument of ternary multiplication. -/
theorem neg_left (a b c : A) : br (-a) b c = -br a b c :=
  (brLeftLinearMap R b c).map_neg a

/-- Negation pulls out of the middle argument of ternary multiplication. -/
theorem neg_mid (a b c : A) : br a (-b) c = -br a b c :=
  (brMidLinearMap R a c).map_neg b

/-- Negation pulls out of the third argument of ternary multiplication. -/
theorem neg_right (a b c : A) : br a b (-c) = -br a b c :=
  (brRightLinearMap R a b).map_neg c

/-- Subtraction distributes through the first argument of ternary multiplication. -/
theorem sub_left (a₁ a₂ b c : A) : br (a₁ - a₂) b c = br a₁ b c - br a₂ b c :=
  (brLeftLinearMap R b c).map_sub a₁ a₂

/-- Subtraction distributes through the middle argument of ternary multiplication. -/
theorem sub_mid (a b₁ b₂ c : A) : br a (b₁ - b₂) c = br a b₁ c - br a b₂ c :=
  (brMidLinearMap R a c).map_sub b₁ b₂

/-- Subtraction distributes through the third argument of ternary multiplication. -/
theorem sub_right (a b c₁ c₂ : A) : br a b (c₁ - c₂) = br a b c₁ - br a b c₂ :=
  (brRightLinearMap R a b).map_sub c₁ c₂

end RingLaws

section CommSemiringScaling

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Semiheap A]
  [TernaryAlgebra R A]

/-- Simultaneous scalar extraction across all three arguments over a commutative semiring:
`[r • a, s • b, t • c] = (r * s * t) • [a, b, c]`. -/
theorem br_smul_triple (r s t : R) (a b c : A) :
    br (r • a) (s • b) (t • c) = (r * s * t) • br a b c := by
  rw [smul_left, smul_mid, smul_right, smul_smul, smul_smul, mul_assoc]

/-- **Biunit right scaling** over a commutative semiring: if `[a, u, u] = μ • a` for all `a` and
`c * c * μ = 1`, then `c • u` is a right biunit. -/
theorem isRightBiunit_smul_of_br_self_eq_smul {u : A} {μ c : R}
    (hu : ∀ a : A, br a u u = μ • a) (hc : c * c * μ = 1) :
    Semiheap.IsRightBiunit (c • u) := by
  intro a
  rw [smul_mid, smul_right, hu, smul_smul, smul_smul, hc, one_smul]

/-- **Biunit right scaling** (squared-scalar form) over a commutative semiring: if
`[a, u, u] = μ • a` for all `a` and `c ^ 2 * μ = 1`, then `c • u` is a right biunit. -/
theorem isRightBiunit_smul_of_br_self_eq_smul_pow {u : A} {μ c : R}
    (hu : ∀ a : A, br a u u = μ • a) (hc : c ^ 2 * μ = 1) :
    Semiheap.IsRightBiunit (c • u) :=
  isRightBiunit_smul_of_br_self_eq_smul hu (by simpa only [sq] using hc)

/-- **Biunit left scaling** over a commutative semiring: if `[u, u, a] = μ • a` for all `a` and
`c * c * μ = 1`, then `c • u` is a left biunit. -/
theorem isLeftBiunit_smul_of_br_self_eq_smul {u : A} {μ c : R}
    (hu : ∀ a : A, br u u a = μ • a) (hc : c * c * μ = 1) :
    Semiheap.IsLeftBiunit (c • u) := by
  intro a
  rw [smul_left, smul_mid, hu, smul_smul, smul_smul, hc, one_smul]

/-- **Biunit left scaling** (squared-scalar form) over a commutative semiring: if
`[u, u, a] = μ • a` for all `a` and `c ^ 2 * μ = 1`, then `c • u` is a left biunit. -/
theorem isLeftBiunit_smul_of_br_self_eq_smul_pow {u : A} {μ c : R}
    (hu : ∀ a : A, br u u a = μ • a) (hc : c ^ 2 * μ = 1) :
    Semiheap.IsLeftBiunit (c • u) :=
  isLeftBiunit_smul_of_br_self_eq_smul hu (by simpa only [sq] using hc)

end CommSemiringScaling

section FieldScaling

variable {K A : Type*} [Field K] [AddCommMonoid A] [Module K A] [Semiheap A] [TernaryAlgebra K A]

/-- **Biunit right scaling** over a field: if `[a, u, u] = μ • a` for all `a` with `μ ≠ 0` and
`c ^ 2 = μ⁻¹`, then `c • u` is a right biunit. -/
theorem isRightBiunit_smul_of_br_self_eq_smul_field {u : A} {μ c : K}
    (hu : ∀ a : A, br a u u = μ • a) (hμ : μ ≠ 0) (hc : c ^ 2 = μ⁻¹) :
    Semiheap.IsRightBiunit (c • u) :=
  isRightBiunit_smul_of_br_self_eq_smul_pow hu (by rw [hc, inv_mul_cancel₀ hμ])

/-- **Biunit right scaling** over a field (division form): if `[a, u, u] = μ • a` for all `a` with
`μ ≠ 0` and `c ^ 2 = 1 / μ`, then `c • u` is a right biunit. -/
theorem isRightBiunit_smul_of_br_self_eq_smul_div {u : A} {μ c : K}
    (hu : ∀ a : A, br a u u = μ • a) (hμ : μ ≠ 0) (hc : c ^ 2 = 1 / μ) :
    Semiheap.IsRightBiunit (c • u) :=
  isRightBiunit_smul_of_br_self_eq_smul_field hu hμ (by simpa only [one_div] using hc)

/-- **Biunit left scaling** over a field: if `[u, u, a] = μ • a` for all `a` with `μ ≠ 0` and
`c ^ 2 = μ⁻¹`, then `c • u` is a left biunit. -/
theorem isLeftBiunit_smul_of_br_self_eq_smul_field {u : A} {μ c : K}
    (hu : ∀ a : A, br u u a = μ • a) (hμ : μ ≠ 0) (hc : c ^ 2 = μ⁻¹) :
    Semiheap.IsLeftBiunit (c • u) :=
  isLeftBiunit_smul_of_br_self_eq_smul_pow hu (by rw [hc, inv_mul_cancel₀ hμ])

/-- **Biunit left scaling** over a field (division form): if `[u, u, a] = μ • a` for all `a` with
`μ ≠ 0` and `c ^ 2 = 1 / μ`, then `c • u` is a left biunit. -/
theorem isLeftBiunit_smul_of_br_self_eq_smul_div {u : A} {μ c : K}
    (hu : ∀ a : A, br u u a = μ • a) (hμ : μ ≠ 0) (hc : c ^ 2 = 1 / μ) :
    Semiheap.IsLeftBiunit (c • u) :=
  isLeftBiunit_smul_of_br_self_eq_smul_field hu hμ (by simpa only [one_div] using hc)

end FieldScaling

end TernaryAlgebra

section MorphismsAndSubobjects

/-- Bundled `R`-linear homomorphism `f : A → B` preserving the ternary multiplication
`Ternar.br`. -/
structure TernaryAlgHom (R A B : Type*) [Semiring R]
    [AddCommMonoid A] [Module R A] [Ternar A]
    [AddCommMonoid B] [Module R B] [Ternar B] extends A →ₗ[R] B where
  /-- Preservation of ternary multiplication. -/
  map_br' : ∀ a b c : A,
    toFun (Ternar.br a b c) = Ternar.br (toFun a) (toFun b) (toFun c)

/-- The underlying `R`-linear map of a `TernaryAlgHom`. -/
add_decl_doc TernaryAlgHom.toLinearMap

namespace TernaryAlgHom

variable {R A B C : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A] [Ternar A]
  [AddCommMonoid B] [Module R B] [Ternar B]
  [AddCommMonoid C] [Module R C] [Ternar C]

attribute [coe] TernaryAlgHom.toLinearMap

/-- Coercion from `TernaryAlgHom R A B` to `A →ₗ[R] B`. -/
instance instCoeOutLinearMap : CoeOut (TernaryAlgHom R A B) (A →ₗ[R] B) :=
  ⟨TernaryAlgHom.toLinearMap⟩

/-- `FunLike` instance on `TernaryAlgHom R A B`. -/
instance instFunLike : FunLike (TernaryAlgHom R A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `LinearMapClass` instance on `TernaryAlgHom R A B`. -/
instance instLinearMapClass : LinearMapClass (TernaryAlgHom R A B) R A B where
  map_add f x y := f.toLinearMap.map_add x y
  map_smulₛₗ f r x := f.toLinearMap.map_smul r x

/-- Coercion of a `TernaryAlgHom` agrees with its `toFun` field. -/
@[simp, grind =] lemma toFun_eq_coe (f : TernaryAlgHom R A B) : f.toFun = ⇑f := rfl

/-- Coercion via `toLinearMap` agrees with function coercion. -/
@[simp, norm_cast] lemma coe_toLinearMap (f : TernaryAlgHom R A B) :
    ⇑(f : A →ₗ[R] B) = f := rfl

/-- Applying `TernaryAlgHom.mk f hf` evaluates `f`. -/
@[simp, grind =] lemma mk_apply (f : A →ₗ[R] B) (hf) (x : A) :
    (⟨f, hf⟩ : TernaryAlgHom R A B) x = f x := rfl

/-- Two ternary algebra homomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : TernaryAlgHom R A B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every `TernaryAlgHom` preserves ternary multiplication. -/
@[simp, grind =] theorem map_br (f : TernaryAlgHom R A B) (a b c : A) :
    f (Ternar.br a b c) = Ternar.br (f a) (f b) (f c) :=
  f.map_br' a b c

/-- Reinterprets a `TernaryAlgHom` as a `TernarHom` by forgetting `R`-linearity. -/
def toTernarHom (f : TernaryAlgHom R A B) : TernarHom A B where
  toFun := f.toFun
  map_br' := f.map_br'

/-- Evaluation of `TernaryAlgHom.toTernarHom` agrees with `f`. -/
@[simp, grind =] lemma toTernarHom_apply (f : TernaryAlgHom R A B) (x : A) :
    f.toTernarHom x = f x := rfl

variable (R A) in
/-- Identity ternary algebra homomorphism on `A`. -/
def id : TernaryAlgHom R A A :=
  ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩

/-- Evaluation of `TernaryAlgHom.id` is the identity map. -/
@[simp, grind =] lemma id_apply (x : A) : (id R A) x = x := rfl

/-- Composition of ternary algebra homomorphisms. -/
def comp (g : TernaryAlgHom R B C) (f : TernaryAlgHom R A B) : TernaryAlgHom R A C :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun a b c ↦ by simp only [LinearMap.comp_apply,
    LinearMap.toFun_eq_coe, coe_toLinearMap, map_br]⟩

/-- Evaluation of `TernaryAlgHom.comp` applies `f` then `g`. -/
@[simp, grind =] lemma comp_apply (g : TernaryAlgHom R B C) (f : TernaryAlgHom R A B) (x : A) :
    g.comp f x = g (f x) := rfl

/-- Right identity law for composition with `TernaryAlgHom.id`. -/
@[simp, grind =] lemma comp_id (f : TernaryAlgHom R A B) : f.comp (id R A) = f := rfl

/-- Left identity law for composition with `TernaryAlgHom.id`. -/
@[simp, grind =] lemma id_comp (f : TernaryAlgHom R A B) : (id R B).comp f = f := rfl

/-- Associativity of ternary algebra homomorphism composition. -/
theorem comp_assoc {D : Type*} [AddCommMonoid D] [Module R D] [Ternar D]
    (h : TernaryAlgHom R C D) (g : TernaryAlgHom R B C) (f : TernaryAlgHom R A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end TernaryAlgHom

/-- Bundled `R`-linear equivalence `e : A ≃ B` preserving the ternary multiplication
`Ternar.br`. -/
structure TernaryAlgEquiv (R A B : Type*) [Semiring R]
    [AddCommMonoid A] [Module R A] [Ternar A]
    [AddCommMonoid B] [Module R B] [Ternar B] extends A ≃ₗ[R] B where
  /-- Preservation of ternary multiplication. -/
  map_br' : ∀ a b c : A,
    toFun (Ternar.br a b c) = Ternar.br (toFun a) (toFun b) (toFun c)

/-- The underlying `R`-linear equivalence of a `TernaryAlgEquiv`. -/
add_decl_doc TernaryAlgEquiv.toLinearEquiv

namespace TernaryAlgEquiv

variable {R A B C : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A] [Ternar A]
  [AddCommMonoid B] [Module R B] [Ternar B]
  [AddCommMonoid C] [Module R C] [Ternar C]

attribute [coe] TernaryAlgEquiv.toLinearEquiv

/-- Coercion from `TernaryAlgEquiv R A B` to `A ≃ₗ[R] B`. -/
instance instCoeToLinearEquiv : Coe (TernaryAlgEquiv R A B) (A ≃ₗ[R] B) :=
  ⟨TernaryAlgEquiv.toLinearEquiv⟩

/-- Reinterprets a `TernaryAlgEquiv` as a `TernaryAlgHom`. -/
@[coe] def toTernaryAlgHom (e : TernaryAlgEquiv R A B) : TernaryAlgHom R A B :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_br'⟩

/-- Coercion from `TernaryAlgEquiv R A B` to `TernaryAlgHom R A B`. -/
instance instCoeToTernaryAlgHom : Coe (TernaryAlgEquiv R A B) (TernaryAlgHom R A B) :=
  ⟨toTernaryAlgHom⟩

/-- Reinterprets a `TernaryAlgEquiv` as a `TernarEquiv`. -/
def toTernarEquiv (e : TernaryAlgEquiv R A B) : TernarEquiv A B where
  __ := e.toLinearEquiv.toEquiv
  map_br' := e.map_br'

/-- `EquivLike` instance on `TernaryAlgEquiv R A B`. -/
instance instEquivLike : EquivLike (TernaryAlgEquiv R A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact LinearEquiv.ext (congrFun h₁)

/-- `LinearEquivClass` instance on `TernaryAlgEquiv R A B`. -/
instance instLinearEquivClass : LinearEquivClass (TernaryAlgEquiv R A B) R A B where
  map_add e x y := e.toLinearEquiv.map_add x y
  map_smulₛₗ e r x := e.toLinearEquiv.map_smul r x

/-- Coercion of a `TernaryAlgEquiv` agrees with its `toFun` field. -/
@[simp, grind =] lemma toFun_eq_coe (e : TernaryAlgEquiv R A B) : e.toFun = ⇑e := rfl

/-- Coercion via `toLinearEquiv` agrees with function coercion. -/
@[simp, norm_cast] lemma coe_toLinearEquiv (e : TernaryAlgEquiv R A B) :
    ⇑(e : A ≃ₗ[R] B) = e := rfl

/-- Coercion via `toTernaryAlgHom` agrees with function coercion. -/
@[simp, norm_cast] lemma coe_toTernaryAlgHom (e : TernaryAlgEquiv R A B) :
    ⇑(e : TernaryAlgHom R A B) = e := rfl

/-- Evaluation of `TernaryAlgEquiv.toTernarEquiv` agrees with `e`. -/
@[simp, grind =] lemma toTernarEquiv_apply (e : TernaryAlgEquiv R A B) (x : A) :
    e.toTernarEquiv x = e x := rfl

/-- Applying `TernaryAlgEquiv.mk e he` evaluates `e`. -/
@[simp, grind =] lemma mk_apply (e : A ≃ₗ[R] B) (he) (x : A) :
    (⟨e, he⟩ : TernaryAlgEquiv R A B) x = e x := rfl

/-- Two ternary algebra isomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : TernaryAlgEquiv R A B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every `TernaryAlgEquiv` preserves ternary multiplication. -/
@[simp, grind =] theorem map_br (e : TernaryAlgEquiv R A B) (a b c : A) :
    e (Ternar.br a b c) = Ternar.br (e a) (e b) (e c) :=
  e.map_br' a b c

variable (R A) in
/-- Identity ternary algebra isomorphism on `A`. -/
def refl : TernaryAlgEquiv R A A :=
  ⟨LinearEquiv.refl R A, fun _ _ _ ↦ rfl⟩

/-- Evaluation of `TernaryAlgEquiv.refl` is the identity map. -/
@[simp, grind =] lemma refl_apply (x : A) : refl R A x = x := rfl

/-- Inverse of a ternary algebra isomorphism. -/
@[symm] def symm (e : TernaryAlgEquiv R A B) : TernaryAlgEquiv R B A where
  toLinearEquiv := e.toLinearEquiv.symm
  map_br' x y z := e.toLinearEquiv.injective <| by
    have hx : e (e.toLinearEquiv.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.toLinearEquiv.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    have hz : e (e.toLinearEquiv.symm z) = z := e.toLinearEquiv.apply_symm_apply z
    have hxyz : e (e.toLinearEquiv.symm (Ternar.br x y z)) = Ternar.br x y z :=
      e.toLinearEquiv.apply_symm_apply (Ternar.br x y z)
    change e (e.toLinearEquiv.symm (Ternar.br x y z)) =
      e (Ternar.br (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
        (e.toLinearEquiv.symm z))
    rw [hxyz, e.map_br, hx, hy, hz]

/-- Left inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] lemma symm_apply_apply (e : TernaryAlgEquiv R A B) (x : A) :
    e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] lemma apply_symm_apply (e : TernaryAlgEquiv R A B) (y : B) :
    e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Involution `e.symm.symm = e`. -/
@[simp, grind =] lemma symm_symm (e : TernaryAlgEquiv R A B) : e.symm.symm = e := rfl

/-- The inverse of `TernaryAlgEquiv.refl` is itself. -/
@[simp, grind =] lemma symm_refl : (refl R A).symm = refl R A := rfl

/-- Composition of ternary algebra isomorphisms. -/
@[trans] def trans (e₁ : TernaryAlgEquiv R A B) (e₂ : TernaryAlgEquiv R B C) :
    TernaryAlgEquiv R A C :=
  ⟨e₁.toLinearEquiv.trans e₂.toLinearEquiv, fun _ _ _ ↦ by
    simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, coe_toLinearEquiv, map_br]⟩

/-- Evaluation of `TernaryAlgEquiv.trans` applies `e₁` then `e₂`. -/
@[simp, grind =] lemma trans_apply (e₁ : TernaryAlgEquiv R A B) (e₂ : TernaryAlgEquiv R B C)
    (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Right biunits are preserved and reflected by `TernaryAlgEquiv`. -/
@[simp, grind =] theorem isRightBiunit_map_iff (φ : TernaryAlgEquiv R A B) {e : A} :
    Semiheap.IsRightBiunit (φ e) ↔ Semiheap.IsRightBiunit e := by
  simpa only [toTernarEquiv_apply] using Semiheap.isRightBiunit_map_iff φ.toTernarEquiv e

/-- Left biunits are preserved and reflected by `TernaryAlgEquiv`. -/
@[simp, grind =] theorem isLeftBiunit_map_iff (φ : TernaryAlgEquiv R A B) {e : A} :
    Semiheap.IsLeftBiunit (φ e) ↔ Semiheap.IsLeftBiunit e := by
  simpa only [toTernarEquiv_apply] using Semiheap.isLeftBiunit_map_iff φ.toTernarEquiv e

/-- Two-sided biunits are preserved and reflected by `TernaryAlgEquiv`. -/
@[simp, grind =] theorem isBiunit_map_iff (φ : TernaryAlgEquiv R A B) {e : A} :
    Semiheap.IsBiunit (φ e) ↔ Semiheap.IsBiunit e := by
  simpa only [toTernarEquiv_apply] using Semiheap.isBiunit_map_iff φ.toTernarEquiv e

end TernaryAlgEquiv

/-- Typeclass for subsets of a ternary multiplicative type closed under `Ternar.br`. -/
class TernarMemClass (S : Type*) (A : Type*) [Ternar A] [SetLike S A] : Prop where
  /-- Closure of elements of `S` under ternary multiplication. -/
  br_mem : ∀ {s : S} {a b c : A}, a ∈ s → b ∈ s → c ∈ s → Ternar.br a b c ∈ s

namespace TernarMemClass

/-- Any subobject satisfying `TernarMemClass` inherits a `Ternar` structure. -/
instance (priority := 900) instTernar {A : Type*} [Ternar A]
    {S : Type*} [SetLike S A] [TernarMemClass S A] (s : S) : Ternar s where
  br a b c := ⟨Ternar.br a.val b.val c.val, br_mem a.property b.property c.property⟩

/-- Coercion of ternary multiplication on a `TernarMemClass` subobject to the ambient type. -/
@[simp, norm_cast, grind =] theorem coe_br {A : Type*} [Ternar A]
    {S : Type*} [SetLike S A] [TernarMemClass S A] (s : S) (a b c : s) :
    ((Ternar.br a b c : s) : A) = Ternar.br (a : A) (b : A) (c : A) := rfl

end TernarMemClass

/-- A **subternary algebra** of an `R`-module `A` carrying a ternary multiplication is an
`R`-submodule closed under `Ternar.br`. -/
structure SubternaryAlgebra (R A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
    [Ternar A] extends Submodule R A where
  /-- Closure of the carrier under ternary multiplication. -/
  br_mem' : ∀ {a b c : A},
    a ∈ carrier → b ∈ carrier → c ∈ carrier → Ternar.br a b c ∈ carrier

/-- The underlying `R`-submodule of a `SubternaryAlgebra`. -/
add_decl_doc SubternaryAlgebra.toSubmodule

namespace SubternaryAlgebra

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

section TernarSub

variable [Ternar A]

/-- `SetLike` instance viewing a `SubternaryAlgebra` as a subset of `A`. -/
instance instSetLike : SetLike (SubternaryAlgebra R A) A where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨⟨⟩, _⟩; rcases S₂ with ⟨⟨⟩, _⟩; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `SubternaryAlgebra R A`. -/
instance instPartialOrder : PartialOrder (SubternaryAlgebra R A) :=
  .ofSetLike (SubternaryAlgebra R A)

/-- `AddSubmonoidClass` instance for `SubternaryAlgebra R A`. -/
instance instAddSubmonoidClass : AddSubmonoidClass (SubternaryAlgebra R A) A where
  zero_mem S := S.zero_mem'
  add_mem {S} := S.add_mem'

/-- `SMulMemClass` instance for `SubternaryAlgebra R A`. -/
instance instSMulMemClass : SMulMemClass (SubternaryAlgebra R A) R A where
  smul_mem {S} := S.smul_mem'

/-- `TernarMemClass` instance for `SubternaryAlgebra R A`. -/
instance instTernarMemClass : TernarMemClass (SubternaryAlgebra R A) A where
  br_mem {S} := S.br_mem'

/-- Coercion from a `SubternaryAlgebra` to its underlying `Submodule`. -/
instance instCoeOutSubmodule : CoeOut (SubternaryAlgebra R A) (Submodule R A) :=
  ⟨toSubmodule⟩

/-- Membership in `S.toSubmodule` agrees with membership in `S`. -/
@[simp, grind =] theorem mem_toSubmodule (S : SubternaryAlgebra R A) {x : A} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Set coercion of `S.toSubmodule` agrees with set coercion of `S`. -/
@[simp] theorem coe_toSubmodule (S : SubternaryAlgebra R A) : (S.toSubmodule : Set A) = S := rfl

/-- `SubternaryAlgebra.toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : SubternaryAlgebra R A → Submodule R A) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (SetLike.coe : Submodule R A → Set A) h)

/-- Equality of `toSubmodule` agrees with equality of `SubternaryAlgebra`. -/
@[simp] theorem toSubmodule_inj {S₁ S₂ : SubternaryAlgebra R A} :
    S₁.toSubmodule = S₂.toSubmodule ↔ S₁ = S₂ := toSubmodule_injective.eq_iff

/-- Two subternary algebras are equal if and only if they have the same elements. -/
@[ext] theorem ext {S₁ S₂ : SubternaryAlgebra R A} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Closure of a `SubternaryAlgebra` under ternary multiplication. -/
theorem br_mem (S : SubternaryAlgebra R A) {a b c : A}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : Ternar.br a b c ∈ S :=
  S.br_mem' ha hb hc

/-- Induced `R`-module structure on a `SubternaryAlgebra`. -/
instance instModule (S : SubternaryAlgebra R A) : Module R S :=
  SMulMemClass.toModule S

/-- Coercion of ternary multiplication in `S` to the ambient carrier `A`. -/
@[simp, norm_cast] theorem coe_br (S : SubternaryAlgebra R A) (a b c : ↥S) :
    ((Ternar.br a b c : ↥S) : A) = Ternar.br (a : A) (b : A) (c : A) := rfl

/-- Canonical inclusion of a `SubternaryAlgebra` into `A` as a `TernaryAlgHom`. -/
def subtype (S : SubternaryAlgebra R A) : TernaryAlgHom R ↥S A where
  toLinearMap := SMulMemClass.subtype S
  map_br' _ _ _ := rfl

/-- Evaluation of `SubternaryAlgebra.subtype` is the subtype coercion. -/
@[simp, grind =] lemma subtype_apply (S : SubternaryAlgebra R A) (x : ↥S) :
    S.subtype x = (x : A) := rfl

/-- Top `SubternaryAlgebra` consisting of the whole ambient space `A`. -/
instance instTop : Top (SubternaryAlgebra R A) :=
  ⟨{ (⊤ : Submodule R A) with br_mem' := fun _ _ _ ↦ trivial }⟩

/-- `SubternaryAlgebra R A` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (SubternaryAlgebra R A) := ⟨⊤⟩

/-- Every element belongs to `⊤ : SubternaryAlgebra R A`. -/
@[simp] theorem mem_top (x : A) : x ∈ (⊤ : SubternaryAlgebra R A) := trivial

/-- Underlying submodule of `⊤ : SubternaryAlgebra R A` is `⊤`. -/
@[simp] theorem top_toSubmodule : (⊤ : SubternaryAlgebra R A).toSubmodule = ⊤ := rfl

/-- Binary intersection `S₁ ⊓ S₂` of subternary algebras. -/
instance instMin : Min (SubternaryAlgebra R A) where
  min S₁ S₂ :=
    { S₁.toSubmodule ⊓ S₂.toSubmodule with
      br_mem' := fun ha hb hc ↦ ⟨S₁.br_mem ha.1 hb.1 hc.1, S₂.br_mem ha.2 hb.2 hc.2⟩ }

/-- Membership in `S₁ ⊓ S₂`. -/
@[simp, grind =] theorem mem_inf {S₁ S₂ : SubternaryAlgebra R A} {x : A} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

/-- Underlying submodule of `S₁ ⊓ S₂` is `S₁.toSubmodule ⊓ S₂.toSubmodule`. -/
@[simp] theorem inf_toSubmodule (S₁ S₂ : SubternaryAlgebra R A) :
    (S₁ ⊓ S₂).toSubmodule = S₁.toSubmodule ⊓ S₂.toSubmodule := rfl

end TernarSub

/-- Zero (`⊥`) `SubternaryAlgebra` of a ternary algebra over `R`. -/
instance instBot [Semiheap A] [TernaryAlgebra R A] : Bot (SubternaryAlgebra R A) where
  bot :=
    { (⊥ : Submodule R A) with
      br_mem' := fun {a _ _} ha _ _ ↦ by
        change Ternar.br a _ _ ∈ (⊥ : Submodule R A)
        rw [(Submodule.mem_bot R).mp ha, TernaryAlgebra.zero_left R]
        exact Submodule.zero_mem _ }

/-- Membership in `⊥ : SubternaryAlgebra R A`. -/
@[simp, grind =] theorem mem_bot [Semiheap A] [TernaryAlgebra R A] {x : A} :
    x ∈ (⊥ : SubternaryAlgebra R A) ↔ x = 0 := Submodule.mem_bot R

/-- Induced `Semiheap` structure on a `SubternaryAlgebra` of a semiheap. -/
instance instSemiheap [Semiheap A] (S : SubternaryAlgebra R A) : Semiheap ↥S where
  __ := TernarMemClass.instTernar S
  br_assoc_left a b c f g := Subtype.ext (Semiheap.br_assoc_left a.val b.val c.val f.val g.val)
  br_assoc_right a b c f g := Subtype.ext (Semiheap.br_assoc_right a.val b.val c.val f.val g.val)

/-- Induced `TernaryAlgebra` structure on a `SubternaryAlgebra` of a ternary algebra. -/
instance instTernaryAlgebra [Semiheap A] [TernaryAlgebra R A] (S : SubternaryAlgebra R A) :
    TernaryAlgebra R ↥S where
  add_left' a₁ a₂ b c := Subtype.ext (TernaryAlgebra.add_left R a₁.val a₂.val b.val c.val)
  add_mid' a b₁ b₂ c := Subtype.ext (TernaryAlgebra.add_mid R a.val b₁.val b₂.val c.val)
  add_right' a b c₁ c₂ := Subtype.ext (TernaryAlgebra.add_right R a.val b.val c₁.val c₂.val)
  smul_left' r a b c := Subtype.ext (TernaryAlgebra.smul_left r a.val b.val c.val)
  smul_mid' r a b c := Subtype.ext (TernaryAlgebra.smul_mid r a.val b.val c.val)
  smul_right' r a b c := Subtype.ext (TernaryAlgebra.smul_right r a.val b.val c.val)

end SubternaryAlgebra

end MorphismsAndSubobjects

section CanonicalCarriers

/-- Wrapper equipping a commutative associative algebra `A` with the ternary algebra operation
`[a, b, c] = a * b * c`. -/
@[ext] structure AssocTernaryAlg (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

namespace AssocTernaryAlg

variable {R A : Type*}

/-- Zero element `⟨0⟩` of `AssocTernaryAlg A`. -/
instance instZero [Zero A] : Zero (AssocTernaryAlg A) := ⟨⟨0⟩⟩

/-- Default inhabited element `0` of `AssocTernaryAlg A`. -/
instance instInhabited [Zero A] : Inhabited (AssocTernaryAlg A) := ⟨0⟩

/-- Componentwise addition on `AssocTernaryAlg A`. -/
instance instAdd [Add A] : Add (AssocTernaryAlg A) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Componentwise negation on `AssocTernaryAlg A`. -/
instance instNeg [Neg A] : Neg (AssocTernaryAlg A) := ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Componentwise subtraction on `AssocTernaryAlg A`. -/
instance instSub [Sub A] : Sub (AssocTernaryAlg A) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- Componentwise scalar multiplication on `AssocTernaryAlg A`. -/
instance instSMul [SMul R A] : SMul R (AssocTernaryAlg A) := ⟨fun r a ↦ ⟨r • a.val⟩⟩

/-- Underlying value of `0 : AssocTernaryAlg A`. -/
@[simp, grind =] lemma val_zero [Zero A] : (0 : AssocTernaryAlg A).val = 0 := rfl

/-- Underlying value of a sum in `AssocTernaryAlg A`. -/
@[simp, grind =] lemma val_add [Add A] (a b : AssocTernaryAlg A) :
    (a + b).val = a.val + b.val := rfl

/-- Underlying value of a negation in `AssocTernaryAlg A`. -/
@[simp, grind =] lemma val_neg [Neg A] (a : AssocTernaryAlg A) : (-a).val = -a.val := rfl

/-- Underlying value of a difference in `AssocTernaryAlg A`. -/
@[simp, grind =] lemma val_sub [Sub A] (a b : AssocTernaryAlg A) :
    (a - b).val = a.val - b.val := rfl

/-- Underlying value of a scalar multiple in `AssocTernaryAlg A`. -/
@[simp, grind =] lemma val_smul [SMul R A] (r : R) (a : AssocTernaryAlg A) :
    (r • a).val = r • a.val := rfl

/-- Componentwise additive commutative monoid structure on `AssocTernaryAlg A`. -/
instance instAddCommMonoid [AddCommMonoid A] : AddCommMonoid (AssocTernaryAlg A) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ AssocTernaryAlg.ext) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Componentwise additive commutative group structure on `AssocTernaryAlg A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (AssocTernaryAlg A) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ AssocTernaryAlg.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `AssocTernaryAlg A`. -/
instance instModule [Semiring R] [AddCommMonoid A] [Module R A] :
    Module R (AssocTernaryAlg A) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ AssocTernaryAlg.ext)
    (fun _ _ ↦ rfl)

/-- Ternary multiplication `[a, b, c] = a * b * c` on `AssocTernaryAlg A`. -/
instance instTernar [Mul A] : Ternar (AssocTernaryAlg A) where
  br a b c := ⟨a.val * b.val * c.val⟩

/-- Underlying formula for ternary multiplication in `AssocTernaryAlg A`. -/
@[simp, grind =] lemma val_br [Mul A] (a b c : AssocTernaryAlg A) :
    (Ternar.br a b c).val = a.val * b.val * c.val := rfl

/-- Evaluation of ternary multiplication on `AssocTernaryAlg.mk` elements. -/
@[simp, grind =] lemma mk_br [Mul A] (a b c : A) :
    Ternar.br (AssocTernaryAlg.mk a) (AssocTernaryAlg.mk b) (AssocTernaryAlg.mk c) =
      ⟨a * b * c⟩ := rfl

/-- Any commutative semigroup `A` induces a semiheap structure on `AssocTernaryAlg A` via
`[a, b, c] = a * b * c`. -/
instance instSemiheap [CommSemigroup A] : Semiheap (AssocTernaryAlg A) where
  br_assoc_left a b c f g := AssocTernaryAlg.ext <| by
    simp only [val_br]; ac_rfl
  br_assoc_right a b c f g := AssocTernaryAlg.ext <| by
    simp only [val_br]; ac_rfl

/-- Any non-unital commutative associative `R`-algebra induces a ternary algebra structure on
`AssocTernaryAlg A` via `[a, b, c] = a * b * c`. -/
instance instTernaryAlgebra [CommSemiring R] [NonUnitalCommSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : TernaryAlgebra R (AssocTernaryAlg A) where
  add_left' a₁ a₂ b c := AssocTernaryAlg.ext <| by simp [add_mul]
  add_mid' a b₁ b₂ c := AssocTernaryAlg.ext <| by simp [mul_add, add_mul]
  add_right' a b c₁ c₂ := AssocTernaryAlg.ext <| by simp [mul_add]
  smul_left' r a b c := AssocTernaryAlg.ext <| by simp [smul_mul_assoc]
  smul_mid' r a b c := AssocTernaryAlg.ext <| by simp [mul_smul_comm, smul_mul_assoc]
  smul_right' r a b c := AssocTernaryAlg.ext <| by simp [mul_smul_comm]

end AssocTernaryAlg

/-- Wrapper equipping a star algebra `A` with the ternary algebra operation
`[a, b, c] = a * star b * c`. -/
@[ext] structure StarTernaryAlg (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

namespace StarTernaryAlg

variable {R A : Type*}

/-- Zero element `⟨0⟩` of `StarTernaryAlg A`. -/
instance instZero [Zero A] : Zero (StarTernaryAlg A) := ⟨⟨0⟩⟩

/-- Default inhabited element `0` of `StarTernaryAlg A`. -/
instance instInhabited [Zero A] : Inhabited (StarTernaryAlg A) := ⟨0⟩

/-- Componentwise addition on `StarTernaryAlg A`. -/
instance instAdd [Add A] : Add (StarTernaryAlg A) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Componentwise negation on `StarTernaryAlg A`. -/
instance instNeg [Neg A] : Neg (StarTernaryAlg A) := ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Componentwise subtraction on `StarTernaryAlg A`. -/
instance instSub [Sub A] : Sub (StarTernaryAlg A) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- Componentwise scalar multiplication on `StarTernaryAlg A`. -/
instance instSMul [SMul R A] : SMul R (StarTernaryAlg A) := ⟨fun r a ↦ ⟨r • a.val⟩⟩

/-- Underlying value of `0 : StarTernaryAlg A`. -/
@[simp, grind =] lemma val_zero [Zero A] : (0 : StarTernaryAlg A).val = 0 := rfl

/-- Underlying value of a sum in `StarTernaryAlg A`. -/
@[simp, grind =] lemma val_add [Add A] (a b : StarTernaryAlg A) :
    (a + b).val = a.val + b.val := rfl

/-- Underlying value of a negation in `StarTernaryAlg A`. -/
@[simp, grind =] lemma val_neg [Neg A] (a : StarTernaryAlg A) : (-a).val = -a.val := rfl

/-- Underlying value of a difference in `StarTernaryAlg A`. -/
@[simp, grind =] lemma val_sub [Sub A] (a b : StarTernaryAlg A) :
    (a - b).val = a.val - b.val := rfl

/-- Underlying value of a scalar multiple in `StarTernaryAlg A`. -/
@[simp, grind =] lemma val_smul [SMul R A] (r : R) (a : StarTernaryAlg A) :
    (r • a).val = r • a.val := rfl

/-- Componentwise additive commutative monoid structure on `StarTernaryAlg A`. -/
instance instAddCommMonoid [AddCommMonoid A] : AddCommMonoid (StarTernaryAlg A) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ StarTernaryAlg.ext) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Componentwise additive commutative group structure on `StarTernaryAlg A`. -/
instance instAddCommGroup [AddCommGroup A] : AddCommGroup (StarTernaryAlg A) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ StarTernaryAlg.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `R`-module structure on `StarTernaryAlg A`. -/
instance instModule [Semiring R] [AddCommMonoid A] [Module R A] :
    Module R (StarTernaryAlg A) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ StarTernaryAlg.ext)
    (fun _ _ ↦ rfl)

/-- Ternary multiplication `[a, b, c] = a * star b * c` on `StarTernaryAlg A`. -/
instance instTernar [Mul A] [Star A] : Ternar (StarTernaryAlg A) where
  br a b c := ⟨a.val * star b.val * c.val⟩

/-- Underlying formula for ternary multiplication in `StarTernaryAlg A`. -/
@[simp, grind =] lemma val_br [Mul A] [Star A] (a b c : StarTernaryAlg A) :
    (Ternar.br a b c).val = a.val * star b.val * c.val := rfl

/-- Evaluation of ternary multiplication on `StarTernaryAlg.mk` elements. -/
@[simp, grind =] lemma mk_br [Mul A] [Star A] (a b c : A) :
    Ternar.br (StarTernaryAlg.mk a) (StarTernaryAlg.mk b) (StarTernaryAlg.mk c) =
      ⟨a * star b * c⟩ := rfl

/-- Every star semigroup induces a semiheap structure on `StarTernaryAlg A` via
`[a, b, c] = a * star b * c`. -/
instance instSemiheap [Semigroup A] [StarMul A] : Semiheap (StarTernaryAlg A) where
  br_assoc_left _ _ _ _ _ := StarTernaryAlg.ext <| by
    simp only [val_br, star_mul, star_star, mul_assoc]
  br_assoc_right _ _ _ _ _ := StarTernaryAlg.ext <| by
    simp only [val_br, mul_assoc]

/-- Every non-unital star algebra over a `TrivialStar` scalar ring `R` induces a `TernaryAlgebra`
structure on `StarTernaryAlg A` via `[a, b, c] = a * star b * c`. -/
instance instTernaryAlgebra [CommSemiring R] [Star R] [TrivialStar R] [NonUnitalSemiring A]
    [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] :
    TernaryAlgebra R (StarTernaryAlg A) where
  add_left' a₁ a₂ b c := StarTernaryAlg.ext <| by simp [add_mul]
  add_mid' a b₁ b₂ c := StarTernaryAlg.ext <| by simp [star_add, mul_add, add_mul]
  add_right' a b c₁ c₂ := StarTernaryAlg.ext <| by simp [mul_add]
  smul_left' r a b c := StarTernaryAlg.ext <| by simp [smul_mul_assoc]
  smul_mid' r a b c := StarTernaryAlg.ext <| by simp [mul_smul_comm, smul_mul_assoc]
  smul_right' r a b c := StarTernaryAlg.ext <| by simp [mul_smul_comm]

end StarTernaryAlg

/-- Wrapper equipping rectangular matrices `Matrix m n R` over a commutative semiring `R` with
the transpose ternary multiplication `[A, B, C] = A * Bᵀ * C`. -/
@[ext] structure TransposeTernaryMatrix (m n R : Type*) where
  /-- Underlying `m × n` matrix. -/
  val : Matrix m n R

namespace TransposeTernaryMatrix

open scoped Matrix

variable {m n R : Type*}

/-- Zero matrix `⟨0⟩` in `TransposeTernaryMatrix m n R`. -/
instance instZero [Zero R] : Zero (TransposeTernaryMatrix m n R) := ⟨⟨0⟩⟩

/-- Default inhabited element `0` of `TransposeTernaryMatrix m n R`. -/
instance instInhabited [Zero R] : Inhabited (TransposeTernaryMatrix m n R) := ⟨0⟩

/-- Componentwise matrix addition on `TransposeTernaryMatrix m n R`. -/
instance instAdd [Add R] : Add (TransposeTernaryMatrix m n R) := ⟨fun A B ↦ ⟨A.val + B.val⟩⟩

/-- Componentwise matrix negation on `TransposeTernaryMatrix m n R`. -/
instance instNeg [Neg R] : Neg (TransposeTernaryMatrix m n R) := ⟨fun A ↦ ⟨-A.val⟩⟩

/-- Componentwise matrix subtraction on `TransposeTernaryMatrix m n R`. -/
instance instSub [Sub R] : Sub (TransposeTernaryMatrix m n R) := ⟨fun A B ↦ ⟨A.val - B.val⟩⟩

/-- Componentwise scalar multiplication on `TransposeTernaryMatrix m n R`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (TransposeTernaryMatrix m n R) :=
  ⟨fun r A ↦ ⟨r • A.val⟩⟩

/-- Underlying matrix of `0 : TransposeTernaryMatrix m n R`. -/
@[simp, grind =] lemma val_zero [Zero R] : (0 : TransposeTernaryMatrix m n R).val = 0 := rfl

/-- Underlying matrix of a sum in `TransposeTernaryMatrix m n R`. -/
@[simp, grind =] lemma val_add [Add R] (A B : TransposeTernaryMatrix m n R) :
    (A + B).val = A.val + B.val := rfl

/-- Underlying matrix of a negation in `TransposeTernaryMatrix m n R`. -/
@[simp, grind =] lemma val_neg [Neg R] (A : TransposeTernaryMatrix m n R) :
    (-A).val = -A.val := rfl

/-- Underlying matrix of a difference in `TransposeTernaryMatrix m n R`. -/
@[simp, grind =] lemma val_sub [Sub R] (A B : TransposeTernaryMatrix m n R) :
    (A - B).val = A.val - B.val := rfl

/-- Underlying matrix of a scalar multiple in `TransposeTernaryMatrix m n R`. -/
@[simp, grind =] lemma val_smul {S : Type*} [SMul S R] (r : S)
    (A : TransposeTernaryMatrix m n R) : (r • A).val = r • A.val := rfl

/-- Componentwise additive commutative monoid structure on `TransposeTernaryMatrix m n R`. -/
instance instAddCommMonoid [AddCommMonoid R] :
    AddCommMonoid (TransposeTernaryMatrix m n R) :=
  Function.Injective.addCommMonoid val (fun _ _ ↦ TransposeTernaryMatrix.ext) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise additive commutative group structure on `TransposeTernaryMatrix m n R`. -/
instance instAddCommGroup [AddCommGroup R] :
    AddCommGroup (TransposeTernaryMatrix m n R) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ TransposeTernaryMatrix.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `TransposeTernaryMatrix m n R`. -/
instance instModule {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (TransposeTernaryMatrix m n R) :=
  Function.Injective.module S ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ TransposeTernaryMatrix.ext) (fun _ _ ↦ rfl)

/-- Ternary matrix product `[A, B, C] = A * Bᵀ * C` on `TransposeTernaryMatrix m n R`. -/
instance instTernar [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R] :
    Ternar (TransposeTernaryMatrix m n R) where
  br A B C := ⟨A.val * B.valᵀ * C.val⟩

/-- Underlying matrix formula for ternary multiplication in `TransposeTernaryMatrix m n R`. -/
@[simp, grind =] lemma val_br [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (A B C : TransposeTernaryMatrix m n R) :
    (Ternar.br A B C).val = A.val * B.valᵀ * C.val := rfl

/-- Evaluation of ternary multiplication on `TransposeTernaryMatrix.mk` elements. -/
@[simp, grind =] lemma mk_br [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (A B C : Matrix m n R) :
    Ternar.br (TransposeTernaryMatrix.mk A) (TransposeTernaryMatrix.mk B)
      (TransposeTernaryMatrix.mk C) = ⟨A * Bᵀ * C⟩ := rfl

/-- Rectangular matrices `Matrix m n R` over a commutative semiring `R` form a `Semiheap` under
`[A, B, C] = A * Bᵀ * C`. -/
instance instSemiheap [Fintype m] [Fintype n] [CommSemiring R] :
    Semiheap (TransposeTernaryMatrix m n R) where
  br_assoc_left A B C F G := TransposeTernaryMatrix.ext <| by
    simp only [val_br, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  br_assoc_right A B C F G := TransposeTernaryMatrix.ext <| by
    simp only [val_br, Matrix.mul_assoc]

/-- Rectangular matrices `Matrix m n R` over a commutative semiring `R` form a `TernaryAlgebra`
over `R` under `[A, B, C] = A * Bᵀ * C`. -/
instance instTernaryAlgebra [Fintype m] [Fintype n] [CommSemiring R] :
    TernaryAlgebra R (TransposeTernaryMatrix m n R) where
  add_left' A₁ A₂ B C := TransposeTernaryMatrix.ext <| by
    simp only [val_br, val_add, Matrix.add_mul]
  add_mid' A B₁ B₂ C := TransposeTernaryMatrix.ext <| by
    simp only [val_br, val_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  add_right' A B C₁ C₂ := TransposeTernaryMatrix.ext <| by
    simp only [val_br, val_add, Matrix.mul_add]
  smul_left' r A B C := TransposeTernaryMatrix.ext <| by
    simp only [val_br, val_smul, Matrix.smul_mul]
  smul_mid' r A B C := TransposeTernaryMatrix.ext <| by
    simp only [val_br, val_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  smul_right' r A B C := TransposeTernaryMatrix.ext <| by
    simp only [val_br, val_smul, Matrix.mul_smul]

section MatrixBiunits

variable [Fintype m] [Fintype n] [CommSemiring R]

/-- If `Uᵀ * U = 1`, then `⟨U⟩ : TransposeTernaryMatrix m n R` is a right biunit. -/
theorem isRightBiunit_of_transpose_mul_eq_one [DecidableEq n] {U : Matrix m n R}
    (hU : Uᵀ * U = 1) : Semiheap.IsRightBiunit (⟨U⟩ : TransposeTernaryMatrix m n R) := by
  intro A
  exact TransposeTernaryMatrix.ext <| by
    simp only [val_br, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- If `U * Uᵀ = 1`, then `⟨U⟩ : TransposeTernaryMatrix m n R` is a left biunit. -/
theorem isLeftBiunit_of_mul_transpose_eq_one [DecidableEq m] {U : Matrix m n R}
    (hU : U * Uᵀ = 1) : Semiheap.IsLeftBiunit (⟨U⟩ : TransposeTernaryMatrix m n R) := by
  intro A
  exact TransposeTernaryMatrix.ext <| by
    simp only [val_br, hU, Matrix.one_mul]

/-- Characterization of square orthogonal biunits in `TransposeTernaryMatrix n n R`:
`⟨U⟩` is a biunit if and only if `Uᵀ * U = 1` and `U * Uᵀ = 1`. -/
@[simp, grind =] theorem isBiunit_iff [DecidableEq n] {U : Matrix n n R} :
    Semiheap.IsBiunit (⟨U⟩ : TransposeTernaryMatrix n n R) ↔ Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨isLeftBiunit_of_mul_transpose_eq_one h₂,
      isRightBiunit_of_transpose_mul_eq_one h₁⟩⟩
  · simpa only [val_br, Matrix.one_mul] using congrArg val (h.2 ⟨1⟩)
  · simpa only [val_br, Matrix.mul_one] using congrArg val (h.1 ⟨1⟩)

end MatrixBiunits

end TransposeTernaryMatrix

end CanonicalCarriers

section Witnesses

/-- In `TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ`, the identity matrix is a two-sided biunit,
whereas a non-orthogonal rank-one matrix fails both `Semiheap.IsRightBiunit` and
`Semiheap.IsLeftBiunit`, and biunit scaling produces a rational orthogonal biunit from a scaled
rotation matrix. -/
theorem TransposeTernaryMatrix.exists_biunit_and_not_biunit :
    ∃ (u v w : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ),
      Semiheap.IsBiunit u ∧ ¬ Semiheap.IsRightBiunit v ∧ ¬ Semiheap.IsLeftBiunit v ∧
        Semiheap.IsBiunit w ∧ w ≠ u := by
  let u : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ := ⟨1⟩
  let v : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ := ⟨Matrix.of ![![1, 0], ![0, 0]]⟩
  let r₀ : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ := ⟨Matrix.of ![![3, -4], ![4, 3]]⟩
  have hu : Semiheap.IsBiunit u := by
    rw [TransposeTernaryMatrix.isBiunit_iff]
    simp only [Matrix.transpose_one, Matrix.one_mul, and_self]
  have hvr : ¬ Semiheap.IsRightBiunit v := by
    intro hv
    have h1 := congrArg (fun M : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ ↦ M.val 1 1) (hv u)
    simp [u, v, Matrix.mul_apply, Fin.sum_univ_two] at h1
  have hvl : ¬ Semiheap.IsLeftBiunit v := by
    intro hv
    have h1 := congrArg (fun M : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ ↦ M.val 1 1) (hv u)
    simp [u, v, Matrix.mul_apply, Fin.sum_univ_two] at h1
  have hr_right : ∀ a : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ,
      Ternar.br a r₀ r₀ = (25 : ℚ) • a := by
    intro a
    refine TransposeTernaryMatrix.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap, r₀]
      ring
  have hr_left : ∀ a : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ,
      Ternar.br r₀ r₀ a = (25 : ℚ) • a := by
    intro a
    refine TransposeTernaryMatrix.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap, r₀]
      ring
  have hw_biunit : Semiheap.IsBiunit ((1 / 5 : ℚ) • r₀) :=
    ⟨TernaryAlgebra.isLeftBiunit_smul_of_br_self_eq_smul_div hr_left
      (by norm_num) (by norm_num),
     TernaryAlgebra.isRightBiunit_smul_of_br_self_eq_smul_div hr_right
      (by norm_num) (by norm_num)⟩
  have hw_ne : (1 / 5 : ℚ) • r₀ ≠ u := by
    intro h
    have h00 := congrArg (fun M : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ ↦ M.val 0 0) h
    norm_num [r₀, u] at h00
  exact ⟨u, v, (1 / 5 : ℚ) • r₀, hu, hvr, hvl, hw_biunit, hw_ne⟩

/-- Diagonal `2 × 2` matrices form a nontrivial proper `SubternaryAlgebra` of
`TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ` whose induced ternary algebra coincides with
`AssocTernaryAlg ℚ` on scalar matrices. -/
theorem SubternaryAlgebra.exists_nontrivial_proper_subternaryAlgebra :
    ∃ (S : SubternaryAlgebra ℚ (TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ)),
      S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∃ u : ↥S, Semiheap.IsBiunit u := by
  let S : SubternaryAlgebra ℚ (TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ) :=
    { carrier := {M : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ | M.val 0 1 = 0 ∧ M.val 1 0 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun r a ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩
      br_mem' := fun {a b c} ha hb hc ↦ by
        refine ⟨?_, ?_⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.2, hc.1]
        · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.1, hc.2] }
  have hbot : S ≠ ⊥ := by
    intro h
    have hmem : (⟨1⟩ : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ) ∈ S := ⟨rfl, rfl⟩
    rw [h, SubternaryAlgebra.mem_bot] at hmem
    have h00 := congrArg (fun M : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ ↦ M.val 0 0) hmem
    norm_num at h00
  have htop : S ≠ ⊤ := by
    intro h
    have hmem : (⟨Matrix.of ![![0, 1], ![0, 0]]⟩ :
        TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ) ∈ (⊤ : SubternaryAlgebra ℚ _) := trivial
    rw [← h] at hmem
    exact one_ne_zero hmem.1
  have hu : Semiheap.IsBiunit (⟨⟨1⟩, ⟨rfl, rfl⟩⟩ : ↥S) := by
    refine ⟨fun a ↦ Subtype.ext ?_, fun a ↦ Subtype.ext ?_⟩
    · exact TransposeTernaryMatrix.ext <| by
        simp only [SubternaryAlgebra.coe_br, TransposeTernaryMatrix.val_br,
          Matrix.transpose_one, Matrix.one_mul]
    · exact TransposeTernaryMatrix.ext <| by
        simp only [SubternaryAlgebra.coe_br, TransposeTernaryMatrix.val_br,
          Matrix.transpose_one, Matrix.mul_one]
  exact ⟨S, hbot, htop, ⟨⟨1⟩, ⟨rfl, rfl⟩⟩, hu⟩

namespace TernaryAlgebra

/-- Embedding of `AssocTernaryAlg ℚ` as scalar diagonal matrices inside
`TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ` via `TernaryAlgHom`, alongside `StarTernaryAlg` on
`2 × 2` matrices with conjugate transpose (`TrivialStar ℚ`). -/
theorem exists_assoc_and_star_ternaryAlg_hom_witness :
    ∃ (f : TernaryAlgHom ℚ (AssocTernaryAlg ℚ) (TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ))
      (g : TernaryAlgEquiv ℚ (StarTernaryAlg (Matrix (Fin 2) (Fin 2) ℚ))
        (TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ)),
      f ⟨1⟩ = ⟨1⟩ ∧ Semiheap.IsBiunit (g ⟨1⟩) := by
  let f : TernaryAlgHom ℚ (AssocTernaryAlg ℚ) (TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ) :=
    { toFun := fun q ↦ ⟨q.val • (1 : Matrix (Fin 2) (Fin 2) ℚ)⟩
      map_add' := fun a b ↦ TransposeTernaryMatrix.ext <| by simp [add_smul]
      map_smul' := fun r a ↦ TransposeTernaryMatrix.ext <| by simp [smul_smul]
      map_br' := fun a b c ↦ TransposeTernaryMatrix.ext <| by
        simp only [AssocTernaryAlg.val_br, TransposeTernaryMatrix.mk_br,
          Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]
        congr 1
        ring }
  let g : TernaryAlgEquiv ℚ (StarTernaryAlg (Matrix (Fin 2) (Fin 2) ℚ))
      (TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ) :=
    { toFun := fun M ↦ ⟨M.val⟩
      invFun := fun M ↦ ⟨M.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_br' := fun A B C ↦ TransposeTernaryMatrix.ext <| by
        have htr : star B.val = B.val.transpose := by
          ext i j
          simp
        simp [htr] }
  have hg1 : Semiheap.IsBiunit (g ⟨1⟩) := by
    change Semiheap.IsBiunit (⟨1⟩ : TransposeTernaryMatrix (Fin 2) (Fin 2) ℚ)
    rw [TransposeTernaryMatrix.isBiunit_iff]
    simp only [Matrix.transpose_one, Matrix.one_mul, and_self]
  have _ : TernaryAlgebra ℚ (StarTernaryAlg (Matrix (Fin 2) (Fin 2) ℚ)) := inferInstance
  exact ⟨f, g, TransposeTernaryMatrix.ext (one_smul ℚ 1), hg1⟩

end TernaryAlgebra

end Witnesses
