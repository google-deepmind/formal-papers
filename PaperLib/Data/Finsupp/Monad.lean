module

public import PaperLib.Data.Finsupp.Mass
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The Semiring-Weighted Multiset Monad on Finitely Supported Functions

This module defines the monad operations `Finsupp.unit`, `Finsupp.flatten`, `Finsupp.bind`,
and `Finsupp.kleisliComp` on finitely supported functions `α →₀ R` over a semiring `R`,
establishes the Kleisli triple laws, monad multiplication and pushforward laws, total mass
identities, and `ℕ`-multiset compatibility, and bundles `CategoryTheory.Monad.finsuppMonad` on
`Type u`.

## Main declarations

- `Finsupp.unit`, `Finsupp.unit_def`, `Finsupp.unit_apply`: the unit Dirac embedding
  `x ↦ single x 1` into `α →₀ R`.
- `Finsupp.flatten`, `Finsupp.flatten_def`, `Finsupp.flatten_apply`, `Finsupp.flatten_single`,
  `Finsupp.flatten_unit`, `Finsupp.flatten_smul`, `Finsupp.flatten_mapDomain_unit`,
  `Finsupp.flatten_flatten`, `Finsupp.mapDomain_flatten`,
  `Finsupp.flatten_mapDomain_mapDomain`: monadic flattening `((α →₀ R) →₀ R) →+ (α →₀ R)` and
  its algebraic, unit, associativity, and pushforward laws.
- `Finsupp.bind`, `Finsupp.bind_def`, `Finsupp.bind_zero_left`, `Finsupp.bind_zero_right`,
  `Finsupp.bind_single`, `Finsupp.bind_unit_left`, `Finsupp.bind_unit_right`,
  `Finsupp.bind_add_left`, `Finsupp.bind_add_right`, `Finsupp.smul_bind`, `Finsupp.bind_smul`,
  `Finsupp.bind_assoc`, `Finsupp.bind_eq_flatten_mapDomain`, `Finsupp.mapDomain_eq_bind_unit`,
  `Finsupp.mapDomain_bind`, `Finsupp.bind_mapDomain`: Kleisli bind on `α →₀ R`, its linearity,
  Kleisli monad laws, and bridge identities with `Finsupp.flatten` and `Finsupp.mapDomain`.
- `Finsupp.kleisliComp`, `Finsupp.kleisliComp_def`, `Finsupp.kleisliComp_apply`,
  `Finsupp.kleisliComp_unit_left`, `Finsupp.kleisliComp_unit_right`, `Finsupp.kleisliComp_assoc`:
  Kleisli composition of `R`-weighted kernels and its category laws.
- `Finsupp.totalMass_unit`, `Finsupp.totalMass_flatten`, `Finsupp.totalMass_bind`:
  compatibility of `Finsupp.totalMass` with `unit`, `flatten`, and `bind`.
- `Finsupp.toMultiset_unit`, `Finsupp.toMultiset_flatten`, `Finsupp.toMultiset_bind`:
  compatibility of `Finsupp.toMultiset` over `ℕ` with `unit`, `flatten`, and `bind`.
- `CategoryTheory.Monad.finsuppMonad`, `CategoryTheory.Monad.finsuppMonad_obj`,
  `CategoryTheory.Monad.finsuppMonad_map`, `CategoryTheory.Monad.finsuppMonad_η_app`,
  `CategoryTheory.Monad.finsuppMonad_μ_app`: the induced `CategoryTheory.Monad (Type u)`.

## References

* Bart Jacobs, Michael Johnson, Richard Buckland, *Counting Votes with Multisets*,
  arXiv:2606.05218 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finsupp

private lemma smul_finsuppSum {ι M N R : Type*} [Zero M] [AddCommMonoid N] [Semiring R]
    [Module R N] (r : R) (φ : ι →₀ M) (g : ι → M → N) :
    r • φ.sum g = φ.sum fun i m ↦ r • g i m :=
  Finset.smul_sum

/-! ### Unit and flattening -/

/-- The monadic unit `unit x = single x 1` embedding `x : α` into `α →₀ R` as a unit Dirac
mass. -/
noncomputable def unit {α R : Type*} [Semiring R] (x : α) : α →₀ R :=
  Finsupp.single x 1

/-- Definitional unfolding of `Finsupp.unit`. -/
theorem unit_def {α R : Type*} [Semiring R] :
    (unit : α → α →₀ R) = fun x ↦ Finsupp.single x 1 :=
  rfl

/-- Pointwise evaluation of `Finsupp.unit`. -/
@[simp]
theorem unit_apply {α R : Type*} [Semiring R] (x y : α) [Decidable (x = y)] :
    (unit x : α →₀ R) y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · rw [ite_eq_left h, h, unit_def, single_eq_same]
  · rw [ite_eq_right h, unit_def, single_eq_of_ne' h]

/-- The monadic flattening (multiplication) homomorphism `((α →₀ R) →₀ R) →+ (α →₀ R)`,
summing `r • φ` over `(φ, r)` in the support of `Φ`. -/
noncomputable def flatten {α R : Type*} [Semiring R] : ((α →₀ R) →₀ R) →+ (α →₀ R) :=
  Finsupp.liftAddHom fun φ ↦ (smulAddHom R (α →₀ R)).flip φ

/-- Definitional unfolding of `Finsupp.flatten`. -/
theorem flatten_def {α R : Type*} [Semiring R] :
    (flatten : ((α →₀ R) →₀ R) →+ (α →₀ R)) =
      Finsupp.liftAddHom fun φ ↦ (smulAddHom R (α →₀ R)).flip φ :=
  rfl

/-- Pointwise evaluation of `Finsupp.flatten` as `Φ.sum fun φ r ↦ r • φ`. -/
@[simp 900]
theorem flatten_apply {α R : Type*} [Semiring R] (Φ : (α →₀ R) →₀ R) :
    flatten Φ = Φ.sum fun φ r ↦ r • φ :=
  rfl

/-- Flattening a single-point configuration `single φ r` yields `r • φ`. -/
@[simp]
theorem flatten_single {α R : Type*} [Semiring R] (φ : α →₀ R) (r : R) :
    flatten (single φ r) = r • φ :=
  liftAddHom_apply_single (fun ψ ↦ (smulAddHom R (α →₀ R)).flip ψ) φ r

/-- Left monad unit law: flattening a unit Dirac mass `unit φ` recovers `φ`. -/
@[simp]
theorem flatten_unit {α R : Type*} [Semiring R] (φ : α →₀ R) :
    flatten (unit φ) = φ := by
  rw [unit_def, flatten_single, one_smul]

/-- Flattening commutes with left scalar multiplication by `r : R`. -/
theorem flatten_smul {α R : Type*} [Semiring R] (r : R) (Φ : (α →₀ R) →₀ R) :
    flatten (r • Φ) = r • flatten Φ := by
  rw [flatten_apply, flatten_apply, sum_smul_index (fun φ ↦ zero_smul R φ), smul_finsuppSum]
  refine sum_congr fun φ _ ↦ ?_
  rw [mul_smul]

/-- Right monad unit law: pushing `φ` forward along `unit` and flattening recovers `φ`. -/
theorem flatten_mapDomain_unit {α R : Type*} [Semiring R] (φ : α →₀ R) :
    flatten (φ.mapDomain unit) = φ := by
  rw [flatten_apply, sum_mapDomain_index (fun ψ ↦ zero_smul R ψ) (fun ψ r s ↦ add_smul r s ψ)]
  simp [unit_def]

/-- Monad associativity law: flattening twice agrees with pushing forward along `flatten` and
flattening. -/
theorem flatten_flatten {α R : Type*} [Semiring R] (Ψ : ((α →₀ R) →₀ R) →₀ R) :
    flatten (flatten Ψ) = flatten (Ψ.mapDomain flatten) := by
  rw [flatten_apply Ψ, map_finsuppSum flatten, flatten_apply,
    sum_mapDomain_index (fun φ ↦ zero_smul R φ) (fun φ r s ↦ add_smul r s φ)]
  refine sum_congr fun Φ _ ↦ flatten_smul _ Φ

/-- Naturality of `flatten` with respect to `mapDomain`: pushing `flatten Φ` forward along `f`
agrees with pushing `Φ` forward along `mapDomain f` and flattening. -/
theorem mapDomain_flatten {α β R : Type*} [Semiring R] (Φ : (α →₀ R) →₀ R) (f : α → β) :
    (flatten Φ).mapDomain f = flatten (Φ.mapDomain (mapDomain f)) := by
  rw [flatten_apply, ← mapDomain.addMonoidHom_apply, map_finsuppSum, flatten_apply,
    sum_mapDomain_index (fun ψ ↦ zero_smul R ψ) (fun ψ r s ↦ add_smul r s ψ)]
  refine sum_congr fun φ _ ↦ ?_
  rw [mapDomain.addMonoidHom_apply, mapDomain_smul]

/-- Flattening `Φ.mapDomain (mapDomain f)` agrees with `(flatten Φ).mapDomain f`. -/
theorem flatten_mapDomain_mapDomain {α β R : Type*} [Semiring R]
    (Φ : (α →₀ R) →₀ R) (f : α → β) :
    flatten (Φ.mapDomain (mapDomain f)) = (flatten Φ).mapDomain f :=
  (mapDomain_flatten Φ f).symm

/-! ### Kleisli bind and composition -/

/-- The Kleisli bind operation `bind φ f = φ.sum fun a r ↦ r • f a` integrating a finitely
supported function `φ : α →₀ R` against a kernel `f : α → β →₀ R`. -/
noncomputable def bind {α β R : Type*} [Semiring R] (φ : α →₀ R) (f : α → β →₀ R) : β →₀ R :=
  φ.sum fun a r ↦ r • f a

/-- Definitional unfolding of `Finsupp.bind`. -/
theorem bind_def {α β R : Type*} [Semiring R] (φ : α →₀ R) (f : α → β →₀ R) :
    bind φ f = φ.sum fun a r ↦ r • f a :=
  rfl

/-- Binding the zero finitely supported function yields `0`. -/
@[simp]
theorem bind_zero_left {α β R : Type*} [Semiring R] (f : α → β →₀ R) :
    bind (0 : α →₀ R) f = 0 :=
  sum_zero_index

/-- Binding against the zero kernel yields `0`. -/
@[simp]
theorem bind_zero_right {α β R : Type*} [Semiring R] (φ : α →₀ R) :
    bind φ (fun _ ↦ (0 : β →₀ R)) = 0 := by
  simp [bind_def]

/-- Binding a single-point finitely supported function `single a r` against `f` yields
`r • f a`. -/
@[simp]
theorem bind_single {α β R : Type*} [Semiring R] (a : α) (r : R) (f : α → β →₀ R) :
    bind (single a r) f = r • f a :=
  sum_single_index (zero_smul R (f a))

/-- Left unit law for Kleisli bind: `bind (unit x) f = f x`. -/
@[simp]
theorem bind_unit_left {α β R : Type*} [Semiring R] (x : α) (f : α → β →₀ R) :
    bind (unit x) f = f x := by
  rw [unit_def, bind_single, one_smul]

/-- Right unit law for Kleisli bind: `bind φ unit = φ`. -/
@[simp]
theorem bind_unit_right {α R : Type*} [Semiring R] (φ : α →₀ R) :
    bind φ unit = φ := by
  simp [bind_def, unit_def]

/-- Kleisli bind is additive in its first argument. -/
theorem bind_add_left {α β R : Type*} [Semiring R] (φ ψ : α →₀ R) (f : α → β →₀ R) :
    bind (φ + ψ) f = bind φ f + bind ψ f :=
  sum_add_index' (fun a ↦ zero_smul R (f a)) (fun a r s ↦ add_smul r s (f a))

/-- Kleisli bind is additive in its second argument. -/
theorem bind_add_right {α β R : Type*} [Semiring R] (φ : α →₀ R) (f g : α → β →₀ R) :
    bind φ (fun a ↦ f a + g a) = bind φ f + bind φ g := by
  simp only [bind_def, smul_add, sum_add]

/-- Left scalar multiplication in the first argument of `Finsupp.bind` pulls out. -/
theorem smul_bind {α β R : Type*} [Semiring R] (r : R) (φ : α →₀ R) (f : α → β →₀ R) :
    bind (r • φ) f = r • bind φ f := by
  rw [bind_def, bind_def, sum_smul_index (fun a ↦ zero_smul R (f a)), smul_finsuppSum]
  refine sum_congr fun a _ ↦ ?_
  rw [mul_smul]

/-- Scalar multiplication in the second argument of `Finsupp.bind` pulls out over a commutative
semiring. -/
theorem bind_smul {α β R : Type*} [CommSemiring R] (φ : α →₀ R) (r : R) (f : α → β →₀ R) :
    bind φ (fun a ↦ r • f a) = r • bind φ f := by
  rw [bind_def, bind_def, smul_finsuppSum]
  refine sum_congr fun a _ ↦ ?_
  rw [← mul_smul, mul_comm (φ a) r, mul_smul]

/-- Associativity of Kleisli bind:
`bind (bind φ f) g = bind φ (fun a ↦ bind (f a) g)`. -/
theorem bind_assoc {α β γ R : Type*} [Semiring R]
    (φ : α →₀ R) (f : α → β →₀ R) (g : β → γ →₀ R) :
    bind (bind φ f) g = bind φ (fun a ↦ bind (f a) g) := by
  rw [bind_def, bind_def,
    sum_sum_index (fun b ↦ zero_smul R (g b)) (fun b s t ↦ add_smul s t (g b))]
  refine sum_congr fun a _ ↦ ?_
  dsimp only
  rw [bind_def, sum_smul_index (fun b ↦ zero_smul R (g b)), smul_finsuppSum]
  refine sum_congr fun b _ ↦ ?_
  rw [mul_smul]

/-- Kleisli bind expressed via pushforward and flattening:
`bind φ f = flatten (φ.mapDomain f)`. -/
theorem bind_eq_flatten_mapDomain {α β R : Type*} [Semiring R]
    (φ : α →₀ R) (f : α → β →₀ R) :
    bind φ f = flatten (φ.mapDomain f) := by
  rw [bind_def, flatten_apply,
    sum_mapDomain_index (fun ψ ↦ zero_smul R ψ) (fun ψ r s ↦ add_smul r s ψ)]

/-- Pushforward expressed via Kleisli bind with `unit ∘ f`:
`φ.mapDomain f = bind φ (unit ∘ f)`. -/
theorem mapDomain_eq_bind_unit {α β R : Type*} [Semiring R] (φ : α →₀ R) (f : α → β) :
    φ.mapDomain f = bind φ (unit ∘ f) := by
  rw [mapDomain, bind_def]
  refine sum_congr fun a _ ↦ ?_
  rw [Function.comp_apply, unit_def, smul_single_one]

/-- Pushing `bind φ f` forward along `g` pushes each kernel output `f a` forward along `g`. -/
theorem mapDomain_bind {α β γ R : Type*} [Semiring R]
    (φ : α →₀ R) (f : α → β →₀ R) (g : β → γ) :
    (bind φ f).mapDomain g = bind φ (fun a ↦ (f a).mapDomain g) := by
  rw [bind_def, ← mapDomain.addMonoidHom_apply, map_finsuppSum, bind_def]
  refine sum_congr fun a _ ↦ ?_
  rw [mapDomain.addMonoidHom_apply, mapDomain_smul]

/-- Binding a pushforward `φ.mapDomain f` against `g` agrees with binding `φ` against `g ∘ f`. -/
theorem bind_mapDomain {α β γ R : Type*} [Semiring R]
    (φ : α →₀ R) (f : α → β) (g : β → γ →₀ R) :
    bind (φ.mapDomain f) g = bind φ (g ∘ f) := by
  rw [bind_def, sum_mapDomain_index (fun b ↦ zero_smul R (g b)) (fun b r s ↦ add_smul r s (g b)),
    bind_def]
  rfl

/-- Kleisli composition of kernels `f : α → β →₀ R` and `g : β → γ →₀ R`. -/
noncomputable def kleisliComp {α β γ R : Type*} [Semiring R]
    (f : α → β →₀ R) (g : β → γ →₀ R) (a : α) : γ →₀ R :=
  Finsupp.bind (f a) g

/-- Definitional unfolding of `Finsupp.kleisliComp`. -/
theorem kleisliComp_def {α β γ R : Type*} [Semiring R]
    (f : α → β →₀ R) (g : β → γ →₀ R) :
    kleisliComp f g = fun a ↦ Finsupp.bind (f a) g :=
  rfl

/-- Pointwise evaluation of `Finsupp.kleisliComp`. -/
@[simp]
theorem kleisliComp_apply {α β γ R : Type*} [Semiring R]
    (f : α → β →₀ R) (g : β → γ →₀ R) (a : α) :
    kleisliComp f g a = Finsupp.bind (f a) g :=
  rfl

/-- Left identity for Kleisli composition: `kleisliComp unit f = f`. -/
theorem kleisliComp_unit_left {α β R : Type*} [Semiring R] (f : α → β →₀ R) :
    kleisliComp unit f = f := by
  ext a b
  rw [kleisliComp_apply, bind_unit_left]

/-- Right identity for Kleisli composition: `kleisliComp f unit = f`. -/
theorem kleisliComp_unit_right {α β R : Type*} [Semiring R] (f : α → β →₀ R) :
    kleisliComp f unit = f := by
  ext a b
  rw [kleisliComp_apply, bind_unit_right]

/-- Associativity of Kleisli composition. -/
theorem kleisliComp_assoc {α β γ δ R : Type*} [Semiring R]
    (f : α → β →₀ R) (g : β → γ →₀ R) (h : γ → δ →₀ R) :
    kleisliComp (kleisliComp f g) h = kleisliComp f (kleisliComp g h) := by
  ext a d
  rw [kleisliComp_apply, kleisliComp_apply, bind_assoc]
  rfl

/-! ### Total mass and multiset compatibility -/

/-- The total mass of any unit Dirac mass `unit x` is `1`. -/
@[simp]
theorem totalMass_unit {α R : Type*} [Semiring R] (x : α) :
    totalMass (unit x : α →₀ R) = 1 := by
  rw [unit_def, totalMass_single]

/-- Total mass of a flattened configuration:
`totalMass (flatten Φ) = Φ.sum fun φ r ↦ r * totalMass φ`. -/
theorem totalMass_flatten {α R : Type*} [Semiring R] (Φ : (α →₀ R) →₀ R) :
    totalMass (flatten Φ) = Φ.sum fun φ r ↦ r * totalMass φ := by
  rw [flatten_apply, totalMass_finsuppSum]
  refine sum_congr fun φ _ ↦ totalMass_smul _ φ

/-- Total mass of a Kleisli bind:
`totalMass (bind φ f) = φ.sum fun a r ↦ r * totalMass (f a)`. -/
theorem totalMass_bind {α β R : Type*} [Semiring R] (φ : α →₀ R) (f : α → β →₀ R) :
    totalMass (bind φ f) = φ.sum fun a r ↦ r * totalMass (f a) := by
  rw [bind_def, totalMass_finsuppSum]
  refine sum_congr fun a _ ↦ totalMass_smul _ (f a)

/-- Converting `unit x : α →₀ ℕ` to a multiset yields the singleton `{x}`. -/
theorem toMultiset_unit {α : Type*} (x : α) :
    (unit x : α →₀ ℕ).toMultiset = {x} := by
  rw [unit_def, toMultiset_single, one_nsmul]

private theorem nsmul_multiset_bind {α β : Type*} (n : ℕ) (s : Multiset α)
    (g : α → Multiset β) :
    (n • s).bind g = n • s.bind g := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, Multiset.add_bind, ih]

/-- Over `ℕ`, `Finsupp.toMultiset` intertwines `Finsupp.bind` with `Multiset.bind`. -/
theorem toMultiset_bind {α β : Type*} (φ : α →₀ ℕ) (f : α → β →₀ ℕ) :
    (bind φ f).toMultiset = φ.toMultiset.bind fun a ↦ (f a).toMultiset := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add a n ψ _ _ ih =>
    rw [bind_add_left, bind_single, toMultiset_add, toMultiset.map_nsmul, ih,
      toMultiset_add, toMultiset_single, Multiset.add_bind, nsmul_multiset_bind,
      Multiset.singleton_bind]

/-- Over `ℕ`, `Finsupp.toMultiset` intertwines `Finsupp.flatten` with `Multiset.bind` along
`Finsupp.toMultiset`. -/
theorem toMultiset_flatten {α : Type*} (Φ : (α →₀ ℕ) →₀ ℕ) :
    (flatten Φ).toMultiset = Φ.toMultiset.bind Finsupp.toMultiset := by
  have h : flatten Φ = bind Φ id := by simp [flatten_apply, bind_def]
  rw [h, toMultiset_bind]
  rfl

end Finsupp

namespace CategoryTheory.Monad

universe u

/-- The monad on `Type u` sending a type `X` to `X →₀ R`, maps `f` to `Finsupp.mapDomain f`,
unit to `Finsupp.unit`, and multiplication to `Finsupp.flatten`. -/
noncomputable def finsuppMonad (R : Type) [Semiring R] : CategoryTheory.Monad (Type u) where
  obj X := X →₀ R
  map f := ↾(Finsupp.mapDomain f)
  map_id X := by
    ext φ : 3
    simp
  map_comp f g := by
    ext φ : 3
    simp [Finsupp.mapDomain_fun_comp]
  η :=
    { app X := ↾Finsupp.unit
      naturality X Y f := by
        ext x : 3
        simp [Finsupp.unit_def] }
  μ :=
    { app X := ↾Finsupp.flatten
      naturality X Y f := by
        ext Φ : 3
        dsimp only
        exact (Finsupp.mapDomain_flatten Φ f).symm }
  assoc X := by
    ext Ψ : 3
    dsimp only
    exact (Finsupp.flatten_flatten Ψ).symm
  left_unit X := by
    ext φ : 3
    simp
  right_unit X := by
    ext φ : 3
    simp [Finsupp.flatten_mapDomain_unit]

/-- Object action of `CategoryTheory.Monad.finsuppMonad`. -/
@[simp]
theorem finsuppMonad_obj (R : Type) [Semiring R] (X : Type u) :
    (finsuppMonad R).obj X = (X →₀ R) :=
  rfl

/-- Morphism action of `CategoryTheory.Monad.finsuppMonad`. -/
@[simp]
theorem finsuppMonad_map (R : Type) [Semiring R] {X Y : Type u} (f : X ⟶ Y) :
    (finsuppMonad R).map f = ↾(Finsupp.mapDomain f) :=
  rfl

/-- Unit component of `CategoryTheory.Monad.finsuppMonad`. -/
@[simp]
theorem finsuppMonad_η_app (R : Type) [Semiring R] (X : Type u) :
    (finsuppMonad R).η.app X = ↾Finsupp.unit :=
  rfl

/-- Multiplication component of `CategoryTheory.Monad.finsuppMonad`. -/
@[simp]
theorem finsuppMonad_μ_app (R : Type) [Semiring R] (X : Type u) :
    (finsuppMonad R).μ.app X = ↾Finsupp.flatten :=
  rfl

end CategoryTheory.Monad
