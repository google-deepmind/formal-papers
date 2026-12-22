module

public import PaperLib.Data.Finsupp.Mass
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Data.Finsupp.Multiset

/-!
# List Accumulation and Free Commutative Monoids

This module defines list accumulation `List.toFinsuppCount` into finitely supported functions
`α →₀ R`, establishes its monoid homomorphism, length-to-mass, pushforward naturality,
permutation invariance, and multiset compatibility laws, lifts accumulation to a multiplicative
homomorphism `FreeMonoid.toFinsuppHom : FreeMonoid α →* Multiplicative (α →₀ ℕ)`, and proves the
universal property `Finsupp.freeAddCommMonoidLift` exhibiting `α →₀ ℕ` as the free commutative
additive monoid on `α`.

## Main declarations

- `List.toFinsuppCount`: accumulates a list `l : List α` into `α →₀ R` by summing unit Dirac
  masses `Finsupp.single x 1`.
- `List.toFinsuppCount_def`, `List.toFinsuppCount_nil`, `List.toFinsuppCount_cons`,
  `List.toFinsuppCount_singleton`, `List.toFinsuppCount_append`, `List.toFinsuppCount_apply`,
  `List.totalMass_toFinsuppCount`, `List.toFinsuppCount_map`, `List.Perm.toFinsuppCount_eq`,
  `List.toFinsuppCount_eq_iff`, `List.toMultiset_toFinsuppCount`,
  `List.toFinsuppCount_surjective`: algebraic, mass, naturality, permutation, and multiset
  identities for `List.toFinsuppCount`.
- `FreeMonoid.toFinsuppHom`, `FreeMonoid.toFinsuppHom_def`, `FreeMonoid.toFinsuppHom_of`,
  `FreeMonoid.toFinsuppHom_ofList`, `FreeMonoid.toFinsuppHom_apply`,
  `FreeMonoid.toFinsuppHom_naturality`, `FreeMonoid.toFinsuppHom_naturality_apply`,
  `FreeMonoid.toFinsuppHom_surjective`: the canonical monoid homomorphism from `FreeMonoid α`
  to `Multiplicative (α →₀ ℕ)` and its naturality with respect to `FreeMonoid.map` and
  `Finsupp.mapDomain`.
- `Finsupp.freeAddCommMonoidLift`, `Finsupp.freeAddCommMonoidLift_apply`,
  `Finsupp.freeAddCommMonoidLift_apply_single`, `Finsupp.freeAddCommMonoidLift_symm_apply`,
  `Finsupp.freeAddCommMonoidLift_single`, `Finsupp.freeAddCommMonoidLift_unique`,
  `Finsupp.freeAddCommMonoidLift_comp_mapDomain`, `Finsupp.freeAddCommMonoidLift_mapDomain`,
  `Finsupp.comp_freeAddCommMonoidLift`, `Finsupp.map_freeAddCommMonoidLift`,
  `Finsupp.freeAddCommMonoidLift_toFinsuppCount`, `Finsupp.freeAddCommMonoidLift_const_one`,
  `Finsupp.freeAddCommMonoidLift_const_one_nat`: the universal property of `α →₀ ℕ` as the free
  commutative additive monoid on `α`, its naturality, list-fold compatibility, and
  specialization to `Finsupp.totalMass`.

## References

* Bart Jacobs, Michael Johnson, Richard Buckland, *Counting Votes with Multisets*,
  arXiv:2606.05218 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-- Accumulate a list `l : List α` into a finitely supported function `α →₀ R` by summing the unit
Dirac masses `Finsupp.single x 1` over the entries of `l`. -/
noncomputable def toFinsuppCount {α R : Type*} [AddCommMonoidWithOne R] (l : List α) : α →₀ R :=
  (l.map fun x ↦ Finsupp.single x (1 : R)).sum

/-- Definitional unfolding of `List.toFinsuppCount`. -/
theorem toFinsuppCount_def {α R : Type*} [AddCommMonoidWithOne R] (l : List α) :
    (l.toFinsuppCount : α →₀ R) = (l.map fun x ↦ Finsupp.single x (1 : R)).sum :=
  rfl

/-- The accumulation of the empty list `[]` is `0`. -/
@[simp]
theorem toFinsuppCount_nil {α R : Type*} [AddCommMonoidWithOne R] :
    (([] : List α).toFinsuppCount : α →₀ R) = 0 := by
  simp [toFinsuppCount]

/-- Accumulating `x :: l` adds the unit Dirac mass `Finsupp.single x 1` to `l.toFinsuppCount`. -/
@[simp]
theorem toFinsuppCount_cons {α R : Type*} [AddCommMonoidWithOne R] (x : α) (l : List α) :
    ((x :: l).toFinsuppCount : α →₀ R) = Finsupp.single x 1 + l.toFinsuppCount := by
  simp [toFinsuppCount]

/-- Accumulating a singleton list `[x]` yields `Finsupp.single x 1`. -/
@[simp 1100]
theorem toFinsuppCount_singleton {α R : Type*} [AddCommMonoidWithOne R] (x : α) :
    (([x] : List α).toFinsuppCount : α →₀ R) = Finsupp.single x 1 := by
  simp

/-- List accumulation is additive with respect to list concatenation `l₁ ++ l₂`. -/
@[simp]
theorem toFinsuppCount_append {α R : Type*} [AddCommMonoidWithOne R] (l₁ l₂ : List α) :
    ((l₁ ++ l₂).toFinsuppCount : α →₀ R) = l₁.toFinsuppCount + l₂.toFinsuppCount := by
  simp [toFinsuppCount]

/-- Pointwise evaluation of `List.toFinsuppCount`: the value at `a : α` is the cast of the
occurrence count `l.count a` into `R`. -/
theorem toFinsuppCount_apply {α R : Type*} [AddCommMonoidWithOne R] [DecidableEq α]
    (l : List α) (a : α) :
    (l.toFinsuppCount : α →₀ R) a = (l.count a : R) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [toFinsuppCount_cons, add_apply, ih, count_cons, Finsupp.single_apply]
    by_cases hxa : x = a
    · simp [hxa, add_comm]
    · simp [hxa, Ne.symm hxa]

/-- The total mass of the accumulation of `l : List α` in `α →₀ R` equals `(l.length : R)`. -/
theorem totalMass_toFinsuppCount {α R : Type*} [AddCommMonoidWithOne R] (l : List α) :
    Finsupp.totalMass (l.toFinsuppCount : α →₀ R) = (l.length : R) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_comm]

/-- Naturality of `List.toFinsuppCount` with respect to `List.map` and `Finsupp.mapDomain`. -/
theorem toFinsuppCount_map {α β R : Type*} [AddCommMonoidWithOne R] (l : List α) (f : α → β) :
    ((l.map f).toFinsuppCount : β →₀ R) = (l.toFinsuppCount : α →₀ R).mapDomain f := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finsupp.mapDomain_add, ih]

/-- Permutation-equivalent lists accumulate to the same finitely supported function. -/
theorem Perm.toFinsuppCount_eq {α R : Type*} [AddCommMonoidWithOne R] {l₁ l₂ : List α}
    (h : l₁ ~ l₂) :
    (l₁.toFinsuppCount : α →₀ R) = l₂.toFinsuppCount := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- When `R` has characteristic zero, two lists have the same accumulation in `α →₀ R` if and
only if they are permutation-equivalent. -/
theorem toFinsuppCount_eq_iff {α R : Type*} [AddCommMonoidWithOne R] [CharZero R]
    (l₁ l₂ : List α) :
    (l₁.toFinsuppCount : α →₀ R) = l₂.toFinsuppCount ↔ l₁ ~ l₂ := by
  refine ⟨fun h ↦ ?_, Perm.toFinsuppCount_eq⟩
  classical
  rw [perm_iff_count]
  intro a
  have ha := DFunLike.congr_fun h a
  rw [toFinsuppCount_apply, toFinsuppCount_apply] at ha
  exact Nat.cast_injective ha

/-- Converting the `ℕ`-valued list accumulation `(l.toFinsuppCount : α →₀ ℕ)` to a `Multiset`
recovers the multiset coercion `↑l`. -/
@[simp]
theorem toMultiset_toFinsuppCount {α : Type*} (l : List α) :
    (l.toFinsuppCount : α →₀ ℕ).toMultiset = ↑l := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finsupp.toMultiset_add, ih]

/-- The `ℕ`-valued list accumulation map `List.toFinsuppCount : List α → (α →₀ ℕ)` is
surjective. -/
theorem toFinsuppCount_surjective (α : Type*) :
    Function.Surjective (toFinsuppCount : List α → α →₀ ℕ) := by
  classical
  intro φ
  refine ⟨φ.toMultiset.toList, Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp ?_⟩
  simp

end List

namespace FreeMonoid

/-- The canonical monoid homomorphism from `FreeMonoid α` to `Multiplicative (α →₀ ℕ)` sending
each generator `FreeMonoid.of x` to `Multiplicative.ofAdd (Finsupp.single x 1)`. -/
noncomputable def toFinsuppHom (α : Type*) : FreeMonoid α →* Multiplicative (α →₀ ℕ) :=
  FreeMonoid.lift fun x ↦ Multiplicative.ofAdd (Finsupp.single x 1)

/-- Definitional unfolding of `FreeMonoid.toFinsuppHom`. -/
theorem toFinsuppHom_def (α : Type*) :
    toFinsuppHom α = FreeMonoid.lift fun x ↦ Multiplicative.ofAdd (Finsupp.single x 1) :=
  rfl

/-- Evaluating `FreeMonoid.toFinsuppHom` on a generator `FreeMonoid.of x` yields
`Multiplicative.ofAdd (Finsupp.single x 1)`. -/
@[simp]
theorem toFinsuppHom_of {α : Type*} (x : α) :
    toFinsuppHom α (of x) = Multiplicative.ofAdd (Finsupp.single x 1) :=
  rfl

/-- Evaluating `FreeMonoid.toFinsuppHom` on `ofList l` yields
`Multiplicative.ofAdd (l.toFinsuppCount : α →₀ ℕ)`. -/
@[simp]
theorem toFinsuppHom_ofList {α : Type*} (l : List α) :
    toFinsuppHom α (ofList l) = Multiplicative.ofAdd (l.toFinsuppCount : α →₀ ℕ) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [ofList_cons, map_mul, toFinsuppHom_of, ih, List.toFinsuppCount_cons]
    rfl

/-- Evaluating `FreeMonoid.toFinsuppHom` on `x : FreeMonoid α` yields
`Multiplicative.ofAdd (x.toList.toFinsuppCount : α →₀ ℕ)`. -/
theorem toFinsuppHom_apply {α : Type*} (x : FreeMonoid α) :
    toFinsuppHom α x = Multiplicative.ofAdd (x.toList.toFinsuppCount : α →₀ ℕ) := by
  simpa using toFinsuppHom_ofList x.toList

/-- Naturality of `FreeMonoid.toFinsuppHom` with respect to `FreeMonoid.map f` and
`Finsupp.mapDomain f`. -/
theorem toFinsuppHom_naturality {α β : Type*} (f : α → β) :
    (toFinsuppHom β).comp (map f) =
      (Finsupp.mapDomain.addMonoidHom f).toMultiplicative.comp (toFinsuppHom α) := by
  ext x
  simp

/-- Pointwise naturality of `FreeMonoid.toFinsuppHom`: mapping along `f : α → β` in `FreeMonoid`
corresponds to `Finsupp.mapDomain f`. -/
theorem toFinsuppHom_naturality_apply {α β : Type*} (f : α → β) (x : FreeMonoid α) :
    toFinsuppHom β (map f x) =
      Multiplicative.ofAdd ((toFinsuppHom α x).toAdd.mapDomain f) :=
  DFunLike.congr_fun (toFinsuppHom_naturality f) x

/-- The homomorphism `FreeMonoid.toFinsuppHom α` is surjective. -/
theorem toFinsuppHom_surjective (α : Type*) : Function.Surjective (toFinsuppHom α) := by
  intro y
  obtain ⟨l, hl⟩ := List.toFinsuppCount_surjective α y.toAdd
  refine ⟨ofList l, ?_⟩
  rw [toFinsuppHom_ofList, hl, ofAdd_toAdd]

end FreeMonoid

namespace Finsupp

/-- The universal property of `α →₀ ℕ` as the free commutative additive monoid on `α`:
maps `g : α → M` into an additive commutative monoid `M` correspond naturally and additively
to additive monoid homomorphisms `(α →₀ ℕ) →+ M` sending `Finsupp.single a 1` to `g a`. -/
noncomputable def freeAddCommMonoidLift {α M : Type*} [AddCommMonoid M] :
    (α → M) ≃+ ((α →₀ ℕ) →+ M) :=
  (AddEquiv.piCongrRight fun _ ↦ multiplesAddHom M).trans Finsupp.liftAddHom

/-- Pointwise evaluation of `Finsupp.freeAddCommMonoidLift g` on `φ : α →₀ ℕ` as the finite
sum `φ.sum fun a n ↦ n • g a`. -/
theorem freeAddCommMonoidLift_apply {α M : Type*} [AddCommMonoid M]
    (g : α → M) (φ : α →₀ ℕ) :
    freeAddCommMonoidLift g φ = φ.sum fun a n ↦ n • g a :=
  rfl

/-- Evaluating `Finsupp.freeAddCommMonoidLift g` on a unit generator `Finsupp.single a 1`
returns `g a`. -/
@[simp]
theorem freeAddCommMonoidLift_apply_single {α M : Type*} [AddCommMonoid M]
    (g : α → M) (a : α) :
    freeAddCommMonoidLift g (single a 1) = g a := by
  simp [freeAddCommMonoidLift]

/-- Evaluating `Finsupp.freeAddCommMonoidLift g` on `Finsupp.single a n` returns `n • g a`. -/
theorem freeAddCommMonoidLift_single {α M : Type*} [AddCommMonoid M]
    (g : α → M) (a : α) (n : ℕ) :
    freeAddCommMonoidLift g (single a n) = n • g a := by
  simp [freeAddCommMonoidLift]

/-- Evaluating the inverse of `Finsupp.freeAddCommMonoidLift` on `f : (α →₀ ℕ) →+ M` recovers
`fun a ↦ f (Finsupp.single a 1)`. -/
@[simp]
theorem freeAddCommMonoidLift_symm_apply {α M : Type*} [AddCommMonoid M]
    (f : (α →₀ ℕ) →+ M) (a : α) :
    freeAddCommMonoidLift.symm f a = f (single a 1) :=
  rfl

/-- Any additive monoid homomorphism `f : (α →₀ ℕ) →+ M` agreeing with `g` on all unit
generators `Finsupp.single a 1` equals `Finsupp.freeAddCommMonoidLift g`. -/
theorem freeAddCommMonoidLift_unique {α M : Type*} [AddCommMonoid M] {g : α → M}
    (f : (α →₀ ℕ) →+ M) (hf : ∀ a, f (single a 1) = g a) :
    f = freeAddCommMonoidLift g :=
  freeAddCommMonoidLift.symm_apply_eq.mp (funext hf)

/-- Naturality of `Finsupp.freeAddCommMonoidLift` in the index type with respect to
`Finsupp.mapDomain`. -/
theorem freeAddCommMonoidLift_comp_mapDomain {α β M : Type*} [AddCommMonoid M]
    (f : α → β) (g : β → M) :
    (freeAddCommMonoidLift g).comp (mapDomain.addMonoidHom f) =
      freeAddCommMonoidLift (g ∘ f) := by
  apply freeAddCommMonoidLift_unique
  intro a
  simp

/-- Pointwise naturality of `Finsupp.freeAddCommMonoidLift` with respect to
`Finsupp.mapDomain`. -/
theorem freeAddCommMonoidLift_mapDomain {α β M : Type*} [AddCommMonoid M]
    (f : α → β) (g : β → M) (φ : α →₀ ℕ) :
    freeAddCommMonoidLift g (φ.mapDomain f) = freeAddCommMonoidLift (g ∘ f) φ :=
  DFunLike.congr_fun (freeAddCommMonoidLift_comp_mapDomain f g) φ

/-- Naturality of `Finsupp.freeAddCommMonoidLift` in the target additive commutative monoid. -/
theorem comp_freeAddCommMonoidLift {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (h : M →+ N) (g : α → M) :
    h.comp (freeAddCommMonoidLift g) = freeAddCommMonoidLift (h ∘ g) := by
  apply freeAddCommMonoidLift_unique
  intro a
  simp

/-- Pointwise naturality of `Finsupp.freeAddCommMonoidLift` under postcomposition by an additive
monoid homomorphism `h : M →+ N`. -/
theorem map_freeAddCommMonoidLift {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (h : M →+ N) (g : α → M) (φ : α →₀ ℕ) :
    h (freeAddCommMonoidLift g φ) = freeAddCommMonoidLift (h ∘ g) φ :=
  DFunLike.congr_fun (comp_freeAddCommMonoidLift h g) φ

/-- Evaluating `Finsupp.freeAddCommMonoidLift g` on the `ℕ`-valued list accumulation
`l.toFinsuppCount` folds `g` over `l` as `(l.map g).sum`. -/
theorem freeAddCommMonoidLift_toFinsuppCount {α M : Type*} [AddCommMonoid M]
    (g : α → M) (l : List α) :
    freeAddCommMonoidLift g l.toFinsuppCount = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

/-- Specializing `Finsupp.freeAddCommMonoidLift` to the constant map `fun _ ↦ (1 : R)` computes
the total mass of `φ.mapRange Nat.cast Nat.cast_zero : α →₀ R`. -/
theorem freeAddCommMonoidLift_const_one {α R : Type*} [AddCommMonoidWithOne R] (φ : α →₀ ℕ) :
    freeAddCommMonoidLift (fun _ : α ↦ (1 : R)) φ =
      totalMass (φ.mapRange Nat.cast Nat.cast_zero : α →₀ R) := by
  induction φ using Finsupp.induction with
  | zero => simp
  | single_add a n φ _ _ ih =>
    rw [map_add, freeAddCommMonoidLift_single, ih, mapRange_add Nat.cast_add, mapRange_single,
      totalMass_add, totalMass_single, nsmul_one]

/-- Over `ℕ`, `Finsupp.freeAddCommMonoidLift (fun _ ↦ 1)` coincides with `Finsupp.totalMass`. -/
theorem freeAddCommMonoidLift_const_one_nat {α : Type*} :
    freeAddCommMonoidLift (fun _ : α ↦ (1 : ℕ)) = totalMass :=
  (freeAddCommMonoidLift_unique totalMass fun a ↦ totalMass_single a 1).symm

end Finsupp
