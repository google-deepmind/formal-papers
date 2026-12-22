module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Semigroup Multiplicative Characters, Involution Parity, and $\chi$-Additivity

Foundational theory of multiplicative, additive, central, involution-even, involution-odd, and
$\chi$-additive functions on semigroups, together with Dedekind's linear independence of nonzero
semigroup characters (Stetkær 2013, Theorem 3.18(b)), agreement on $S^2$, Stetkær Corollary 3.19,
Stetkær Exercise 1.1(b), and the vanishing of $\chi$-additive linear combinations of
multiplicative functions.

## Main declarations

- `Function.IsSemigroupMultiplicative`, `Function.isSemigroupMultiplicative_def`,
  `Function.isSemigroupMultiplicative_iff`, `Function.isSemigroupMultiplicative_congr`:
  multiplicative functions on a magma/semigroup.
- `Function.IsSemigroupAdditive`, `Function.isSemigroupAdditive_def`,
  `Function.isSemigroupAdditive_iff`, `Function.isSemigroupAdditive_congr`:
  additive functions on a magma/semigroup.
- `Function.IsCentralMap`, `Function.isCentralMap_def`, `Function.isCentralMap_iff`:
  central functions satisfying `f (x * y) = f (y * x)`.
- `Function.IsInvolutionEven`, `Function.IsInvolutionOdd`,
  `Function.involutionEvenPart`, `Function.involutionOddPart`:
  even/odd predicates and projections with respect to an involution `σ`.
- `Function.IsChiAdditive`, `Function.isChiAdditive_def`, `Function.isChiAdditive_iff`,
  `Function.IsChiAdditive.eq_zero_of_eq_sum_isSemigroupMultiplicative`:
  $\chi$-additive functions solving the special sine addition law
  $\varphi(xy) = \varphi(x)\chi(y) + \chi(x)\varphi(y)$ and vanishing of character combinations.
- `Function.linearIndependent_isSemigroupMultiplicative`,
  `Function.eq_of_isSemigroupMultiplicative_eq_on_mul`,
  `Function.add_eq_add_of_isSemigroupMultiplicative`,
  `Function.eq_zero_of_mul_add_mul_symm_eq_zero`:
  Dedekind's character independence on semigroups, uniqueness from $S^2$, and bilateral
  annihilation.
- `Function.not_linearIndependent_isSemigroupMultiplicative_with_zero`:
  hypothesis-sharpness witness for Dedekind's linear independence.

## References

* Omar Ajebbar, Elhoucien Elqorachi, *A generalization of the Cosine-Sine functional equation on
  a semigroup*, arXiv:2312.05285 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Function

section MultiplicativeAdditiveCentral

/-- A function `f : S → R` is **multiplicative** if `f (x * y) = f x * f y` for all `x, y : S`. -/
@[expose] def IsSemigroupMultiplicative {S R : Type*} [Mul S] [Mul R] (f : S → R) : Prop :=
  Semigroup.IsMultiplicative f

/-- Definitional equality for `Function.IsSemigroupMultiplicative`. -/
theorem isSemigroupMultiplicative_def {S R : Type*} [Mul S] [Mul R] (f : S → R) :
    IsSemigroupMultiplicative f = ∀ x y : S, f (x * y) = f x * f y :=
  rfl

/-- Characterization of `Function.IsSemigroupMultiplicative`. -/
@[simp, grind =]
theorem isSemigroupMultiplicative_iff {S R : Type*} [Mul S] [Mul R] (f : S → R) :
    IsSemigroupMultiplicative f ↔ ∀ x y : S, f (x * y) = f x * f y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsSemigroupMultiplicative`. -/
theorem isSemigroupMultiplicative_congr {S R : Type*} [Mul S] [Mul R] {f₁ f₂ : S → R}
    (h : ∀ x : S, f₁ x = f₂ x) :
    IsSemigroupMultiplicative f₁ ↔ IsSemigroupMultiplicative f₂ :=
  Semigroup.isMultiplicative_congr h

/-- The zero function into a `MulZeroClass` is multiplicative. -/
theorem isSemigroupMultiplicative_zero (S R : Type*) [Mul S] [MulZeroClass R] :
    IsSemigroupMultiplicative (fun _ : S ↦ (0 : R)) :=
  Semigroup.isMultiplicative_zero S R

/-- The constant function `1` into a `MulOneClass` is multiplicative. -/
theorem isSemigroupMultiplicative_one (S R : Type*) [Mul S] [MulOneClass R] :
    IsSemigroupMultiplicative (fun _ : S ↦ (1 : R)) :=
  Semigroup.isMultiplicative_one S R

/-- Product of two multiplicative functions into a commutative semigroup is multiplicative. -/
theorem IsSemigroupMultiplicative.mul {S R : Type*} [Mul S] [CommSemigroup R] {f g : S → R}
    (hf : IsSemigroupMultiplicative f) (hg : IsSemigroupMultiplicative g) :
    IsSemigroupMultiplicative (fun x ↦ f x * g x) :=
  Semigroup.IsMultiplicative.mul hf hg

/-- Precomposition of a multiplicative function with a semigroup homomorphism is multiplicative. -/
theorem IsSemigroupMultiplicative.comp_mulHom {S₁ S₂ R : Type*} [Mul S₁] [Mul S₂] [Mul R]
    {f : S₂ → R} (hf : IsSemigroupMultiplicative f) (σ : S₁ →ₙ* S₂) :
    IsSemigroupMultiplicative (f ∘ σ) :=
  Semigroup.IsMultiplicative.comp_mulHom hf σ

/-- A function `f : S → M` is **additive** on a magma `S` if `f (x * y) = f x + f y` for all
`x, y : S`. -/
@[expose] def IsSemigroupAdditive {S M : Type*} [Mul S] [Add M] (f : S → M) : Prop :=
  Semigroup.IsAdditive f

/-- Definitional equality for `Function.IsSemigroupAdditive`. -/
theorem isSemigroupAdditive_def {S M : Type*} [Mul S] [Add M] (f : S → M) :
    IsSemigroupAdditive f = ∀ x y : S, f (x * y) = f x + f y :=
  rfl

/-- Characterization of `Function.IsSemigroupAdditive`. -/
@[simp, grind =]
theorem isSemigroupAdditive_iff {S M : Type*} [Mul S] [Add M] (f : S → M) :
    IsSemigroupAdditive f ↔ ∀ x y : S, f (x * y) = f x + f y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsSemigroupAdditive`. -/
theorem isSemigroupAdditive_congr {S M : Type*} [Mul S] [Add M] {f₁ f₂ : S → M}
    (h : ∀ x : S, f₁ x = f₂ x) :
    IsSemigroupAdditive f₁ ↔ IsSemigroupAdditive f₂ := by
  simp only [isSemigroupAdditive_iff, h]

/-- The zero function into an `AddZeroClass` is additive on a magma. -/
theorem isSemigroupAdditive_zero (S M : Type*) [Mul S] [AddZeroClass M] :
    IsSemigroupAdditive (fun _ : S ↦ (0 : M)) :=
  Semigroup.isAdditive_zero

/-- Sum of two additive functions into an `AddCommSemigroup` is additive. -/
theorem IsSemigroupAdditive.add {S M : Type*} [Mul S] [AddCommSemigroup M] {f g : S → M}
    (hf : IsSemigroupAdditive f) (hg : IsSemigroupAdditive g) :
    IsSemigroupAdditive (fun x ↦ f x + g x) :=
  Semigroup.IsAdditive.add hf hg

/-- Scalar multiple of an additive function into a module is additive. -/
theorem IsSemigroupAdditive.smul {S R M : Type*} [Mul S] [AddCommMonoid M] [DistribSMul R M]
    {f : S → M} (hf : IsSemigroupAdditive f) (c : R) :
    IsSemigroupAdditive (fun x ↦ c • f x) :=
  Semigroup.IsAdditive.smul c hf

/-- Precomposition of an additive function with a semigroup homomorphism is additive. -/
theorem IsSemigroupAdditive.comp_mulHom {S₁ S₂ M : Type*} [Mul S₁] [Mul S₂] [Add M]
    {f : S₂ → M} (hf : IsSemigroupAdditive f) (σ : S₁ →ₙ* S₂) :
    IsSemigroupAdditive (f ∘ σ) :=
  Semigroup.IsAdditive.comp_mulHom hf σ

/-- A function `f : S → α` on a magma `S` is **central** if `f (x * y) = f (y * x)` for all
`x, y : S`. -/
@[expose] def IsCentralMap {S α : Type*} [Mul S] (f : S → α) : Prop :=
  Semigroup.IsCentral f

/-- Definitional equality for `Function.IsCentralMap`. -/
theorem isCentralMap_def {S α : Type*} [Mul S] (f : S → α) :
    IsCentralMap f = ∀ x y : S, f (x * y) = f (y * x) :=
  rfl

/-- Characterization of `Function.IsCentralMap`. -/
@[simp, grind =]
theorem isCentralMap_iff {S α : Type*} [Mul S] (f : S → α) :
    IsCentralMap f ↔ ∀ x y : S, f (x * y) = f (y * x) :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsCentralMap`. -/
theorem isCentralMap_congr {S α : Type*} [Mul S] {f₁ f₂ : S → α}
    (h : ∀ x : S, f₁ x = f₂ x) :
    IsCentralMap f₁ ↔ IsCentralMap f₂ := by
  simp only [isCentralMap_iff, h]

/-- Every multiplicative function into a commutative magma is central. -/
theorem IsSemigroupMultiplicative.isCentralMap {S R : Type*} [Mul S] [CommMagma R] {f : S → R}
    (hf : IsSemigroupMultiplicative f) : IsCentralMap f :=
  Semigroup.IsMultiplicative.isCentral hf

/-- Every additive function into an additive commutative magma is central. -/
theorem IsSemigroupAdditive.isCentralMap {S M : Type*} [Mul S] [AddCommMagma M] {f : S → M}
    (hf : IsSemigroupAdditive f) : IsCentralMap f :=
  Semigroup.IsAdditive.isCentral hf

end MultiplicativeAdditiveCentral

section InvolutionParity

/-- A function `f : α → M` is **even** with respect to `σ : α → α` if `f (σ x) = f x` for all
`x : α`. -/
@[expose] def IsInvolutionEven {α M : Type*} (σ : α → α) (f : α → M) : Prop :=
  Semigroup.IsInvolutionEven σ f

/-- Definitional equality for `Function.IsInvolutionEven`. -/
theorem isInvolutionEven_def {α M : Type*} (σ : α → α) (f : α → M) :
    IsInvolutionEven σ f = ∀ x : α, f (σ x) = f x :=
  rfl

/-- Characterization of `Function.IsInvolutionEven`. -/
@[simp, grind =]
theorem isInvolutionEven_iff {α M : Type*} (σ : α → α) (f : α → M) :
    IsInvolutionEven σ f ↔ ∀ x : α, f (σ x) = f x :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsInvolutionEven`. -/
theorem isInvolutionEven_congr {α M : Type*} (σ : α → α) {f₁ f₂ : α → M}
    (h : ∀ x : α, f₁ x = f₂ x) :
    IsInvolutionEven σ f₁ ↔ IsInvolutionEven σ f₂ := by
  simp only [isInvolutionEven_iff, h]

/-- The zero function is even with respect to any map `σ`. -/
theorem isInvolutionEven_zero {α M : Type*} [Zero M] (σ : α → α) :
    IsInvolutionEven σ (fun _ : α ↦ (0 : M)) :=
  fun _ ↦ rfl

/-- Sum of two `σ`-even functions is `σ`-even. -/
theorem IsInvolutionEven.add {α M : Type*} [Add M] {σ : α → α} {f g : α → M}
    (hf : IsInvolutionEven σ f) (hg : IsInvolutionEven σ g) :
    IsInvolutionEven σ (fun x ↦ f x + g x) :=
  fun x ↦ by dsimp only; rw [hf x, hg x]

/-- Scalar multiple of a `σ`-even function is `σ`-even. -/
theorem IsInvolutionEven.smul {α R M : Type*} [SMul R M] {σ : α → α} {f : α → M}
    (hf : IsInvolutionEven σ f) (c : R) :
    IsInvolutionEven σ (fun x ↦ c • f x) :=
  fun x ↦ by dsimp only; rw [hf x]

/-- Product of two `σ`-even functions is `σ`-even. -/
theorem IsInvolutionEven.mul {α R : Type*} [Mul R] {σ : α → α} {f g : α → R}
    (hf : IsInvolutionEven σ f) (hg : IsInvolutionEven σ g) :
    IsInvolutionEven σ (fun x ↦ f x * g x) :=
  fun x ↦ by dsimp only; rw [hf x, hg x]

/-- A function `f : α → M` is **odd** with respect to `σ : α → α` if `f (σ x) = -f x` for all
`x : α`. -/
@[expose] def IsInvolutionOdd {α M : Type*} [Neg M] (σ : α → α) (f : α → M) : Prop :=
  Semigroup.IsInvolutionOdd σ f

/-- Definitional equality for `Function.IsInvolutionOdd`. -/
theorem isInvolutionOdd_def {α M : Type*} [Neg M] (σ : α → α) (f : α → M) :
    IsInvolutionOdd σ f = ∀ x : α, f (σ x) = -f x :=
  rfl

/-- Characterization of `Function.IsInvolutionOdd`. -/
@[simp, grind =]
theorem isInvolutionOdd_iff {α M : Type*} [Neg M] (σ : α → α) (f : α → M) :
    IsInvolutionOdd σ f ↔ ∀ x : α, f (σ x) = -f x :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsInvolutionOdd`. -/
theorem isInvolutionOdd_congr {α M : Type*} [Neg M] (σ : α → α) {f₁ f₂ : α → M}
    (h : ∀ x : α, f₁ x = f₂ x) :
    IsInvolutionOdd σ f₁ ↔ IsInvolutionOdd σ f₂ := by
  simp only [isInvolutionOdd_iff, h]

/-- The zero function into an `AddGroup` is odd with respect to any map `σ`. -/
theorem isInvolutionOdd_zero {α M : Type*} [AddGroup M] (σ : α → α) :
    IsInvolutionOdd σ (fun _ : α ↦ (0 : M)) :=
  fun _ ↦ neg_zero.symm

/-- Sum of two `σ`-odd functions is `σ`-odd. -/
theorem IsInvolutionOdd.add {α M : Type*} [SubtractionCommMonoid M] {σ : α → α} {f g : α → M}
    (hf : IsInvolutionOdd σ f) (hg : IsInvolutionOdd σ g) :
    IsInvolutionOdd σ (fun x ↦ f x + g x) :=
  fun x ↦ by dsimp only; rw [hf x, hg x, neg_add]

/-- Scalar multiple of a `σ`-odd function is `σ`-odd. -/
theorem IsInvolutionOdd.smul {α R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {σ : α → α}
    {f : α → M} (hf : IsInvolutionOdd σ f) (c : R) :
    IsInvolutionOdd σ (fun x ↦ c • f x) :=
  fun x ↦ by dsimp only; rw [hf x, smul_neg]

/-- Any function into a field of characteristic `≠ 2` that is both `σ`-even and `σ`-odd is
identically zero. -/
theorem eq_zero_of_isInvolutionEven_of_isInvolutionOdd {α K : Type*} [Field K] [NeZero (2 : K)]
    {σ : α → α} {f : α → K} (he : IsInvolutionEven σ f) (ho : IsInvolutionOdd σ f) :
    f = 0 := by
  ext x
  have h1 := he x
  have h2 := ho x
  have htwo : (2 : K) ≠ 0 := NeZero.ne 2
  have hmul : (2 : K) * f x = 0 := by linear_combination -h1 + h2
  exact (mul_eq_zero.mp hmul).resolve_left htwo

/-- The **even part** of `f : α → K` with respect to `σ : α → α`, defined by
`(f x + f (σ x)) / 2`. -/
@[expose] def involutionEvenPart {α K : Type*} [Field K] (σ : α → α) (f : α → K)
    (x : α) : K :=
  Semigroup.involutionEvenPart σ f x

/-- The **odd part** of `f : α → K` with respect to `σ : α → α`, defined by
`(f x - f (σ x)) / 2`. -/
@[expose] def involutionOddPart {α K : Type*} [Field K] (σ : α → α) (f : α → K)
    (x : α) : K :=
  Semigroup.involutionOddPart σ f x

/-- Evaluation lemma for `Function.involutionEvenPart`. -/
@[simp]
theorem involutionEvenPart_apply {α K : Type*} [Field K] (σ : α → α)
    (f : α → K) (x : α) :
    involutionEvenPart σ f x = (f x + f (σ x)) / 2 :=
  rfl

/-- Evaluation lemma for `Function.involutionOddPart`. -/
@[simp]
theorem involutionOddPart_apply {α K : Type*} [Field K] (σ : α → α)
    (f : α → K) (x : α) :
    involutionOddPart σ f x = (f x - f (σ x)) / 2 :=
  rfl

/-- Decomposition `f x = f^e x + f^o x`. -/
theorem involutionEvenPart_add_involutionOddPart {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) (x : α) :
    involutionEvenPart σ f x + involutionOddPart σ f x = f x :=
  Semigroup.involutionEvenPart_add_involutionOddPart σ f x

/-- Reflected decomposition `f (σ x) = f^e x - f^o x`. -/
theorem involutionEvenPart_sub_involutionOddPart {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) (x : α) :
    involutionEvenPart σ f x - involutionOddPart σ f x = f (σ x) :=
  Semigroup.involutionEvenPart_sub_involutionOddPart σ f x

/-- When `σ` is an involution (`σ (σ x) = x`), `involutionEvenPart σ f` is `σ`-even. -/
theorem isInvolutionEven_involutionEvenPart {α K : Type*} [Field K]
    {σ : α → α} (hσ : Function.Involutive σ) (f : α → K) :
    IsInvolutionEven σ (involutionEvenPart σ f) :=
  Semigroup.isInvolutionEven_involutionEvenPart hσ f

/-- When `σ` is an involution (`σ (σ x) = x`), `involutionOddPart σ f` is `σ`-odd. -/
theorem isInvolutionOdd_involutionOddPart {α K : Type*} [Field K] [NeZero (2 : K)]
    {σ : α → α} (hσ : Function.Involutive σ) (f : α → K) :
    IsInvolutionOdd σ (involutionOddPart σ f) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  intro x
  simp only [involutionOddPart_apply, hσ x]
  field_simp [h2]
  ring

/-- Characterization of `σ`-even functions via `involutionEvenPart σ f = f`. -/
@[simp]
theorem involutionEvenPart_eq_self_iff {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) :
    involutionEvenPart σ f = f ↔ IsInvolutionEven σ f := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [funext_iff, isInvolutionEven_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [involutionEvenPart_apply]
  constructor
  · intro h
    have hmul : f x + f (σ x) = 2 * f x := by
      have := congrArg (· * (2 : K)) h
      simpa [div_mul_cancel₀ _ h2, mul_comm] using this
    linear_combination hmul
  · intro h
    rw [h]
    field_simp [h2]
    ring

/-- Characterization of `σ`-odd functions via `involutionOddPart σ f = f`. -/
@[simp]
theorem involutionOddPart_eq_self_iff {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) :
    involutionOddPart σ f = f ↔ IsInvolutionOdd σ f := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [funext_iff, isInvolutionOdd_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [involutionOddPart_apply]
  constructor
  · intro h
    have hmul : f x - f (σ x) = 2 * f x := by
      have := congrArg (· * (2 : K)) h
      simpa [div_mul_cancel₀ _ h2, mul_comm] using this
    linear_combination -hmul
  · intro h
    rw [h]
    field_simp [h2]
    ring

/-- The even part of `f` vanishes iff `f` is `σ`-odd. -/
@[simp]
theorem involutionEvenPart_eq_zero_iff {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) :
    involutionEvenPart σ f = 0 ↔ IsInvolutionOdd σ f := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [funext_iff, isInvolutionOdd_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Pi.zero_apply, involutionEvenPart_apply, div_eq_zero_iff, h2, or_false]
  constructor <;> intro h <;> linear_combination h

/-- The odd part of `f` vanishes iff `f` is `σ`-even. -/
@[simp]
theorem involutionOddPart_eq_zero_iff {α K : Type*} [Field K] [NeZero (2 : K)]
    (σ : α → α) (f : α → K) :
    involutionOddPart σ f = 0 ↔ IsInvolutionEven σ f := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [funext_iff, isInvolutionEven_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [Pi.zero_apply, involutionOddPart_apply, div_eq_zero_iff, h2, or_false]
  constructor <;> intro h <;> linear_combination -h

/-- The even part of the zero function is zero. -/
@[simp]
theorem involutionEvenPart_zero {α K : Type*} [Field K] (σ : α → α) :
    involutionEvenPart σ (0 : α → K) = 0 := by
  ext x
  simp

/-- The odd part of the zero function is zero. -/
@[simp]
theorem involutionOddPart_zero {α K : Type*} [Field K] (σ : α → α) :
    involutionOddPart σ (0 : α → K) = 0 := by
  ext x
  simp

/-- Linearity of `involutionEvenPart` under addition. -/
@[simp]
theorem involutionEvenPart_add {α K : Type*} [Field K]
    (σ : α → α) (f g : α → K) :
    involutionEvenPart σ (f + g) = involutionEvenPart σ f + involutionEvenPart σ g := by
  ext x
  simp only [involutionEvenPart_apply, Pi.add_apply]
  ring

/-- Linearity of `involutionOddPart` under addition. -/
@[simp]
theorem involutionOddPart_add {α K : Type*} [Field K]
    (σ : α → α) (f g : α → K) :
    involutionOddPart σ (f + g) = involutionOddPart σ f + involutionOddPart σ g := by
  ext x
  simp only [involutionOddPart_apply, Pi.add_apply]
  ring

/-- Linearity of `involutionEvenPart` under scalar multiplication. -/
@[simp]
theorem involutionEvenPart_smul {α K : Type*} [Field K]
    (σ : α → α) (c : K) (f : α → K) :
    involutionEvenPart σ (c • f) = c • involutionEvenPart σ f := by
  ext x
  simp only [involutionEvenPart_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linearity of `involutionOddPart` under scalar multiplication. -/
@[simp]
theorem involutionOddPart_smul {α K : Type*} [Field K]
    (σ : α → α) (c : K) (f : α → K) :
    involutionOddPart σ (c • f) = c • involutionOddPart σ f := by
  ext x
  simp only [involutionOddPart_apply, Pi.smul_apply, smul_eq_mul]
  ring

end InvolutionParity

section ChiAdditive

/-- A function `φ : S → R` is **`χ`-additive** if `χ` is multiplicative and
`φ (x * y) = φ x * χ y + χ x * φ y` for all `x, y : S`. -/
@[expose] def IsChiAdditive {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (χ φ : S → R) :
    Prop :=
  Semigroup.IsChiAdditive χ φ

/-- Definitional equality for `Function.IsChiAdditive`. -/
theorem isChiAdditive_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (χ φ : S → R) :
    IsChiAdditive χ φ =
      (IsSemigroupMultiplicative χ ∧ ∀ x y : S, φ (x * y) = φ x * χ y + χ x * φ y) :=
  rfl

/-- Characterization of `Function.IsChiAdditive`. -/
@[simp, grind =]
theorem isChiAdditive_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (χ φ : S → R) :
    IsChiAdditive χ φ ↔
      (IsSemigroupMultiplicative χ ∧ ∀ x y : S, φ (x * y) = φ x * χ y + χ x * φ y) :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsChiAdditive`. -/
theorem isChiAdditive_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {χ₁ χ₂ φ₁ φ₂ : S → R} (hχ : ∀ x : S, χ₁ x = χ₂ x) (hφ : ∀ x : S, φ₁ x = φ₂ x) :
    IsChiAdditive χ₁ φ₁ ↔ IsChiAdditive χ₂ φ₂ := by
  simp only [isChiAdditive_iff, isSemigroupMultiplicative_iff, hχ, hφ]

/-- Extraction of multiplicativity of `χ` from `IsChiAdditive χ φ`. -/
theorem IsChiAdditive.isSemigroupMultiplicative {S R : Type*} [Mul S]
    [NonUnitalNonAssocSemiring R] {χ φ : S → R} (h : IsChiAdditive χ φ) :
    IsSemigroupMultiplicative χ :=
  h.1

/-- Product expansion for a `χ`-additive function. -/
theorem IsChiAdditive.apply_mul {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {χ φ : S → R} (h : IsChiAdditive χ φ) (x y : S) :
    φ (x * y) = φ x * χ y + χ x * φ y :=
  h.2 x y

/-- The zero function is `χ`-additive for any multiplicative `χ`. -/
theorem IsChiAdditive.zero {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] {χ : S → R}
    (hχ : IsSemigroupMultiplicative χ) :
    IsChiAdditive χ (fun _ : S ↦ (0 : R)) :=
  ⟨hχ, fun _ _ ↦ by simp⟩

/-- Sum of two `χ`-additive functions is `χ`-additive. -/
theorem IsChiAdditive.add {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] {χ φ₁ φ₂ : S → R}
    (h₁ : IsChiAdditive χ φ₁) (h₂ : IsChiAdditive χ φ₂) :
    IsChiAdditive χ (fun x ↦ φ₁ x + φ₂ x) := by
  refine ⟨h₁.1, fun x y ↦ ?_⟩
  dsimp only
  rw [h₁.2 x y, h₂.2 x y, add_mul, mul_add]
  abel

/-- Difference of two `χ`-additive functions is `χ`-additive. -/
theorem IsChiAdditive.sub {S R : Type*} [Mul S] [NonUnitalNonAssocRing R] {χ φ₁ φ₂ : S → R}
    (h₁ : IsChiAdditive χ φ₁) (h₂ : IsChiAdditive χ φ₂) :
    IsChiAdditive χ (fun x ↦ φ₁ x - φ₂ x) := by
  refine ⟨h₁.1, fun x y ↦ ?_⟩
  dsimp only
  rw [h₁.2 x y, h₂.2 x y, sub_mul, mul_sub]
  abel

/-- Scalar multiple of a `χ`-additive function over a commutative semiring is `χ`-additive. -/
theorem IsChiAdditive.smul {S R : Type*} [Mul S] [CommSemiring R] {χ φ : S → R}
    (h : IsChiAdditive χ φ) (c : R) :
    IsChiAdditive χ (fun x ↦ c * φ x) := by
  refine ⟨h.1, fun x y ↦ ?_⟩
  dsimp only
  rw [h.2 x y]
  ring

/-- `0`-additivity means vanishing on all products `x * y`. -/
theorem isChiAdditive_zero_iff_eq_zero_on_mul {S R : Type*} [Mul S]
    [NonUnitalNonAssocSemiring R] (φ : S → R) :
    IsChiAdditive (fun _ : S ↦ (0 : R)) φ ↔ ∀ x y : S, φ (x * y) = 0 := by
  simp [IsChiAdditive]

/-- `1`-additivity coincides with semigroup additivity. -/
theorem isChiAdditive_one_iff_isSemigroupAdditive {S R : Type*} [Mul S] [NonAssocSemiring R]
    (φ : S → R) :
    IsChiAdditive (fun _ : S ↦ (1 : R)) φ ↔ IsSemigroupAdditive φ := by
  simp [IsChiAdditive, IsSemigroupAdditive]

/-- Precomposition of a `χ`-additive function with a semigroup homomorphism is
`(χ ∘ σ)`-additive. -/
theorem IsChiAdditive.comp_mulHom {S₁ S₂ R : Type*} [Mul S₁] [Mul S₂]
    [NonUnitalNonAssocSemiring R] {χ φ : S₂ → R} (h : IsChiAdditive χ φ) (σ : S₁ →ₙ* S₂) :
    IsChiAdditive (χ ∘ σ) (φ ∘ σ) :=
  ⟨h.1.comp_mulHom σ, fun x y ↦ by
    simp only [Function.comp_apply, map_mul]
    exact h.2 (σ x) (σ y)⟩

end ChiAdditive

section ClassicalCharacterTheorems

/-- **Dedekind's Linear Independence of Semigroup Characters** (Stetkær 2013, Theorem 3.18(b)):
any injective family of nonzero multiplicative maps from a semigroup `S` into a commutative
domain `R` is `R`-linearly independent. -/
theorem linearIndependent_isSemigroupMultiplicative {ι S R : Type*}
    [Semigroup S] [CommRing R] [IsDomain R] {χ : ι → S → R}
    (hinj : Function.Injective χ)
    (hmul : ∀ i, IsSemigroupMultiplicative (χ i))
    (hne : ∀ i, χ i ≠ 0) :
    LinearIndependent R χ := by
  let χ' : ι → (S →ₙ* R) := fun i ↦ (hmul i).toMulHom
  have hinj' : Function.Injective χ' := fun i j hij ↦
    hinj (funext fun x ↦ DFunLike.congr_fun hij x)
  exact MulHom.linearIndependent_of_ne_zero hinj' hne

/-- Two multiplicative functions on a semigroup `S` into a field `K` that agree on all products
`x * y` are globally equal on `S`. -/
theorem eq_of_isSemigroupMultiplicative_eq_on_mul {S K : Type*}
    [Semigroup S] [Field K] {χ₁ χ₂ : S → K}
    (h₁ : IsSemigroupMultiplicative χ₁) (h₂ : IsSemigroupMultiplicative χ₂)
    (heq : ∀ x y : S, χ₁ (x * y) = χ₂ (x * y)) :
    χ₁ = χ₂ := by
  by_cases h1_zero : χ₁ = 0
  · subst h1_zero
    ext x
    have hxx := heq x x
    simp only [Pi.zero_apply, h₂ x x] at hxx
    symm
    exact mul_self_eq_zero.mp hxx.symm
  · have hex : ∃ x₀ : S, χ₁ x₀ ≠ 0 := by
      by_contra! h0
      exact h1_zero (funext h0)
    obtain ⟨x₀, hx₀⟩ := hex
    have h2_x₀ : χ₂ x₀ ≠ 0 := by
      intro hz
      have hxx := heq x₀ x₀
      rw [h₁ x₀ x₀, h₂ x₀ x₀, hz, zero_mul] at hxx
      exact mul_ne_zero hx₀ hx₀ hxx
    let c : K := χ₁ x₀ / χ₂ x₀
    have hc_ne : c ≠ 0 := div_ne_zero hx₀ h2_x₀
    have hprop : ∀ y : S, χ₂ y = c * χ₁ y := by
      intro y
      have hxy := heq x₀ y
      rw [h₁ x₀ y, h₂ x₀ y] at hxy
      dsimp only [c]
      calc
        χ₂ y = (χ₂ x₀ * χ₂ y) / χ₂ x₀ := by field_simp [h2_x₀]
        _ = (χ₁ x₀ * χ₁ y) / χ₂ x₀ := by rw [hxy]
        _ = (χ₁ x₀ / χ₂ x₀) * χ₁ y := by ring
    have hc_eq : c = 1 := by
      have hsq1 : χ₂ (x₀ * x₀) = c * χ₁ (x₀ * x₀) := hprop (x₀ * x₀)
      rw [h₁ x₀ x₀, h₂ x₀ x₀, hprop x₀] at hsq1
      have hmul : (c ^ 2 - c) * (χ₁ x₀ * χ₁ x₀) = 0 := by linear_combination hsq1
      have hquad := (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hx₀ hx₀)
      have hfac : c * (c - 1) = 0 := by linear_combination hquad
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc_ne)
    ext y
    rw [hprop y, hc_eq, one_mul]

/-- **Stetkær's Four-Character Identity** (Stetkær 2013, Corollary 3.19): if four multiplicative
functions `χ₁, χ₂, χ₃, χ₄ : S → K` on a semigroup satisfy `χ₁ + χ₂ = χ₃ + χ₄`, then
`(χ₁ = χ₃ ∧ χ₂ = χ₄) ∨ (χ₁ = χ₄ ∧ χ₂ = χ₃)`. -/
theorem add_eq_add_of_isSemigroupMultiplicative {S K : Type*}
    [Semigroup S] [Field K] [NeZero (2 : K)] {χ₁ χ₂ χ₃ χ₄ : S → K}
    (h₁ : IsSemigroupMultiplicative χ₁) (h₂ : IsSemigroupMultiplicative χ₂)
    (h₃ : IsSemigroupMultiplicative χ₃) (h₄ : IsSemigroupMultiplicative χ₄)
    (heq : ∀ x : S, χ₁ x + χ₂ x = χ₃ x + χ₄ x) :
    (χ₁ = χ₃ ∧ χ₂ = χ₄) ∨ (χ₁ = χ₄ ∧ χ₂ = χ₃) := by
  classical
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  let M : Type _ := {χ : S → K // IsSemigroupMultiplicative χ ∧ χ ≠ 0}
  have hli : LinearIndependent K (fun m : M ↦ m.val) :=
    linearIndependent_isSemigroupMultiplicative Subtype.val_injective
      (fun m ↦ m.property.1) (fun m ↦ m.property.2)
  have hcoord : ∀ (a b c d : S → K),
      IsSemigroupMultiplicative a → IsSemigroupMultiplicative b →
      IsSemigroupMultiplicative c → IsSemigroupMultiplicative d →
      (∀ x : S, a x + b x = c x + d x) →
      a = c ∨ a = d := by
    intro a b c d ha hb hc hd habcd
    by_cases hac : a = c
    · exact Or.inl hac
    by_cases had : a = d
    · exact Or.inr had
    exfalso
    by_cases ha0 : a = 0
    · subst ha0
      have hc_ne : c ≠ 0 := Ne.symm hac
      have hd_ne : d ≠ 0 := Ne.symm had
      have hbcd : ∀ x : S, b x = c x + d x := fun x ↦ by
        have hx := habcd x
        simp only [Pi.zero_apply, zero_add] at hx
        exact hx
      by_cases hb0 : b = 0
      · subst hb0
        have hcd : ∀ x : S, c x + d x = 0 := fun x ↦ (hbcd x).symm
        have hcd_eq : c = d := by
          apply eq_of_isSemigroupMultiplicative_eq_on_mul hc hd
          intro x y
          have h1' : d x = -c x := eq_neg_of_add_eq_zero_right (hcd x)
          have h2' : d y = -c y := eq_neg_of_add_eq_zero_right (hcd y)
          have h3' : d (x * y) = -c (x * y) := eq_neg_of_add_eq_zero_right (hcd (x * y))
          have hdxy := hd x y
          rw [h3', h1', h2', hc x y] at hdxy
          rw [h3', hc x y]
          linear_combination -hdxy
        subst hcd_eq
        apply hc_ne
        ext x
        have hx := hcd x
        have hmul : (2 : K) * c x = 0 := by linear_combination hx
        exact (mul_eq_zero.mp hmul).resolve_left h2
      · have hbc : b ≠ c := fun h ↦ hd_ne (funext fun x ↦ by
          have hx := hbcd x; rw [h] at hx
          have hdx : d x = 0 := by linear_combination -hx
          simpa only [Pi.zero_apply, neg_zero] using hdx)
        have hbd : b ≠ d := fun h ↦ hc_ne (funext fun x ↦ by
          have hx := hbcd x; rw [h] at hx
          have hcx : c x = 0 := by linear_combination -hx
          simpa only [Pi.zero_apply, neg_zero] using hcx)
        let mb : M := ⟨b, hb, hb0⟩
        let mc : M := ⟨c, hc, hc_ne⟩
        let md : M := ⟨d, hd, hd_ne⟩
        let s : Finset M := ({mb} : Finset M) ∪ {mc} ∪ {md}
        let coeff : M → K := fun m ↦
          (if m = mb then (1 : K) else 0) -
          (if m = mc then (1 : K) else 0) -
          (if m = md then (1 : K) else 0)
        have hmb_ne_mc : mb ≠ mc := fun h ↦ hbc (congrArg Subtype.val h)
        have hmb_ne_md : mb ≠ md := fun h ↦ hbd (congrArg Subtype.val h)
        have hsum : ∑ m ∈ s, coeff m • m.val = 0 := by
          ext x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hpa : ∑ m ∈ s, (if m = mb then (1 : K) else 0) * m.val x = b x := by
            rw [Finset.sum_eq_single mb]
            · simp [mb]
            · intro m _ hne; simp [hne]
            · intro hnot; exact absurd (by simp [s]) hnot
          have hpc : ∑ m ∈ s, (if m = mc then (1 : K) else 0) * m.val x = c x := by
            rw [Finset.sum_eq_single mc]
            · simp [mc]
            · intro m _ hne; simp [hne]
            · intro hnot; exact absurd (by simp [s]) hnot
          have hpd : ∑ m ∈ s, (if m = md then (1 : K) else 0) * m.val x = d x := by
            rw [Finset.sum_eq_single md]
            · simp [md]
            · intro m _ hne; simp [hne]
            · intro hnot; exact absurd (by simp [s]) hnot
          calc
            ∑ m ∈ s, coeff m * m.val x
                = (∑ m ∈ s, (if m = mb then (1 : K) else 0) * m.val x) -
                  (∑ m ∈ s, (if m = mc then (1 : K) else 0) * m.val x) -
                  (∑ m ∈ s, (if m = md then (1 : K) else 0) * m.val x) := by
                  simp only [coeff, sub_mul, Finset.sum_sub_distrib]
            _ = b x - c x - d x := by rw [hpa, hpc, hpd]
            _ = 0 := by linear_combination hbcd x
        have hmb0 := linearIndependent_iff'.mp hli s coeff hsum mb (by simp [s])
        simp [coeff, hmb_ne_mc, hmb_ne_md] at hmb0
    · let ma : M := ⟨a, ha, ha0⟩
      let sb : Finset M := if hb0 : b = 0 then ∅ else {⟨b, hb, hb0⟩}
      let sc : Finset M := if hc0 : c = 0 then ∅ else {⟨c, hc, hc0⟩}
      let sd : Finset M := if hd0 : d = 0 then ∅ else {⟨d, hd, hd0⟩}
      let s : Finset M := ({ma} : Finset M) ∪ sb ∪ sc ∪ sd
      let coeff : M → K := fun m ↦
        (if m.val = a then (1 : K) else 0) +
        (if m.val = b then (1 : K) else 0) -
        (if m.val = c then (1 : K) else 0) -
        (if m.val = d then (1 : K) else 0)
      have hma_mem : ma ∈ s := by simp [s]
      have hsum : ∑ m ∈ s, coeff m • m.val = 0 := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hpart_a : ∑ m ∈ s, (if m.val = a then (1 : K) else 0) * m.val x = a x := by
          rw [Finset.sum_eq_single ma]
          · simp [ma]
          · intro m _ hne_m
            have hval : m.val ≠ a := fun h ↦ hne_m (Subtype.ext h)
            simp [hval]
          · intro hnot; exact absurd hma_mem hnot
        have hpart_b : ∑ m ∈ s, (if m.val = b then (1 : K) else 0) * m.val x = b x := by
          by_cases hb0 : b = 0
          · subst hb0
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            simp [m.property.2]
          · let mb : M := ⟨b, hb, hb0⟩
            have hmb_mem : mb ∈ s := by
              have : mb ∈ sb := by simp [sb, hb0, mb]
              simp [s, this]
            rw [Finset.sum_eq_single mb]
            · simp [mb]
            · intro m _ hne_m
              have hval : m.val ≠ b := fun h ↦ hne_m (Subtype.ext h)
              simp [hval]
            · intro hnot; exact absurd hmb_mem hnot
        have hpart_c : ∑ m ∈ s, (if m.val = c then (1 : K) else 0) * m.val x = c x := by
          by_cases hc0 : c = 0
          · subst hc0
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            simp [m.property.2]
          · let mc : M := ⟨c, hc, hc0⟩
            have hmc_mem : mc ∈ s := by
              have : mc ∈ sc := by simp [sc, hc0, mc]
              simp [s, this]
            rw [Finset.sum_eq_single mc]
            · simp [mc]
            · intro m _ hne_m
              have hval : m.val ≠ c := fun h ↦ hne_m (Subtype.ext h)
              simp [hval]
            · intro hnot; exact absurd hmc_mem hnot
        have hpart_d : ∑ m ∈ s, (if m.val = d then (1 : K) else 0) * m.val x = d x := by
          by_cases hd0 : d = 0
          · subst hd0
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            simp [m.property.2]
          · let md : M := ⟨d, hd, hd0⟩
            have hmd_mem : md ∈ s := by
              have : md ∈ sd := by simp [sd, hd0, md]
              simp [s, this]
            rw [Finset.sum_eq_single md]
            · simp [md]
            · intro m _ hne_m
              have hval : m.val ≠ d := fun h ↦ hne_m (Subtype.ext h)
              simp [hval]
            · intro hnot; exact absurd hmd_mem hnot
        calc
          ∑ m ∈ s, coeff m * m.val x
              = (∑ m ∈ s, (if m.val = a then (1 : K) else 0) * m.val x) +
                (∑ m ∈ s, (if m.val = b then (1 : K) else 0) * m.val x) -
                (∑ m ∈ s, (if m.val = c then (1 : K) else 0) * m.val x) -
                (∑ m ∈ s, (if m.val = d then (1 : K) else 0) * m.val x) := by
                simp only [coeff, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = a x + b x - c x - d x := by rw [hpart_a, hpart_b, hpart_c, hpart_d]
          _ = 0 := by linear_combination habcd x
      have hma0 := linearIndependent_iff'.mp hli s coeff hsum ma hma_mem
      have hcoeff_ma : coeff ma = 1 + (if a = b then (1 : K) else 0) := by
        simp [coeff, ma, hac, had]
      rw [hcoeff_ma] at hma0
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte] at hma0
        have h2' : (2 : K) = 0 := by linear_combination hma0
        exact h2 h2'
      · simp only [hab, ↓reduceIte, add_zero, one_ne_zero] at hma0
  rcases hcoord χ₁ χ₂ χ₃ χ₄ h₁ h₂ h₃ h₄ heq with rfl | rfl
  · left
    refine ⟨rfl, funext fun x ↦ ?_⟩
    linear_combination heq x
  · right
    refine ⟨rfl, funext fun x ↦ ?_⟩
    linear_combination heq x

/-- **Bilateral Annihilation Lemma** (Stetkær 2013, Exercise 1.1(b)): on any type `α` and field `K`
of characteristic `≠ 2`, if `f x * g y + g x * f y = 0` for all `x, y : α`, then `f = 0` or
`g = 0`. -/
theorem eq_zero_of_mul_add_mul_symm_eq_zero {α K : Type*} [Field K] [NeZero (2 : K)] {f g : α → K}
    (h : ∀ x y : α, f x * g y + g x * f y = 0) :
    f = 0 ∨ g = 0 :=
  Semigroup.eq_zero_or_eq_zero_of_mul_add_mul_comm_eq_zero (NeZero.ne 2) fun x y ↦ by
    rw [mul_comm (f y) (g x)]; exact h x y

/-- **Vanishing of $\chi$-Additive Character Combinations** (Stetkær 2013 / Ajebbar–Elqorachi
Proposition 3.1): if `φ : S → K` is $\chi$-additive on a semigroup `S` into a field `K` and
equals a finite `K`-linear combination of multiplicative functions, then `φ = 0`. -/
theorem IsChiAdditive.eq_zero_of_eq_sum_isSemigroupMultiplicative {ι S K : Type*}
    [Semigroup S] [Field K] {χ φ : S → K}
    (hφ : IsChiAdditive χ φ) (s : Finset ι) (c : ι → K) (ψ : ι → S → K)
    (hψ : ∀ j ∈ s, IsSemigroupMultiplicative (ψ j))
    (heq : ∀ x : S, φ x = ∑ j ∈ s, c j * ψ j x) :
    φ = 0 := by
  classical
  let M : Type _ := {m : S → K // IsSemigroupMultiplicative m ∧ m ≠ 0}
  have hli : LinearIndependent K (fun m : M ↦ m.val) :=
    linearIndependent_isSemigroupMultiplicative Subtype.val_injective
      (fun m ↦ m.property.1) (fun m ↦ m.property.2)
  by_cases hχ0 : χ = 0
  · subst hχ0
    have hmul_zero : ∀ x y : S, φ (x * y) = 0 :=
      (isChiAdditive_zero_iff_eq_zero_on_mul φ).mp hφ
    let t : Finset M := s.attach.biUnion fun ⟨j, hj⟩ ↦
      if hne : ψ j = 0 then ∅ else {⟨ψ j, hψ j hj, hne⟩}
    let a : M → K := fun m ↦ ∑ j ∈ s, if ψ j = m.val then c j else 0
    have hφ_eq : ∀ x : S, φ x = ∑ m ∈ t, a m * m.val x := by
      intro x
      rw [heq x]
      calc
        ∑ j ∈ s, c j * ψ j x
            = ∑ j ∈ s, ∑ m ∈ t, (if ψ j = m.val then c j else 0) * m.val x := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              by_cases hpsi0 : ψ j = 0
              · simp only [hpsi0, Pi.zero_apply, mul_zero]
                symm
                refine Finset.sum_eq_zero fun m _ ↦ ?_
                split_ifs with hv
                · exact absurd hv.symm m.property.2
                · exact zero_mul _
              · let mj : M := ⟨ψ j, hψ j hj, hpsi0⟩
                have hmem : mj ∈ t := by
                  dsimp only [t, mj]
                  rw [Finset.mem_biUnion]
                  refine ⟨⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩
                  simp [hpsi0]
                rw [Finset.sum_eq_single mj]
                · simp [mj]
                · intro m _ hne_m
                  have hval_ne : ψ j ≠ m.val := fun hv ↦ hne_m (Subtype.ext hv.symm)
                  simp [hval_ne]
                · intro hnot; exact absurd hmem hnot
        _ = ∑ m ∈ t, a m * m.val x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [a, Finset.sum_mul]
    have ha_zero : ∀ m ∈ t, a m = 0 := by
      intro m hm
      have hex : ∃ y₀ : S, m.val y₀ ≠ 0 := by
        by_contra! h0
        exact m.property.2 (funext h0)
      obtain ⟨y₀, hy₀⟩ := hex
      have hsum_y₀ : ∑ k ∈ t, (a k * k.val y₀) • k.val = 0 := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hxy := hmul_zero x y₀
        rw [hφ_eq (x * y₀)] at hxy
        calc
          ∑ k ∈ t, a k * k.val y₀ * k.val x
              = ∑ k ∈ t, a k * (k.val x * k.val y₀) := by
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k ∈ t, a k * k.val (x * y₀) := by
                refine Finset.sum_congr rfl fun k _ ↦ by rw [k.property.1 x y₀]
          _ = 0 := hxy
      have hcoeff := linearIndependent_iff'.mp hli t (fun k ↦ a k * k.val y₀) hsum_y₀ m hm
      exact (mul_eq_zero.mp hcoeff).resolve_right hy₀
    ext x
    rw [hφ_eq x]
    exact Finset.sum_eq_zero fun m hm ↦ by rw [ha_zero m hm, zero_mul]
  · let mχ : M := ⟨χ, hφ.1, hχ0⟩
    let t : Finset M := ({mχ} : Finset M) ∪ s.attach.biUnion fun ⟨j, hj⟩ ↦
      if hne : ψ j = 0 then ∅ else {⟨ψ j, hψ j hj, hne⟩}
    ext y
    let coeff : M → K := fun m ↦
      (if m = mχ then φ y else 0) +
        ∑ j ∈ s, if ψ j = m.val then c j * (χ y - ψ j y) else 0
    have hsum : ∑ m ∈ t, coeff m • m.val = 0 := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 : ∑ m ∈ t, (if m = mχ then φ y else 0) * m.val x = φ y * χ x := by
        rw [Finset.sum_eq_single mχ]
        · simp [mχ]
        · intro m _ hne_m; simp [hne_m]
        · intro hnot; exact absurd (by simp [t]) hnot
      have h2 : ∑ m ∈ t, (∑ j ∈ s, if ψ j = m.val then c j * (χ y - ψ j y) else 0) * m.val x =
          ∑ j ∈ s, c j * (χ y - ψ j y) * ψ j x := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hpsi0 : ψ j = 0
        · simp only [hpsi0, Pi.zero_apply, sub_zero, mul_zero]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          split_ifs with hv
          · exact absurd hv.symm m.property.2
          · exact zero_mul _
        · let mj : M := ⟨ψ j, hψ j hj, hpsi0⟩
          have hmem : mj ∈ t := by
            dsimp only [t, mj]
            rw [Finset.mem_union]
            right
            rw [Finset.mem_biUnion]
            refine ⟨⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩
            simp [hpsi0]
          rw [Finset.sum_eq_single mj]
          · simp [mj]
          · intro m _ hne_m
            have hval_ne : ψ j ≠ m.val := fun hv ↦ hne_m (Subtype.ext hv.symm)
            simp [hval_ne]
          · intro hnot; exact absurd hmem hnot
      have hcomb : ∑ m ∈ t, coeff m * m.val x =
          φ y * χ x + ∑ j ∈ s, c j * (χ y - ψ j y) * ψ j x := by
        simp only [coeff, add_mul, Finset.sum_add_distrib]
        rw [h1, h2]
      rw [hcomb]
      have hlhs : φ (x * y) = φ x * χ y + χ x * φ y := hφ.2 x y
      rw [heq (x * y), heq x] at hlhs
      calc
        φ y * χ x + ∑ j ∈ s, c j * (χ y - ψ j y) * ψ j x
            = (∑ j ∈ s, c j * ψ j x) * χ y + χ x * φ y -
              ∑ j ∈ s, c j * (ψ j x * ψ j y) := by
              rw [Finset.sum_mul, add_sub_right_comm, ← Finset.sum_sub_distrib]
              have hterm_eq : ∀ j ∈ s,
                  c j * (χ y - ψ j y) * ψ j x =
                    c j * ψ j x * χ y - c j * (ψ j x * ψ j y) := fun j _ ↦ by ring
              rw [Finset.sum_congr rfl hterm_eq]
              ring
        _ = (∑ j ∈ s, c j * ψ j x) * χ y + χ x * φ y -
              ∑ j ∈ s, c j * ψ j (x * y) := by
              refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
              rw [hψ j hj x y]
        _ = 0 := by linear_combination -hlhs
    have hcoeff_mχ := linearIndependent_iff'.mp hli t coeff hsum mχ (by simp [t])
    have hzero_sum : ∑ j ∈ s, (if ψ j = mχ.val then c j * (χ y - ψ j y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hv
      · simp [mχ, hv]
      · rfl
    simpa [coeff, hzero_sum] using hcoeff_mχ

end ClassicalCharacterTheorems

section Witnesses

/-- **Positive Witness**: On the trivial multiplicative monoid `Unit`, the constant character `1`
is nonzero multiplicative and `0` is `1`-additive. -/
private theorem isSemigroupMultiplicative_unit_witness :
    ∃ χ φ : Unit → ℚ, χ ≠ 0 ∧ IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ :=
  ⟨fun _ ↦ 1, fun _ ↦ 0, fun h ↦ one_ne_zero (congrFun h ()),
    isSemigroupMultiplicative_one Unit ℚ,
    IsChiAdditive.zero (isSemigroupMultiplicative_one Unit ℚ)⟩

/-- **Sharpness Witness**: The zero multiplicative function `0` together with the constant
character `1` forms a linearly dependent family of multiplicative functions on `Unit`, showing
that the non-vanishing hypothesis `χ i ≠ 0` in
`Function.linearIndependent_isSemigroupMultiplicative` cannot be omitted. -/
theorem not_linearIndependent_isSemigroupMultiplicative_with_zero :
    ∃ χ : Fin 2 → Unit → ℚ,
      Function.Injective χ ∧
      (∀ i, IsSemigroupMultiplicative (χ i)) ∧
      ¬ LinearIndependent ℚ χ := by
  let χ : Fin 2 → Unit → ℚ := ![fun _ ↦ 0, fun _ ↦ 1]
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrFun hij ()
      norm_num [χ] at h0
    · have h0 := congrFun hij ()
      norm_num [χ] at h0
    · rfl
  · intro i
    fin_cases i
    · exact isSemigroupMultiplicative_zero Unit ℚ
    · exact isSemigroupMultiplicative_one Unit ℚ
  · intro hli
    have h0 := hli.ne_zero (0 : Fin 2)
    exact h0 rfl

end Witnesses

end Function
