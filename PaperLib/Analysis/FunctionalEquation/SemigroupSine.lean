module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter
public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacterExt

import PaperLib.Analysis.FunctionalEquation.SemigroupSineExt
import PaperLib.Analysis.FunctionalEquation.SemigroupWilson
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sine Addition, Twisted Cosine–Sine, and Twisted d'Alembert Functional Equations on Semigroups

Foundational theory of the sine addition law $\varphi(xy) = \varphi(x)\psi(y) + \psi(x)\varphi(y)$,
the cosine–sine addition law $f(xy) = f(x)g(y) + g(x)f(y) + h(x)h(y)$, the special
$(\chi, \sigma, \varphi)$-cosine–sine equation
$\psi(x\sigma(y)) = \psi(x)\chi(y) + \chi(x)\psi(y) + \varphi(x)\varphi(y)$, and the twisted
d'Alembert functional equation $f(xy) + f(\sigma(y)x) = 2f(x)f(y)$ on semigroups.

Includes full proofs of Stetkær (2013), Theorem 4.1(b) expressing nonzero complex solutions of
the sine addition law on a semigroup in terms of two multiplicative characters, and of
Elqorachi–Redouani (2018), Lemma 3.2 expressing complex solutions of the twisted d'Alembert
equation on a semigroup with an involutive endomorphism as $\tfrac{1}{2}(m + m \circ \sigma)$.

## Main declarations

- `Function.IsSineAddition`, `Function.isSineAddition_def`, `Function.isSineAddition_iff`,
  `Function.isSineAddition_congr`, `Function.IsSineAddition.isCentralMap`:
  predicate and basic properties for the sine addition law on a magma/semigroup.
- `Function.IsCosineSineAddition`, `Function.isCosineSineAddition_def`,
  `Function.isCosineSineAddition_iff`, `Function.isCosineSineAddition_congr`,
  `Function.IsCosineSineAddition.isCentralMap`:
  predicate and centrality for the ordinary cosine–sine functional equation on a magma.
- `Function.IsTwistedCosineSine`, `Function.isTwistedCosineSine_def`,
  `Function.isTwistedCosineSine_iff`, `Function.isTwistedCosineSine_congr`,
  `Function.IsCosineSineType`, `Function.isCosineSineType_def`,
  `Function.isCosineSineType_iff`, `Function.isTwistedCosineSine_id_iff`:
  special $(\chi, \sigma, \varphi)$- and $(\chi, \varphi)$-cosine–sine types.
- `Function.IsTwistedDAlembert`, `Function.isTwistedDAlembert_def`,
  `Function.isTwistedDAlembert_iff`, `Function.isTwistedDAlembert_congr`:
  twisted d'Alembert functional equation on a magma with self-map `σ`.
- `Function.IsSineAddition.exists_isSemigroupMultiplicative`:
  Stetkær (2013), Theorem 4.1(b) decomposing nonzero complex solutions of the sine addition law
  into multiplicative characters.
- `Function.IsTwistedDAlembert.exists_isSemigroupMultiplicative`:
  Elqorachi–Redouani (2018), Lemma 3.2 representing complex solutions of the twisted d'Alembert
  equation via a multiplicative character $m$ as $(m + m \circ \sigma)/2$.
- `Function.exists_isSineAddition_zero_not_multiplicative`:
  hypothesis-sharpness witness for `φ ≠ 0`.

## References

* Omar Ajebbar, Elhoucien Elqorachi, *A generalization of the Cosine-Sine functional equation on
  a semigroup*, arXiv:2312.05285 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Function

section Definitions

/-- A pair `(φ, ψ)` of functions `S → R` satisfies the **sine addition law** if
`φ (x * y) = φ x * ψ y + ψ x * φ y` for all `x, y : S`. -/
@[expose] def IsSineAddition {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (φ ψ : S → R) :
    Prop :=
  Semigroup.IsSymmSineAddition φ ψ

/-- Definitional equality for `Function.IsSineAddition`. -/
theorem isSineAddition_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (φ ψ : S → R) :
    IsSineAddition φ ψ = ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y :=
  rfl

/-- Characterization of `Function.IsSineAddition`. -/
@[simp, grind =]
theorem isSineAddition_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] (φ ψ : S → R) :
    IsSineAddition φ ψ ↔ ∀ x y : S, φ (x * y) = φ x * ψ y + ψ x * φ y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsSineAddition`. -/
theorem isSineAddition_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {φ₁ φ₂ ψ₁ ψ₂ : S → R} (hφ : ∀ x : S, φ₁ x = φ₂ x) (hψ : ∀ x : S, ψ₁ x = ψ₂ x) :
    IsSineAddition φ₁ ψ₁ ↔ IsSineAddition φ₂ ψ₂ := by
  simp only [isSineAddition_iff, hφ, hψ]

/-- Every first component of a sine addition pair into a commutative semiring is central. -/
theorem IsSineAddition.isCentralMap {S R : Type*} [Mul S] [CommSemiring R] {φ ψ : S → R}
    (h : IsSineAddition φ ψ) : IsCentralMap φ := by
  intro x y
  rw [h x y, h y x]
  ring

/-- A triple `(f, g, h)` of functions `S → R` satisfies the **cosine–sine addition law** if
`f (x * y) = f x * g y + g x * f y + h x * h y` for all `x, y : S`. -/
@[expose] def IsCosineSineAddition {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (f g h : S → R) : Prop :=
  ∀ x y : S, f (x * y) = f x * g y + g x * f y + h x * h y

/-- Definitional equality for `Function.IsCosineSineAddition`. -/
theorem isCosineSineAddition_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (f g h : S → R) :
    IsCosineSineAddition f g h = ∀ x y : S, f (x * y) = f x * g y + g x * f y + h x * h y :=
  rfl

/-- Characterization of `Function.IsCosineSineAddition`. -/
@[simp, grind =]
theorem isCosineSineAddition_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (f g h : S → R) :
    IsCosineSineAddition f g h ↔ ∀ x y : S, f (x * y) = f x * g y + g x * f y + h x * h y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsCosineSineAddition`. -/
theorem isCosineSineAddition_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {f₁ f₂ g₁ g₂ h₁ h₂ : S → R}
    (hf : ∀ x : S, f₁ x = f₂ x) (hg : ∀ x : S, g₁ x = g₂ x) (hh : ∀ x : S, h₁ x = h₂ x) :
    IsCosineSineAddition f₁ g₁ h₁ ↔ IsCosineSineAddition f₂ g₂ h₂ := by
  simp only [isCosineSineAddition_iff, hf, hg, hh]

/-- Every first component of a cosine–sine addition triple into a commutative semiring is
central. -/
theorem IsCosineSineAddition.isCentralMap {S R : Type*} [Mul S] [CommSemiring R]
    {f g h : S → R} (heq : IsCosineSineAddition f g h) : IsCentralMap f := by
  intro x y
  rw [heq x y, heq y x]
  ring

/-- A function `ψ : S → R` is of **type `(χ, σ, φ)`-cosine–sine** if `φ` is `χ`-additive and
`ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y` for all `x, y : S`. -/
@[expose] def IsTwistedCosineSine {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ : S → R) (σ : S → S) (φ ψ : S → R) : Prop :=
  IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y

/-- Definitional equality for `Function.IsTwistedCosineSine`. -/
theorem isTwistedCosineSine_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ : S → R) (σ : S → S) (φ ψ : S → R) :
    IsTwistedCosineSine χ σ φ ψ =
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  rfl

/-- Characterization of `Function.IsTwistedCosineSine`. -/
@[simp, grind =]
theorem isTwistedCosineSine_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ : S → R) (σ : S → S) (φ ψ : S → R) :
    IsTwistedCosineSine χ σ φ ψ ↔
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * σ y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsTwistedCosineSine`. -/
theorem isTwistedCosineSine_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {χ₁ χ₂ φ₁ φ₂ ψ₁ ψ₂ : S → R} {σ₁ σ₂ : S → S}
    (hχ : ∀ x : S, χ₁ x = χ₂ x) (hσ : ∀ x : S, σ₁ x = σ₂ x)
    (hφ : ∀ x : S, φ₁ x = φ₂ x) (hψ : ∀ x : S, ψ₁ x = ψ₂ x) :
    IsTwistedCosineSine χ₁ σ₁ φ₁ ψ₁ ↔ IsTwistedCosineSine χ₂ σ₂ φ₂ ψ₂ := by
  simp only [isTwistedCosineSine_iff, isChiAdditive_iff, isSemigroupMultiplicative_iff,
    hχ, hσ, hφ, hψ]

/-- A function `ψ : S → R` is of **type `(χ, φ)`-cosine–sine** if `φ` is `χ`-additive and
`ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y` for all `x, y : S`. -/
@[expose] def IsCosineSineType {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) : Prop :=
  IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y

/-- Definitional equality for `Function.IsCosineSineType`. -/
theorem isCosineSineType_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) :
    IsCosineSineType χ φ ψ =
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  rfl

/-- Characterization of `Function.IsCosineSineType`. -/
@[simp, grind =]
theorem isCosineSineType_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) :
    IsCosineSineType χ φ ψ ↔
      (IsChiAdditive χ φ ∧ ∀ x y : S, ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y) :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsCosineSineType`. -/
theorem isCosineSineType_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {χ₁ χ₂ φ₁ φ₂ ψ₁ ψ₂ : S → R}
    (hχ : ∀ x : S, χ₁ x = χ₂ x) (hφ : ∀ x : S, φ₁ x = φ₂ x) (hψ : ∀ x : S, ψ₁ x = ψ₂ x) :
    IsCosineSineType χ₁ φ₁ ψ₁ ↔ IsCosineSineType χ₂ φ₂ ψ₂ := by
  simp only [isCosineSineType_iff, isChiAdditive_iff, isSemigroupMultiplicative_iff, hχ, hφ, hψ]

/-- Type `(χ, id, φ)`-cosine–sine coincides with type `(χ, φ)`-cosine–sine. -/
theorem isTwistedCosineSine_id_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (χ φ ψ : S → R) :
    IsTwistedCosineSine χ id φ ψ ↔ IsCosineSineType χ φ ψ :=
  Iff.rfl

/-- A function `f : S → R` satisfies the **twisted d'Alembert functional equation** with respect
to `σ : S → S` if `f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S`. -/
@[expose] def IsTwistedDAlembert {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    (σ : S → S) (f : S → R) : Prop :=
  Semigroup.IsTwistedDAlembert σ f

/-- Definitional equality for `Function.IsTwistedDAlembert`. -/
theorem isTwistedDAlembert_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    (σ : S → S) (f : S → R) :
    IsTwistedDAlembert σ f = ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y :=
  rfl

/-- Characterization of `Function.IsTwistedDAlembert`. -/
@[simp, grind =]
theorem isTwistedDAlembert_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    (σ : S → S) (f : S → R) :
    IsTwistedDAlembert σ f ↔ ∀ x y : S, f (x * y) + f (σ y * x) = 2 * f x * f y :=
  Iff.rfl

/-- Pointwise congruence for `Function.IsTwistedDAlembert`. -/
theorem isTwistedDAlembert_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R] [OfNat R 2]
    {σ₁ σ₂ : S → S} {f₁ f₂ : S → R}
    (hσ : ∀ x : S, σ₁ x = σ₂ x) (hf : ∀ x : S, f₁ x = f₂ x) :
    IsTwistedDAlembert σ₁ f₁ ↔ IsTwistedDAlembert σ₂ f₂ := by
  simp only [isTwistedDAlembert_iff, hσ, hf]

end Definitions

section ClassicalClassification

/-- **Sine Addition Law on Semigroups** (Stetkær 2013, Theorem 4.1(b)): if `φ, ψ : S → ℂ`
satisfy `φ (x * y) = φ x * ψ y + ψ x * φ y` for all `x, y : S` with `φ ≠ 0`, then there exist a
constant `c : ℂ` and two multiplicative functions `χ₁, χ₂ : S → ℂ` such that
`ψ x = (χ₁ x + χ₂ x) / 2` and `2 * c * φ x = χ₁ x - χ₂ x` for all `x : S`. -/
theorem IsSineAddition.exists_isSemigroupMultiplicative {S : Type*} [Semigroup S]
    {φ ψ : S → ℂ} (h : IsSineAddition φ ψ) (hφ : φ ≠ 0) :
    ∃ (c : ℂ) (χ₁ χ₂ : S → ℂ),
      IsSemigroupMultiplicative χ₁ ∧
      IsSemigroupMultiplicative χ₂ ∧
      (∀ x : S, ψ x = (χ₁ x + χ₂ x) / 2) ∧
      (∀ x : S, 2 * c * φ x = χ₁ x - χ₂ x) := by
  have h' : ∀ x y : S, φ (x * y) = φ x * ψ y + φ y * ψ x := fun x y ↦ by
    rw [h x y, mul_comm (ψ x) (φ y)]
  rcases (FunctionalEquation.sineAddition_classification two_ne_zero hφ).mp h' with
    ⟨hψ, _⟩ | ⟨χ₁, χ₂, d, _, hd, hφ_eq, hψ_eq⟩
  · exact ⟨0, ψ, ψ, hψ, hψ, fun x ↦ by ring, fun x ↦ by ring⟩
  · refine ⟨(2 * d)⁻¹, χ₁, χ₂, fun x y ↦ map_mul χ₁ x y, fun x y ↦ map_mul χ₂ x y, hψ_eq,
      fun x ↦ ?_⟩
    rw [hφ_eq x]; field_simp [hd]

/-- **Twisted d'Alembert Functional Equation on Semigroups** (Elqorachi–Redouani 2018, Lemma 3.2):
if `σ : S →ₙ* S` is an involutive semigroup endomorphism (`Function.Involutive σ`) and `f : S → ℂ`
satisfies `f (x * y) + f (σ y * x) = 2 * f x * f y` for all `x, y : S`, then there exists a
multiplicative function `m : S → ℂ` such that `f x = (m x + m (σ x)) / 2` for all `x : S`. -/
theorem IsTwistedDAlembert.exists_isSemigroupMultiplicative {S : Type*} [Semigroup S]
    {σ : S →ₙ* S} (hσ : Function.Involutive σ) {f : S → ℂ} (hf : IsTwistedDAlembert σ f) :
    ∃ m : S → ℂ, IsSemigroupMultiplicative m ∧ ∀ x : S, f x = (m x + m (σ x)) / 2 := by
  obtain ⟨χ, hχ⟩ := (FunctionalEquation.dAlembertVariant_classification two_ne_zero hσ f).mp hf
  exact ⟨χ, fun x y ↦ map_mul χ x y, hχ⟩

end ClassicalClassification

section Witnesses

/-- **Positive Witness**: On the additive semigroup `Multiplicative ℕ`, the functions
`φ n = ((2 : ℂ) ^ Multiplicative.toAdd n - 1) / 2` and
`ψ n = ((2 : ℂ) ^ Multiplicative.toAdd n + 1) / 2` satisfy `IsSineAddition φ ψ` with `φ ≠ 0`. -/
private theorem isSineAddition_add_nat_witness :
    ∃ φ ψ : Multiplicative ℕ → ℂ, φ ≠ 0 ∧ IsSineAddition φ ψ := by
  let φ : Multiplicative ℕ → ℂ := fun n ↦ ((2 : ℂ) ^ Multiplicative.toAdd n - 1) / 2
  let ψ : Multiplicative ℕ → ℂ := fun n ↦ ((2 : ℂ) ^ Multiplicative.toAdd n + 1) / 2
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (Multiplicative.ofAdd 1)
    norm_num [φ] at h1
  · intro x y
    simp only [φ, ψ, toAdd_mul, pow_add]
    ring

/-- **Sharpness Witness**: When `φ = 0`, `IsSineAddition 0 ψ` holds for every function `ψ`,
including non-multiplicative functions, demonstrating that `φ ≠ 0` is essential in
`Function.IsSineAddition.exists_isSemigroupMultiplicative`. -/
theorem exists_isSineAddition_zero_not_multiplicative :
    ∃ ψ : Unit → ℂ,
      IsSineAddition (fun _ : Unit ↦ (0 : ℂ)) ψ ∧ ¬ IsSemigroupMultiplicative ψ := by
  refine ⟨fun _ ↦ 2, fun _ _ ↦ by ring, fun hmul ↦ ?_⟩
  have h := hmul () ()
  norm_num at h

end Witnesses

end Function
