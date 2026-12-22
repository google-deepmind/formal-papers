module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Powerful Elements, Exact Powers, Radical Bounds, and Polynomial Squarefreeness Criteria

This module develops the theory of powerful elements (`PaperLib.Monoid.IsPowerful`), exact $j$-th
powers (`PaperLib.Monoid.IsPower`), and perfect powers (`PaperLib.Monoid.IsPerfectPower`) across
monoids with zero, unique factorization monoids, univariate polynomial rings over a field, and
natural numbers:

1. **Powerful elements in monoids with zero**:
   - `PaperLib.Monoid.IsPowerful`, definitional unfolding (`PaperLib.Monoid.isPowerful_def`),
     `@[grind =]` equivalence (`PaperLib.Monoid.isPowerful_iff`), nonzeroness and zero exclusion
     (`PaperLib.Monoid.IsPowerful.ne_zero`, `PaperLib.Monoid.not_isPowerful_zero`), units
     (`PaperLib.IsUnit.isPowerful`, `PaperLib.Monoid.isPowerful_one`), associate invariance
     (`PaperLib.Associated.isPowerful_iff`), closure under products and powers in cancellation-free
     decomposition monoids without zero divisors (`PaperLib.Monoid.IsPowerful.mul`,
     `PaperLib.Monoid.isPowerful_pow_of_ne_zero`, `PaperLib.Monoid.IsPowerful.pow`), and
     incompatibility with squarefreeness and irreducibility
     (`PaperLib.Squarefree.isUnit_of_isPowerful`,
     `PaperLib.Monoid.IsPowerful.not_squarefree_of_not_isUnit`,
     `PaperLib.Monoid.IsPowerful.not_irreducible`).
2. **Multiplicity, normalized factors, coprime splitting, radical divisibility, and Golomb–Erdős**:
   - Multiplicity and normalized-factor characterizations
     (`PaperLib.Monoid.isPowerful_iff_two_le_emultiplicity`,
     `PaperLib.Monoid.isPowerful_iff_two_le_count_normalizedFactors`), splitting across relatively
     prime factors (`PaperLib.Monoid.isPowerful_mul_iff_of_isRelPrime`), radical-square
     divisibility (`PaperLib.UniqueFactorizationMonoid.radical_sq_dvd_of_isPowerful`,
     `PaperLib.UniqueFactorizationMonoid.isPowerful_iff_radical_sq_dvd`), and the Golomb–Erdős
     square-times-cube decomposition `a = x ^ 2 * y ^ 3` with squarefree $y$
     (`PaperLib.Monoid.IsPowerful.exists_sq_mul_cube_and_squarefree`,
     `PaperLib.Monoid.IsPowerful.exists_sq_mul_cube`).
3. **Exact powers and perfect powers**:
   - `PaperLib.Monoid.IsPower` and `PaperLib.Monoid.IsPerfectPower`, their `_def` and `@[grind =]`
     `_iff` lemmas, equivalence with `IsSquare` at exponent $2$
     (`PaperLib.Monoid.isSquare_iff_isPower_two`), algebraic closure and exponent divisibility
     (`PaperLib.Monoid.IsPower.mul`, `PaperLib.Monoid.IsPower.pow`,
     `PaperLib.Monoid.IsPower.of_dvd`), the implications to `PaperLib.Monoid.IsPerfectPower` and
     `PaperLib.Monoid.IsPowerful` (`PaperLib.Monoid.IsPower.isPerfectPower`,
     `PaperLib.Monoid.IsPower.isPowerful`, `PaperLib.Monoid.IsPerfectPower.isPowerful`),
     multiplicity divisibility (`PaperLib.Monoid.IsPower.dvd_emultiplicity`,
     `PaperLib.Monoid.IsPower.dvd_multiplicity`), and coprime factor descent over $\mathbb{N}$
     (`PaperLib.Nat.IsPower.of_mul_left_of_coprime`,
     `PaperLib.Nat.IsPower.of_mul_right_of_coprime`).
4. **Polynomial rings over a field**:
   - Characterization on constants (`PaperLib.Polynomial.isPowerful_C_iff`), obstructions from
     squarefree positive-degree polynomials
     (`PaperLib.Polynomial.not_isPowerful_of_squarefree_of_natDegree_pos`,
     `PaperLib.Polynomial.not_isPower_of_squarefree_of_natDegree_pos`,
     `PaperLib.Polynomial.not_isPerfectPower_of_squarefree_of_natDegree_pos`), exponent
     divisibility and exact characterizations on powers and coprime power products
     (`PaperLib.Polynomial.dvd_of_isPower_pow_mul`, `PaperLib.Polynomial.isPower_pow_mul_of_dvd`,
     `PaperLib.Polynomial.isPower_pow_of_squarefree_iff`,
     `PaperLib.Polynomial.isPowerful_pow_iff`, `PaperLib.Polynomial.isPowerful_pow_mul_iff`,
     `PaperLib.Polynomial.isPowerful_pow_mul_iff_of_one_le`).
5. **Natural numbers, radical inequality, and concrete witnesses**:
   - Prime characterization (`PaperLib.Nat.isPowerful_iff`), radical-square divisibility and
     square-root bound (`PaperLib.Nat.radical_sq_dvd_of_isPowerful`,
     `PaperLib.Nat.isPowerful_iff_radical_sq_dvd`, `PaperLib.Nat.radical_le_sqrt_of_isPowerful`),
     and concrete witnesses over $\mathbb{N}$, $\mathbb{F}_5[X]$, $\mathbb{Q}[X]$, and
     $\mathbb{F}_2[X]$, including witnesses separating `PaperLib.Monoid.IsPowerful` from
     `PaperLib.Monoid.IsPerfectPower` ($72 \in \mathbb{N}$ and $X^2(X + 1)^3 \in \mathbb{Q}[X]$).

## Main declarations

- `PaperLib.Monoid.IsPowerful`, `PaperLib.Monoid.isPowerful_def`,
  `PaperLib.Monoid.isPowerful_iff`, `PaperLib.Monoid.IsPowerful.ne_zero`,
  `PaperLib.Monoid.not_isPowerful_zero`, `PaperLib.IsUnit.isPowerful`,
  `PaperLib.Monoid.isPowerful_one`, `PaperLib.Associated.isPowerful_iff`,
  `PaperLib.Monoid.IsPowerful.mul`, `PaperLib.Monoid.isPowerful_pow_of_ne_zero`,
  `PaperLib.Monoid.IsPowerful.pow`, `PaperLib.Squarefree.isUnit_of_isPowerful`,
  `PaperLib.Monoid.IsPowerful.not_squarefree_of_not_isUnit`,
  `PaperLib.Monoid.IsPowerful.not_irreducible`: powerful elements in monoids with zero.
- `PaperLib.Monoid.isPowerful_iff_two_le_emultiplicity`,
  `PaperLib.Monoid.isPowerful_iff_two_le_count_normalizedFactors`,
  `PaperLib.Monoid.isPowerful_mul_iff_of_isRelPrime`,
  `PaperLib.UniqueFactorizationMonoid.radical_sq_dvd_of_isPowerful`,
  `PaperLib.UniqueFactorizationMonoid.isPowerful_iff_radical_sq_dvd`,
  `PaperLib.Monoid.IsPowerful.exists_sq_mul_cube_and_squarefree`,
  `PaperLib.Monoid.IsPowerful.exists_sq_mul_cube`: multiplicity, normalized-factor,
  coprime-factorization, radical-square, and Golomb–Erdős theorems.
- `PaperLib.Monoid.IsPower`, `PaperLib.Monoid.isPower_def`, `PaperLib.Monoid.isPower_iff`,
  `PaperLib.Monoid.IsPerfectPower`, `PaperLib.Monoid.isPerfectPower_def`,
  `PaperLib.Monoid.isPerfectPower_iff`, `PaperLib.Monoid.isSquare_iff_isPower_two`,
  `PaperLib.Monoid.IsPower.isPerfectPower`, `PaperLib.Monoid.IsPower.isPowerful`,
  `PaperLib.Monoid.IsPerfectPower.isPowerful`, `PaperLib.Monoid.IsPower.dvd_emultiplicity`,
  `PaperLib.Monoid.IsPower.dvd_multiplicity`, `PaperLib.Nat.IsPower.of_mul_left_of_coprime`,
  `PaperLib.Nat.IsPower.of_mul_right_of_coprime`: exact $j$-th powers and perfect powers.
- `PaperLib.Polynomial.isPowerful_C_iff`,
  `PaperLib.Polynomial.not_isPowerful_of_squarefree_of_natDegree_pos`,
  `PaperLib.Polynomial.not_isPower_of_squarefree_of_natDegree_pos`,
  `PaperLib.Polynomial.not_isPerfectPower_of_squarefree_of_natDegree_pos`,
  `PaperLib.Polynomial.dvd_of_isPower_pow_mul`, `PaperLib.Polynomial.isPower_pow_mul_of_dvd`,
  `PaperLib.Polynomial.isPower_pow_of_squarefree_iff`, `PaperLib.Polynomial.isPowerful_pow_iff`,
  `PaperLib.Polynomial.isPowerful_pow_mul_iff`,
  `PaperLib.Polynomial.isPowerful_pow_mul_iff_of_one_le`: powerful and perfect-power criteria for
  polynomials over a field.
- `PaperLib.Nat.isPowerful_iff`, `PaperLib.Nat.radical_sq_dvd_of_isPowerful`,
  `PaperLib.Nat.isPowerful_iff_radical_sq_dvd`, `PaperLib.Nat.radical_le_sqrt_of_isPowerful`:
  natural-number criteria and radical bounds.
- `PaperLib.Nat.isPowerful_one`, `PaperLib.Nat.isPowerful_four`, `PaperLib.Nat.isPowerful_eight`,
  `PaperLib.Nat.isPowerful_nine`, `PaperLib.Nat.isPowerful_seventyTwo`,
  `PaperLib.Nat.not_isPerfectPower_seventyTwo`, `PaperLib.Nat.not_isPowerful_six`,
  `PaperLib.Nat.not_isPowerful_zero`, `PaperLib.Polynomial.not_isPowerful_X_sq_sub_one`,
  `PaperLib.Polynomial.isPowerful_X_sq_zmod_five`,
  `PaperLib.Polynomial.not_isPowerful_X_sq_sub_one_zmod_five`,
  `PaperLib.Polynomial.isPowerful_X_sq_rat`,
  `PaperLib.Polynomial.not_isPowerful_X_sq_sub_one_rat`,
  `PaperLib.Polynomial.isPowerful_X_sq_mul_X_add_one_cube_rat`,
  `PaperLib.Polynomial.not_isPerfectPower_X_sq_mul_X_add_one_cube_rat`,
  `PaperLib.Polynomial.isPowerful_X_sq_sub_one_zmod_two`: concrete positive, negative, and
  separation witnesses.
-/

public section

namespace PaperLib

namespace Monoid

/-- An element $a$ of a monoid with zero $R$ is *powerful* if $a \neq 0$ and every irreducible
element $r \in R$ dividing $a$ satisfies $r^2 \mid a$. -/
def IsPowerful {R : Type*} [MonoidWithZero R] (a : R) : Prop :=
  a ≠ 0 ∧ ∀ r : R, Irreducible r → r ∣ a → r ^ 2 ∣ a

/-- Definitional unfolding of `PaperLib.Monoid.IsPowerful`. -/
theorem isPowerful_def {R : Type*} [MonoidWithZero R] (a : R) :
    IsPowerful a = (a ≠ 0 ∧ ∀ r : R, Irreducible r → r ∣ a → r ^ 2 ∣ a) := by
  rfl

/-- Equivalence characterization of `PaperLib.Monoid.IsPowerful`. -/
@[grind =]
theorem isPowerful_iff {R : Type*} [MonoidWithZero R] {a : R} :
    IsPowerful a ↔ a ≠ 0 ∧ ∀ r : R, Irreducible r → r ∣ a → r ^ 2 ∣ a := by
  exact Iff.rfl

/-- A powerful element is nonzero. -/
theorem IsPowerful.ne_zero {R : Type*} [MonoidWithZero R] {a : R} (ha : IsPowerful a) :
    a ≠ 0 :=
  ha.1

/-- Zero is never powerful in any monoid with zero. -/
theorem not_isPowerful_zero {R : Type*} [MonoidWithZero R] : ¬ IsPowerful (0 : R) :=
  fun h ↦ h.ne_zero rfl

end Monoid

namespace IsUnit

private theorem irreducible_not_dvd_one {R : Type*} [Monoid R] {r : R}
    (hr : Irreducible r) : ¬ r ∣ 1 := by
  rintro ⟨c, hc⟩
  have hrc : r * c = 1 := hc.symm
  have hmul : r = r * (c * r) := by rw [← mul_assoc, hrc, one_mul]
  have hu : IsUnit (c * r) := (hr.isUnit_or_isUnit hmul).resolve_left hr.not_isUnit
  obtain ⟨v, hv⟩ := hu
  have hvc : ((v⁻¹ : Rˣ) : R) * (c * r) = 1 := by rw [← hv, Units.inv_mul]
  have hcr1 : c * r = 1 := by
    have hvc_eq : ((v⁻¹ : Rˣ) : R) * c = c := by
      calc ((v⁻¹ : Rˣ) : R) * c = ((v⁻¹ : Rˣ) : R) * c * 1 := (mul_one _).symm
        _ = ((v⁻¹ : Rˣ) : R) * c * (r * c) := by rw [hrc]
        _ = (((v⁻¹ : Rˣ) : R) * (c * r)) * c := by simp only [mul_assoc]
        _ = 1 * c := by rw [hvc]
        _ = c := one_mul c
    calc c * r = (((v⁻¹ : Rˣ) : R) * c) * r := by rw [hvc_eq]
      _ = ((v⁻¹ : Rˣ) : R) * (c * r) := mul_assoc _ _ _
      _ = 1 := hvc
  exact hr.not_isUnit ⟨⟨r, c, hrc, hcr1⟩, rfl⟩

/-- Any unit in a nontrivial monoid with zero is powerful. -/
theorem isPowerful {R : Type*} [MonoidWithZero R] [Nontrivial R] {a : R}
    (ha : _root_.IsUnit a) : Monoid.IsPowerful a := by
  refine ⟨ha.ne_zero, fun r hr hdvd ↦ ?_⟩
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨b, hb⟩ := hdvd
  have h1 : r ∣ 1 := ⟨b * (u⁻¹ : Rˣ), by rw [← mul_assoc, ← hb, Units.mul_inv]⟩
  exact False.elim (irreducible_not_dvd_one hr h1)

end IsUnit

namespace Monoid

/-- In a nontrivial monoid with zero, `1` is powerful. -/
theorem isPowerful_one {R : Type*} [MonoidWithZero R] [Nontrivial R] : IsPowerful (1 : R) :=
  PaperLib.IsUnit.isPowerful isUnit_one

end Monoid

namespace Associated

/-- Being powerful is invariant under multiplication by units (`Associated`). -/
theorem isPowerful_iff {R : Type*} [MonoidWithZero R] {a b : R}
    (h : _root_.Associated a b) : Monoid.IsPowerful a ↔ Monoid.IsPowerful b := by
  rw [Monoid.isPowerful_iff, Monoid.isPowerful_iff, h.ne_zero_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
  rw [h.dvd_iff_dvd_right, h.dvd_iff_dvd_right]

end Associated

namespace Monoid

/-- In a commutative monoid with zero without nonzero zero divisors in which irreducibles are
prime, the product of two powerful elements is powerful. -/
theorem IsPowerful.mul {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R]
    [DecompositionMonoid R] {a b : R} (ha : IsPowerful a) (hb : IsPowerful b) :
    IsPowerful (a * b) := by
  refine ⟨mul_ne_zero ha.ne_zero hb.ne_zero, fun r hr hdvd ↦ ?_⟩
  rcases hr.prime.dvd_or_dvd hdvd with hra | hrb
  · exact dvd_mul_of_dvd_left (ha.2 r hr hra) b
  · exact dvd_mul_of_dvd_right (hb.2 r hr hrb) a

/-- In a commutative monoid with zero without nonzero zero divisors in which irreducibles are
prime, any power $a^j$ with $a \neq 0$ and $j \ge 2$ is powerful. -/
theorem isPowerful_pow_of_ne_zero {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R]
    [DecompositionMonoid R] {a : R} (ha : a ≠ 0) {j : ℕ} (hj : 2 ≤ j) :
    IsPowerful (a ^ j) := by
  refine ⟨pow_ne_zero j ha, fun r hr hdvd ↦ ?_⟩
  exact (pow_dvd_pow_of_dvd (hr.prime.dvd_of_dvd_pow hdvd) 2).trans (pow_dvd_pow a hj)

/-- In a commutative monoid with zero without nonzero zero divisors in which irreducibles are
prime, any $j$-th power ($j \ge 2$) of a powerful element is powerful. -/
theorem IsPowerful.pow {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R]
    [DecompositionMonoid R] {a : R} (ha : IsPowerful a) {j : ℕ} (hj : 2 ≤ j) :
    IsPowerful (a ^ j) :=
  isPowerful_pow_of_ne_zero ha.ne_zero hj

end Monoid

namespace Squarefree

/-- In a commutative monoid with zero satisfying well-founded strict divisibility, an element
that is both squarefree and powerful must be a unit. -/
theorem isUnit_of_isPowerful {R : Type*} [CommMonoidWithZero R] [WfDvdMonoid R]
    {a : R} (hsq : _root_.Squarefree a) (hpow : Monoid.IsPowerful a) : _root_.IsUnit a := by
  by_contra hnu
  obtain ⟨r, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hpow.ne_zero
  have hr2 : r * r ∣ a := by rw [← sq]; exact hpow.2 r hirr hdvd
  exact hirr.not_isUnit (hsq r hr2)

end Squarefree

namespace Monoid

/-- In a commutative monoid with zero satisfying well-founded strict divisibility, a non-unit
powerful element cannot be squarefree. -/
theorem IsPowerful.not_squarefree_of_not_isUnit {R : Type*} [CommMonoidWithZero R] [WfDvdMonoid R]
    {a : R} (ha : IsPowerful a) (hnu : ¬ _root_.IsUnit a) : ¬ _root_.Squarefree a :=
  fun hsq ↦ hnu (PaperLib.Squarefree.isUnit_of_isPowerful hsq ha)

/-- An irreducible element of a commutative monoid with zero cannot be powerful. -/
theorem IsPowerful.not_irreducible {R : Type*} [CommMonoidWithZero R] {a : R}
    (ha : IsPowerful a) : ¬ Irreducible a := by
  intro hirr
  have ha2 : a * a ∣ a := by rw [← sq]; exact ha.2 a hirr dvd_rfl
  exact hirr.not_isUnit (hirr.squarefree a ha2)

/-- An element $a$ of a monoid with zero is powerful if and only if $a \neq 0$ and every
irreducible divisor of $a$ has `emultiplicity` at least $2$ in $a$. -/
theorem isPowerful_iff_two_le_emultiplicity {R : Type*} [MonoidWithZero R] (a : R) :
    IsPowerful a ↔ a ≠ 0 ∧ ∀ r : R, Irreducible r → r ∣ a → (2 : ℕ∞) ≤ emultiplicity r a := by
  simp only [isPowerful_iff, pow_dvd_iff_le_emultiplicity, Nat.cast_ofNat]

/-- Over a commutative monoid with zero where irreducibles are prime and nonzero elements are
cancellative, $a$ is powerful if and only if $a \neq 0$ and every prime divisor of $a$ has
`emultiplicity` at least $2$ in $a$. -/
theorem isPowerful_iff_two_le_emultiplicity_of_prime {R : Type*} [CommMonoidWithZero R]
    [IsCancelMulZero R] [DecompositionMonoid R] (a : R) :
    IsPowerful a ↔ a ≠ 0 ∧ ∀ p : R, Prime p → p ∣ a → (2 : ℕ∞) ≤ emultiplicity p a := by
  rw [isPowerful_iff_two_le_emultiplicity]
  simp only [irreducible_iff_prime]

/-- In a normalized unique factorization monoid, $a$ is powerful if and only if $a \neq 0$ and
every factor appearing in `UniqueFactorizationMonoid.normalizedFactors a` occurs with
multiplicity at least $2$. -/
theorem isPowerful_iff_two_le_count_normalizedFactors {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R] (a : R) :
    IsPowerful a ↔
      a ≠ 0 ∧ ∀ r ∈ UniqueFactorizationMonoid.normalizedFactors a,
        2 ≤ (UniqueFactorizationMonoid.normalizedFactors a).count r := by
  rw [isPowerful_iff_two_le_emultiplicity]
  refine and_congr_right fun ha0 ↦ ⟨fun h r hr ↦ ?_, fun h r hr hdvd ↦ ?_⟩
  · have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor r hr
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor r hr
    have hdvd : r ∣ a := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hr
    have h2 := h r hirr hdvd
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hirr ha0, hnorm] at h2
    exact_mod_cast h2
  · obtain ⟨q, hq, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd ha0 hr hdvd
    have hnorm_eq : normalize r = q := by
      have h1 : normalize r = normalize q := normalize_eq_normalize hassoc.dvd hassoc.symm.dvd
      rwa [UniqueFactorizationMonoid.normalize_normalized_factor q hq] at h1
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hr ha0, hnorm_eq]
    exact_mod_cast h q hq

/-- If $a$ and $b$ are relatively prime elements of a decomposition monoid without nonzero zero
divisors, then $a b$ is powerful if and only if both $a$ and $b$ are powerful. -/
theorem isPowerful_mul_iff_of_isRelPrime {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R]
    [DecompositionMonoid R] {a b : R} (hab : IsRelPrime a b) :
    IsPowerful (a * b) ↔ IsPowerful a ∧ IsPowerful b := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ha.mul hb⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h.ne_zero
  have hb0 : b ≠ 0 := right_ne_zero_of_mul h.ne_zero
  refine ⟨⟨ha0, fun r hr hra ↦ ?_⟩, ⟨hb0, fun r hr hrb ↦ ?_⟩⟩
  · have hr2 : r ^ 2 ∣ a * b := h.2 r hr (dvd_mul_of_dvd_left hra b)
    have hrnb : ¬ r ∣ b := fun hrb ↦ hr.not_isUnit (hab hra hrb)
    have hrp : IsRelPrime (r ^ 2) b := (hr.isRelPrime_iff_not_dvd.mpr hrnb).pow_left
    exact hrp.dvd_of_dvd_mul_right hr2
  · have hr2 : r ^ 2 ∣ a * b := h.2 r hr (dvd_mul_of_dvd_right hrb a)
    have hrna : ¬ r ∣ a := fun hra ↦ hr.not_isUnit (hab hra hrb)
    have hrp : IsRelPrime (r ^ 2) a := (hr.isRelPrime_iff_not_dvd.mpr hrna).pow_left
    exact hrp.dvd_of_dvd_mul_right (mul_comm a b ▸ hr2)

/-- **Golomb–Erdős decomposition** (with squarefree cube base): every powerful element $a$ in a
unique factorization monoid can be written as $a = x^2 y^3$ for some $x, y$ with $y$
squarefree. -/
theorem IsPowerful.exists_sq_mul_cube_and_squarefree {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {a : R} (ha : IsPowerful a) :
    ∃ x y : R, a = x ^ 2 * y ^ 3 ∧ Squarefree y := by
  obtain ⟨e, d, hed, hd⟩ := exists_sq_mul_squarefree a
  have hd0 : d ≠ 0 := right_ne_zero_of_mul (hed.symm ▸ ha.ne_zero)
  have hde : d ∣ e := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hd0]
    intro p hp
    by_cases hpd : p ∣ d
    · have hed_mul : (2 : ℕ∞) ≤ emultiplicity p a :=
        (isPowerful_iff_two_le_emultiplicity a).mp ha |>.2 p hp.irreducible
          (hed ▸ dvd_mul_of_dvd_right hpd _)
      have hpd_le : emultiplicity p d ≤ 1 :=
        ((squarefree_iff_emultiplicity_le_one d).mp hd p).resolve_right hp.not_isUnit
      rw [← hed, emultiplicity_mul hp, emultiplicity_pow hp] at hed_mul
      have hpe0 : emultiplicity p e ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add] at hed_mul
        exact absurd (hed_mul.trans hpd_le) (by decide)
      have h1_le : (1 : ℕ∞) ≤ emultiplicity p e :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hpe0)
      exact hpd_le.trans h1_le
    · simp [emultiplicity_eq_zero.mpr hpd]
  obtain ⟨x, rfl⟩ := hde
  refine ⟨x, d, ?_, hd⟩
  rw [← hed, mul_pow, pow_succ d 2, mul_comm (d ^ 2) (x ^ 2)]
  ac_rfl

/-- **Golomb–Erdős decomposition**: every powerful element $a$ in a unique factorization monoid
can be written as $a = x^2 y^3$ for some $x, y \in R$. -/
theorem IsPowerful.exists_sq_mul_cube {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] {a : R} (ha : IsPowerful a) :
    ∃ x y : R, a = x ^ 2 * y ^ 3 :=
  let ⟨x, y, hxy, _⟩ := ha.exists_sq_mul_cube_and_squarefree
  ⟨x, y, hxy⟩

end Monoid

namespace UniqueFactorizationMonoid

open _root_.UniqueFactorizationMonoid
open PaperLib.Monoid

/-- If $a$ is powerful in a normalized unique factorization monoid, then
$\mathrm{rad}(a)^2 \mid a$. -/
theorem radical_sq_dvd_of_isPowerful {R : Type*} [CommMonoidWithZero R]
    [_root_.UniqueFactorizationMonoid R] [NormalizationMonoid R] {a : R} (ha : IsPowerful a) :
    radical a ^ 2 ∣ a := by
  classical
  rw [radical, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ fun p hp ↦ ?_
  · intro p hp q hq hpq
    exact (pairwise_primeFactors_isRelPrime hp hq hpq).pow
  · rw [mem_primeFactors] at hp
    exact ha.2 p (irreducible_of_normalized_factor p hp) (dvd_of_mem_normalizedFactors hp)

/-- In a normalized unique factorization monoid, an element $a$ is powerful if and only if
$a \neq 0$ and $\mathrm{rad}(a)^2 \mid a$. -/
theorem isPowerful_iff_radical_sq_dvd {R : Type*} [CommMonoidWithZero R]
    [_root_.UniqueFactorizationMonoid R] [NormalizationMonoid R] (a : R) :
    IsPowerful a ↔ a ≠ 0 ∧ radical a ^ 2 ∣ a := by
  refine ⟨fun ha ↦ ⟨ha.ne_zero, radical_sq_dvd_of_isPowerful ha⟩, fun ⟨ha0, hdvd⟩ ↦ ?_⟩
  refine ⟨ha0, fun r hr hra ↦ ?_⟩
  have hrrad : r ∣ radical a := (dvd_radical_iff_of_irreducible hr ha0).mpr hra
  exact (pow_dvd_pow_of_dvd hrrad 2).trans hdvd

end UniqueFactorizationMonoid

namespace Monoid

/-- An element $a$ of a monoid $R$ is a *$j$-th power* (`PaperLib.Monoid.IsPower j a`) if
$a = g^j$ for some $g \in R$. -/
def IsPower {R : Type*} [Monoid R] (j : ℕ) (a : R) : Prop :=
  ∃ g : R, a = g ^ j

/-- Definitional unfolding of `PaperLib.Monoid.IsPower`. -/
theorem isPower_def {R : Type*} [Monoid R] (j : ℕ) (a : R) :
    IsPower j a = (∃ g : R, a = g ^ j) := by
  rfl

/-- Equivalence characterization of `PaperLib.Monoid.IsPower`. -/
@[grind =]
theorem isPower_iff {R : Type*} [Monoid R] {j : ℕ} {a : R} :
    IsPower j a ↔ ∃ g : R, a = g ^ j := by
  exact Iff.rfl

/-- An element $a$ of a monoid $R$ is a *perfect power* (`PaperLib.Monoid.IsPerfectPower a`) if
there exists $j > 1$ such that $a$ is a $j$-th power. -/
def IsPerfectPower {R : Type*} [Monoid R] (a : R) : Prop :=
  ∃ j : ℕ, 1 < j ∧ IsPower j a

/-- Definitional unfolding of `PaperLib.Monoid.IsPerfectPower`. -/
theorem isPerfectPower_def {R : Type*} [Monoid R] (a : R) :
    IsPerfectPower a = (∃ j : ℕ, 1 < j ∧ IsPower j a) := by
  rfl

/-- Equivalence characterization of `PaperLib.Monoid.IsPerfectPower`. -/
@[grind =]
theorem isPerfectPower_iff {R : Type*} [Monoid R] {a : R} :
    IsPerfectPower a ↔ ∃ j : ℕ, 1 < j ∧ IsPower j a := by
  exact Iff.rfl

/-- Being a square (`IsSquare`) is equivalent to being a $2$-nd power (`IsPower 2`). -/
theorem isSquare_iff_isPower_two {R : Type*} [Monoid R] (a : R) :
    IsSquare a ↔ IsPower 2 a :=
  isSquare_iff_exists_sq a

/-- Every element is a $1$-st power. -/
theorem isPower_one {R : Type*} [Monoid R] (a : R) : IsPower 1 a :=
  ⟨a, (pow_one a).symm⟩

/-- Every $j$-th power $a^j$ satisfies `IsPower j (a ^ j)`. -/
theorem isPower_pow {R : Type*} [Monoid R] (a : R) (j : ℕ) : IsPower j (a ^ j) :=
  ⟨a, rfl⟩

/-- An element is a $0$-th power if and only if it equals $1$. -/
theorem isPower_zero_iff {R : Type*} [Monoid R] (a : R) : IsPower 0 a ↔ a = 1 := by
  simp [IsPower]

/-- The identity element $1$ is a $j$-th power for every $j \in \mathbb{N}$. -/
theorem isPower_one_right {R : Type*} [Monoid R] (j : ℕ) : IsPower j (1 : R) :=
  ⟨1, (one_pow j).symm⟩

/-- In a commutative monoid, the product of two $j$-th powers is a $j$-th power. -/
theorem IsPower.mul {R : Type*} [CommMonoid R] {j : ℕ} {a b : R}
    (ha : IsPower j a) (hb : IsPower j b) : IsPower j (a * b) := by
  obtain ⟨g, rfl⟩ := ha
  obtain ⟨h, rfl⟩ := hb
  exact ⟨g * h, (mul_pow g h j).symm⟩

/-- Any power of a $j$-th power is a $j$-th power. -/
theorem IsPower.pow {R : Type*} [Monoid R] {j : ℕ} {a : R}
    (ha : IsPower j a) (k : ℕ) : IsPower j (a ^ k) := by
  obtain ⟨g, rfl⟩ := ha
  exact ⟨g ^ k, by rw [← pow_mul, mul_comm j k, pow_mul]⟩

/-- If $i \mid j$, then any $j$-th power is an $i$-th power. -/
theorem IsPower.of_dvd {R : Type*} [Monoid R] {i j : ℕ} {a : R}
    (hij : i ∣ j) (ha : IsPower j a) : IsPower i a := by
  obtain ⟨k, rfl⟩ := hij
  obtain ⟨g, rfl⟩ := ha
  exact ⟨g ^ k, by rw [← pow_mul, mul_comm k i]⟩

/-- Any $j$-th power with $1 < j$ is a perfect power. -/
theorem IsPower.isPerfectPower {R : Type*} [Monoid R] {j : ℕ} {a : R}
    (ha : IsPower j a) (hj : 1 < j) : IsPerfectPower a :=
  ⟨j, hj, ha⟩

/-- Any nonzero $j$-th power with $2 \le j$ in a commutative decomposition monoid with zero is
powerful. -/
theorem IsPower.isPowerful {R : Type*} [CommMonoidWithZero R] [DecompositionMonoid R]
    {j : ℕ} {a : R} (hp : IsPower j a) (hj : 2 ≤ j) (ha : a ≠ 0) : IsPowerful a := by
  obtain ⟨g, rfl⟩ := hp
  refine ⟨ha, fun r hr hdvd ↦ ?_⟩
  exact (pow_dvd_pow_of_dvd (hr.prime.dvd_of_dvd_pow hdvd) 2).trans (pow_dvd_pow g hj)

/-- Any nonzero perfect power in a commutative decomposition monoid with zero is powerful. -/
theorem IsPerfectPower.isPowerful {R : Type*} [CommMonoidWithZero R] [DecompositionMonoid R]
    {a : R} (hp : IsPerfectPower a) (ha : a ≠ 0) : IsPowerful a :=
  let ⟨_, hj, hpow⟩ := hp
  hpow.isPowerful hj ha

/-- If $a$ is a $j$-th power and $p$ is prime, then $(j : \mathbb{N}_\infty)$ divides
`emultiplicity p a`. -/
theorem IsPower.dvd_emultiplicity {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {j : ℕ} {a p : R} (ha : IsPower j a) (hp : Prime p) : (j : ℕ∞) ∣ emultiplicity p a := by
  obtain ⟨g, rfl⟩ := ha
  exact ⟨emultiplicity p g, emultiplicity_pow hp⟩

private theorem dvd_of_natCast_dvd_natCast_enat {j e : ℕ} (h : (j : ℕ∞) ∣ (e : ℕ∞)) :
    j ∣ e := by
  obtain ⟨m, hm⟩ := h
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [Nat.cast_zero, zero_mul, Nat.cast_eq_zero] at hm
    simp [hm]
  · cases m with
    | top =>
      rw [ENat.mul_top (by exact_mod_cast hj)] at hm
      exact False.elim (ENat.natCast_ne_top e hm)
    | coe n =>
      exact ⟨n, by exact_mod_cast hm⟩

/-- If $a$ is a $j$-th power and $p$ is prime, then $j$ divides `multiplicity p a`. -/
theorem IsPower.dvd_multiplicity {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {j : ℕ} {a p : R} (ha : IsPower j a) (hp : Prime p) : j ∣ multiplicity p a := by
  have hdvd := ha.dvd_emultiplicity hp
  by_cases htop : emultiplicity p a = ⊤
  · simp [multiplicity, htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk] at hdvd
    rw [multiplicity_eq_of_emultiplicity_eq_some hk.symm]
    exact dvd_of_natCast_dvd_natCast_enat hdvd

end Monoid

namespace Nat

open _root_.Nat
open PaperLib.Monoid

/-- If the product $a b$ of coprime natural numbers $a, b \in \mathbb{N}$ is a $j$-th power,
then $a$ is a $j$-th power. -/
theorem IsPower.of_mul_left_of_coprime {j a b : ℕ}
    (h : Monoid.IsPower j (a * b)) (hcop : Coprime a b) : Monoid.IsPower j a := by
  rcases eq_or_ne j 0 with rfl | hj
  · rcases h with ⟨g, hg⟩
    rw [pow_zero, mul_eq_one] at hg
    exact ⟨1, by rw [hg.1, pow_zero]⟩
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by rw [zero_pow hj]⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [coprime_zero_right] at hcop
    exact ⟨1, by rw [hcop, one_pow]⟩
  rcases h with ⟨g, hg⟩
  refine ⟨floorRoot j a, ?_⟩
  refine eq_of_factorization_eq ha (pow_ne_zero j (floorRoot_ne_zero.mpr ⟨hj, ha⟩)) fun p ↦ ?_
  rw [factorization_pow, factorization_floorRoot, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.floorDiv_apply]
  by_cases hpa : a.factorization p = 0
  · simp [hpa]
  have hpb : b.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, support_factorization]
    exact Finset.disjoint_left.mp hcop.disjoint_primeFactors (Finsupp.mem_support_iff.mpr hpa)
  have hfac : a.factorization p = j * g.factorization p := by
    have hcongr := congrArg (fun n ↦ n.factorization p) hg
    simpa [factorization_mul ha hb, hpb, factorization_pow] using hcongr
  change a.factorization p = j * (a.factorization p / j)
  rw [hfac, _root_.Nat.mul_div_cancel_left _ (_root_.Nat.pos_of_ne_zero hj)]

/-- If the product $a b$ of coprime natural numbers $a, b \in \mathbb{N}$ is a $j$-th power,
then $b$ is a $j$-th power. -/
theorem IsPower.of_mul_right_of_coprime {j a b : ℕ}
    (h : Monoid.IsPower j (a * b)) (hcop : Coprime a b) : Monoid.IsPower j b :=
  PaperLib.Nat.IsPower.of_mul_left_of_coprime (mul_comm a b ▸ h) hcop.symm

end Nat

namespace Polynomial

open _root_.Polynomial
open PaperLib.Monoid

section Field

variable {K : Type*} [Field K]

/-- Over a field $K$, a constant polynomial $C(c)$ is powerful if and only if $c \neq 0$. -/
theorem isPowerful_C_iff (c : K) : IsPowerful (C c) ↔ c ≠ 0 := by
  refine ⟨fun hc h0 ↦ hc.ne_zero (by simp [h0]), fun hc ↦ ?_⟩
  exact PaperLib.IsUnit.isPowerful (isUnit_C.mpr hc.isUnit)

/-- Over a field $K$, a squarefree polynomial of positive degree cannot be powerful. -/
theorem not_isPowerful_of_squarefree_of_natDegree_pos {f : K[X]}
    (hsq : _root_.Squarefree f) (hdeg : 0 < f.natDegree) : ¬ IsPowerful f := by
  intro hpow
  have hunit : _root_.IsUnit f := PaperLib.Squarefree.isUnit_of_isPowerful hsq hpow
  have hzero : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  omega

/-- Over a field $K$, a squarefree polynomial of positive degree cannot be a $j$-th power for any
$j > 1$. -/
theorem not_isPower_of_squarefree_of_natDegree_pos {f : K[X]} {j : ℕ}
    (hsq : _root_.Squarefree f) (hdeg : 0 < f.natDegree) (hj : 1 < j) : ¬ IsPower j f := by
  intro hp
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  exact not_isPowerful_of_squarefree_of_natDegree_pos hsq hdeg (hp.isPowerful hj hf0)

/-- Over a field $K$, a squarefree polynomial of positive degree cannot be a perfect power. -/
theorem not_isPerfectPower_of_squarefree_of_natDegree_pos {f : K[X]}
    (hsq : _root_.Squarefree f) (hdeg : 0 < f.natDegree) : ¬ IsPerfectPower f := by
  rintro ⟨j, hj, hp⟩
  exact not_isPower_of_squarefree_of_natDegree_pos hsq hdeg hj hp

/-- Over a field $K$, if $A, B \in K[X]$ are nonzero and relatively prime with $A$ squarefree of
positive degree, and $A^e B^k$ is a $j$-th power, then $j \mid e$. -/
theorem dvd_of_isPower_pow_mul {A B : K[X]} {e k j : ℕ}
    (hsqA : _root_.Squarefree A) (hAB : IsRelPrime A B) (_hA : A ≠ 0) (_hB : B ≠ 0)
    (hdegA : 0 < A.natDegree) (hp : IsPower j (A ^ e * B ^ k)) : j ∣ e := by
  obtain ⟨p, hirr, hpA⟩ := exists_irreducible_of_natDegree_pos hdegA
  have hprime : Prime p := _root_.UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hmultA : emultiplicity p A = 1 := by
    refine le_antisymm ?_ ?_
    · exact ((squarefree_iff_emultiplicity_le_one A).mp hsqA p).resolve_right hirr.not_isUnit
    · exact pow_dvd_iff_le_emultiplicity.mp (by simpa using hpA)
  have hpB : ¬ p ∣ B := fun hpb ↦ hirr.not_isUnit (hAB hpA hpb)
  have hmultB : emultiplicity p B = 0 := emultiplicity_eq_zero.mpr hpB
  have hmult : emultiplicity p (A ^ e * B ^ k) = (e : ℕ∞) := by
    rw [emultiplicity_mul hprime, emultiplicity_pow hprime, emultiplicity_pow hprime,
      hmultA, hmultB, mul_one, mul_zero, add_zero]
  have hdvd := hp.dvd_emultiplicity hprime
  rw [hmult] at hdvd
  exact dvd_of_natCast_dvd_natCast_enat hdvd

/-- If $j \mid e$ and $j \mid k$, then $A^e B^k$ is a $j$-th power in $K[X]$. -/
theorem isPower_pow_mul_of_dvd {A B : K[X]} {j e k : ℕ}
    (hje : j ∣ e) (hjk : j ∣ k) : IsPower j (A ^ e * B ^ k) :=
  (isPower_pow A e |>.of_dvd hje).mul (isPower_pow B k |>.of_dvd hjk)

/-- Over a field $K$, if $A \in K[X]$ is squarefree of positive degree, then $A^e$ is a $j$-th
power if and only if $j \mid e$. -/
theorem isPower_pow_of_squarefree_iff {A : K[X]} {j e : ℕ}
    (hsq : _root_.Squarefree A) (hdeg : 0 < A.natDegree) : IsPower j (A ^ e) ↔ j ∣ e := by
  refine ⟨fun hp ↦ ?_, fun hje ↦ (isPower_pow A e).of_dvd hje⟩
  have hA0 : A ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  exact dvd_of_isPower_pow_mul hsq isRelPrime_one_right hA0 one_ne_zero hdeg (k := 0)
    (by simpa using hp)

/-- Over a field $K$, if $A \in K[X]$ is squarefree of positive degree, then $A^e$ is powerful if
and only if $e = 0$ or $2 \le e$. -/
theorem isPowerful_pow_iff {A : K[X]} {e : ℕ}
    (hsq : _root_.Squarefree A) (hdeg : 0 < A.natDegree) :
    IsPowerful (A ^ e) ↔ e = 0 ∨ 2 ≤ e := by
  have hA0 : A ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  rcases eq_or_ne e 0 with rfl | he0
  · simp only [pow_zero, true_or, iff_true]
    exact isPowerful_one
  · refine ⟨fun hpow ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne e 1 with rfl | he1
      · rw [pow_one] at hpow
        exact False.elim (not_isPowerful_of_squarefree_of_natDegree_pos hsq hdeg hpow)
      · exact Or.inr (by omega)
    · exact isPowerful_pow_of_ne_zero hA0 (h.resolve_left he0)

/-- Over a field $K$, if $A, B \in K[X]$ are squarefree, relatively prime, and of positive degree,
then $A^e B^k$ is powerful if and only if $(e = 0 \lor 2 \le e) \land (k = 0 \lor 2 \le k)$. -/
theorem isPowerful_pow_mul_iff {A B : K[X]} {e k : ℕ}
    (hsqA : _root_.Squarefree A) (hsqB : _root_.Squarefree B) (hAB : IsRelPrime A B)
    (hdegA : 0 < A.natDegree) (hdegB : 0 < B.natDegree) :
    IsPowerful (A ^ e * B ^ k) ↔ (e = 0 ∨ 2 ≤ e) ∧ (k = 0 ∨ 2 ≤ k) := by
  rw [isPowerful_mul_iff_of_isRelPrime (hAB.pow (m := e) (n := k)),
    isPowerful_pow_iff hsqA hdegA, isPowerful_pow_iff hsqB hdegB]

/-- Over a field $K$, if $A, B \in K[X]$ are squarefree, relatively prime, and of positive degree,
and $e, k \ge 1$, then $A^e B^k$ is powerful if and only if $2 \le e \land 2 \le k$. -/
theorem isPowerful_pow_mul_iff_of_one_le {A B : K[X]} {e k : ℕ}
    (hsqA : _root_.Squarefree A) (hsqB : _root_.Squarefree B) (hAB : IsRelPrime A B)
    (hdegA : 0 < A.natDegree) (hdegB : 0 < B.natDegree) (he : 1 ≤ e) (hk : 1 ≤ k) :
    IsPowerful (A ^ e * B ^ k) ↔ 2 ≤ e ∧ 2 ≤ k := by
  rw [isPowerful_pow_mul_iff hsqA hsqB hAB hdegA hdegB]
  omega

end Field

end Polynomial

namespace Nat

open _root_.Nat
open PaperLib.Monoid

/-- A natural number $n$ is powerful if and only if $n \neq 0$ and $p^2 \mid n$ for every prime
$p \mid n$. -/
theorem isPowerful_iff (n : ℕ) :
    IsPowerful n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n := by
  rw [Monoid.isPowerful_iff]
  simp only [_root_.Nat.irreducible_iff_prime, _root_.Nat.prime_iff]

/-- If $n \in \mathbb{N}$ is powerful, then $\mathrm{rad}(n)^2 \mid n$. -/
theorem radical_sq_dvd_of_isPowerful {n : ℕ} (hn : IsPowerful n) :
    _root_.UniqueFactorizationMonoid.radical n ^ 2 ∣ n :=
  PaperLib.UniqueFactorizationMonoid.radical_sq_dvd_of_isPowerful hn

/-- A natural number $n$ is powerful if and only if $n \neq 0$ and $\mathrm{rad}(n)^2 \mid n$. -/
theorem isPowerful_iff_radical_sq_dvd (n : ℕ) :
    IsPowerful n ↔ n ≠ 0 ∧ _root_.UniqueFactorizationMonoid.radical n ^ 2 ∣ n :=
  PaperLib.UniqueFactorizationMonoid.isPowerful_iff_radical_sq_dvd n

/-- If $n \in \mathbb{N}$ is powerful, then $\mathrm{rad}(n) \le \sqrt{n}$ in $\mathbb{R}$. -/
theorem radical_le_sqrt_of_isPowerful {n : ℕ} (hn : IsPowerful n) :
    ((_root_.UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤ Real.sqrt n := by
  have hn0 : 0 < n := _root_.Nat.pos_of_ne_zero hn.ne_zero
  have hle : _root_.UniqueFactorizationMonoid.radical n ^ 2 ≤ n :=
    _root_.Nat.le_of_dvd hn0 (radical_sq_dvd_of_isPowerful hn)
  have hreal : ((_root_.UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hcast : ((_root_.UniqueFactorizationMonoid.radical n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
      _root_.Nat.cast_le.mpr hle
    simpa only [_root_.Nat.cast_pow] using hcast
  exact Real.le_sqrt_of_sq_le hreal

/-! ### Concrete natural-number witnesses -/

/-- The natural number $1$ is powerful. -/
theorem isPowerful_one : IsPowerful (1 : ℕ) :=
  Monoid.isPowerful_one

/-- The natural number $4 = 2^2$ is powerful. -/
theorem isPowerful_four : IsPowerful (4 : ℕ) := by
  have hp : Monoid.IsPower 2 (4 : ℕ) := ⟨2, by norm_num⟩
  exact hp.isPowerful le_rfl (by decide)

/-- The natural number $8 = 2^3$ is powerful. -/
theorem isPowerful_eight : IsPowerful (8 : ℕ) := by
  have hp : Monoid.IsPower 3 (8 : ℕ) := ⟨2, by norm_num⟩
  exact hp.isPowerful (by decide) (by decide)

/-- The natural number $9 = 3^2$ is powerful. -/
theorem isPowerful_nine : IsPowerful (9 : ℕ) := by
  have hp : Monoid.IsPower 2 (9 : ℕ) := ⟨3, by norm_num⟩
  exact hp.isPowerful le_rfl (by decide)

/-- The natural number $72 = 2^3 \cdot 3^2$ is powerful. -/
theorem isPowerful_seventyTwo : IsPowerful (72 : ℕ) := by
  have h8 : IsPowerful (8 : ℕ) := isPowerful_eight
  have h9 : IsPowerful (9 : ℕ) := isPowerful_nine
  simpa using h8.mul h9

/-- The natural number $72 = 2^3 \cdot 3^2$ is powerful but not a perfect power. -/
theorem not_isPerfectPower_seventyTwo : ¬ IsPerfectPower (72 : ℕ) := by
  rintro ⟨j, hj, hp⟩
  have h2 : j ∣ multiplicity 2 (72 : ℕ) := hp.dvd_multiplicity (prime_two.prime)
  have h3 : j ∣ multiplicity 3 (72 : ℕ) := hp.dvd_multiplicity (prime_three.prime)
  have hm2 : multiplicity 2 (72 : ℕ) = 3 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hm3 : multiplicity 3 (72 : ℕ) = 2 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [hm2] at h2
  rw [hm3] at h3
  have hgcd : j ∣ _root_.Nat.gcd 3 2 := _root_.Nat.dvd_gcd h2 h3
  have h1 : j ∣ 1 := by simpa using hgcd
  have hj1 : j = 1 := _root_.Nat.eq_one_of_dvd_one h1
  omega

/-- The natural number $6$ is not powerful. -/
theorem not_isPowerful_six : ¬ IsPowerful (6 : ℕ) := by
  rw [PaperLib.Nat.isPowerful_iff]
  intro ⟨_, h⟩
  have h4 : 2 ^ 2 ∣ 6 := h 2 prime_two (by decide)
  revert h4
  decide

/-- The natural number $0$ is not powerful. -/
theorem not_isPowerful_zero : ¬ IsPowerful (0 : ℕ) :=
  Monoid.not_isPowerful_zero

end Nat

namespace Polynomial

open _root_.Polynomial
open PaperLib.Monoid

/-! ### Concrete polynomial witnesses -/

/-- Over any field $K$ of characteristic $\neq 2$, the polynomial $X^2 - 1$ is squarefree of
degree $2$ and hence not powerful. -/
theorem not_isPowerful_X_sq_sub_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ IsPowerful ((X : K[X]) ^ 2 - 1) := by
  have hfac : (X : K[X]) ^ 2 - 1 = (X - C 1) * (X - C (-1 : K)) := by
    simp only [map_one, map_neg]
    ring
  have hrel : IsRelPrime (X - C (1 : K)) (X - C (-1 : K)) := by
    refine IsCoprime.isRelPrime (isCoprime_X_sub_C_of_isUnit_sub ?_)
    have h11 : (1 : K) - (-1) = 2 := by ring
    rw [h11]
    exact h2.isUnit
  have hsq : _root_.Squarefree ((X : K[X]) ^ 2 - 1) := by
    rw [hfac, squarefree_mul_iff]
    exact ⟨hrel, (irreducible_X_sub_C _).squarefree, (irreducible_X_sub_C _).squarefree⟩
  have hdeg : 0 < ((X : K[X]) ^ 2 - 1).natDegree := by
    rw [show (X : K[X]) ^ 2 - 1 = X ^ 2 - C 1 by simp, natDegree_X_pow_sub_C]
    decide
  exact not_isPowerful_of_squarefree_of_natDegree_pos hsq hdeg

/-- In $(\mathbb{Z}/5\mathbb{Z})[X]$, the polynomial $X^2$ is powerful. -/
theorem isPowerful_X_sq_zmod_five : IsPowerful ((X : (ZMod 5)[X]) ^ 2) := by
  have : Fact (_root_.Nat.Prime 5) := ⟨by decide⟩
  exact isPowerful_pow_of_ne_zero X_ne_zero le_rfl

/-- In $(\mathbb{Z}/5\mathbb{Z})[X]$, the polynomial $X^2 - 1$ is squarefree of degree $2$ and
hence not powerful. -/
theorem not_isPowerful_X_sq_sub_one_zmod_five : ¬ IsPowerful ((X : (ZMod 5)[X]) ^ 2 - 1) := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (_root_.Nat.Prime 5) := ⟨by decide⟩
  exact not_isPowerful_X_sq_sub_one h2

/-- In $\mathbb{Q}[X]$, the polynomial $X^2$ is powerful. -/
theorem isPowerful_X_sq_rat : IsPowerful ((X : ℚ[X]) ^ 2) :=
  isPowerful_pow_of_ne_zero X_ne_zero le_rfl

/-- In $\mathbb{Q}[X]$, the polynomial $X^2 - 1$ is squarefree of degree $2$ and hence not
powerful. -/
theorem not_isPowerful_X_sq_sub_one_rat : ¬ IsPowerful ((X : ℚ[X]) ^ 2 - 1) :=
  not_isPowerful_X_sq_sub_one (by norm_num)

/-- In $\mathbb{Q}[X]$, the polynomial $X^2 (X + 1)^3$ is powerful. -/
theorem isPowerful_X_sq_mul_X_add_one_cube_rat :
    IsPowerful ((X : ℚ[X]) ^ 2 * (X + 1) ^ 3) := by
  have hA : _root_.Squarefree (X : ℚ[X]) := irreducible_X.squarefree
  have hB : _root_.Squarefree (X + 1 : ℚ[X]) := by
    simpa [sub_eq_add_neg] using (irreducible_X_sub_C (-1 : ℚ)).squarefree
  have hrel : IsRelPrime (X : ℚ[X]) (X + 1) := by
    simpa [sub_eq_add_neg] using
      (isCoprime_X_sub_C_of_isUnit_sub (by norm_num : _root_.IsUnit ((0 : ℚ) - (-1)))).isRelPrime
  have hdegA : 0 < (X : ℚ[X]).natDegree := by simp
  have hdegB : 0 < (X + 1 : ℚ[X]).natDegree := by simp
  rw [isPowerful_pow_mul_iff hA hB hrel hdegA hdegB]
  decide

/-- In $\mathbb{Q}[X]$, the polynomial $X^2 (X + 1)^3$ is not a perfect power. -/
theorem not_isPerfectPower_X_sq_mul_X_add_one_cube_rat :
    ¬ IsPerfectPower ((X : ℚ[X]) ^ 2 * (X + 1) ^ 3) := by
  rintro ⟨j, hj, hp⟩
  have hA : _root_.Squarefree (X : ℚ[X]) := irreducible_X.squarefree
  have hB : _root_.Squarefree (X + 1 : ℚ[X]) := by
    simpa [sub_eq_add_neg] using (irreducible_X_sub_C (-1 : ℚ)).squarefree
  have hrel : IsRelPrime (X : ℚ[X]) (X + 1) := by
    simpa [sub_eq_add_neg] using
      (isCoprime_X_sub_C_of_isUnit_sub (by norm_num : _root_.IsUnit ((0 : ℚ) - (-1)))).isRelPrime
  have hA0 : (X : ℚ[X]) ≠ 0 := X_ne_zero
  have hB0 : (X + 1 : ℚ[X]) ≠ 0 := X_add_C_ne_zero 1
  have hj2 : j ∣ 2 := dvd_of_isPower_pow_mul hA hrel hA0 hB0 (by simp) hp
  have hp' : IsPower j ((X + 1 : ℚ[X]) ^ 3 * X ^ 2) := by
    simpa [mul_comm] using hp
  have hj3 : j ∣ 3 :=
    dvd_of_isPower_pow_mul hB hrel.symm hB0 hA0 (by simp) hp'
  have hj1 : j = 1 := _root_.Nat.eq_one_of_dvd_one (by simpa using _root_.Nat.dvd_gcd hj2 hj3)
  omega

/-- Over $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$, $X^2 - 1 = (X - 1)^2$ is powerful, witnessing
that $\mathrm{char}(K) \neq 2$ is necessary for `X ^ 2 - 1` to fail to be powerful. -/
theorem isPowerful_X_sq_sub_one_zmod_two : IsPowerful ((X : (ZMod 2)[X]) ^ 2 - 1) := by
  have hz : (2 : ZMod 2) = 0 := by decide
  have : Fact (_root_.Nat.Prime 2) := ⟨_root_.Nat.prime_two⟩
  have hfac : (X : (ZMod 2)[X]) ^ 2 - 1 = (X - 1) ^ 2 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [show (2 : (ZMod 2)[X]) = C (2 : ZMod 2) from rfl, hz, map_zero]
    calc (X : (ZMod 2)[X]) ^ 2 - 1
        = (X - 1) ^ 2 + 2 * X - 2 := by ring
      _ = (X - 1) ^ 2 := by rw [h2]; ring
  rw [hfac]
  exact isPowerful_pow_of_ne_zero (X_sub_C_ne_zero 1) le_rfl

end Polynomial

end PaperLib
