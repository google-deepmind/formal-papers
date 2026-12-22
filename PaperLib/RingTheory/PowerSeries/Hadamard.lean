module

public import PaperLib.Algebra.LinearRecurrence.Closure
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Hadamard Product of Formal Power Series

This module defines the Hadamard (coefficientwise) product `PowerSeries.hadamard` on univariate
formal power series `R⟦X⟧`, establishes its semiring, module, and functorial identities,
computes its interaction with monomial shifts and rational generating functions, and proves
closure of C-finite sequences and rational power series under the Hadamard product.

Given `f, g : R⟦X⟧`, their Hadamard product `PowerSeries.hadamard f g` (with local infix
notation `⊙` in `scoped[PowerSeries]`) is the formal power series whose `n`-th coefficient is
`PowerSeries.coeff n f * PowerSeries.coeff n g`. When `R` is a commutative semiring,
`PowerSeries.mk 1` (`∑ n, X ^ n`) acts as the multiplicative identity for `PowerSeries.hadamard`,
turning `R⟦X⟧` into a commutative semiring under usual addition and the Hadamard product.
Building on `PaperLib.Algebra.LinearRecurrence.Closure` and
`PaperLib.Algebra.LinearRecurrence.GeneratingFunction`, we prove that if `f` and `g` satisfy
linear recurrences `E₁` and `E₂` of orders `d₁` and `d₂`, then `f.hadamard g` satisfies a linear
recurrence of order at most `d₁ * d₂`, and that rational formal power series with unit constant
denominator coefficients are closed under the Hadamard product (in particular,
`PowerSeries.IsRational` is closed under `PowerSeries.hadamard` over any commutative integral
domain or field).

## Main declarations

* `PowerSeries.hadamard`: coefficientwise Hadamard product `mk fun n ↦ coeff n f * coeff n g`.
* `PowerSeries.hadamard_def`, `PowerSeries.coeff_hadamard`,
  `PowerSeries.constantCoeff_hadamard`, `PowerSeries.hadamard_mk`: definitional unfolding and
  coefficient extraction.
* `PowerSeries.hadamard_zero`, `PowerSeries.zero_hadamard`, `PowerSeries.hadamard_add`,
  `PowerSeries.add_hadamard`, `PowerSeries.hadamard_neg`, `PowerSeries.neg_hadamard`,
  `PowerSeries.hadamard_sub`, `PowerSeries.sub_hadamard`, `PowerSeries.hadamard_assoc`,
  `PowerSeries.hadamard_comm`, `PowerSeries.hadamard_mk_one`, `PowerSeries.mk_one_hadamard`:
  semiring and ring laws for `PowerSeries.hadamard`.
* `PowerSeries.hadamard_one`, `PowerSeries.one_hadamard`, `PowerSeries.hadamard_C`,
  `PowerSeries.C_hadamard`, `PowerSeries.hadamard_monomial`, `PowerSeries.monomial_hadamard`,
  `PowerSeries.hadamard_X_pow`, `PowerSeries.X_pow_hadamard`,
  `PowerSeries.hadamard_X_pow_mul`, `PowerSeries.mul_X_pow_hadamard`,
  `PowerSeries.hadamard_smul`, `PowerSeries.smul_hadamard`, `PowerSeries.map_hadamard`,
  `PowerSeries.rescale_hadamard_rescale`: action on constants, monomials, shifts, scalar
  multiplication, ring maps, and rescaling.
* `PowerSeries.hadamard_linearRecurrence_exists`,
  `PowerSeries.isCFinite_coeff_hadamard`,
  `PowerSeries.exists_coeff_zero_eq_one_mul_hadamard_eq`,
  `PowerSeries.IsRational.hadamard_of_coeff_zero_ne_zero`,
  `PowerSeries.IsRational.hadamard`: closure of linear-recurrence solutions, C-finite sequences,
  and rational power series under the Hadamard product, alongside concrete integer witnesses
  (`PowerSeries.hadamard_geom_int`, `PowerSeries.hadamard_not_eq_mul_int`).

## References

* Helmut Prodinger, *Pell-Padovan tetranacci numbers and their Hadamard product with classical
  sequences*, arXiv:2603.03365 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace PowerSeries

section Semiring

variable {R : Type*} [Semiring R]

/-- The Hadamard (coefficientwise) product of two univariate formal power series `f, g : R⟦X⟧`,
defined by `coeff n (f.hadamard g) = coeff n f * coeff n g` for all `n : ℕ`. -/
noncomputable def hadamard (f g : R⟦X⟧) : R⟦X⟧ :=
  mk fun n ↦ coeff n f * coeff n g

@[inherit_doc]
scoped[PowerSeries] infixl:70 " ⊙ " => PowerSeries.hadamard

/-- Unfolding equation for `PowerSeries.hadamard`. -/
theorem hadamard_def (f g : R⟦X⟧) :
    f.hadamard g = mk fun n ↦ coeff n f * coeff n g :=
  rfl

/-- The `n`-th coefficient of `f.hadamard g` is `coeff n f * coeff n g`. -/
@[simp, grind =]
theorem coeff_hadamard (f g : R⟦X⟧) (n : ℕ) :
    coeff n (f.hadamard g) = coeff n f * coeff n g :=
  coeff_mk n _

/-- The constant coefficient of `f.hadamard g` is `constantCoeff f * constantCoeff g`. -/
@[simp, grind =]
theorem constantCoeff_hadamard (f g : R⟦X⟧) :
    constantCoeff (f.hadamard g) = constantCoeff f * constantCoeff g := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_hadamard]

/-- Hadamard product of two `PowerSeries.mk` series equals `PowerSeries.mk` of the pointwise
product. -/
@[simp, grind =]
theorem hadamard_mk (u v : ℕ → R) :
    (mk u).hadamard (mk v) = mk (u * v) := by
  ext n
  simp [Pi.mul_apply]

/-- Right annihilation by `0` for `PowerSeries.hadamard`. -/
@[simp]
theorem hadamard_zero (f : R⟦X⟧) : f.hadamard 0 = 0 := by
  ext n
  simp

/-- Left annihilation by `0` for `PowerSeries.hadamard`. -/
@[simp]
theorem zero_hadamard (f : R⟦X⟧) : (0 : R⟦X⟧).hadamard f = 0 := by
  ext n
  simp

/-- Right distributivity of `PowerSeries.hadamard` over addition. -/
theorem hadamard_add (f g h : R⟦X⟧) :
    f.hadamard (g + h) = f.hadamard g + f.hadamard h := by
  ext n
  simp [mul_add]

/-- Left distributivity of `PowerSeries.hadamard` over addition. -/
theorem add_hadamard (f g h : R⟦X⟧) :
    (f + g).hadamard h = f.hadamard h + g.hadamard h := by
  ext n
  simp [add_mul]

/-- Associativity of `PowerSeries.hadamard`. -/
theorem hadamard_assoc (f g h : R⟦X⟧) :
    (f.hadamard g).hadamard h = f.hadamard (g.hadamard h) := by
  ext n
  simp [mul_assoc]

/-- Right identity `PowerSeries.mk 1` (`∑ n, X ^ n`) for `PowerSeries.hadamard`. -/
@[simp]
theorem hadamard_mk_one (f : R⟦X⟧) : f.hadamard (mk 1) = f := by
  ext n
  simp

/-- Left identity `PowerSeries.mk 1` (`∑ n, X ^ n`) for `PowerSeries.hadamard`. -/
@[simp]
theorem mk_one_hadamard (f : R⟦X⟧) : (mk 1).hadamard f = f := by
  ext n
  simp

/-- Hadamard product with `1 : R⟦X⟧` on the right projects to the constant term. -/
@[simp]
theorem hadamard_one (f : R⟦X⟧) : f.hadamard 1 = C (constantCoeff f) := by
  ext (_ | n)
  · simp
  · simp

/-- Hadamard product with `1 : R⟦X⟧` on the left projects to the constant term. -/
@[simp]
theorem one_hadamard (f : R⟦X⟧) : (1 : R⟦X⟧).hadamard f = C (constantCoeff f) := by
  ext (_ | n)
  · simp
  · simp

/-- Hadamard product with `C r` on the right projects to `C (constantCoeff f * r)`. -/
@[simp]
theorem hadamard_C (f : R⟦X⟧) (r : R) :
    f.hadamard (C r) = C (constantCoeff f * r) := by
  ext (_ | n)
  · simp
  · simp

/-- Hadamard product with `C r` on the left projects to `C (r * constantCoeff f)`. -/
@[simp]
theorem C_hadamard (r : R) (f : R⟦X⟧) :
    (C r).hadamard f = C (r * constantCoeff f) := by
  ext (_ | n)
  · simp
  · simp

/-- Hadamard product with `monomial k r` on the right extracts the `k`-th term. -/
@[simp]
theorem hadamard_monomial (f : R⟦X⟧) (k : ℕ) (r : R) :
    f.hadamard (monomial k r) = monomial k (coeff k f * r) := by
  ext n
  rw [coeff_hadamard, coeff_monomial, coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Hadamard product with `monomial k r` on the left extracts the `k`-th term. -/
@[simp]
theorem monomial_hadamard (k : ℕ) (r : R) (f : R⟦X⟧) :
    (monomial k r).hadamard f = monomial k (r * coeff k f) := by
  ext n
  rw [coeff_hadamard, coeff_monomial, coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Hadamard product with `X ^ k` on the right extracts the degree-`k` monomial. -/
@[simp]
theorem hadamard_X_pow (f : R⟦X⟧) (k : ℕ) :
    f.hadamard (X ^ k) = monomial k (coeff k f) := by
  ext n
  rw [coeff_hadamard, coeff_X_pow, coeff_monomial]
  split_ifs with h
  · subst h; simp
  · simp

/-- Hadamard product with `X ^ k` on the left extracts the degree-`k` monomial. -/
@[simp]
theorem X_pow_hadamard (k : ℕ) (f : R⟦X⟧) :
    (X ^ k).hadamard f = monomial k (coeff k f) := by
  ext n
  rw [coeff_hadamard, coeff_X_pow, coeff_monomial]
  split_ifs with h
  · subst h; simp
  · simp

/-- Hadamard product with `X` on the right extracts the linear term `coeff 1 f`. -/
@[simp]
theorem hadamard_X (f : R⟦X⟧) : f.hadamard X = monomial 1 (coeff 1 f) := by
  simpa using hadamard_X_pow f 1

/-- Hadamard product with `X` on the left extracts the linear term `coeff 1 f`. -/
@[simp]
theorem X_hadamard (f : R⟦X⟧) : (X : R⟦X⟧).hadamard f = monomial 1 (coeff 1 f) := by
  simpa using X_pow_hadamard 1 f

/-- Shifting both factors by `X ^ k` factors `X ^ k` out of the Hadamard product. -/
theorem hadamard_X_pow_mul (k : ℕ) (f g : R⟦X⟧) :
    (X ^ k * f).hadamard (X ^ k * g) = X ^ k * f.hadamard g := by
  ext n
  by_cases hkn : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [add_comm k m, coeff_hadamard, coeff_X_pow_mul, coeff_X_pow_mul, coeff_X_pow_mul,
      coeff_hadamard]
  · have hlt : n < k := not_le.mp hkn
    rw [coeff_hadamard, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp [hkn]

/-- Shifting both factors on the right by `X ^ k` factors `X ^ k` out of the Hadamard product. -/
theorem mul_X_pow_hadamard (k : ℕ) (f g : R⟦X⟧) :
    (f * X ^ k).hadamard (g * X ^ k) = f.hadamard g * X ^ k := by
  simpa only [X_pow_mul] using hadamard_X_pow_mul k f g

/-- Shifting a Hadamard product by one degree: `(f.hadamard g)` split into constant term plus
`X` times the Hadamard product of the shifted coefficient sequences. -/
theorem hadamard_eq_C_add_X_mul_shift (f g : R⟦X⟧) :
    f.hadamard g =
      C (constantCoeff f * constantCoeff g) +
        X * (mk fun n ↦ coeff (n + 1) f).hadamard (mk fun n ↦ coeff (n + 1) g) := by
  ext (_ | n)
  · simp
  · simp [coeff_succ_X_mul]

/-- Coefficientwise semiring homomorphisms commute with `PowerSeries.hadamard`. -/
@[simp]
theorem map_hadamard {S : Type*} [Semiring S] (φ : R →+* S) (f g : R⟦X⟧) :
    PowerSeries.map φ (f.hadamard g) = (PowerSeries.map φ f).hadamard (PowerSeries.map φ g) := by
  ext n
  simp

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Commutativity of `PowerSeries.hadamard` over a commutative semiring `R`. -/
theorem hadamard_comm (f g : R⟦X⟧) : f.hadamard g = g.hadamard f := by
  ext n
  simp [mul_comm]

/-- Scalar multiplication on the left factors out of `PowerSeries.hadamard`. -/
@[simp]
theorem smul_hadamard (r : R) (f g : R⟦X⟧) :
    (r • f).hadamard g = r • (f.hadamard g) := by
  ext n
  simp [mul_assoc]

/-- Scalar multiplication on the right factors out of `PowerSeries.hadamard`. -/
@[simp]
theorem hadamard_smul (r : R) (f g : R⟦X⟧) :
    f.hadamard (r • g) = r • (f.hadamard g) := by
  ext n
  simp [mul_left_comm]

/-- Rescaling distributes over `PowerSeries.hadamard` as `(rescale (r₁ * r₂)) (f ⊙ g)`. -/
theorem rescale_hadamard_rescale (r₁ r₂ : R) (f g : R⟦X⟧) :
    (rescale r₁ f).hadamard (rescale r₂ g) = rescale (r₁ * r₂) (f.hadamard g) := by
  ext n
  simp only [coeff_hadamard, coeff_rescale, mul_pow]
  ring

/-- Rescaling `(f.hadamard g)` by `r` equals `(rescale r f).hadamard g`. -/
theorem rescale_hadamard_left (r : R) (f g : R⟦X⟧) :
    rescale r (f.hadamard g) = (rescale r f).hadamard g := by
  have h := (rescale_hadamard_rescale r 1 f g).symm
  simpa only [mul_one, rescale_one, RingHom.id_apply] using h

/-- Rescaling `(f.hadamard g)` by `r` equals `f.hadamard (rescale r g)`. -/
theorem rescale_hadamard_right (r : R) (f g : R⟦X⟧) :
    rescale r (f.hadamard g) = f.hadamard (rescale r g) := by
  have h := (rescale_hadamard_rescale 1 r f g).symm
  simpa only [one_mul, rescale_one, RingHom.id_apply] using h

end CommSemiring

section Ring

variable {R : Type*} [Ring R]

/-- Negation in the left factor pulls out of `PowerSeries.hadamard`. -/
@[simp]
theorem neg_hadamard (f g : R⟦X⟧) : (-f).hadamard g = -(f.hadamard g) := by
  ext n
  simp

/-- Negation in the right factor pulls out of `PowerSeries.hadamard`. -/
@[simp]
theorem hadamard_neg (f g : R⟦X⟧) : f.hadamard (-g) = -(f.hadamard g) := by
  ext n
  simp

/-- Left distributivity of `PowerSeries.hadamard` over subtraction. -/
theorem sub_hadamard (f g h : R⟦X⟧) :
    (f - g).hadamard h = f.hadamard h - g.hadamard h := by
  rw [sub_eq_add_neg, add_hadamard, neg_hadamard, ← sub_eq_add_neg]

/-- Right distributivity of `PowerSeries.hadamard` over subtraction. -/
theorem hadamard_sub (f g h : R⟦X⟧) :
    f.hadamard (g - h) = f.hadamard g - f.hadamard h := by
  rw [sub_eq_add_neg, hadamard_add, hadamard_neg, ← sub_eq_add_neg]

end Ring

section RationalClosure

variable {R : Type*} [CommRing R]

/-- If the coefficient sequences of `f, g : R⟦X⟧` solve linear recurrences `E₁` and `E₂`, then
the coefficient sequence of `f.hadamard g` solves a linear recurrence over `R` of order at most
`E₁.order * E₂.order`. -/
theorem hadamard_linearRecurrence_exists {E₁ E₂ : LinearRecurrence R} {f g : R⟦X⟧}
    (hf : E₁.IsSolution (fun n ↦ coeff n f)) (hg : E₂.IsSolution (fun n ↦ coeff n g)) :
    ∃ E : LinearRecurrence R,
      E.order ≤ E₁.order * E₂.order ∧ E.IsSolution (fun n ↦ coeff n (f.hadamard g)) := by
  have hmul := LinearRecurrence.exists_isSolution_mul hf hg
  simpa only [coeff_hadamard, Pi.mul_def] using hmul

/-- If the coefficient sequences of `f, g : R⟦X⟧` are C-finite, then the coefficient sequence of
`f.hadamard g` is C-finite. -/
theorem isCFinite_coeff_hadamard {f g : R⟦X⟧}
    (hf : LinearRecurrence.IsCFinite (fun n ↦ coeff n f))
    (hg : LinearRecurrence.IsCFinite (fun n ↦ coeff n g)) :
    LinearRecurrence.IsCFinite (fun n ↦ coeff n (f.hadamard g)) := by
  have hmul := LinearRecurrence.IsCFinite.mul hf hg
  simpa only [coeff_hadamard, Pi.mul_def] using hmul

/-- If `f, g : R⟦X⟧` satisfy polynomial denominator equations `(Q₁ : R⟦X⟧) * f = (P₁ : R⟦X⟧)` and
`(Q₂ : R⟦X⟧) * g = (P₂ : R⟦X⟧)` with unit constant terms `IsUnit (Q₁.coeff 0)` and
`IsUnit (Q₂.coeff 0)`, then `f.hadamard g` satisfies `(Q : R⟦X⟧) * (f.hadamard g) = (P : R⟦X⟧)`
for polynomials `P, Q : R[X]` with `Q.coeff 0 = 1`. -/
theorem exists_coeff_zero_eq_one_mul_hadamard_eq {P₁ Q₁ P₂ Q₂ : R[X]} {f g : R⟦X⟧}
    (hQ₁ : IsUnit (Q₁.coeff 0)) (hf : (Q₁ : R⟦X⟧) * f = (P₁ : R⟦X⟧))
    (hQ₂ : IsUnit (Q₂.coeff 0)) (hg : (Q₂ : R⟦X⟧) * g = (P₂ : R⟦X⟧)) :
    ∃ P Q : R[X], Q.coeff 0 = 1 ∧ (Q : R⟦X⟧) * f.hadamard g = (P : R⟦X⟧) := by
  have hmk_f : mk (fun n ↦ coeff n f) = f := by ext n; simp
  have hmk_g : mk (fun n ↦ coeff n g) = g := by ext n; simp
  have hmk_h : mk (fun n ↦ coeff n (f.hadamard g)) = f.hadamard g := by ext n; simp
  have hcf : LinearRecurrence.IsCFinite (fun n ↦ coeff n f) :=
    (LinearRecurrence.isCFinite_iff_exists_isUnit_coeff_zero_mul_mk_eq _).mpr
      ⟨P₁, Q₁, hQ₁, by rwa [hmk_f]⟩
  have hcg : LinearRecurrence.IsCFinite (fun n ↦ coeff n g) :=
    (LinearRecurrence.isCFinite_iff_exists_isUnit_coeff_zero_mul_mk_eq _).mpr
      ⟨P₂, Q₂, hQ₂, by rwa [hmk_g]⟩
  obtain ⟨P, Q, hQ0, hPQ⟩ :=
    (LinearRecurrence.isCFinite_iff_exists_coeff_zero_eq_one_mul_mk_eq _).mp
      (isCFinite_coeff_hadamard hcf hcg)
  exact ⟨P, Q, hQ0, by rwa [hmk_h] at hPQ⟩

/-- Over an integral domain `R`, if `f, g : R⟦X⟧` are rational (`PowerSeries.IsRational`) with
denominators having nonzero constant coefficients—or unconditionally over a field `K`—then
`f.hadamard g` is rational over `R`. -/
theorem IsRational.hadamard_of_coeff_zero_ne_zero [IsDomain R] {f g : R⟦X⟧}
    (hf : ∃ P₁ Q₁ : R[X], Q₁.coeff 0 ≠ 0 ∧ (Q₁ : R⟦X⟧) * f = (P₁ : R⟦X⟧))
    (hg : ∃ P₂ Q₂ : R[X], Q₂.coeff 0 ≠ 0 ∧ (Q₂ : R⟦X⟧) * g = (P₂ : R⟦X⟧)) :
    (f.hadamard g).IsRational := by
  rcases hf with ⟨P₁, Q₁, hQ₁, hf_eq⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, hg_eq⟩
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  have hQ₁K : IsUnit ((Q₁.map ι).coeff 0) := by
    rw [Polynomial.coeff_map]
    exact IsUnit.mk0 _ ((map_ne_zero_iff ι hι).mpr hQ₁)
  have hQ₂K : IsUnit ((Q₂.map ι).coeff 0) := by
    rw [Polynomial.coeff_map]
    exact IsUnit.mk0 _ ((map_ne_zero_iff ι hι).mpr hQ₂)
  have hfK : ((Q₁.map ι : K[X]) : K⟦X⟧) * PowerSeries.map ι f =
      ((P₁.map ι : K[X]) : K⟦X⟧) := by
    simpa only [Polynomial.polynomial_map_coe, ← map_mul] using
      congrArg (PowerSeries.map ι) hf_eq
  have hgK : ((Q₂.map ι : K[X]) : K⟦X⟧) * PowerSeries.map ι g =
      ((P₂.map ι : K[X]) : K⟦X⟧) := by
    simpa only [Polynomial.polynomial_map_coe, ← map_mul] using
      congrArg (PowerSeries.map ι) hg_eq
  obtain ⟨PK, QK, hQ0, hPQK⟩ :=
    exists_coeff_zero_eq_one_mul_hadamard_eq hQ₁K hfK hQ₂K hgK
  have hQK_ne : QK ≠ 0 := fun h ↦ by
    rw [h, Polynomial.coeff_zero] at hQ0
    exact zero_ne_one hQ0
  classical
  let s : Finset ℕ := PK.support ∪ QK.support
  choose numP denP hdenP hPK using fun i : ℕ ↦ IsFractionRing.div_surjective R (PK.coeff i)
  choose numQ denQ hdenQ hQK using fun i : ℕ ↦ IsFractionRing.div_surjective R (QK.coeff i)
  let c : R := (∏ i ∈ s, (denP i : R)) * (∏ i ∈ s, (denQ i : R))
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    · exact mem_nonZeroDivisors_iff_ne_zero.mp (hdenP i)
    · exact mem_nonZeroDivisors_iff_ne_zero.mp (hdenQ i)
  have hcle : ∀ {y : K} (a b : R), b ∈ nonZeroDivisors R →
      y = ι a / ι b → ∀ d : R, b ∣ d → ∃ z : R, ι z = ι d * y := by
    intro y a b hb hy d ⟨q, hq⟩
    refine ⟨q * a, ?_⟩
    have hb0 : ι b ≠ 0 :=
      (map_ne_zero_iff ι hι).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    rw [hy, hq, map_mul, map_mul]
    calc
      ι q * ι a = (ι b * (ι a / ι b)) * ι q := by rw [mul_div_cancel₀ _ hb0, mul_comm]
      _ = ι b * ι q * (ι a / ι b) := by ring
  have hexP (i : ℕ) : ∃ z : R, ι z = ι c * PK.coeff i := by
    by_cases hi : i ∈ s
    · refine hcle (numP i) (denP i) (hdenP i) (hPK i).symm c ?_
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j ↦ (denP j : R)) hi) _
    · refine ⟨0, ?_⟩
      have h0 : PK.coeff i = 0 := Polynomial.notMem_support_iff.mp fun hm ↦
        hi (Finset.mem_union_left _ hm)
      rw [h0, map_zero, mul_zero]
  have hexQ (i : ℕ) : ∃ z : R, ι z = ι c * QK.coeff i := by
    by_cases hi : i ∈ s
    · refine hcle (numQ i) (denQ i) (hdenQ i) (hQK i).symm c ?_
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j ↦ (denQ j : R)) hi) _
    · refine ⟨0, ?_⟩
      have h0 : QK.coeff i = 0 := Polynomial.notMem_support_iff.mp fun hm ↦
        hi (Finset.mem_union_right _ hm)
      rw [h0, map_zero, mul_zero]
  choose pCoeff hpCoeff using hexP
  choose qCoeff hqCoeff using hexQ
  let P : R[X] := ∑ i ∈ Finset.range (PK.natDegree + 1), Polynomial.monomial i (pCoeff i)
  let Q : R[X] := ∑ i ∈ Finset.range (QK.natDegree + 1), Polynomial.monomial i (qCoeff i)
  have hPmap : P.map ι = Polynomial.C (ι c) * PK := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · exact hpCoeff i
    · have h0 : PK.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hi)
      rw [h0, mul_zero, map_zero]
  have hQmap : Q.map ι = Polynomial.C (ι c) * QK := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hi
    · exact hqCoeff i
    · have h0 : QK.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hi)
      rw [h0, mul_zero, map_zero]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hmap0 : Q.map ι = 0 := by rw [h0, Polynomial.map_zero]
    rw [hQmap] at hmap0
    have hcK : Polynomial.C (ι c) ≠ 0 :=
      Polynomial.C_ne_zero.mpr ((map_ne_zero_iff ι hι).mpr hc_ne)
    exact hQK_ne (eq_zero_of_ne_zero_of_mul_left_eq_zero hcK hmap0)
  have hPQ : (Q : R⟦X⟧) * f.hadamard g = (P : R⟦X⟧) := by
    apply map_injective ι hι
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, hQmap, hPmap,
      Polynomial.coe_mul, Polynomial.coe_mul, map_hadamard, mul_assoc, hPQK]
  exact (isRational_def).mpr ⟨P, Q, hQ_ne, hPQ⟩

/-- Over a field `K`, the Hadamard product of two rational formal power series is rational. -/
theorem IsRational.hadamard {K : Type*} [Field K] {f g : K⟦X⟧}
    (hf : f.IsRational) (hg : g.IsRational) : (f.hadamard g).IsRational := by
  have extract : ∀ {h : K⟦X⟧}, h.IsRational →
      ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ (Q : K⟦X⟧) * h = (P : K⟦X⟧) := by
    intro h hh
    rcases (isRational_def.mp hh) with ⟨p, q, hq, hpq⟩
    obtain ⟨q₀, hq₀_eq, hq₀_c⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
    have hX0 : (Polynomial.X - Polynomial.C (0 : K) : K[X]) = Polynomial.X := by simp
    rw [hX0] at hq₀_eq hq₀_c
    set m : ℕ := q.rootMultiplicity 0
    have hq₀_ne : q₀.coeff 0 ≠ 0 := fun h0 ↦
      hq₀_c (Polynomial.X_dvd_iff.mpr h0)
    have hq_eq : (q : K⟦X⟧) = (X : K⟦X⟧) ^ m * (q₀ : K⟦X⟧) := by
      have h := congrArg (fun u : K[X] ↦ (u : K⟦X⟧)) hq₀_eq
      simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] using h
    have hX_dvd_p : (Polynomial.X : K[X]) ^ m ∣ p := by
      have hX_pow_ps : (X : K⟦X⟧) ^ m ∣ (p : K⟦X⟧) := by
        refine ⟨(q₀ : K⟦X⟧) * h, ?_⟩
        rw [← hpq, hq_eq, mul_assoc]
      rcases hX_pow_ps with ⟨w, hw⟩
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      have hcoeff := congrArg (coeff d) hw
      rw [Polynomial.coeff_coe, coeff_X_pow_mul'] at hcoeff
      have hnot : ¬m ≤ d := by omega
      simpa only [hnot, ↓reduceIte] using hcoeff
    rcases hX_dvd_p with ⟨p₀, hp₀⟩
    have hp_eq : (p : K⟦X⟧) = (X : K⟦X⟧) ^ m * (p₀ : K⟦X⟧) := by
      have h := congrArg (fun u : K[X] ↦ (u : K⟦X⟧)) hp₀
      simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] using h
    have hm_eq : (X : K⟦X⟧) ^ m * ((q₀ : K⟦X⟧) * h - (p₀ : K⟦X⟧)) = 0 := by
      rw [mul_sub, ← mul_assoc, ← hq_eq, hpq, hp_eq, sub_self]
    have hcancel : (q₀ : K⟦X⟧) * h = (p₀ : K⟦X⟧) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hm_eq).resolve_left (pow_ne_zero m X_ne_zero))
    exact ⟨p₀, q₀, hq₀_ne, hcancel⟩
  exact IsRational.hadamard_of_coeff_zero_ne_zero (extract hf) (extract hg)

end RationalClosure

section Witnesses

/-- Concrete positive witness over `ℤ`: the Hadamard product of `∑ n, 2 ^ n * X ^ n` and
`∑ n, 3 ^ n * X ^ n` equals `∑ n, 6 ^ n * X ^ n` and satisfies `(1 - 6 * X) * H = 1`. -/
theorem hadamard_geom_int :
    (mk fun n : ℕ ↦ (2 : ℤ) ^ n).hadamard (mk fun n : ℕ ↦ (3 : ℤ) ^ n) =
        mk (fun n : ℕ ↦ (6 : ℤ) ^ n) ∧
      ((1 - 6 * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) *
          ((mk fun n : ℕ ↦ (2 : ℤ) ^ n).hadamard (mk fun n : ℕ ↦ (3 : ℤ) ^ n)) = 1 := by
  have hmk : (mk fun n : ℕ ↦ (2 : ℤ) ^ n).hadamard (mk fun n : ℕ ↦ (3 : ℤ) ^ n) =
      mk fun n : ℕ ↦ (6 : ℤ) ^ n := by
    ext n
    simp [← mul_pow]
  refine ⟨hmk, ?_⟩
  rw [hmk]
  have hcoe : ((1 - 6 * Polynomial.X : ℤ[X]) : ℤ⟦X⟧) = 1 - 6 * (X : ℤ⟦X⟧) := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      ← Polynomial.C_ofNat (R := ℤ) 6, Polynomial.coe_C, Polynomial.coe_X]
    rfl
  rw [hcoe]
  ext (_ | n)
  · simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul]
    simp [pow_succ, mul_comm]

/-- Concrete negative witness over `ℤ`: the Hadamard product differs from the Cauchy product on
`1 + X` (`(1 + X) ⊙ (1 + X) = 1 + X`, whereas `(1 + X) * (1 + X) = 1 + 2 * X + X ^ 2`). -/
theorem hadamard_not_eq_mul_int :
    (1 + X : ℤ⟦X⟧).hadamard (1 + X) ≠ (1 + X : ℤ⟦X⟧) * (1 + X) := by
  intro h
  have h1 := congrArg (coeff 1) h
  simp [coeff_one_mul] at h1

end Witnesses

end PowerSeries
