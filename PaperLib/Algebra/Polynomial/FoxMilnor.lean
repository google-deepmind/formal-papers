module

public import Mathlib.Algebra.Polynomial.Laurent

import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Laurent Polynomial Unit Equivalence and Fox--Milnor Reciprocity

This module develops Laurent polynomial unit equivalence `p ≐ q` up to signed powers `±T ^ k` in
`ℤ[T;T⁻¹]` (bridging directly to `LaurentPolynomial.isUnit_iff_exists_eq_T_or_neg_T` from
`TauCeti.Algebra.Polynomial.Laurent.Units` via `LaurentPolynomial.laurentUnitEquiv_iff_associated`),
polynomial reversal bridges between `R[X]` / `ℤ[X]` and `R[T;T⁻¹]` / `ℤ[T;T⁻¹]`, the polynomial and
Laurent Fox--Milnor reciprocal factorization conditions, and the two-out-of-three multiplicative
cancellation theorem via irreducible induction over unique factorization domains.

## Main declarations

* `LaurentPolynomial.LaurentUnitEquiv`, `LaurentPolynomial.laurentUnitEquiv_iff`,
  `LaurentPolynomial.laurentUnitEquiv_iff_associated`, `LaurentPolynomial.LaurentUnitEquiv.refl`,
  `LaurentPolynomial.LaurentUnitEquiv.symm`, `LaurentPolynomial.LaurentUnitEquiv.trans`,
  `LaurentPolynomial.LaurentUnitEquiv.equivalence`, `LaurentPolynomial.LaurentUnitEquiv.mul`,
  `LaurentPolynomial.LaurentUnitEquiv.invert`: unit equivalence `p ≐ q` up to `±T ^ k` in
  `ℤ[T;T⁻¹]`, equivalence with `Associated` in `ℤ[T;T⁻¹]`, and congruence and inversion properties.
* `Polynomial.eval_neg_one_reverse`, `Polynomial.toLaurent_eq_invert_reverse_mul_T`,
  `Polynomial.toLaurent_reverse_mul_self`, `LaurentPolynomial.laurentUnitEquiv_toLaurent_iff`,
  `LaurentPolynomial.laurentUnitEquiv_toLaurent_iff_associated_reverse`,
  `LaurentPolynomial.exists_toLaurent_natTrailingDegree_eq_zero`: polynomial reversal bridges
  between `R[X]` / `ℤ[X]` and `R[T;T⁻¹]` / `ℤ[T;T⁻¹]`.
* `Polynomial.IsFoxMilnorPoly`, `LaurentPolynomial.IsFoxMilnorLaurent`,
  `LaurentPolynomial.isFoxMilnorLaurent_toLaurent_iff`,
  `LaurentPolynomial.isFoxMilnorLaurent_toLaurent_iff_of_natTrailingDegree_eq_zero`,
  `Polynomial.isFoxMilnorPoly_two_mul_X_add_one_mul_X_add_two`,
  `Polynomial.not_isFoxMilnorPoly_X_sq_sub_X_add_one`,
  `LaurentPolynomial.isFoxMilnorLaurent_toLaurent_two_mul_X_add_one_mul_X_add_two`,
  `LaurentPolynomial.not_isFoxMilnorLaurent_toLaurent_X_sq_sub_X_add_one`: polynomial and Laurent
  Fox--Milnor reciprocal factorization conditions `Δ(t) ≐ f(t) f(t⁻¹)` and nontrivial positive and
  negative witnesses.
* `Polynomial.exists_associated_mul_reverse_of_associated`,
  `Polynomial.IsFoxMilnorPoly.of_mul_left`,
  `Polynomial.IsFoxMilnorPoly.of_mul_right`, `LaurentPolynomial.IsFoxMilnorLaurent.of_mul_left`,
  `LaurentPolynomial.IsFoxMilnorLaurent.of_mul_right`,
  `LaurentPolynomial.isFoxMilnorLaurent_iff_of_mul`,
  `LaurentPolynomial.isFoxMilnorLaurent_iff_of_laurentUnitEquiv_mul`: UFD irreducible-induction
  cancellation and two-out-of-three Fox--Milnor transfer.
-/

@[expose] public section

namespace LaurentPolynomial

/-- Two integer Laurent polynomials `p, q : ℤ[T;T⁻¹]` are unit-equivalent (`p ≐ q`) if
`p = C ε * T k * q` for some sign `ε ∈ {1, -1}` and integer exponent `k : ℤ`. -/
def LaurentUnitEquiv (p q : ℤ[T;T⁻¹]) : Prop :=
  ∃ (ε : ℤ) (k : ℤ), (ε = 1 ∨ ε = -1) ∧ p = C ε * T k * q

/-- Definitional characterization of Laurent unit equivalence `p ≐ q` in `ℤ[T;T⁻¹]`. -/
@[simp, grind =]
theorem laurentUnitEquiv_iff {p q : ℤ[T;T⁻¹]} :
    LaurentUnitEquiv p q ↔
      ∃ (ε : ℤ) (k : ℤ), (ε = 1 ∨ ε = -1) ∧ p = C ε * T k * q :=
  Iff.rfl

/-- Bridge to `TauCeti.Algebra.Polynomial.Laurent.Units`
(`LaurentPolynomial.isUnit_iff_exists_eq_T_or_neg_T`): two integer Laurent polynomials satisfy
`LaurentUnitEquiv p q` if and only if they are `Associated` in `ℤ[T;T⁻¹]`. -/
theorem laurentUnitEquiv_iff_associated {p q : ℤ[T;T⁻¹]} :
    LaurentUnitEquiv p q ↔ Associated p q := by
  constructor
  · rintro ⟨ε, k, hε, rfl⟩
    have hu : IsUnit (C ε * T k : ℤ[T;T⁻¹]) := by
      rw [isUnit_iff_exists_eq_T_or_neg_T]
      rcases hε with rfl | rfl
      · exact ⟨k, .inl (by simp)⟩
      · exact ⟨k, .inr (by simp)⟩
    exact associated_unit_mul_left q _ hu
  · rintro ⟨u, hu⟩
    obtain ⟨k, hk | hk⟩ := isUnit_iff_exists_eq_T_or_neg_T.mp (u⁻¹).isUnit
    · refine ⟨1, k, .inl rfl, ?_⟩
      have h1 : q * (↑u⁻¹ : ℤ[T;T⁻¹]) = p := by rw [← hu]; simp
      calc p = (↑u⁻¹ : ℤ[T;T⁻¹]) * q := by rw [← h1, mul_comm]
        _ = C 1 * T k * q := by simp [hk]
    · refine ⟨-1, k, .inr rfl, ?_⟩
      have h1 : q * (↑u⁻¹ : ℤ[T;T⁻¹]) = p := by rw [← hu]; simp
      calc p = (↑u⁻¹ : ℤ[T;T⁻¹]) * q := by rw [← h1, mul_comm]
        _ = C (-1) * T k * q := by simp [hk]

/-- Positive witness: `T 1 ≐ 1` in `ℤ[T;T⁻¹]`. -/
theorem laurentUnitEquiv_T_one : LaurentUnitEquiv (T 1) 1 :=
  ⟨1, 1, Or.inl rfl, by simp⟩

/-- Non-tautology witness: `0` and `1` are not unit-equivalent in `ℤ[T;T⁻¹]`. -/
theorem not_laurentUnitEquiv_zero_one : ¬ LaurentUnitEquiv 0 1 := fun h ↦
  one_ne_zero (associated_zero_iff.mp
    (laurentUnitEquiv_iff_associated.mp h).symm)

/-- Reflexivity of Laurent unit equivalence `≐`. -/
@[refl]
theorem LaurentUnitEquiv.refl (p : ℤ[T;T⁻¹]) : LaurentUnitEquiv p p :=
  ⟨1, 0, Or.inl rfl, by simp⟩

/-- Implicit-argument reflexivity of Laurent unit equivalence `≐`. -/
theorem LaurentUnitEquiv.rfl {p : ℤ[T;T⁻¹]} : LaurentUnitEquiv p p :=
  LaurentUnitEquiv.refl p

/-- Symmetry of Laurent unit equivalence `≐`. -/
@[symm]
theorem LaurentUnitEquiv.symm {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    LaurentUnitEquiv q p :=
  laurentUnitEquiv_iff_associated.mpr (laurentUnitEquiv_iff_associated.mp h).symm

private lemma isSign_mul {ε₁ ε₂ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ε₁ * ε₂ = 1 ∨ ε₁ * ε₂ = -1 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

/-- Transitivity of Laurent unit equivalence `≐`. -/
@[trans]
theorem LaurentUnitEquiv.trans {p q r : ℤ[T;T⁻¹]}
    (hpq : LaurentUnitEquiv p q) (hqr : LaurentUnitEquiv q r) :
    LaurentUnitEquiv p r :=
  laurentUnitEquiv_iff_associated.mpr
    ((laurentUnitEquiv_iff_associated.mp hpq).trans (laurentUnitEquiv_iff_associated.mp hqr))

/-- Laurent unit equivalence `≐` is an equivalence relation on `ℤ[T;T⁻¹]`. -/
theorem LaurentUnitEquiv.equivalence : Equivalence LaurentUnitEquiv :=
  ⟨LaurentUnitEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Multiplicative compatibility of Laurent unit equivalence `≐`. -/
theorem LaurentUnitEquiv.mul {p₁ p₂ q₁ q₂ : ℤ[T;T⁻¹]}
    (hp : LaurentUnitEquiv p₁ q₁) (hq : LaurentUnitEquiv p₂ q₂) :
    LaurentUnitEquiv (p₁ * p₂) (q₁ * q₂) := by
  rcases hp with ⟨ε₁, k₁, hε₁, rfl⟩
  rcases hq with ⟨ε₂, k₂, hε₂, rfl⟩
  exact ⟨ε₁ * ε₂, k₁ + k₂, isSign_mul hε₁ hε₂, by rw [map_mul, T_add]; ring⟩

/-- Compatibility of Laurent unit equivalence `≐` with the inversion involution `T ↦ T⁻¹`. -/
theorem LaurentUnitEquiv.invert {p q : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv p q) :
    LaurentUnitEquiv (LaurentPolynomial.invert p) (LaurentPolynomial.invert q) := by
  rcases h with ⟨ε, k, hε, rfl⟩
  refine ⟨ε, -k, hε, ?_⟩
  simp [map_mul, invert_T]

/-- Laurent unit equivalence is preserved and reflected by the inversion involution `T ↦ T⁻¹`. -/
theorem LaurentUnitEquiv.invert_iff {p q : ℤ[T;T⁻¹]} :
    LaurentUnitEquiv (LaurentPolynomial.invert p) (LaurentPolynomial.invert q) ↔
      LaurentUnitEquiv p q :=
  ⟨fun h ↦ by
    have h' := h.invert
    rwa [involutive_invert, involutive_invert] at h',
   LaurentUnitEquiv.invert⟩

end LaurentPolynomial

namespace Polynomial

open LaurentPolynomial

/-- For any polynomial `g : R[X]` over a commutative semiring `R`, its Laurent image satisfies
`g.toLaurent = invert g.reverse.toLaurent * T g.natDegree`. -/
theorem toLaurent_eq_invert_reverse_mul_T {R : Type*} [CommSemiring R] (g : R[X]) :
    g.toLaurent = LaurentPolynomial.invert g.reverse.toLaurent * T g.natDegree := by
  rw [toLaurent_reverse, map_mul, involutive_invert, invert_T, mul_T_assoc, neg_add_cancel,
    T_zero, mul_one]

/-- For any polynomial `g : R[X]` over a commutative semiring `R`,
`(g.reverse * g).toLaurent * T (-g.natDegree) =
  g.reverse.toLaurent * invert g.reverse.toLaurent`. -/
theorem toLaurent_reverse_mul_self {R : Type*} [CommSemiring R] (g : R[X]) :
    (g.reverse * g).toLaurent * T (-g.natDegree) =
      g.reverse.toLaurent * LaurentPolynomial.invert g.reverse.toLaurent := by
  rw [map_mul, toLaurent_eq_invert_reverse_mul_T g, mul_assoc, mul_T_assoc, add_neg_cancel,
    T_zero, mul_one]

/-- If a polynomial `p : R[X]` over a semiring `R` has zero trailing degree, reversing it twice
recovers `p`. -/
theorem reverse_reverse_of_natTrailingDegree_eq_zero {R : Type*} [Semiring R] {p : R[X]}
    (hp : p.natTrailingDegree = 0) : p.reverse.reverse = p := by
  rw [reverse, reverse_natDegree, hp, Nat.sub_zero, reverse, reflect_reflect]

/-- Any divisor of a nonzero polynomial with zero trailing degree over a semiring also has zero
trailing degree. -/
theorem natTrailingDegree_eq_zero_of_dvd {R : Type*} [Semiring R] {p q : R[X]}
    (hq : q.natTrailingDegree = 0) (hq0 : q ≠ 0) (hdvd : p ∣ q) : p.natTrailingDegree = 0 := by
  obtain ⟨r, rfl⟩ := hdvd
  have h0 : (p * r).coeff 0 ≠ 0 := (natTrailingDegree_eq_zero.mp hq).resolve_left hq0
  rw [mul_coeff_zero] at h0
  exact natTrailingDegree_eq_zero.mpr (Or.inr (left_ne_zero_of_mul h0))

/-- Associated polynomials over an integral domain have associated reversals. -/
theorem associated_reverse_of_associated {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]}
    (h : Associated p q) : Associated p.reverse q.reverse := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, hu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu, mul_comm, reverse_mul_of_domain, reverse_C, mul_comm]
  exact associated_mul_unit_right _ _ (Polynomial.isUnit_C.mpr hc)

/-- A polynomial `Δ : R[X]` over a semiring `R` satisfies the polynomial Fox--Milnor condition if
it is associated in `R[X]` to `f * f.reverse` for some `f : R[X]` with `f.natTrailingDegree = 0`. -/
def IsFoxMilnorPoly {R : Type*} [Semiring R] (Δ : R[X]) : Prop :=
  ∃ f : R[X], f.natTrailingDegree = 0 ∧ Associated Δ (f * f.reverse)

/-- Definitional characterization of `Polynomial.IsFoxMilnorPoly` over a semiring `R`. -/
@[simp, grind =]
theorem isFoxMilnorPoly_iff {R : Type*} [Semiring R] {Δ : R[X]} :
    Δ.IsFoxMilnorPoly ↔ ∃ f : R[X], f.natTrailingDegree = 0 ∧ Associated Δ (f * f.reverse) :=
  Iff.rfl

/-- Positive witness: the constant polynomial `1 : ℤ[X]` satisfies `IsFoxMilnorPoly`. -/
theorem isFoxMilnorPoly_one : IsFoxMilnorPoly (1 : ℤ[X]) :=
  ⟨1, by simp, by rw [one_mul, ← C_1, reverse_C]⟩

/-- Over any commutative ring `R`, evaluating the reversal `g.reverse` of `g : R[X]` at `-1`
satisfies `g.reverse.eval (-1) = (-1) ^ g.natDegree * g.eval (-1)`. -/
@[simp]
theorem eval_neg_one_reverse {R : Type*} [CommRing R] (g : R[X]) :
    g.reverse.eval (-1) = (-1 : R) ^ g.natDegree * g.eval (-1) := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt (reverse_natDegree_le g) (Nat.lt_succ_self g.natDegree)),
    ← Finset.sum_range_reflect, eval_eq_sum_range' (Nat.lt_succ_self g.natDegree), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : g.natDegree + 1 - 1 - i = g.natDegree - i := rfl
  rw [hsub, coeff_reverse, revAt_le (Nat.sub_le g.natDegree i), Nat.sub_sub_self hi_le]
  have hsign : (-1 : R) ^ (g.natDegree - i) = (-1 : R) ^ g.natDegree * (-1 : R) ^ i := by
    have h1 : (-1 : R) ^ i * (-1 : R) ^ i = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : R) ^ (g.natDegree - i)
        = (-1 : R) ^ (g.natDegree - i) * ((-1 : R) ^ i * (-1 : R) ^ i) := by rw [h1, mul_one]
      _ = ((-1 : R) ^ (g.natDegree - i) * (-1 : R) ^ i) * (-1 : R) ^ i := by ring
      _ = (-1 : R) ^ g.natDegree * (-1 : R) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [hsign]
  ring

/-- Non-unit degree-`2` positive witness: `(2 * X + 1) * (X + 2) : ℤ[X]` satisfies
`IsFoxMilnorPoly`. -/
theorem isFoxMilnorPoly_two_mul_X_add_one_mul_X_add_two :
    IsFoxMilnorPoly ((2 * X + 1) * (X + 2) : ℤ[X]) := by
  refine ⟨2 * X + 1, natTrailingDegree_eq_zero.mpr (.inr (by simp)), ?_⟩
  have hrev : (2 * X + 1 : ℤ[X]).reverse = X + 2 := by
    have hd : (2 * X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    ext n
    rcases n with _ | _ | n
    · simp [coeff_reverse, hd, coeff_one]
    · simp [coeff_reverse, hd]
    · rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (by compute_degree!)]
  rw [hrev]

/-- The Fox--Milnor polynomial `(2 * X + 1) * (X + 2) : ℤ[X]` has degree `2`. -/
theorem natDegree_two_mul_X_add_one_mul_X_add_two :
    ((2 * X + 1) * (X + 2) : ℤ[X]).natDegree = 2 := by
  compute_degree!

/-- The degree-`2` Fox--Milnor polynomial `(2 * X + 1) * (X + 2) : ℤ[X]` is not a unit. -/
theorem not_isUnit_two_mul_X_add_one_mul_X_add_two :
    ¬ IsUnit ((2 * X + 1) * (X + 2) : ℤ[X]) := by
  intro hu
  have hd := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_two_mul_X_add_one_mul_X_add_two] at hd
  omega

/-- Non-tautology witness: the trefoil polynomial `X ^ 2 - X + 1 : ℤ[X]` does not satisfy
`IsFoxMilnorPoly`. -/
theorem not_isFoxMilnorPoly_X_sq_sub_X_add_one :
    ¬ IsFoxMilnorPoly (X ^ 2 - X + 1 : ℤ[X]) := by
  rintro ⟨f, _, u, hu⟩
  obtain ⟨c, hc, huc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hev := congr_arg (eval (-1)) hu
  simp only [← huc, eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, eval_one,
    eval_neg_one_reverse] at hev
  have hc_pm : c = 1 ∨ c = -1 := Int.isUnit_iff.mp hc
  have hsign : (-1 : ℤ) ^ f.natDegree = 1 ∨ (-1 : ℤ) ^ f.natDegree = -1 := neg_one_pow_eq_or ℤ _
  generalize f.eval (-1) = m at hev
  have hm : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  rcases hc_pm with rfl | rfl <;> rcases hsign with hs | hs <;> rw [hs] at hev <;>
    rcases hm with h | rfl | rfl | rfl | h <;> nlinarith

/-- If `Δ₁` and `Δ₂` are associated polynomials over a semiring and `Δ₁` satisfies
`IsFoxMilnorPoly`, then `Δ₂` also satisfies `IsFoxMilnorPoly`. -/
theorem IsFoxMilnorPoly.of_associated {R : Type*} [Semiring R] {Δ₁ Δ₂ : R[X]}
    (h : Associated Δ₁ Δ₂) (h₁ : Δ₁.IsFoxMilnorPoly) :
    Δ₂.IsFoxMilnorPoly := by
  rcases h₁ with ⟨f, hf, hAssoc⟩
  exact ⟨f, hf, h.symm.trans hAssoc⟩

/-- Over an integral domain, `IsFoxMilnorPoly` is closed under multiplication. -/
theorem IsFoxMilnorPoly.mul {R : Type*} [CommRing R] [IsDomain R] {Δ₁ Δ₂ : R[X]}
    (h₁ : Δ₁.IsFoxMilnorPoly) (h₂ : Δ₂.IsFoxMilnorPoly) :
    (Δ₁ * Δ₂).IsFoxMilnorPoly := by
  rcases h₁ with ⟨f₁, hf₁, hA₁⟩
  rcases h₂ with ⟨f₂, hf₂, hA₂⟩
  refine ⟨f₁ * f₂, ?_, ?_⟩
  · rcases eq_or_ne f₁ 0 with rfl | h10; · simp
    rcases eq_or_ne f₂ 0 with rfl | h20; · simp
    simp [natTrailingDegree_mul h10 h20, hf₁, hf₂]
  · have hmul := hA₁.mul_mul hA₂
    have heq : f₁ * f₁.reverse * (f₂ * f₂.reverse) = (f₁ * f₂) * (f₁ * f₂).reverse := by
      rw [reverse_mul_of_domain]
      ring
    rwa [heq] at hmul

/-- Over an integral domain, `IsFoxMilnorPoly` is preserved by `Polynomial.reverse`. -/
theorem IsFoxMilnorPoly.reverse {R : Type*} [CommRing R] [IsDomain R] {Δ : R[X]}
    (h : Δ.IsFoxMilnorPoly) : Δ.reverse.IsFoxMilnorPoly := by
  rcases h with ⟨f, hf_trail, hAssoc⟩
  refine ⟨f, hf_trail, ?_⟩
  have h1 := associated_reverse_of_associated hAssoc
  rwa [reverse_mul_of_domain, reverse_reverse_of_natTrailingDegree_eq_zero hf_trail,
    mul_comm] at h1

/-- Cancels a nonzero reciprocal factor `p * p.reverse` from an associatedness relation
`(p * a) * (p * a).reverse * B ~ (p * p.reverse) * (E * E.reverse)` over an integral domain. -/
theorem associated_mul_reverse_cancel_left {R : Type*} [CommRing R] [IsDomain R]
    {p a B E : R[X]} (hp0 : p ≠ 0)
    (hAssoc : Associated (p * a * (p * a).reverse * B) (p * p.reverse * (E * E.reverse))) :
    Associated (a * a.reverse * B) (E * E.reverse) := by
  have hpp : p * p.reverse ≠ 0 := mul_ne_zero hp0 (mt reverse_eq_zero.mp hp0)
  refine Associated.of_mul_left ?_ Associated.rfl hpp
  have hL : p * p.reverse * (a * a.reverse * B) = p * a * (p * a).reverse * B := by
    rw [reverse_mul_of_domain]; ring
  rw [hL]
  exact hAssoc

/-- Over a unique factorization domain `R`, if `A, B, C : R[X]` satisfy `A ≠ 0`,
`A.natTrailingDegree = 0`, `C.natTrailingDegree = 0`, and `A * A.reverse * B ~ C * C.reverse`,
then `B ~ D * D.reverse` for some `D : R[X]` with `D.natTrailingDegree = 0`. -/
theorem exists_associated_mul_reverse_of_associated {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (A : R[X]) {B C : R[X]} (hA0 : A ≠ 0)
    (hA_trail : A.natTrailingDegree = 0) (hC_trail : C.natTrailingDegree = 0)
    (hAssoc : Associated (A * A.reverse * B) (C * C.reverse)) :
    ∃ D : R[X], D.natTrailingDegree = 0 ∧ Associated B (D * D.reverse) := by
  induction A using WfDvdMonoid.induction_on_irreducible generalizing B C with
  | zero => exact absurd rfl hA0
  | unit u hu =>
    refine ⟨C, hC_trail, ?_⟩
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    have hu' : IsUnit (Polynomial.C c * (Polynomial.C c).reverse) := by
      rw [reverse_C]; exact hu.mul (Polynomial.isUnit_C.mpr hc)
    exact (associated_unit_mul_left B _ hu').symm.trans hAssoc
  | mul a p ha hp ih =>
    by_cases hC0 : C = 0
    · refine ⟨0, by simp, ?_⟩
      rw [hC0, zero_mul, associated_zero_iff, mul_eq_zero, mul_eq_zero] at hAssoc
      have hprev0 : (p * a).reverse ≠ 0 := mt reverse_eq_zero.mp hA0
      have hB0 : B = 0 := hAssoc.resolve_left (not_or.mpr ⟨hA0, hprev0⟩)
      simp [hB0]
    have hp0 : p ≠ 0 := hp.ne_zero
    have ha_trail : a.natTrailingDegree = 0 :=
      natTrailingDegree_eq_zero_of_dvd hA_trail hA0 ⟨p, mul_comm p a⟩
    have hvd : p ∣ C * C.reverse := dvd_trans ⟨a * (p * a).reverse * B, by ring⟩ hAssoc.dvd
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    rcases hprime.dvd_or_dvd hvd with ⟨D, rfl⟩ | ⟨D, hD⟩
    · have hD_trail : D.natTrailingDegree = 0 :=
        natTrailingDegree_eq_zero_of_dvd hC_trail hC0 ⟨p, mul_comm p D⟩
      have hR : p * D * (p * D).reverse = p * p.reverse * (D * D.reverse) := by
        rw [reverse_mul_of_domain]; ring
      exact ih ha ha_trail hD_trail
        (associated_mul_reverse_cancel_left hp0 (hR ▸ hAssoc))
    · have hD_rev : C = p.reverse * D.reverse := by
        have h1 := congr_arg reverse hD
        rwa [reverse_reverse_of_natTrailingDegree_eq_zero hC_trail, reverse_mul_of_domain] at h1
      have hD_trail : D.natTrailingDegree = 0 :=
        natTrailingDegree_eq_zero_of_dvd (natTrailingDegree_reverse C)
          (mt reverse_eq_zero.mp hC0) ⟨p, by rw [hD, mul_comm]⟩
      have hR : C * C.reverse = p * p.reverse * (D.reverse * D.reverse.reverse) := by
        rw [hD, hD_rev, reverse_reverse_of_natTrailingDegree_eq_zero hD_trail]; ring
      exact ih ha ha_trail (natTrailingDegree_reverse D)
        (associated_mul_reverse_cancel_left hp0 (hR ▸ hAssoc))

/-- Left multiplicative cancellation for `IsFoxMilnorPoly` over a unique factorization domain. -/
theorem IsFoxMilnorPoly.of_mul_left {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {Δ₁ Δ₂ : R[X]} (h₁₀ : Δ₁ ≠ 0)
    (h₁ : Δ₁.IsFoxMilnorPoly) (hmul : (Δ₁ * Δ₂).IsFoxMilnorPoly) :
    Δ₂.IsFoxMilnorPoly := by
  rcases h₁ with ⟨A, hA_trail, hA_assoc⟩
  rcases hmul with ⟨C, hC_trail, hC_assoc⟩
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, zero_mul, associated_zero_iff] at hA_assoc; exact h₁₀ hA_assoc
  exact exists_associated_mul_reverse_of_associated A hA0 hA_trail hC_trail
    ((hA_assoc.symm.mul_right Δ₂).trans hC_assoc)

/-- Right multiplicative cancellation for `IsFoxMilnorPoly` over a unique factorization domain. -/
theorem IsFoxMilnorPoly.of_mul_right {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {Δ₁ Δ₂ : R[X]} (h₂₀ : Δ₂ ≠ 0)
    (h₂ : Δ₂.IsFoxMilnorPoly) (hmul : (Δ₁ * Δ₂).IsFoxMilnorPoly) :
    Δ₁.IsFoxMilnorPoly := by
  rw [mul_comm] at hmul
  exact h₂.of_mul_left h₂₀ hmul

end Polynomial

namespace LaurentPolynomial

open Polynomial

/-- Two integer polynomials `p, q : ℤ[X]` have unit-equivalent images in `ℤ[T;T⁻¹]` if and only if
`p.reverse = ±q.reverse`. -/
theorem laurentUnitEquiv_toLaurent_iff (p q : ℤ[X]) :
    LaurentUnitEquiv p.toLaurent q.toLaurent ↔
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ p.reverse = Polynomial.C ε * q.reverse := by
  constructor
  · rintro ⟨ε, k, hε, h⟩
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have hpq : p = Polynomial.C ε * (X ^ m * q) := by
        apply Polynomial.toLaurent_injective
        simpa [mul_assoc] using h
      refine ⟨ε, hε, ?_⟩
      rw [hpq, reverse_mul_of_domain, reverse_C, reverse_X_pow_mul]
    · have hpq : X ^ m * p = Polynomial.C ε * q := by
        apply Polynomial.toLaurent_injective
        have hT : (T m : ℤ[T;T⁻¹]) * T (-m) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
        calc (X ^ m * p).toLaurent = T m * p.toLaurent := by simp
          _ = T m * (C ε * T (-m) * q.toLaurent) := by rw [h]
          _ = C ε * (T m * T (-m)) * q.toLaurent := by ring
          _ = (Polynomial.C ε * q).toLaurent := by rw [hT, mul_one, Polynomial.toLaurent_C_mul_eq]
      refine ⟨ε, hε, ?_⟩
      have hrev := congr_arg reverse hpq
      rwa [reverse_X_pow_mul, reverse_mul_of_domain, reverse_C] at hrev
  · rintro ⟨ε, hε, hrev⟩
    refine ⟨ε, (p.natDegree : ℤ) - (q.natDegree : ℤ), hε, ?_⟩
    have h1 := toLaurent_eq_invert_reverse_mul_T p
    have h2 := toLaurent_eq_invert_reverse_mul_T q
    have hT : (T ((p.natDegree : ℤ) - (q.natDegree : ℤ)) : ℤ[T;T⁻¹]) * T q.natDegree =
        T p.natDegree := by
      rw [← T_add, sub_add_cancel]
    rw [h1, hrev, Polynomial.toLaurent_C_mul_eq, map_mul, invert_C, h2, ← hT]
    ring

/-- Two integer polynomials have unit-equivalent images in `ℤ[T;T⁻¹]` if and only if their
reversals are associated in `ℤ[X]`. -/
theorem laurentUnitEquiv_toLaurent_iff_associated_reverse (p q : ℤ[X]) :
    LaurentUnitEquiv p.toLaurent q.toLaurent ↔ Associated p.reverse q.reverse := by
  rw [laurentUnitEquiv_toLaurent_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    have hu : IsUnit (Polynomial.C ε) := Polynomial.isUnit_C.mpr (Int.isUnit_iff.mpr hε)
    rw [h]
    exact associated_unit_mul_left q.reverse (Polynomial.C ε) hu
  · intro h
    obtain ⟨u, hu_eq⟩ := h.symm
    obtain ⟨c, hc, hu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    exact ⟨c, Int.isUnit_iff.mp hc, by rw [← hu_eq, ← hu, mul_comm]⟩

/-- Every integer Laurent polynomial `Δ : ℤ[T;T⁻¹]` is unit-equivalent to `B.toLaurent` for some
`B : ℤ[X]` with `B.natTrailingDegree = 0`. -/
theorem exists_toLaurent_natTrailingDegree_eq_zero (Δ : ℤ[T;T⁻¹]) :
    ∃ B : ℤ[X], B.natTrailingDegree = 0 ∧ LaurentUnitEquiv Δ B.toLaurent := by
  obtain ⟨n, p, hp⟩ := exists_T_pow (LaurentPolynomial.invert Δ)
  refine ⟨p.reverse, natTrailingDegree_reverse p, 1, n - p.natDegree, Or.inl rfl, ?_⟩
  have hrev := toLaurent_reverse p
  have hp' : LaurentPolynomial.invert p.toLaurent = Δ * T (-n) := by
    have h1 := congr_arg LaurentPolynomial.invert hp
    rwa [map_mul, involutive_invert, invert_T] at h1
  have h0 : (-n : ℤ) + p.natDegree + (n - p.natDegree) = 0 := by ring
  rw [hrev, hp', map_one, one_mul, mul_T_assoc, T_mul, mul_T_assoc, h0, T_zero, mul_one]

/-- A Laurent polynomial `Δ : ℤ[T;T⁻¹]` satisfies the Laurent Fox--Milnor condition if
`Δ ≐ f * invert f` for some `f : ℤ[T;T⁻¹]`. -/
def IsFoxMilnorLaurent (Δ : ℤ[T;T⁻¹]) : Prop :=
  ∃ f : ℤ[T;T⁻¹], LaurentUnitEquiv Δ (f * LaurentPolynomial.invert f)

/-- Definitional characterization of `LaurentPolynomial.IsFoxMilnorLaurent` in `ℤ[T;T⁻¹]`. -/
@[simp, grind =]
theorem isFoxMilnorLaurent_iff {Δ : ℤ[T;T⁻¹]} :
    Δ.IsFoxMilnorLaurent ↔ ∃ f : ℤ[T;T⁻¹], LaurentUnitEquiv Δ (f * LaurentPolynomial.invert f) :=
  Iff.rfl

/-- Invariance of `IsFoxMilnorLaurent` under Laurent unit equivalence `≐`. -/
theorem IsFoxMilnorLaurent.congr {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h : LaurentUnitEquiv Δ₁ Δ₂) :
    Δ₁.IsFoxMilnorLaurent ↔ Δ₂.IsFoxMilnorLaurent :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f, h.symm.trans hf⟩, fun ⟨f, hf⟩ ↦ ⟨f, h.trans hf⟩⟩

/-- If `p ≐ q` in `ℤ[T;T⁻¹]` and `q` satisfies `IsFoxMilnorLaurent`, then `p` satisfies
`IsFoxMilnorLaurent`. -/
theorem IsFoxMilnorLaurent.of_laurentUnitEquiv {p q : ℤ[T;T⁻¹]}
    (hpq : LaurentUnitEquiv p q) (hq : q.IsFoxMilnorLaurent) :
    p.IsFoxMilnorLaurent :=
  (IsFoxMilnorLaurent.congr hpq).mpr hq

/-- `IsFoxMilnorLaurent` is closed under multiplication of Laurent polynomials. -/
theorem IsFoxMilnorLaurent.mul {Δ₁ Δ₂ : ℤ[T;T⁻¹]}
    (h₁ : Δ₁.IsFoxMilnorLaurent) (h₂ : Δ₂.IsFoxMilnorLaurent) :
    (Δ₁ * Δ₂).IsFoxMilnorLaurent := by
  rcases h₁ with ⟨f₁, hf₁⟩
  rcases h₂ with ⟨f₂, hf₂⟩
  refine ⟨f₁ * f₂, ?_⟩
  have hmul := hf₁.mul hf₂
  have heq : f₁ * LaurentPolynomial.invert f₁ * (f₂ * LaurentPolynomial.invert f₂) =
      (f₁ * f₂) * LaurentPolynomial.invert (f₁ * f₂) := by
    rw [map_mul]
    ring
  rwa [heq] at hmul

/-- The multiplicative identity `1 : ℤ[T;T⁻¹]` satisfies `IsFoxMilnorLaurent`. -/
theorem isFoxMilnorLaurent_one : IsFoxMilnorLaurent 1 :=
  ⟨1, 1, 0, Or.inl rfl, by simp⟩

/-- For any polynomial `f : ℤ[X]` with `f.natTrailingDegree = 0`, the Laurent image of
`f * f.reverse` is unit-equivalent to `f.toLaurent * invert f.toLaurent`. -/
theorem laurentUnitEquiv_toLaurent_mul_reverse {f : ℤ[X]} (hf : f.natTrailingDegree = 0) :
    LaurentUnitEquiv (f * f.reverse).toLaurent
      (f.toLaurent * LaurentPolynomial.invert f.toLaurent) := by
  refine ⟨1, f.reverse.natDegree, Or.inl rfl, ?_⟩
  have h3 := toLaurent_reverse_mul_self f.reverse
  rw [reverse_reverse_of_natTrailingDegree_eq_zero hf] at h3
  rw [← h3, map_one, one_mul, T_mul, mul_T_assoc, neg_add_cancel, T_zero, mul_one]

/-- The Laurent image of `p : ℤ[X]` satisfies `IsFoxMilnorLaurent` if and only if `p.reverse`
satisfies `IsFoxMilnorPoly`. -/
theorem isFoxMilnorLaurent_toLaurent_iff (p : ℤ[X]) :
    p.toLaurent.IsFoxMilnorLaurent ↔ p.reverse.IsFoxMilnorPoly := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨B, hB_trail, hFB⟩ := exists_toLaurent_natTrailingDegree_eq_zero F
    refine ⟨B, hB_trail, ?_⟩
    have h1 : LaurentUnitEquiv (F * LaurentPolynomial.invert F)
        (B.toLaurent * LaurentPolynomial.invert B.toLaurent) :=
      hFB.mul hFB.invert
    have h2 := laurentUnitEquiv_toLaurent_mul_reverse hB_trail
    have h4 : LaurentUnitEquiv p.toLaurent (B * B.reverse).toLaurent :=
      hF.trans (h1.trans h2.symm)
    rw [laurentUnitEquiv_toLaurent_iff_associated_reverse, reverse_mul_of_domain,
      reverse_reverse_of_natTrailingDegree_eq_zero hB_trail, mul_comm B.reverse B] at h4
    exact h4
  · rintro ⟨f, hf_trail, hAssoc⟩
    refine ⟨f.toLaurent, ?_⟩
    have h1 : LaurentUnitEquiv p.toLaurent (f * f.reverse).toLaurent := by
      rw [laurentUnitEquiv_toLaurent_iff_associated_reverse, reverse_mul_of_domain,
        reverse_reverse_of_natTrailingDegree_eq_zero hf_trail, mul_comm f.reverse f]
      exact hAssoc
    exact h1.trans (laurentUnitEquiv_toLaurent_mul_reverse hf_trail)

/-- For `p : ℤ[X]` with `p.natTrailingDegree = 0`, `p.toLaurent` satisfies `IsFoxMilnorLaurent`
if and only if `p` satisfies `IsFoxMilnorPoly`. -/
theorem isFoxMilnorLaurent_toLaurent_iff_of_natTrailingDegree_eq_zero {p : ℤ[X]}
    (hp : p.natTrailingDegree = 0) :
    p.toLaurent.IsFoxMilnorLaurent ↔ p.IsFoxMilnorPoly := by
  rw [isFoxMilnorLaurent_toLaurent_iff]
  exact ⟨fun h ↦ reverse_reverse_of_natTrailingDegree_eq_zero hp ▸ h.reverse,
    IsFoxMilnorPoly.reverse⟩

/-- Non-unit positive witness: the Laurent image of `(2 * X + 1) * (X + 2) : ℤ[X]` satisfies
`IsFoxMilnorLaurent`. -/
theorem isFoxMilnorLaurent_toLaurent_two_mul_X_add_one_mul_X_add_two :
    IsFoxMilnorLaurent ((2 * X + 1) * (X + 2) : ℤ[X]).toLaurent :=
  (isFoxMilnorLaurent_toLaurent_iff_of_natTrailingDegree_eq_zero
    (natTrailingDegree_eq_zero.mpr (.inr (by simp)))).mpr
    isFoxMilnorPoly_two_mul_X_add_one_mul_X_add_two

/-- Non-tautology witness: the Laurent image of `X ^ 2 - X + 1 : ℤ[X]` does not satisfy
`IsFoxMilnorLaurent`. -/
theorem not_isFoxMilnorLaurent_toLaurent_X_sq_sub_X_add_one :
    ¬ IsFoxMilnorLaurent (X ^ 2 - X + 1 : ℤ[X]).toLaurent := by
  rw [isFoxMilnorLaurent_toLaurent_iff_of_natTrailingDegree_eq_zero
    (natTrailingDegree_eq_zero.mpr (.inr (by simp)))]
  exact not_isFoxMilnorPoly_X_sq_sub_X_add_one

/-- Left multiplicative cancellation for `IsFoxMilnorLaurent`: if `Δ₁, Δ₂ : ℤ[T;T⁻¹]` with
`Δ₁ ≠ 0` satisfy `IsFoxMilnorLaurent` for `Δ₁` and `Δ₁ * Δ₂`, then `Δ₂` satisfies
`IsFoxMilnorLaurent`. -/
theorem IsFoxMilnorLaurent.of_mul_left {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁₀ : Δ₁ ≠ 0)
    (h₁ : Δ₁.IsFoxMilnorLaurent) (hmul : (Δ₁ * Δ₂).IsFoxMilnorLaurent) :
    Δ₂.IsFoxMilnorLaurent := by
  obtain ⟨B₁, hB₁_trail, hB₁_eq⟩ := exists_toLaurent_natTrailingDegree_eq_zero Δ₁
  obtain ⟨B₂, hB₂_trail, hB₂_eq⟩ := exists_toLaurent_natTrailingDegree_eq_zero Δ₂
  have hB₁₀ : B₁ ≠ 0 := by
    rintro rfl
    rcases hB₁_eq with ⟨_, _, _, hΔ₁⟩
    exact h₁₀ (by simpa using hΔ₁)
  rw [IsFoxMilnorLaurent.congr hB₁_eq,
    isFoxMilnorLaurent_toLaurent_iff_of_natTrailingDegree_eq_zero hB₁_trail] at h₁
  rw [IsFoxMilnorLaurent.congr hB₂_eq,
    isFoxMilnorLaurent_toLaurent_iff_of_natTrailingDegree_eq_zero hB₂_trail]
  have hmul_poly : (B₁ * B₂).IsFoxMilnorPoly := by
    have hrev := (isFoxMilnorLaurent_toLaurent_iff (B₁ * B₂)).mp
      ((IsFoxMilnorLaurent.congr (by simpa only [map_mul] using hB₁_eq.mul hB₂_eq)).mp hmul)
    simpa only [reverse_mul_of_domain, reverse_reverse_of_natTrailingDegree_eq_zero hB₁_trail,
      reverse_reverse_of_natTrailingDegree_eq_zero hB₂_trail] using hrev.reverse
  exact h₁.of_mul_left hB₁₀ hmul_poly

/-- Right multiplicative cancellation for `IsFoxMilnorLaurent`. -/
theorem IsFoxMilnorLaurent.of_mul_right {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₂₀ : Δ₂ ≠ 0)
    (h₂ : Δ₂.IsFoxMilnorLaurent) (hmul : (Δ₁ * Δ₂).IsFoxMilnorLaurent) :
    Δ₁.IsFoxMilnorLaurent := by
  rw [mul_comm] at hmul
  exact h₂.of_mul_left h₂₀ hmul

/-- Two-out-of-three Fox--Milnor transfer: if `Δ₁, Δ₂ : ℤ[T;T⁻¹]` are nonzero and `Δ₁ * Δ₂`
satisfies `IsFoxMilnorLaurent`, then `Δ₁` satisfies `IsFoxMilnorLaurent` if and only if `Δ₂`
does. -/
theorem isFoxMilnorLaurent_iff_of_mul {Δ₁ Δ₂ : ℤ[T;T⁻¹]} (h₁₀ : Δ₁ ≠ 0) (h₂₀ : Δ₂ ≠ 0)
    (hmul : (Δ₁ * Δ₂).IsFoxMilnorLaurent) :
    Δ₁.IsFoxMilnorLaurent ↔ Δ₂.IsFoxMilnorLaurent :=
  ⟨fun h₁ ↦ h₁.of_mul_left h₁₀ hmul, fun h₂ ↦ h₂.of_mul_right h₂₀ hmul⟩

/-- Concordance Fox--Milnor invariance criterion: if `Δ₁ * Δ₂ ≐ Δ₃` for nonzero
`Δ₁, Δ₂ : ℤ[T;T⁻¹]` and `Δ₃` satisfies `IsFoxMilnorLaurent`, then `Δ₁` satisfies
`IsFoxMilnorLaurent` if and only if `Δ₂` does. -/
theorem isFoxMilnorLaurent_iff_of_laurentUnitEquiv_mul {Δ₁ Δ₂ Δ₃ : ℤ[T;T⁻¹]}
    (h₁₀ : Δ₁ ≠ 0) (h₂₀ : Δ₂ ≠ 0) (heq : LaurentUnitEquiv (Δ₁ * Δ₂) Δ₃)
    (h₃ : Δ₃.IsFoxMilnorLaurent) :
    Δ₁.IsFoxMilnorLaurent ↔ Δ₂.IsFoxMilnorLaurent :=
  isFoxMilnorLaurent_iff_of_mul h₁₀ h₂₀ ((IsFoxMilnorLaurent.congr heq).mpr h₃)

end LaurentPolynomial
