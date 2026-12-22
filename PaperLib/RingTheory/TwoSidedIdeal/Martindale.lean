module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Martindale's Additivity Theorem for Multiplicative Bijections

This module establishes Martindale's additivity theorem (1969) for multiplicative bijections out of
associative unital rings possessing a Peirce-nondegenerate idempotent decomposition, together with
the prime-ring corollary and concrete matrix and real-algebra witnesses, building on
`PaperLib.RingTheory.TwoSidedIdeal.Prime`:

- `Ring.map_add_of_bijective_mul_of_idempotent`: every multiplicative bijection
  `φ : R → S` from a unital ring `R` onto an associative (possibly non-unital) ring `S` is
  additive whenever `R` admits an idempotent `e` satisfying the Peirce nondegeneracy conditions
  `(∀ r : R, x * r * e = 0) → x = 0` and `(∀ r : R, x * r * (1 - e) = 0) → x = 0`.
- `Ring.ringEquivOfBijectiveMulOfIdempotent`: bundled ring isomorphism `R ≃+* S` when `S` is
  unital, with definitional and `@[simp]` evaluation API.
- `Ring.map_add_of_bijective_mul_of_isPrimeRing` and
  `Ring.ringEquivOfBijectiveMulOfIsPrimeRing`: corollaries for a unital prime ring `R` containing
  a nontrivial idempotent `e` (`e ≠ 0`, `e ≠ 1`).
- Concrete positive and sharpness witnesses (`Ring.map_add_of_bijective_mul_matrix_rat`,
  `Ring.not_map_add_cube_real`, `Ring.not_map_add_cube_prod_real`) over `Matrix (Fin 2) (Fin 2) ℚ`,
  `ℝ`, and `ℝ × ℝ`.

## Main declarations

* `Ring.map_add_of_bijective_mul_of_idempotent`,
  `Ring.ringEquivOfBijectiveMulOfIdempotent`,
  `Ring.ringEquivOfBijectiveMulOfIdempotent_def`,
  `Ring.ringEquivOfBijectiveMulOfIdempotent_apply`,
  `Ring.ringEquivOfBijectiveMulOfIdempotent_symm_apply_apply`,
  `Ring.apply_ringEquivOfBijectiveMulOfIdempotent_symm_apply`.
* `Ring.map_add_of_bijective_mul_of_isPrimeRing`,
  `Ring.ringEquivOfBijectiveMulOfIsPrimeRing`,
  `Ring.ringEquivOfBijectiveMulOfIsPrimeRing_def`,
  `Ring.ringEquivOfBijectiveMulOfIsPrimeRing_apply`,
  `Ring.ringEquivOfBijectiveMulOfIsPrimeRing_symm_apply_apply`,
  `Ring.apply_ringEquivOfBijectiveMulOfIsPrimeRing_symm_apply`.
* `Ring.isPrimeRing_matrix_rat`, `Ring.map_add_of_bijective_mul_matrix_rat`,
  `Ring.isPrimeRing_real`, `Ring.not_map_add_cube_real`,
  `Ring.not_isPrimeRing_prod_real`, `Ring.not_map_add_cube_prod_real`.

## References

* Yongqi Fan, Xiaofei Qi, Jinchuan Hou, *Algebraic Maximal Numerical Range and its preservers of
  Triple Products on $C^*$-Algebras*, arXiv:2607.12623 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Ring

/-! ### 1. Peirce block additivity and Martindale's theorem -/

section Martindale

private lemma map_zero_of_surjective_mul {R S : Type*} [Ring R] [NonUnitalRing S]
    (φ : R → S) (hφ_surj : Function.Surjective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b) :
    φ 0 = 0 := by
  obtain ⟨z, hz⟩ := hφ_surj 0
  have h0 : φ (0 * z) = φ 0 * φ z := hφ_mul 0 z
  rw [zero_mul, hz, mul_zero] at h0
  exact h0

private lemma map_add_left_peirce {R S : Type*} [Ring R] [NonUnitalRing S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e₁ e₂ : R} (hadd : e₁ + e₂ = 1) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0) (a b : R) :
    φ (e₁ * a + e₂ * b) = φ (e₁ * a) + φ (e₂ * b) := by
  have h0 : φ 0 = 0 := map_zero_of_surjective_mul φ hφ_bij.2 hφ_mul
  obtain ⟨c, hc⟩ := hφ_bij.2 (φ (e₁ * a) + φ (e₂ * b))
  have hc1 : e₁ * c = e₁ * a := hφ_bij.1 <| by
    rw [hφ_mul, hc, mul_add, ← hφ_mul, ← hφ_mul, ← mul_assoc, he₁, ← mul_assoc, h₁₂,
      zero_mul, h0, add_zero]
  have hc2 : e₂ * c = e₂ * b := hφ_bij.1 <| by
    rw [hφ_mul, hc, mul_add, ← hφ_mul, ← hφ_mul, ← mul_assoc, h₂₁, zero_mul, h0,
      ← mul_assoc, he₂, zero_add]
  have hsum : e₁ * a + e₂ * b = c := by
    calc
      e₁ * a + e₂ * b = e₁ * c + e₂ * c := by rw [hc1, hc2]
      _ = (e₁ + e₂) * c := by rw [add_mul]
      _ = c := by rw [hadd, one_mul]
  rw [hsum, hc]

private lemma map_add_right_peirce {R S : Type*} [Ring R] [NonUnitalRing S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e₁ e₂ : R} (hadd : e₁ + e₂ = 1) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0) (a b : R) :
    φ (a * e₁ + b * e₂) = φ (a * e₁) + φ (b * e₂) := by
  have h0 : φ 0 = 0 := map_zero_of_surjective_mul φ hφ_bij.2 hφ_mul
  obtain ⟨c, hc⟩ := hφ_bij.2 (φ (a * e₁) + φ (b * e₂))
  have hc1 : c * e₁ = a * e₁ := hφ_bij.1 <| by
    rw [hφ_mul, hc, add_mul, ← hφ_mul, ← hφ_mul, mul_assoc, he₁, mul_assoc, h₂₁,
      mul_zero, h0, add_zero]
  have hc2 : c * e₂ = b * e₂ := hφ_bij.1 <| by
    rw [hφ_mul, hc, add_mul, ← hφ_mul, ← hφ_mul, mul_assoc, h₁₂, mul_zero, h0,
      mul_assoc, he₂, zero_add]
  have hsum : a * e₁ + b * e₂ = c := by
    calc
      a * e₁ + b * e₂ = c * e₁ + c * e₂ := by rw [hc1, hc2]
      _ = c * (e₁ + e₂) := by rw [mul_add]
      _ = c := by rw [hadd, mul_one]
  rw [hsum, hc]

private lemma map_add_off_diag {R S : Type*} [Ring R] [NonUnitalRing S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e₁ e₂ : R} (hadd : e₁ + e₂ = 1) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0) (a b : R) :
    φ (e₁ * a * e₂ + e₁ * b * e₂) = φ (e₁ * a * e₂) + φ (e₁ * b * e₂) := by
  have h0 : φ 0 = 0 := map_zero_of_surjective_mul φ hφ_bij.2 hφ_mul
  have hL : φ (e₁ + e₁ * a * e₂) = φ e₁ + φ (e₁ * a * e₂) := by
    have h := map_add_right_peirce φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁ e₁ (e₁ * a)
    simpa [he₁, mul_assoc] using h
  have hR : φ (e₂ + e₁ * b * e₂) = φ e₂ + φ (e₁ * b * e₂) := by
    have h := map_add_left_peirce φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁ (b * e₂) 1
    rw [mul_one, add_comm (e₁ * (b * e₂)) e₂, add_comm (φ (e₁ * (b * e₂))) (φ e₂)] at h
    simpa [mul_assoc] using h
  have hm1 : e₁ * (e₁ * b * e₂) = e₁ * b * e₂ := by rw [← mul_assoc, ← mul_assoc, he₁]
  have hm2 : e₁ * a * e₂ * e₂ = e₁ * a * e₂ := by rw [mul_assoc, he₂]
  have hm3 : e₁ * a * e₂ * (e₁ * b * e₂) = 0 := by
    calc
      e₁ * a * e₂ * (e₁ * b * e₂) = e₁ * a * (e₂ * e₁) * (b * e₂) := by
        simp only [mul_assoc]
      _ = 0 := by simp [h₂₁]
  have hprod : (e₁ + e₁ * a * e₂) * (e₂ + e₁ * b * e₂) = e₁ * a * e₂ + e₁ * b * e₂ := by
    calc
      (e₁ + e₁ * a * e₂) * (e₂ + e₁ * b * e₂)
          = (e₁ * e₂ + e₁ * (e₁ * b * e₂)) +
              (e₁ * a * e₂ * e₂ + e₁ * a * e₂ * (e₁ * b * e₂)) := by
        rw [add_mul, mul_add, mul_add]
      _ = (0 + e₁ * b * e₂) + (e₁ * a * e₂ + 0) := by rw [h₁₂, hm1, hm2, hm3]
      _ = e₁ * a * e₂ + e₁ * b * e₂ := by rw [zero_add, add_zero, add_comm]
  calc
    φ (e₁ * a * e₂ + e₁ * b * e₂)
        = φ ((e₁ + e₁ * a * e₂) * (e₂ + e₁ * b * e₂)) := by rw [hprod]
    _ = φ (e₁ + e₁ * a * e₂) * φ (e₂ + e₁ * b * e₂) := hφ_mul _ _
    _ = (φ e₁ + φ (e₁ * a * e₂)) * (φ e₂ + φ (e₁ * b * e₂)) := by rw [hL, hR]
    _ = (φ e₁ * φ e₂ + φ e₁ * φ (e₁ * b * e₂)) +
          (φ (e₁ * a * e₂) * φ e₂ + φ (e₁ * a * e₂) * φ (e₁ * b * e₂)) := by
      rw [add_mul, mul_add, mul_add]
    _ = (φ (e₁ * e₂) + φ (e₁ * (e₁ * b * e₂))) +
          (φ (e₁ * a * e₂ * e₂) + φ (e₁ * a * e₂ * (e₁ * b * e₂))) := by
      simp only [hφ_mul]
    _ = (φ 0 + φ (e₁ * b * e₂)) + (φ (e₁ * a * e₂) + φ 0) := by
      rw [h₁₂, hm1, hm2, hm3]
    _ = φ (e₁ * a * e₂) + φ (e₁ * b * e₂) := by
      rw [h0, zero_add, add_zero, add_comm]

private lemma map_add_diag {R S : Type*} [Ring R] [NonUnitalRing S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e₁ e₂ : R} (hadd : e₁ + e₂ = 1) (he₁ : e₁ * e₁ = e₁) (he₂ : e₂ * e₂ = e₂)
    (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0)
    (hnd : ∀ x : R, (∀ r : R, x * r * e₂ = 0) → x = 0) (a b : R) :
    φ (e₁ * a * e₁ + e₁ * b * e₁) = φ (e₁ * a * e₁) + φ (e₁ * b * e₁) := by
  obtain ⟨c, hc⟩ := hφ_bij.2 (φ (e₁ * a * e₁) + φ (e₁ * b * e₁))
  have hmul_a : e₁ * a * e₁ * e₁ = e₁ * a * e₁ := by rw [mul_assoc, he₁]
  have hmul_b : e₁ * b * e₁ * e₁ = e₁ * b * e₁ := by rw [mul_assoc, he₁]
  have hc_right : c * e₁ = c := hφ_bij.1 <| by
    rw [hφ_mul, hc, add_mul, ← hφ_mul, ← hφ_mul, hmul_a, hmul_b, ← hc]
  have he₁_left : ∀ x : R, e₁ * (e₁ * x) = e₁ * x := fun x ↦ by rw [← mul_assoc, he₁]
  have hdiff : c - (e₁ * a * e₁ + e₁ * b * e₁) = 0 := by
    refine hnd _ fun r ↦ ?_
    have hmul : c * (e₁ * r * e₂) = (e₁ * a * e₁ + e₁ * b * e₁) * (e₁ * r * e₂) := by
      apply hφ_bij.1
      have h1 : e₁ * a * e₁ * (e₁ * r * e₂) = e₁ * (a * e₁ * r) * e₂ := by
        simp only [mul_assoc, he₁_left]
      have h2 : e₁ * b * e₁ * (e₁ * r * e₂) = e₁ * (b * e₁ * r) * e₂ := by
        simp only [mul_assoc, he₁_left]
      rw [hφ_mul, hc, add_mul, ← hφ_mul, ← hφ_mul, add_mul, h1, h2]
      exact (map_add_off_diag φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁
        (a * e₁ * r) (b * e₁ * r)).symm
    have hlhs : c * (e₁ * r * e₂) = c * r * e₂ := by
      calc
        c * (e₁ * r * e₂) = (c * e₁) * r * e₂ := by simp only [mul_assoc]
        _ = c * r * e₂ := by rw [hc_right]
    have hrhs : (e₁ * a * e₁ + e₁ * b * e₁) * (e₁ * r * e₂) =
        (e₁ * a * e₁ + e₁ * b * e₁) * r * e₂ := by
      have hesum : (e₁ * a * e₁ + e₁ * b * e₁) * e₁ = e₁ * a * e₁ + e₁ * b * e₁ := by
        rw [add_mul, hmul_a, hmul_b]
      calc
        (e₁ * a * e₁ + e₁ * b * e₁) * (e₁ * r * e₂)
            = ((e₁ * a * e₁ + e₁ * b * e₁) * e₁) * r * e₂ := by simp only [mul_assoc]
        _ = (e₁ * a * e₁ + e₁ * b * e₁) * r * e₂ := by rw [hesum]
    rw [hlhs, hrhs] at hmul
    rw [sub_mul, sub_mul, hmul, sub_self]
  rw [← eq_of_sub_eq_zero hdiff, hc]

/-- **Martindale's additivity theorem**: if `φ : R → S` is a multiplicative bijection from an
associative unital ring `R` onto an associative (possibly non-unital) ring `S`, and `e : R` is an
idempotent whose Peirce corners satisfy `(∀ r : R, x * r * e = 0) → x = 0` and
`(∀ r : R, x * r * (1 - e) = 0) → x = 0`, then `φ` is additive. -/
theorem map_add_of_bijective_mul_of_idempotent {R S : Type*} [Ring R] [NonUnitalRing S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ x : R, (∀ r : R, x * r * e = 0) → x = 0)
    (h2 : ∀ x : R, (∀ r : R, x * r * (1 - e) = 0) → x = 0)
    (a b : R) :
    φ (a + b) = φ a + φ b := by
  let e₁ : R := e
  let e₂ : R := 1 - e
  have hadd : e₁ + e₂ = 1 := add_sub_cancel e 1
  have hadd' : e₂ + e₁ = 1 := sub_add_cancel 1 e
  have he₁ : e₁ * e₁ = e₁ := he.eq
  have he₂ : e₂ * e₂ = e₂ := he.one_sub.eq
  have h₁₂ : e₁ * e₂ = 0 := he.mul_one_sub_self
  have h₂₁ : e₂ * e₁ = 0 := he.one_sub_mul_self
  have hL : ∀ x y : R, φ (e₁ * x + e₂ * y) = φ (e₁ * x) + φ (e₂ * y) :=
    map_add_left_peirce φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁
  have hR : ∀ x y : R, φ (x * e₁ + y * e₂) = φ (x * e₁) + φ (y * e₂) :=
    map_add_right_peirce φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁
  have h11 : φ (e₁ * a * e₁ + e₁ * b * e₁) = φ (e₁ * a * e₁) + φ (e₁ * b * e₁) :=
    map_add_diag φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁ h2 a b
  have h12 : φ (e₁ * a * e₂ + e₁ * b * e₂) = φ (e₁ * a * e₂) + φ (e₁ * b * e₂) :=
    map_add_off_diag φ hφ_bij hφ_mul hadd he₁ he₂ h₁₂ h₂₁ a b
  have h21 : φ (e₂ * a * e₁ + e₂ * b * e₁) = φ (e₂ * a * e₁) + φ (e₂ * b * e₁) :=
    map_add_off_diag φ hφ_bij hφ_mul hadd' he₂ he₁ h₂₁ h₁₂ a b
  have h22 : φ (e₂ * a * e₂ + e₂ * b * e₂) = φ (e₂ * a * e₂) + φ (e₂ * b * e₂) :=
    map_add_diag φ hφ_bij hφ_mul hadd' he₂ he₁ h₂₁ h₁₂ h1 a b
  have hsplit : ∀ x : R, φ x =
      (φ (e₁ * x * e₁) + φ (e₁ * x * e₂)) + (φ (e₂ * x * e₁) + φ (e₂ * x * e₂)) := by
    intro x
    have hx : x = e₁ * x + e₂ * x := by rw [← add_mul, hadd, one_mul]
    have hx1 : e₁ * x = e₁ * x * e₁ + e₁ * x * e₂ := by rw [← mul_add, hadd, mul_one]
    have hx2 : e₂ * x = e₂ * x * e₁ + e₂ * x * e₂ := by rw [← mul_add, hadd, mul_one]
    conv_lhs => rw [hx]
    rw [hL]
    conv_lhs =>
      arg 1; rw [hx1, hR]
    conv_lhs =>
      arg 2; rw [hx2, hR]
  have hsum_eq :
      φ (a + b) =
        (φ (e₁ * a * e₁ + e₁ * b * e₁) + φ (e₁ * a * e₂ + e₁ * b * e₂)) +
          (φ (e₂ * a * e₁ + e₂ * b * e₁) + φ (e₂ * a * e₂ + e₂ * b * e₂)) := by
    rw [hsplit (a + b)]
    simp only [mul_add, add_mul]
  rw [hsum_eq, h11, h12, h21, h22, hsplit a, hsplit b]
  abel

/-- Bundled ring isomorphism `R ≃+* S` induced by a multiplicative bijection `φ : R → S` between
associative unital rings whenever `R` admits an idempotent `e` satisfying the Peirce nondegeneracy
hypotheses. -/
noncomputable def ringEquivOfBijectiveMulOfIdempotent {R S : Type*} [Ring R] [Ring S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ x : R, (∀ r : R, x * r * e = 0) → x = 0)
    (h2 : ∀ x : R, (∀ r : R, x * r * (1 - e) = 0) → x = 0) : R ≃+* S :=
  { Equiv.ofBijective φ hφ_bij with
    map_mul' := hφ_mul
    map_add' := map_add_of_bijective_mul_of_idempotent φ hφ_bij hφ_mul he h1 h2 }

/-- Definitional underlying equivalence of `Ring.ringEquivOfBijectiveMulOfIdempotent`. -/
theorem ringEquivOfBijectiveMulOfIdempotent_def {R S : Type*} [Ring R] [Ring S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ x : R, (∀ r : R, x * r * e = 0) → x = 0)
    (h2 : ∀ x : R, (∀ r : R, x * r * (1 - e) = 0) → x = 0) :
    (ringEquivOfBijectiveMulOfIdempotent φ hφ_bij hφ_mul he h1 h2).toEquiv =
      Equiv.ofBijective φ hφ_bij := by
  rfl

/-- Evaluating `Ring.ringEquivOfBijectiveMulOfIdempotent` at `a` yields `φ a`. -/
@[simp, grind =]
theorem ringEquivOfBijectiveMulOfIdempotent_apply {R S : Type*} [Ring R] [Ring S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ x : R, (∀ r : R, x * r * e = 0) → x = 0)
    (h2 : ∀ x : R, (∀ r : R, x * r * (1 - e) = 0) → x = 0) (a : R) :
    ringEquivOfBijectiveMulOfIdempotent φ hφ_bij hφ_mul he h1 h2 a = φ a := by
  rfl

/-- Applying the inverse of `Ring.ringEquivOfBijectiveMulOfIdempotent` to `φ a` recovers `a`. -/
@[simp]
theorem ringEquivOfBijectiveMulOfIdempotent_symm_apply_apply {R S : Type*} [Ring R] [Ring S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ x : R, (∀ r : R, x * r * e = 0) → x = 0)
    (h2 : ∀ x : R, (∀ r : R, x * r * (1 - e) = 0) → x = 0) (a : R) :
    (ringEquivOfBijectiveMulOfIdempotent φ hφ_bij hφ_mul he h1 h2).symm (φ a) = a :=
  (ringEquivOfBijectiveMulOfIdempotent φ hφ_bij hφ_mul he h1 h2).symm_apply_apply a

/-- Evaluating `φ` on `(ringEquivOfBijectiveMulOfIdempotent ...).symm b` recovers `b`. -/
theorem apply_ringEquivOfBijectiveMulOfIdempotent_symm_apply {R S : Type*} [Ring R] [Ring S]
    (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e)
    (h1 : ∀ x : R, (∀ r : R, x * r * e = 0) → x = 0)
    (h2 : ∀ x : R, (∀ r : R, x * r * (1 - e) = 0) → x = 0) (b : S) :
    φ ((ringEquivOfBijectiveMulOfIdempotent φ hφ_bij hφ_mul he h1 h2).symm b) = b :=
  (ringEquivOfBijectiveMulOfIdempotent φ hφ_bij hφ_mul he h1 h2).apply_symm_apply b

/-! ### 2. Prime-ring corollary -/

/-- **Martindale's additivity theorem for prime rings**: every multiplicative bijection `φ : R → S`
out of a unital prime ring `R` containing a nontrivial idempotent `e` (`e ≠ 0`, `e ≠ 1`) into an
associative (possibly non-unital) ring `S` is additive. -/
theorem map_add_of_bijective_mul_of_isPrimeRing {R S : Type*} [Ring R] [IsPrimeRing R]
    [NonUnitalRing S] (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) (a b : R) :
    φ (a + b) = φ a + φ b := by
  have hprime := (isPrimeRing_iff_forall_mul_mul_eq_zero (R := R)).mp inferInstance
  exact map_add_of_bijective_mul_of_idempotent φ hφ_bij hφ_mul he
    (fun x hx ↦ (hprime.2 x e hx).resolve_right he0)
    (fun x hx ↦ (hprime.2 x (1 - e) hx).resolve_right (sub_ne_zero.mpr he1.symm)) a b

/-- Bundled ring isomorphism `R ≃+* S` induced by a multiplicative bijection `φ : R → S` out of a
unital prime ring `R` containing a nontrivial idempotent `e` (`e ≠ 0`, `e ≠ 1`). -/
noncomputable def ringEquivOfBijectiveMulOfIsPrimeRing {R S : Type*} [Ring R] [IsPrimeRing R]
    [Ring S] (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) : R ≃+* S :=
  { Equiv.ofBijective φ hφ_bij with
    map_mul' := hφ_mul
    map_add' := map_add_of_bijective_mul_of_isPrimeRing φ hφ_bij hφ_mul he he0 he1 }

/-- Definitional underlying equivalence of `Ring.ringEquivOfBijectiveMulOfIsPrimeRing`. -/
theorem ringEquivOfBijectiveMulOfIsPrimeRing_def {R S : Type*} [Ring R] [IsPrimeRing R]
    [Ring S] (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    (ringEquivOfBijectiveMulOfIsPrimeRing φ hφ_bij hφ_mul he he0 he1).toEquiv =
      Equiv.ofBijective φ hφ_bij := by
  rfl

/-- Evaluating `Ring.ringEquivOfBijectiveMulOfIsPrimeRing` at `a` yields `φ a`. -/
@[simp, grind =]
theorem ringEquivOfBijectiveMulOfIsPrimeRing_apply {R S : Type*} [Ring R] [IsPrimeRing R]
    [Ring S] (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) (a : R) :
    ringEquivOfBijectiveMulOfIsPrimeRing φ hφ_bij hφ_mul he he0 he1 a = φ a := by
  rfl

/-- Applying the inverse of `Ring.ringEquivOfBijectiveMulOfIsPrimeRing` to `φ a` recovers `a`. -/
@[simp]
theorem ringEquivOfBijectiveMulOfIsPrimeRing_symm_apply_apply {R S : Type*} [Ring R]
    [IsPrimeRing R] [Ring S] (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) (a : R) :
    (ringEquivOfBijectiveMulOfIsPrimeRing φ hφ_bij hφ_mul he he0 he1).symm (φ a) = a :=
  (ringEquivOfBijectiveMulOfIsPrimeRing φ hφ_bij hφ_mul he he0 he1).symm_apply_apply a

/-- Evaluating `φ` on `(ringEquivOfBijectiveMulOfIsPrimeRing ...).symm b` recovers `b`. -/
theorem apply_ringEquivOfBijectiveMulOfIsPrimeRing_symm_apply {R S : Type*} [Ring R]
    [IsPrimeRing R] [Ring S] (φ : R → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : R, φ (a * b) = φ a * φ b)
    {e : R} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) (b : S) :
    φ ((ringEquivOfBijectiveMulOfIsPrimeRing φ hφ_bij hφ_mul he he0 he1).symm b) = b :=
  (ringEquivOfBijectiveMulOfIsPrimeRing φ hφ_bij hφ_mul he he0 he1).apply_symm_apply b

end Martindale

/-! ### 3. Positive and sharpness witnesses -/

section Witnesses

/-- The `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is a prime ring. -/
theorem isPrimeRing_matrix_rat : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) := by
  have hsimple : IsSimpleRing ℚ := DivisionRing.isSimpleRing ℚ
  exact matrix_isPrimeRing_iff.mpr inferInstance

/-- Positive witness on `Matrix (Fin 2) (Fin 2) ℚ`: using the prime-ring instance and the
nontrivial idempotent `Matrix.single 0 0 1`, every multiplicative bijection out of
`Matrix (Fin 2) (Fin 2) ℚ` is additive. -/
theorem map_add_of_bijective_mul_matrix_rat {S : Type*} [NonUnitalRing S]
    (φ : Matrix (Fin 2) (Fin 2) ℚ → S) (hφ_bij : Function.Bijective φ)
    (hφ_mul : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, φ (a * b) = φ a * φ b)
    (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    φ (a + b) = φ a + φ b := by
  have : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) := isPrimeRing_matrix_rat
  let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  have he : IsIdempotentElem e := by
    simp [e, IsIdempotentElem, Matrix.single_mul_single_same]
  have he0 : e ≠ 0 := by
    intro h0
    have h00 : e 0 0 = 0 := congr($h0 0 0)
    simp [e] at h00
  have he1 : e ≠ 1 := by
    intro h1
    have h11 : e 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := congr($h1 1 1)
    simp [e] at h11
  exact map_add_of_bijective_mul_of_isPrimeRing φ hφ_bij hφ_mul he he0 he1 a b

/-- The real field `ℝ` is a prime ring. -/
theorem isPrimeRing_real : IsPrimeRing ℝ := by
  have hsimple : IsSimpleRing ℝ := DivisionRing.isSimpleRing ℝ
  infer_instance

private lemma bijective_cube_real : Function.Bijective (fun x : ℝ ↦ x ^ 3) := by
  refine ⟨(by decide : Odd 3).strictMono_pow.injective, fun y ↦ ?_⟩
  rcases le_total 0 y with hy | hy
  · refine ⟨y ^ ((3 : ℕ)⁻¹ : ℝ), Real.rpow_inv_natCast_pow hy (by decide)⟩
  · refine ⟨-((-y) ^ ((3 : ℕ)⁻¹ : ℝ)), ?_⟩
    dsimp only
    have hneg : (-((-y) ^ ((3 : ℕ)⁻¹ : ℝ))) ^ 3 = -(((-y) ^ ((3 : ℕ)⁻¹ : ℝ)) ^ 3) := by ring
    rw [hneg, Real.rpow_inv_natCast_pow (neg_nonneg.mpr hy) (by decide), neg_neg]

/-- Sharpness counterexample 1: `ℝ` is a prime ring with only the trivial idempotents `0` and `1`,
and `fun x : ℝ ↦ x ^ 3` is a multiplicative bijection that is **not** additive. -/
theorem not_map_add_cube_real :
    IsPrimeRing ℝ ∧
      (∀ e : ℝ, IsIdempotentElem e → e = 0 ∨ e = 1) ∧
      Function.Bijective (fun x : ℝ ↦ x ^ 3) ∧
      (∀ a b : ℝ, (a * b) ^ 3 = a ^ 3 * b ^ 3) ∧
      ¬ (∀ a b : ℝ, (a + b) ^ 3 = a ^ 3 + b ^ 3) := by
  refine ⟨isPrimeRing_real, fun e he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he,
    bijective_cube_real, fun a b ↦ mul_pow a b 3, fun h ↦ ?_⟩
  have h1 := h 1 1
  norm_num at h1

/-- The product ring `ℝ × ℝ` is **not** a prime ring. -/
theorem not_isPrimeRing_prod_real : ¬ IsPrimeRing (ℝ × ℝ) := by
  intro hprime
  have h := ((isPrimeRing_iff_forall_mul_mul_eq_zero (R := ℝ × ℝ)).mp hprime).2
    (1, 0) (0, 1) fun r ↦ by ext <;> simp
  rcases h with h1 | h2
  · exact one_ne_zero (congrArg Prod.fst h1)
  · exact one_ne_zero (congrArg Prod.snd h2)

/-- Sharpness counterexample 2: `ℝ × ℝ` possesses the nontrivial idempotent `(1, 0)`, fails
primality and Peirce nondegeneracy on `(1, 0)` and `1 - (1, 0)`, and admits the multiplicative
bijection `fun p : ℝ × ℝ ↦ (p.1 ^ 3, p.2)` which is **not** additive. -/
theorem not_map_add_cube_prod_real :
    IsIdempotentElem ((1, 0) : ℝ × ℝ) ∧
      ((1, 0) : ℝ × ℝ) ≠ 0 ∧
      ((1, 0) : ℝ × ℝ) ≠ 1 ∧
      ¬ IsPrimeRing (ℝ × ℝ) ∧
      ¬ (∀ x : ℝ × ℝ, (∀ r : ℝ × ℝ, x * r * (1, 0) = 0) → x = 0) ∧
      ¬ (∀ x : ℝ × ℝ, (∀ r : ℝ × ℝ, x * r * (1 - (1, 0)) = 0) → x = 0) ∧
      Function.Bijective (fun p : ℝ × ℝ ↦ (p.1 ^ 3, p.2)) ∧
      (∀ p q : ℝ × ℝ, ((p * q).1 ^ 3, (p * q).2) = (p.1 ^ 3, p.2) * (q.1 ^ 3, q.2)) ∧
      ¬ (∀ p q : ℝ × ℝ, ((p + q).1 ^ 3, (p + q).2) = (p.1 ^ 3, p.2) + (q.1 ^ 3, q.2)) := by
  refine ⟨by ext <;> simp, by simp, by simp, not_isPrimeRing_prod_real, ?_, ?_,
    bijective_cube_real.prodMap Function.bijective_id, fun p q ↦ by ext <;> simp [mul_pow],
    fun h ↦ ?_⟩
  · intro h1
    have h01 : ((0, 1) : ℝ × ℝ) = 0 := h1 (0, 1) fun r ↦ by ext <;> simp
    exact one_ne_zero (congrArg Prod.snd h01)
  · intro h2
    have h10 : ((1, 0) : ℝ × ℝ) = 0 := h2 (1, 0) fun r ↦ by ext <;> simp
    exact one_ne_zero (congrArg Prod.fst h10)
  · have h11 := congrArg Prod.fst (h (1, 0) (1, 0))
    norm_num at h11

end Witnesses

end Ring
