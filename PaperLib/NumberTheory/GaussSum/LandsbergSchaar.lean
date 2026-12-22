module

public import PaperLib.NumberTheory.GaussSum.Basic

import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Landsberg–Schaar Reciprocity for Half-Period and Generalized Quadratic Gauss Sums

This module proves the Landsberg–Schaar reciprocity law for half-period quadratic Gauss sums
`GaussSum.halfPeriodGaussSum` under the boundary-periodicity condition `2 ∣ A * C + B`, together
with its specialization to generalized quadratic Gauss sums `GaussSum.genQuadGaussSum` at positive
even moduli in both analytic exponential and `GaussSum.modAddExp` forms.

## Main declarations

- `GaussSum.halfPeriodGaussSum_landsberg_schaar`: half-period reciprocity ($2 \mid A C + B$)
  $S(A, B, C) = \sqrt{C / A}\,e^{\pi i / 4}\,e^{-\pi i B^2 / (4 A C)}\,S(-C, -B, A)$.
- `GaussSum.genQuadGaussSum_landsberg_schaar_even`,
  `GaussSum.genQuadGaussSum_landsberg_schaar_even_modAddExp`: even-modulus reciprocity for
  $G(a, b, c)$ ($2 \mid c$) in analytic exponential and `GaussSum.modAddExp` forms.

## References

* Boris Zilber, *Dirac - von Neumann axioms in the setting of Continuous Model Theory*,
  arXiv:2511.01900 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GaussSum

open Complex Finset
open scoped Real

private lemma halfPeriod_summand_periodic {A B : ℤ} {C : ℕ} (hC : C ≠ 0)
    (hparity : 2 ∣ A * (C : ℤ) + B) (x q : ℤ) :
    exp (π * I * ((A * (x + q * (C : ℤ)) ^ 2 + B * (x + q * (C : ℤ)) : ℤ) : ℂ) / (C : ℂ)) =
      exp (π * I * ((A * x ^ 2 + B * x : ℤ) : ℂ) / (C : ℂ)) := by
  have hC0 : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC
  obtain ⟨k, hk⟩ := hparity; obtain ⟨m, hm⟩ := (Int.even_mul_pred_self q).two_dvd
  rw [show A * (x + q * (C : ℤ)) ^ 2 + B * (x + q * (C : ℤ)) =
        (A * x ^ 2 + B * x) + 2 * (C : ℤ) * (A * x * q + k * q + A * (C : ℤ) * m) by
      linear_combination q * (C : ℤ) * hk + A * (C : ℤ) ^ 2 * hm,
    show π * I * (((A * x ^ 2 + B * x) +
          2 * (C : ℤ) * (A * x * q + k * q + A * (C : ℤ) * m) : ℤ) : ℂ) / (C : ℂ) =
        π * I * ((A * x ^ 2 + B * x : ℤ) : ℂ) / (C : ℂ) +
          ((A * x * q + k * q + A * (C : ℤ) * m : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma four_mul_halfPeriodGaussSum (A B : ℤ) (C : ℕ) (hparity : 2 ∣ A * (C : ℤ) + B) :
    4 * halfPeriodGaussSum A B C = genQuadGaussSum (2 * A) (2 * B) (4 * (C : ℤ)) := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp
  rw [genQuadGaussSum_def, show (4 * (C : ℤ)).natAbs = C * 4 by
    rw [Int.natAbs_mul, Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 from rfl, mul_comm],
    Finset.sum_range_mul_eq_sum_sum _ C 4, sum_comm]
  have hC0 : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC
  have hterm : ∀ y ∈ range C, ∀ z ∈ range 4,
      exp (2 * π * I * (((2 * A * ((C * z + y : ℕ) : ℤ) ^ 2 +
        2 * B * ((C * z + y : ℕ) : ℤ) : ℤ) : ℂ)) / ((4 * (C : ℤ) : ℤ) : ℂ)) =
      exp (π * I * ((A * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℂ) / (C : ℂ)) := fun y _ z _ ↦ by
    rw [show 2 * π * I * (((2 * A * ((C * z + y : ℕ) : ℤ) ^ 2 +
          2 * B * ((C * z + y : ℕ) : ℤ) : ℤ) : ℂ)) / ((4 * (C : ℤ) : ℤ) : ℂ) =
        π * I * ((A * ((y : ℤ) + (z : ℤ) * (C : ℤ)) ^ 2 +
          B * ((y : ℤ) + (z : ℤ) * (C : ℤ)) : ℤ) : ℂ) / (C : ℂ) by push_cast; field_simp; ring]
    exact halfPeriod_summand_periodic hC hparity y z
  rw [sum_congr rfl fun y hy ↦ sum_congr rfl fun z hz ↦ hterm y hy z hz]
  simp only [halfPeriodGaussSum_def, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]

private lemma halfPeriodGaussSum_shift_int {A B : ℤ} {C : ℕ} (hC : 0 < C)
    (hparity : 2 ∣ A * (C : ℤ) + B) (s : ℤ) :
    halfPeriodGaussSum A B C = ∑ n ∈ range C,
      exp (π * I * ((A * ((n : ℤ) + s) ^ 2 + B * ((n : ℤ) + s) : ℤ) : ℂ) / (C : ℂ)) := by
  have : NeZero C := ⟨hC.ne'⟩
  have hrange (f : ℤ → ℂ) : ∑ n ∈ range C, f n = ∑ x : ZMod C, f x.val :=
    sum_bij (fun n _ ↦ (n : ZMod C)) (fun _ _ ↦ mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        rw [← ZMod.val_natCast_of_lt (mem_range.mp hx₁),
          ← ZMod.val_natCast_of_lt (mem_range.mp hx₂), h])
      (fun y _ ↦ ⟨y.val, mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩)
      (fun n hn ↦ by rw [ZMod.val_natCast_of_lt (mem_range.mp hn)])
  rw [halfPeriodGaussSum_def, hrange (fun z ↦ exp (π * I * ((A * z ^ 2 + B * z : ℤ) : ℂ) / C)),
    hrange (fun z ↦ exp (π * I * ((A * (z + s) ^ 2 + B * (z + s) : ℤ) : ℂ) / C)),
    ← Equiv.sum_comp (Equiv.addRight (s : ZMod C))]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  obtain ⟨q, hq⟩ := ((ZMod.intCast_eq_intCast_iff _ _ C).mp (by simp) :
    ((x + (s : ZMod C)).val : ℤ) ≡ (x.val : ℤ) + s [ZMOD C]).symm.dvd
  simp only [Equiv.coe_addRight]
  rw [show ((x + (s : ZMod C)).val : ℤ) = ((x.val : ℤ) + s) + q * (C : ℤ) by linarith]
  exact halfPeriod_summand_periodic hC.ne' hparity ((x.val : ℤ) + s) q

private lemma halfPeriodGaussSum_add_two_mul_right (A B : ℤ) (C : ℕ) (q : ℤ) :
    halfPeriodGaussSum A (B + 2 * q * (C : ℤ)) C = halfPeriodGaussSum A B C := by
  rcases eq_or_ne C 0 with rfl | hC
  · simp
  have hC0 : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC
  rw [halfPeriodGaussSum_def, halfPeriodGaussSum_def]
  exact sum_congr rfl fun n _ ↦ by
    rw [show π * I * ((A * (n : ℤ) ^ 2 + (B + 2 * q * (C : ℤ)) * (n : ℤ) : ℤ) : ℂ) / (C : ℂ) =
        π * I * ((A * (n : ℤ) ^ 2 + B * (n : ℤ) : ℤ) : ℂ) / (C : ℂ) +
          ((q * (n : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; field_simp; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma halfPeriodGaussSum_add_two_mul_left {A B : ℤ} {C : ℕ} (hC : 0 < C)
    (hparity : 2 ∣ A * (C : ℤ) + B) : halfPeriodGaussSum A (B + 2 * A) C =
      exp (-(π * I * ((A + B : ℤ) : ℂ) / (C : ℂ))) * halfPeriodGaussSum A B C := by
  rw [halfPeriodGaussSum_shift_int hC hparity 1, mul_sum, halfPeriodGaussSum_def]
  exact sum_congr rfl fun n _ ↦ by rw [← exp_add]; congr 1; push_cast; ring

private lemma halfPeriodGaussSum_eq_zero_of_odd_quotient {A₀ B₁ : ℤ} {g C₁ : ℕ} (hg : 0 < g)
    (hC₁ : 0 < C₁) (hparity : 2 ∣ ((g : ℤ) * A₀) * ((g * C₁ : ℕ) : ℤ) + (g : ℤ) * B₁)
    (hodd : ¬ 2 ∣ A₀ * (C₁ : ℤ) + B₁) :
    halfPeriodGaussSum ((g : ℤ) * A₀) ((g : ℤ) * B₁) (g * C₁) = 0 := by
  have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hC₁C : (C₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC₁.ne'
  obtain ⟨s, hs⟩ : Odd (A₀ * (C₁ : ℤ) + B₁) :=
    Int.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hodd)
  have hshift := halfPeriodGaussSum_shift_int (Nat.mul_pos hg hC₁) hparity C₁
  have hfactor : ∑ n ∈ range (g * C₁),
      exp (π * I * ((((g : ℤ) * A₀ * ((n : ℤ) + (C₁ : ℤ)) ^ 2 +
        (g : ℤ) * B₁ * ((n : ℤ) + (C₁ : ℤ)) : ℤ) : ℂ)) / ((g * C₁ : ℕ) : ℂ)) =
      -halfPeriodGaussSum ((g : ℤ) * A₀) ((g : ℤ) * B₁) (g * C₁) := by
    rw [halfPeriodGaussSum_def, ← neg_one_mul, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [show π * I * ((((g : ℤ) * A₀ * ((n : ℤ) + (C₁ : ℤ)) ^ 2 +
          (g : ℤ) * B₁ * ((n : ℤ) + (C₁ : ℤ)) : ℤ) : ℂ)) / ((g * C₁ : ℕ) : ℂ) =
        (π * I + ((A₀ * (n : ℤ) + s : ℤ) : ℂ) * (2 * π * I)) +
          π * I * ((((g : ℤ) * A₀ * (n : ℤ) ^ 2 + (g : ℤ) * B₁ * (n : ℤ) : ℤ) : ℂ)) /
            ((g * C₁ : ℕ) : ℂ) by
      rw [show B₁ = 2 * s + 1 - A₀ * (C₁ : ℤ) by linarith]; push_cast; field_simp; ring,
      exp_add, exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one]
  rw [hfactor] at hshift; linear_combination (1 / 2 : ℂ) * hshift

private def lsRel (A C : ℕ) (B : ℤ) : Prop :=
  halfPeriodGaussSum (A : ℤ) B C = (Real.sqrt ((C : ℝ) / (A : ℝ)) : ℂ) * exp (π * I / 4) *
    exp (-(π * I * (B : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) * halfPeriodGaussSum (-(C : ℤ)) (-B) A

private lemma lsRel_iff_add_two_mul_left {A C : ℕ} (hA : 0 < A) (hC : 0 < C) {B : ℤ}
    (hparity : 2 ∣ (A : ℤ) * (C : ℤ) + B) : lsRel A C (B + 2 * (A : ℤ)) ↔ lsRel A C B := by
  have hAC : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hCC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  dsimp only [lsRel]
  rw [halfPeriodGaussSum_add_two_mul_left hC hparity,
    show -(B + 2 * (A : ℤ)) = -B + 2 * (-1 : ℤ) * (A : ℤ) by ring,
    halfPeriodGaussSum_add_two_mul_right,
    show exp (-(π * I * (((B + 2 * (A : ℤ) : ℤ) : ℂ)) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) =
      exp (-(π * I * (((A : ℤ) + B : ℤ) : ℂ) / (C : ℂ))) *
        exp (-(π * I * (B : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) by
      rw [← exp_add]; congr 1; push_cast; field_simp; ring]
  exact ⟨fun h ↦ mul_left_cancel₀ (exp_ne_zero (-(π * I * (((A : ℤ) + B : ℤ) : ℂ) / C)))
      (by linear_combination h),
    fun h ↦ by linear_combination exp (-(π * I * (((A : ℤ) + B : ℤ) : ℂ) / C)) * h⟩

private lemma lsRel_iff_add_two_mul_right {A C : ℕ} (hA : 0 < A) (hC : 0 < C) {B : ℤ}
    (hparity : 2 ∣ (A : ℤ) * (C : ℤ) + B) : lsRel A C (B + 2 * (C : ℤ)) ↔ lsRel A C B := by
  have hAC : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hCC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hadd := halfPeriodGaussSum_add_two_mul_left hA
    (by obtain ⟨k, hk⟩ := hparity; exact ⟨-k, by linarith⟩ : 2 ∣ (-(C : ℤ)) * (A : ℤ) + (-B))
  rw [show -B + 2 * -(C : ℤ) = -(B + 2 * (C : ℤ)) by ring,
    show -(π * I * (((-(C : ℤ) + -B : ℤ) : ℂ)) / (A : ℂ)) =
      π * I * (((C : ℤ) + B : ℤ) : ℂ) / (A : ℂ) by push_cast; ring] at hadd
  have hexp : exp (-(π * I * (((B + 2 * (C : ℤ) : ℤ) : ℂ)) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) *
      exp (π * I * (((C : ℤ) + B : ℤ) : ℂ) / (A : ℂ)) =
      exp (-(π * I * (B : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) := by
    rw [← exp_add]; congr 1; push_cast; field_simp; ring
  dsimp only [lsRel]
  rw [show halfPeriodGaussSum (A : ℤ) (B + 2 * (C : ℤ)) C = halfPeriodGaussSum (A : ℤ) B C by
    simpa using halfPeriodGaussSum_add_two_mul_right (A : ℤ) B C 1, hadd]
  rw [mul_assoc (_ * exp _), ← mul_assoc (exp _), hexp, ← mul_assoc]

private lemma lsRel_add_two_mul_int {A C : ℕ} (hA : 0 < A) (hC : 0 < C) :
    ∀ (u v B : ℤ), 2 ∣ (A : ℤ) * (C : ℤ) + B → lsRel A C B →
      lsRel A C (B + 2 * (A : ℤ) * u + 2 * (C : ℤ) * v) := by
  have step_int {M : ℤ} (hstep : ∀ B : ℤ, 2 ∣ (A : ℤ) * (C : ℤ) + B →
      (lsRel A C (B + 2 * M) ↔ lsRel A C B)) (w B : ℤ) (hpar : 2 ∣ (A : ℤ) * (C : ℤ) + B) :
      lsRel A C (B + 2 * M * w) ↔ lsRel A C B := by
    have step_nat : ∀ (n : ℕ) (B' : ℤ), 2 ∣ (A : ℤ) * (C : ℤ) + B' →
        (lsRel A C (B' + 2 * M * (n : ℤ)) ↔ lsRel A C B') := fun n ↦ by
      induction n with
      | zero => intro B' _; simp
      | succ n ih =>
        intro B' hp
        rw [show B' + 2 * M * ((n + 1 : ℕ) : ℤ) = (B' + 2 * M * (n : ℤ)) + 2 * M by push_cast; ring,
          hstep _ (by obtain ⟨k, hk⟩ := hp; exact ⟨k + M * (n : ℤ), by linarith⟩), ih B' hp]
    rcases Int.natAbs_eq w with hw | hw <;> rw [hw]
    · exact step_nat w.natAbs B hpar
    · have heq := step_nat w.natAbs (B + 2 * M * -(w.natAbs : ℤ))
        (by obtain ⟨k, hk⟩ := hpar; exact ⟨k - M * (w.natAbs : ℤ), by linarith⟩)
      rw [show B + 2 * M * -(w.natAbs : ℤ) + 2 * M * (w.natAbs : ℤ) = B by ring] at heq
      exact heq.symm
  intro u v B hpar hrel
  exact (step_int (fun _ ↦ lsRel_iff_add_two_mul_right hA hC) v _
      (by obtain ⟨k, hk⟩ := hpar; exact ⟨k + (A : ℤ) * u, by linarith⟩)).mpr
    ((step_int (fun _ ↦ lsRel_iff_add_two_mul_left hA hC) u B hpar).mpr hrel)

private lemma exp_pi_div_four_mul_I_eq : exp (π * I / 4) = (1 + I) / (Real.sqrt 2 : ℂ) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  push_cast; field_simp; linear_combination (1 + I) * hsq

private lemma lsRel_base_even_odd {A C : ℕ} (hA : 0 < A) (hA2 : 2 ∣ A) (hC : Odd C)
    (hcop : Nat.Coprime A C) : lsRel A C 0 := by
  obtain ⟨a₀, rfl⟩ := hA2
  have ha₀_pos : 0 < a₀ := by omega
  have hcop_a₀ : Nat.Coprime a₀ C := hcop.coprime_dvd_left ⟨2, mul_comm 2 a₀⟩
  have hC_oddZ : Odd (C : ℤ) := (Int.odd_natCast C).mpr hC
  have hLHS : halfPeriodGaussSum ((2 * a₀ : ℕ) : ℤ) 0 C =
      oddGaussSign (C : ℤ) * (Real.sqrt C : ℂ) * (TauCeti.kroneckerSym (a₀ : ℤ) (C : ℤ) : ℂ) := by
    rw [show ((2 * a₀ : ℕ) : ℤ) = 2 * (a₀ : ℤ) by push_cast; rfl,
      show (0 : ℤ) = 2 * 0 from rfl, halfPeriodGaussSum_two_mul,
      genQuadGaussSum_zero_linear_of_odd hC (by simpa using hcop_a₀)]
  have hS_dual : halfPeriodGaussSum (-(C : ℤ)) 0 (2 * a₀) =
      (1 + I) * (oddGaussSign (-(C : ℤ)))⁻¹ * (Real.sqrt a₀ : ℂ) *
        (TauCeti.kroneckerSym (a₀ : ℤ) (C : ℤ) : ℂ) := by
    have hcop_4a₀ : Nat.Coprime (-(C : ℤ)).natAbs (4 * a₀) := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact ((Nat.coprime_two_right.mpr hC).pow_right 2).mul_right hcop_a₀.symm
    have hkr_4a₀ : TauCeti.kroneckerSym ((4 * a₀ : ℕ) : ℤ) (-(C : ℤ)) =
        TauCeti.kroneckerSym (a₀ : ℤ) (C : ℤ) := by
      rw [show ((4 * a₀ : ℕ) : ℤ) = 4 * (a₀ : ℤ) by push_cast; rfl,
        TauCeti.kroneckerSym_mul_left (by decide) (Nat.cast_ne_zero.mpr ha₀_pos.ne'),
        kroneckerSym_four_left_odd hC_oddZ.neg, one_mul, show -(C : ℤ) = -1 * (C : ℤ) by ring,
        TauCeti.kroneckerSym_mul_right (a₀ : ℤ) (by norm_num) (Nat.cast_ne_zero.mpr hC.pos.ne'),
        TauCeti.kroneckerSym_neg_one_right, ite_eq_right (not_lt.mpr (Nat.cast_nonneg a₀)), one_mul]
    have h4 := four_mul_halfPeriodGaussSum (-(C : ℤ)) 0 (2 * a₀)
      ⟨-(C : ℤ) * (a₀ : ℤ), by push_cast; ring⟩
    have hscale := genQuadGaussSum_mul_all zero_lt_two (-(C : ℤ)) 0 ((4 * a₀ : ℕ) : ℤ)
    rw [Nat.cast_ofNat] at hscale
    rw [show 4 * ((2 * a₀ : ℕ) : ℤ) = 2 * ((4 * a₀ : ℕ) : ℤ) by push_cast; ring, hscale,
      genQuadGaussSum_zero_linear_of_mod_four_eq_zero (by omega) (by omega) hcop_4a₀, hkr_4a₀,
      show (Real.sqrt (4 * a₀ : ℕ) : ℂ) = 2 * (Real.sqrt a₀ : ℂ) by
        rw [Nat.cast_mul, Real.sqrt_mul (by positivity), show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two, ofReal_mul, ofReal_ofNat]] at h4
    push_cast at h4; linear_combination (1 / 4 : ℂ) * h4
  dsimp only [lsRel]
  rw [neg_zero, hLHS, hS_dual, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero,
    exp_zero, mul_one, exp_pi_div_four_mul_I_eq,
    show (Real.sqrt ((C : ℝ) / ((2 * a₀ : ℕ) : ℝ)) : ℂ) =
      (Real.sqrt C : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt a₀ : ℂ)) by
      rw [Real.sqrt_div (Nat.cast_nonneg C), Nat.cast_mul, Nat.cast_ofNat,
        Real.sqrt_mul zero_le_two, ofReal_div, ofReal_mul]]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hsqrta₀_ne : (Real.sqrt a₀ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr ha₀_pos))
  have heps_ne : oddGaussSign (-(C : ℤ)) ≠ 0 := oddGaussSign_ne_zero hC_oddZ.neg
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  set K : ℂ := (Real.sqrt C : ℂ) * (Real.sqrt a₀ : ℂ) * (TauCeti.kroneckerSym (a₀ : ℤ) (C : ℤ) : ℂ)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hsqrt2_ne hsqrt2_ne)
    (mul_ne_zero hsqrta₀_ne heps_ne))
  rw [show (Real.sqrt 2 * Real.sqrt 2 * (Real.sqrt a₀ * oddGaussSign (-(C : ℤ)))) *
        ((Real.sqrt C / (Real.sqrt 2 * Real.sqrt a₀)) * ((1 + I) / Real.sqrt 2) *
          ((1 + I) * (oddGaussSign (-(C : ℤ)))⁻¹ * Real.sqrt a₀ *
            (TauCeti.kroneckerSym (a₀ : ℤ) (C : ℤ) : ℂ))) = (1 + I) ^ 2 * K by
        dsimp [K]; field_simp, show (1 + I : ℂ) ^ 2 = 2 * I by ring_nf; rw [I_sq]; ring]
  linear_combination K * (oddGaussSign C * oddGaussSign (-C) * hsqrt2_sq +
    2 * oddGaussSign_mul_neg hC_oddZ)

private lemma lsRel_base_odd_even {A C : ℕ} (hA : Odd A) (hC : 0 < C) (hC2 : 2 ∣ C)
    (hcop : Nat.Coprime A C) : lsRel A C 0 := by
  have hrev := lsRel_base_even_odd hC hC2 hA hcop.symm
  dsimp only [lsRel] at hrev ⊢
  rw [neg_zero, Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, exp_zero,
    mul_one] at hrev ⊢
  have hconj := congrArg (starRingEnd ℂ) hrev
  rw [conj_halfPeriodGaussSum, map_mul, map_mul, conj_ofReal, ← exp_conj,
    show starRingEnd ℂ (π * I / 4) = -(π * I / 4) by
      simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]; ring,
    exp_neg, conj_halfPeriodGaussSum, neg_neg, neg_zero] at hconj
  have hsqrt_prod :
      (Real.sqrt ((C : ℝ) / (A : ℝ)) : ℂ) * (Real.sqrt ((A : ℝ) / (C : ℝ)) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg A)),
      div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hA.pos.ne'),
      div_self (Nat.cast_ne_zero.mpr hC.ne'), Real.sqrt_one, ofReal_one]
  rw [hconj]
  linear_combination -halfPeriodGaussSum (A : ℤ) 0 C *
    (hsqrt_prod + (Real.sqrt ((C : ℝ) / A) : ℂ) * Real.sqrt ((A : ℝ) / C) *
      mul_inv_cancel₀ (exp_ne_zero (π * I / 4)))

private lemma genQuadGaussSum_even_four {u : ℤ} (hu : 2 ∣ u) : genQuadGaussSum u u 4 = 4 := by
  obtain ⟨r, rfl⟩ := hu
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, genQuadGaussSum_def, Int.natAbs_natCast,
    Int.cast_natCast, Nat.cast_ofNat]
  have hterm : ∀ n ∈ range 4,
      exp (2 * π * I * (((2 * r * (n : ℤ) ^ 2 + 2 * r * (n : ℤ) : ℤ) : ℂ)) / 4) = 1 := fun n _ ↦ by
    obtain ⟨m, hm⟩ := (Int.even_mul_pred_self ((n : ℤ) + 1)).two_dvd
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hm
    rw [show 2 * r * (n : ℤ) ^ 2 + 2 * r * (n : ℤ) = 4 * (r * m) by linear_combination 2 * r * hm,
      show 2 * π * I * ((4 * (r * m) : ℤ) : ℂ) / 4 = ((r * m : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, exp_int_mul_two_pi_mul_I]
  rw [sum_congr rfl hterm]; norm_num

private lemma landsberg_schaar_odd_odd_sign {A C : ℕ} (hA : Odd A) (hC : Odd C) :
    oddGaussSign (C : ℤ) * (TauCeti.kroneckerSym (2 * (A : ℤ)) (C : ℤ) : ℂ) = exp (π * I / 4) *
      exp (-(π * I * (((A : ℤ) * (C : ℤ) : ℤ) : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) *
      oddGaussSign (A : ℤ) * (TauCeti.kroneckerSym (-(2 * (C : ℤ))) (A : ℤ) : ℂ) := by
  have hAC : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.pos.ne'
  have hCC : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC.pos.ne'
  have hqr : (TauCeti.kroneckerSym (A : ℤ) (C : ℤ) : ℂ) =
      (-1 : ℂ) ^ (A / 2 * (C / 2)) * (TauCeti.kroneckerSym (C : ℤ) (A : ℤ) : ℂ) := by
    exact_mod_cast TauCeti.kroneckerSym_reciprocity_odd_nat hA hC
  rw [show exp (π * I / 4) *
        exp (-(π * I * (((A : ℤ) * (C : ℤ) : ℤ) : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) =
      exp (π * I * ((1 - (A : ℤ) * (C : ℤ) : ℤ) : ℂ) / 4) by
        rw [← exp_add]; congr 1; push_cast; field_simp; ring,
    TauCeti.kroneckerSym_mul_left two_ne_zero (Nat.cast_ne_zero.mpr hA.pos.ne'),
    show -(2 * (C : ℤ)) = -2 * (C : ℤ) by ring,
    TauCeti.kroneckerSym_mul_left (by norm_num) (Nat.cast_ne_zero.mpr hC.pos.ne'),
    Int.cast_mul, Int.cast_mul, hqr,
    TauCeti.kroneckerSym_two_left (C : ℤ),
    ZMod.χ₈_int_eq_if_mod_eight, TauCeti.kroneckerSym_neg_two_of_odd ((Int.odd_natCast A).mpr hA)]
  suffices h8 : oddGaussSign (C : ℤ) *
        (((if (C : ℤ) % 2 = 0 then (0 : ℤ)
          else if (C : ℤ) % 8 = 1 ∨ (C : ℤ) % 8 = 7 then 1 else -1) : ℤ) : ℂ) *
        (-1 : ℂ) ^ (A / 2 * (C / 2)) =
      exp (π * I * ((1 - (A : ℤ) * (C : ℤ) : ℤ) : ℂ) / 4) * oddGaussSign (A : ℤ) *
        (((if (A : ℤ) % 8 = 1 ∨ (A : ℤ) % 8 = 3 then (1 : ℤ) else -1) : ℤ) : ℂ) by
    linear_combination (TauCeti.kroneckerSym (C : ℤ) (A : ℤ) : ℂ) * h8
  obtain ⟨u, rfl⟩ := hA; obtain ⟨v, rfl⟩ := hC
  rw [show (2 * u + 1) / 2 = u by omega, show (2 * v + 1) / 2 = v by omega]
  set qu : ℕ := u / 4; set ru : ℕ := u % 4; set qv : ℕ := v / 4; set rv : ℕ := v % 4
  have hu_eq : u = 4 * qu + ru := (Nat.div_add_mod u 4).symm
  have hv_eq : v = 4 * qv + rv := (Nat.div_add_mod v 4).symm
  set t : ℤ := -((qu : ℤ) * (2 * (rv : ℤ) + 1) + (qv : ℤ) * (2 * (ru : ℤ) + 1) +
    8 * (qu : ℤ) * (qv : ℤ))
  rw [show (-1 : ℂ) ^ (u * v) = (-1 : ℂ) ^ (ru * rv) by
      rw [hu_eq, hv_eq, show (4 * qu + ru) * (4 * qv + rv) =
        2 * (8 * qu * qv + 2 * qu * rv + 2 * ru * qv) + ru * rv by ring,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul],
    show (1 - ((2 * u + 1 : ℕ) : ℤ) * ((2 * v + 1 : ℕ) : ℤ) : ℤ) =
        -2 * ((ru + rv + 2 * ru * rv : ℕ) : ℤ) + 8 * t by
      dsimp only [t]; rw [hu_eq, hv_eq]; push_cast; ring,
    show π * I * ((-2 * ((ru + rv + 2 * ru * rv : ℕ) : ℤ) + 8 * t : ℤ) : ℂ) / 4 =
        ((ru + rv + 2 * ru * rv : ℕ) : ℂ) * (-(π / 2 * I)) + (t : ℂ) * (2 * π * I) by
      push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_natCast_mul, exp_neg, exp_pi_div_two_mul_I,
    inv_I,
    oddGaussSign_congr (by rw [hv_eq, Int.ModEq]; omega :
      ((2 * v + 1 : ℕ) : ℤ) ≡ ((2 * rv + 1 : ℕ) : ℤ) [ZMOD 4]),
    oddGaussSign_congr (by rw [hu_eq, Int.ModEq]; omega :
      ((2 * u + 1 : ℕ) : ℤ) ≡ ((2 * ru + 1 : ℕ) : ℤ) [ZMOD 4]),
    show ((2 * v + 1 : ℕ) : ℤ) % 8 = ((2 * rv + 1 : ℕ) : ℤ) % 8 by rw [hv_eq]; omega,
    show ((2 * v + 1 : ℕ) : ℤ) % 2 = ((2 * rv + 1 : ℕ) : ℤ) % 2 by rw [hv_eq]; omega,
    show ((2 * u + 1 : ℕ) : ℤ) % 8 = ((2 * ru + 1 : ℕ) : ℤ) % 8 by rw [hu_eq]; omega]
  rcases (by omega : ru = 0 ∨ ru = 1 ∨ ru = 2 ∨ ru = 3) with hru | hru | hru | hru <;>
    rcases (by omega : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3) with hrv | hrv | hrv | hrv <;>
    rw [hru, hrv] <;> simp only [oddGaussSign_def] <;> norm_num [I_sq] <;> ring_nf <;> simp [I_sq]

private lemma lsRel_base_odd_odd {A C : ℕ} (hA : Odd A) (hC : Odd C) (hcop : Nat.Coprime A C) :
    lsRel A C ((A : ℤ) * (C : ℤ)) := by
  have eval_side (X Y : ℕ) (sgn : ℤ) (hY : Odd Y) (hXY : Nat.Coprime X Y) (hsgn : sgn.natAbs = 1) :
      halfPeriodGaussSum (sgn * (X : ℤ)) (sgn * (X : ℤ) * (Y : ℤ)) Y =
        oddGaussSign (Y : ℤ) * (Real.sqrt Y : ℂ) *
          (TauCeti.kroneckerSym (sgn * 2 * (X : ℤ)) (Y : ℤ) : ℂ) := by
    have hcop_8XY : Nat.Coprime (2 * (sgn * (X : ℤ)) * (4 : ℤ)).natAbs Y := by
      rw [show (2 * (sgn * (X : ℤ)) * (4 : ℤ)).natAbs = 8 * X by
        rw [show 2 * (sgn * (X : ℤ)) * 4 = sgn * ((8 * X : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_mul, hsgn, one_mul, Int.natAbs_natCast]]
      exact ((Nat.coprime_two_left.mpr hY).pow_left 3).mul_left hXY
    have hkr_8 : TauCeti.kroneckerSym (2 * (sgn * (X : ℤ)) * 4) (Y : ℤ) =
        TauCeti.kroneckerSym (sgn * 2 * (X : ℤ)) (Y : ℤ) := by
      rw [show 2 * (sgn * (X : ℤ)) * 4 = (sgn * 2 * (X : ℤ)) * 2 ^ 2 by ring]
      exact TauCeti.kroneckerSym_mul_sq two_ne_zero
        (by rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 from rfl,
          ← Nat.coprime_iff_gcd_eq_one]; exact Nat.coprime_two_left.mpr hY)
    have h4 := four_mul_halfPeriodGaussSum (sgn * (X : ℤ)) (sgn * (X : ℤ) * (Y : ℤ)) Y
      ⟨sgn * (X : ℤ) * (Y : ℤ), by ring⟩
    rw [show 4 * (Y : ℤ) = ((4 * Y : ℕ) : ℤ) by push_cast; rfl,
      genQuadGaussSum_mul_right_nat _ _ ((Nat.coprime_two_left.mpr hY).pow_left 2),
      show 2 * (sgn * (X : ℤ) * (Y : ℤ)) = 2 * (sgn * (X : ℤ)) * (Y : ℤ) by ring,
      show ((4 : ℕ) : ℤ) = 4 from rfl,
      genQuadGaussSum_even_four ⟨(sgn * (X : ℤ)) * (Y : ℤ), by ring⟩,
      genQuadGaussSum_congr_coeffs Int.ModEq.rfl
        (Int.modEq_zero_iff_dvd.mpr ⟨2 * (sgn * (X : ℤ)), by ring⟩),
      genQuadGaussSum_zero_linear_of_odd hY hcop_8XY, hkr_8] at h4
    linear_combination (1 / 4 : ℂ) * h4
  have hLHS : halfPeriodGaussSum (A : ℤ) ((A : ℤ) * (C : ℤ)) C =
      oddGaussSign (C : ℤ) * (Real.sqrt C : ℂ) *
        (TauCeti.kroneckerSym (2 * (A : ℤ)) (C : ℤ) : ℂ) := by
    simpa using eval_side A C 1 hC hcop rfl
  have hRHS := eval_side C A (-1) hA hcop.symm rfl
  rw [show (-1 : ℤ) * (C : ℤ) * (A : ℤ) = -((A : ℤ) * (C : ℤ)) by ring,
    show (-1 : ℤ) * 2 * (C : ℤ) = -(2 * (C : ℤ)) by ring, neg_one_mul] at hRHS
  dsimp only [lsRel]; rw [hLHS, hRHS]
  have hsqrt_div : (Real.sqrt ((C : ℝ) / (A : ℝ)) : ℂ) * (Real.sqrt A : ℂ) = (Real.sqrt C : ℂ) := by
    rw [Real.sqrt_div (Nat.cast_nonneg C), ofReal_div]
    exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hA.pos)))
  set E : ℂ := exp (π * I / 4) *
    exp (-(π * I * (((A : ℤ) * (C : ℤ) : ℤ) : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ))))
  linear_combination
    (Real.sqrt C : ℂ) * landsberg_schaar_odd_odd_sign hA hC -
      E * oddGaussSign (A : ℤ) * (TauCeti.kroneckerSym (-(2 * (C : ℤ))) (A : ℤ) : ℂ) * hsqrt_div

private lemma lsRel_of_coprime {A C : ℕ} (hA : 0 < A) (hC : 0 < C) (hcop : Nat.Coprime A C)
    {B : ℤ} (hparity : 2 ∣ (A : ℤ) * (C : ℤ) + B) : lsRel A C B := by
  have hbez := Nat.gcd_eq_gcd_ab A C; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set x : ℤ := Nat.gcdA A C; set y : ℤ := Nat.gcdB A C
  by_cases hAC2 : 2 ∣ A * C
  · obtain ⟨k, hk⟩ : 2 ∣ B := by
      obtain ⟨m, hm⟩ : 2 ∣ (A : ℤ) * (C : ℤ) := by exact_mod_cast hAC2
      obtain ⟨n, hn⟩ := hparity; exact ⟨n - m, by linarith⟩
    have hbase : lsRel A C 0 := by
      rcases Nat.even_or_odd A with ⟨a₀, rfl⟩ | hA_odd
      · exact lsRel_base_even_odd hA ⟨a₀, by ring⟩
          (Nat.coprime_two_left.mp (hcop.coprime_dvd_left ⟨a₀, by ring⟩)) hcop
      · exact lsRel_base_odd_even hA_odd hC
          ((Nat.Prime.dvd_mul Nat.prime_two |>.mp hAC2).resolve_left fun h2A ↦
            Nat.not_even_iff_odd.mpr hA_odd (even_iff_two_dvd.mpr h2A)) hcop
    rw [show B = 0 + 2 * (A : ℤ) * (k * x) + 2 * (C : ℤ) * (k * y) by
      linear_combination hk + 2 * k * hbez]
    exact lsRel_add_two_mul_int hA hC (k * x) (k * y) 0
      (by rw [add_zero]; exact_mod_cast hAC2) hbase
  · have hA_odd : Odd A := Nat.not_even_iff_odd.mp fun ⟨r, hr⟩ ↦ hAC2 ⟨r * C, by rw [hr]; ring⟩
    have hC_odd : Odd C := Nat.not_even_iff_odd.mp fun ⟨r, hr⟩ ↦ hAC2 ⟨A * r, by rw [hr]; ring⟩
    obtain ⟨k, hk⟩ : 2 ∣ B - (A : ℤ) * (C : ℤ) := by
      obtain ⟨n, hn⟩ := hparity; exact ⟨n - (A : ℤ) * (C : ℤ), by linarith⟩
    rw [show B = (A : ℤ) * (C : ℤ) + 2 * (A : ℤ) * (k * x) + 2 * (C : ℤ) * (k * y) by
      linear_combination hk + 2 * k * hbez]
    exact lsRel_add_two_mul_int hA hC (k * x) (k * y) ((A : ℤ) * (C : ℤ))
      ⟨(A : ℤ) * (C : ℤ), by ring⟩ (lsRel_base_odd_odd hA_odd hC_odd hcop)

/-- **Half-period Landsberg–Schaar reciprocity**: for positive integers $A, C > 0$ and
$B \in \mathbb{Z}$ with $2 \mid A C + B$,
$S(A, B, C) = \sqrt{C / A}\,e^{\pi i / 4}\,e^{-\pi i B^2 / (4 A C)}\,S(-C, -B, A)$. -/
theorem halfPeriodGaussSum_landsberg_schaar {A C : ℕ} (hA : 0 < A) (hC : 0 < C) {B : ℤ}
    (hparity : 2 ∣ (A : ℤ) * (C : ℤ) + B) :
    halfPeriodGaussSum (A : ℤ) B C =
      (Real.sqrt ((C : ℝ) / (A : ℝ)) : ℂ) * exp (π * I / 4) *
        exp (-(π * I * (B : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ)))) *
        halfPeriodGaussSum (-(C : ℤ)) (-B) A := by
  set g : ℕ := Nat.gcd A C
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left C hA
  set A₁ : ℕ := A / g; set C₁ : ℕ := C / g
  have hA_eq : g * A₁ = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A C)
  have hC_eq : g * C₁ = C := Nat.mul_div_cancel' (Nat.gcd_dvd_right A C)
  have hA₁_pos : 0 < A₁ := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left A C)) hg_pos
  have hC₁_pos : 0 < C₁ := Nat.div_pos (Nat.le_of_dvd hC (Nat.gcd_dvd_right A C)) hg_pos
  have hparity_dual : 2 ∣ (-(C : ℤ)) * (A : ℤ) + (-B) := by
    obtain ⟨k, hk⟩ := hparity; exact ⟨-k, by linarith⟩
  by_cases hgB : (g : ℤ) ∣ B
  · obtain ⟨B₁, rfl⟩ := hgB
    by_cases hpar₁ : 2 ∣ (A₁ : ℤ) * (C₁ : ℤ) + B₁
    · have hrel₁ := lsRel_of_coprime hA₁_pos hC₁_pos (Nat.coprime_div_gcd_div_gcd hg_pos) hpar₁
      dsimp only [lsRel] at hrel₁
      have scale_side (X X₁ : ℤ) (Y Y₁ : ℕ) (Z₁ : ℤ) (hX : X = (g : ℤ) * X₁) (hY : g * Y₁ = Y)
          (hp : 2 ∣ X * (Y : ℤ) + (g : ℤ) * Z₁) (hp₁ : 2 ∣ X₁ * (Y₁ : ℤ) + Z₁) :
          4 * halfPeriodGaussSum X ((g : ℤ) * Z₁) Y =
            (g : ℂ) * (4 * halfPeriodGaussSum X₁ Z₁ Y₁) := by
        rw [four_mul_halfPeriodGaussSum _ _ _ hp, four_mul_halfPeriodGaussSum _ _ _ hp₁, hX, ← hY,
          show 2 * ((g : ℤ) * X₁) = (g : ℤ) * (2 * X₁) by ring,
          show 2 * ((g : ℤ) * Z₁) = (g : ℤ) * (2 * Z₁) by ring,
          show 4 * ((g * Y₁ : ℕ) : ℤ) = (g : ℤ) * (4 * (Y₁ : ℤ)) by push_cast; ring,
          genQuadGaussSum_mul_all hg_pos]
      have hLHS_scale := scale_side (A : ℤ) (A₁ : ℤ) C C₁ B₁
        (by rw [← hA_eq, Nat.cast_mul]) hC_eq hparity hpar₁
      have hRHS_scale := scale_side (-(C : ℤ)) (-(C₁ : ℤ)) A A₁ (-B₁)
        (by rw [← hC_eq]; push_cast; ring) hA_eq (by simpa [mul_neg] using hparity_dual)
        (by obtain ⟨k, hk⟩ := hpar₁; exact ⟨-k, by linarith⟩)
      rw [mul_neg] at hRHS_scale
      have hgC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hA₁C : (A₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA₁_pos.ne'
      have hC₁C : (C₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC₁_pos.ne'
      rw [show (C : ℝ) / (A : ℝ) = (C₁ : ℝ) / (A₁ : ℝ) by
          rw [← hA_eq, ← hC_eq, Nat.cast_mul, Nat.cast_mul,
            mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')],
        show -(π * I * (((g : ℤ) * B₁ : ℤ) : ℂ) ^ 2 / (4 * (A : ℂ) * (C : ℂ))) =
          -(π * I * (B₁ : ℂ) ^ 2 / (4 * (A₁ : ℂ) * (C₁ : ℂ))) by
          rw [← hA_eq, ← hC_eq]; push_cast; field_simp]
      linear_combination (1 / 4 : ℂ) * hLHS_scale + (g : ℂ) * hrel₁ - (1 / 4 : ℂ) *
        (Real.sqrt ((C₁ : ℝ) / A₁) : ℂ) * exp (π * I / 4) *
          exp (-(π * I * (B₁ : ℂ) ^ 2 / (4 * A₁ * C₁))) * hRHS_scale
    · have zero_side (X X₁ : ℤ) (Y Y₁ : ℕ) (Z₁ : ℤ) (hY₁ : 0 < Y₁) (hX : X = (g : ℤ) * X₁)
          (hY : g * Y₁ = Y) (hp : 2 ∣ X * (Y : ℤ) + (g : ℤ) * Z₁)
          (hnp₁ : ¬ 2 ∣ X₁ * (Y₁ : ℤ) + Z₁) :
          halfPeriodGaussSum X ((g : ℤ) * Z₁) Y = 0 := by
        rw [hX, ← hY]
        exact halfPeriodGaussSum_eq_zero_of_odd_quotient hg_pos hY₁ (by rwa [← hX, hY]) hnp₁
      have hRHS0 := zero_side (-(C : ℤ)) (-(C₁ : ℤ)) A A₁ (-B₁) hA₁_pos
        (by rw [← hC_eq]; push_cast; ring) hA_eq (by simpa [mul_neg] using hparity_dual)
        (fun ⟨k, hk⟩ ↦ hpar₁ ⟨-k, by linarith⟩)
      rw [mul_neg] at hRHS0
      rw [zero_side (A : ℤ) (A₁ : ℤ) C C₁ B₁ hC₁_pos (by rw [← hA_eq, Nat.cast_mul])
        hC_eq hparity hpar₁, hRHS0, mul_zero]
  · have vanish_of_not_dvd {X : ℤ} {Y : ℕ} {Z : ℤ} (hpar : 2 ∣ X * (Y : ℤ) + Z) (hY : 0 < Y)
        (hgX : g ∣ X.natAbs) (hgY : g ∣ Y) (hndZ : ¬ (g : ℤ) ∣ Z) :
        halfPeriodGaussSum X Z Y = 0 := by
      have h4 := four_mul_halfPeriodGaussSum X Z Y hpar
      have hndvd : ¬ ((Nat.gcd (2 * X).natAbs (4 * (Y : ℤ)).natAbs : ℤ) ∣ 2 * Z) := fun hdvd ↦ by
        obtain ⟨x₀, hx₀⟩ := hgX; obtain ⟨y₀, hy₀⟩ := hgY
        have h2g : 2 * g ∣ Nat.gcd (2 * X).natAbs (4 * (Y : ℤ)).natAbs := Nat.dvd_gcd
          (by rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, hx₀]; exact ⟨x₀, by ring⟩)
          (by rw [Int.natAbs_mul, Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 from rfl, hy₀]
              exact ⟨2 * y₀, by ring⟩)
        obtain ⟨q, hq⟩ := (Int.natCast_dvd_natCast.mpr h2g).trans hdvd
        exact hndZ ⟨q, by push_cast at hq; linarith⟩
      rw [genQuadGaussSum_eq_zero_of_not_dvd (by positivity) hndvd] at h4
      linear_combination (1 / 4 : ℂ) * h4
    rw [vanish_of_not_dvd hparity hC (by simpa using Nat.gcd_dvd_left A C)
        (Nat.gcd_dvd_right A C) hgB,
      vanish_of_not_dvd hparity_dual hA (by simpa using Nat.gcd_dvd_right A C)
        (Nat.gcd_dvd_left A C) (fun h ↦ hgB (dvd_neg.mp h)), mul_zero]

/-- **Even-modulus Landsberg–Schaar reciprocity**: for positive integers $a, c > 0$ with $2 \mid c$
and every $b \in \mathbb{Z}$, $G(a, b, c) = \sqrt{c / (2 a)}\,e^{\pi i / 4}\,
e^{-2\pi i b^2 / (4 a c)}\,G(-c / 2, -b, 2 a)$. -/
theorem genQuadGaussSum_landsberg_schaar_even {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hc2 : 2 ∣ c) (b : ℤ) :
    genQuadGaussSum (a : ℤ) b (c : ℤ) =
      (Real.sqrt ((c : ℝ) / (2 * (a : ℝ))) : ℂ) * exp (π * I / 4) *
        exp (-(2 * π * I * (b : ℂ) ^ 2 / (4 * (a : ℂ) * (c : ℂ)))) *
        genQuadGaussSum (-((c : ℤ) / 2)) (-b) (2 * (a : ℤ)) := by
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hls := halfPeriodGaussSum_landsberg_schaar (Nat.mul_pos zero_lt_two ha) hc
    (⟨(a : ℤ) * (c : ℤ) + b, by push_cast; ring⟩ : 2 ∣ ((2 * a : ℕ) : ℤ) * (c : ℤ) + 2 * b)
  obtain ⟨c₀, hc₀⟩ := hc2
  rw [show halfPeriodGaussSum ((2 * a : ℕ) : ℤ) (2 * b) c = genQuadGaussSum (a : ℤ) b (c : ℤ) by
      rw [show ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) by push_cast; rfl, halfPeriodGaussSum_two_mul],
    show halfPeriodGaussSum (-(c : ℤ)) (-(2 * b)) (2 * a) =
        genQuadGaussSum (-((c : ℤ) / 2)) (-b) (2 * (a : ℤ)) by
      rw [show -(c : ℤ) = 2 * -((c : ℤ) / 2) by omega, show -(2 * b) = 2 * (-b) by ring,
        halfPeriodGaussSum_two_mul, show ((2 * a : ℕ) : ℤ) = 2 * (a : ℤ) by push_cast; rfl],
    Nat.cast_mul, Nat.cast_ofNat] at hls
  rw [hls]; congr 2; congr 1; congr 1; push_cast; field_simp

/-- **Even-modulus Landsberg–Schaar reciprocity (`modAddExp` form)**: for positive integers
$a, c > 0$ ($2 \mid c$) and $b \in \mathbb{Z}$,
$G(a, b, c) = \sqrt{c / (2 a)}\,e^{\pi i / 4}\,e_{4 a c}(-b^2)\,G(-c / 2, -b, 2 a)$. -/
theorem genQuadGaussSum_landsberg_schaar_even_modAddExp {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hc2 : 2 ∣ c) (b : ℤ) :
    genQuadGaussSum (a : ℤ) b (c : ℤ) =
      (Real.sqrt ((c : ℝ) / (2 * (a : ℝ))) : ℂ) * exp (π * I / 4) *
        modAddExp (4 * (a : ℤ) * (c : ℤ)) (-(b ^ 2)) *
        genQuadGaussSum (-((c : ℤ) / 2)) (-b) (2 * (a : ℤ)) := by
  rw [genQuadGaussSum_landsberg_schaar_even ha hc hc2 b, modAddExp_def]
  congr 2; congr 1; push_cast; ring

end GaussSum
