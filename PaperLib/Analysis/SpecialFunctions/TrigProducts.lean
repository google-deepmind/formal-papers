module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Gradshteyn--Ryzhik Trigonometric Product Factorizations

Finite trigonometric product factorizations for `Real.sin (2 * M * t)`, `Real.cos (2 * r * t)`,
and `Real.cos ((2 * r + 1) * t)` derived from root factorizations of Chebyshev polynomials
`Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` evaluated at `Real.sin t`.

## Main declarations

* `PaperLib.Real.sin_two_mul_eq_prod`: product factorization of `Real.sin (2 * M * t)` for all
  `M : ℕ`.
* `PaperLib.Real.cos_two_mul_eq_prod`: product factorization of `Real.cos (2 * r * t)` for all
  `r : ℕ`.
* `PaperLib.Real.cos_two_mul_add_one_eq_prod`: product factorization of
  `Real.cos ((2 * r + 1) * t)` for all `r : ℕ`.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Polynomial.Chebyshev Finset

namespace PaperLib.Real

private lemma poly_eq_C_leadingCoeff_mul_prod_X_sq_sub {p : ℝ[X]} {r : ℕ} {f : ℕ → ℝ}
    (hp : p ≠ 0) (hdeg : p.natDegree = 2 * r) (hf_pos : ∀ k ∈ Icc 1 r, 0 < f k)
    (hf_inj : Set.InjOn f (Icc 1 r))
    (hroot : ∀ k ∈ Icc 1 r, p.IsRoot (f k) ∧ p.IsRoot (-f k)) :
    p = C p.leadingCoeff * ∏ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2)) := by
  classical
  let sPos : Finset ℝ := (Icc 1 r).image f
  let sNeg : Finset ℝ := (Icc 1 r).image (fun k ↦ -f k)
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨k2, hk2, hk2eq⟩ := Finset.mem_image.mp hx2
    have h1 := hf_pos k1 hk1
    have h2 := hf_pos k2 hk2
    linarith
  have hdvd : (∏ x ∈ sPos ∪ sNeg, (X - C x)) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro x _ y _ hxy
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))
    · intro x hx
      rw [Polynomial.dvd_iff_isRoot]
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact (hroot k hk).1
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        exact (hroot k hk).2
  have hprod_eq :
      (∏ x ∈ sPos ∪ sNeg, (X - C x)) = ∏ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2)) := by
    rw [Finset.prod_union hdisj, Finset.prod_image (by
      intro a ha b hb hab
      exact hf_inj ha hb hab), Finset.prod_image (by
      intro a ha b hb hab
      exact hf_inj ha hb (neg_inj.mp hab)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_neg, map_pow]
    ring
  rw [hprod_eq] at hdvd
  let Q : ℝ[X] := ∏ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2))
  have hQ_monic : Q.Monic := by
    refine Polynomial.monic_prod_of_monic _ _ fun k _ ↦ ?_
    exact Polynomial.monic_X_pow_sub_C _ (by decide)
  have hQ_deg : Q.natDegree = 2 * r := by
    have hne : ∀ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2) : ℝ[X]) ≠ 0 := fun k _ ↦
      (Polynomial.monic_X_pow_sub_C _ (by decide)).ne_zero
    rw [Polynomial.natDegree_prod _ _ hne]
    have hterm : ∀ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2)).natDegree = 2 := fun k _ ↦
      Polynomial.natDegree_X_pow_sub_C (n := 2) (f k ^ 2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  obtain ⟨R, hpR⟩ := hdvd
  have hR_ne : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hpR
    exact hp hpR
  have hR_deg : R.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne
    rw [← hpR, hdeg, hQ_deg] at hmul
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hpR
  have hlead : p.leadingCoeff = R.coeff 0 := by
    rw [hpR, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul, Polynomial.leadingCoeff_C]
  calc
    p = Q * C (R.coeff 0) := hpR
    _ = C (R.coeff 0) * Q := mul_comm _ _
    _ = C p.leadingCoeff * Q := by rw [← hlead]

private lemma prod_X_sq_sub_eval_eq {r : ℕ} {f : ℕ → ℝ} (hf_ne : ∀ k ∈ Icc 1 r, f k ≠ 0)
    (x : ℝ) :
    (∏ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2))).eval x =
      (-1 : ℝ) ^ r * (∏ k ∈ Icc 1 r, f k ^ 2) *
        ∏ k ∈ Icc 1 r, (1 - x ^ 2 / f k ^ 2) := by
  have hterm : ∀ k ∈ Icc 1 r,
      (X ^ 2 - C (f k ^ 2)).eval x = (-1 : ℝ) * f k ^ 2 * (1 - x ^ 2 / f k ^ 2) := by
    intro k hk
    have hfk : f k ≠ 0 := hf_ne k hk
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    field_simp [hfk]
    ring
  rw [Polynomial.eval_prod, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : r + 1 - 1 = r := by omega
  rw [hcard]

private lemma neg_one_pow_cancel {a b : ℝ} (m : ℕ) (h : (-1 : ℝ) ^ m * a = (-1 : ℝ) ^ m * b) :
    a = b :=
  mul_left_cancel₀ (pow_ne_zero m (by norm_num)) h

private lemma prod_const_from_eval_zero {p : ℝ[X]} {r : ℕ} {L : ℝ} {f : ℕ → ℝ}
    (hf_ne : ∀ k ∈ Icc 1 r, f k ≠ 0) (hp0 : p.eval 0 = (-1 : ℝ) ^ r)
    (hfac : p = C L * ∏ k ∈ Icc 1 r, (X ^ 2 - C (f k ^ 2))) :
    L * ∏ k ∈ Icc 1 r, f k ^ 2 = 1 := by
  have hev0 := congr_arg (fun g : ℝ[X] ↦ g.eval 0) hfac
  rw [hp0, eval_mul, eval_C, prod_X_sq_sub_eval_eq hf_ne 0] at hev0
  have hzero : ∏ k ∈ Icc 1 r, (1 - (0 : ℝ) ^ 2 / f k ^ 2) = 1 :=
    Finset.prod_eq_one fun k _ ↦ by rw [zero_pow two_ne_zero, zero_div, sub_zero]
  rw [hzero, mul_one] at hev0
  have heq : (-1 : ℝ) ^ r * 1 = (-1 : ℝ) ^ r * (L * ∏ k ∈ Icc 1 r, f k ^ 2) := by
    rw [mul_one]
    exact hev0.trans (mul_left_comm L ((-1 : ℝ) ^ r) (∏ k ∈ Icc 1 r, f k ^ 2))
  exact (neg_one_pow_cancel r heq).symm

private lemma sin_linear_pos_and_injOn {r : ℕ} {a b d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hangle : ∀ k ∈ Icc 1 r, (a * (k : ℝ) + b) * Real.pi / d ∈ Set.Ioo 0 (Real.pi / 2)) :
    (∀ k ∈ Icc 1 r, 0 < Real.sin ((a * (k : ℝ) + b) * Real.pi / d)) ∧
      Set.InjOn (fun k : ℕ ↦ Real.sin ((a * (k : ℝ) + b) * Real.pi / d)) (Icc 1 r) := by
  refine ⟨fun k hk ↦ ?_, fun k1 hk1 k2 hk2 heq ↦ ?_⟩
  · have ha1 := hangle k hk
    exact Real.sin_pos_of_pos_of_lt_pi ha1.1 (by linarith [ha1.2, Real.pi_pos])
  · have ha1 := hangle k1 hk1
    have ha2 := hangle k2 hk2
    have hsin := Real.injOn_sin ⟨by linarith [ha1.1, Real.pi_pos], ha1.2.le⟩
      ⟨by linarith [ha2.1, Real.pi_pos], ha2.2.le⟩ heq
    have hmul : (a * (k1 : ℝ) + b) * Real.pi = (a * (k2 : ℝ) + b) * Real.pi :=
      (div_left_inj₀ hd).mp hsin
    have hlin : a * (k1 : ℝ) + b = a * (k2 : ℝ) + b :=
      (mul_left_inj' Real.pi_ne_zero).mp hmul
    exact Nat.cast_injective ((mul_right_inj' ha).mp (by linarith))

/-- Gradshteyn--Ryzhik product factorization of `sin (2 * M * t)` for all `M : ℕ`. -/
theorem sin_two_mul_eq_prod (M : ℕ) (t : ℝ) :
    Real.sin (2 * (M : ℝ) * t) =
      2 * (M : ℝ) * Real.sin t * Real.cos t *
        ∏ k ∈ Finset.Icc 1 (M - 1),
          (1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (M : ℝ))) ^ 2) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  let r : ℕ := M - 1
  let f : ℕ → ℝ := fun k ↦ Real.sin ((1 * (k : ℝ) + 0) * Real.pi / (2 * (M : ℝ)))
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hf_angle : ∀ k ∈ Finset.Icc 1 r,
      (1 * (k : ℝ) + 0) * Real.pi / (2 * (M : ℝ)) ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
    refine ⟨div_pos (mul_pos (by linarith) Real.pi_pos) (by positivity), ?_⟩
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    have hklt : (k : ℝ) < (M : ℝ) := by exact_mod_cast show k < M by omega
    nlinarith [Real.pi_pos]
  obtain ⟨hf_pos, hf_inj⟩ := sin_linear_pos_and_injOn one_ne_zero (by positivity) hf_angle
  have hf_eq : ∀ k, f k = Real.sin ((k : ℝ) * Real.pi / (2 * (M : ℝ))) := fun k ↦ by
    dsimp [f]
    ring_nf
  let p : ℝ[X] := U ℝ (2 * M - 1 : ℕ)
  have hp_ne : p ≠ 0 := by
    dsimp [p]
    exact U_ne_zero ℝ (2 * M - 1 : ℕ) (by omega)
  have hp_deg : p.natDegree = 2 * M - 1 := natDegree_U_natCast ℝ (2 * M - 1)
  have hp_lead : p.leadingCoeff = 2 ^ (2 * M - 1) := leadingCoeff_U_natCast ℝ (2 * M - 1)
  have hp_root_zero : p.IsRoot 0 := by
    dsimp [p, Polynomial.IsRoot]
    rw [show ((2 * M - 1 : ℕ) : ℤ) = (2 * (M : ℤ) - 1) by omega]
    exact U_eval_zero_of_odd ℝ ⟨(M : ℤ) - 1, by ring⟩
  have hX_dvd : X ∣ p := by
    have hdvd := Polynomial.dvd_iff_isRoot.mpr hp_root_zero
    rwa [map_zero, sub_zero] at hdvd
  obtain ⟨q, hpq⟩ := hX_dvd
  have hq_ne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hpq
    exact hp_ne hpq
  have hq_deg : q.natDegree = 2 * r := by
    have hmul := Polynomial.natDegree_mul Polynomial.X_ne_zero hq_ne
    rw [← hpq, hp_deg, Polynomial.natDegree_X] at hmul
    omega
  have hq_lead : q.leadingCoeff = 2 ^ (2 * M - 1) := by
    have h := congr_arg Polynomial.leadingCoeff hpq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hp_lead] at h
    exact h.symm
  have hq_roots : ∀ k ∈ Finset.Icc 1 r, q.IsRoot (f k) ∧ q.IsRoot (-f k) := by
    intro k hk
    have hfk_ne : f k ≠ 0 := (hf_pos k hk).ne'
    have hUeval : ∀ s : ℝ, s = 1 ∨ s = -1 → p.eval (s * f k) = 0 := by
      intro s hs
      dsimp [p]
      have harg : s * f k =
          Real.cos (Real.pi / 2 - s * ((k : ℝ) * Real.pi / (2 * (M : ℝ)))) := by
        rw [Real.cos_pi_div_two_sub, hf_eq]
        rcases hs with rfl | rfl
        · simp
        · simp [Real.sin_neg]
      have hsin_pos :
          0 < Real.sin (Real.pi / 2 - s * ((k : ℝ) * Real.pi / (2 * (M : ℝ)))) := by
        have ha := hf_angle k hk
        simp only [one_mul, add_zero] at ha
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · rcases hs with rfl | rfl <;> linarith [ha.1, ha.2, Real.pi_pos]
        · rcases hs with rfl | rfl <;> linarith [ha.1, ha.2, Real.pi_pos]
      suffices hmul : p.eval (s * f k) *
          Real.sin (Real.pi / 2 - s * ((k : ℝ) * Real.pi / (2 * (M : ℝ)))) = 0 from
        (mul_eq_zero.mp hmul).resolve_right hsin_pos.ne'
      rw [harg]
      have hU := U_real_cos (Real.pi / 2 - s * ((k : ℝ) * Real.pi / (2 * (M : ℝ))))
        (2 * M - 1 : ℕ)
      have h2M : (((2 * M - 1 : ℕ) : ℤ) + 1 : ℝ) = 2 * (M : ℝ) := by
        exact_mod_cast show 2 * M - 1 + 1 = 2 * M by omega
      change (U ℝ ((2 * M - 1 : ℕ) : ℤ)).eval _ * _ = _
      rw [hU, h2M]
      have hmul_arg : 2 * (M : ℝ) * (Real.pi / 2 - s * ((k : ℝ) * Real.pi / (2 * (M : ℝ)))) =
          (M : ℝ) * Real.pi - s * (k : ℝ) * Real.pi := by
        have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
        field_simp [hMne]
      rw [hmul_arg, Real.sin_eq_zero_iff]
      rcases hs with rfl | rfl
      · refine ⟨(M : ℤ) - k, ?_⟩; push_cast; ring
      · refine ⟨(M : ℤ) + k, ?_⟩; push_cast; ring
    have hp1 := hUeval 1 (Or.inl rfl)
    have hp2 := hUeval (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul] at hp1 hp2
    have hq1 : X.eval (f k) * q.eval (f k) = 0 := by
      simpa only [hpq, eval_mul] using hp1
    have hq2 : X.eval (-f k) * q.eval (-f k) = 0 := by
      simpa only [hpq, eval_mul] using hp2
    rw [eval_X] at hq1 hq2
    exact ⟨(mul_eq_zero.mp hq1).resolve_left hfk_ne,
      (mul_eq_zero.mp hq2).resolve_left (neg_ne_zero.mpr hfk_ne)⟩
  have hq_fac := poly_eq_C_leadingCoeff_mul_prod_X_sq_sub hq_ne hq_deg hf_pos hf_inj hq_roots
  have hp_fac : p = C (2 ^ (2 * M - 1)) * X * ∏ k ∈ Finset.Icc 1 r, (X ^ 2 - C (f k ^ 2)) := by
    calc
      p = X * q := hpq
      _ = X * (C (2 ^ (2 * M - 1)) * ∏ k ∈ Finset.Icc 1 r, (X ^ 2 - C (f k ^ 2))) := by
        rw [hq_fac, hq_lead]
      _ = C (2 ^ (2 * M - 1)) * X * ∏ k ∈ Finset.Icc 1 r, (X ^ 2 - C (f k ^ 2)) := by ring
  have hT2 := congr_arg (fun g : ℝ[X] ↦ g.eval 0)
    (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (2 * M : ℤ))
  have hTderiv : derivative (T ℝ (2 * M : ℤ)) = ((2 * M : ℤ) : ℝ[X]) * p := by
    rw [T_derivative_eq_U]; dsimp [p]; congr 2; omega
  have hT2deriv : derivative^[2] (T ℝ (2 * M : ℤ)) = ((2 * M : ℤ) : ℝ[X]) * derivative p := by
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hTderiv,
      derivative_mul, derivative_intCast, zero_mul, zero_add]
  have hp_deriv0 : (derivative p).eval 0 = (-1 : ℝ) ^ r * (2 * (M : ℝ)) := by
    simp only [hT2deriv, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_intCast,
      T_eval_two_mul_zero] at hT2
    have hMne : (2 * (M : ℝ)) ≠ 0 := by positivity
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_negOnePow_natCast, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_mul, zero_mul] at hT2
    have hT2' : (2 * (M : ℝ)) * (derivative p).eval 0 =
        (2 * (M : ℝ)) * ((-1 : ℝ) ^ r * (2 * (M : ℝ))) := by
      have hMsucc : M = r + 1 := by omega
      have hT2a : (2 * (M : ℝ)) * (derivative p).eval 0 =
          -((2 * (M : ℝ)) ^ 2 * (-1 : ℝ) ^ M) := by
        linarith
      rw [hT2a, hMsucc, pow_succ]
      ring
    exact mul_left_cancel₀ hMne hT2'
  have hp_deriv_fac : (derivative p).eval 0 =
      2 ^ (2 * M - 1) * ((-1 : ℝ) ^ r * ∏ k ∈ Finset.Icc 1 r, f k ^ 2) := by
    let Q : ℝ[X] := ∏ k ∈ Finset.Icc 1 r, (X ^ 2 - C (f k ^ 2))
    have hQev : Q.eval 0 = (-1 : ℝ) ^ r * ∏ k ∈ Finset.Icc 1 r, f k ^ 2 := by
      dsimp [Q]
      rw [prod_X_sq_sub_eval_eq (fun k hk ↦ (hf_pos k hk).ne') 0]
      have hzero : ∏ k ∈ Finset.Icc 1 r, (1 - (0 : ℝ) ^ 2 / f k ^ 2) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by rw [zero_pow two_ne_zero, zero_div, sub_zero]
      rw [hzero, mul_one]
    have hd : (derivative p).eval 0 = 2 ^ (2 * M - 1) * Q.eval 0 := by
      have hp_fac' : p = (C (2 ^ (2 * M - 1)) * X) * Q := hp_fac
      simp only [hp_fac', derivative_mul, derivative_C, derivative_X, mul_one, eval_add,
        eval_mul, eval_C, eval_X, mul_zero, zero_mul, add_zero, zero_add]
    rw [hd, hQev]
  have hconst : 2 ^ (2 * M - 1) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2 = 2 * (M : ℝ) := by
    have heq : (-1 : ℝ) ^ r * (2 ^ (2 * M - 1) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2) =
        (-1 : ℝ) ^ r * (2 * (M : ℝ)) := by
      rw [← hp_deriv0, hp_deriv_fac]
      ring
    exact neg_one_pow_cancel r heq
  have hU_sin : p.eval (Real.sin t) * Real.cos t = (-1 : ℝ) ^ r * Real.sin (2 * (M : ℝ) * t) := by
    have hU := U_real_cos (Real.pi / 2 - t) (2 * M - 1 : ℕ)
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hU
    change p.eval (Real.sin t) * Real.cos t = _
    dsimp [p]
    have h2M : (((2 * M - 1 : ℕ) : ℤ) + 1 : ℝ) = 2 * (M : ℝ) := by
      exact_mod_cast show 2 * M - 1 + 1 = 2 * M by omega
    rw [show ((2 * M - 1 : ℕ) : ℤ) = (2 * M - 1 : ℕ) by rfl, hU, h2M]
    have hcast : 2 * (M : ℝ) * (Real.pi / 2 - t) =
        -(2 * (M : ℝ) * t - (M : ℕ) * Real.pi) := by
      ring
    rw [hcast, Real.sin_neg, Real.sin_sub_nat_mul_pi]
    have hMsucc : M = r + 1 := by omega
    rw [hMsucc, pow_succ]
    ring
  have hprod_eval : p.eval (Real.sin t) * Real.cos t =
      (-1 : ℝ) ^ r * (2 * (M : ℝ) * Real.sin t * Real.cos t *
        ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by
    have hp_ev := congr_arg (fun g : ℝ[X] ↦ g.eval (Real.sin t)) hp_fac
    simp only [eval_mul, eval_C, eval_X] at hp_ev
    rw [hp_ev, prod_X_sq_sub_eval_eq (fun k hk ↦ (hf_pos k hk).ne') (Real.sin t)]
    calc
      (2 ^ (2 * M - 1) * Real.sin t *
          ((-1 : ℝ) ^ r * (∏ k ∈ Finset.Icc 1 r, f k ^ 2) *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2))) * Real.cos t
        = (-1 : ℝ) ^ r * ((2 ^ (2 * M - 1) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2) *
            Real.sin t * Real.cos t *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by ring
      _ = (-1 : ℝ) ^ r * (2 * (M : ℝ) * Real.sin t * Real.cos t *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by rw [hconst]
  simpa only [hf_eq] using neg_one_pow_cancel r (hU_sin.symm.trans hprod_eval)

/-- Gradshteyn--Ryzhik product factorization of `cos (2 * r * t)` for all `r : ℕ`. -/
theorem cos_two_mul_eq_prod (r : ℕ) (t : ℝ) :
    Real.cos (2 * (r : ℝ) * t) =
      ∏ k ∈ Finset.Icc 1 r,
        (1 - Real.sin t ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ))) ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  let f : ℕ → ℝ := fun k ↦ Real.sin ((2 * (k : ℝ) + (-1)) * Real.pi / (4 * (r : ℝ)))
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hf_angle : ∀ k ∈ Finset.Icc 1 r,
      (2 * (k : ℝ) + (-1)) * Real.pi / (4 * (r : ℝ)) ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkr : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk.2
    refine ⟨div_pos (mul_pos (by linarith) Real.pi_pos) (by positivity), ?_⟩
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Real.pi_pos]
  obtain ⟨hf_pos, hf_inj⟩ := sin_linear_pos_and_injOn two_ne_zero (by positivity) hf_angle
  change ∀ k ∈ Finset.Icc 1 r, 0 < f k at hf_pos
  change Set.InjOn f (Finset.Icc 1 r) at hf_inj
  have hf_eq : ∀ k, f k = Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ))) := fun k ↦ by
    dsimp [f]
    ring_nf
  let p : ℝ[X] := T ℝ (2 * (r : ℤ))
  have hp_ne : p ≠ 0 := T_ne_zero ℝ (2 * (r : ℤ))
  have hp_deg : p.natDegree = 2 * r := by
    dsimp [p]
    rw [natDegree_T]
    omega
  have hp_lead : p.leadingCoeff = 2 ^ (2 * r - 1) := by
    dsimp [p]
    rw [leadingCoeff_T]
    have hnat : (2 * (r : ℤ)).natAbs = 2 * r := by omega
    rw [hnat]
  have hp_roots : ∀ k ∈ Finset.Icc 1 r, p.IsRoot (f k) ∧ p.IsRoot (-f k) := by
    intro k hk
    have hpair : ∀ s : ℝ, s = 1 ∨ s = -1 → p.IsRoot (s * f k) := by
      intro s hs
      dsimp [p, Polynomial.IsRoot]
      have harg : s * f k =
          Real.cos (Real.pi / 2 - s * ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ)))) := by
        rw [Real.cos_pi_div_two_sub, hf_eq]
        rcases hs with rfl | rfl
        · simp
        · simp [Real.sin_neg]
      rw [harg, T_real_cos, Real.cos_eq_zero_iff]
      have hrne : (r : ℝ) ≠ 0 := hrpos.ne'
      rcases hs with rfl | rfl
      · refine ⟨(r : ℤ) - k, ?_⟩; push_cast; field_simp [hrne]; ring
      · refine ⟨(r : ℤ) + k - 1, ?_⟩; push_cast; field_simp [hrne]; ring
    have hr1 := hpair 1 (Or.inl rfl)
    have hr2 := hpair (-1) (Or.inr rfl)
    simpa only [one_mul, neg_one_mul] using And.intro hr1 hr2
  have hp_fac := poly_eq_C_leadingCoeff_mul_prod_X_sq_sub hp_ne hp_deg hf_pos hf_inj hp_roots
  rw [hp_lead] at hp_fac
  have hp_zero : p.eval 0 = (-1 : ℝ) ^ r := by
    dsimp [p]
    rw [T_eval_two_mul_zero, Int.cast_negOnePow_natCast]
  have hconst : 2 ^ (2 * r - 1) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2 = 1 :=
    prod_const_from_eval_zero (fun k hk ↦ (hf_pos k hk).ne') hp_zero hp_fac
  have hT_cos : p.eval (Real.sin t) = (-1 : ℝ) ^ r * Real.cos (2 * (r : ℝ) * t) := by
    dsimp [p]
    rw [← Real.cos_pi_div_two_sub, T_real_cos]
    have harg : ((2 * (r : ℤ) : ℤ) : ℝ) * (Real.pi / 2 - t) =
        (r : ℕ) * Real.pi - 2 * (r : ℝ) * t := by
      push_cast
      ring
    rw [harg, ← Real.cos_neg, neg_sub, Real.cos_sub_nat_mul_pi]
  have hp_ev := congr_arg (fun g : ℝ[X] ↦ g.eval (Real.sin t)) hp_fac
  rw [hT_cos, eval_mul, eval_C,
    prod_X_sq_sub_eval_eq (fun k hk ↦ (hf_pos k hk).ne') (Real.sin t)] at hp_ev
  have hp_ev' : (-1 : ℝ) ^ r * Real.cos (2 * (r : ℝ) * t) =
      (-1 : ℝ) ^ r * ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2) := by
    calc
      (-1 : ℝ) ^ r * Real.cos (2 * (r : ℝ) * t)
        = 2 ^ (2 * r - 1) * ((-1 : ℝ) ^ r * (∏ k ∈ Finset.Icc 1 r, f k ^ 2) *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := hp_ev
      _ = (-1 : ℝ) ^ r * ((2 ^ (2 * r - 1) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2) *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by ring
      _ = (-1 : ℝ) ^ r * ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2) := by
        rw [hconst, one_mul]
  simpa only [hf_eq] using neg_one_pow_cancel r hp_ev'

/-- Gradshteyn--Ryzhik product factorization of `cos ((2 * r + 1) * t)` for all `r : ℕ`. -/
theorem cos_two_mul_add_one_eq_prod (r : ℕ) (t : ℝ) :
    Real.cos ((2 * (r : ℝ) + 1) * t) =
      Real.cos t * ∏ k ∈ Finset.Icc 1 r,
        (1 - Real.sin t ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2)) ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  let f : ℕ → ℝ := fun k ↦ Real.sin ((2 * (k : ℝ) + (-1)) * Real.pi / (4 * (r : ℝ) + 2))
  have hrpos : (0 : ℝ) < (4 * (r : ℝ) + 2) := by positivity
  have hf_angle : ∀ k ∈ Finset.Icc 1 r,
      (2 * (k : ℝ) + (-1)) * Real.pi / (4 * (r : ℝ) + 2) ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkr : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk.2
    refine ⟨div_pos (mul_pos (by linarith) Real.pi_pos) hrpos, ?_⟩
    rw [div_lt_div_iff₀ hrpos zero_lt_two]
    nlinarith [Real.pi_pos]
  obtain ⟨hf_pos, hf_inj⟩ := sin_linear_pos_and_injOn two_ne_zero hrpos.ne' hf_angle
  change ∀ k ∈ Finset.Icc 1 r, 0 < f k at hf_pos
  change Set.InjOn f (Finset.Icc 1 r) at hf_inj
  have hf_eq : ∀ k, f k = Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2)) := fun k ↦ by
    dsimp [f]
    ring_nf
  let p : ℝ[X] := U ℝ (2 * (r : ℤ))
  have hp_ne : p ≠ 0 := by
    dsimp [p]
    exact U_ne_zero ℝ (2 * (r : ℤ)) (by omega)
  have hp_deg : p.natDegree = 2 * r := by
    dsimp [p]
    rw [show (2 * (r : ℤ) : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, natDegree_U_natCast]
  have hp_lead : p.leadingCoeff = 2 ^ (2 * r) := by
    dsimp [p]
    rw [show (2 * (r : ℤ) : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, leadingCoeff_U_natCast]
  have hp_roots : ∀ k ∈ Finset.Icc 1 r, p.IsRoot (f k) ∧ p.IsRoot (-f k) := by
    intro k hk
    have hpair : ∀ s : ℝ, s = 1 ∨ s = -1 → p.IsRoot (s * f k) := by
      intro s hs
      dsimp [p, Polynomial.IsRoot]
      have harg : s * f k =
          Real.cos (Real.pi / 2 - s * ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2))) := by
        rw [Real.cos_pi_div_two_sub, hf_eq]
        rcases hs with rfl | rfl
        · simp
        · simp [Real.sin_neg]
      have hsin_pos :
          0 < Real.sin (Real.pi / 2 - s * ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2))) := by
        have ha := hf_angle k hk
        have heq : (2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2) =
            (2 * (k : ℝ) + (-1)) * Real.pi / (4 * (r : ℝ) + 2) := by ring
        rw [heq]
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · rcases hs with rfl | rfl <;> linarith [ha.1, ha.2, Real.pi_pos]
        · rcases hs with rfl | rfl <;> linarith [ha.1, ha.2, Real.pi_pos]
      suffices hmul : p.eval (s * f k) *
          Real.sin (Real.pi / 2 - s * ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2))) = 0 from
        (mul_eq_zero.mp hmul).resolve_right hsin_pos.ne'
      rw [harg, U_real_cos]
      have hmul_arg :
          (((2 * (r : ℤ) : ℤ) : ℝ) + 1) *
            (Real.pi / 2 - s * ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2))) =
            ((r : ℤ) : ℝ) * Real.pi + Real.pi / 2 -
              s * (2 * (k : ℝ) - 1) * Real.pi / 2 := by
        have hden : (4 * (r : ℝ) + 2) ≠ 0 := hrpos.ne'
        push_cast
        field_simp [hden]
        ring
      rw [hmul_arg, Real.sin_eq_zero_iff]
      rcases hs with rfl | rfl
      · refine ⟨(r : ℤ) - k + 1, ?_⟩; push_cast; ring
      · refine ⟨(r : ℤ) + k, ?_⟩; push_cast; ring
    have hr1 := hpair 1 (Or.inl rfl)
    have hr2 := hpair (-1) (Or.inr rfl)
    simpa only [one_mul, neg_one_mul] using And.intro hr1 hr2
  have hp_fac := poly_eq_C_leadingCoeff_mul_prod_X_sq_sub hp_ne hp_deg hf_pos hf_inj hp_roots
  rw [hp_lead] at hp_fac
  have hp_zero : p.eval 0 = (-1 : ℝ) ^ r := by
    dsimp [p]
    rw [U_eval_two_mul_zero, Int.cast_negOnePow_natCast]
  have hconst : 2 ^ (2 * r) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2 = 1 :=
    prod_const_from_eval_zero (fun k hk ↦ (hf_pos k hk).ne') hp_zero hp_fac
  have hU_cos : p.eval (Real.sin t) * Real.cos t =
      (-1 : ℝ) ^ r * Real.cos ((2 * (r : ℝ) + 1) * t) := by
    dsimp [p]
    have hU := U_real_cos (Real.pi / 2 - t) (2 * (r : ℤ))
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hU
    rw [hU]
    have harg : (((2 * (r : ℤ) : ℤ) : ℝ) + 1) * (Real.pi / 2 - t) =
        Real.pi / 2 - (2 * (r : ℝ) + 1) * t + (r : ℕ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]
  have hp_ev := congr_arg (fun g : ℝ[X] ↦ g.eval (Real.sin t) * Real.cos t) hp_fac
  rw [hU_cos, eval_mul, eval_C,
    prod_X_sq_sub_eval_eq (fun k hk ↦ (hf_pos k hk).ne') (Real.sin t)] at hp_ev
  have hp_ev' : (-1 : ℝ) ^ r * Real.cos ((2 * (r : ℝ) + 1) * t) =
      (-1 : ℝ) ^ r * (Real.cos t * ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by
    calc
      (-1 : ℝ) ^ r * Real.cos ((2 * (r : ℝ) + 1) * t)
        = 2 ^ (2 * r) * ((-1 : ℝ) ^ r * (∏ k ∈ Finset.Icc 1 r, f k ^ 2) *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) * Real.cos t := hp_ev
      _ = (-1 : ℝ) ^ r * ((2 ^ (2 * r) * ∏ k ∈ Finset.Icc 1 r, f k ^ 2) * Real.cos t *
            ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by ring
      _ = (-1 : ℝ) ^ r * (Real.cos t * ∏ k ∈ Finset.Icc 1 r, (1 - Real.sin t ^ 2 / f k ^ 2)) := by
        rw [hconst, one_mul]
  simpa only [hf_eq] using neg_one_pow_cancel r hp_ev'

end PaperLib.Real

namespace Real

/-- Backwards-compatible alias for `PaperLib.Real.sin_two_mul_eq_prod`. -/
theorem sin_two_mul_eq_prod (M : ℕ) (hM : 1 ≤ M) (t : ℝ) :
    Real.sin (2 * (M : ℝ) * t) =
      2 * (M : ℝ) * Real.sin t * Real.cos t *
        ∏ k ∈ Finset.Icc 1 (M - 1),
          (1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (M : ℝ))) ^ 2) :=
  (fun _ ↦ PaperLib.Real.sin_two_mul_eq_prod M t) hM

/-- Backwards-compatible alias for `PaperLib.Real.cos_two_mul_eq_prod`. -/
theorem cos_two_mul_eq_prod (r : ℕ) (t : ℝ) :
    Real.cos (2 * (r : ℝ) * t) =
      ∏ k ∈ Finset.Icc 1 r,
        (1 - Real.sin t ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ))) ^ 2) :=
  PaperLib.Real.cos_two_mul_eq_prod r t

/-- Backwards-compatible alias for `PaperLib.Real.cos_two_mul_add_one_eq_prod`. -/
theorem cos_two_mul_add_one_eq_prod (r : ℕ) (t : ℝ) :
    Real.cos ((2 * (r : ℝ) + 1) * t) =
      Real.cos t * ∏ k ∈ Finset.Icc 1 r,
        (1 - Real.sin t ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (4 * (r : ℝ) + 2)) ^ 2) :=
  PaperLib.Real.cos_two_mul_add_one_eq_prod r t

end Real
