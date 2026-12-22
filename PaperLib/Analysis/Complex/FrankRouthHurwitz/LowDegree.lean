/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Algorithm
public import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Real-Polynomial Frank Reduction and Low-Degree Routh–Hurwitz Criteria

Real-coefficient specializations of `Polynomial.frankPolyPair` and `Polynomial.frankElim`, explicit
division-free complex Routh–Hurwitz criteria in degrees `2`, `3`, and `4`, recovery of the classical
real Routh–Hurwitz criteria in degrees `2`, `3`, and `4`, and non-vacuity and sharpness witnesses.

## Main declarations

* `Polynomial.coeff_frankPolyPair_map_real_fst`, `Polynomial.coeff_frankPolyPair_map_real_snd`,
  `Polynomial.frankPolyPair_map_real_comp_neg_X_fst`,
  `Polynomial.frankPolyPair_map_real_comp_neg_X_snd`, `Polynomial.frankLeadCoeff_map_real`,
  `Polynomial.exists_frankElim_map_real`: parity, reflection, and closedness of Frank's reduction
  on real polynomials `p.map (algebraMap ℝ ℂ)`.
* `Polynomial.isComplexHurwitzStable_quadratic_iff`,
  `Polynomial.isHurwitzStable_quadratic_iff`: explicit degree-`2` complex and real criteria.
* `Polynomial.isComplexHurwitzStable_cubic_iff`,
  `Polynomial.isHurwitzStable_cubic_iff`: explicit degree-`3` complex and real criteria.
* `Polynomial.quarticBeta`, `Polynomial.quarticEps`, `Polynomial.quarticGamma`,
  `Polynomial.quarticEta`, `Polynomial.quarticDelta`: explicit degree-`4` Frank determinants and
  their vanishing-imaginary-part formulas.
* `Polynomial.isComplexHurwitzStable_quartic_iff`,
  `Polynomial.isHurwitzStable_quartic_iff`: explicit degree-`4` complex and real criteria.
* `Polynomial.exists_lowDegree_hurwitz_witnesses`: positive and sharpness witnesses for degrees
  `2`, `3`, and `4`.

## References

* Anthony Hastir, Riccardo Muolo, *A generalized Routh-Hurwitz criterion for the stability
  analysis of polynomials with complex coefficients: application to the PI-control of vibrating
  structures*, arXiv:2307.02823 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section RealFrankReduction

private lemma complex_ofReal_mul_neg_I_pow_cases (x : ℝ) (m : ℕ) :
    ((x : ℂ) * (-Complex.I) ^ m).re =
      (if m % 2 = 0 then (-1 : ℝ) ^ (m / 2) * x else 0) ∧
    -((x : ℂ) * (-Complex.I) ^ m).im =
      (if m % 2 = 1 then (-1 : ℝ) ^ (m / 2) * x else 0) := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hmod : (2 * r) % 2 = 0 := by omega
    have hdiv : (2 * r) / 2 = r := by omega
    have hpow : (-Complex.I) ^ (2 * r) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
      rw [pow_mul, neg_sq, Complex.I_sq]; norm_cast
    rw [hmod, hdiv, hpow, ite_eq_left rfl, ite_eq_right (by omega), ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero]
    exact ⟨mul_comm _ _, rfl⟩
  · have hmod : (2 * r + 1) % 2 = 1 := by omega
    have hdiv : (2 * r + 1) / 2 = r := by omega
    have hpow : (-Complex.I) ^ (2 * r + 1) = (((-1 : ℝ) ^ r : ℝ) : ℂ) * (-Complex.I) := by
      rw [pow_succ, pow_mul, neg_sq, Complex.I_sq]; norm_cast
    rw [hmod, hdiv, hpow, ite_eq_right (by omega), ite_eq_left rfl, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im]
    exact ⟨by ring, by ring⟩

/-- Explicit coefficient formula for `(frankPolyPair (p.map (algebraMap ℝ ℂ))).1`. -/
theorem coeff_frankPolyPair_map_real_fst (p : ℝ[X]) (k : ℕ) :
    (frankPolyPair (p.map (algebraMap ℝ ℂ))).1.coeff k =
      if k ≤ p.natDegree ∧ (p.natDegree - k) % 2 = 0 then
        (-1) ^ ((p.natDegree - k) / 2) * p.coeff k
      else 0 := by
  rw [coeff_frankPolyPair_fst, natDegree_map_eq_of_injective Complex.ofReal_injective, coeff_map,
    Complex.coe_algebraMap]
  by_cases hkn : k ≤ p.natDegree
  · have hre := (complex_ofReal_mul_neg_I_pow_cases (p.coeff k) (p.natDegree - k)).1
    rw [ite_eq_left hkn, hre]
    rcases Nat.mod_two_eq_zero_or_one (p.natDegree - k) with hmod | hmod
    · rw [ite_eq_left hmod, ite_eq_left ⟨hkn, hmod⟩]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hkn, ite_eq_right (by omega)]

/-- Explicit coefficient formula for `(frankPolyPair (p.map (algebraMap ℝ ℂ))).2`. -/
theorem coeff_frankPolyPair_map_real_snd (p : ℝ[X]) (k : ℕ) :
    (frankPolyPair (p.map (algebraMap ℝ ℂ))).2.coeff k =
      if k ≤ p.natDegree ∧ (p.natDegree - k) % 2 = 1 then
        (-1) ^ ((p.natDegree - k) / 2) * p.coeff k
      else 0 := by
  rw [coeff_frankPolyPair_snd, natDegree_map_eq_of_injective Complex.ofReal_injective, coeff_map,
    Complex.coe_algebraMap]
  by_cases hkn : k ≤ p.natDegree
  · have him := (complex_ofReal_mul_neg_I_pow_cases (p.coeff k) (p.natDegree - k)).2
    rw [ite_eq_left hkn, him]
    rcases Nat.mod_two_eq_zero_or_one (p.natDegree - k) with hmod | hmod
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left hmod, ite_eq_left ⟨hkn, hmod⟩]
  · rw [ite_eq_right hkn, ite_eq_right (by omega)]

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk; ring
    · rw [mul_zero]

private lemma neg_one_pow_eq_of_parity_sub {n k : ℕ} (hk : k ≤ n) (hmod : (n - k) % 2 = 0) :
    (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
  obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hmod
  rw [show n = k + 2 * r by omega, pow_add, pow_mul]; norm_num

private lemma neg_one_pow_eq_neg_of_parity_sub {n k : ℕ} (hk : k ≤ n) (hmod : (n - k) % 2 = 1) :
    (-1 : ℝ) ^ k = -((-1 : ℝ) ^ n) := by
  obtain ⟨r, hr⟩ : ∃ r, n - k = 2 * r + 1 := ⟨(n - k) / 2, by omega⟩
  rw [show n = k + 2 * r + 1 by omega, pow_add, pow_add, pow_mul]; norm_num

/-- Parity reflection of `(frankPolyPair (p.map (algebraMap ℝ ℂ))).1` under `X ↦ -X`. -/
theorem frankPolyPair_map_real_comp_neg_X_fst (p : ℝ[X]) :
    (frankPolyPair (p.map (algebraMap ℝ ℂ))).1.comp (-X) =
      C ((-1 : ℝ) ^ p.natDegree) * (frankPolyPair (p.map (algebraMap ℝ ℂ))).1 := by
  ext k; rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, coeff_comp_C_mul_X, coeff_C_mul,
    coeff_frankPolyPair_map_real_fst]
  split_ifs with hk
  · rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ k), mul_assoc, neg_one_pow_eq_of_parity_sub hk.1 hk.2,
      mul_comm ((-1 : ℝ) ^ p.natDegree)]; ring
  · ring

/-- Parity reflection of `(frankPolyPair (p.map (algebraMap ℝ ℂ))).2` under `X ↦ -X`. -/
theorem frankPolyPair_map_real_comp_neg_X_snd (p : ℝ[X]) :
    (frankPolyPair (p.map (algebraMap ℝ ℂ))).2.comp (-X) =
      -C ((-1 : ℝ) ^ p.natDegree) * (frankPolyPair (p.map (algebraMap ℝ ℂ))).2 := by
  ext k; rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, coeff_comp_C_mul_X, neg_mul, coeff_neg,
    coeff_C_mul, coeff_frankPolyPair_map_real_snd]
  split_ifs with hk
  · rw [mul_comm ((-1 : ℝ) ^ k), mul_assoc, neg_one_pow_eq_neg_of_parity_sub hk.1 hk.2]; ring
  · ring

/-- For `p : ℝ[X]` of degree `≥ 1`, `frankLeadCoeff (p.map (algebraMap ℝ ℂ))` equals
`p.coeff (p.natDegree - 1)`. -/
theorem frankLeadCoeff_map_real (p : ℝ[X]) (hn : 1 ≤ p.natDegree) :
    frankLeadCoeff (p.map (algebraMap ℝ ℂ)) = p.coeff (p.natDegree - 1) := by
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective Complex.ofReal_injective p
  rw [frankLeadCoeff_eq_re_coeff (by omega), hdeg, coeff_map, Complex.coe_algebraMap,
    Complex.ofReal_re]

private lemma comp_neg_X_mod_of_parity {Q₀ Q₁ : ℝ[X]} (hQ₁0 : Q₁ ≠ 0) {s : ℝ} (hs : s ^ 2 = 1)
    (h0 : Q₀.comp (-X) = C s * Q₀) (h1 : Q₁.comp (-X) = -C s * Q₁) :
    (Q₀ % Q₁).comp (-X) = C s * (Q₀ % Q₁) := by
  have hcs2 : C s * C s = (1 : ℝ[X]) := by rw [← C_mul, ← sq, hs, C_1]
  have hdiv : Q₀ = Q₁ * (Q₀ / Q₁) + Q₀ % Q₁ := (EuclideanDomain.div_add_mod Q₀ Q₁).symm
  have hcomp : Q₀ = -Q₁ * (Q₀ / Q₁).comp (-X) + C s * (Q₀ % Q₁).comp (-X) := by
    have hc := congrArg (fun p : ℝ[X] ↦ C s * p.comp (-X)) hdiv
    rw [add_comp, mul_comp, h0, h1, mul_add] at hc
    calc Q₀ = (C s * C s) * Q₀ := by rw [hcs2, one_mul]
      _ = C s * (C s * Q₀) := by ring
      _ = C s * ((-C s * Q₁) * (Q₀ / Q₁).comp (-X)) + C s * (Q₀ % Q₁).comp (-X) := hc
      _ = -((C s * C s) * Q₁ * (Q₀ / Q₁).comp (-X)) + C s * (Q₀ % Q₁).comp (-X) := by ring
      _ = -(Q₁ * (Q₀ / Q₁).comp (-X)) + C s * (Q₀ % Q₁).comp (-X) := by rw [hcs2, one_mul]
      _ = -Q₁ * (Q₀ / Q₁).comp (-X) + C s * (Q₀ % Q₁).comp (-X) := by ring
  have hdiff : C s * (Q₀ % Q₁).comp (-X) - Q₀ % Q₁ = Q₁ * (Q₀ / Q₁ + (Q₀ / Q₁).comp (-X)) := by
    linear_combination hdiv - hcomp
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs; exact one_ne_zero hs.symm
  have hdeg_lt : (C s * (Q₀ % Q₁).comp (-X) - Q₀ % Q₁).degree < Q₁.degree := by
    have hc1 : (C s * (Q₀ % Q₁).comp (-X)).degree < Q₁.degree := by
      by_cases hm0 : Q₀ % Q₁ = 0
      · simp only [hm0, zero_comp, mul_zero, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hQ₁0)
      · have hcomp0 : (Q₀ % Q₁).comp (-X) ≠ 0 := fun hc ↦ hm0 <| by
          have h := congrArg (fun r : ℝ[X] ↦ r.comp (-X)) hc
          simpa [comp_assoc] using h
        have hnx : (-X : ℝ[X]).natDegree = 1 := by compute_degree!
        have hnat : (C s * (Q₀ % Q₁).comp (-X)).natDegree = (Q₀ % Q₁).natDegree := by
          rw [natDegree_C_mul hs_ne, natDegree_comp, hnx, mul_one]
        rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hs_ne) hcomp0), hnat,
          ← degree_eq_natDegree hm0]
        exact degree_mod_lt Q₀ hQ₁0
    exact (degree_sub_le _ _).trans_lt (max_lt hc1 (degree_mod_lt Q₀ hQ₁0))
  have hzero : C s * (Q₀ % Q₁).comp (-X) - Q₀ % Q₁ = 0 := by
    by_contra hne
    have hmul0 : Q₀ / Q₁ + (Q₀ / Q₁).comp (-X) ≠ 0 := fun hq0 ↦
      hne (by rw [hdiff, hq0, mul_zero])
    have hge : Q₁.degree ≤ (Q₁ * (Q₀ / Q₁ + (Q₀ / Q₁).comp (-X))).degree := by
      rw [degree_mul, degree_eq_natDegree hQ₁0, degree_eq_natDegree hmul0]
      exact le_add_of_nonneg_right (by simp)
    rw [← hdiff] at hge; exact not_lt_of_ge hge hdeg_lt
  calc (Q₀ % Q₁).comp (-X) = (C s * C s) * (Q₀ % Q₁).comp (-X) := by rw [hcs2, one_mul]
    _ = C s * (C s * (Q₀ % Q₁).comp (-X)) := by rw [mul_assoc]
    _ = C s * (Q₀ % Q₁) := by rw [sub_eq_zero.mp hzero]

private lemma im_I_pow_mul_neg_I_pow_even {a b : ℕ} (h : Even (a + b)) :
    (Complex.I ^ a * (-Complex.I) ^ b).im = 0 := by
  obtain ⟨r, hr⟩ := h
  have heq : Complex.I ^ a * (-Complex.I) ^ b = ((-1 : ℝ) ^ b : ℂ) * Complex.I ^ (a + b) := by
    rw [neg_eq_neg_one_mul, mul_pow, pow_add]; push_cast; ring
  rw [heq, hr, ← two_mul, pow_mul, Complex.I_sq]; norm_cast

private lemma im_I_pow_mul_neg_I_pow_mul_I_odd {a b : ℕ} (h : Odd (a + b)) :
    (Complex.I ^ a * (-Complex.I) ^ b * Complex.I).im = 0 := by
  have heven : Even (a + 1 + b) := by
    obtain ⟨r, hr⟩ := h; exact ⟨r + 1, by omega⟩
  rw [show Complex.I ^ a * (-Complex.I) ^ b * Complex.I = Complex.I ^ (a + 1) * (-Complex.I) ^ b
    by rw [pow_succ]; ring]
  exact im_I_pow_mul_neg_I_pow_even heven

/-- Frank's elimination preserves real-coefficient polynomials: if `p : ℝ[X]` is monic of degree
`n ≥ 1` with `p.coeff (n - 1) ≠ 0`, then `frankElim (p.map (algebraMap ℝ ℂ))` is the image of a
monic real polynomial `q : ℝ[X]` of degree `n - 1`. -/
theorem exists_frankElim_map_real {p : ℝ[X]} (hp : p.Monic) (hn : 1 ≤ p.natDegree)
    (hp1 : p.coeff (p.natDegree - 1) ≠ 0) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = p.natDegree - 1 ∧
      frankElim (p.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ) := by
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hPmon : P.Monic := hp.map (algebraMap ℝ ℂ)
  have hPdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective Complex.ofReal_injective p
  have hp1_f : frankLeadCoeff P ≠ 0 := by rwa [frankLeadCoeff_map_real p hn]
  obtain ⟨hEmon, hEdeg, _⟩ := monic_natDegree_frankElim hPmon (hPdeg ▸ hn) hp1_f
  set Q₀ := (frankPolyPair P).1; set Q₁ := (frankPolyPair P).2
  set Q₂ := (frankStep Q₀ Q₁).2
  have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ hp1_f (by
    rw [frankLeadCoeff_def, ite_eq_left (by omega : 0 < P.natDegree)]; change Q₁.coeff _ = 0
    rw [h0, coeff_zero])
  have hs : ((-1 : ℝ) ^ p.natDegree) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmod := comp_neg_X_mod_of_parity hQ₁0 hs
    (frankPolyPair_map_real_comp_neg_X_fst p) (frankPolyPair_map_real_comp_neg_X_snd p)
  have hQ₂_comp : Q₂.comp (-X) = C ((-1 : ℝ) ^ p.natDegree) * Q₂ := by
    rw [show Q₂ = (frankStep Q₀ Q₁).2 from rfl, frankStep_def, neg_comp, hmod, mul_neg]
  have him_coeff : ∀ k : ℕ, ((frankElim P).coeff k).im = 0 := fun k ↦ by
    rw [frankElim_def, hPdeg, show (-C Complex.I * X : ℂ[X]) = C (-Complex.I) * X by simp,
      mul_assoc, coeff_C_mul, coeff_C_mul, coeff_comp_C_mul_X, coeff_sub, coeff_C_mul,
      coeff_map, coeff_map, Complex.coe_algebraMap]
    by_cases hk : Even (p.natDegree - 1 + k)
    · have hQ₂k : Q₂.coeff k = 0 := by
        have hck := congrArg (fun r : ℝ[X] ↦ r.coeff k) hQ₂_comp
        rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, coeff_comp_C_mul_X, coeff_C_mul] at hck
        have hpow_tot : (-1 : ℝ) ^ p.natDegree * (-1 : ℝ) ^ k = -1 := by
          rw [← pow_add, show p.natDegree + k = (p.natDegree - 1 + k) + 1 by omega, pow_succ,
            hk.neg_one_pow]; ring
        have hpar : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ p.natDegree) := by
          rcases neg_one_pow_eq_or ℝ p.natDegree with h | h <;> rw [h] at hpow_tot ⊢ <;> linarith
        rw [hpar] at hck
        have hzero : (-1 : ℝ) ^ p.natDegree * Q₂.coeff k = 0 := by linarith
        rcases neg_one_pow_eq_or ℝ p.natDegree with heq | heq
        · rwa [heq, one_mul] at hzero
        · rw [heq, neg_one_mul, neg_eq_zero] at hzero; exact hzero
      rw [hQ₂k, Complex.ofReal_zero, mul_zero, sub_zero]
      have hre : (((frankLeadCoeff P : ℝ)⁻¹ : ℂ) * (Complex.I ^ (p.natDegree - 1) *
          ((-Complex.I) ^ k * (Q₁.coeff k : ℂ)))).im =
          (frankLeadCoeff P)⁻¹ * Q₁.coeff k *
            (Complex.I ^ (p.natDegree - 1) * (-Complex.I) ^ k).im := by
        rw [show ((frankLeadCoeff P : ℝ)⁻¹ : ℂ) * (Complex.I ^ (p.natDegree - 1) *
              ((-Complex.I) ^ k * (Q₁.coeff k : ℂ))) =
              ((((frankLeadCoeff P)⁻¹ * Q₁.coeff k : ℝ) : ℂ) *
                (Complex.I ^ (p.natDegree - 1) * (-Complex.I) ^ k)) by
            simp only [Complex.ofReal_mul, Complex.ofReal_inv]; ring,
          Complex.im_ofReal_mul]
      rw [hre, im_I_pow_mul_neg_I_pow_even hk, mul_zero]
    · have hkodd : Odd (p.natDegree - 1 + k) := Nat.not_even_iff_odd.mp hk
      have hQ₁k : Q₁.coeff k = 0 := by
        have hck := congrArg (fun r : ℝ[X] ↦ r.coeff k) (frankPolyPair_map_real_comp_neg_X_snd p)
        rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, coeff_comp_C_mul_X, neg_mul, coeff_neg,
          coeff_C_mul] at hck
        have hpow_tot : (-1 : ℝ) ^ p.natDegree * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, show p.natDegree + k = (p.natDegree - 1 + k) + 1 by omega, pow_succ,
            hkodd.neg_one_pow]; ring
        have hpar : (-1 : ℝ) ^ k = (-1 : ℝ) ^ p.natDegree := by
          rcases neg_one_pow_eq_or ℝ p.natDegree with h | h <;> rw [h] at hpow_tot ⊢ <;> linarith
        rw [hpar] at hck
        have hzero : (-1 : ℝ) ^ p.natDegree * Q₁.coeff k = 0 := by linarith
        rcases neg_one_pow_eq_or ℝ p.natDegree with heq | heq
        · rwa [heq, one_mul] at hzero
        · rw [heq, neg_one_mul, neg_eq_zero] at hzero; exact hzero
      rw [hQ₁k, Complex.ofReal_zero, zero_sub]
      have heq_mul : ((frankLeadCoeff P : ℝ)⁻¹ : ℂ) * (Complex.I ^ (p.natDegree - 1) *
          ((-Complex.I) ^ k * -(Complex.I * (Q₂.coeff k : ℂ)))) =
          ((-(frankLeadCoeff P)⁻¹ * Q₂.coeff k : ℝ) : ℂ) *
            (Complex.I ^ (p.natDegree - 1) * (-Complex.I) ^ k * Complex.I) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]; ring
      rw [heq_mul, Complex.im_ofReal_mul, im_I_pow_mul_neg_I_pow_mul_I_odd hkodd, mul_zero]
  let q : ℝ[X] := ∑ k ∈ Finset.range ((frankElim P).natDegree + 1),
    C ((frankElim P).coeff k).re * X ^ k
  have hcoeff_q : ∀ k, q.coeff k =
      if k ≤ (frankElim P).natDegree then ((frankElim P).coeff k).re else 0 := fun k ↦ by
    dsimp only [q]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; split_ifs with hk
    · rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right hj.symm)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot), ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)
  have hmap : q.map (algebraMap ℝ ℂ) = frankElim P := by
    ext k; rw [coeff_map, Complex.coe_algebraMap, hcoeff_q]; split_ifs with hk
    · exact Complex.ext rfl (by simp [him_coeff k])
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk), Complex.ofReal_zero]
  have hq_deg : q.natDegree = p.natDegree - 1 := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective q, hmap, hEdeg, hPdeg]
  have hq_mon : q.Monic := by
    rw [Monic, leadingCoeff, hq_deg]
    apply Complex.ofReal_injective
    change algebraMap ℝ ℂ (q.coeff (p.natDegree - 1)) = algebraMap ℝ ℂ 1
    rw [← coeff_map, hmap, ← hPdeg, ← hEdeg]; exact hEmon.leadingCoeff
  exact ⟨q, hq_mon, hq_deg, hmap.symm⟩

end RealFrankReduction

section LowDegreeExplicit

private lemma poly_monic_natDegree_eq {n : ℕ} {P : ℂ[X]} (hle : P.natDegree ≤ n)
    (hcoeff : P.coeff n = 1) : P.Monic ∧ P.natDegree = n := by
  have hdeg : P.natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩

private lemma neg_I_pow_zero : (-Complex.I) ^ 0 = 1 := pow_zero _

private lemma neg_I_pow_one : (-Complex.I) ^ 1 = -Complex.I := pow_one _

private lemma neg_I_pow_two : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]

private lemma neg_I_pow_three : (-Complex.I) ^ 3 = Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, neg_I_pow_two, neg_I_pow_one]; ring

private lemma neg_I_pow_four : (-Complex.I) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_I_pow_two]; norm_num

private lemma natDegree_C_mul_le' {R : Type*} [CommRing R] (c : R) {p : R[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : (C c * p).natDegree ≤ d :=
  natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hp)

private lemma natDegree_add_le' {R : Type*} [CommRing R] {p q : R[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p + q).natDegree ≤ d :=
  (natDegree_add_le p q).trans (max_le hp hq)

private lemma natDegree_sub_le' {R : Type*} [CommRing R] {p q : R[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) : (p - q).natDegree ≤ d :=
  (natDegree_sub_le p q).trans (max_le hp hq)

private lemma natDegree_X_mul_le' {R : Type*} [CommRing R] {p : R[X]} {d m : ℕ}
    (hp : p.natDegree ≤ d) (hdm : d + 1 ≤ m) : (X * p).natDegree ≤ m := by
  have h1 := natDegree_mul_le (p := X) (q := p)
  have h2 := natDegree_X_le (R := R)
  omega

private lemma natDegree_C_mul_X_mul_le' {R : Type*} [CommRing R] (c : R) {p : R[X]} {d m : ℕ}
    (hp : p.natDegree ≤ d) (hdm : d + 1 ≤ m) : (C c * X * p).natDegree ≤ m := by
  rw [mul_assoc]; exact natDegree_C_mul_le' c (natDegree_X_mul_le' hp hdm)

private lemma natDegree_C_le' (c : ℝ) (d : ℕ) : (C c : ℝ[X]).natDegree ≤ d :=
  (natDegree_C c).le.trans (Nat.zero_le d)

private lemma natDegree_C_mul_X_le' (c : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (C c * X : ℝ[X]).natDegree ≤ d :=
  natDegree_C_mul_le' c (natDegree_X_le.trans hd)

private lemma natDegree_X_pow_le' {R : Type*} [CommRing R] {m d : ℕ} (hm : m ≤ d) :
    (X ^ m : R[X]).natDegree ≤ d := by
  have h1 := natDegree_pow_le (p := (X : R[X])) (n := m)
  have h2 := natDegree_X_le (R := R)
  nlinarith

private lemma natDegree_C_mul_X_pow_le' (c : ℝ) {m d : ℕ} (hm : m ≤ d) :
    (C c * X ^ m : ℝ[X]).natDegree ≤ d :=
  natDegree_C_mul_le' c (natDegree_X_pow_le' hm)

/-- **Quadratic complex Routh–Hurwitz criterion**: `s^2 + (a₁ + i b₁) s + (a₂ + i b₂)` is
complex Hurwitz stable if and only if `0 < a₁` and `0 < a₁ ^ 2 * a₂ + a₁ * b₁ * b₂ - b₂ ^ 2`. -/
theorem isComplexHurwitzStable_quadratic_iff (a₁ b₁ a₂ b₂ : ℝ) :
    (X ^ 2 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X +
        C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ))).IsComplexHurwitzStable ↔
      0 < a₁ ∧ 0 < a₁ ^ 2 * a₂ + a₁ * b₁ * b₂ - b₂ ^ 2 := by
  set P : ℂ[X] :=
    X ^ 2 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X + C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ))
  have hmon_deg := poly_monic_natDegree_eq (n := 2) (P := P)
    (by dsimp only [P]; compute_degree!)
    (by simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num)
  have hQ₀ : (frankPolyPair P).1 = X ^ 2 + C b₁ * X - C a₂ := by
    ext k; rcases lt_or_ge k 3 with hk | hk
    · rw [coeff_frankPolyPair_fst, hmon_deg.2, ite_eq_left (by omega)]
      interval_cases k <;>
        simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
        norm_num [neg_I_pow_zero, neg_I_pow_one, neg_I_pow_two]
    · rw [coeff_frankPolyPair_fst, hmon_deg.2, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hk)]
  have hQ₁ : (frankPolyPair P).2 = C a₁ * X + C b₂ := by
    ext k; rcases lt_or_ge k 3 with hk | hk
    · rw [coeff_frankPolyPair_snd, hmon_deg.2, ite_eq_left (by omega)]
      interval_cases k <;>
        simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
        norm_num [neg_I_pow_zero, neg_I_pow_one, neg_I_pow_two]
    · rw [coeff_frankPolyPair_snd, hmon_deg.2, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hk)]
  have hQ₀_deg : (X ^ 2 + C b₁ * X - C a₂ : ℝ[X]).natDegree ≤ 2 :=
    natDegree_sub_le' (natDegree_add_le' (natDegree_X_pow_le' le_rfl)
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  have hQ₁_deg : (C a₁ * X + C b₂ : ℝ[X]).natDegree ≤ 1 :=
    natDegree_add_le' (natDegree_C_mul_X_le' _ le_rfl) (natDegree_C_le' _ _)
  have hst0 : frankUnnormState P 0 = (C a₁ * X + C b₂, C (a₁ * b₁ - b₂) * X - C (a₁ * a₂)) := by
    rw [frankUnnormState_zero, hmon_deg.2, hQ₀, hQ₁]
    refine Prod.ext rfl ?_
    ext k; rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;>
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul,
          coeff_X_pow, coeff_X, coeff_C] <;> norm_num
    · have hl : (C ((C a₁ * X + C b₂).coeff 1) * (X ^ 2 + C b₁ * X - C a₂) -
          X * (C a₁ * X + C b₂)).natDegree ≤ 2 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ hQ₀_deg)
          (natDegree_X_mul_le' hQ₁_deg le_rfl)
      have hr : (C (a₁ * b₁ - b₂) * X - C (a₁ * a₂) : ℝ[X]).natDegree ≤ 2 :=
        natDegree_sub_le' (natDegree_C_mul_X_le' _ (by omega)) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hpiv0 : frankUnnormPivot P 0 = a₁ := by
    rw [frankUnnormPivot_def, hmon_deg.2, hst0]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have hpiv1 : frankUnnormPivot P 1 = a₁ ^ 2 * a₂ + a₁ * b₁ * b₂ - b₂ ^ 2 := by
    rw [frankUnnormPivot_def, frankUnnormState_succ, hmon_deg.2, hst0]; dsimp only
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num; ring
  rw [isComplexHurwitzStable_iff_forall_frankUnnormPivot hmon_deg.1, hmon_deg.2]
  constructor
  · intro h; exact ⟨hpiv0 ▸ h 0 (by omega), hpiv1 ▸ h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ k hk
    interval_cases k
    · rwa [hpiv0]
    · rwa [hpiv1]

/-- **Quadratic real Routh–Hurwitz criterion**: `X ^ 2 + C a₁ * X + C a₂ : ℝ[X]` is Hurwitz
stable if and only if `0 < a₁` and `0 < a₂`. -/
theorem isHurwitzStable_quadratic_iff (a₁ a₂ : ℝ) :
    PaperLib.Polynomial.IsHurwitzStable (X ^ 2 + C a₁ * X + C a₂ : ℝ[X]) ↔ 0 < a₁ ∧ 0 < a₂ := by
  rw [← isComplexHurwitzStable_map_real_iff]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  have heq : (X ^ 2 + C (a₁ : ℂ) * X + C (a₂ : ℂ)) =
      X ^ 2 + C ((a₁ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * X +
        C ((a₂ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by simp
  rw [heq, isComplexHurwitzStable_quadratic_iff]; simp only [mul_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, pos_of_mul_pos_right h2 (sq_nonneg a₁)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, mul_pos (sq_pos_of_pos h1) h2⟩⟩

/-- **Cubic complex Routh–Hurwitz criterion**: `s^3 + (a₁ + i b₁) s^2 + (a₂ + i b₂) s + (a₃ + i b₃)`
is complex Hurwitz stable if and only if `a₁ > 0`, `c₂ > 0`, and `c₃ > 0`, where
`c₂ = a₁^2 a₂ - a₁ a₃ + a₁ b₁ b₂ - b₂^2` and
`c₃ = c₂^2 a₃ + (c₂ b₂ - a₁ (a₁^2 b₃ - (a₁ b₁ - b₂) a₃)) (a₁^2 b₃ - (a₁ b₁ - b₂) a₃)`. -/
theorem isComplexHurwitzStable_cubic_iff (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    (X ^ 3 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 2 +
        C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X +
        C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ))).IsComplexHurwitzStable ↔
      0 < a₁ ∧
      0 < a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2 ∧
      0 < (a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2) ^ 2 * a₃ +
        ((a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2) * b₂ -
          a₁ * (a₁ ^ 2 * b₃ - (a₁ * b₁ - b₂) * a₃)) *
          (a₁ ^ 2 * b₃ - (a₁ * b₁ - b₂) * a₃) := by
  set P : ℂ[X] :=
    X ^ 3 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 2 +
      C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X + C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ))
  have hmon_deg := poly_monic_natDegree_eq (n := 3) (P := P)
    (by dsimp only [P]; compute_degree!)
    (by simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num)
  have hQ₀ : (frankPolyPair P).1 = X ^ 3 + C b₁ * X ^ 2 - C a₂ * X - C b₃ := by
    ext k; rcases lt_or_ge k 4 with hk | hk
    · rw [coeff_frankPolyPair_fst, hmon_deg.2, ite_eq_left (by omega)]
      interval_cases k <;>
        simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
        norm_num [neg_I_pow_zero, neg_I_pow_one, neg_I_pow_two, neg_I_pow_three]
    · rw [coeff_frankPolyPair_fst, hmon_deg.2, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hk)]
  have hQ₁ : (frankPolyPair P).2 = C a₁ * X ^ 2 + C b₂ * X - C a₃ := by
    ext k; rcases lt_or_ge k 4 with hk | hk
    · rw [coeff_frankPolyPair_snd, hmon_deg.2, ite_eq_left (by omega)]
      interval_cases k <;>
        simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
        norm_num [neg_I_pow_zero, neg_I_pow_one, neg_I_pow_two, neg_I_pow_three]
    · rw [coeff_frankPolyPair_snd, hmon_deg.2, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hk)]
  have hQ₀_deg : (X ^ 3 + C b₁ * X ^ 2 - C a₂ * X - C b₃ : ℝ[X]).natDegree ≤ 3 :=
    natDegree_sub_le' (natDegree_sub_le' (natDegree_add_le'
      (natDegree_X_pow_le' le_rfl) (natDegree_C_mul_X_pow_le' _ (by omega)))
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  have hQ₁_deg : (C a₁ * X ^ 2 + C b₂ * X - C a₃ : ℝ[X]).natDegree ≤ 2 :=
    natDegree_sub_le' (natDegree_add_le' (natDegree_C_mul_X_pow_le' _ le_rfl)
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  set c₂ := a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2
  set b₃₂ := a₁ ^ 2 * b₃ - (a₁ * b₁ - b₂) * a₃
  have hst0 : frankUnnormState P 0 =
      (C a₁ * X ^ 2 + C b₂ * X - C a₃,
        C (a₁ * b₁ - b₂) * X ^ 2 - C (a₁ * a₂ - a₃) * X - C (a₁ * b₃)) := by
    rw [frankUnnormState_zero, hmon_deg.2, hQ₀, hQ₁]
    refine Prod.ext rfl ?_
    ext k; rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul,
          coeff_X_pow, coeff_X, coeff_C] <;> norm_num; ring
    · have hl : (C ((C a₁ * X ^ 2 + C b₂ * X - C a₃).coeff 2) *
            (X ^ 3 + C b₁ * X ^ 2 - C a₂ * X - C b₃) -
          X * (C a₁ * X ^ 2 + C b₂ * X - C a₃)).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ hQ₀_deg)
          (natDegree_X_mul_le' hQ₁_deg le_rfl)
      have hr : (C (a₁ * b₁ - b₂) * X ^ 2 - C (a₁ * a₂ - a₃) * X -
          C (a₁ * b₃) : ℝ[X]).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_sub_le'
          (natDegree_C_mul_X_pow_le' _ (by omega)) (natDegree_C_mul_X_le' _ (by omega)))
          (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hst0_deg2 :
      (C (a₁ * b₁ - b₂) * X ^ 2 - C (a₁ * a₂ - a₃) * X - C (a₁ * b₃) : ℝ[X]).natDegree ≤ 2 :=
    natDegree_sub_le' (natDegree_sub_le'
      (natDegree_C_mul_X_pow_le' _ le_rfl) (natDegree_C_mul_X_le' _ (by omega)))
      (natDegree_C_le' _ _)
  have hst1_fst : (frankUnnormState P 1).1 = C c₂ * X + C b₃₂ := by
    rw [frankUnnormState_succ, hmon_deg.2, hst0]; dsimp only
    ext k; rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
      · dsimp only [b₃₂]; ring
      · dsimp only [c₂]; ring
      · ring
    · have hl : (C ((C (a₁ * b₁ - b₂) * X ^ 2 - C (a₁ * a₂ - a₃) * X - C (a₁ * b₃)).coeff 2) *
            (C a₁ * X ^ 2 + C b₂ * X - C a₃) -
          C ((C a₁ * X ^ 2 + C b₂ * X - C a₃).coeff 2) *
            (C (a₁ * b₁ - b₂) * X ^ 2 - C (a₁ * a₂ - a₃) * X - C (a₁ * b₃))).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ (hQ₁_deg.trans (by omega)))
          (natDegree_C_mul_le' _ (hst0_deg2.trans (by omega)))
      have hr : (C c₂ * X + C b₃₂ : ℝ[X]).natDegree ≤ 3 :=
        natDegree_add_le' (natDegree_C_mul_X_le' _ (by omega)) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hst1_snd : (frankUnnormState P 1).2 = C (c₂ * b₂ - a₁ * b₃₂) * X - C (c₂ * a₃) := by
    rw [frankUnnormState_succ]; dsimp only
    change C ((frankUnnormState P 1).1.coeff (P.natDegree - 1 - 0 - 1)) * (frankUnnormState P 0).1 -
      C ((frankUnnormState P 0).1.coeff (P.natDegree - 1 - 0)) * X * (frankUnnormState P 1).1 = _
    rw [hmon_deg.2, hst0, hst1_fst]
    ext k; rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [mul_assoc, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul,
          coeff_X_pow, coeff_X, coeff_C] <;> norm_num; ring
    · have hA1_deg : (C c₂ * X + C b₃₂ : ℝ[X]).natDegree ≤ 1 :=
        natDegree_add_le' (natDegree_C_mul_X_le' _ le_rfl) (natDegree_C_le' _ _)
      have hl : (C ((C c₂ * X + C b₃₂).coeff 1) * (C a₁ * X ^ 2 + C b₂ * X - C a₃) -
          C ((C a₁ * X ^ 2 + C b₂ * X - C a₃).coeff 2) * X * (C c₂ * X + C b₃₂)).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ (hQ₁_deg.trans (by omega)))
          (natDegree_C_mul_X_mul_le' _ hA1_deg (by omega))
      have hr : (C (c₂ * b₂ - a₁ * b₃₂) * X - C (c₂ * a₃) : ℝ[X]).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_X_le' _ (by omega)) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hst1 : frankUnnormState P 1 =
      (C c₂ * X + C b₃₂, C (c₂ * b₂ - a₁ * b₃₂) * X - C (c₂ * a₃)) :=
    Prod.ext hst1_fst hst1_snd
  have hpiv0 : frankUnnormPivot P 0 = a₁ := by
    rw [frankUnnormPivot_def, hmon_deg.2, hst0]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hpiv1 : frankUnnormPivot P 1 = c₂ := by
    rw [frankUnnormPivot_def, hmon_deg.2, hst1]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have hpiv2 : frankUnnormPivot P 2 = c₂ ^ 2 * a₃ + (c₂ * b₂ - a₁ * b₃₂) * b₃₂ := by
    rw [frankUnnormPivot_def, frankUnnormState_succ, hmon_deg.2, hst1]; dsimp only
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num; ring
  rw [isComplexHurwitzStable_iff_forall_frankUnnormPivot hmon_deg.1, hmon_deg.2]
  constructor
  · intro h; exact ⟨hpiv0 ▸ h 0 (by omega), hpiv1 ▸ h 1 (by omega), hpiv2 ▸ h 2 (by omega)⟩
  · rintro ⟨h0, h1, h2⟩ k hk
    interval_cases k
    · rwa [hpiv0]
    · rwa [hpiv1]
    · rwa [hpiv2]

/-- **Cubic real Routh–Hurwitz criterion**: `X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ : ℝ[X]` is
Hurwitz stable if and only if `0 < a₁`, `0 < a₃`, and `a₃ < a₁ * a₂`. -/
theorem isHurwitzStable_cubic_iff (a₁ a₂ a₃ : ℝ) :
    PaperLib.Polynomial.IsHurwitzStable (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ : ℝ[X]) ↔
      0 < a₁ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  have hne : (X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ : ℝ[X]) ≠ 0 := by
    intro h0; have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h0; simp at hc
  rw [PaperLib.Polynomial.isHurwitzStable_iff, and_iff_right hne,
    Polynomial.forall_re_neg_of_aeval_cubic_iff]
  exact ⟨fun ⟨h₁, _, h₃, hp⟩ ↦ ⟨h₁, h₃, hp⟩, fun ⟨h₁, h₃, hp⟩ ↦ ⟨h₁, by nlinarith, h₃, hp⟩⟩

/-- Auxiliary coefficient `β = a₁² a₂ - a₁ a₃ + a₁ b₁ b₂ - b₂²` for the degree-`4` complex
Routh–Hurwitz conditions. -/
def quarticBeta (a₁ a₂ a₃ b₁ b₂ : ℝ) : ℝ :=
  a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2

/-- Definitional unfolding of `Polynomial.quarticBeta`. -/
theorem quarticBeta_def (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    quarticBeta a₁ a₂ a₃ b₁ b₂ = a₁ ^ 2 * a₂ - a₁ * a₃ + a₁ * b₁ * b₂ - b₂ ^ 2 := rfl

@[simp] theorem quarticBeta_zero_imag (a₁ a₂ a₃ : ℝ) :
    quarticBeta a₁ a₂ a₃ 0 0 = a₁ * (a₁ * a₂ - a₃) := by
  rw [quarticBeta_def]; ring

/-- Auxiliary coefficient `ε = a₁² a₄ + b₄ (a₁ b₁ - b₂)` for the degree-`4` complex
Routh–Hurwitz conditions. -/
def quarticEps (a₁ a₄ b₁ b₂ b₄ : ℝ) : ℝ :=
  a₁ ^ 2 * a₄ + b₄ * (a₁ * b₁ - b₂)

/-- Definitional unfolding of `Polynomial.quarticEps`. -/
theorem quarticEps_def (a₁ a₄ b₁ b₂ b₄ : ℝ) :
    quarticEps a₁ a₄ b₁ b₂ b₄ = a₁ ^ 2 * a₄ + b₄ * (a₁ * b₁ - b₂) := rfl

@[simp] theorem quarticEps_zero_imag (a₁ a₄ b₁ b₂ : ℝ) :
    quarticEps a₁ a₄ b₁ b₂ 0 = a₁ ^ 2 * a₄ := by
  rw [quarticEps_def]; ring

/-- Auxiliary coefficient `γ` (third division-free pivot `a₃^(3)`) for the degree-`4` complex
Routh–Hurwitz conditions. -/
def quarticGamma (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) : ℝ :=
  let β := quarticBeta a₁ a₂ a₃ b₁ b₂
  β ^ 2 * a₃ - β * a₁ ^ 3 * a₄ - β * (a₁ * b₄ + a₃ * b₂) * (a₁ * b₁ - b₂) +
    β * a₁ * b₂ * (a₁ * b₃ - b₄) - a₁ * (a₁ * (a₁ * b₃ - b₄) - a₃ * (a₁ * b₁ - b₂)) ^ 2

/-- Definitional unfolding of `Polynomial.quarticGamma`. -/
theorem quarticGamma_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    quarticGamma a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ =
      let β := quarticBeta a₁ a₂ a₃ b₁ b₂
      β ^ 2 * a₃ - β * a₁ ^ 3 * a₄ - β * (a₁ * b₄ + a₃ * b₂) * (a₁ * b₁ - b₂) +
        β * a₁ * b₂ * (a₁ * b₃ - b₄) -
        a₁ * (a₁ * (a₁ * b₃ - b₄) - a₃ * (a₁ * b₁ - b₂)) ^ 2 := rfl

@[simp] theorem quarticGamma_zero_imag (a₁ a₂ a₃ a₄ : ℝ) :
    quarticGamma a₁ a₂ a₃ a₄ 0 0 0 0 =
      a₁ ^ 2 * (a₁ * a₂ - a₃) * ((a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄) := by
  rw [quarticGamma_def, quarticBeta_zero_imag]; ring

/-- Auxiliary coefficient `η = b₄^(3)` for the degree-`4` complex Routh–Hurwitz conditions. -/
def quarticEta (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) : ℝ :=
  let β := quarticBeta a₁ a₂ a₃ b₁ b₂
  let ε := quarticEps a₁ a₄ b₁ b₂ b₄
  β ^ 2 * b₄ - (β * b₂ - a₁ * (a₁ * (a₁ * b₃ - b₄) - a₃ * (a₁ * b₁ - b₂))) * ε

/-- Definitional unfolding of `Polynomial.quarticEta`. -/
theorem quarticEta_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    quarticEta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ =
      let β := quarticBeta a₁ a₂ a₃ b₁ b₂
      let ε := quarticEps a₁ a₄ b₁ b₂ b₄
      β ^ 2 * b₄ - (β * b₂ - a₁ * (a₁ * (a₁ * b₃ - b₄) - a₃ * (a₁ * b₁ - b₂))) * ε := rfl

@[simp] theorem quarticEta_zero_imag (a₁ a₂ a₃ a₄ : ℝ) :
    quarticEta a₁ a₂ a₃ a₄ 0 0 0 0 = 0 := by
  rw [quarticEta_def]; ring

/-- Fourth division-free pivot `a₄^(4)` for a degree-`4` complex polynomial. -/
def quarticDelta (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) : ℝ :=
  let β := quarticBeta a₁ a₂ a₃ b₁ b₂
  let ε := quarticEps a₁ a₄ b₁ b₂ b₄
  let γ := quarticGamma a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  let η := quarticEta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  γ ^ 2 * ε + η * (γ * a₁ * (a₁ * b₃ - b₄) - γ * a₃ * (a₁ * b₁ - b₂) - β * η)

/-- Definitional unfolding of `Polynomial.quarticDelta`. -/
theorem quarticDelta_def (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    quarticDelta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ =
      let β := quarticBeta a₁ a₂ a₃ b₁ b₂
      let ε := quarticEps a₁ a₄ b₁ b₂ b₄
      let γ := quarticGamma a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      let η := quarticEta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      γ ^ 2 * ε + η * (γ * a₁ * (a₁ * b₃ - b₄) - γ * a₃ * (a₁ * b₁ - b₂) - β * η) := rfl

@[simp] theorem quarticDelta_zero_imag (a₁ a₂ a₃ a₄ : ℝ) :
    quarticDelta a₁ a₂ a₃ a₄ 0 0 0 0 =
      (quarticGamma a₁ a₂ a₃ a₄ 0 0 0 0) ^ 2 * (a₁ ^ 2 * a₄) := by
  rw [quarticDelta_def, quarticEta_zero_imag, quarticEps_zero_imag]; ring

/-- **Quartic complex Routh–Hurwitz criterion**: `s^4 + (a₁+ib₁)s^3 + ... + (a₄+ib₄)` is complex
Hurwitz stable if and only if `a₁ > 0`, `quarticBeta > 0`, `quarticGamma > 0`, and
`quarticDelta > 0`. -/
theorem isComplexHurwitzStable_quartic_iff (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    (X ^ 4 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 3 +
        C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X ^ 2 +
        C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * X +
        C ((a₄ : ℂ) + Complex.I * (b₄ : ℂ))).IsComplexHurwitzStable ↔
      0 < a₁ ∧ 0 < quarticBeta a₁ a₂ a₃ b₁ b₂ ∧
      0 < quarticGamma a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ∧
      0 < quarticDelta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
  set P : ℂ[X] :=
    X ^ 4 + C ((a₁ : ℂ) + Complex.I * (b₁ : ℂ)) * X ^ 3 +
      C ((a₂ : ℂ) + Complex.I * (b₂ : ℂ)) * X ^ 2 +
      C ((a₃ : ℂ) + Complex.I * (b₃ : ℂ)) * X +
      C ((a₄ : ℂ) + Complex.I * (b₄ : ℂ))
  have hmon_deg := poly_monic_natDegree_eq (n := 4) (P := P)
    (by dsimp only [P]; compute_degree!)
    (by simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num)
  have hQ₀ : (frankPolyPair P).1 = X ^ 4 + C b₁ * X ^ 3 - C a₂ * X ^ 2 - C b₃ * X + C a₄ := by
    ext k; rcases lt_or_ge k 5 with hk | hk
    · rw [coeff_frankPolyPair_fst, hmon_deg.2, ite_eq_left (by omega)]
      interval_cases k <;>
        simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
        norm_num [neg_I_pow_zero, neg_I_pow_one, neg_I_pow_two, neg_I_pow_three, neg_I_pow_four]
    · rw [coeff_frankPolyPair_fst, hmon_deg.2, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hk)]
  have hQ₁ : (frankPolyPair P).2 = C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄ := by
    ext k; rcases lt_or_ge k 5 with hk | hk
    · rw [coeff_frankPolyPair_snd, hmon_deg.2, ite_eq_left (by omega)]
      interval_cases k <;>
        simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
        norm_num [neg_I_pow_zero, neg_I_pow_one, neg_I_pow_two, neg_I_pow_three, neg_I_pow_four]
    · rw [coeff_frankPolyPair_snd, hmon_deg.2, ite_eq_right (by omega),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree!) hk)]
  have hQ₀_deg : (X ^ 4 + C b₁ * X ^ 3 - C a₂ * X ^ 2 - C b₃ * X + C a₄ : ℝ[X]).natDegree ≤ 4 :=
    natDegree_add_le' (natDegree_sub_le' (natDegree_sub_le' (natDegree_add_le'
      (natDegree_X_pow_le' le_rfl) (natDegree_C_mul_X_pow_le' _ (by omega)))
      (natDegree_C_mul_X_pow_le' _ (by omega))) (natDegree_C_mul_X_le' _ (by omega)))
      (natDegree_C_le' _ _)
  have hQ₁_deg : (C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄ : ℝ[X]).natDegree ≤ 3 :=
    natDegree_sub_le' (natDegree_sub_le' (natDegree_add_le'
      (natDegree_C_mul_X_pow_le' _ le_rfl) (natDegree_C_mul_X_pow_le' _ (by omega)))
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  set β := quarticBeta a₁ a₂ a₃ b₁ b₂
  set ε := quarticEps a₁ a₄ b₁ b₂ b₄
  set γ := quarticGamma a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  set η := quarticEta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  set b₁₁ := a₁ * b₁ - b₂
  set b₃₁ := a₁ * b₃ - b₄
  set b₃₂ := a₁ * b₃₁ - b₁₁ * a₃
  set b₂₂ := β * b₂ - a₁ * b₃₂
  set a₄₃ := γ * ε
  have hst0 : frankUnnormState P 0 =
      (C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄,
        C b₁₁ * X ^ 3 - C (a₁ * a₂ - a₃) * X ^ 2 - C b₃₁ * X + C (a₁ * a₄)) := by
    rw [frankUnnormState_zero, hmon_deg.2, hQ₀, hQ₁]
    refine Prod.ext rfl ?_
    ext k; rcases lt_or_ge k 5 with hk | hk
    · interval_cases k <;>
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul,
          coeff_X_pow, coeff_X, coeff_C] <;> norm_num <;> (try dsimp only [b₁₁, b₃₁]) <;> ring
    · have hl : (C ((C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄).coeff 3) *
            (X ^ 4 + C b₁ * X ^ 3 - C a₂ * X ^ 2 - C b₃ * X + C a₄) -
          X * (C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄)).natDegree ≤ 4 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ hQ₀_deg)
          (natDegree_X_mul_le' hQ₁_deg le_rfl)
      have hr : (C b₁₁ * X ^ 3 - C (a₁ * a₂ - a₃) * X ^ 2 - C b₃₁ * X +
          C (a₁ * a₄) : ℝ[X]).natDegree ≤ 4 :=
        natDegree_add_le' (natDegree_sub_le' (natDegree_sub_le'
          (natDegree_C_mul_X_pow_le' _ (by omega)) (natDegree_C_mul_X_pow_le' _ (by omega)))
          (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hst0_deg3 :
      (C b₁₁ * X ^ 3 - C (a₁ * a₂ - a₃) * X ^ 2 - C b₃₁ * X +
        C (a₁ * a₄) : ℝ[X]).natDegree ≤ 3 :=
    natDegree_add_le' (natDegree_sub_le' (natDegree_sub_le'
      (natDegree_C_mul_X_pow_le' _ le_rfl) (natDegree_C_mul_X_pow_le' _ (by omega)))
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  have hst1_fst : (frankUnnormState P 1).1 = C β * X ^ 2 + C b₃₂ * X - C ε := by
    rw [frankUnnormState_succ, hmon_deg.2, hst0]; dsimp only
    ext k; rcases lt_or_ge k 5 with hk | hk
    · interval_cases k <;>
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
      · dsimp only [ε, b₁₁]; rw [quarticEps_def]; ring
      · dsimp only [b₃₂, b₃₁, b₁₁]; ring
      · dsimp only [β, b₁₁]; rw [quarticBeta_def]; ring
      · ring
    · have hl : (C ((C b₁₁ * X ^ 3 - C (a₁ * a₂ - a₃) * X ^ 2 - C b₃₁ * X +
            C (a₁ * a₄)).coeff 3) * (C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄) -
          C ((C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄).coeff 3) *
            (C b₁₁ * X ^ 3 - C (a₁ * a₂ - a₃) * X ^ 2 - C b₃₁ * X + C (a₁ * a₄))).natDegree ≤ 4 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ (hQ₁_deg.trans (by omega)))
          (natDegree_C_mul_le' _ (hst0_deg3.trans (by omega)))
      have hr : (C β * X ^ 2 + C b₃₂ * X - C ε : ℝ[X]).natDegree ≤ 4 :=
        natDegree_sub_le' (natDegree_add_le' (natDegree_C_mul_X_pow_le' _ (by omega))
          (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hA1_deg : (C β * X ^ 2 + C b₃₂ * X - C ε : ℝ[X]).natDegree ≤ 2 :=
    natDegree_sub_le' (natDegree_add_le' (natDegree_C_mul_X_pow_le' _ le_rfl)
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  have hst1_snd :
      (frankUnnormState P 1).2 = C b₂₂ * X ^ 2 - C (β * a₃ - a₁ * ε) * X - C (β * b₄) := by
    rw [frankUnnormState_succ]; dsimp only
    change C ((frankUnnormState P 1).1.coeff (P.natDegree - 1 - 0 - 1)) * (frankUnnormState P 0).1 -
      C ((frankUnnormState P 0).1.coeff (P.natDegree - 1 - 0)) * X * (frankUnnormState P 1).1 = _
    rw [hmon_deg.2, hst0, hst1_fst]
    ext k; rcases lt_or_ge k 5 with hk | hk
    · interval_cases k <;>
        simp only [mul_assoc, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul,
          coeff_X_pow, coeff_X, coeff_C] <;> norm_num <;> (try dsimp only [b₂₂]) <;> ring
    · have hl : (C ((C β * X ^ 2 + C b₃₂ * X - C ε).coeff 2) *
            (C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄) -
          C ((C a₁ * X ^ 3 + C b₂ * X ^ 2 - C a₃ * X - C b₄).coeff 3) * X *
            (C β * X ^ 2 + C b₃₂ * X - C ε)).natDegree ≤ 4 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ (hQ₁_deg.trans (by omega)))
          (natDegree_C_mul_X_mul_le' _ hA1_deg (by omega))
      have hr : (C b₂₂ * X ^ 2 - C (β * a₃ - a₁ * ε) * X - C (β * b₄) : ℝ[X]).natDegree ≤ 4 :=
        natDegree_sub_le' (natDegree_sub_le'
          (natDegree_C_mul_X_pow_le' _ (by omega)) (natDegree_C_mul_X_le' _ (by omega)))
          (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hst1 : frankUnnormState P 1 =
      (C β * X ^ 2 + C b₃₂ * X - C ε, C b₂₂ * X ^ 2 - C (β * a₃ - a₁ * ε) * X - C (β * b₄)) :=
    Prod.ext hst1_fst hst1_snd
  have hR1_deg : (C b₂₂ * X ^ 2 - C (β * a₃ - a₁ * ε) * X - C (β * b₄) : ℝ[X]).natDegree ≤ 2 :=
    natDegree_sub_le' (natDegree_sub_le' (natDegree_C_mul_X_pow_le' _ le_rfl)
      (natDegree_C_mul_X_le' _ (by omega))) (natDegree_C_le' _ _)
  have hst2_fst : (frankUnnormState P 2).1 = C γ * X + C η := by
    rw [frankUnnormState_succ, hmon_deg.2, hst1]; dsimp only
    ext k; rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
      · dsimp only [η, b₂₂, b₃₂, b₃₁, b₁₁]
        rw [quarticEta_def]; ring
      · dsimp only [γ, b₂₂, b₃₂, b₃₁, b₁₁, ε]
        rw [quarticGamma_def, quarticEps_def]; ring
      · ring
    · have hl : (C ((C b₂₂ * X ^ 2 - C (β * a₃ - a₁ * ε) * X - C (β * b₄)).coeff 2) *
            (C β * X ^ 2 + C b₃₂ * X - C ε) -
          C ((C β * X ^ 2 + C b₃₂ * X - C ε).coeff 2) *
            (C b₂₂ * X ^ 2 - C (β * a₃ - a₁ * ε) * X - C (β * b₄))).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ (hA1_deg.trans (by omega)))
          (natDegree_C_mul_le' _ (hR1_deg.trans (by omega)))
      have hr : (C γ * X + C η : ℝ[X]).natDegree ≤ 3 :=
        natDegree_add_le' (natDegree_C_mul_X_le' _ (by omega)) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hA2_deg : (C γ * X + C η : ℝ[X]).natDegree ≤ 1 :=
    natDegree_add_le' (natDegree_C_mul_X_le' _ le_rfl) (natDegree_C_le' _ _)
  have hst2_snd : (frankUnnormState P 2).2 = C (γ * b₃₂ - β * η) * X - C a₄₃ := by
    rw [frankUnnormState_succ]; dsimp only
    change C ((frankUnnormState P 2).1.coeff (P.natDegree - 1 - 1 - 1)) * (frankUnnormState P 1).1 -
      C ((frankUnnormState P 1).1.coeff (P.natDegree - 1 - 1)) * X * (frankUnnormState P 2).1 = _
    rw [hmon_deg.2, hst1, hst2_fst]
    ext k; rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;>
        simp only [mul_assoc, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul,
          coeff_X_pow, coeff_X, coeff_C] <;> norm_num <;> (try dsimp only [a₄₃]); ring
    · have hl : (C ((C γ * X + C η).coeff 1) * (C β * X ^ 2 + C b₃₂ * X - C ε) -
          C ((C β * X ^ 2 + C b₃₂ * X - C ε).coeff 2) * X * (C γ * X + C η)).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_le' _ (hA1_deg.trans (by omega)))
          (natDegree_C_mul_X_mul_le' _ hA2_deg (by omega))
      have hr : (C (γ * b₃₂ - β * η) * X - C a₄₃ : ℝ[X]).natDegree ≤ 3 :=
        natDegree_sub_le' (natDegree_C_mul_X_le' _ (by omega)) (natDegree_C_le' _ _)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl hk),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr hk)]
  have hst2 : frankUnnormState P 2 = (C γ * X + C η, C (γ * b₃₂ - β * η) * X - C a₄₃) :=
    Prod.ext hst2_fst hst2_snd
  have hpiv0 : frankUnnormPivot P 0 = a₁ := by
    rw [frankUnnormPivot_def, hmon_deg.2, hst0]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hpiv1 : frankUnnormPivot P 1 = β := by
    rw [frankUnnormPivot_def, hmon_deg.2, hst1]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hpiv2 : frankUnnormPivot P 2 = γ := by
    rw [frankUnnormPivot_def, hmon_deg.2, hst2]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
  have hpiv3 : frankUnnormPivot P 3 = quarticDelta a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
    rw [frankUnnormPivot_def, frankUnnormState_succ, hmon_deg.2, hst2]; dsimp only
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X, coeff_C]; norm_num
    dsimp only [b₃₂, b₃₁, b₁₁, a₄₃]
    rw [quarticDelta_def]; ring
  rw [isComplexHurwitzStable_iff_forall_frankUnnormPivot hmon_deg.1, hmon_deg.2]
  constructor
  · intro h
    exact ⟨hpiv0 ▸ h 0 (by omega), hpiv1 ▸ h 1 (by omega),
      hpiv2 ▸ h 2 (by omega), hpiv3 ▸ h 3 (by omega)⟩
  · rintro ⟨h0, h1, h2, h3⟩ k hk
    interval_cases k
    · rwa [hpiv0]
    · rwa [hpiv1]
    · rwa [hpiv2]
    · rwa [hpiv3]

/-- **Quartic real Routh–Hurwitz criterion**: `X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X +
C a₄ : ℝ[X]` is Hurwitz stable if and only if `0 < a₁`, `0 < a₁ * a₂ - a₃`,
`0 < (a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄`, and `0 < a₄`. -/
theorem isHurwitzStable_quartic_iff (a₁ a₂ a₃ a₄ : ℝ) :
    PaperLib.Polynomial.IsHurwitzStable
      (X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄ : ℝ[X]) ↔
      0 < a₁ ∧ 0 < a₁ * a₂ - a₃ ∧ 0 < (a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄ ∧ 0 < a₄ := by
  rw [← isComplexHurwitzStable_map_real_iff]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Complex.coe_algebraMap]
  have heq : (X ^ 4 + C (a₁ : ℂ) * X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₃ : ℂ) * X + C (a₄ : ℂ)) =
      X ^ 4 + C ((a₁ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * X ^ 3 +
        C ((a₂ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * X ^ 2 +
        C ((a₃ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * X +
        C ((a₄ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by simp
  rw [heq, isComplexHurwitzStable_quartic_iff, quarticBeta_zero_imag, quarticGamma_zero_imag,
    quarticDelta_zero_imag]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hd : 0 < a₁ * a₂ - a₃ := pos_of_mul_pos_right h2 h1.le
    have hc : 0 < (a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄ :=
      pos_of_mul_pos_right h3 (mul_pos (sq_pos_of_pos h1) hd).le
    have ha4 : 0 < a₁ ^ 2 * a₄ :=
      pos_of_mul_pos_right h4 (sq_nonneg (quarticGamma a₁ a₂ a₃ a₄ 0 0 0 0))
    exact ⟨h1, hd, hc, pos_of_mul_pos_right ha4 (sq_nonneg a₁)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hg : 0 < a₁ ^ 2 * (a₁ * a₂ - a₃) * ((a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄) :=
      mul_pos (mul_pos (sq_pos_of_pos h1) h2) h3
    refine ⟨h1, mul_pos h1 h2, hg, ?_⟩
    rw [quarticGamma_zero_imag]
    exact mul_pos (sq_pos_of_pos hg) (mul_pos (sq_pos_of_pos h1) h4)

end LowDegreeExplicit

section Witnesses

/-- Non-vacuity and sharpness witnesses for low-degree complex and real Hurwitz stability criteria:
1. A complex quadratic polynomial with nontrivial imaginary coefficients that is Hurwitz stable.
2. A complex quadratic sharpness counterexample where `a₁ > 0` yet `Δ₂ = 0`, failing stability.
3. A coupled complex cubic polynomial with `a₁ > 0, c₂ > 0, c₃ > 0` that is Hurwitz stable.
4. The real quartic `(X + 1)^4 = X^4 + 4 X^3 + 6 X^2 + 4 X + 1`, verifying stability. -/
theorem exists_lowDegree_hurwitz_witnesses :
    (X ^ 2 + C ((2 : ℂ) - Complex.I) * X + C ((1 : ℂ) - Complex.I)).IsComplexHurwitzStable ∧
    ¬ (X ^ 2 + C ((1 : ℂ) + Complex.I) * X + C Complex.I).IsComplexHurwitzStable ∧
    (X ^ 3 + C ((3 : ℂ) - Complex.I) * X ^ 2 + C ((3 : ℂ) - 2 * Complex.I) * X +
      C ((1 : ℂ) - Complex.I)).IsComplexHurwitzStable ∧
    PaperLib.Polynomial.IsHurwitzStable
      (X ^ 4 + C 4 * X ^ 3 + C 6 * X ^ 2 + C 4 * X + C 1 : ℝ[X]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show X ^ 2 + C ((2 : ℂ) - Complex.I) * X + C ((1 : ℂ) - Complex.I) =
        X ^ 2 + C (((2 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) * X +
          C (((1 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) by
        congr 2 <;> simp [sub_eq_add_neg],
      isComplexHurwitzStable_quadratic_iff]
    norm_num
  · rw [show X ^ 2 + C ((1 : ℂ) + Complex.I) * X + C Complex.I =
        X ^ 2 + C (((1 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) * X +
          C (((0 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) by
        congr 2 <;> simp,
      isComplexHurwitzStable_quadratic_iff]
    norm_num
  · rw [show X ^ 3 + C ((3 : ℂ) - Complex.I) * X ^ 2 + C ((3 : ℂ) - 2 * Complex.I) * X +
        C ((1 : ℂ) - Complex.I) =
        X ^ 3 + C (((3 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) * X ^ 2 +
          C (((3 : ℝ) : ℂ) + Complex.I * ((-2 : ℝ) : ℂ)) * X +
          C (((1 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) by
        congr 2 <;> simp [sub_eq_add_neg]; ring,
      isComplexHurwitzStable_cubic_iff]
    norm_num
  · rw [isHurwitzStable_quartic_iff]; norm_num

end Witnesses

end Polynomial
