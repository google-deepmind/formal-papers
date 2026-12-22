module

public import PaperLib.AlgebraicGeometry.CalabiYau.PicardFuchs.Operator
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Bernoulli Second-Difference Identity and Sine-Squared Laurent Reciprocal

Over an arbitrary commutative `ℚ`-algebra `A`, this module constructs the formal power series
`D_B(W) = B(W) - θ_W B(W)` and the formal Laurent series `ℐ_B(W) = W⁻² D_B(W) ∈ A⸨W⸩` inverting
`e^W - 2 + e⁻ʷ`, proves the primary identities `(e^W - 1)^2 D_B(W) = W^2 e^W`,
`(e^W - 2 + e⁻ʷ) D_B(W) = W^2`, `D_B(W) = Â(W)^2`, and `(e^W - 2 + e⁻ʷ) ℐ_B(W) = 1`, and
establishes the trigonometric twin `S_sq(u) = (2 sin(u / 2))^2 = 2(1 - cos u)` with its Laurent
reciprocal `ℐ_sin(u) = u⁻² + 1/12 + ∑_{g ≥ 2} (-1)^(g - 1) B_{2g} / (2g (2g - 2)!) u^(2g - 2)`
satisfying `S_sq(u) ℐ_sin(u) = 1`.

## Main declarations

* `PowerSeries.bernoulliSecondDiffSeries`, `LaurentSeries.bernoulliSecondDiffLaurent`:
  Bernoulli second-difference series `D_B(W)` and its Laurent shift `ℐ_B(W) = W⁻² D_B(W)`.
* `PowerSeries.exp_sub_one_sq_mul_bernoulliSecondDiffSeries`,
  `PowerSeries.exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffSeries`,
  `PowerSeries.bernoulliSecondDiffSeries_eq_aHatSeries_sq`,
  `LaurentSeries.exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffLaurent`:
  the Bernoulli second-difference identity `(e^W - 2 + e⁻ʷ) ℐ_B(W) = 1` and `D_B(W) = Â(W)^2`.
* `PowerSeries.sinSqSeries`, `LaurentSeries.sinSqInvPower`, `LaurentSeries.sinSqInvLaurent`:
  sine-squared series `(2 sin(u / 2))^2` and its Laurent reciprocal `ℐ_sin(u)`.
* `PowerSeries.sinSqSeries_eq_two_mul_one_sub_cos`,
  `PowerSeries.sinSqSeries_eq_neg_exp_of_sq_eq_neg_one`,
  `LaurentSeries.coeff_zero_sinSqInvLaurent`,
  `LaurentSeries.coeff_two_mul_sub_two_sinSqInvLaurent`,
  `LaurentSeries.sinSqSeries_mul_sinSqInvLaurent`:
  the trigonometric identity `(2 sin(u / 2))^2 ℐ_sin(u) = 1` with constant coefficient `1 / 12`.
* `PowerSeries.bernoulliSecondDiffSeries_ne_aHatSeries`: separation witness `D_B(W) ≠ Â(W)`.

## References

* Murad Alim, *Difference equation for the Gromov-Witten potential of the resolved conifold*,
  arXiv:2011.12759 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat PowerSeries

namespace PowerSeries

section BernoulliSecondDiff

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The Bernoulli second-difference inverse power series
`D_B(W) = B(W) - θ_W B(W) ∈ A⟦X⟧`, where `B(W) = W / (e^W - 1)`. -/
noncomputable def bernoulliSecondDiffSeries : A⟦X⟧ :=
  bernoulliPowerSeries A - eulerTheta A (bernoulliPowerSeries A)

variable {A}

/-- Definitional expansion of `PowerSeries.bernoulliSecondDiffSeries`. -/
theorem bernoulliSecondDiffSeries_def :
    bernoulliSecondDiffSeries A =
      bernoulliPowerSeries A - eulerTheta A (bernoulliPowerSeries A) := by
  rfl

/-- General coefficient formula `[W^n] D_B(W) = (1 - n) B_n / n!` in `A`. -/
@[simp, grind =]
theorem coeff_bernoulliSecondDiffSeries (n : ℕ) :
    coeff n (bernoulliSecondDiffSeries A) =
      algebraMap ℚ A ((1 - (n : ℚ)) * bernoulli n / (n ! : ℚ)) := by
  rw [bernoulliSecondDiffSeries_def, map_sub, coeff_eulerTheta, nsmul_eq_mul]
  simp only [bernoulliPowerSeries, coeff_mk]
  rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_sub]
  congr 1
  ring

/-- Constant coefficient `[W^0] D_B(W) = 1`. -/
@[grind =]
theorem coeff_zero_bernoulliSecondDiffSeries :
    coeff 0 (bernoulliSecondDiffSeries A) = 1 := by
  simp

/-- Degree-`1` coefficient `[W^1] D_B(W) = 0`. -/
@[grind =]
theorem coeff_one_bernoulliSecondDiffSeries :
    coeff 1 (bernoulliSecondDiffSeries A) = 0 := by
  simp

/-- Every odd-degree coefficient of `D_B(W)` vanishes. -/
@[grind =]
theorem coeff_bernoulliSecondDiffSeries_of_odd {n : ℕ} (hn : Odd n) :
    coeff n (bernoulliSecondDiffSeries A) = 0 := by
  obtain rfl | hlt : n = 1 ∨ 1 < n := by have := hn.pos; omega
  · simp
  · simp [bernoulli_eq_zero_of_odd hn hlt]

/-- Even-degree coefficient formula `[W^(2g)] D_B(W) = -B_{2g} / (2g (2g - 2)!)` for `g ≥ 1`. -/
theorem coeff_two_mul_bernoulliSecondDiffSeries {g : ℕ} (hg : 1 ≤ g) :
    coeff (2 * g) (bernoulliSecondDiffSeries A) =
      algebraMap ℚ A (-bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ))) := by
  rw [coeff_bernoulliSecondDiffSeries]
  congr 1
  have h2g : 2 * g = (2 * g - 2) + 2 := by omega
  have hfact : ((2 * g)! : ℚ) =
      (2 * g : ℚ) * ((2 * g : ℚ) - 1) * ((2 * g - 2)! : ℚ) := by
    conv_lhs => rw [h2g, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hsub : ((2 * g - 2 : ℕ) : ℚ) = (2 * g : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub]
    ring
  have hg_ne : (2 * g : ℚ) ≠ 0 := by positivity
  have hm_ne : ((2 * g : ℚ) - 1) ≠ 0 := by
    have : (1 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  have hf_ne : ((2 * g - 2)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfact]
  field_simp
  push_cast
  ring

/-- Primary Bernoulli difference identity `(e^W - 1)^2 D_B(W) = W^2 e^W` in `A⟦W⟧`. -/
theorem exp_sub_one_sq_mul_bernoulliSecondDiffSeries :
    (exp A - 1) ^ 2 * bernoulliSecondDiffSeries A = X ^ 2 * exp A := by
  set B := bernoulliPowerSeries A
  have hB : B * (exp A - 1) = X := bernoulliPowerSeries_mul_exp_sub_one A
  have hd : eulerTheta A (B * (exp A - 1)) = eulerTheta A (X : A⟦X⟧) := congrArg (eulerTheta A) hB
  rw [eulerTheta_mul, eulerTheta_X, eulerTheta_def (exp A - 1), map_sub, derivative_exp,
    derivative_one, sub_zero] at hd
  have heq : (exp A - 1) * bernoulliSecondDiffSeries A = X * exp A * B := by
    have hstep : B * (X * exp A) + (exp A - 1) * eulerTheta A B = (exp A - 1) * B := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hd.trans hB.symm
    change (exp A - 1) * (B - eulerTheta A B) = X * exp A * B
    linear_combination -hstep
  have hsq : (exp A - 1) * ((exp A - 1) * bernoulliSecondDiffSeries A) =
      (exp A - 1) * (X * exp A * B) := congrArg ((exp A - 1) * ·) heq
  linear_combination hsq + (X * exp A) * hB

/-- Symmetric Bernoulli second-difference identity `(e^W - 2 + e⁻ʷ) D_B(W) = W^2` in `A⟦W⟧`. -/
theorem exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffSeries :
    (exp A - 2 + rescale (-1) (exp A)) * bernoulliSecondDiffSeries A = X ^ 2 := by
  have hexp : exp A * rescale (-1) (exp A) = 1 := by
    simpa using rescale_exp_mul_rescale_neg_exp (1 : A)
  have hfac : (exp A - 1) ^ 2 * rescale (-1) (exp A) = exp A - 2 + rescale (-1) (exp A) := by
    linear_combination (exp A - 2) * hexp
  have h := congrArg (· * rescale (-1) (exp A))
    (exp_sub_one_sq_mul_bernoulliSecondDiffSeries (A := A))
  rw [mul_right_comm, hfac] at h
  linear_combination h + X ^ 2 * hexp

/-- Identification `D_B(W) = Â(W)^2` with the Hirzebruch `Â`-genus series. -/
theorem bernoulliSecondDiffSeries_eq_aHatSeries_sq :
    bernoulliSecondDiffSeries A = TauCeti.aHatSeries A ^ 2 := by
  set c := algebraMap ℚ A 2⁻¹
  set ePos := rescale c (exp A)
  set eNeg := rescale (-c) (exp A)
  have h2 : 2 * c = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  have h1 : ePos * eNeg = 1 := rescale_exp_mul_rescale_neg_exp c
  have hpp : ePos * ePos = exp A := by
    rw [rescale_exp_mul_self, h2, rescale_one, RingHom.id_apply]
  have hnn : eNeg * eNeg = rescale (-1) (exp A) := by
    rw [rescale_exp_mul_self, mul_neg, h2]
  have hsq : (ePos - eNeg) ^ 2 = exp A - 2 + rescale (-1) (exp A) := by
    rw [sub_sq, pow_two ePos, pow_two eNeg, hpp, hnn]
    linear_combination -2 * h1
  have ha := TauCeti.aHatSeries_mul_sub A
  have ha2 : (ePos - eNeg) ^ 2 * TauCeti.aHatSeries A ^ 2 = X ^ 2 := by
    have := congrArg (· ^ 2) ha
    simpa [mul_pow, mul_comm] using this
  rw [hsq] at ha2
  have hdiff : (exp A - 2 + rescale (-1) (exp A)) *
      (bernoulliSecondDiffSeries A - TauCeti.aHatSeries A ^ 2) = 0 := by
    linear_combination exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffSeries (A := A) - ha2
  let g : A⟦X⟧ := mk fun n ↦ coeff (n + 2) (exp A - 2 + rescale (-1) (exp A))
  have hunit_fac : exp A - 2 + rescale (-1) (exp A) = X ^ 2 * g := by
    ext n
    rcases lt_or_ge n 2 with hn | hn
    · rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr hn), show (2 : A⟦X⟧) = C 2 from rfl]
      interval_cases n
      · simp
        norm_num
      · simp [coeff_rescale]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [coeff_X_pow_mul', ite_eq_left (by omega)]
      simp [g]
  have hg0 : g.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp only [zero_add, map_add, map_sub, coeff_exp, coeff_rescale]
    rw [show (2 : A⟦X⟧) = C 2 from rfl, coeff_C, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
      sub_zero]
    have hneg : (-1 : A) ^ 2 = 1 := by norm_num
    rw [hneg, one_mul, show algebraMap ℚ A (1 / (2 ! : ℚ)) = algebraMap ℚ A (2⁻¹ : ℚ) by
      norm_num [Nat.factorial], ← map_add]
    norm_num
  have hgu : IsUnit g := isUnit_iff_constantCoeff.mpr (hg0 ▸ isUnit_one)
  have hX : X ^ 2 * (g * (bernoulliSecondDiffSeries A - TauCeti.aHatSeries A ^ 2)) = 0 := by
    rw [← mul_assoc, ← hunit_fac]
    exact hdiff
  have hX1 : X * (g * (bernoulliSecondDiffSeries A - TauCeti.aHatSeries A ^ 2)) = 0 :=
    mul_X_cancel (by linear_combination hX)
  have hX2 : g * (bernoulliSecondDiffSeries A - TauCeti.aHatSeries A ^ 2) = 0 :=
    mul_X_cancel (by linear_combination hX1)
  exact sub_eq_zero.mp (hgu.mul_left_cancel (hX2.trans (mul_zero g).symm))

end BernoulliSecondDiff

section SinSquared

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The sine-squared formal power series `S_sq(u) = (2 sin(u / 2))^2 ∈ A⟦X⟧`. -/
noncomputable def sinSqSeries : A⟦X⟧ :=
  (2 * rescale (algebraMap ℚ A 2⁻¹) (sin A)) ^ 2

variable {A}

/-- Definitional expansion of `PowerSeries.sinSqSeries`. -/
theorem sinSqSeries_def :
    sinSqSeries A = (2 * rescale (algebraMap ℚ A 2⁻¹) (sin A)) ^ 2 := by
  rfl

private lemma sum_filter_odd_choose (r : ℕ) (hr : 1 ≤ r) :
    (∑ k ∈ Finset.range (2 * r + 1), if Odd k then ((2 * r).choose k : ℚ) else 0) =
      (2 : ℚ) ^ (2 * r - 1) := by
  have hplus : (2 : ℚ) ^ (2 * r) =
      ∑ k ∈ Finset.range (2 * r + 1), ((2 * r).choose k : ℚ) := by
    simpa [one_add_one_eq_two] using (add_pow (1 : ℚ) 1 (2 * r))
  have hminus : (0 : ℚ) =
      ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℚ) ^ k * ((2 * r).choose k : ℚ) := by
    have h := add_pow (-1 : ℚ) 1 (2 * r)
    rw [neg_add_cancel, zero_pow (by omega)] at h
    simpa using h
  have hsub : (2 : ℚ) ^ (2 * r) =
      2 * ∑ k ∈ Finset.range (2 * r + 1), if Odd k then ((2 * r).choose k : ℚ) else 0 := by
    rw [hplus, ← sub_zero (∑ k ∈ Finset.range (2 * r + 1), ((2 * r).choose k : ℚ))]
    conv_lhs => rhs; rw [hminus]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr hk)]
      ring
    · rw [hk.neg_one_pow, ite_eq_left hk]
      ring
  have hpow : (2 : ℚ) ^ (2 * r) = 2 * (2 : ℚ) ^ (2 * r - 1) := by
    conv_lhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ']
  linarith

private lemma coeff_two_mul_rescale_sin (k : ℕ) :
    coeff k (2 * rescale (algebraMap ℚ A 2⁻¹) (sin A)) =
      if Even k then 0
      else algebraMap ℚ A ((-1 : ℚ) ^ (k / 2) / ((2 : ℚ) ^ (k - 1) * (k ! : ℚ))) := by
  rw [← map_ofNat C 2, coeff_C_mul, coeff_rescale]
  simp only [sin, coeff_mk]
  split_ifs with hk
  · simp
  · rw [← map_ofNat (algebraMap ℚ A) 2, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    have hk1 : 1 ≤ k := (Nat.not_even_iff_odd.mp hk).pos
    have hpow : (2 : ℚ) ^ k = (2 : ℚ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [inv_pow, hpow]
    field_simp

/-- Closed form `(2 sin(u / 2))^2 = 2(1 - cos u)` in `A⟦u⟧`. -/
theorem sinSqSeries_eq_two_mul_one_sub_cos :
    sinSqSeries A = 2 * (1 - cos A) := by
  ext n
  rw [sinSqSeries_def, pow_two, coeff_mul, show (2 : A⟦X⟧) = C 2 from rfl, coeff_C_mul,
    map_sub, coeff_one, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | hn
  · rcases eq_or_ne r 0 with rfl | hr
    · simp [sin]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
      have hne0 : r + r ≠ 0 := by omega
      have heven : Even (r + r) := ⟨r, rfl⟩
      rw [ite_eq_right hne0, ite_eq_left heven, zero_sub, mul_neg]
      have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (r + r),
          coeff x.1 (C 2 * rescale (algebraMap ℚ A 2⁻¹) (sin A)) *
            coeff x.2 (C 2 * rescale (algebraMap ℚ A 2⁻¹) (sin A)) =
          if Odd x.1 then
            algebraMap ℚ A ((-1 : ℚ) ^ (r - 1) / (2 : ℚ) ^ (2 * r - 2) *
              (((x.1 ! : ℚ) * (x.2 ! : ℚ))⁻¹))
          else 0 := by
        intro ⟨a, b⟩ hab
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have h2a := coeff_two_mul_rescale_sin (A := A) a
        have h2b := coeff_two_mul_rescale_sin (A := A) b
        rw [← map_ofNat C 2] at h2a h2b
        rw [h2a, h2b]
        rcases Nat.even_or_odd a with ha | ha
        · simp [ha, Nat.not_odd_iff_even.mpr ha]
        · have hb : Odd b := by
            rcases ha with ⟨i, rfl⟩
            exact ⟨r - 1 - i, by omega⟩
          rw [ite_eq_right (Nat.not_even_iff_odd.mpr ha),
            ite_eq_right (Nat.not_even_iff_odd.mpr hb), ite_eq_left ha, ← map_mul]
          congr 1
          rcases ha with ⟨i, rfl⟩
          rcases hb with ⟨j, rfl⟩
          have hij : i + j = r - 1 := by omega
          have hi_div : (2 * i + 1) / 2 = i := by omega
          have hj_div : (2 * j + 1) / 2 = j := by omega
          have hi_sub : (2 * i + 1 - 1) + (2 * j + 1 - 1) = 2 * r - 2 := by omega
          rw [hi_div, hj_div, div_mul_div_comm, ← pow_add, hij,
            show (2 : ℚ) ^ (2 * i + 1 - 1) * ((2 * i + 1)! : ℚ) *
              ((2 : ℚ) ^ (2 * j + 1 - 1) * ((2 * j + 1)! : ℚ)) =
              (2 : ℚ) ^ ((2 * i + 1 - 1) + (2 * j + 1 - 1)) *
                (((2 * i + 1)! : ℚ) * ((2 * j + 1)! : ℚ)) by rw [pow_add]; ring,
            hi_sub]
          ring
      change (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (r + r),
          coeff x.1 (C 2 * rescale (algebraMap ℚ A 2⁻¹) (sin A)) *
            coeff x.2 (C 2 * rescale (algebraMap ℚ A 2⁻¹) (sin A))) = _
      rw [Finset.sum_congr rfl hterm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k m ↦ if Odd k then
          algebraMap ℚ A ((-1 : ℚ) ^ (r - 1) / (2 : ℚ) ^ (2 * r - 2) *
            (((k ! : ℚ) * (m ! : ℚ))⁻¹)) else 0) (r + r)]
      simp only [show r + r = 2 * r by ring]
      have hfactor :
          (∑ k ∈ Finset.range (2 * r + 1),
            if Odd k then
              algebraMap ℚ A ((-1 : ℚ) ^ (r - 1) / (2 : ℚ) ^ (2 * r - 2) *
                (((k ! : ℚ) * ((2 * r - k)! : ℚ))⁻¹))
            else 0) =
          algebraMap ℚ A (((-1 : ℚ) ^ (r - 1) / (2 : ℚ) ^ (2 * r - 2) / ((2 * r)! : ℚ)) *
            ∑ k ∈ Finset.range (2 * r + 1), if Odd k then ((2 * r).choose k : ℚ) else 0) := by
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs
        · congr 1
          rw [Nat.cast_choose ℚ hkr]
          have hfn1 : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfn2 : ((2 * r - k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2r : ((2 * r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp
        · simp
      rw [hfactor, sum_filter_odd_choose r hr1, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul,
        ← map_neg]
      congr 1
      rw [show (2 * r) / 2 = r by omega]
      have h2pow : (2 : ℚ) ^ (2 * r - 1) = 2 * (2 : ℚ) ^ (2 * r - 2) := by
        conv_lhs => rw [show 2 * r - 1 = (2 * r - 2) + 1 by omega, pow_succ']
      rw [h2pow, show (-1 : ℚ) ^ r = -((-1 : ℚ) ^ (r - 1)) by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        simp]
      have hp2 : (2 : ℚ) ^ (2 * r - 2) ≠ 0 := by positivity
      field_simp
  · have hno : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    have hn0 : n ≠ 0 := hn.pos.ne'
    rw [ite_eq_right hn0, ite_eq_right hno, sub_zero, mul_zero]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have h2a := coeff_two_mul_rescale_sin (A := A) a
    have h2b := coeff_two_mul_rescale_sin (A := A) b
    rw [← map_ofNat C 2] at h2a h2b
    rw [h2a, h2b]
    rcases Nat.even_or_odd a with ha | ha
    · simp [ha]
    · have hb : Even b := by
        rcases ha with ⟨i, rfl⟩
        rcases hn with ⟨k, rfl⟩
        exact ⟨k - i, by omega⟩
      simp [hb]

/-- Complex/imaginary exponential identity `(2 sin(u / 2))^2 = -(e^{i u} - 2 + e^{-i u})`
whenever `i ∈ A` satisfies `i^2 = -1`. -/
theorem sinSqSeries_eq_neg_exp_of_sq_eq_neg_one {i : A} (hi : i ^ 2 = -1) :
    sinSqSeries A = -(rescale i (exp A) - 2 + rescale (-i) (exp A)) := by
  rw [sinSqSeries_eq_two_mul_one_sub_cos]
  ext n
  simp only [map_neg, map_add, map_sub, cos, coeff_rescale, coeff_exp]
  rw [show (2 : A⟦X⟧) = C 2 from rfl, coeff_C_mul, map_sub, coeff_one, coeff_mk, coeff_C]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn
  · have hm_eq : m + m = 2 * m := by ring
    have hev : Even (2 * m) := ⟨m, by ring⟩
    rw [hm_eq, ite_eq_left hev, show (2 * m) / 2 = m by omega, pow_mul, pow_mul, neg_sq, hi]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
      norm_num
    · have hm2 : 2 * m ≠ 0 := by omega
      rw [ite_eq_right hm2, ite_eq_right hm2, zero_sub, sub_zero,
        show (-1 : A) ^ m = algebraMap ℚ A ((-1 : ℚ) ^ m) by simp,
        ← map_ofNat (algebraMap ℚ A) 2, ← map_mul, ← map_neg, ← map_mul, ← map_add, ← map_neg]
      congr 1
      ring
  · have hn0 : n ≠ 0 := hn.pos.ne'
    have hno : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    rw [ite_eq_right hn0, ite_eq_right hno, sub_zero, mul_zero, ite_eq_right hn0, sub_zero,
      neg_pow i n, hn.neg_one_pow]
    ring

end SinSquared

end PowerSeries

namespace LaurentSeries

section BernoulliLaurent

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The Bernoulli second-difference Laurent series `ℐ_B(W) = W⁻² D_B(W) ∈ A⸨W⸩`. -/
noncomputable def bernoulliSecondDiffLaurent : LaurentSeries A :=
  HahnSeries.single (-2 : ℤ) (1 : A) *
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.bernoulliSecondDiffSeries A)

/-- The nonnegative power-series part of `ℐ_sin(u)`:
`∑_{g ≥ 1} (-1)^(g - 1) B_{2g} / (2g (2g - 2)!) u^(2g - 2)`. -/
noncomputable def sinSqInvPower : A⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if Even n then
      algebraMap ℚ A ((-1 : ℚ) ^ (n / 2) * bernoulli (n + 2) / ((n + 2 : ℚ) * (n ! : ℚ)))
    else 0

/-- The Laurent reciprocal
`ℐ_sin(u) = u⁻² + ∑_{g ≥ 1} (-1)^(g - 1) B_{2g} / (2g (2g - 2)!) u^(2g - 2)`
of `(2 sin(u / 2))^2` in `A⸨u⸩`. -/
noncomputable def sinSqInvLaurent : LaurentSeries A :=
  HahnSeries.single (-2 : ℤ) (1 : A) + HahnSeries.ofPowerSeries ℤ A (sinSqInvPower A)

variable {A}

/-- Definitional expansion of `LaurentSeries.bernoulliSecondDiffLaurent`. -/
theorem bernoulliSecondDiffLaurent_def :
    bernoulliSecondDiffLaurent A =
      HahnSeries.single (-2 : ℤ) (1 : A) *
        HahnSeries.ofPowerSeries ℤ A (PowerSeries.bernoulliSecondDiffSeries A) := by
  rfl

/-- Definitional expansion of `LaurentSeries.sinSqInvPower`. -/
theorem sinSqInvPower_def :
    sinSqInvPower A = PowerSeries.mk fun n ↦
      if Even n then
        algebraMap ℚ A ((-1 : ℚ) ^ (n / 2) * bernoulli (n + 2) / ((n + 2 : ℚ) * (n ! : ℚ)))
      else 0 := by
  rfl

/-- Coefficient formula for `LaurentSeries.sinSqInvPower`. -/
@[simp, grind =]
theorem coeff_sinSqInvPower (n : ℕ) :
    PowerSeries.coeff n (sinSqInvPower A) =
      if Even n then
        algebraMap ℚ A ((-1 : ℚ) ^ (n / 2) * bernoulli (n + 2) / ((n + 2 : ℚ) * (n ! : ℚ)))
      else 0 := by
  exact PowerSeries.coeff_mk _ _

/-- Definitional expansion of `LaurentSeries.sinSqInvLaurent`. -/
theorem sinSqInvLaurent_def :
    sinSqInvLaurent A =
      HahnSeries.single (-2 : ℤ) (1 : A) + HahnSeries.ofPowerSeries ℤ A (sinSqInvPower A) := by
  rfl

omit [Algebra ℚ A] in
private lemma coeff_ofPowerSeries_of_lt_zero (f : A⟦X⟧) {k : ℤ} (hk : k < 0) :
    (HahnSeries.ofPowerSeries ℤ A f).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range
    (by rintro ⟨j, hj⟩; rw [Nat.castOrderEmbedding_apply] at hj; omega)

omit [Algebra ℚ A] in
private lemma coeff_single_neg_two_mul_ofPowerSeries (f : A⟦X⟧) (m : ℤ) :
    (HahnSeries.single (-2 : ℤ) (1 : A) * HahnSeries.ofPowerSeries ℤ A f).coeff m =
      if (-2 : ℤ) ≤ m then PowerSeries.coeff (m + 2).toNat f else 0 := by
  rw [HahnSeries.coeff_single_mul, one_mul]
  rcases lt_or_ge (m - (-2 : ℤ)) 0 with hlt | hle
  · have hm : ¬ (-2 : ℤ) ≤ m := by omega
    rw [ite_eq_right hm]
    exact coeff_ofPowerSeries_of_lt_zero f hlt
  · have hm : (-2 : ℤ) ≤ m := by omega
    rw [ite_eq_left hm]
    have hnat : ((m + 2).toNat : ℤ) = m - (-2 : ℤ) := by omega
    rw [← hnat, HahnSeries.ofPowerSeries_apply_coeff]

/-- Exact integer-degree coefficient formula for `ℐ_B(W)`. -/
@[simp, grind =]
theorem coeff_bernoulliSecondDiffLaurent (m : ℤ) :
    (bernoulliSecondDiffLaurent A).coeff m =
      if (-2 : ℤ) ≤ m then PowerSeries.coeff (m + 2).toNat (PowerSeries.bernoulliSecondDiffSeries A)
      else 0 := by
  exact coeff_single_neg_two_mul_ofPowerSeries (PowerSeries.bernoulliSecondDiffSeries A) m

/-- Laurent Bernoulli second-difference identity `(e^W - 2 + e⁻ʷ) ℐ_B(W) = 1` in `A⸨W⸩`. -/
theorem exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffLaurent :
    HahnSeries.ofPowerSeries ℤ A
        (PowerSeries.exp A - 2 + PowerSeries.rescale (-1) (PowerSeries.exp A)) *
        bernoulliSecondDiffLaurent A = 1 := by
  rw [bernoulliSecondDiffLaurent_def, mul_left_comm, ← map_mul,
    PowerSeries.exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffSeries,
    HahnSeries.ofPowerSeries_X_pow]
  ext m
  simp

/-- General integer-degree coefficient formula for `ℐ_sin(u)`. -/
@[simp, grind =]
theorem coeff_sinSqInvLaurent (m : ℤ) :
    (sinSqInvLaurent A).coeff m =
      if m = -2 then 1
      else if 0 ≤ m ∧ Even m.toNat then
        algebraMap ℚ A
          ((-1 : ℚ) ^ (m.toNat / 2) * bernoulli (m.toNat + 2) /
            ((m.toNat + 2 : ℚ) * ((m.toNat)! : ℚ)))
      else 0 := by
  rw [sinSqInvLaurent_def, HahnSeries.coeff_add, HahnSeries.coeff_single]
  by_cases hm2 : m = -2
  · subst hm2
    simp only [↓reduceIte, Int.reduceNeg]
    rw [coeff_ofPowerSeries_of_lt_zero (sinSqInvPower A) (by omega), add_zero]
  · rw [ite_eq_right hm2, ite_eq_right hm2, zero_add]
    by_cases h0 : (0 : ℤ) ≤ m
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      rw [HahnSeries.ofPowerSeries_apply_coeff, coeff_sinSqInvPower]
      simp [h0]
    · rw [coeff_ofPowerSeries_of_lt_zero (sinSqInvPower A) (not_le.mp h0), ite_eq_right]
      rintro ⟨h0', _⟩
      exact h0 h0'

/-- Exact constant coefficient `[u^0] ℐ_sin(u) = 1 / 12` in `A`. -/
@[grind =]
theorem coeff_zero_sinSqInvLaurent :
    (sinSqInvLaurent A).coeff 0 = algebraMap ℚ A (1 / 12 : ℚ) := by
  rw [coeff_sinSqInvLaurent]
  simp only [Int.reduceNeg, ↓reduceIte, le_refl, Int.toNat_zero, Even.zero, and_self,
    zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, bernoulli_two]
  norm_num

/-- Degree-`(2g - 2)` coefficient of `ℐ_sin(u)` for `g ≥ 1`. -/
theorem coeff_two_mul_sub_two_sinSqInvLaurent {g : ℕ} (hg : 1 ≤ g) :
    (sinSqInvLaurent A).coeff (2 * (g : ℤ) - 2) =
      algebraMap ℚ A
        ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ))) := by
  have hm0 : (0 : ℤ) ≤ 2 * (g : ℤ) - 2 := by omega
  have hm2 : (2 * (g : ℤ) - 2) ≠ -2 := by omega
  have hnat : (2 * (g : ℤ) - 2).toNat = 2 * g - 2 := by omega
  rw [coeff_sinSqInvLaurent, ite_eq_right hm2, ite_eq_left ⟨hm0, ⟨g - 1, by omega⟩⟩, hnat]
  congr 1
  rw [show (2 * g - 2) / 2 = g - 1 by omega, show (2 * g - 2) + 2 = 2 * g by omega]
  have hcast : ((2 * g - 2 : ℕ) : ℚ) + 2 = (2 * g : ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]

private lemma sinSqSeries_mul_shift_sinSqInvPower :
    PowerSeries.sinSqSeries A * (1 + PowerSeries.X ^ 2 * sinSqInvPower A) =
      PowerSeries.X ^ 2 := by
  have hB := PowerSeries.exp_add_neg_exp_sub_two_mul_bernoulliSecondDiffSeries (A := A)
  have heven : ∀ k : ℕ, PowerSeries.coeff (2 * k) (1 + PowerSeries.X ^ 2 * sinSqInvPower A) =
      (-1 : A) ^ k * PowerSeries.coeff (2 * k) (PowerSeries.bernoulliSecondDiffSeries A) :=
    fun k ↦ by
      cases k with
      | zero => simp
      | succ k =>
        have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
        rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
          PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
          show 2 * (k + 1) - 2 = 2 * k by omega,
          PowerSeries.coeff_two_mul_bernoulliSecondDiffSeries hk1, coeff_sinSqInvPower,
          ite_eq_left ⟨k, by ring⟩, show (2 * k) / 2 = k by omega,
          show 2 * k + 2 = 2 * (k + 1) by ring,
          show (-1 : A) ^ (k + 1) = algebraMap ℚ A ((-1 : ℚ) ^ (k + 1)) by simp, ← map_mul]
        congr 1
        rw [show 2 * (k + 1) - 2 = 2 * k by omega, pow_succ']
        have hkne : ((k : ℚ) + 1) ≠ 0 := by positivity
        have h2kne : ((2 * k)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp
        push_cast
        ring
  have hsin_even : ∀ k : ℕ, PowerSeries.coeff (2 * k) (PowerSeries.sinSqSeries A) =
      -((-1 : A) ^ k * PowerSeries.coeff (2 * k)
        (PowerSeries.exp A - 2 + PowerSeries.rescale (-1) (PowerSeries.exp A))) := fun k ↦ by
    rw [PowerSeries.sinSqSeries_eq_two_mul_one_sub_cos]
    cases k with
    | zero =>
      rw [mul_zero, pow_zero, one_mul, show (2 : A⟦X⟧) = PowerSeries.C 2 from rfl,
        PowerSeries.coeff_C_mul, map_sub, map_add, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C, PowerSeries.coeff_exp, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp, PowerSeries.cos, PowerSeries.coeff_mk, ite_eq_left Even.zero]
      norm_num
    | succ k =>
      have hk0 : 2 * (k + 1) ≠ 0 := by omega
      have hev : Even (2 * (k + 1)) := ⟨k + 1, by ring⟩
      rw [show (2 : A⟦X⟧) = PowerSeries.C 2 from rfl]
      simp only [PowerSeries.coeff_C_mul, map_add, map_sub, PowerSeries.coeff_one,
        PowerSeries.cos, PowerSeries.coeff_mk, PowerSeries.coeff_C,
        PowerSeries.coeff_exp, PowerSeries.coeff_rescale, ite_eq_right hk0,
        ite_eq_left hev, show (2 * (k + 1)) / 2 = k + 1 by omega, zero_sub, sub_zero]
      have hneg : (-1 : A) ^ (2 * (k + 1)) = 1 := by rw [pow_mul]; norm_num
      rw [hneg, one_mul, show (-1 : A) ^ (k + 1) = algebraMap ℚ A ((-1 : ℚ) ^ (k + 1)) by simp,
        ← map_ofNat (algebraMap ℚ A) 2, ← map_neg, ← map_mul, ← map_add, ← map_mul, ← map_neg]
      congr 1
      ring
  ext n
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | hn
  · rw [show r + r = 2 * r by ring, PowerSeries.coeff_mul]
    have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * r),
        PowerSeries.coeff x.1 (PowerSeries.sinSqSeries A) *
            PowerSeries.coeff x.2 (1 + PowerSeries.X ^ 2 * sinSqInvPower A) =
          -((-1 : A) ^ r *
            (PowerSeries.coeff x.1
              (PowerSeries.exp A - 2 + PowerSeries.rescale (-1) (PowerSeries.exp A)) *
              PowerSeries.coeff x.2 (PowerSeries.bernoulliSecondDiffSeries A))) := by
      intro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rcases Nat.even_or_odd a with ⟨i, rfl⟩ | ha
      · have hb : Even b := ⟨r - i, by omega⟩
        obtain ⟨j, rfl⟩ := hb
        rw [show i + i = 2 * i by ring, show j + j = 2 * j by ring] at hab ⊢
        rw [hsin_even i, heven j]
        have hij : i + j = r := by omega
        rw [← hij, pow_add]
        ring
      · have ha' : ¬ Even a := Nat.not_even_iff_odd.mpr ha
        have hsin0 : PowerSeries.coeff a (PowerSeries.sinSqSeries A) = 0 := by
          rw [PowerSeries.sinSqSeries_eq_two_mul_one_sub_cos,
            show (2 : A⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
          simp [PowerSeries.cos, ha', ha.pos.ne']
        have heven0 : PowerSeries.coeff a
            (PowerSeries.exp A - 2 + PowerSeries.rescale (-1) (PowerSeries.exp A)) = 0 := by
          rw [show (2 : A⟦X⟧) = PowerSeries.C 2 from rfl]
          simp only [map_add, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_C,
            PowerSeries.coeff_rescale, ite_eq_right ha.pos.ne', sub_zero]
          rw [ha.neg_one_pow, neg_one_mul, add_neg_cancel]
        rw [hsin0, heven0, zero_mul, zero_mul, mul_zero, neg_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← PowerSeries.coeff_mul, hB]
    cases r with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simp
      | succ r =>
        rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero, neg_zero]
  · rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ by
        subst h; exact (Nat.not_even_iff_odd.mpr hn) ⟨1, rfl⟩), PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rcases Nat.even_or_odd a with ha | ha
    · have hb : Odd b := by
        rcases ha with ⟨i, rfl⟩
        rcases hn with ⟨k, rfl⟩
        exact ⟨k - i, by omega⟩
      have h2b : PowerSeries.coeff b (1 + PowerSeries.X ^ 2 * sinSqInvPower A) = 0 := by
        rw [map_add, PowerSeries.coeff_one, ite_eq_right hb.pos.ne', zero_add]
        rcases lt_or_ge b 2 with hb2 | hb2
        · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hb2)]
        · rw [PowerSeries.coeff_X_pow_mul' (p := sinSqInvPower A) 2 b, ite_eq_left hb2,
            coeff_sinSqInvPower, ite_eq_right]
          intro he
          obtain ⟨j, hj⟩ := he
          exact (Nat.not_even_iff_odd.mpr hb) ⟨j + 1, by omega⟩
      rw [h2b, mul_zero]
    · have hsin0 : PowerSeries.coeff a (PowerSeries.sinSqSeries A) = 0 := by
        rw [PowerSeries.sinSqSeries_eq_two_mul_one_sub_cos,
          show (2 : A⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
        simp [PowerSeries.cos, Nat.not_even_iff_odd.mpr ha, ha.pos.ne']
      rw [hsin0, zero_mul]

/-- Trigonometric Laurent reciprocal identity `(2 sin(u / 2))^2 ℐ_sin(u) = 1` in `A⸨u⸩`. -/
theorem sinSqSeries_mul_sinSqInvLaurent :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) * sinSqInvLaurent A = 1 := by
  have h1 : sinSqInvLaurent A =
      HahnSeries.single (-2 : ℤ) (1 : A) *
        HahnSeries.ofPowerSeries ℤ A (1 + PowerSeries.X ^ 2 * sinSqInvPower A) := by
    rw [sinSqInvLaurent_def, map_add, (HahnSeries.ofPowerSeries ℤ A).map_one,
      (HahnSeries.ofPowerSeries ℤ A).map_mul, HahnSeries.ofPowerSeries_X_pow,
      mul_add, mul_one, ← mul_assoc, HahnSeries.single_mul_single,
      show (-2 : ℤ) + (2 : ℕ) = 0 by norm_num, mul_one,
      HahnSeries.single_zero_mul_eq_smul, one_smul]
  rw [h1, mul_left_comm, ← map_mul, sinSqSeries_mul_shift_sinSqInvPower,
    HahnSeries.ofPowerSeries_X_pow]
  ext m
  simp

end BernoulliLaurent

end LaurentSeries

namespace PowerSeries

section Witnesses

/-- Non-tautology witness: over any nontrivial `ℚ`-algebra `A`, `D_B(W) ≠ Â(W)` (since
`[W^2] D_B = -1/12` whereas `[W^2] Â = -1/24`). -/
theorem bernoulliSecondDiffSeries_ne_aHatSeries (A : Type*) [CommRing A] [Algebra ℚ A]
    [Nontrivial A] :
    bernoulliSecondDiffSeries A ≠ TauCeti.aHatSeries A := fun h ↦ by
  have h2 := congrArg (coeff 2) h
  have hL := coeff_two_mul_bernoulliSecondDiffSeries (A := A) (g := 1) le_rfl
  rw [hL, TauCeti.coeff_two_aHatSeries] at h2
  have hq := RingHom.injective (algebraMap ℚ A) h2
  rw [bernoulli_two] at hq
  norm_num [Nat.factorial] at hq

end Witnesses

end PowerSeries
