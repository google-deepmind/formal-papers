module

public import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit Chebyshev Upper Bound for Rosser's `n`-th Prime Lower Bound

This module applies `Complex.psi_div_x_sub_one_le` on 18 certified intervals covering
`10.048 ≤ log (m * log m) < 1800` and in the asymptotic regime `log (m * log m) ≥ 1800`
to establish `Complex.chebyshev_theta_upper_for_rosser` for all `m ≥ 2900`.
-/

open Complex Filter Set Topology

namespace Complex

/-! ### 1. Reduction to Rosser's Inequality and Computable Certificate for `10.048 ≤ L < 1800` -/

private lemma log_four_lt : Real.log 4 < 13863 / 10000 := by
  have hcert2 : (4 : ℤ) * (expNegSplit 1386295000 + 25) ≤ (fpS : ℤ) := by decide
  have h2 := log_le_of_expNegSplit (y := (4 : ℝ)) (by norm_num) (n := 1386295000) (by
    have hR : (4 : ℝ) * ((expNegSplit 1386295000 + 25 : ℤ) : ℝ) ≤ (fpS : ℝ) := by
      exact_mod_cast hcert2
    rw [mul_div_assoc', div_le_one (by norm_num [fpS_def])]; exact hR)
  have heq : (1386295000 : ℝ) / (fpS : ℝ) = 1386295 / 1000000 := by norm_num [fpS_def]
  linarith

private lemma rosser_of_psi_eps {m : ℕ} (hm : 2900 ≤ m) {ε d0 : ℝ}
    (hε_nn : 0 ≤ ε) (hd0_pos : 0 < d0)
    (hpsi : Chebyshev.psi ((m : ℝ) * Real.log (m : ℝ)) /
        ((m : ℝ) * Real.log (m : ℝ)) - 1 ≤ ε)
    (hd : d0 ≤ Real.log (Real.log (m : ℝ)))
    (hineq : let L := Real.log ((m : ℝ) * Real.log (m : ℝ))
      ε * (L - d0) + (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - d0 / L) < d0) :
    let x := (m : ℝ) * Real.log (m : ℝ)
    Chebyshev.theta x / Real.log x +
      Real.log 4 * (x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3) < (m : ℝ) := by
  intro x
  set L : ℝ := Real.log x
  set d : ℝ := Real.log (Real.log (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hm_pos]; linarith [Real.exp_one_lt_d9]
  have hx_pos : 0 < x := mul_pos hm_pos (by linarith)
  have hL_eq : L = Real.log (m : ℝ) + d := by
    simp only [L, x, d]; rw [Real.log_mul hm_pos.ne' (by linarith)]
  have hd_pos : 0 < d := Real.log_pos hlogm_gt1
  have hL_pos : 0 < L := by linarith
  have htheta_le : Chebyshev.theta x / x ≤ 1 + ε := by
    have h1 := Chebyshev.theta_le_psi x
    have h2 : Chebyshev.theta x / x ≤ Chebyshev.psi x / x :=
      div_le_div_of_nonneg_right h1 hx_pos.le
    linarith
  have htheta_mul : Chebyshev.theta x ≤ (1 + ε) * x := (div_le_iff₀ hx_pos).mp htheta_le
  have hlog4_lt := log_four_lt
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hxL_eq : x / L = (m : ℝ) * (1 - d / L) := by
    have h1 : Real.log (m : ℝ) = L - d := by linarith
    simp only [x]; rw [h1]; field_simp [hL_pos.ne']
  have hfactor : Chebyshev.theta x / L +
      Real.log 4 * (x / L ^ 2 + (9 / 2) * x / L ^ 3) ≤
      (m : ℝ) * ((1 - d / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L)) := by
    have h1 : Chebyshev.theta x / L ≤ (1 + ε) * (x / L) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right htheta_mul hL_pos.le
    have h2 : Real.log 4 * (x / L ^ 2 + (9 / 2) * x / L ^ 3) ≤
        (13863 / 10000) * (x / L ^ 2 + (9 / 2) * x / L ^ 3) := by
      gcongr
    have h3 : (1 + ε) * (x / L) + (13863 / 10000) * (x / L ^ 2 + (9 / 2) * x / L ^ 3) =
        (x / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L) := by
      field_simp [hL_pos.ne']
    rw [show (m : ℝ) * ((1 - d / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L)) =
      ((m : ℝ) * (1 - d / L)) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L) by ring,
      ← hxL_eq, ← h3]
    linarith
  have hlt1 : (1 - d / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L) < 1 := by
    have hmono : ε * (L - d) + (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - d / L) < d := by
      have h1 : ε * (L - d) ≤ ε * (L - d0) := by gcongr
      have h2 : 1 - d / L ≤ 1 - d0 / L := by
        have : d0 / L ≤ d / L := div_le_div_of_nonneg_right hd hL_pos.le
        linarith
      have h3 : (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - d / L) ≤
          (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - d0 / L) := by gcongr
      linarith
    have hmulL :
        L * ((1 - d / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L)) < L := by
      have hid : L * ((1 - d / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L)) =
          L - d + ε * (L - d) + (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - d / L) := by
        field_simp [hL_pos.ne']
      linarith
    nlinarith
  calc Chebyshev.theta x / L + Real.log 4 * (x / L ^ 2 + (9 / 2) * x / L ^ 3)
      ≤ (m : ℝ) * ((1 - d / L) * (1 + ε + (13863 / 10000) * (1 + 9 / (2 * L)) / L)) := hfactor
    _ < (m : ℝ) * 1 := mul_lt_mul_of_pos_left hlt1 hm_pos
    _ = (m : ℝ) := mul_one _

private lemma log_2900_ge : (7972 / 1000 : ℝ) ≤ Real.log 2900 := by
  have hcert : (fpS : ℤ) ≤ 2900 * (expNegSplit 7972000000 - 25) := by decide
  have h1 := le_log_of_expNegSplit (y := (2900 : ℝ)) (by norm_num) (n := 7972000000) (by
    have hR : (fpS : ℝ) ≤ 2900 * ((expNegSplit 7972000000 - 25 : ℤ) : ℝ) := by
      exact_mod_cast hcert
    rw [mul_div_assoc', one_le_div (by norm_num [fpS_def])]; exact hR)
  have heq : (7972000000 : ℝ) / (fpS : ℝ) = 7972 / 1000 := by norm_num [fpS_def]
  linarith

private lemma d_ge_2075 {m : ℕ} (hm : 2900 ≤ m) :
    (2075 / 1000 : ℝ) ≤ Real.log (Real.log (m : ℝ)) := by
  have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : (7972 / 1000 : ℝ) ≤ Real.log (m : ℝ) :=
    log_2900_ge.trans (Real.log_le_log (by norm_num) hm_ge)
  have hcert : (1000 : ℤ) * (fpS : ℤ) ≤ 7972 * (expNegSplit 2075000000 - 25) := by decide
  have h1 := le_log_of_expNegSplit (y := (7972 / 1000 : ℝ)) (by norm_num) (n := 2075000000) (by
    have hR : (1000 : ℝ) * (fpS : ℝ) ≤ 7972 * ((expNegSplit 2075000000 - 25 : ℤ) : ℝ) := by
      exact_mod_cast hcert
    rw [div_mul_div_comm, one_le_div (by norm_num [fpS_def])]; exact hR)
  have heq : (2075000000 : ℝ) / (fpS : ℝ) = 2075 / 1000 := by norm_num [fpS_def]
  exact (by linarith : (2075 / 1000 : ℝ) ≤ Real.log (7972 / 1000)).trans
    (Real.log_le_log (by norm_num) hlogm)

private lemma L_ge_10048 {m : ℕ} (hm : 2900 ≤ m) :
    (10048 / 1000 : ℝ) ≤ Real.log ((m : ℝ) * Real.log (m : ℝ)) := by
  have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcert1 : (fpS : ℤ) ≤ 2900 * (expNegSplit 7972300000 - 25) := by decide
  have h1 := le_log_of_expNegSplit (y := (2900 : ℝ)) (by norm_num) (n := 7972300000) (by
    have hR : (fpS : ℝ) ≤ 2900 * ((expNegSplit 7972300000 - 25 : ℤ) : ℝ) := by
      exact_mod_cast hcert1
    rw [mul_div_assoc', one_le_div (by norm_num [fpS_def])]; exact hR)
  have hlogm' : (79723 / 10000 : ℝ) ≤ Real.log (m : ℝ) := by
    have heq : (7972300000 : ℝ) / (fpS : ℝ) = 79723 / 10000 := by norm_num [fpS_def]
    exact (by linarith : (79723 / 10000 : ℝ) ≤ Real.log 2900).trans
      (Real.log_le_log (by norm_num) hm_ge)
  have hcert2 : (10000 : ℤ) * (fpS : ℤ) ≤ 79723 * (expNegSplit 2075900000 - 25) := by decide
  have h2 := le_log_of_expNegSplit (y := (79723 / 10000 : ℝ)) (by norm_num) (n := 2075900000) (by
    have hR : (10000 : ℝ) * (fpS : ℝ) ≤ 79723 * ((expNegSplit 2075900000 - 25 : ℤ) : ℝ) := by
      exact_mod_cast hcert2
    rw [div_mul_div_comm, one_le_div (by norm_num [fpS_def])]; exact hR)
  have hd' : (20759 / 10000 : ℝ) ≤ Real.log (Real.log (m : ℝ)) := by
    have heq : (2075900000 : ℝ) / (fpS : ℝ) = 20759 / 10000 := by norm_num [fpS_def]
    exact (by linarith : (20759 / 10000 : ℝ) ≤ Real.log (79723 / 10000)).trans
      (Real.log_le_log (by norm_num) hlogm')
  rw [Real.log_mul (by linarith) (by linarith)]
  linarith

private lemma log_m_ge_sub_log_of_L_ge {m : ℕ} (hm : 2900 ≤ m) {lo : ℝ}
    (hlo : 10 ≤ lo) (hL : lo ≤ Real.log ((m : ℝ) * Real.log (m : ℝ))) :
    lo - Real.log lo ≤ Real.log (m : ℝ) := by
  set L : ℝ := Real.log ((m : ℝ) * Real.log (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hm_pos]; linarith [Real.exp_one_lt_d9]
  have hL_eq : L = Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
    simp only [L]; rw [Real.log_mul hm_pos.ne' (by linarith)]
  have hlogm_le_L : Real.log (m : ℝ) ≤ L := by
    have : 0 ≤ Real.log (Real.log (m : ℝ)) := Real.log_nonneg hlogm_gt1.le
    linarith
  have hd_le : Real.log (Real.log (m : ℝ)) ≤ Real.log L :=
    Real.log_le_log (by linarith) hlogm_le_L
  have hmono : lo - Real.log lo ≤ L - Real.log L := by
    have hdiff : Real.log L - Real.log lo ≤ L - lo := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < L) (by linarith : 0 < lo))
      have h2 : L / lo - 1 ≤ L - lo := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    linarith
  linarith

private structure CertInterval where
  loM : ℕ
  hiM : ℕ
  dM : ℕ
  etaInv : ℕ
  T1 : ℕ
  logT1M : ℕ
  logLoM : ℕ
  log2EtaM : ℕ
  tT1E15 : ℕ
  epsE6 : ℕ

private def checkCertInterval (c : CertInterval) : Bool :=
  decide (10048 ≤ c.loM) &&
  decide (c.loM < c.hiM) &&
  decide (50 ≤ c.etaInv) &&
  decide (671 < c.T1) &&
  decide (2075 ≤ c.dM) &&
  decide (c.dM < c.hiM) &&
  decide (1000 ≤ c.logT1M) &&
  decide ((c.T1 : ℤ) * (expNegSplit (c.logT1M * 1000000) + 25) ≤ (fpS : ℤ)) &&
  (if c.dM > 2075 then
    decide ((c.loM : ℤ) * (expNegSplit (c.logLoM * 1000000) + 25) ≤ 1000 * (fpS : ℤ)) &&
    decide (c.logLoM < c.loM) &&
    decide ((1000 : ℤ) * (fpS : ℤ) ≤
      ((c.loM - c.logLoM : ℕ) : ℤ) * (expNegSplit (c.dM * 1000000) - 25))
  else true) &&
  decide ((2 * c.etaInv : ℤ) * (expNegSplit (c.log2EtaM * 1000000) + 25) ≤ (fpS : ℤ)) &&
  decide ((100 * c.T1 * (c.logT1M - 1000) + 942 * (20 * c.logT1M + 92000)) * 10 ^ 12 ≤
    942 * c.T1 ^ 4 * c.tT1E15) &&
  strictInt (expNegSplit (min (c.loM * 500000) (12 * fpS)) + 25) fun eHalf =>
  strictInt ((eHalf * eHalf) / (fpS : ℤ) + 1) fun eOne =>
  strictInt ((eOne * eOne) / (fpS : ℤ) + 1) fun eTwo =>
  strictInt (expNegSplit ((10 * c.loM * fpS) / (97 * c.logT1M)) + 25) fun eStech =>
  decide (
    (3 * (c.etaInv + 1) * 10 ^ 20 : ℤ) +
    7 * (c.etaInv : ℤ) * ((c.etaInv + 2 : ℕ) : ℤ) * eHalf * 10 ^ 11 +
    16 * (c.etaInv : ℤ) ^ 2 * (235 * eStech + (c.tT1E15 : ℤ) * 10 ^ 5) *
      ((c.etaInv + 1 : ℕ) : ℤ) ^ 3 +
    24 * (c.etaInv : ℤ) ^ 2 * eOne * 10 ^ 11 +
    60 * (c.etaInv : ℤ) ^ 2 * ((c.log2EtaM + 2000 : ℕ) : ℤ) ^ 2 * eTwo * 10 ^ 5 ≤
    2 * (c.etaInv : ℤ) ^ 2 * (c.epsE6 : ℤ) * 10 ^ 14) &&
  decide (
    20 * c.epsE6 * (c.hiM - c.dM) * c.loM * c.hiM +
    13863 * 10 ^ 6 * (2 * c.loM + 9000) * (c.hiM - c.dM) <
    2 * 10 ^ 7 * c.dM * c.loM * c.hiM)

private lemma two_pi_exp_one_lt : 2 * Real.pi * Real.exp 1 < 18 := by
  have hpi := Real.pi_lt_d2
  have he := Real.exp_one_lt_d9
  nlinarith [Real.pi_pos, Real.exp_pos 1]

private lemma sq_div_fpS_le (a : ℤ) :
    ((a : ℝ) / (fpS : ℝ)) ^ 2 ≤ (((a * a) / (fpS : ℤ) + 1 : ℤ) : ℝ) / (fpS : ℝ) := by
  have hS : (0 : ℤ) < (fpS : ℤ) := by decide
  have hmod : (a * a) % (fpS : ℤ) < (fpS : ℤ) := Int.emod_lt_of_pos (a * a) hS
  have hdiv : (fpS : ℤ) * ((a * a) / (fpS : ℤ)) + (a * a) % (fpS : ℤ) = a * a :=
    Int.mul_ediv_add_emod (a * a) (fpS : ℤ)
  have hint : a * a ≤ ((a * a) / (fpS : ℤ) + 1) * (fpS : ℤ) := by nlinarith
  have hR : (a : ℝ) * (a : ℝ) ≤ (((a * a) / (fpS : ℤ) + 1 : ℤ) : ℝ) * (fpS : ℝ) := by
    exact_mod_cast hint
  have hS_pos : (0 : ℝ) < (fpS : ℝ) := by norm_num [fpS_def]
  rw [div_pow, div_le_div_iff₀ (pow_pos hS_pos 2) hS_pos]
  nlinarith

private lemma log_two_pi_ge_four_thirds : (4 / 3 : ℝ) ≤ Real.log (2 * Real.pi) := by
  have hpi := Real.pi_gt_three
  have he := Real.exp_one_lt_d9
  have hpow : Real.exp 4 ≤ (2 * Real.pi) ^ 3 := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [he4]
    have he2 : (Real.exp 1) ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
    have he4' : (Real.exp 1) ^ 4 < 64 := by
      rw [show (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg (Real.exp 1)]
    have hpi3 : 216 < (2 * Real.pi) ^ 3 := by nlinarith [sq_nonneg Real.pi]
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 4) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma cert_d0_le (c : CertInterval) {m : ℕ} (hm : 2900 ≤ m)
    (hlo10 : (10 : ℝ) ≤ (c.loM : ℝ) / 1000)
    (hlo : (c.loM : ℝ) / 1000 ≤ Real.log ((m : ℝ) * Real.log (m : ℝ)))
    (hd2075 : 2075 ≤ c.dM)
    (hcertD : (if c.dM > 2075 then
      decide ((c.loM : ℤ) * (expNegSplit (c.logLoM * 1000000) + 25) ≤ 1000 * (fpS : ℤ)) &&
      decide (c.logLoM < c.loM) &&
      decide ((1000 : ℤ) * (fpS : ℤ) ≤
        ((c.loM - c.logLoM : ℕ) : ℤ) * (expNegSplit (c.dM * 1000000) - 25))
    else true) = true) :
    (c.dM : ℝ) / 1000 ≤ Real.log (Real.log (m : ℝ)) := by
  set lo : ℝ := (c.loM : ℝ) / 1000
  set d0 : ℝ := (c.dM : ℝ) / 1000
  by_cases hgt : c.dM > 2075
  · simp only [hgt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcertD
    rcases hcertD with ⟨⟨hcertLo, hloglt⟩, hcertDm⟩
    have hloglo : Real.log lo ≤ (c.logLoM : ℝ) / 1000 := by
      have hR : (c.loM : ℝ) * ((expNegSplit (c.logLoM * 1000000) + 25 : ℤ) : ℝ) ≤
          1000 * (fpS : ℝ) := by exact_mod_cast hcertLo
      have h1 := log_le_of_expNegSplit (y := lo) (by linarith) (n := c.logLoM * 1000000) (by
        simp only [lo]; rw [div_mul_div_comm, div_le_one (by norm_num [fpS_def])]; exact hR)
      have heq : ((c.logLoM * 1000000 : ℕ) : ℝ) / (fpS : ℝ) = (c.logLoM : ℝ) / 1000 := by
        simp only [fpS_def]; push_cast; ring
      linarith
    have hsub_pos : (0 : ℝ) < ((c.loM - c.logLoM : ℕ) : ℝ) / 1000 := by
      have : (c.logLoM : ℝ) < (c.loM : ℝ) := by exact_mod_cast hloglt
      rw [Nat.cast_sub hloglt.le]; linarith
    have hd_sub : d0 ≤ Real.log (((c.loM - c.logLoM : ℕ) : ℝ) / 1000) := by
      have hR : 1000 * (fpS : ℝ) ≤
          ((c.loM - c.logLoM : ℕ) : ℝ) * ((expNegSplit (c.dM * 1000000) - 25 : ℤ) : ℝ) := by
        exact_mod_cast hcertDm
      have h1 := le_log_of_expNegSplit (y := ((c.loM - c.logLoM : ℕ) : ℝ) / 1000) hsub_pos
        (n := c.dM * 1000000) (by
          rw [div_mul_div_comm, one_le_div (by norm_num [fpS_def])]; exact hR)
      have heq : ((c.dM * 1000000 : ℕ) : ℝ) / (fpS : ℝ) = d0 := by
        simp only [d0, fpS_def]; push_cast; ring
      linarith
    have hlogm_ge : ((c.loM - c.logLoM : ℕ) : ℝ) / 1000 ≤ Real.log (m : ℝ) := by
      have h1 := log_m_ge_sub_log_of_L_ge hm hlo10 hlo
      rw [Nat.cast_sub hloglt.le]
      simp only [lo] at hloglo h1
      linarith
    exact hd_sub.trans (Real.log_le_log hsub_pos hlogm_ge)
  · have hd_eq : c.dM = 2075 := by omega
    rw [show d0 = 2075 / 1000 by simp only [d0, hd_eq]; norm_num]
    exact d_ge_2075 hm

private lemma cert_tail_le (c : CertInterval)
    (hT1_gt : (671 : ℝ) < (c.T1 : ℝ))
    (hlogT1_1000 : 1000 ≤ c.logT1M)
    (hlogT1_le : Real.log (c.T1 : ℝ) ≤ (c.logT1M : ℝ) / 1000)
    (hcertTail : (100 * c.T1 * (c.logT1M - 1000) + 942 * (20 * c.logT1M + 92000)) * 10 ^ 12 ≤
      942 * c.T1 ^ 4 * c.tT1E15) :
    (1 / (3 * Real.pi * (c.T1 : ℝ) ^ 3)) *
      (Real.log ((c.T1 : ℝ) / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
      (20 * Real.log (c.T1 : ℝ) + 92) / (c.T1 : ℝ) ^ 4 ≤ (c.tT1E15 : ℝ) / 10 ^ 15 := by
  set T1 : ℝ := (c.T1 : ℝ)
  set logT1_ub : ℝ := (c.logT1M : ℝ) / 1000
  have hlog_div : Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ logT1_ub - 1 := by
    rw [Real.log_div (by linarith) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [log_two_pi_ge_four_thirds]
  have hlog_nn : 0 ≤ Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3 := by
    have : (1 : ℝ) ≤ T1 / (2 * Real.pi * Real.exp 1) := by
      rw [one_le_div (by positivity)]
      linarith [two_pi_exp_one_lt]
    linarith [Real.log_nonneg this]
  have hpi : (942 / 100 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_d4]
  have hstep1 : (1 / (3 * Real.pi * T1 ^ 3)) *
      (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤
      (100 / (942 * T1 ^ 3)) * (logT1_ub - 1) := by
    calc (1 / (3 * Real.pi * T1 ^ 3)) *
            (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3)
        ≤ (1 / ((942 / 100) * T1 ^ 3)) * (logT1_ub - 1) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr))
            hlog_div hlog_nn (by positivity)
      _ = (100 / (942 * T1 ^ 3)) * (logT1_ub - 1) := by ring
  have hstep2 : (20 * Real.log T1 + 92) / T1 ^ 4 ≤ (20 * logT1_ub + 92) / T1 ^ 4 := by gcongr
  have hR : ((100 * T1 * ((c.logT1M - 1000 : ℕ) : ℝ) +
      942 * (20 * (c.logT1M : ℝ) + 92000)) * 10 ^ 12 : ℝ) ≤
      942 * T1 ^ 4 * (c.tT1E15 : ℝ) := by simp only [T1]; exact_mod_cast hcertTail
  rw [Nat.cast_sub hlogT1_1000] at hR
  have hcomb : (100 / (942 * T1 ^ 3)) * (logT1_ub - 1) + (20 * logT1_ub + 92) / T1 ^ 4 ≤
      (c.tT1E15 : ℝ) / 10 ^ 15 := by
    have hpos : (0 : ℝ) < 942 * T1 ^ 4 * 10 ^ 15 := by positivity
    rw [← sub_nonneg]
    have hid : (c.tT1E15 : ℝ) / 10 ^ 15 -
        ((100 / (942 * T1 ^ 3)) * (logT1_ub - 1) + (20 * logT1_ub + 92) / T1 ^ 4) =
        (942 * T1 ^ 4 * (c.tT1E15 : ℝ) -
          (100 * T1 * ((c.logT1M : ℝ) - 1000) + 942 * (20 * (c.logT1M : ℝ) + 92000)) *
            10 ^ 12) / (942 * T1 ^ 4 * 10 ^ 15) := by
      simp only [logT1_ub]; field_simp [(by linarith : T1 ≠ 0)]; ring
    rw [hid]; exact div_nonneg (by norm_num at hR; linarith) hpos.le
  linarith

private lemma cert_exp_stech_le (c : CertInterval) {L : ℝ}
    (hlo10 : (10 : ℝ) ≤ (c.loM : ℝ) / 1000)
    (hlo : (c.loM : ℝ) / 1000 ≤ L)
    (hT1_gt : (671 : ℝ) < (c.T1 : ℝ))
    (hlogT1_1000 : 1000 ≤ c.logT1M)
    (hlogT1_le : Real.log (c.T1 : ℝ) ≤ (c.logT1M : ℝ) / 1000) :
    Real.exp (-L / ((97 / 10) * Real.log (c.T1 : ℝ))) ≤
      ((expNegSplit ((10 * c.loM * fpS) / (97 * c.logT1M)) + 25 : ℤ) : ℝ) / (fpS : ℝ) := by
  set lo : ℝ := (c.loM : ℝ) / 1000
  set T1 : ℝ := (c.T1 : ℝ)
  set logT1_ub : ℝ := (c.logT1M : ℝ) / 1000
  set qStech : ℕ := (10 * c.loM * fpS) / (97 * c.logT1M)
  have hlogT1_pos : 0 < Real.log T1 := Real.log_pos (by linarith)
  have hq_le : (qStech : ℝ) / (fpS : ℝ) ≤ lo / ((97 / 10) * logT1_ub) := by
    have hnat : qStech * (97 * c.logT1M) ≤ 10 * c.loM * fpS := Nat.div_mul_le_self _ _
    have hR : (qStech : ℝ) * (97 * (c.logT1M : ℝ)) ≤ 10 * (c.loM : ℝ) * (fpS : ℝ) := by
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < 97 * (c.logT1M : ℝ) := by
      have : (1000 : ℝ) ≤ c.logT1M := by exact_mod_cast hlogT1_1000
      linarith
    rw [show lo / ((97 / 10) * logT1_ub) = (10 * (c.loM : ℝ)) / (97 * (c.logT1M : ℝ)) by
      simp only [lo, logT1_ub]; field_simp]
    rw [div_le_div_iff₀ (by norm_num [fpS_def]) hden_pos]
    linarith
  have harg : -L / ((97 / 10) * Real.log T1) ≤ -((qStech : ℝ) / (fpS : ℝ)) := by
    have h1 : lo / ((97 / 10) * logT1_ub) ≤ L / ((97 / 10) * Real.log T1) :=
      div_le_div₀ (by linarith) hlo (by positivity) (by gcongr)
    rw [neg_div]; linarith
  exact (Real.exp_le_exp.mpr harg).trans (exp_neg_le_of_expNegSplit qStech)

private lemma cert_psi_eps_le (c : CertInterval) {x : ℝ} (hx_e10 : Real.exp 10 ≤ x)
    (heta50 : 50 ≤ c.etaInv) (hT1_gt : (671 : ℝ) < (c.T1 : ℝ))
    (hlog2eta_le : Real.log (2 / ((1 : ℝ) / (c.etaInv : ℝ))) ≤ (c.log2EtaM : ℝ) / 1000)
    (htail_le : (1 / (3 * Real.pi * (c.T1 : ℝ) ^ 3)) *
        (Real.log ((c.T1 : ℝ) / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
        (20 * Real.log (c.T1 : ℝ) + 92) / (c.T1 : ℝ) ^ 4 ≤ (c.tT1E15 : ℝ) / 10 ^ 15)
    {eHalfZ eOneZ eTwoZ eStechZ : ℤ}
    (he_half : Real.exp (-Real.log x / 2) ≤ (eHalfZ : ℝ) / (fpS : ℝ))
    (he_one : Real.exp (-Real.log x) ≤ (eOneZ : ℝ) / (fpS : ℝ))
    (he_two : Real.exp (-2 * Real.log x) ≤ (eTwoZ : ℝ) / (fpS : ℝ))
    (he_stech : Real.exp (-Real.log x / ((97 / 10) * Real.log (c.T1 : ℝ))) ≤
      (eStechZ : ℝ) / (fpS : ℝ))
    (hcertEps : (3 * (c.etaInv + 1) * 10 ^ 20 : ℤ) +
      7 * (c.etaInv : ℤ) * ((c.etaInv + 2 : ℕ) : ℤ) * eHalfZ * 10 ^ 11 +
      16 * (c.etaInv : ℤ) ^ 2 * (235 * eStechZ + (c.tT1E15 : ℤ) * 10 ^ 5) *
        ((c.etaInv + 1 : ℕ) : ℤ) ^ 3 +
      24 * (c.etaInv : ℤ) ^ 2 * eOneZ * 10 ^ 11 +
      60 * (c.etaInv : ℤ) ^ 2 * ((c.log2EtaM + 2000 : ℕ) : ℤ) ^ 2 * eTwoZ * 10 ^ 5 ≤
      2 * (c.etaInv : ℤ) ^ 2 * (c.epsE6 : ℤ) * 10 ^ 14) :
    Chebyshev.psi x / x - 1 ≤ (c.epsE6 : ℝ) / 10 ^ 6 := by
  set η : ℝ := (1 : ℝ) / (c.etaInv : ℝ)
  set log2eta_ub : ℝ := (c.log2EtaM : ℝ) / 1000
  set eHalf : ℝ := (eHalfZ : ℝ)
  set eOne : ℝ := (eOneZ : ℝ)
  set eTwo : ℝ := (eTwoZ : ℝ)
  set eStech : ℝ := (eStechZ : ℝ)
  have hetaInv_ge : (50 : ℝ) ≤ (c.etaInv : ℝ) := by exact_mod_cast heta50
  have heta_pos : 0 < η := by simp only [η]; positivity
  have heta_le : η ≤ 1 / 50 := by
    simp only [η]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hetaInv_ge
  have hmaster := psi_div_x_sub_one_le hx_e10 heta_pos heta_le hT1_gt
  have hlog2eta_nn : 0 ≤ Real.log (2 / η) + 2 := by
    have : 1 ≤ 2 / η := by rw [le_div_iff₀ heta_pos]; linarith
    linarith [Real.log_nonneg this]
  have hker_eq : ((2 + 2 * η) / η) ^ 3 = (2 * ((c.etaInv : ℝ) + 1)) ^ 3 := by
    simp only [η]; field_simp [(by positivity : (c.etaInv : ℝ) ≠ 0)]
  have hcomb1 : Chebyshev.psi x / x - 1 ≤
      (3 / 2) * η + (3 / 2) * η ^ 2 +
      (7 / 2) * (1 + 2 * η) * (eHalf / (fpS : ℝ)) +
      ((235 / 10 ^ 11) * (eStech / (fpS : ℝ)) + (c.tT1E15 : ℝ) / 10 ^ 15) *
        (2 * ((c.etaInv : ℝ) + 1)) ^ 3 +
      12 * (eOne / (fpS : ℝ)) + 30 * (log2eta_ub + 2) ^ 2 * (eTwo / (fpS : ℝ)) := by
    refine hmaster.trans ?_
    rw [hker_eq]
    have hsq : (Real.log (2 / η) + 2) ^ 2 ≤ (log2eta_ub + 2) ^ 2 :=
      pow_le_pow_left₀ hlog2eta_nn (by linarith) 2
    gcongr
  refine hcomb1.trans ?_
  have hR : (3 * ((c.etaInv : ℝ) + 1) * 10 ^ 20 +
      7 * (c.etaInv : ℝ) * ((c.etaInv : ℝ) + 2) * eHalf * 10 ^ 11 +
      16 * (c.etaInv : ℝ) ^ 2 * (235 * eStech + (c.tT1E15 : ℝ) * 10 ^ 5) *
        ((c.etaInv : ℝ) + 1) ^ 3 +
      24 * (c.etaInv : ℝ) ^ 2 * eOne * 10 ^ 11 +
      60 * (c.etaInv : ℝ) ^ 2 * ((c.log2EtaM : ℝ) + 2000) ^ 2 * eTwo * 10 ^ 5) ≤
      2 * (c.etaInv : ℝ) ^ 2 * (c.epsE6 : ℝ) * 10 ^ 14 := by
    simp only [eHalf, eOne, eTwo, eStech]
    exact_mod_cast hcertEps
  have hetaInv_pos : (0 : ℝ) < (c.etaInv : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < 2 * (c.etaInv : ℝ) ^ 2 * 10 ^ 20 := by positivity
  rw [← sub_nonneg]
  have hid : (c.epsE6 : ℝ) / 10 ^ 6 -
      ((3 / 2) * η + (3 / 2) * η ^ 2 +
      (7 / 2) * (1 + 2 * η) * (eHalf / (fpS : ℝ)) +
      ((235 / 10 ^ 11) * (eStech / (fpS : ℝ)) + (c.tT1E15 : ℝ) / 10 ^ 15) *
        (2 * ((c.etaInv : ℝ) + 1)) ^ 3 +
      12 * (eOne / (fpS : ℝ)) + 30 * (log2eta_ub + 2) ^ 2 * (eTwo / (fpS : ℝ))) =
      (2 * (c.etaInv : ℝ) ^ 2 * (c.epsE6 : ℝ) * 10 ^ 14 -
        (3 * ((c.etaInv : ℝ) + 1) * 10 ^ 20 +
         7 * (c.etaInv : ℝ) * ((c.etaInv : ℝ) + 2) * eHalf * 10 ^ 11 +
         16 * (c.etaInv : ℝ) ^ 2 * (235 * eStech + (c.tT1E15 : ℝ) * 10 ^ 5) *
           ((c.etaInv : ℝ) + 1) ^ 3 +
         24 * (c.etaInv : ℝ) ^ 2 * eOne * 10 ^ 11 +
         60 * (c.etaInv : ℝ) ^ 2 * ((c.log2EtaM : ℝ) + 2000) ^ 2 * eTwo * 10 ^ 5)) /
        (2 * (c.etaInv : ℝ) ^ 2 * 10 ^ 20) := by
    simp only [η, log2eta_ub, fpS_def]; push_cast; field_simp [hetaInv_pos.ne']; ring
  rw [hid]; exact div_nonneg (by linarith) hden_pos.le

private lemma cert_rosser_ineq (c : CertInterval) {L : ℝ}
    (h10048 : 10048 ≤ c.loM) (hlohi : c.loM < c.hiM) (hdhi : c.dM < c.hiM)
    (hlo : (c.loM : ℝ) / 1000 ≤ L) (hhi : L ≤ (c.hiM : ℝ) / 1000)
    (hd0_le_L : (c.dM : ℝ) / 1000 ≤ L)
    (hcertRos : 20 * c.epsE6 * (c.hiM - c.dM) * c.loM * c.hiM +
      13863 * 10 ^ 6 * (2 * c.loM + 9000) * (c.hiM - c.dM) <
      2 * 10 ^ 7 * c.dM * c.loM * c.hiM) :
    (c.epsE6 : ℝ) / 10 ^ 6 * (L - (c.dM : ℝ) / 1000) +
      (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - ((c.dM : ℝ) / 1000) / L) <
      (c.dM : ℝ) / 1000 := by
  set lo : ℝ := (c.loM : ℝ) / 1000
  set hi : ℝ := (c.hiM : ℝ) / 1000
  set d0 : ℝ := (c.dM : ℝ) / 1000
  have hloM_pos : (0 : ℝ) < (c.loM : ℝ) := by
    have hloM_ge : (10048 : ℝ) ≤ c.loM := by exact_mod_cast h10048
    linarith
  have hhiM_pos : (0 : ℝ) < (c.hiM : ℝ) := by
    have hlohi' : (c.loM : ℝ) < c.hiM := by exact_mod_cast hlohi
    linarith
  have hlo_pos : 0 < lo := by simp only [lo]; positivity
  have hL_pos : 0 < L := lt_of_lt_of_le hlo_pos hlo
  have h1 : (c.epsE6 : ℝ) / 10 ^ 6 * (L - d0) ≤ (c.epsE6 : ℝ) / 10 ^ 6 * (hi - d0) := by gcongr
  have h2 : 1 + 9 / (2 * L) ≤ 1 + 9 / (2 * lo) := by gcongr
  have h3 : 1 - d0 / L ≤ 1 - d0 / hi := by
    have : d0 / hi ≤ d0 / L := div_le_div_of_nonneg_left (by positivity) hL_pos hhi
    linarith
  have h3_nn : 0 ≤ 1 - d0 / L := by
    have : d0 / L ≤ 1 := (div_le_one hL_pos).mpr hd0_le_L
    linarith
  have hstep : (c.epsE6 : ℝ) / 10 ^ 6 * (L - d0) +
      (13863 / 10000) * (1 + 9 / (2 * L)) * (1 - d0 / L) ≤
      (c.epsE6 : ℝ) / 10 ^ 6 * (hi - d0) +
      (13863 / 10000) * (1 + 9 / (2 * lo)) * (1 - d0 / hi) := by
    gcongr
  refine hstep.trans_lt ?_
  have hR : (20 * (c.epsE6 : ℝ) * ((c.hiM - c.dM : ℕ) : ℝ) * (c.loM : ℝ) * (c.hiM : ℝ) +
      13863 * 10 ^ 6 * (2 * (c.loM : ℝ) + 9000) * ((c.hiM - c.dM : ℕ) : ℝ)) <
      2 * 10 ^ 7 * (c.dM : ℝ) * (c.loM : ℝ) * (c.hiM : ℝ) := by exact_mod_cast hcertRos
  rw [Nat.cast_sub hdhi.le] at hR
  have hden_pos : (0 : ℝ) < 2 * 10 ^ 10 * (c.loM : ℝ) * (c.hiM : ℝ) := by positivity
  rw [← sub_pos]
  have hid : d0 - ((c.epsE6 : ℝ) / 10 ^ 6 * (hi - d0) +
      (13863 / 10000) * (1 + 9 / (2 * lo)) * (1 - d0 / hi)) =
      (2 * 10 ^ 7 * (c.dM : ℝ) * (c.loM : ℝ) * (c.hiM : ℝ) -
        (20 * (c.epsE6 : ℝ) * ((c.hiM : ℝ) - (c.dM : ℝ)) * (c.loM : ℝ) * (c.hiM : ℝ) +
         13863 * 10 ^ 6 * (2 * (c.loM : ℝ) + 9000) * ((c.hiM : ℝ) - (c.dM : ℝ)))) /
        (2 * 10 ^ 10 * (c.loM : ℝ) * (c.hiM : ℝ)) := by
    simp only [lo, hi, d0]; field_simp [hloM_pos.ne', hhiM_pos.ne']; ring
  rw [hid]; exact div_pos (by linarith) hden_pos

private lemma checkCertInterval_sound (c : CertInterval) (hchk : checkCertInterval c = true)
    {m : ℕ} (hm : 2900 ≤ m)
    (hlo : (c.loM : ℝ) / 1000 ≤ Real.log ((m : ℝ) * Real.log (m : ℝ)))
    (hhi : Real.log ((m : ℝ) * Real.log (m : ℝ)) ≤ (c.hiM : ℝ) / 1000) :
    let x := (m : ℝ) * Real.log (m : ℝ)
    Chebyshev.theta x / Real.log x +
      Real.log 4 * (x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3) < (m : ℝ) := by
  unfold checkCertInterval at hchk
  set nHalf : ℕ := min (c.loM * 500000) (12 * fpS)
  set eHalfZ : ℤ := expNegSplit nHalf + 25
  set qStech : ℕ := (10 * c.loM * fpS) / (97 * c.logT1M)
  set eStechZ : ℤ := expNegSplit qStech + 25
  rw [strictInt_eq] at hchk
  set eOneZ : ℤ := (eHalfZ * eHalfZ) / (fpS : ℤ) + 1
  rw [strictInt_eq] at hchk
  set eTwoZ : ℤ := (eOneZ * eOneZ) / (fpS : ℤ) + 1
  simp only [strictInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h10048, hlohi⟩, heta50⟩, hT1_671⟩, hd2075⟩, hdhi⟩,
    hlogT1_1000⟩, hcertT1⟩, hcertD⟩, hcert2eta⟩, hcertTail⟩, ⟨hcertEps, hcertRos⟩⟩
  intro x
  set L : ℝ := Real.log x
  set lo : ℝ := (c.loM : ℝ) / 1000
  set d0 : ℝ := (c.dM : ℝ) / 1000
  set η : ℝ := (1 : ℝ) / (c.etaInv : ℝ)
  set T1 : ℝ := (c.T1 : ℝ)
  set logT1_ub : ℝ := (c.logT1M : ℝ) / 1000
  set log2eta_ub : ℝ := (c.log2EtaM : ℝ) / 1000
  have hlo10 : 10 ≤ lo := by
    have : (10048 : ℝ) ≤ (c.loM : ℝ) := by exact_mod_cast h10048
    simp only [lo]; linarith
  have hL10 : 10 ≤ L := hlo10.trans hlo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Real.lt_log_iff_exp_lt hm_pos]
    linarith [Real.exp_one_lt_d9]
  have hx0 : 0 < x := mul_pos hm_pos (by linarith)
  have hx_e10 : Real.exp 10 ≤ x := (Real.le_log_iff_exp_le hx0).mp hL10
  have hT1_gt : (671 : ℝ) < T1 := by simp only [T1]; exact_mod_cast hT1_671
  have hlogT1_le : Real.log T1 ≤ logT1_ub := by
    have hR : T1 * ((expNegSplit (c.logT1M * 1000000) + 25 : ℤ) : ℝ) ≤ (fpS : ℝ) := by
      simp only [T1]; exact_mod_cast hcertT1
    have h1 := log_le_of_expNegSplit (y := T1) (by linarith) (n := c.logT1M * 1000000) (by
      rw [mul_div_assoc', div_le_one (by norm_num [fpS_def])]; exact hR)
    have heq : ((c.logT1M * 1000000 : ℕ) : ℝ) / (fpS : ℝ) = logT1_ub := by
      simp only [logT1_ub, fpS_def]; push_cast; ring
    linarith
  have hlog2eta_le : Real.log (2 / η) ≤ log2eta_ub := by
    have h2eta : 2 / η = (2 * c.etaInv : ℕ) := by
      simp only [η]; push_cast; field_simp [(by positivity : (c.etaInv : ℝ) ≠ 0)]
    rw [h2eta]
    have hR : ((2 * c.etaInv : ℕ) : ℝ) *
        ((expNegSplit (c.log2EtaM * 1000000) + 25 : ℤ) : ℝ) ≤ (fpS : ℝ) := by
      exact_mod_cast hcert2eta
    have h1 := log_le_of_expNegSplit (y := ((2 * c.etaInv : ℕ) : ℝ)) (by
      have : (50 : ℝ) ≤ c.etaInv := by exact_mod_cast heta50
      push_cast; linarith) (n := c.log2EtaM * 1000000) (by
        rw [mul_div_assoc', div_le_one (by norm_num [fpS_def])]; exact hR)
    have heq : ((c.log2EtaM * 1000000 : ℕ) : ℝ) / (fpS : ℝ) = log2eta_ub := by
      simp only [log2eta_ub, fpS_def]; push_cast; ring
    linarith
  have hd0_le : d0 ≤ Real.log (Real.log (m : ℝ)) :=
    cert_d0_le c hm hlo10 hlo hd2075 hcertD
  have htail_le := cert_tail_le c hT1_gt hlogT1_1000 hlogT1_le hcertTail
  have he_half : Real.exp (-L / 2) ≤ (eHalfZ : ℝ) / (fpS : ℝ) := by
    have hn : (nHalf : ℝ) ≤ (c.loM * 500000 : ℕ) := by exact_mod_cast Nat.min_le_left _ _
    have hdiv : (nHalf : ℝ) / (fpS : ℝ) ≤ lo / 2 := by
      have heq : ((c.loM * 500000 : ℕ) : ℝ) / (fpS : ℝ) = lo / 2 := by
        simp only [lo, fpS_def]; push_cast; ring
      rw [← heq]; exact div_le_div_of_nonneg_right hn (by norm_num [fpS_def])
    calc Real.exp (-L / 2) ≤ Real.exp (-((nHalf : ℝ) / (fpS : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ (eHalfZ : ℝ) / (fpS : ℝ) := exp_neg_le_of_expNegSplit _
  have he_one : Real.exp (-L) ≤ (eOneZ : ℝ) / (fpS : ℝ) := by
    have hsq : Real.exp (-L) = (Real.exp (-L / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hsq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he_half 2).trans (sq_div_fpS_le eHalfZ)
  have he_two : Real.exp (-2 * L) ≤ (eTwoZ : ℝ) / (fpS : ℝ) := by
    have hsq : Real.exp (-2 * L) = (Real.exp (-L)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hsq]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he_one 2).trans (sq_div_fpS_le eOneZ)
  have he_stech : Real.exp (-L / ((97 / 10) * Real.log T1)) ≤ (eStechZ : ℝ) / (fpS : ℝ) :=
    cert_exp_stech_le c hlo10 hlo hT1_gt hlogT1_1000 hlogT1_le
  have hpsi_eps : Chebyshev.psi x / x - 1 ≤ (c.epsE6 : ℝ) / 10 ^ 6 :=
    cert_psi_eps_le c hx_e10 heta50 hT1_gt hlog2eta_le htail_le
      he_half he_one he_two he_stech hcertEps
  have hd0_le_L : d0 ≤ L := by
    have hL_eq : L = Real.log (m : ℝ) + Real.log (Real.log (m : ℝ)) := by
      simp only [L, x]; rw [Real.log_mul hm_pos.ne' (by linarith)]
    linarith
  refine rosser_of_psi_eps hm (by positivity) (by
    have : (2075 : ℝ) ≤ c.dM := by exact_mod_cast hd2075
    simp only [d0]; linarith) hpsi_eps hd0_le ?_
  exact cert_rosser_ineq c h10048 hlohi hdhi hlo hhi hd0_le_L hcertRos

private def cInt0 : CertInterval :=
  ⟨  10048,   10500, 2075,   75,   5000,  8519, 2309, 5012,  6806, 51761⟩

private def cInt1 : CertInterval :=
  ⟨  10500,   11300, 2097,   75,   5000,  8519, 2353, 5012,  6806, 46749⟩

private def cInt2 : CertInterval :=
  ⟨  11300,   14100, 2183,   75,   5000,  8519, 2426, 5012,  6806, 40281⟩

private def cInt3 : CertInterval :=
  ⟨  14100,   21000, 2438,   75,   5000,  8519, 2648, 5012,  6806, 30379⟩

private def cInt4 : CertInterval :=
  ⟨  21000,   31500, 2887,   75,   3000,  8008, 3046, 5012, 30667, 26775⟩

private def cInt5 : CertInterval :=
  ⟨  31500,   47000, 3333,   80,   3000,  8008, 3451, 5077, 30667, 25801⟩

private def cInt6 : CertInterval :=
  ⟨  47000,   70500, 3764,   80,   3000,  8008, 3852, 5077, 30667, 24596⟩

private def cInt7 : CertInterval :=
  ⟨  70500,  105000, 4193,   90,   3000,  8008, 4257, 5194, 30667, 22779⟩

private def cInt8 : CertInterval :=
  ⟨ 105000,  157000, 4608,  100,   3000,  8008, 4655, 5300, 30667, 20442⟩

private def cInt9 : CertInterval :=
  ⟨ 157000,  204000, 5023,  120,   3000,  8008, 5058, 5482, 30667, 17478⟩

private def cInt10 : CertInterval :=
  ⟨ 204000,  255000, 5291,  140,   3000,  8008, 5320, 5636, 30667, 15318⟩

private def cInt11 : CertInterval :=
  ⟨ 255000,  306000, 5519,  140,   5000,  8519, 5543, 5636,  6806, 13377⟩

private def cInt12 : CertInterval :=
  ⟨ 306000,  367000, 5704,  170,   5000,  8519, 5725, 5830,  6806, 11491⟩

private def cInt13 : CertInterval :=
  ⟨ 367000,  458000, 5889,  200,   5000,  8519, 5907, 5993,  6806,  9804⟩

private def cInt14 : CertInterval :=
  ⟨ 458000,  595000, 6113,  250,   8000,  8989, 6128, 6216,  1723,  7824⟩

private def cInt15 : CertInterval :=
  ⟨ 595000,  833000, 6377,  400,  14000,  9548, 6390, 6686,   339,  5926⟩

private def cInt16 : CertInterval :=
  ⟨ 833000, 1249000, 6716,  500,  25000, 10128, 6727, 6909,    63,  3587⟩

private def cInt17 : CertInterval :=
  ⟨1249000, 1800000, 7124, 1500,  50000, 10822, 7132, 8008,     9,  1705⟩

private lemma chk0 : checkCertInterval cInt0 = true := by decide

private lemma chk1 : checkCertInterval cInt1 = true := by decide

private lemma chk2 : checkCertInterval cInt2 = true := by decide

private lemma chk3 : checkCertInterval cInt3 = true := by decide

private lemma chk4 : checkCertInterval cInt4 = true := by decide

private lemma chk5 : checkCertInterval cInt5 = true := by decide

private lemma chk6 : checkCertInterval cInt6 = true := by decide

private lemma chk7 : checkCertInterval cInt7 = true := by decide

private lemma chk8 : checkCertInterval cInt8 = true := by decide

private lemma chk9 : checkCertInterval cInt9 = true := by decide

private lemma chk10 : checkCertInterval cInt10 = true := by decide

private lemma chk11 : checkCertInterval cInt11 = true := by decide

private lemma chk12 : checkCertInterval cInt12 = true := by decide

private lemma chk13 : checkCertInterval cInt13 = true := by decide

private lemma chk14 : checkCertInterval cInt14 = true := by decide

private lemma chk15 : checkCertInterval cInt15 = true := by decide

private lemma chk16 : checkCertInterval cInt16 = true := by decide

private lemma chk17 : checkCertInterval cInt17 = true := by decide

private def certIntervals : List CertInterval :=
  [ cInt0, cInt1, cInt2, cInt3, cInt4, cInt5, cInt6, cInt7, cInt8,
    cInt9, cInt10, cInt11, cInt12, cInt13, cInt14, cInt15, cInt16, cInt17 ]

private def checkChain : ℕ → List CertInterval → Bool
  | cur, [] => decide (cur = 1800000)
  | cur, c :: rest => decide (c.loM = cur) && checkCertInterval c && checkChain c.hiM rest

private lemma certIntervals_valid : checkChain 10048 certIntervals = true := by
  simp only [certIntervals, checkChain, chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8,
    chk9, chk10, chk11, chk12, chk13, chk14, chk15, chk16, chk17]
  decide

private lemma checkChain_covers {cur : ℕ} {cs : List CertInterval}
    (hchain : checkChain cur cs = true) {L : ℝ}
    (hlo : (cur : ℝ) / 1000 ≤ L) (hhi : L < 1800) :
    ∃ c ∈ cs, checkCertInterval c = true ∧
      (c.loM : ℝ) / 1000 ≤ L ∧ L ≤ (c.hiM : ℝ) / 1000 := by
  induction cs generalizing cur with
  | nil =>
      simp only [checkChain, decide_eq_true_eq] at hchain
      subst hchain
      norm_num at hlo
      linarith
  | cons c rest ih =>
      simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
      rcases hchain with ⟨⟨hcur, hchk⟩, hrest⟩
      by_cases hL : L ≤ (c.hiM : ℝ) / 1000
      · exact ⟨c, by simp, hchk, by rw [hcur]; exact hlo, hL⟩
      · obtain ⟨c', hc', hchk', hc'lo, hc'hi⟩ := ih hrest (le_of_not_ge hL)
        exact ⟨c', by simp [hc'], hchk', hc'lo, hc'hi⟩

/-! ### 2. Asymptotic Regime `L ≥ 1800` -/

private lemma large_term1_le {s : ℝ} (hs0 : (774 / 100 : ℝ) ≤ s) :
    60 * (s ^ 2 * Real.exp (-(72 / 100) * (s + 7 / 2))) ≤ 11 / 10 := by
  have hanti : AntitoneOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-(72 / 100) * (y + 7 / 2)))
      (Ici (774 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ fun y hy ↦ ?_
    · exact (continuous_pow 2 |>.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.add continuous_const)))).continuousOn
    · exact ((differentiable_pow 2).mul (Real.differentiable_exp.comp
        ((differentiable_id.add_const (7 / 2)).const_mul (-(72 / 100))))).differentiableOn
    · have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.exp (-(72 / 100) * (y + 7 / 2)))
          (y * (2 - (72 / 100) * y) * Real.exp (-(72 / 100) * (y + 7 / 2))) y := by
        have d1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * y) y := by
          simpa using hasDerivAt_pow 2 y
        have d2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(72 / 100) * (y + 7 / 2)))
            (Real.exp (-(72 / 100) * (y + 7 / 2)) * (-(72 / 100))) y := by
          simpa using (((hasDerivAt_id y).add_const (7 / 2)).const_mul (-(72 / 100))).exp
        exact (d1.mul d2).congr_deriv (by ring)
      rw [hd.deriv]
      have hy' : (774 / 100 : ℝ) < y := by simpa [interior_Ici] using hy
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
  have hval := hanti (show (774 / 100 : ℝ) ∈ Ici (774 / 100) from le_rfl) hs0 hs0
  have hexp_ub : Real.exp (-(72 / 100) * ((774 / 100 : ℝ) + 7 / 2)) ≤ 306 / 10 ^ 6 := by
    have hcert : expNegSplit 8092800000 + 25 ≤ 306000 := by decide
    have h1 := exp_neg_le_of_expNegSplit 8092800000
    have hR : ((expNegSplit 8092800000 + 25 : ℤ) : ℝ) ≤ 306000 := by exact_mod_cast hcert
    have heq : -(72 / 100 : ℝ) * (774 / 100 + 7 / 2) = -((8092800000 : ℝ) / (fpS : ℝ)) := by
      norm_num [fpS_def]
    rw [heq]
    calc Real.exp (-((8092800000 : ℝ) / (fpS : ℝ)))
        ≤ ((expNegSplit 8092800000 + 25 : ℤ) : ℝ) / (fpS : ℝ) := h1
      _ ≤ 306000 / (fpS : ℝ) := div_le_div_of_nonneg_right hR (by norm_num [fpS_def])
      _ = 306 / 10 ^ 6 := by norm_num [fpS_def]
  calc 60 * (s ^ 2 * Real.exp (-(72 / 100) * (s + 7 / 2)))
      ≤ 60 * ((774 / 100 : ℝ) ^ 2 * Real.exp (-(72 / 100) * (774 / 100 + 7 / 2))) := by linarith
    _ ≤ 60 * ((774 / 100 : ℝ) ^ 2 * (306 / 10 ^ 6)) := by gcongr
    _ ≤ 11 / 10 := by norm_num

private lemma large_term3_le {s : ℝ} (hs0 : (774 / 100 : ℝ) ≤ s) :
    let g3 : ℝ → ℝ := fun y ↦
      (216 / 100) * (y + 7 / 2) - 30 * y ^ 2 / ((97 / 10) * (y + 7 / 2))
    s ^ 2 * Real.exp (g3 s) ≤ (774 / 100 : ℝ) ^ 2 * 3000 := by
  intro g3
  have hg3_deriv : ∀ y : ℝ, 774 / 100 ≤ y →
      HasDerivAt (fun z : ℝ ↦ z ^ 2 * Real.exp (g3 z))
        ((2 * y + y ^ 2 * ((216 / 100) - (30 / (97 / 10)) *
          ((y ^ 2 + 7 * y) / (y + 7 / 2) ^ 2))) * Real.exp (g3 y)) y := by
    intro y hy
    have hy_pos : 0 < y + 7 / 2 := by linarith
    have dnum : HasDerivAt (fun z : ℝ ↦ 30 * z ^ 2) (60 * y) y :=
      ((hasDerivAt_pow 2 y).const_mul (30 : ℝ)).congr_deriv (by ring)
    have dden : HasDerivAt (fun z : ℝ ↦ (97 / 10 : ℝ) * (z + 7 / 2)) (97 / 10) y := by
      simpa using ((hasDerivAt_id y).add_const (7 / 2)).const_mul (97 / 10 : ℝ)
    have dquot := dnum.div dden (by positivity)
    have dlin : HasDerivAt (fun z : ℝ ↦ (216 / 100 : ℝ) * (z + 7 / 2)) (216 / 100) y := by
      simpa using ((hasDerivAt_id y).add_const (7 / 2)).const_mul (216 / 100 : ℝ)
    have dg3 : HasDerivAt g3
        ((216 / 100) - (30 / (97 / 10)) * ((y ^ 2 + 7 * y) / (y + 7 / 2) ^ 2)) y := by
      refine (dlin.sub dquot).congr_deriv ?_
      field_simp [hy_pos.ne']; ring
    have dy2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact (dy2.mul dg3.exp).congr_deriv (by ring)
  have hanti' : AntitoneOn (fun z : ℝ ↦ z ^ 2 * Real.exp (g3 z)) (Ici (774 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ fun y hy ↦ ?_
    · exact fun y hy ↦ (hg3_deriv y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦
        (hg3_deriv y (le_of_lt (by simpa [interior_Ici] using hy)))
          |>.differentiableAt.differentiableWithinAt
    · have hy' : (774 / 100 : ℝ) < y := by simpa [interior_Ici] using hy
      rw [(hg3_deriv y hy'.le).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hden_pos : (0 : ℝ) < (y + 7 / 2) ^ 2 := by positivity
      have hfrac : (9 / 10 : ℝ) ≤ (y ^ 2 + 7 * y) / (y + 7 / 2) ^ 2 := by
        rw [le_div_iff₀ hden_pos]; nlinarith
      have hg'_le :
          (216 / 100 : ℝ) - (30 / (97 / 10)) * ((y ^ 2 + 7 * y) / (y + 7 / 2) ^ 2) ≤
          -(1 / 2) := by
        linarith [mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 30 / (97 / 10))]
      have hmul : y ^ 2 *
          ((216 / 100 : ℝ) - (30 / (97 / 10)) * ((y ^ 2 + 7 * y) / (y + 7 / 2) ^ 2)) ≤
          y ^ 2 * (-(1 / 2)) := mul_le_mul_of_nonneg_left hg'_le (sq_nonneg y)
      nlinarith
  have hval_le := hanti' (show (774 / 100 : ℝ) ∈ Ici (774 / 100) from le_rfl) hs0 hs0
  have hg3_0 : g3 (774 / 100) ≤ 8 := by simp only [g3]; norm_num
  have hexp8 : Real.exp 8 ≤ 3000 := by
    have he := Real.exp_one_lt_d9
    have hpow : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hpow]
    have h2 : (Real.exp 1) ^ 2 ≤ 74 / 10 := by nlinarith [Real.exp_pos 1]
    have h4 : (Real.exp 1) ^ 4 ≤ (74 / 10) ^ 2 := by
      rw [show (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg (Real.exp 1)]
    have h8 : (Real.exp 1) ^ 8 ≤ ((74 / 10) ^ 2) ^ 2 := by
      rw [show (Real.exp 1) ^ 8 = ((Real.exp 1) ^ 4) ^ 2 by ring]
      nlinarith [pow_nonneg (Real.exp_pos 1).le 4]
    norm_num at h8; linarith
  calc s ^ 2 * Real.exp (g3 s)
      ≤ (774 / 100 : ℝ) ^ 2 * Real.exp (g3 (774 / 100)) := hval_le
    _ ≤ (774 / 100 : ℝ) ^ 2 * 3000 := by
        gcongr; exact (Real.exp_le_exp.mpr hg3_0).trans hexp8

private lemma large_term4_le {s : ℝ} (hs0 : (774 / 100 : ℝ) ≤ s) :
    (135 / 4 : ℝ) * (s ^ 2 * (s + 7 / 2) * Real.exp (-(84 / 100) * (s + 7 / 2))) ≤ 181 / 100 := by
  have hanti4 : AntitoneOn
      (fun y : ℝ ↦ y ^ 2 * (y + 7 / 2) * Real.exp (-(84 / 100) * (y + 7 / 2)))
      (Ici (774 / 100)) := by
    have hd4 : ∀ y : ℝ, HasDerivAt
        (fun z : ℝ ↦ z ^ 2 * (z + 7 / 2) * Real.exp (-(84 / 100) * (z + 7 / 2)))
        (y * (3 * y + 7 - (84 / 100) * y * (y + 7 / 2)) *
          Real.exp (-(84 / 100) * (y + 7 / 2))) y := by
      intro y
      have d1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 * (z + 7 / 2)) (3 * y ^ 2 + 7 * y) y := by
        have da : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        have db : HasDerivAt (fun z : ℝ ↦ z + 7 / 2) 1 y := by
          simpa using (hasDerivAt_id y).add_const (7 / 2 : ℝ)
        exact (da.mul db).congr_deriv (by ring)
      have d2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-(84 / 100) * (z + 7 / 2)))
          (Real.exp (-(84 / 100) * (y + 7 / 2)) * (-(84 / 100))) y := by
        simpa using (((hasDerivAt_id y).add_const (7 / 2)).const_mul (-(84 / 100))).exp
      exact (d1.mul d2).congr_deriv (by ring)
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun y _ ↦ (hd4 y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd4 y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [(hd4 y).deriv]
    have hy' : (774 / 100 : ℝ) < y := by simpa [interior_Ici] using hy
    have hneg : 3 * y + 7 - (84 / 100) * y * (y + 7 / 2) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg) (Real.exp_pos _).le
  have hval4 := hanti4 (show (774 / 100 : ℝ) ∈ Ici (774 / 100) from le_rfl) hs0 hs0
  have hexp4_ub : Real.exp (-(84 / 100) * ((774 / 100 : ℝ) + 7 / 2)) ≤ 794 / 10 ^ 7 := by
    have hcert : expNegSplit 9441600000 + 25 ≤ 79400 := by decide
    have h1 := exp_neg_le_of_expNegSplit 9441600000
    have hR : ((expNegSplit 9441600000 + 25 : ℤ) : ℝ) ≤ 79400 := by exact_mod_cast hcert
    have heq : -(84 / 100 : ℝ) * (774 / 100 + 7 / 2) = -((9441600000 : ℝ) / (fpS : ℝ)) := by
      norm_num [fpS_def]
    rw [heq]
    calc Real.exp (-((9441600000 : ℝ) / (fpS : ℝ)))
        ≤ ((expNegSplit 9441600000 + 25 : ℤ) : ℝ) / (fpS : ℝ) := h1
      _ ≤ 79400 / (fpS : ℝ) := div_le_div_of_nonneg_right hR (by norm_num [fpS_def])
      _ = 794 / 10 ^ 7 := by norm_num [fpS_def]
  calc (135 / 4 : ℝ) * (s ^ 2 * (s + 7 / 2) * Real.exp (-(84 / 100) * (s + 7 / 2)))
      ≤ (135 / 4) * ((774 / 100 : ℝ) ^ 2 * (774 / 100 + 7 / 2) *
          Real.exp (-(84 / 100) * (774 / 100 + 7 / 2))) := by linarith
    _ ≤ (135 / 4) * ((774 / 100 : ℝ) ^ 2 * (774 / 100 + 7 / 2) * (794 / 10 ^ 7)) := by gcongr
    _ ≤ 181 / 100 := by norm_num

private lemma large_tail_le {u : ℝ} (hu0 : (1124 / 100 : ℝ) ≤ u) :
    let T1 : ℝ := Real.exp u
    (1 / (3 * Real.pi * T1 ^ 3)) *
      (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
      (20 * Real.log T1 + 92) / T1 ^ 4 ≤ (1 / 8) * u * Real.exp (-3 * u) := by
  intro T1
  have hlogT1 : Real.log T1 = u := Real.log_exp u
  have hlog_div : Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ u := by
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, Real.log_exp]
    linarith [log_two_pi_ge_four_thirds]
  have hT1_10k : (10000 : ℝ) ≤ T1 := by
    have h10 : Real.exp 10 ≤ T1 := Real.exp_le_exp.mpr (by linarith)
    have he10 : (10000 : ℝ) ≤ Real.exp 10 := by
      have he := Real.exp_one_gt_d9
      have hpow : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [hpow]
      have h2 : (738 / 100 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      have h4 : (54 : ℝ) ≤ (Real.exp 1) ^ 4 := by
        rw [show (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 by ring]; nlinarith
      have h8 : (2900 : ℝ) ≤ (Real.exp 1) ^ 8 := by
        rw [show (Real.exp 1) ^ 8 = ((Real.exp 1) ^ 4) ^ 2 by ring]; nlinarith
      rw [show (Real.exp 1) ^ 10 = (Real.exp 1) ^ 8 * (Real.exp 1) ^ 2 by ring]; nlinarith
    linarith
  have hT1_3 : (T1 ^ 3)⁻¹ = Real.exp (-3 * u) := by
    simp only [T1, ← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; ring
  have hp1 : (1 / (3 * Real.pi * T1 ^ 3)) *
      (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤
      (1 / 9) * u * Real.exp (-3 * u) := by
    have hpi3 : (9 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_three]
    have hnn : 0 ≤ Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3 := by
      have : (1 : ℝ) ≤ T1 / (2 * Real.pi * Real.exp 1) := by
        rw [one_le_div (by positivity)]
        linarith [two_pi_exp_one_lt]
      linarith [Real.log_nonneg this]
    calc (1 / (3 * Real.pi * T1 ^ 3)) *
          (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3)
        ≤ (1 / (9 * T1 ^ 3)) * u :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr))
            hlog_div hnn (by positivity)
      _ = (1 / 9) * u * (T1 ^ 3)⁻¹ := by ring
      _ = (1 / 9) * u * Real.exp (-3 * u) := by rw [hT1_3]
  have hp2 : (20 * Real.log T1 + 92) / T1 ^ 4 ≤ (1 / 72) * u * Real.exp (-3 * u) := by
    rw [hlogT1, show T1 ^ 4 = T1 * T1 ^ 3 by ring, div_mul_eq_div_div, div_eq_mul_inv, hT1_3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private lemma large_term2_le {L η : ℝ} (hL1800 : 1800 ≤ L) (hη1 : η ≤ 1 / 50) :
    (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) * L ≤ 1 / 50 := by
  have hL_pos : 0 < L := by linarith
  have hexp : (L / 2) ^ 2 / 2 ≤ Real.exp (L / 2) := by
    have := Real.pow_div_factorial_le_exp (L / 2) (by linarith) 2
    simpa [Nat.factorial] using this
  have hinv : Real.exp (-L / 2) ≤ 8 / L ^ 2 := by
    rw [show -L / 2 = -(L / 2) by ring, Real.exp_neg,
      inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have h8 : L ^ 2 ≤ 8 * ((L / 2) ^ 2 / 2) := by ring_nf; linarith
    linarith
  calc (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) * L
      ≤ 4 * (8 / L ^ 2) * L := by
        have h1 : (7 / 2) * (1 + 2 * η) ≤ 4 := by linarith
        have h2 : (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) ≤ 4 * (8 / L ^ 2) :=
          mul_le_mul h1 hinv (Real.exp_pos _).le (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 hL_pos.le
    _ = 32 / L := by field_simp [hL_pos.ne']; norm_num
    _ ≤ 32 / 1800 := by gcongr
    _ ≤ 1 / 50 := by norm_num

private lemma large_term5_le {L η : ℝ} (hL1800 : 1800 ≤ L)
    (hlog_nn : 0 ≤ Real.log (2 / η) + 2) (hlog_le : Real.log (2 / η) + 2 ≤ L) :
    (12 * Real.exp (-L) + 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)) * L ≤ 1 / 25 := by
  have hL_pos : 0 < L := by linarith
  have h1 : 12 * Real.exp (-L) * L ≤ 1 / 1000 := by
    have hexp : L ^ 3 / 6 ≤ Real.exp L := by
      have := Real.pow_div_factorial_le_exp L hL_pos.le 3
      simpa [Nat.factorial] using this
    have hinv : Real.exp (-L) ≤ 6 / L ^ 3 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    calc 12 * Real.exp (-L) * L ≤ 12 * (6 / L ^ 3) * L := by gcongr
      _ = 72 / L ^ 2 := by field_simp [hL_pos.ne']; norm_num
      _ ≤ 72 / 1800 ^ 2 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have h2 : 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L) * L ≤ 39 / 1000 := by
    have hexp2 : (2 * L) ^ 4 / 24 ≤ Real.exp (2 * L) := by
      have := Real.pow_div_factorial_le_exp (2 * L) (by linarith) 4
      simpa [Nat.factorial] using this
    have hinv2 : Real.exp (-2 * L) ≤ 2 / L ^ 4 := by
      rw [show -2 * L = -(2 * L) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hL4 : L ^ 4 ≤ 2 * ((2 * L) ^ 4 / 24) := by
        have hpos : 0 ≤ L ^ 4 := by positivity
        have hid : 2 * ((2 * L) ^ 4 / 24) = (4 / 3) * L ^ 4 := by ring
        linarith
      linarith
    calc 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L) * L
        ≤ 30 * L ^ 2 * (2 / L ^ 4) * L := by gcongr
      _ = 60 / L := by field_simp [hL_pos.ne']; norm_num
      _ ≤ 60 / 1800 := by gcongr
      _ ≤ 39 / 1000 := by norm_num
  linarith

private lemma large_exp7_gt : (671 : ℝ) < Real.exp 7 := by
  have he := Real.exp_one_gt_d9
  have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [hpow]
  have h2 : (738 / 100 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
  have h3 : (20 : ℝ) ≤ (Real.exp 1) ^ 3 := by
    rw [show (Real.exp 1) ^ 3 = (Real.exp 1) ^ 2 * Real.exp 1 by ring]; nlinarith
  have h4 : (54 : ℝ) ≤ (Real.exp 1) ^ 4 := by
    rw [show (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 by ring]; nlinarith
  rw [show (Real.exp 1) ^ 7 = (Real.exp 1) ^ 4 * (Real.exp 1) ^ 3 by ring]; nlinarith

private lemma large_exp4_ge : (50 : ℝ) ≤ Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [hpow]
  have h2 : (738 / 100 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
  rw [show (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 by ring]; nlinarith

private lemma large_psi_bound {x : ℝ} (hx_pos : 0 < x) (hL1800 : (1800 : ℝ) ≤ Real.log x) :
    Chebyshev.psi x / x - 1 ≤ 4 / Real.log x := by
  set L : ℝ := Real.log x
  have hx_e10 : Real.exp 10 ≤ x := (Real.le_log_iff_exp_le hx_pos).mp (by linarith)
  set s : ℝ := Real.sqrt (L / 30)
  have hs0 : (774 / 100 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hL_eq_s : L = 30 * s ^ 2 := by
    simp only [s]; rw [Real.sq_sqrt (by linarith)]; ring
  set u : ℝ := s + 7 / 2
  have hu0 : (1124 / 100 : ℝ) ≤ u := by simp only [u]; linarith
  set T1 : ℝ := Real.exp u
  set η : ℝ := Real.exp (-(72 / 100) * u)
  have hT1_gt : (671 : ℝ) < T1 := lt_of_lt_of_le large_exp7_gt (Real.exp_le_exp.mpr (by linarith))
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 / 50 := by
    calc η ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 4)⁻¹ := Real.exp_neg 4
      _ ≤ 50⁻¹ := inv_anti₀ (by norm_num) large_exp4_ge
      _ = 1 / 50 := by norm_num
  have hmaster := psi_div_x_sub_one_le hx_e10 hη0 hη1 hT1_gt
  have hterm1 : ((3 / 2) * η + (3 / 2) * η ^ 2) * L ≤ 11 / 10 := by
    have h1 : ((3 / 2) * η + (3 / 2) * η ^ 2) * L ≤ 60 * (s ^ 2 * η) := by
      have hlin : (3 / 2) * η + (3 / 2) * η ^ 2 ≤ 2 * η := by nlinarith [sq_nonneg η, hη0, hη1]
      rw [hL_eq_s]
      calc ((3 / 2) * η + (3 / 2) * η ^ 2) * (30 * s ^ 2)
          ≤ (2 * η) * (30 * s ^ 2) := mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = 60 * (s ^ 2 * η) := by ring
    exact h1.trans (large_term1_le hs0)
  have hterm2 := large_term2_le hL1800 hη1
  have hker_le9 : ((2 + 2 * η) / η) ^ 3 ≤ 9 * Real.exp ((216 / 100) * u) := by
    have hnum : (2 + 2 * η) ^ 3 ≤ 9 := by nlinarith [sq_nonneg η, hη0, hη1]
    have hinv : (η⁻¹) ^ 3 = Real.exp ((216 / 100) * u) := by
      simp only [η, ← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    rw [div_pow, div_eq_mul_inv, ← inv_pow, hinv]
    exact mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le
  have hterm3 : (235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) *
      ((2 + 2 * η) / η) ^ 3 * L ≤ 12 / 100 := by
    rw [show Real.log T1 = u from Real.log_exp u]
    let g3 : ℝ → ℝ := fun y ↦
      (216 / 100) * (y + 7 / 2) - 30 * y ^ 2 / ((97 / 10) * (y + 7 / 2))
    have hcomb : Real.exp (-L / ((97 / 10) * u)) * Real.exp ((216 / 100) * u) =
        Real.exp (g3 s) := by
      rw [← Real.exp_add]; congr 1; simp only [g3, hL_eq_s, u]; ring
    calc (235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * u)) * ((2 + 2 * η) / η) ^ 3 * L
        ≤ (235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * u)) *
            (9 * Real.exp ((216 / 100) * u)) * (30 * s ^ 2) := by rw [← hL_eq_s]; gcongr
      _ = (235 / 10 ^ 11) * 9 * 30 * (s ^ 2 *
            (Real.exp (-L / ((97 / 10) * u)) * Real.exp ((216 / 100) * u))) := by ring
      _ = (235 / 10 ^ 11) * 9 * 30 * (s ^ 2 * Real.exp (g3 s)) := by rw [hcomb]
      _ ≤ (235 / 10 ^ 11) * 9 * 30 * ((774 / 100 : ℝ) ^ 2 * 3000) :=
            mul_le_mul_of_nonneg_left (large_term3_le hs0) (by positivity)
      _ ≤ 12 / 100 := by norm_num
  have hterm4 :
      ((1 / (3 * Real.pi * T1 ^ 3)) *
        (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
        (20 * Real.log T1 + 92) / T1 ^ 4) * ((2 + 2 * η) / η) ^ 3 * L ≤ 181 / 100 := by
    have htail_le := large_tail_le hu0
    have hexp_mul : Real.exp (-3 * u) * Real.exp ((216 / 100) * u) =
        Real.exp (-(84 / 100) * u) := by rw [← Real.exp_add]; congr 1; ring
    calc ((1 / (3 * Real.pi * T1 ^ 3)) *
            (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
            (20 * Real.log T1 + 92) / T1 ^ 4) * ((2 + 2 * η) / η) ^ 3 * L
        ≤ ((1 / 8) * u * Real.exp (-3 * u)) *
            (9 * Real.exp ((216 / 100) * u)) * (30 * s ^ 2) := by
          rw [← hL_eq_s]
          refine mul_le_mul_of_nonneg_right (mul_le_mul htail_le hker_le9 (by positivity)
            (by positivity)) (by linarith)
      _ = (135 / 4) * (s ^ 2 * u * (Real.exp (-3 * u) * Real.exp ((216 / 100) * u))) := by ring
      _ = (135 / 4) * (s ^ 2 * (s + 7 / 2) * Real.exp (-(84 / 100) * (s + 7 / 2))) := by
          rw [hexp_mul]
      _ ≤ 181 / 100 := large_term4_le hs0
  have hlog_nn : 0 ≤ Real.log (2 / η) + 2 := by
    have : 1 ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
    linarith [Real.log_nonneg this]
  have hlog_le : Real.log (2 / η) + 2 ≤ L := by
    rw [Real.log_div (by norm_num) hη0.ne']
    simp only [η, Real.log_exp]
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hs_sq : s ≤ s ^ 2 := by nlinarith
    rw [hL_eq_s]; simp only [u]; linarith
  have hterm5 := large_term5_le hL1800 hlog_nn hlog_le
  have hpsi_L : (Chebyshev.psi x / x - 1) * L ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hmaster (by linarith : 0 ≤ L)
    linarith
  exact (le_div_iff₀ (by linarith)).mpr hpsi_L

private lemma chebyshev_theta_upper_large {m : ℕ} (hm : 2900 ≤ m)
    (hL1800 : (1800 : ℝ) ≤ Real.log ((m : ℝ) * Real.log (m : ℝ))) :
    let x := (m : ℝ) * Real.log (m : ℝ)
    Chebyshev.theta x / Real.log x +
      Real.log 4 * (x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3) < (m : ℝ) := by
  intro x
  set L : ℝ := Real.log x
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge : (2900 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hm_pos]; linarith [Real.exp_one_lt_d9]
  have hx_pos : 0 < x := mul_pos hm_pos (by linarith)
  have hpsi_eps : Chebyshev.psi x / x - 1 ≤ 4 / L := large_psi_bound hx_pos hL1800
  have hd6 : (6 : ℝ) ≤ Real.log (Real.log (m : ℝ)) := by
    have h1 := log_m_ge_sub_log_of_L_ge hm (by norm_num : (10 : ℝ) ≤ 1800) hL1800
    have hlog1800 : Real.log 1800 ≤ 900 := by
      have h2 : (1800 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
      have hle := Real.log_le_log (by norm_num) h2
      rw [Real.log_pow] at hle
      have hl2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      push_cast at hle; linarith
    have he6 : Real.exp 6 ≤ 900 := by
      have he := Real.exp_one_lt_d9
      have hpow : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [hpow]
      have h2 : (Real.exp 1) ^ 2 ≤ 74 / 10 := by nlinarith [Real.exp_pos 1]
      have h4 : (Real.exp 1) ^ 4 ≤ (74 / 10) ^ 2 := by
        rw [show (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 by ring]
        nlinarith [sq_nonneg (Real.exp 1)]
      rw [show (Real.exp 1) ^ 6 = (Real.exp 1) ^ 4 * (Real.exp 1) ^ 2 by ring]
      nlinarith [sq_nonneg (Real.exp 1)]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  refine rosser_of_psi_eps hm (by positivity) (by norm_num) hpsi_eps hd6 ?_
  have h1 : (4 / L) * (L - 6) < 4 := by
    rw [show (4 / L) * (L - 6) = 4 - 24 / L by field_simp [(by linarith : L ≠ 0)]; ring]
    have : (0 : ℝ) < 24 / L := by positivity
    linarith
  have h2 : (13863 / 10000 : ℝ) * (1 + 9 / (2 * L)) * (1 - 6 / L) < 2 := by
    have ha : 1 + 9 / (2 * L) ≤ 1 + 9 / (2 * 1800) := by gcongr
    have hb : 1 - 6 / L ≤ 1 := by
      have : (0 : ℝ) ≤ 6 / L := by positivity
      linarith
    have hnn : 0 ≤ 1 - 6 / L := by
      have : 6 / L ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    nlinarith
  linarith

/-! ### 3. Main Exported Chebyshev Upper Bound for Rosser's Proof -/

public section

/-- Explicit Chebyshev `θ` inequality for all `m ≥ 2900` with `x = m * log m`:
`θ(x) / log x + log 4 * (x / (log x)^2 + (9/2) * x / (log x)^3) < m`. -/
theorem chebyshev_theta_upper_for_rosser {m : ℕ} (hm : 2900 ≤ m) :
    let x := (m : ℝ) * Real.log (m : ℝ)
    Chebyshev.theta x / Real.log x +
      Real.log 4 * (x / (Real.log x) ^ 2 + (9 / 2) * x / (Real.log x) ^ 3) < (m : ℝ) := by
  by_cases h1800 : (1800 : ℝ) ≤ Real.log ((m : ℝ) * Real.log (m : ℝ))
  · exact chebyshev_theta_upper_large hm h1800
  · obtain ⟨c, _, hchk, hlo, hhi⟩ :=
      checkChain_covers certIntervals_valid (L_ge_10048 hm) (lt_of_not_ge h1800)
    exact checkCertInterval_sound c hchk hm hlo hhi

end

end Complex
