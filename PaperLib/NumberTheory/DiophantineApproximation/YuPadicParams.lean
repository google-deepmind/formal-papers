module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCovolume
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicFeldman
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLocal

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Explicit Parameter System for Kunrui Yu's $p$-Adic Linear Forms Bound (under standard Lean axioms)

This module defines the explicit (under standard Lean axioms) parameter system (`yuKF`, `yuRSNat`,
`yuKSteps`,
`yuXNat`, `yuAVal`, `yuS0`, `yuS`, `yuLLogNat`, `yuFB3`, `yuEps`, `yuY0`, `yuL0`, `yuT0`, `yuU`,
`yuM`, `yuT`, `yuS'`, `yuT'`) for Kunrui Yu's (2007) $p$-adic Baker–Wüstholz proof and
establishes the elementary numerical inequalities, parameter bounds, covering-radius condition
`yu_hcov_holds`, and Siegel box-counting inequality `yu_hcount_holds`.

All definitions and proofs are purely elementary real and natural-number analysis independent of
number-field typeclasses.
-/

public section

namespace NumberField.YuPadic

section ElementaryBounds

theorem exp_one_lt_272_div_100 : Real.exp 1 < 272 / 100 := by
  have h := Real.exp_one_lt_d9
  linarith

theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  linarith

theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have h := Real.log_two_lt_d9
  linarith

theorem sixty_nine_hundredths_lt_log_two : (69 / 100 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

theorem one_div_yuRho_mul_log_lt_two {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) :
    1 / (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) < 2 := by
  have h1 := one_div_yuRho_mul_log_le hp he hf
  have h2 : (2 : ℝ) / Real.log 3 < 2 := by
    rw [div_lt_iff₀ (by linarith [one_lt_log_three])]
    linarith [one_lt_log_three]
  exact lt_of_le_of_lt h1 h2

theorem yuQ_div_yuRho_mul_log_lt_three {p e f : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) :
    (yuQ p e : ℝ) / (yuRho p e * (f : ℝ) * Real.log (p : ℝ)) < 3 := by
  have h1 := yuQ_div_yuRho_mul_log_le hp he hf
  have hlog2 := sixty_nine_hundredths_lt_log_two
  have h2 : (2 : ℝ) / Real.log 2 < 3 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact lt_of_le_of_lt h1 h2

theorem pred_mul_natLog_le {p : ℕ} (hp : 2 ≤ p) (S : ℕ) : (p - 1) * Nat.log p S ≤ S := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp
  · have hpow : p ^ Nat.log p S ≤ S := Nat.pow_log_le_self p hS.ne'
    have haux : ∀ a : ℕ, (p - 1) * a ≤ p ^ a := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        have h1 : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
        calc (p - 1) * (a + 1) = (p - 1) * a + (p - 1) := by ring
          _ ≤ p ^ a + (p - 1) := by omega
          _ ≤ p ^ a + (p - 1) * p ^ a := by nlinarith
          _ = p ^ (a + 1) := by
              rw [pow_succ']
              have : 1 + (p - 1) = p := by omega
              nlinarith
    exact (haux (Nat.log p S)).trans hpow

theorem e_mul_natLog_le_yuRho_mul {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (S : ℕ) :
    (e : ℝ) * (Nat.log p S : ℝ) ≤ yuRho p e * (S : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hnat : ((p - 1 : ℕ) : ℝ) * (Nat.log p S : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast pred_mul_natLog_le hp2 S
  have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [hp1_eq] at hnat
  have hlog_le : (Nat.log p S : ℝ) ≤ (S : ℝ) / ((p : ℝ) - 1) :=
    (le_div_iff₀ hp1_pos).mpr (by linarith)
  calc (e : ℝ) * (Nat.log p S : ℝ)
      ≤ (e : ℝ) * ((S : ℝ) / ((p : ℝ) - 1)) := by gcongr
    _ = ((e : ℝ) / ((p : ℝ) - 1)) * (S : ℝ) := by ring
    _ ≤ yuRho p e * (S : ℝ) := by
        gcongr
        exact e_div_pred_le_yuRho hp he

theorem e_mul_natLog_le_two_mul_e_mul_log {p e B : ℕ} (hp : p.Prime) (hB : 1 ≤ B) :
    (e : ℝ) * (Nat.log p B : ℝ) ≤ 2 * (e : ℝ) * Real.log (B : ℝ) := by
  have hpow : ((p : ℝ) ^ Nat.log p B) ≤ (B : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (by omega)
  have hlog2 := sixty_nine_hundredths_lt_log_two
  have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hlog : (Nat.log p B : ℝ) * Real.log (p : ℝ) ≤ Real.log (B : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow
  have hle : (Nat.log p B : ℝ) ≤ 2 * Real.log (B : ℝ) := by
    have : (Nat.log p B : ℝ) * (69 / 100 : ℝ) ≤ Real.log (B : ℝ) := by
      calc (Nat.log p B : ℝ) * (69 / 100 : ℝ)
          ≤ (Nat.log p B : ℝ) * Real.log (p : ℝ) := by gcongr; linarith
        _ ≤ Real.log (B : ℝ) := hlog
    nlinarith
  have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith

theorem two_pow_clog_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpred : 2 ^ (Nat.clog 2 m - 1) < m := by
      simpa using Nat.pow_pred_clog_lt_self 2 hgt
    have hpos : 1 ≤ Nat.clog 2 m := by
      have : 0 < Nat.clog 2 m := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by simpa using hgt)
      omega
    have hsplit : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
    omega

theorem clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  exact Nat.le_of_lt Nat.lt_two_pow_self

theorem one_sub_mul_le_pow_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ 1 - t := by linarith
    have h2 : (1 - (k : ℝ) * t) * (1 - t) ≤ (1 - t) ^ k * (1 - t) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (k : ℝ) * t * t := by positivity
    nlinarith

theorem three_quarters_le_pow_one_sub_eps {r : ℕ} (hr : 1 ≤ r) :
    (3 / 4 : ℝ) ≤ (1 - 1 / (4 * (r : ℝ))) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have ht0 : (0 : ℝ) ≤ 1 / (4 * (r : ℝ)) := by positivity
  have ht1 : 1 / (4 * (r : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have h := one_sub_mul_le_pow_real ht0 ht1 r
  have hmul : (r : ℝ) * (1 / (4 * (r : ℝ))) = 1 / 4 := by field_simp
  linarith

theorem pow_one_add_eps_le_two {r : ℕ} (hr : 1 ≤ r) :
    (1 + 1 / (4 * (r : ℝ))) ^ r ≤ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h1 : 1 + 1 / (4 * (r : ℝ)) ≤ Real.exp (1 / (4 * (r : ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (4 * (r : ℝ)))
  have h2 : (1 + 1 / (4 * (r : ℝ))) ^ r ≤ Real.exp (1 / 4) := by
    calc (1 + 1 / (4 * (r : ℝ))) ^ r
        ≤ (Real.exp (1 / (4 * (r : ℝ)))) ^ r := pow_le_pow_left₀ (by positivity) h1 r
      _ = Real.exp ((r : ℝ) * (1 / (4 * (r : ℝ)))) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp (1 / 4) := by congr 1; field_simp
  have h3 : Real.exp (1 / 4) ≤ 2 := by
    have hpow4 : Real.exp (1 / 4) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      have : (4 : ℕ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [this]
      linarith [exp_one_lt_272_div_100]
    by_contra hlt
    push Not at hlt
    have hge : (2 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by omega)
    linarith
  exact h2.trans h3

theorem pow_succ_le_factorial_mul_exp (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) ^ r ≤ (r.factorial : ℝ) * (272 / 100 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hratio : (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) ≤ 272 / 100 := by
      have hdiv : ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) =
          1 + 1 / ((r + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hdiv]
      calc (1 + 1 / ((r + 1 : ℕ) : ℝ)) ^ (r + 1)
          ≤ (Real.exp (1 / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) := by
            gcongr
            simpa [add_comm] using Real.add_one_le_exp (1 / ((r + 1 : ℕ) : ℝ))
        _ = Real.exp (((r + 1 : ℕ) : ℝ) * (1 / ((r + 1 : ℕ) : ℝ))) := by
            rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by congr 1; field_simp
        _ ≤ 272 / 100 := exp_one_lt_272_div_100.le
    have hstep : ((r + 2 : ℕ) : ℝ) ^ (r + 1) ≤
        ((r + 1 : ℕ) : ℝ) ^ (r + 1) * (272 / 100 : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hr1 _)] at hratio
      linarith
    calc ((r + 1 + 1 : ℕ) : ℝ) ^ (r + 1)
        ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1) * (272 / 100 : ℝ) := hstep
      _ = ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ r * (272 / 100 : ℝ) := by rw [pow_succ']
      _ ≤ ((r + 1 : ℕ) : ℝ) *
            ((r.factorial : ℝ) * (272 / 100 : ℝ) ^ r) * (272 / 100 : ℝ) := by gcongr
      _ = (((r + 1).factorial : ℕ) : ℝ) * (272 / 100 : ℝ) ^ (r + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring

theorem factorial_ge_seven_halves_mul_pow {r : ℕ} (hr : 2 ≤ r) :
    (7 / 2 : ℝ) * ((r : ℝ) / (272 / 100 : ℝ)) ^ r ≤ (r.factorial : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hratio : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ (272 / 100 : ℝ) := by
      have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
        push_cast; field_simp
      rw [hdiv]
      calc (1 + 1 / (k : ℝ)) ^ k
          ≤ (Real.exp (1 / (k : ℝ))) ^ k := by
            gcongr
            simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by congr 1; field_simp
        _ ≤ 272 / 100 := exp_one_lt_272_div_100.le
    have hpow : (((k + 1 : ℕ) : ℝ) / (272 / 100 : ℝ)) ^ (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / (272 / 100 : ℝ)) ^ k := by
      rw [pow_succ']
      have h1 : (((k + 1 : ℕ) : ℝ) / (272 / 100 : ℝ)) ^ k =
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (272 / 100 : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp
      rw [h1]
      calc (((k + 1 : ℕ) : ℝ) / (272 / 100 : ℝ)) *
              ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / (272 / 100 : ℝ)) ^ k)
          ≤ (((k + 1 : ℕ) : ℝ) / (272 / 100 : ℝ)) *
              ((272 / 100 : ℝ) * ((k : ℝ) / (272 / 100 : ℝ)) ^ k) := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / (272 / 100 : ℝ)) ^ k := by ring
    calc (7 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) / (272 / 100 : ℝ)) ^ (k + 1)
        ≤ (7 / 2 : ℝ) *
            (((k + 1 : ℕ) : ℝ) * ((k : ℝ) / (272 / 100 : ℝ)) ^ k) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * ((7 / 2 : ℝ) * ((k : ℝ) / (272 / 100 : ℝ)) ^ k) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by gcongr
      _ = (((k + 1).factorial : ℕ) : ℝ) := by rw [Nat.factorial_succ, Nat.cast_mul]

theorem unitBallVol_le_two_pow (k : ℕ) : unitBallVol k ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [unitBallVol_zero]
  | succ k ih =>
    calc unitBallVol (k + 1) ≤ 2 * unitBallVol k := unitBallVol_succ_le_two_mul k
      _ ≤ 2 * (2 : ℝ) ^ k := by gcongr
      _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']

theorem choose_le_pow_self (m k : ℕ) : ((m.choose k : ℕ) : ℝ) ≤ (m : ℝ) ^ k := by
  have h1 : k.factorial * m.choose k ≤ m ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  have h2 : m.choose k ≤ m ^ k := by
    have hf : 1 ≤ k.factorial := Nat.factorial_pos k
    exact le_trans (Nat.le_mul_of_pos_left _ hf) h1
  exact_mod_cast h2

theorem choose_mul_pow_le_add_pow {r k : ℕ} (hk : k ≤ r) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (r.choose k : ℝ) * a ^ (r - k) * b ^ k ≤ (a + b) ^ r := by
  rw [add_pow]
  have hsum := Finset.single_le_sum
    (f := fun i ↦ a ^ i * b ^ (r - i) * (r.choose i : ℝ))
    (fun i _ ↦ by positivity) (Finset.mem_range.mpr (show r - k < r + 1 by omega))
  have hsub : r - (r - k) = k := Nat.sub_sub_self hk
  have hch : r.choose (r - k) = r.choose k := Nat.choose_symm hk
  rw [hsub, hch] at hsum
  linarith

theorem sqrt_pow_le_pow_pred {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    Real.sqrt (n : ℝ) ^ r ≤ (n : ℝ) ^ (r - 1) := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (Real.sqrt (n : ℝ) ^ r) ^ 2 ≤ ((n : ℝ) ^ (r - 1)) ^ 2 := by
    rw [← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt hn_nn, ← pow_mul]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact pow_le_pow_right₀ hn1 (by omega)
  nlinarith [pow_nonneg (Real.sqrt_nonneg (n : ℝ)) r, pow_nonneg hn_nn (r - 1)]

end ElementaryBounds

section ParamDefs

/-- Feldman degree parameter `k_F = max 2 ⌈log B⌉₊`. -/
noncomputable def yuKF (B : ℕ) : ℕ :=
  max 2 ⌈Real.log (B : ℝ)⌉₊

theorem yuKF_def (B : ℕ) : yuKF B = max 2 ⌈Real.log (B : ℝ)⌉₊ := by rfl

/-- Pure-`ℕ` target size for the extrapolation step count `2 ^ K`. -/
def yuRSNat (d r : ℕ) : ℕ :=
  4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4)

theorem yuRSNat_def (d r : ℕ) :
    yuRSNat d r = 4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by rfl

/-- Number of Schwarz extrapolation rounds `K = ⌈log₂(yuRSNat d r)⌉`. -/
def yuKSteps (d r : ℕ) : ℕ :=
  Nat.clog 2 (yuRSNat d r)

theorem yuKSteps_def (d r : ℕ) : yuKSteps d r = Nat.clog 2 (yuRSNat d r) := by rfl

/-- Ratio parameter `X_r = (28 d^2 + 28 K d) n`. -/
def yuXNat (n d r : ℕ) : ℕ :=
  (28 * d * d + 28 * yuKSteps d r * d) * n

theorem yuXNat_def (n d r : ℕ) :
    yuXNat n d r = (28 * d * d + 28 * yuKSteps d r * d) * n := by rfl

/-- Optimal sublattice weight `A = (14 / 25) * (X_{max 2 n} + 1)`. -/
noncomputable def yuAVal (n d : ℕ) : ℝ :=
  (14 / 25 : ℝ) * ((yuXNat n d (max 2 n) : ℝ) + 1)

theorem yuAVal_def (n d : ℕ) :
    yuAVal n d = (14 / 25 : ℝ) * ((yuXNat n d (max 2 n) : ℝ) + 1) := by rfl

/-- Initial extrapolation point count `S_0 = 286 d k_F + 33`. -/
noncomputable def yuS0 (d B : ℕ) : ℕ :=
  286 * d * yuKF B + 33

theorem yuS0_def (d B : ℕ) : yuS0 d B = 286 * d * yuKF B + 33 := by rfl

/-- Extrapolation schedule `S_k = 2^k S_0`. -/
noncomputable def yuS (d B k : ℕ) : ℕ :=
  2 ^ k * yuS0 d B

theorem yuS_def (d B k : ℕ) : yuS d B k = 2 ^ k * yuS0 d B := by rfl

/-- Integer logarithmic upper bound `L_log = K + ⌈log₂(319 d)⌉ + 3`. -/
def yuLLogNat (d r : ℕ) : ℕ :=
  yuKSteps d r + Nat.clog 2 (319 * d) + 3

theorem yuLLogNat_def (d r : ℕ) :
    yuLLogNat d r = yuKSteps d r + Nat.clog 2 (319 * d) + 3 := by rfl

/-- Budget-3 scaling factor `F_B3 = 45 d L_log + 32`. -/
def yuFB3 (d r : ℕ) : ℕ :=
  45 * d * yuLLogNat d r + 32

theorem yuFB3_def (d r : ℕ) : yuFB3 d r = 45 * d * yuLLogNat d r + 32 := by rfl

/-- Covering-radius slack `ε = 1 / (4 r)`. -/
noncomputable def yuEps (r : ℕ) : ℝ :=
  1 / (4 * (r : ℝ))

theorem yuEps_def (r : ℕ) : yuEps r = 1 / (4 * (r : ℝ)) := by rfl

/-- Continuous target degree `Y_0` parameterized by `volRatio = cubeSliceVol / latCovolume`. -/
noncomputable def yuY0 (n d B r : ℕ) (volRatio : ℝ) : ℝ :=
  (2 * (d : ℝ) * (yuS0 d B : ℝ)) *
    (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
    ((1 - yuEps r) ^ r * volRatio)

theorem yuY0_def (n d B r : ℕ) (volRatio : ℝ) :
    yuY0 n d B r volRatio =
      (2 * (d : ℝ) * (yuS0 d B : ℝ)) *
        (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
        ((1 - yuEps r) ^ r * volRatio) := by rfl

/-- Polynomial degree bound `L_0 = ⌈Y_0⌉₊ + 1`. -/
noncomputable def yuL0 (n d B r : ℕ) (volRatio : ℝ) : ℕ :=
  ⌈yuY0 n d B r volRatio⌉₊ + 1

theorem yuL0_def (n d B r : ℕ) (volRatio : ℝ) :
    yuL0 n d B r volRatio = ⌈yuY0 n d B r volRatio⌉₊ + 1 := by rfl

/-- Initial derivative order `T_0 = ⌈L_0 F_B3 / S_0⌉₊`. -/
noncomputable def yuT0 (n d B r : ℕ) (volRatio : ℝ) : ℕ :=
  ⌈(yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ)⌉₊

theorem yuT0_def (n d B r : ℕ) (volRatio : ℝ) :
    yuT0 n d B r volRatio =
      ⌈(yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ)⌉₊ := by rfl

/-- Box radius `U = T_0 / X_r`. -/
noncomputable def yuU (n d B r : ℕ) (volRatio : ℝ) : ℝ :=
  (yuT0 n d B r volRatio : ℝ) / (yuXNat n d r : ℝ)

theorem yuU_def (n d B r : ℕ) (volRatio : ℝ) :
    yuU n d B r volRatio = (yuT0 n d B r volRatio : ℝ) / (yuXNat n d r : ℝ) := by rfl

/-- Extrapolation step size `M_k`. -/
noncomputable def yuM (n d B r : ℕ) (volRatio : ℝ) (k : ℕ) : ℕ :=
  ⌊(7 / 50 : ℝ) * (yuT0 n d B r volRatio : ℝ) / (2 : ℝ) ^ k +
    3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) * yuU n d B r volRatio⌋₊ + 1

theorem yuM_def (n d B r : ℕ) (volRatio : ℝ) (k : ℕ) :
    yuM n d B r volRatio k =
      ⌊(7 / 50 : ℝ) * (yuT0 n d B r volRatio : ℝ) / (2 : ℝ) ^ k +
        3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) *
          yuU n d B r volRatio⌋₊ + 1 := by rfl

/-- Derivative schedule `T_0, T_1, ...` defined recursively by `T_{k+1} = T_k - M_k`. -/
noncomputable def yuT (n d B r : ℕ) (volRatio : ℝ) : ℕ → ℕ
  | 0 => yuT0 n d B r volRatio
  | k + 1 => yuT n d B r volRatio k - yuM n d B r volRatio k

@[simp]
theorem yuT_zero (n d B r : ℕ) (volRatio : ℝ) :
    yuT n d B r volRatio 0 = yuT0 n d B r volRatio := by rfl

theorem yuT_succ (n d B r : ℕ) (volRatio : ℝ) (k : ℕ) :
    yuT n d B r volRatio (k + 1) =
      yuT n d B r volRatio k - yuM n d B r volRatio k := by rfl

/-- Multiplicity-estimate point parameter `S' = (S_K - 1) / (r + 1)`. -/
noncomputable def yuS' (d B r : ℕ) : ℕ :=
  (yuS d B (yuKSteps d r) - 1) / (r + 1)

theorem yuS'_def (d B r : ℕ) : yuS' d B r = (yuS d B (yuKSteps d r) - 1) / (r + 1) := by rfl

/-- Multiplicity-estimate derivative parameter `T' = T_K / (r + 1)`. -/
noncomputable def yuT' (n d B r : ℕ) (volRatio : ℝ) : ℕ :=
  yuT n d B r volRatio (yuKSteps d r) / (r + 1)

theorem yuT'_def (n d B r : ℕ) (volRatio : ℝ) :
    yuT' n d B r volRatio = yuT n d B r volRatio (yuKSteps d r) / (r + 1) := by rfl

end ParamDefs

section BasicParamBounds

theorem yuKF_ge_two (B : ℕ) : 2 ≤ yuKF B := le_max_left 2 _

theorem log_le_yuKF (B : ℕ) : Real.log (B : ℝ) ≤ (yuKF B : ℝ) := by
  rw [yuKF_def]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.log (B : ℝ)⌉₊)

theorem one_lt_log_of_three_le {B : ℕ} (hB : 3 ≤ B) : (1 : ℝ) < Real.log (B : ℝ) :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hB))

theorem yuKF_le_two_mul_log {B : ℕ} (hB : 3 ≤ B) :
    (yuKF B : ℝ) ≤ 2 * Real.log (B : ℝ) := by
  have hlog1 : (1 : ℝ) < Real.log (B : ℝ) := one_lt_log_of_three_le hB
  rw [yuKF_def, Nat.cast_max, Nat.cast_ofNat]
  refine max_le (by linarith) ?_
  by_cases h2 : Real.log (B : ℝ) ≤ 2
  · have hceil : ⌈Real.log (B : ℝ)⌉₊ ≤ 2 := Nat.ceil_le.mpr (by norm_num; exact h2)
    have hceilR : (⌈Real.log (B : ℝ)⌉₊ : ℝ) ≤ 2 := by exact_mod_cast hceil
    linarith
  · push Not at h2
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.log (B : ℝ))
    linarith

theorem yuRSNat_pos {d : ℕ} (hd : 1 ≤ d) (r : ℕ) : 1 ≤ yuRSNat d r := by
  rw [yuRSNat_def]
  have h1 : 1 ≤ 13 ^ r := Nat.one_le_pow r 13 (by omega)
  have h2 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (by omega)
  have h3 : 1 ≤ Nat.clog 2 d + 4 := by omega
  calc 1 = 1 * 1 * 1 * 1 * 1 := by norm_num
    _ ≤ 4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by gcongr; omega

theorem yuKSteps_ge_three_mul_add_four {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    3 * r + 4 ≤ yuKSteps d r := by
  rw [yuKSteps_def]
  have hlt : 2 ^ (3 * r + 3) < yuRSNat d r := by
    rw [yuRSNat_def]
    have hpow : 2 ^ (3 * r) ≤ 13 ^ r := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num : 2 ^ 3 ≤ 13) r
    have h1 : 2 ^ (3 * r + 3) = 8 * 2 ^ (3 * r) := by rw [pow_add]; ring
    have h2 : 9 ≤ (r + 1) ^ 2 := by nlinarith
    have h3 : 16 * 9 * 2 ^ (3 * r) ≤ 4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by
      have h4 : 4 ≤ Nat.clog 2 d + 4 := by omega
      have h5 : 4 * 1 * 9 * 2 ^ (3 * r) * 4 ≤
          4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by gcongr
      linarith
    have hpow_pos : 1 ≤ 2 ^ (3 * r) := Nat.one_le_pow _ 2 (by omega)
    omega
  have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
  omega

theorem yuKSteps_ge_13 {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) : 13 ≤ yuKSteps d r := by
  rw [yuKSteps_def]
  have hlt : 2 ^ 12 < yuRSNat d r := by
    rw [yuRSNat_def]
    have h1 : 13 ^ 2 ≤ 13 ^ r := Nat.pow_le_pow_right (by omega) hr
    have h2 : 9 ≤ (r + 1) ^ 2 := by nlinarith
    have h3 : 4 * 1 * 9 * 13 ^ 2 * 4 ≤
        4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by
      have : 4 ≤ Nat.clog 2 d + 4 := by omega
      gcongr
    omega
  have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
  omega

theorem clog_le_yuKSteps (d r : ℕ) : Nat.clog 2 d ≤ yuKSteps d r := by
  rw [yuKSteps_def]
  refine Nat.clog_mono_right 2 ?_
  rw [yuRSNat_def]
  have h1 : 1 ≤ 4 * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by
    have h13 : 1 ≤ 13 ^ r := Nat.one_le_pow r 13 (by omega)
    have hsq : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow 2 (r + 1) (by omega)
    have h4 : 1 ≤ Nat.clog 2 d + 4 := by omega
    calc 1 = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 4 * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) := by gcongr; omega
  have heq : 4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4) =
      d * (4 * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4)) := by ring
  rw [heq]
  exact Nat.le_mul_of_pos_right d h1

theorem yuKSteps_le {d r : ℕ} (hr : 2 ≤ r) :
    yuKSteps d r ≤ 5 * r + 2 * Nat.clog 2 d + 6 := by
  rw [yuKSteps_def, Nat.clog_le_iff_le_pow one_lt_two, yuRSNat_def]
  have hsq : 4 * (r + 1) ^ 2 ≤ 2 ^ (r + 4) := by
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk_sq : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      calc 4 * (k + 1 + 1) ^ 2 ≤ 2 * (4 * (k + 1) ^ 2) := by nlinarith
        _ ≤ 2 * 2 ^ (k + 4) := by gcongr
        _ = 2 ^ (k + 1 + 4) := by
            conv_rhs => rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ']
  have h13 : 13 ^ r ≤ 2 ^ (4 * r) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num : 13 ≤ 2 ^ 4) r
  have hd_pow : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog one_lt_two d
  have hcd : Nat.clog 2 d + 4 ≤ 2 ^ (Nat.clog 2 d + 2) := by
    generalize Nat.clog 2 d = c
    induction c with
    | zero => norm_num
    | succ c ih =>
      calc c + 1 + 4 ≤ 2 * (c + 4) := by omega
        _ ≤ 2 * 2 ^ (c + 2) := by gcongr
        _ = 2 ^ (c + 1 + 2) := by
            conv_rhs => rw [show c + 1 + 2 = (c + 2) + 1 by omega, pow_succ']
  calc 4 * d * (r + 1) ^ 2 * 13 ^ r * (Nat.clog 2 d + 4)
      = (4 * (r + 1) ^ 2) * 13 ^ r * d * (Nat.clog 2 d + 4) := by ring
    _ ≤ 2 ^ (r + 4) * 2 ^ (4 * r) * 2 ^ Nat.clog 2 d * 2 ^ (Nat.clog 2 d + 2) := by gcongr
    _ = 2 ^ (5 * r + 2 * Nat.clog 2 d + 6) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; omega

theorem yuKSteps_mono_r {d r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    yuKSteps d r₁ ≤ yuKSteps d r₂ := by
  rw [yuKSteps_def, yuKSteps_def]
  refine Nat.clog_mono_right 2 ?_
  rw [yuRSNat_def, yuRSNat_def]
  gcongr

theorem yuXNat_mono_r {n d r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    yuXNat n d r₁ ≤ yuXNat n d r₂ := by
  rw [yuXNat_def, yuXNat_def]
  have := yuKSteps_mono_r (d := d) h
  gcongr

theorem yuXNat_pos {n d r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) : 1 ≤ yuXNat n d r := by
  rw [yuXNat_def]
  have h1 : 1 ≤ 28 * d * d + 28 * yuKSteps d r * d := by nlinarith
  exact Nat.mul_pos h1 hn

theorem yuXNat_ge_500 {n d r : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    500 ≤ yuXNat n d r := by
  rw [yuXNat_def]
  have hK := yuKSteps_ge_13 hd hr
  have h1 : 250 ≤ 28 * d * d + 28 * yuKSteps d r * d := by nlinarith
  nlinarith

theorem yuS0_ge {d B : ℕ} : 572 * d + 33 ≤ yuS0 d B := by
  rw [yuS0_def]
  have := yuKF_ge_two B
  nlinarith

theorem yuS0_pos {d B : ℕ} : 1 ≤ yuS0 d B := by
  have := yuS0_ge (d := d) (B := B)
  omega

theorem yuS0_le {d B : ℕ} (hd : 1 ≤ d) (hB : 3 ≤ B) :
    (yuS0 d B : ℝ) ≤ 605 * (d : ℝ) * Real.log (B : ℝ) := by
  rw [yuS0_def]
  push_cast
  have hkF := yuKF_le_two_mul_log hB
  have hlog1 := one_lt_log_of_three_le hB
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

@[simp]
theorem yuS_zero (d B : ℕ) : yuS d B 0 = yuS0 d B := by
  simp [yuS_def]

theorem yuS_pos (d B k : ℕ) : 1 ≤ yuS d B k := by
  rw [yuS_def]
  exact Nat.mul_pos (Nat.one_le_pow k 2 (by omega)) yuS0_pos

theorem yuS_mono {d B k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : yuS d B k₁ ≤ yuS d B k₂ := by
  rw [yuS_def, yuS_def]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem clog_319_mul_le (d : ℕ) : Nat.clog 2 (319 * d) ≤ Nat.clog 2 d + 9 := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  have hd := Nat.le_pow_clog one_lt_two d
  calc 319 * d ≤ 512 * 2 ^ Nat.clog 2 d := by nlinarith
    _ = 2 ^ (Nat.clog 2 d + 9) := by rw [pow_add]; ring

theorem yuLLogNat_le_two_mul_K_add (d r : ℕ) :
    yuLLogNat d r ≤ 2 * yuKSteps d r + 12 := by
  rw [yuLLogNat_def]
  have h1 := clog_319_mul_le d
  have h2 := clog_le_yuKSteps d r
  omega

theorem yuLLogNat_le_three_mul {d r : ℕ} (hr : 2 ≤ r) :
    yuLLogNat d r ≤ 3 * (r + 1) * (Nat.clog 2 d + 4) := by
  rw [yuLLogNat_def]
  have h1 := yuKSteps_le (d := d) hr
  have h2 := clog_319_mul_le d
  nlinarith

theorem yuFB3_ge {d r : ℕ} : 45 * d * yuKSteps d r ≤ yuFB3 d r := by
  rw [yuFB3_def, yuLLogNat_def]
  nlinarith

theorem yuFB3_le_138 {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    yuFB3 d r ≤ 138 * d * yuKSteps d r := by
  rw [yuFB3_def]
  have hL := yuLLogNat_le_two_mul_K_add d r
  have hK := yuKSteps_ge_13 hd hr
  nlinarith

theorem yuFB3_le_138_mul_r_clog {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    yuFB3 d r ≤ 138 * d * (r + 1) * (Nat.clog 2 d + 4) := by
  rw [yuFB3_def]
  have hL := yuLLogNat_le_three_mul (d := d) hr
  have h1 : 32 ≤ 3 * d * (r + 1) * (Nat.clog 2 d + 4) := by
    have : 1 ≤ (r + 1) * (Nat.clog 2 d + 4) := by nlinarith
    nlinarith
  nlinarith

theorem yuAVal_pos {n d : ℕ} : 0 < yuAVal n d := by
  rw [yuAVal_def]
  positivity

theorem yuAVal_ge_sqrt_mul_div {n d f p : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hf : 1 ≤ f)
    (hp : p.Prime) :
    Real.sqrt (n : ℝ) * ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ))) ≤ yuAVal n d := by
  rw [yuAVal_def, yuXNat_def]
  have hlog2 := sixty_nine_hundredths_lt_log_two
  have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hflog : (69 / 100 : ℝ) ≤ (f : ℝ) * Real.log (p : ℝ) := by nlinarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK : (13 : ℝ) ≤ (yuKSteps d (max 2 n) : ℝ) := by
    exact_mod_cast yuKSteps_ge_13 hd (le_max_left 2 n)
  have hmid : (200 : ℝ) * (d : ℝ) ≤
      28 * (d : ℝ) * (d : ℝ) + 28 * (yuKSteps d (max 2 n) : ℝ) * (d : ℝ) := by nlinarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc Real.sqrt (n : ℝ) * ((d : ℝ) / ((f : ℝ) * Real.log (p : ℝ)))
      ≤ (n : ℝ) * ((d : ℝ) / (69 / 100 : ℝ)) := by gcongr
    _ ≤ (14 / 25 : ℝ) * ((200 * (d : ℝ)) * (n : ℝ) + 1) := by nlinarith
    _ ≤ (14 / 25 : ℝ) *
          (((28 * d * d + 28 * yuKSteps d (max 2 n) * d) * n : ℕ) + 1 : ℝ) := by
        push_cast; gcongr

theorem yuAVal_le_400 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    yuAVal n d ≤ 400 * ((n + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
  rw [yuAVal_def, yuXNat_def]
  have hK_le : yuKSteps d (max 2 n) ≤ 5 * max 2 n + 2 * Nat.clog 2 d + 6 :=
    yuKSteps_le (le_max_left 2 n)
  have hcd : Nat.clog 2 d ≤ d := clog_two_le_self d
  have hmax : max 2 n ≤ n + 1 := max_le (by omega) (by omega)
  have hK_nat : yuKSteps d (max 2 n) ≤ 5 * (n + 1) + 2 * d + 6 := by omega
  have hK : (yuKSteps d (max 2 n) : ℝ) ≤ 5 * ((n + 1 : ℕ) : ℝ) + 2 * (d : ℝ) + 6 := by
    exact_mod_cast hK_nat
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (28 : ℝ) * (d : ℝ) * (d : ℝ) + 28 * (yuKSteps d (max 2 n) : ℝ) * (d : ℝ) ≤
      28 * (d : ℝ) * (3 * (d : ℝ) + 5 * ((n + 1 : ℕ) : ℝ) + 6) := by nlinarith
  have h2 : (3 * (d : ℝ) + 5 * ((n + 1 : ℕ) : ℝ) + 6) ≤
      14 * ((n + 1 : ℕ) : ℝ) * (d : ℝ) := by push_cast; nlinarith
  have h3 : ((28 * d * d + 28 * yuKSteps d (max 2 n) * d) * n : ℝ) ≤
      (28 * (d : ℝ) * (14 * ((n + 1 : ℕ) : ℝ) * (d : ℝ))) * ((n + 1 : ℕ) : ℝ) := by
    have h12 : (28 : ℝ) * (d : ℝ) * (d : ℝ) +
        28 * (yuKSteps d (max 2 n) : ℝ) * (d : ℝ) ≤
        28 * (d : ℝ) * (14 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul h12 hnle (by positivity) (by positivity)
  have h4 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hsq1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hsq2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  push_cast at h3 h4 ⊢
  nlinarith

theorem yuAVal_ge_X_r {n d r : ℕ} (hr : r ≤ n) :
    (14 / 25 : ℝ) * ((yuXNat n d r : ℝ) + 1) ≤ yuAVal n d := by
  rw [yuAVal_def]
  have hle : yuXNat n d r ≤ yuXNat n d (max 2 n) := yuXNat_mono_r (hr.trans (le_max_right 2 n))
  have hleR : (yuXNat n d r : ℝ) ≤ (yuXNat n d (max 2 n) : ℝ) := by exact_mod_cast hle
  linarith

theorem yuEps_nonneg (r : ℕ) : 0 ≤ yuEps r := by
  rw [yuEps_def]; positivity

theorem yuEps_lt_one {r : ℕ} (hr : 1 ≤ r) : yuEps r < 1 := by
  rw [yuEps_def, div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

theorem one_sub_yuEps_pow_ge {r : ℕ} (hr : 1 ≤ r) :
    (3 / 4 : ℝ) ≤ (1 - yuEps r) ^ r := by
  rw [yuEps_def]
  exact three_quarters_le_pow_one_sub_eps hr

theorem one_sub_yuEps_pow_le_one {r : ℕ} (hr : 1 ≤ r) :
    (1 - yuEps r) ^ r ≤ 1 := by
  have h0 : 0 ≤ 1 - yuEps r := by linarith [yuEps_lt_one hr]
  have h1 : 1 - yuEps r ≤ 1 := by linarith [yuEps_nonneg r]
  exact pow_le_one₀ h0 h1

theorem one_add_yuEps_pow_le_two {r : ℕ} (hr : 1 ≤ r) :
    (1 + yuEps r) ^ r ≤ 2 := by
  rw [yuEps_def]
  exact pow_one_add_eps_le_two hr

end BasicParamBounds

section VolumeAndScheduleBounds

theorem yuY0_pos {n d B r : ℕ} {volRatio : ℝ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hvr : 0 < volRatio) : 0 < yuY0 n d B r volRatio := by
  rw [yuY0_def]
  have hS0 : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have hX : (0 : ℝ) < (yuXNat n d r : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have heps : (0 : ℝ) < (1 - yuEps r) ^ r :=
    lt_of_lt_of_le (by norm_num) (one_sub_yuEps_pow_ge hr)
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  positivity

theorem yuXNat_mul_delta_ge {n d r : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) :
    84 * (r : ℝ) * (n : ℝ) ≤ (yuXNat n d r : ℝ) * δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK : (3 * r : ℝ) ≤ (yuKSteps d r : ℝ) := by
    have := yuKSteps_ge_three_mul_add_four hd hr
    exact_mod_cast (show 3 * r ≤ yuKSteps d r by omega)
  have hXge : (28 : ℝ) * (yuKSteps d r : ℝ) * (d : ℝ) * (n : ℝ) ≤
      (yuXNat n d r : ℝ) := by
    rw [yuXNat_def]
    have hnat : 28 * yuKSteps d r * d * n ≤ (28 * d * d + 28 * yuKSteps d r * d) * n := by
      have : 28 * yuKSteps d r * d ≤ 28 * d * d + 28 * yuKSteps d r * d := by omega
      exact Nat.mul_le_mul_right n this
    exact_mod_cast hnat
  have hdδ : (1 : ℝ) ≤ (d : ℝ) * δ := by
    rwa [one_div, inv_le_iff_one_le_mul₀' hd_pos] at hδ
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ
  calc (84 : ℝ) * (r : ℝ) * (n : ℝ)
      ≤ 28 * (yuKSteps d r : ℝ) * (n : ℝ) := by nlinarith
    _ = (28 * (yuKSteps d r : ℝ) * (n : ℝ)) * 1 := by ring
    _ ≤ (28 * (yuKSteps d r : ℝ) * (n : ℝ)) * ((d : ℝ) * δ) := by gcongr
    _ = (28 * (yuKSteps d r : ℝ) * (d : ℝ) * (n : ℝ)) * δ := by ring
    _ ≤ (yuXNat n d r : ℝ) * δ := by gcongr

/-- Lower bound on `Y_0 / S_0` from `volRatio ≤ unitBallVol r * √n ^ r / δ ^ r`:
`2 * d * 42 ^ r ≤ yuY0 / yuS0`. -/
theorem yuY0_div_yuS0_ge {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    2 * (d : ℝ) * (42 : ℝ) ^ r ≤ yuY0 n d B r volRatio / (yuS0 d B : ℝ) := by
  have hS0_pos : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have heps_le : (1 - yuEps r) ^ r ≤ 1 := one_sub_yuEps_pow_le_one (by omega)
  have heps_pos : 0 < (1 - yuEps r) ^ r := lt_of_lt_of_le (by norm_num)
    (one_sub_yuEps_pow_ge (by omega))
  have hball : unitBallVol r ≤ (2 : ℝ) ^ r := unitBallVol_le_two_pow r
  have hden_le : (1 - yuEps r) ^ r * volRatio ≤
      (2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r / δ ^ r := by
    calc (1 - yuEps r) ^ r * volRatio ≤ 1 * volRatio := by gcongr
      _ = volRatio := one_mul _
      _ ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r := hvr_le
      _ ≤ (2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r / δ ^ r := by gcongr
  have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hXδ : 84 * (r : ℝ) * (n : ℝ) ≤ ((yuXNat n d r : ℝ) + 1) * δ := by
    have h1 := yuXNat_mul_delta_ge (n := n) hd hr hδ
    nlinarith
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hbase : (42 : ℝ) * (2 * Real.sqrt (n : ℝ) * (r : ℝ)) ≤
      ((yuXNat n d r : ℝ) + 1) * δ := by
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hpow : (42 : ℝ) ^ r * ((2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r * (r.factorial : ℝ)) ≤
      ((yuXNat n d r : ℝ) + 1) ^ r * δ ^ r := by
    calc (42 : ℝ) ^ r * ((2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r * (r.factorial : ℝ))
        ≤ (42 : ℝ) ^ r * ((2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r * (r : ℝ) ^ r) := by gcongr
      _ = (42 * (2 * Real.sqrt (n : ℝ) * (r : ℝ))) ^ r := by simp only [mul_pow]
      _ ≤ (((yuXNat n d r : ℝ) + 1) * δ) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = ((yuXNat n d r : ℝ) + 1) ^ r * δ ^ r := mul_pow _ _ r
  have hfrac : (42 : ℝ) ^ r ≤
      (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
        ((1 - yuEps r) ^ r * volRatio) := by
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [le_div_iff₀ (mul_pos heps_pos hvr_pos), le_div_iff₀ hfac_pos]
    calc (42 : ℝ) ^ r * ((1 - yuEps r) ^ r * volRatio) * (r.factorial : ℝ)
        ≤ (42 : ℝ) ^ r * ((2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r / δ ^ r) *
            (r.factorial : ℝ) := by gcongr
      _ = (42 : ℝ) ^ r * ((2 : ℝ) ^ r * Real.sqrt (n : ℝ) ^ r * (r.factorial : ℝ)) /
            δ ^ r := by ring
      _ ≤ (((yuXNat n d r : ℝ) + 1) ^ r * δ ^ r) / δ ^ r := by gcongr
      _ = ((yuXNat n d r : ℝ) + 1) ^ r := mul_div_cancel_right₀ _ (pow_pos hδ_pos r).ne'
  have hYdiv : yuY0 n d B r volRatio / (yuS0 d B : ℝ) =
      2 * (d : ℝ) * ((((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
        ((1 - yuEps r) ^ r * volRatio)) := by
    rw [yuY0_def]
    field_simp [hS0_pos.ne']
  rw [hYdiv]
  gcongr

theorem yuY0_ge_100 {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    100 ≤ yuY0 n d B r volRatio := by
  have h := yuY0_div_yuS0_ge (B := B) hn hd hr hδ hvr_pos hvr_le
  have hS0 : (1 : ℝ) ≤ (yuS0 d B : ℝ) := by exact_mod_cast yuS0_pos (d := d) (B := B)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h42 : (42 : ℝ) ^ 2 ≤ (42 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hY : 2 * (d : ℝ) * (42 : ℝ) ^ r * (yuS0 d B : ℝ) ≤ yuY0 n d B r volRatio := by
    rwa [le_div_iff₀ (by positivity)] at h
  have hprod : 2 * (1 : ℝ) * (42 : ℝ) ^ 2 * 1 ≤
      2 * (d : ℝ) * (42 : ℝ) ^ r * (yuS0 d B : ℝ) := by gcongr
  linarith

theorem yuL0_ge_two (n d B r : ℕ) (volRatio : ℝ)
    (hY : 0 < yuY0 n d B r volRatio) : 2 ≤ yuL0 n d B r volRatio := by
  rw [yuL0_def]
  have : 1 ≤ ⌈yuY0 n d B r volRatio⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY).ne'
  omega

theorem yuL0_sub_one_ge (n d B r : ℕ) (volRatio : ℝ) :
    yuY0 n d B r volRatio ≤ ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) := by
  rw [yuL0_def, Nat.add_sub_cancel]
  exact Nat.le_ceil _

theorem yuY0_le_yuL0 (n d B r : ℕ) (volRatio : ℝ) :
    yuY0 n d B r volRatio ≤ (yuL0 n d B r volRatio : ℝ) :=
  (yuL0_sub_one_ge n d B r volRatio).trans (by exact_mod_cast Nat.sub_le _ 1)

theorem yuL0_le_102 {n d B r : ℕ} {volRatio : ℝ} (h100 : 100 ≤ yuY0 n d B r volRatio) :
    (yuL0 n d B r volRatio : ℝ) ≤ (102 / 100 : ℝ) * yuY0 n d B r volRatio := by
  rw [yuL0_def, Nat.cast_add, Nat.cast_one]
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ yuY0 n d B r volRatio)
  linarith

theorem yuL0_sub_one_le_101 {n d B r : ℕ} {volRatio : ℝ}
    (h100 : 100 ≤ yuY0 n d B r volRatio) :
    ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * yuY0 n d B r volRatio := by
  rw [yuL0_def, Nat.add_sub_cancel]
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ yuY0 n d B r volRatio)
  linarith

theorem yuS0_mul_yuT0_ge (n d B r : ℕ) (volRatio : ℝ) :
    (yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) ≤
      (yuS0 d B : ℝ) * (yuT0 n d B r volRatio : ℝ) := by
  rw [yuT0_def]
  have hS0 : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have h := Nat.le_ceil ((yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ))
  rw [div_le_iff₀ hS0] at h
  linarith

theorem yuT0_ge_two_mul_d_FB3_pow {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    2 * (d : ℝ) * (yuFB3 d r : ℝ) * (42 : ℝ) ^ r ≤ (yuT0 n d B r volRatio : ℝ) := by
  have hS0 : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have h1 := yuY0_div_yuS0_ge (B := B) hn hd hr hδ hvr_pos hvr_le
  have hL := yuY0_le_yuL0 n d B r volRatio
  have hT : (yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ) ≤
      (yuT0 n d B r volRatio : ℝ) := Nat.le_ceil _
  calc 2 * (d : ℝ) * (yuFB3 d r : ℝ) * (42 : ℝ) ^ r
      = (2 * (d : ℝ) * (42 : ℝ) ^ r) * (yuFB3 d r : ℝ) := by ring
    _ ≤ (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (yuFB3 d r : ℝ) := by gcongr
    _ ≤ (yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ) := by
        rw [div_mul_eq_mul_div]; gcongr
    _ ≤ (yuT0 n d B r volRatio : ℝ) := hT

theorem yuT0_ge_10000_mul_d_K {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    10000 * (d : ℝ) * (yuKSteps d r : ℝ) ≤ (yuT0 n d B r volRatio : ℝ) := by
  have h1 := yuT0_ge_two_mul_d_FB3_pow (B := B) hn hd hr hδ hvr_pos hvr_le
  have hF : (45 : ℝ) * (d : ℝ) * (yuKSteps d r : ℝ) ≤ (yuFB3 d r : ℝ) := by
    exact_mod_cast yuFB3_ge (d := d) (r := r)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h42 : (42 : ℝ) ^ 2 ≤ (42 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hK0 : (0 : ℝ) ≤ (yuKSteps d r : ℝ) := Nat.cast_nonneg _
  have h2 : 10000 * (d : ℝ) * (yuKSteps d r : ℝ) ≤
      2 * (1 : ℝ) * (45 * (d : ℝ) * (yuKSteps d r : ℝ)) * (42 : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (d : ℝ) * (yuKSteps d r : ℝ) := by positivity
    linarith
  calc 10000 * (d : ℝ) * (yuKSteps d r : ℝ)
      ≤ 2 * (1 : ℝ) * (45 * (d : ℝ) * (yuKSteps d r : ℝ)) * (42 : ℝ) ^ 2 := h2
    _ ≤ 2 * (d : ℝ) * (yuFB3 d r : ℝ) * (42 : ℝ) ^ r := by gcongr
    _ ≤ (yuT0 n d B r volRatio : ℝ) := h1

theorem yuT0_pos {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    1 ≤ yuT0 n d B r volRatio := by
  have h := yuT0_ge_10000_mul_d_K (B := B) hn hd hr hδ hvr_pos hvr_le
  have hK : (13 : ℝ) ≤ (yuKSteps d r : ℝ) := by exact_mod_cast yuKSteps_ge_13 hd hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hge : (1 : ℝ) ≤ (yuT0 n d B r volRatio : ℝ) := by nlinarith
  exact_mod_cast hge

theorem yuT0_le_103 {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    (yuT0 n d B r volRatio : ℝ) ≤
      (103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (yuFB3 d r : ℝ) := by
  have hY100 := yuY0_ge_100 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hL := yuL0_le_102 hY100
  have hS0 : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have hF0 : (0 : ℝ) ≤ (yuFB3 d r : ℝ) := Nat.cast_nonneg _
  have hT_lt : (yuT0 n d B r volRatio : ℝ) <
      (yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ) + 1 := by
    rw [yuT0_def]
    exact Nat.ceil_lt_add_one (by positivity)
  have h1 : (yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ) ≤
      (102 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (yuFB3 d r : ℝ) := by
    have : (102 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (yuFB3 d r : ℝ) =
        ((102 / 100 : ℝ) * yuY0 n d B r volRatio) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ) := by
      ring
    rw [this]; gcongr
  have h2 : (100 : ℝ) ≤ (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (yuFB3 d r : ℝ) := by
    have hYdiv := yuY0_div_yuS0_ge (B := B) hn hd hr hδ hvr_pos hvr_le
    have hFge : (45 : ℝ) * (d : ℝ) * (yuKSteps d r : ℝ) ≤ (yuFB3 d r : ℝ) := by
      exact_mod_cast yuFB3_ge (d := d) (r := r)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hK : (13 : ℝ) ≤ (yuKSteps d r : ℝ) := by exact_mod_cast yuKSteps_ge_13 hd hr
    have h42 : (42 : ℝ) ^ 2 ≤ (42 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    have hF1 : (45 : ℝ) * 13 ≤ (yuFB3 d r : ℝ) := by nlinarith
    calc (100 : ℝ) ≤ (2 * (1 : ℝ) * (42 : ℝ) ^ 2) * (45 * 13) := by norm_num
      _ ≤ (2 * (d : ℝ) * (42 : ℝ) ^ r) * (yuFB3 d r : ℝ) := by gcongr
      _ ≤ (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) * (yuFB3 d r : ℝ) := by gcongr
  linarith

theorem yuU_pos {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    0 < yuU n d B r volRatio := by
  rw [yuU_def]
  have hT := yuT0_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hX := yuXNat_pos (show 1 ≤ n by omega) hd (r := r)
  positivity

theorem yuM_gt {n d B r : ℕ} {volRatio : ℝ} (k : ℕ) :
    (7 / 50 : ℝ) * (yuT0 n d B r volRatio : ℝ) / (2 : ℝ) ^ k +
      3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) * yuU n d B r volRatio <
      (yuM n d B r volRatio k : ℝ) := by
  rw [yuM_def, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem yuM_le {n d B r : ℕ} {volRatio : ℝ} (hU : 0 ≤ yuU n d B r volRatio) (k : ℕ) :
    (yuM n d B r volRatio k : ℝ) ≤
      (7 / 50 : ℝ) * (yuT0 n d B r volRatio : ℝ) / (2 : ℝ) ^ k +
        3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) *
          yuU n d B r volRatio + 1 := by
  rw [yuM_def, Nat.cast_add, Nat.cast_one]
  have hnn : 0 ≤ (7 / 50 : ℝ) * (yuT0 n d B r volRatio : ℝ) / (2 : ℝ) ^ k +
      3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) * yuU n d B r volRatio := by
    positivity
  linarith [Nat.floor_le hnn]

private theorem sum_inv_two_pow_le_two (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k) ≤ 2 := by
  have hclosed : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (1 / (2 : ℝ) ^ k) = 2 - 2 / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, pow_succ]
      field_simp
      ring
  rw [hclosed K]
  have : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ K := by positivity
  linarith

theorem sum_yuM_le {n d B r : ℕ} {volRatio : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hU : 0 ≤ yuU n d B r volRatio) :
    ∑ k ∈ Finset.range (yuKSteps d r), (yuM n d B r volRatio k : ℝ) ≤
      (124 / 175 : ℝ) * (yuT0 n d B r volRatio : ℝ) + (yuKSteps d r : ℝ) := by
  set K := yuKSteps d r
  set T₀ := (yuT0 n d B r volRatio : ℝ)
  set U := yuU n d B r volRatio
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) := Nat.cast_pos.mpr (yuXNat_pos hn hd)
  have hUeq : (yuXNat n d r : ℝ) * U = T₀ := by
    dsimp only [U, T₀]
    rw [yuU_def, mul_div_cancel₀ _ hXpos.ne']
  have hterm : ∀ k ∈ Finset.range K,
      (yuM n d B r volRatio k : ℝ) ≤
        ((7 / 50 : ℝ) * T₀ + 6 * (d : ℝ) ^ 2 * (n : ℝ) * U) * (1 / (2 : ℝ) ^ k) +
          (12 * (d : ℝ) * (n : ℝ) * U + 1) := fun k _ ↦ by
    have h := yuM_le hU k
    have heq : (7 / 50 : ℝ) * T₀ / (2 : ℝ) ^ k +
          3 * (d : ℝ) * (2 * (d : ℝ) / (2 : ℝ) ^ k + 4) * (n : ℝ) * U + 1 =
        ((7 / 50 : ℝ) * T₀ + 6 * (d : ℝ) ^ 2 * (n : ℝ) * U) * (1 / (2 : ℝ) ^ k) +
          (12 * (d : ℝ) * (n : ℝ) * U + 1) := by ring
    linarith
  calc ∑ k ∈ Finset.range K, (yuM n d B r volRatio k : ℝ)
      ≤ ∑ k ∈ Finset.range K,
          (((7 / 50 : ℝ) * T₀ + 6 * (d : ℝ) ^ 2 * (n : ℝ) * U) * (1 / (2 : ℝ) ^ k) +
            (12 * (d : ℝ) * (n : ℝ) * U + 1)) := Finset.sum_le_sum hterm
    _ = ((7 / 50 : ℝ) * T₀ + 6 * (d : ℝ) ^ 2 * (n : ℝ) * U) *
          (∑ k ∈ Finset.range K, (1 / (2 : ℝ) ^ k)) +
          (K : ℝ) * (12 * (d : ℝ) * (n : ℝ) * U + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ ((7 / 50 : ℝ) * T₀ + 6 * (d : ℝ) ^ 2 * (n : ℝ) * U) * 2 +
          (K : ℝ) * (12 * (d : ℝ) * (n : ℝ) * U + 1) := by
        have hnn : 0 ≤ (7 / 50 : ℝ) * T₀ + 6 * (d : ℝ) ^ 2 * (n : ℝ) * U := by positivity
        gcongr
        exact sum_inv_two_pow_le_two K
    _ = (7 / 25 : ℝ) * T₀ + (12 / 28 : ℝ) * ((yuXNat n d r : ℝ) * U) + (K : ℝ) := by
        rw [yuXNat_def]; push_cast; ring
    _ = (124 / 175 : ℝ) * T₀ + (K : ℝ) := by rw [hUeq]; ring

private theorem yuT_add_sum_yuM_eq (n d B r : ℕ) (volRatio : ℝ) :
    ∀ k, (∑ j ∈ Finset.range k, yuM n d B r volRatio j) ≤ yuT0 n d B r volRatio →
      yuT n d B r volRatio k + ∑ j ∈ Finset.range k, yuM n d B r volRatio j =
        yuT0 n d B r volRatio := by
  intro k
  induction k with
  | zero => intro _; simp [yuT_zero]
  | succ k ih =>
    intro hle
    rw [Finset.sum_range_succ] at hle ⊢
    have hprev := ih (by omega)
    rw [yuT_succ]
    omega

theorem sum_yuM_le_yuT0 {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    ((∑ k ∈ Finset.range (yuKSteps d r), yuM n d B r volRatio k : ℕ) : ℝ) ≤
      (18 / 25 : ℝ) * (yuT0 n d B r volRatio : ℝ) := by
  have hU := (yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le).le
  have hsum := sum_yuM_le (B := B) (show 1 ≤ n by omega) hd hU
  have hTK := yuT0_ge_10000_mul_d_K (B := B) hn hd hr hδ hvr_pos hvr_le
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hK0 : (0 : ℝ) ≤ (yuKSteps d r : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_sum]
  nlinarith

theorem yuT_step {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    ∀ k < yuKSteps d r,
      yuT n d B r volRatio (k + 1) + yuM n d B r volRatio k ≤ yuT n d B r volRatio k := by
  have htotR := sum_yuM_le_yuT0 (B := B) hn hd hr hδ hvr_pos hvr_le
  have htot : (∑ j ∈ Finset.range (yuKSteps d r), yuM n d B r volRatio j) ≤
      yuT0 n d B r volRatio := by
    have : ((∑ j ∈ Finset.range (yuKSteps d r), yuM n d B r volRatio j : ℕ) : ℝ) ≤
        (yuT0 n d B r volRatio : ℝ) := by linarith
    exact_mod_cast this
  intro k hk
  have hle1 : (∑ j ∈ Finset.range (k + 1), yuM n d B r volRatio j) ≤ yuT0 n d B r volRatio :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans htot
  have hle0 : (∑ j ∈ Finset.range k, yuM n d B r volRatio j) ≤ yuT0 n d B r volRatio :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans htot
  have h0 := yuT_add_sum_yuM_eq n d B r volRatio k hle0
  have h1 := yuT_add_sum_yuM_eq n d B r volRatio (k + 1) hle1
  rw [Finset.sum_range_succ] at h1
  omega

theorem yuT_K_ge {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    (7 / 25 : ℝ) * (yuT0 n d B r volRatio : ℝ) ≤
      (yuT n d B r volRatio (yuKSteps d r) : ℝ) := by
  have htotR := sum_yuM_le_yuT0 (B := B) hn hd hr hδ hvr_pos hvr_le
  have htot : (∑ j ∈ Finset.range (yuKSteps d r), yuM n d B r volRatio j) ≤
      yuT0 n d B r volRatio := by
    have : ((∑ j ∈ Finset.range (yuKSteps d r), yuM n d B r volRatio j : ℕ) : ℝ) ≤
        (yuT0 n d B r volRatio : ℝ) := by linarith
    exact_mod_cast this
  have heq := yuT_add_sum_yuM_eq n d B r volRatio (yuKSteps d r) htot
  have heqR : (yuT n d B r volRatio (yuKSteps d r) : ℝ) +
      ((∑ j ∈ Finset.range (yuKSteps d r), yuM n d B r volRatio j : ℕ) : ℝ) =
      (yuT0 n d B r volRatio : ℝ) := by exact_mod_cast heq
  linarith

theorem yuS'_lt {d B r : ℕ} :
    (r + 1) * yuS' d B r < yuS d B (yuKSteps d r) := by
  rw [yuS'_def]
  have hpos := yuS_pos d B (yuKSteps d r)
  have hle : (r + 1) * ((yuS d B (yuKSteps d r) - 1) / (r + 1)) ≤ yuS d B (yuKSteps d r) - 1 :=
    Nat.mul_div_le _ _
  omega

theorem yuS'_succ_ge {d B r : ℕ} :
    (yuS d B (yuKSteps d r) : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ ((yuS' d B r + 1 : ℕ) : ℝ) := by
  rw [yuS'_def]
  have h1 : yuS d B (yuKSteps d r) ≤ (r + 1) * ((yuS d B (yuKSteps d r) - 1) / (r + 1) + 1) := by
    have hlt := Nat.lt_mul_div_succ (yuS d B (yuKSteps d r) - 1) (show 0 < r + 1 by omega)
    omega
  rw [div_le_iff₀ (by positivity)]
  have h1R : (yuS d B (yuKSteps d r) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * ((((yuS d B (yuKSteps d r) - 1) / (r + 1) + 1 : ℕ) : ℝ)) := by
    exact_mod_cast h1
  linarith

theorem yuT'_le {n d B r : ℕ} {volRatio : ℝ} :
    (r + 1) * yuT' n d B r volRatio ≤ yuT n d B r volRatio (yuKSteps d r) := by
  rw [yuT'_def]
  exact Nat.mul_div_le _ _

theorem yuT'_ge {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    (27 / 100 : ℝ) * (yuT0 n d B r volRatio : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
      (yuT' n d B r volRatio : ℝ) := by
  have hTK := yuT_K_ge (B := B) hn hd hr hδ hvr_pos hvr_le
  have hT0 := yuT0_ge_10000_mul_d_K (B := B) hn hd hr hδ hvr_pos hvr_le
  have hK := yuKSteps_ge_three_mul_add_four hd hr
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrK : (r : ℝ) ≤ (yuKSteps d r : ℝ) := by
    exact_mod_cast (show r ≤ yuKSteps d r by omega)
  have hdiv : yuT n d B r volRatio (yuKSteps d r) ≤
      (r + 1) * yuT' n d B r volRatio + r := by
    rw [yuT'_def]
    have hmod := Nat.div_add_mod (yuT n d B r volRatio (yuKSteps d r)) (r + 1)
    have hlt := Nat.mod_lt (yuT n d B r volRatio (yuKSteps d r)) (show 0 < r + 1 by omega)
    omega
  have hdivR : (yuT n d B r volRatio (yuKSteps d r) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * (yuT' n d B r volRatio : ℝ) + (r : ℝ) := by
    exact_mod_cast hdiv
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end VolumeAndScheduleBounds

section CoveringAndCount

private theorem yuU_ge_direct {n d B r : ℕ} {cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcvol_le : cvol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r) :
    2 * (d : ℝ) * (yuFB3 d r : ℝ) *
      (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
      ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol ≤
      yuU n d B r (cvol / covol) := by
  set volRatio := cvol / covol
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hball_pos : 0 < unitBallVol r := unitBallVol_pos r
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hX_pos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hS0_pos : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have heps_le : (1 - yuEps r) ^ r ≤ 1 := one_sub_yuEps_pow_le_one (by omega)
  have heps_pos : 0 < (1 - yuEps r) ^ r := lt_of_lt_of_le (by norm_num)
    (one_sub_yuEps_pow_ge (by omega))
  have hL := yuY0_le_yuL0 n d B r volRatio
  have hT : (yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ) ≤
      (yuT0 n d B r volRatio : ℝ) := Nat.le_ceil _
  have hY_div : 2 * (d : ℝ) * (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
      (unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol ≤
      yuY0 n d B r volRatio / (yuS0 d B : ℝ) := by
    rw [yuY0_def]
    have hden : (1 - yuEps r) ^ r * volRatio ≤
        unitBallVol r * Real.sqrt (n : ℝ) ^ r / covol := by
      calc (1 - yuEps r) ^ r * (cvol / covol) ≤ 1 * (cvol / covol) := by gcongr
        _ = cvol / covol := one_mul _
        _ ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / covol := by gcongr
    have hrw : 2 * (d : ℝ) * (yuS0 d B : ℝ) *
          (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
          ((1 - yuEps r) ^ r * volRatio) / (yuS0 d B : ℝ) =
        2 * (d : ℝ) * (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
          ((1 - yuEps r) ^ r * volRatio) := by field_simp [hS0_pos.ne']
    rw [hrw]
    have hleft : 2 * (d : ℝ) * (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
          (unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol =
        2 * (d : ℝ) * (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
          (unitBallVol r * Real.sqrt (n : ℝ) ^ r / covol) := by
      field_simp [hcovol_pos.ne', hball_pos.ne']
    rw [hleft]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos heps_pos hvr_pos) hden
  rw [yuU_def]
  calc 2 * (d : ℝ) * (yuFB3 d r : ℝ) *
          (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
          ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol
      = (2 * (d : ℝ) * (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) /
          (unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol) *
          (yuFB3 d r : ℝ) / (yuXNat n d r : ℝ) := by ring
    _ ≤ (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) *
          (yuFB3 d r : ℝ) / (yuXNat n d r : ℝ) := by gcongr
    _ ≤ ((yuL0 n d B r volRatio : ℝ) * (yuFB3 d r : ℝ) / (yuS0 d B : ℝ)) /
          (yuXNat n d r : ℝ) := by rw [div_mul_eq_mul_div]; gcongr
    _ ≤ (yuT0 n d B r volRatio : ℝ) / (yuXNat n d r : ℝ) := by gcongr

private theorem r_cube_le_42_pow_pred {r : ℕ} (hr : 2 ≤ r) : r ^ 3 ≤ 42 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 ≤ 3 * k ^ 2 := by nlinarith
    have h1 : (k + 1) ^ 3 ≤ 42 * k ^ 3 := by
      calc (k + 1) ^ 3 = (k + 1) * (k + 1) ^ 2 := by ring
        _ ≤ (2 * k) * (3 * k ^ 2) := by gcongr; omega
        _ = 6 * k ^ 3 := by ring
        _ ≤ 42 * k ^ 3 := by omega
    have h2 : 42 ^ (k + 1 - 1) = 42 * 42 ^ (k - 1) := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [h2]
    exact h1.trans (Nat.mul_le_mul_left 42 ih)

private theorem yu_cov_core {n d r : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) :
    (r : ℝ) ^ 3 * (2 : ℝ) ^ r * (r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r ≤
      (270 / 4 : ℝ) * (r : ℝ) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by
  have hXδ := yuXNat_mul_delta_ge (n := n) hd hr hδ
  have hsqrt := sqrt_pow_le_pow_pred (show 1 ≤ n by omega) hr
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have h42_ge : (r : ℝ) ^ 3 ≤ (42 : ℝ) ^ (r - 1) := by exact_mod_cast r_cube_le_42_pow_pred hr
  have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hrr : (r : ℝ) ^ r = (r : ℝ) * (r : ℝ) ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hpow : (84 * (r : ℝ) * (n : ℝ)) ^ (r - 1) ≤ ((yuXNat n d r : ℝ) * δ) ^ (r - 1) :=
    pow_le_pow_left₀ (by positivity) hXδ (r - 1)
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  calc (r : ℝ) ^ 3 * (2 : ℝ) ^ r * (r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r
      ≤ (42 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r * (r : ℝ) ^ r * (n : ℝ) ^ (r - 1) := by gcongr
    _ = 2 * (r : ℝ) * (84 * (r : ℝ) * (n : ℝ)) ^ (r - 1) := by
        rw [h2r, hrr, mul_pow, mul_pow]
        have : (84 : ℝ) ^ (r - 1) = (42 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (r - 1) := by
          rw [← mul_pow]; norm_num
        rw [this]; ring
    _ ≤ (270 / 4 : ℝ) * (r : ℝ) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by
        have hnn : 0 ≤ ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by positivity
        calc 2 * (r : ℝ) * (84 * (r : ℝ) * (n : ℝ)) ^ (r - 1)
            ≤ 2 * (r : ℝ) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by gcongr
          _ ≤ (270 / 4 : ℝ) * (r : ℝ) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by nlinarith

/-- Covering-radius condition `hcov` for `yu_baker_multiplicity_obstruction`. -/
theorem yu_hcov_holds {n d B r : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcvol_le : cvol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r) :
    (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * covol / δ ^ (r - 1) ≤
      yuEps r * yuU n d B r (cvol / covol) := by
  have hU_ge := yuU_ge_direct (B := B) hn hd hr hcvol_pos hcovol_pos hcvol_le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hX_pos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) ^ r :=
    pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))) r
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hball_pos : 0 < unitBallVol r := unitBallVol_pos r
  have hXpow : (yuXNat n d r : ℝ) ^ (r - 1) ≤
      ((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ) := by
    rw [le_div_iff₀ hX_pos]
    calc (yuXNat n d r : ℝ) ^ (r - 1) * (yuXNat n d r : ℝ)
        = (yuXNat n d r : ℝ) ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
      _ ≤ ((yuXNat n d r : ℝ) + 1) ^ r := by gcongr; linarith
  have hFB3 : (135 : ℝ) * (r : ℝ) ≤ (d : ℝ) * (yuFB3 d r : ℝ) := by
    have hK : 3 * r ≤ yuKSteps d r := by have := yuKSteps_ge_three_mul_add_four hd hr; omega
    have hF := yuFB3_ge (d := d) (r := r)
    have hnat : 135 * r ≤ d * yuFB3 d r := by
      have h1 : 135 * r ≤ yuFB3 d r := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_left _ hd)
    exact_mod_cast hnat
  have hcore := yu_cov_core hn hd hr hδ
  have hnum : (r : ℝ) ^ 2 * (2 : ℝ) ^ r / δ ^ (r - 1) ≤
      yuEps r * (2 * (d : ℝ) * (yuFB3 d r : ℝ) *
        (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
        ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r)) := by
    rw [yuEps_def, div_le_iff₀ (pow_pos hδ_pos _)]
    have hgoal : (r : ℝ) ^ 2 * (2 : ℝ) ^ r *
        (4 * (r : ℝ) * ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r)) ≤
        2 * (d : ℝ) * (yuFB3 d r : ℝ) *
          (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * δ ^ (r - 1) := by
      calc (r : ℝ) ^ 2 * (2 : ℝ) ^ r *
              (4 * (r : ℝ) * ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r))
          = 4 * ((r : ℝ) ^ 3 * (2 : ℝ) ^ r * (r.factorial : ℝ) *
              Real.sqrt (n : ℝ) ^ r) := by ring
        _ ≤ 4 * ((270 / 4 : ℝ) * (r : ℝ) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1)) := by gcongr
        _ = 2 * (135 * (r : ℝ)) * ((yuXNat n d r : ℝ) ^ (r - 1) * δ ^ (r - 1)) := by
            rw [mul_pow]; ring
        _ ≤ 2 * ((d : ℝ) * (yuFB3 d r : ℝ)) *
              ((((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * δ ^ (r - 1)) := by gcongr
        _ = 2 * (d : ℝ) * (yuFB3 d r : ℝ) *
              (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * δ ^ (r - 1) := by ring
    have hden_pos : 0 < 4 * (r : ℝ) * ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r) := by
      positivity
    calc (r : ℝ) ^ 2 * (2 : ℝ) ^ r
        ≤ (2 * (d : ℝ) * (yuFB3 d r : ℝ) *
            (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * δ ^ (r - 1)) /
            (4 * (r : ℝ) * ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r)) :=
          (le_div_iff₀ hden_pos).mpr hgoal
      _ = 1 / (4 * (r : ℝ)) * (2 * (d : ℝ) * (yuFB3 d r : ℝ) *
            (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
            ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r)) * δ ^ (r - 1) := by ring
  have hmul : (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * covol / δ ^ (r - 1) ≤
      yuEps r * (2 * (d : ℝ) * (yuFB3 d r : ℝ) *
        (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
        ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol) := by
    have h1 := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ covol / unitBallVol r)
    have hlhs : (r : ℝ) ^ 2 * (2 : ℝ) ^ r / δ ^ (r - 1) * (covol / unitBallVol r) =
        (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * covol / δ ^ (r - 1) := by ring
    have hrhs : yuEps r * (2 * (d : ℝ) * (yuFB3 d r : ℝ) *
          (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
          ((r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r)) * (covol / unitBallVol r) =
        yuEps r * (2 * (d : ℝ) * (yuFB3 d r : ℝ) *
          (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
          ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol) := by ring
    rwa [hlhs, hrhs] at h1
  exact hmul.trans (mul_le_mul_of_nonneg_left hU_ge (yuEps_nonneg r))

/-- Lower bound `r ≤ U` deduced directly from `yuU_ge_direct` and `covol ≥ δ^r`. -/
theorem r_le_yuU {n d B r : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcovol_ge : δ ^ r ≤ covol)
    (hcvol_le : cvol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r) :
    (r : ℝ) ≤ yuU n d B r (cvol / covol) := by
  have hU_ge := yuU_ge_direct (B := B) hn hd hr hcvol_pos hcovol_pos hcvol_le
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdδ : (1 : ℝ) ≤ (d : ℝ) * δ := by
    rwa [one_div, inv_le_iff_one_le_mul₀' hd_pos] at hδ
  have hX_pos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) ^ r :=
    pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))) r
  have hball_pos : 0 < unitBallVol r := unitBallVol_pos r
  have hball_le : unitBallVol r ≤ (2 : ℝ) ^ r := unitBallVol_le_two_pow r
  have hXpow : (yuXNat n d r : ℝ) ^ (r - 1) ≤
      ((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ) := by
    rw [le_div_iff₀ hX_pos]
    calc (yuXNat n d r : ℝ) ^ (r - 1) * (yuXNat n d r : ℝ)
        = (yuXNat n d r : ℝ) ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
      _ ≤ ((yuXNat n d r : ℝ) + 1) ^ r := by gcongr; linarith
  have hFB3 : (135 : ℝ) * (r : ℝ) ≤ (yuFB3 d r : ℝ) := by
    have hK : 3 * r ≤ yuKSteps d r := by have := yuKSteps_ge_three_mul_add_four hd hr; omega
    have hF := yuFB3_ge (d := d) (r := r)
    have hnat : 135 * r ≤ yuFB3 d r := by nlinarith
    exact_mod_cast hnat
  have hcore := yu_cov_core hn hd hr hδ
  have hr_le_r3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hδr : δ * δ ^ (r - 1) = δ ^ r := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have hnum : (r : ℝ) * ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r) ≤
      2 * (d : ℝ) * (yuFB3 d r : ℝ) *
        (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * covol := by
    calc (r : ℝ) * ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r)
        ≤ (r : ℝ) ^ 3 * ((r.factorial : ℝ) * (2 : ℝ) ^ r *
            Real.sqrt (n : ℝ) ^ r) := by gcongr
      _ = (r : ℝ) ^ 3 * (2 : ℝ) ^ r * (r.factorial : ℝ) * Real.sqrt (n : ℝ) ^ r := by ring
      _ ≤ (270 / 4 : ℝ) * (r : ℝ) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := hcore
      _ ≤ 2 * (135 * (r : ℝ)) * ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          have hnn : 0 ≤ ((yuXNat n d r : ℝ) * δ) ^ (r - 1) := by positivity
          nlinarith
      _ = 2 * 1 * (135 * (r : ℝ)) * ((yuXNat n d r : ℝ) ^ (r - 1) * δ ^ (r - 1)) := by
          rw [mul_pow]; ring
      _ ≤ 2 * ((d : ℝ) * δ) * (yuFB3 d r : ℝ) *
            ((((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * δ ^ (r - 1)) := by gcongr
      _ = 2 * (d : ℝ) * (yuFB3 d r : ℝ) *
            (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * (δ * δ ^ (r - 1)) := by ring
      _ = 2 * (d : ℝ) * (yuFB3 d r : ℝ) *
            (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * δ ^ r := by rw [hδr]
      _ ≤ 2 * (d : ℝ) * (yuFB3 d r : ℝ) *
            (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) * covol := by gcongr
  have hden_pos : 0 < (r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r := by positivity
  have hle : (r : ℝ) ≤ 2 * (d : ℝ) * (yuFB3 d r : ℝ) *
      (((yuXNat n d r : ℝ) + 1) ^ r / (yuXNat n d r : ℝ)) /
      ((r.factorial : ℝ) * unitBallVol r * Real.sqrt (n : ℝ) ^ r) * covol := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    exact hnum
  exact hle.trans hU_ge

/-- Siegel box-counting inequality:
`2 * d * (S 0 * (T 0 + r).choose r) ≤ L₀ * ncard`, deduced from
`ncard ≥ (1 - ε)^r * cvol * U^r / covol`. -/
theorem yu_hcount_holds {n d B r ncard : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hcovol_ge : δ ^ r ≤ covol)
    (hcvol_le : cvol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r)
    (hncard : (1 - yuEps r) ^ r * cvol * yuU n d B r (cvol / covol) ^ r / covol ≤
      (ncard : ℝ)) :
    2 * d * (yuS d B 0 * (yuT n d B r (cvol / covol) 0 + r).choose r) ≤
      yuL0 n d B r (cvol / covol) * ncard := by
  set volRatio := cvol / covol
  set U := yuU n d B r volRatio
  set T₀ := yuT0 n d B r volRatio
  rw [yuS_zero, yuT_zero]
  have hX_pos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have heps_pos : 0 < (1 - yuEps r) ^ r := lt_of_lt_of_le (by norm_num)
    (one_sub_yuEps_pow_ge (by omega))
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hr_le_U : (r : ℝ) ≤ U := r_le_yuU (B := B) hn hd hr hδ hcvol_pos hcovol_pos
    hcovol_ge hcvol_le
  have hTU : (T₀ : ℝ) + (r : ℝ) ≤ ((yuXNat n d r : ℝ) + 1) * U := by
    have hT_eq : (T₀ : ℝ) = (yuXNat n d r : ℝ) * U := by
      dsimp only [U, T₀]; rw [yuU_def, mul_div_cancel₀ _ hX_pos.ne']
    linarith
  have hchoose : (((T₀ + r).choose r : ℕ) : ℝ) ≤
      (((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) * U ^ r := by
    have h1 : (r.factorial : ℝ) * (((T₀ + r).choose r : ℕ) : ℝ) ≤
        ((T₀ : ℝ) + (r : ℝ)) ^ r := by
      have hnat : r.factorial * (T₀ + r).choose r ≤ (T₀ + r) ^ r := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (T₀ + r) r
      exact_mod_cast hnat
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac_pos]
    calc (((T₀ + r).choose r : ℕ) : ℝ) * (r.factorial : ℝ)
        = (r.factorial : ℝ) * (((T₀ + r).choose r : ℕ) : ℝ) := by ring
      _ ≤ ((T₀ : ℝ) + (r : ℝ)) ^ r := h1
      _ ≤ (((yuXNat n d r : ℝ) + 1) * U) ^ r := pow_le_pow_left₀ (by positivity) hTU r
      _ = ((yuXNat n d r : ℝ) + 1) ^ r * U ^ r := mul_pow _ _ r
  have hL := yuY0_le_yuL0 n d B r volRatio
  have hreal : ((2 * d * (yuS0 d B * (T₀ + r).choose r) : ℕ) : ℝ) ≤
      ((yuL0 n d B r volRatio * ncard : ℕ) : ℝ) := by
    push_cast
    calc 2 * (d : ℝ) * ((yuS0 d B : ℝ) * (((T₀ + r).choose r : ℕ) : ℝ))
        ≤ 2 * (d : ℝ) * ((yuS0 d B : ℝ) *
            ((((yuXNat n d r : ℝ) + 1) ^ r / (r.factorial : ℝ)) * U ^ r)) := by gcongr
      _ = yuY0 n d B r volRatio * ((1 - yuEps r) ^ r * cvol * U ^ r / covol) := by
          rw [yuY0_def]
          dsimp only [volRatio]
          field_simp [heps_pos.ne', hcovol_pos.ne', hcvol_pos.ne']
      _ ≤ (yuL0 n d B r volRatio : ℝ) * (ncard : ℝ) := by
          have hnn : 0 ≤ (1 - yuEps r) ^ r * cvol * U ^ r / covol := by
            have hU0 : 0 ≤ U := le_trans (Nat.cast_nonneg r) hr_le_U
            positivity
          exact mul_le_mul hL hncard hnn (Nat.cast_nonneg _)
  exact_mod_cast hreal

end CoveringAndCount

end NumberField.YuPadic
