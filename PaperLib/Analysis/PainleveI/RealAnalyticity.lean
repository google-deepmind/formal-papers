module

public import PaperLib.Analysis.PainleveI.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Local Real-Analyticity of Solutions to the First Painlevé Equation

Via Cauchy's method of majorants and local Grönwall energy uniqueness, every classical $C^2$ real
solution $y$ of the first Painlevé differential equation $y''(x) = 6 y(x)^2 - x$ on an open subset
$s \subseteq \mathbb{R}$ is real-analytic (`AnalyticOnNhd ℝ y s`) and hence analytic-smooth
(`ContDiffOn ℝ ⊤ y s`).

## Main declarations

- `ODE.IsPainleveIOn.analyticOnNhd`: local real-analyticity on open domains.
- `ODE.IsPainleveIOn.contDiffOn_top`: analytic smoothness (`ContDiffOn ℝ ⊤`) on open domains.
-/

public section

namespace ODE

open Filter
open scoped Nat Topology NNReal ENNReal

section AnalyticBootstrap

private noncomputable def painleveITaylorCoeff (x₀ a₀ a₁ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | 1 => a₁
  | m + 2 =>
    (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) *
      (6 * (∑ j ∈ (Finset.range (m + 1)).attach,
          have : j.val < m + 2 := by have := Finset.mem_range.mp j.property; omega
          have : m - j.val < m + 2 := by omega
          painleveITaylorCoeff x₀ a₀ a₁ j.val * painleveITaylorCoeff x₀ a₀ a₁ (m - j.val)) -
        if m = 0 then x₀ else if m = 1 then 1 else 0)
termination_by n => n

private lemma painleveITaylorCoeff_zero (x₀ a₀ a₁ : ℝ) :
    painleveITaylorCoeff x₀ a₀ a₁ 0 = a₀ := by
  rw [painleveITaylorCoeff]

private lemma painleveITaylorCoeff_one (x₀ a₀ a₁ : ℝ) :
    painleveITaylorCoeff x₀ a₀ a₁ 1 = a₁ := by
  rw [painleveITaylorCoeff]

private lemma painleveITaylorCoeff_add_two (x₀ a₀ a₁ : ℝ) (m : ℕ) :
    painleveITaylorCoeff x₀ a₀ a₁ (m + 2) =
      (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) *
        (6 * (∑ j ∈ Finset.range (m + 1),
            painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)) -
          if m = 0 then x₀ else if m = 1 then 1 else 0) := by
  conv_lhs => rw [painleveITaylorCoeff]
  rw [Finset.sum_attach (Finset.range (m + 1)) fun j ↦
    painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)]

private lemma painleveITaylorCoeff_mul_eq (x₀ a₀ a₁ : ℝ) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * painleveITaylorCoeff x₀ a₀ a₁ (m + 2) =
      6 * (∑ j ∈ Finset.range (m + 1),
          painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)) -
        if m = 0 then x₀ else if m = 1 then 1 else 0 := by
  rw [painleveITaylorCoeff_add_two]
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private noncomputable def taylorMajorantBase (x₀ a₀ a₁ : ℝ) : ℝ :=
  max 6 (max |a₀| (max |a₁| (max |painleveITaylorCoeff x₀ a₀ a₁ 2|
    |painleveITaylorCoeff x₀ a₀ a₁ 3|)))

private lemma six_le_taylorMajorantBase (x₀ a₀ a₁ : ℝ) :
    6 ≤ taylorMajorantBase x₀ a₀ a₁ :=
  le_max_left _ _

private lemma abs_painleveITaylorCoeff_le (x₀ a₀ a₁ : ℝ) (n : ℕ) :
    |painleveITaylorCoeff x₀ a₀ a₁ n| ≤ (taylorMajorantBase x₀ a₀ a₁) ^ (n + 1) := by
  set R := taylorMajorantBase x₀ a₀ a₁
  have hR6 : 6 ≤ R := six_le_taylorMajorantBase x₀ a₀ a₁
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · rw [painleveITaylorCoeff_zero, zero_add, pow_one]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [painleveITaylorCoeff_one]
      have ha1 : |a₁| ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc |a₁| ≤ R := ha1
        _ = R * 1 := (mul_one R).symm
        _ ≤ R * R := mul_le_mul_of_nonneg_left hR1 hR0
        _ = R ^ 2 := (sq R).symm
    · rcases lt_or_ge m 2 with hm2 | hm2
      · interval_cases m
        · have hc2 : |painleveITaylorCoeff x₀ a₀ a₁ 2| ≤ R :=
            (le_max_left _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))
          calc |painleveITaylorCoeff x₀ a₀ a₁ 2| ≤ R := hc2
            _ ≤ R * R ^ 2 := le_mul_of_one_le_right hR0 (one_le_pow₀ hR1)
            _ = R ^ 3 := by ring
        · have hc3 : |painleveITaylorCoeff x₀ a₀ a₁ 3| ≤ R :=
            (le_max_right _ _).trans ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _)))
          calc |painleveITaylorCoeff x₀ a₀ a₁ 3| ≤ R := hc3
            _ ≤ R * R ^ 3 := le_mul_of_one_le_right hR0 (one_le_pow₀ hR1)
            _ = R ^ 4 := by ring
      · rw [painleveITaylorCoeff_add_two]
        have hm0 : m ≠ 0 := by omega
        have hm1 : m ≠ 1 := by omega
        simp only [hm0, hm1, ↓reduceIte, sub_zero]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / _),
          abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have hsum : |∑ j ∈ Finset.range (m + 1),
              painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)| ≤
            ((m + 1 : ℕ) : ℝ) * R ^ (m + 2) := by
          calc |∑ j ∈ Finset.range (m + 1),
                painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)|
            _ ≤ ∑ j ∈ Finset.range (m + 1),
                |painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range (m + 1), R ^ (m + 2) := Finset.sum_le_sum fun j hj ↦ by
              have hjlt : j < m + 1 := Finset.mem_range.mp hj
              rw [abs_mul]
              calc |painleveITaylorCoeff x₀ a₀ a₁ j| *
                    |painleveITaylorCoeff x₀ a₀ a₁ (m - j)|
                _ ≤ R ^ (j + 1) * R ^ (m - j + 1) :=
                  mul_le_mul (ih j (by omega)) (ih (m - j) (by omega))
                    (abs_nonneg _) (by positivity)
                _ = R ^ (m + 2) := by rw [← pow_add]; congr 1; omega
            _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h6div : 6 / ((m + 2 : ℕ) : ℝ) ≤ R := by
          have h1le : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
          calc 6 / ((m + 2 : ℕ) : ℝ) ≤ 6 / 1 := div_le_div_of_nonneg_left (by norm_num)
                zero_lt_one h1le
            _ = 6 := div_one 6
            _ ≤ R := hR6
        calc 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
              (6 * |∑ j ∈ Finset.range (m + 1),
                painleveITaylorCoeff x₀ a₀ a₁ j * painleveITaylorCoeff x₀ a₀ a₁ (m - j)|)
          _ ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
              (6 * (((m + 1 : ℕ) : ℝ) * R ^ (m + 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num))
              (by positivity)
          _ = (6 / ((m + 2 : ℕ) : ℝ)) * R ^ (m + 2) := by field_simp
          _ ≤ R * R ^ (m + 2) := mul_le_mul_of_nonneg_right h6div (by positivity)
          _ = R ^ (m + 3) := by ring

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private lemma norm_powerSeries_term_le {c : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ n, |c n| ≤ R ^ (n + 1)) {h : ℝ} (hh : |h| < 1 / (4 * R)) (n : ℕ) :
    ‖c n * h ^ n‖ ≤ R * (1 / 4 : ℝ) ^ n := by
  have hR_pos : 0 < R := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c n| * |h| ^ n
    _ ≤ R ^ (n + 1) * (1 / (4 * R)) ^ n :=
      mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg h) hh.le n) (by positivity) (by positivity)
    _ = R * (1 / 4 : ℝ) ^ n * (R ^ n * (R⁻¹) ^ n) := by
      rw [pow_succ', show (1 / (4 * R)) = (1 / 4 : ℝ) * R⁻¹ by ring, mul_pow]; ring
    _ = R * (1 / 4 : ℝ) ^ n := by
      rw [← mul_pow R R⁻¹, mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one]

private lemma summable_norm_powerSeries_of_majorant {c : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ n, |c n| ≤ R ^ (n + 1)) {h : ℝ} (hh : |h| < 1 / (4 * R)) :
    Summable fun n : ℕ ↦ ‖c n * h ^ n‖ := by
  have hR_pos : 0 < R := by linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (f := fun n : ℕ ↦ R * (1 / 2 : ℝ) ^ n) (fun n ↦ ?_)
    (summable_geometric_two.mul_left R)
  exact (norm_powerSeries_term_le hR hc hh n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) hR_pos.le)

private lemma hasDerivAt_powerSeries_of_majorant {c : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ n, |c n| ≤ R ^ (n + 1)) {h : ℝ} (hh : |h| < 1 / (4 * R)) :
    HasDerivAt (fun z : ℝ ↦ ∑' n : ℕ, c n * z ^ n)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * h ^ m) h := by
  have hR_pos : 0 < R := by linarith
  let r : ℝ := 1 / (4 * R)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let u : ℕ → ℝ := fun n ↦ 4 * R ^ 2 * (1 / 2 : ℝ) ^ n
  have hu : Summable u := summable_geometric_two.mul_left (4 * R ^ 2)
  have hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℝ) r,
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [CharP.cast_eq_zero, zero_tsub, pow_zero, mul_one, mul_zero, norm_zero, u]
      positivity
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
      have hy_le : |y| ≤ 1 / (4 * R) := hy.le
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
      have hpow : |y| ^ (n - 1) ≤ (1 / (4 * R)) ^ (n - 1) :=
        pow_le_pow_left₀ (abs_nonneg y) hy_le (n - 1)
      have h2pow : (n : ℝ) ≤ (2 : ℝ) ^ n := nat_le_two_pow n
      calc |c n| * ((n : ℝ) * |y| ^ (n - 1))
        _ ≤ R ^ (n + 1) * ((2 : ℝ) ^ n * (1 / (4 * R)) ^ (n - 1)) :=
          mul_le_mul (hc n) (mul_le_mul h2pow hpow (by positivity) (by positivity))
            (by positivity) (by positivity)
        _ = 4 * R ^ 2 * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) *
              (R ^ (n - 1) * ((R⁻¹) ^ (n - 1))) := by
          rw [show R ^ (n + 1) = R ^ 2 * R ^ (n - 1) by
                rw [← pow_add, show 2 + (n - 1) = n + 1 by omega],
              show (1 / (4 * R)) ^ (n - 1) = (1 / 4 : ℝ) ^ (n - 1) * (R⁻¹) ^ (n - 1) by
                rw [← mul_pow]; congr 1; ring,
              show (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) by
                conv_lhs => rw [← hn1, pow_succ']]
          ring
        _ = u n := by
          rw [← mul_pow R R⁻¹, mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one, ← mul_pow 2 (1 / 4)]
          dsimp [u]; norm_num
  have hsum0 : Summable fun n : ℕ ↦ c n * (0 : ℝ) ^ n := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    rw [zero_pow hn, mul_zero]
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r) hu
    Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (c n))
    hbound (Metric.mem_ball_self hr_pos) hsum0
    (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
  refine hd.congr_deriv ?_
  have hsum_d : Summable fun n : ℕ ↦ c n * ((n : ℝ) * h ^ (n - 1)) :=
    Summable.of_norm_bounded hu fun n ↦
      hbound n h (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
  rw [hsum_d.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  congr 1; ext m; ring

private lemma hasDerivAt_deriv_powerSeries_of_majorant {c : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ n, |c n| ≤ R ^ (n + 1)) {h : ℝ} (hh : |h| < 1 / (8 * R ^ 2)) :
    HasDerivAt (fun z : ℝ ↦ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * z ^ m)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * c (m + 2) * h ^ m) h := by
  let c₁ : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * c (m + 1)
  let R₁ : ℝ := 2 * R ^ 2
  have hR₁ : 1 ≤ R₁ := by dsimp [R₁]; nlinarith
  have hc₁ : ∀ m, |c₁ m| ≤ R₁ ^ (m + 1) := fun m ↦ by
    dsimp [c₁]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := nat_le_two_pow (m + 1)
    calc ((m + 1 : ℕ) : ℝ) * |c (m + 1)|
      _ ≤ (2 : ℝ) ^ (m + 1) * R ^ (m + 2) :=
        mul_le_mul h2m (hc (m + 1)) (abs_nonneg _) (by positivity)
      _ = (2 * R) ^ m * R₁ := by dsimp [R₁]; rw [pow_succ, pow_succ, mul_pow]; ring
      _ ≤ R₁ ^ m * R₁ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by dsimp [R₁]; nlinarith) m) (by positivity)
      _ = R₁ ^ (m + 1) := (pow_succ R₁ m).symm
  have hh₁ : |h| < 1 / (4 * R₁) := by
    rwa [show 4 * R₁ = 8 * R ^ 2 by dsimp [R₁]; ring]
  have hd := hasDerivAt_powerSeries_of_majorant hR₁ hc₁ hh₁
  refine hd.congr_deriv ?_
  congr 1; ext m; dsimp [c₁]; ring

private lemma painleveIPowerSeries_solves (x₀ a₀ a₁ : ℝ) :
    let c := painleveITaylorCoeff x₀ a₀ a₁
    let R := taylorMajorantBase x₀ a₀ a₁
    let z : ℝ → ℝ := fun h ↦ ∑' n : ℕ, c n * h ^ n
    z 0 = a₀ ∧ deriv z 0 = a₁ ∧
      (∀ h : ℝ, |h| < 1 / (8 * R ^ 2) →
        ContDiffAt ℝ 2 z h ∧ deriv (deriv z) h = 6 * (z h) ^ 2 - (x₀ + h)) ∧
      AnalyticAt ℝ z 0 := by
  intro c R z
  have hR6 : 6 ≤ R := six_le_taylorMajorantBase x₀ a₀ a₁
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hc : ∀ n, |c n| ≤ R ^ (n + 1) := abs_painleveITaylorCoeff_le x₀ a₀ a₁
  let r : ℝ := 1 / (8 * R ^ 2)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt_4R : r ≤ 1 / (4 * R) := by
    dsimp [r]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hz0 : z 0 = a₀ := by
    dsimp [z]
    rw [tsum_eq_single 0 fun n hn ↦ by rw [zero_pow hn, mul_zero]]
    simp [c, painleveITaylorCoeff_zero]
  have hderiv_eq : ∀ h : ℝ, |h| < r →
      deriv z h = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * h ^ m :=
    fun h hh ↦ (hasDerivAt_powerSeries_of_majorant hR1 hc (hh.trans_le hr_lt_4R)).deriv
  have hz'0 : deriv z 0 = a₁ := by
    rw [hderiv_eq 0 (by simpa using hr_pos)]
    rw [tsum_eq_single 0 fun m hm ↦ by rw [zero_pow hm, mul_zero]]
    simp [c, painleveITaylorCoeff_one]
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hp_bound : ∀ (rnn : ℝ≥0), (rnn : ℝ) ≤ 1 / R → (rnn : ℝ≥0∞) ≤ p.radius := by
    intro rnn hrnn
    refine p.le_radius_of_bound R fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc |c n| * (rnn : ℝ) ^ n
      _ ≤ R ^ (n + 1) * (1 / R) ^ n :=
        mul_le_mul (hc n) (pow_le_pow_left₀ rnn.val_nonneg hrnn n) (by positivity) (by positivity)
      _ = R * (R ^ n * (R⁻¹) ^ n) := by rw [pow_succ', one_div]; ring
      _ = R := by rw [← mul_pow R R⁻¹, mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one]
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hr_nn_le : (r_nn : ℝ) ≤ 1 / R := by
    dsimp [r_nn, r]; exact one_div_le_one_div_of_le hR_pos (by nlinarith)
  have hr_rad : (r_nn : ℝ≥0∞) ≤ p.radius := hp_bound r_nn hr_nn_le
  have hr_nn_pos : (0 : ℝ≥0∞) < r_nn := by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos]; exact hr_pos
  have hp_rad : 0 < p.radius := hr_nn_pos.trans_le hr_rad
  have hps_r : HasFPowerSeriesOnBall p.sum p 0 r_nn :=
    (p.hasFPowerSeriesOnBall hp_rad).mono hr_nn_pos hr_rad
  have hz_eq_psum : z = p.sum := by
    ext h; dsimp [z, p]
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul]
  have han0 : AnalyticAt ℝ z 0 := by rw [hz_eq_psum]; exact hps_r.analyticAt
  refine ⟨hz0, hz'0, fun h hh ↦ ?_, han0⟩
  have heq_d : deriv z =ᶠ[𝓝 h] fun w ↦ ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * w ^ m := by
    have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 h :=
      Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
    filter_upwards [hmem] with w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    exact hderiv_eq w hw
  have hd2 := (hasDerivAt_deriv_powerSeries_of_majorant hR1 hc hh).congr_of_eventuallyEq heq_d
  have hode : deriv (deriv z) h = 6 * (z h) ^ 2 - (x₀ + h) := by
    rw [hd2.deriv]
    have hh4 : |h| < 1 / (4 * R) := hh.trans_le hr_lt_4R
    have hnorm_sum : Summable fun n : ℕ ↦ ‖c n * h ^ n‖ :=
      summable_norm_powerSeries_of_majorant hR1 hc hh4
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm_sum hnorm_sum
    let f_quad : ℕ → ℝ := fun m ↦
      6 * (∑ j ∈ Finset.range (m + 1), (c j * h ^ j) * (c (m - j) * h ^ (m - j)))
    let f_lin : ℕ → ℝ := fun m ↦
      (if m = 0 then x₀ else if m = 1 then 1 else 0) * h ^ m
    have hlin_sum : Summable f_lin := by
      refine summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [f_lin, hm.1, hm.2]
    have hquad_sum : Summable f_quad := by
      refine Summable.of_norm_bounded (summable_geometric_two.mul_left (12 * R ^ 2)) fun m ↦ ?_
      change ‖6 * (∑ j ∈ Finset.range (m + 1), (c j * h ^ j) * (c (m - j) * h ^ (m - j)))‖ ≤
        12 * R ^ 2 * (1 / 2 : ℝ) ^ m
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hconv_le : |∑ j ∈ Finset.range (m + 1), (c j * h ^ j) * (c (m - j) * h ^ (m - j))| ≤
          2 * R ^ 2 * (1 / 2 : ℝ) ^ m := by
        calc |∑ j ∈ Finset.range (m + 1), (c j * h ^ j) * (c (m - j) * h ^ (m - j))|
          _ ≤ ∑ j ∈ Finset.range (m + 1), |(c j * h ^ j) * (c (m - j) * h ^ (m - j))| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (m + 1), R ^ 2 * (1 / 4 : ℝ) ^ m :=
            Finset.sum_le_sum fun j hj ↦ by
              have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
              calc ‖c j * h ^ j‖ * ‖c (m - j) * h ^ (m - j)‖
                _ ≤ (R * (1 / 4 : ℝ) ^ j) * (R * (1 / 4 : ℝ) ^ (m - j)) :=
                  mul_le_mul (norm_powerSeries_term_le hR1 hc hh4 j)
                    (norm_powerSeries_term_le hR1 hc hh4 (m - j))
                    (norm_nonneg _) (by positivity)
                _ = R ^ 2 * ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (m - j)) := by ring
                _ = R ^ 2 * (1 / 4 : ℝ) ^ m := by rw [← pow_add, Nat.add_sub_cancel' hjle]
          _ = ((m + 1 : ℕ) : ℝ) * (R ^ 2 * (1 / 4 : ℝ) ^ m) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (m + 1) * (R ^ 2 * (1 / 4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right (nat_le_two_pow (m + 1)) (by positivity)
          _ = 2 * R ^ 2 * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by rw [pow_succ']; ring
          _ = 2 * R ^ 2 * (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      linarith
    have hterm : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * c (m + 2) * h ^ m) =
        fun m : ℕ ↦ f_quad m - f_lin m := by
      ext m
      rw [painleveITaylorCoeff_mul_eq, sub_mul]
      congr 1
      dsimp [f_quad]
      rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (c j * c (m - j)) * h ^ m
        _ = (c j * c (m - j)) * (h ^ j * h ^ (m - j)) := by
          rw [← pow_add, Nat.add_sub_cancel' hjle]
        _ = (c j * h ^ j) * (c (m - j) * h ^ (m - j)) := by ring
    rw [hterm, hquad_sum.tsum_sub hlin_sum]
    congr 1
    · dsimp [f_quad, z]
      rw [tsum_mul_left, sq, hcauchy]
    · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [f_lin, hm.1, hm.2]]
      simp [f_lin]
  have han_h : AnalyticAt ℝ z h := by
    rw [hz_eq_psum]
    refine hps_r.analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hh
  exact ⟨han_h.contDiffAt, hode⟩

private lemma painleveI_local_unique {y₁ y₂ : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hc₁ : ContDiffOn ℝ 2 y₁ (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hc₂ : ContDiffOn ℝ 2 y₂ (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (heq₁ : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), deriv (deriv y₁) x = 6 * (y₁ x) ^ 2 - x)
    (heq₂ : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), deriv (deriv y₂) x = 6 * (y₂ x) ^ 2 - x)
    (hy0 : y₁ x₀ = y₂ x₀) (hy'0 : deriv y₁ x₀ = deriv y₂ x₀) :
    Set.EqOn y₁ y₂ (Set.Ioo (x₀ - δ) (x₀ + δ)) := by
  intro x hx
  rcases eq_or_ne x x₀ with rfl | hne
  · exact hy0
  let ρ : ℝ := (|x - x₀| + δ) / 2
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; have := abs_nonneg (x - x₀); linarith
  have hρ_lt : ρ < δ := by
    dsimp [ρ]; rw [Set.mem_Ioo] at hx
    have : |x - x₀| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hx_mem : |x - x₀| ≤ ρ := by
    dsimp [ρ]; rw [Set.mem_Ioo] at hx
    have : |x - x₀| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : Set.Icc (x₀ - ρ) (x₀ + ρ) ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) :=
    fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcont : ContinuousOn (fun z ↦ |y₁ z| + |y₂ z|) (Set.Icc (x₀ - ρ) (x₀ + ρ)) :=
    ((hc₁.continuousOn.mono hsub).abs).add ((hc₂.continuousOn.mono hsub).abs)
  obtain ⟨z_max, _, hz_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith)) hcont
  let B : ℝ := |y₁ z_max| + |y₂ z_max|
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hB_bound : ∀ z ∈ Set.Icc (x₀ - ρ) (x₀ + ρ), |y₁ z + y₂ z| ≤ B := fun z hz ↦
    (abs_add_le _ _).trans (hz_max hz)
  let L : ℝ := 1 + 12 * B
  let D : ℝ → ℝ := fun z ↦ (y₁ z - y₂ z) ^ 2 + (deriv y₁ z - deriv y₂ z) ^ 2
  have hD0 : D x₀ = 0 := by dsimp [D]; rw [hy0, hy'0]; ring
  have hD_deriv : ∀ z ∈ Set.Icc (x₀ - ρ) (x₀ + ρ),
      HasDerivAt D
        (2 * (y₁ z - y₂ z) * (deriv y₁ z - deriv y₂ z) +
          2 * (deriv y₁ z - deriv y₂ z) * (6 * (y₁ z + y₂ z) * (y₁ z - y₂ z))) z := by
    intro z hz
    have hzo : z ∈ Set.Ioo (x₀ - δ) (x₀ + δ) := hsub hz
    have hd1 : DifferentiableAt ℝ y₁ z :=
      (hc₁.contDiffAt (isOpen_Ioo.mem_nhds hzo)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ y₂ z :=
      (hc₂.contDiffAt (isOpen_Ioo.mem_nhds hzo)).differentiableAt (by norm_num)
    have hd1' : DifferentiableAt ℝ (deriv y₁) z :=
      ((hc₁.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds hzo)).differentiableAt one_ne_zero
    have hd2' : DifferentiableAt ℝ (deriv y₂) z :=
      ((hc₂.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds hzo)).differentiableAt one_ne_zero
    have hsub1 := (hd1.hasDerivAt.sub hd2.hasDerivAt).pow 2
    have hsub2 := (hd1'.hasDerivAt.sub hd2'.hasDerivAt).pow 2
    refine (hsub1.add hsub2).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    rw [heq₁ z hzo, heq₂ z hzo]; ring
  have hD_lip : ∀ z ∈ Set.Icc (x₀ - ρ) (x₀ + ρ),
      |2 * (y₁ z - y₂ z) * (deriv y₁ z - deriv y₂ z) +
        2 * (deriv y₁ z - deriv y₂ z) * (6 * (y₁ z + y₂ z) * (y₁ z - y₂ z))| ≤ L * D z := by
    intro z hz
    set u := y₁ z - y₂ z
    have h2uv : 2 * |u| * |deriv y₁ z - deriv y₂ z| ≤ u ^ 2 + (deriv y₁ z - deriv y₂ z) ^ 2 := by
      nlinarith [sq_nonneg (|u| - |deriv y₁ z - deriv y₂ z|), sq_abs u,
        sq_abs (deriv y₁ z - deriv y₂ z)]
    have hb := hB_bound z hz
    calc |2 * u * (deriv y₁ z - deriv y₂ z) +
            2 * (deriv y₁ z - deriv y₂ z) * (6 * (y₁ z + y₂ z) * u)|
      _ = |(1 + 6 * (y₁ z + y₂ z)) * (2 * u * (deriv y₁ z - deriv y₂ z))| := by ring_nf
      _ = |1 + 6 * (y₁ z + y₂ z)| * (2 * |u| * |deriv y₁ z - deriv y₂ z|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (1 + 6 * |y₁ z + y₂ z|) * (u ^ 2 + (deriv y₁ z - deriv y₂ z) ^ 2) := by
        refine mul_le_mul ?_ h2uv (by positivity) (by positivity)
        linarith [abs_add_le (1 : ℝ) (6 * (y₁ z + y₂ z)),
          show |6 * (y₁ z + y₂ z)| = 6 * |y₁ z + y₂ z| by rw [abs_mul]; norm_num,
          show |(1 : ℝ)| = 1 by norm_num]
      _ ≤ L * D z := by
        dsimp [L, D]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  suffices hDz : D x ≤ 0 by
    have h1 : 0 ≤ (y₁ x - y₂ x) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (deriv y₁ x - deriv y₂ x) ^ 2 := sq_nonneg _
    have hsq0 : (y₁ x - y₂ x) ^ 2 = 0 := by dsimp [D] at hDz; linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  rcases le_or_gt x₀ x with hge | hlt
  · let Φ : ℝ → ℝ := fun s ↦ -D (x₀ + s) * Real.exp (-L * s)
    have hΦ_deriv : ∀ s ∈ Set.Icc 0 ρ, HasDerivAt Φ
        (-(2 * (y₁ (x₀ + s) - y₂ (x₀ + s)) * (deriv y₁ (x₀ + s) - deriv y₂ (x₀ + s)) +
            2 * (deriv y₁ (x₀ + s) - deriv y₂ (x₀ + s)) *
              (6 * (y₁ (x₀ + s) + y₂ (x₀ + s)) * (y₁ (x₀ + s) - y₂ (x₀ + s))) -
            L * D (x₀ + s)) * Real.exp (-L * s)) s := by
      intro s hs
      have hzs : x₀ + s ∈ Set.Icc (x₀ - ρ) (x₀ + ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdD := ((hD_deriv (x₀ + s) hzs).comp s ((hasDerivAt_id s).const_add x₀)).neg
      have hdE := ((hasDerivAt_id s).const_mul (-L)).exp
      refine (hdD.mul hdE).congr_deriv ?_
      dsimp only [Pi.neg_apply, Function.comp_apply, id_eq]; ring
    have hmono : MonotoneOn Φ (Set.Icc 0 ρ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
        (fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hsc := interior_subset hs
          rw [(hΦ_deriv s hsc).deriv]
          have hzs : x₀ + s ∈ Set.Icc (x₀ - ρ) (x₀ + ρ) :=
            ⟨by linarith [hsc.1], by linarith [hsc.2]⟩
          have hlip := (abs_le.mp (hD_lip (x₀ + s) hzs)).2
          exact mul_nonneg (by linarith) (Real.exp_pos _).le)
    have hs_mem : x - x₀ ∈ Set.Icc 0 ρ :=
      ⟨by linarith, by linarith [(abs_le.mp hx_mem).2]⟩
    have hle := hmono ⟨le_rfl, hρ_pos.le⟩ hs_mem hs_mem.1
    dsimp [Φ] at hle
    rw [add_zero, hD0, neg_zero, zero_mul, add_sub_cancel] at hle
    have hneg : 0 ≤ -D x := nonneg_of_mul_nonneg_left hle (Real.exp_pos _)
    linarith
  · let Φ : ℝ → ℝ := fun s ↦ -D (x₀ - s) * Real.exp (-L * s)
    have hΦ_deriv : ∀ s ∈ Set.Icc 0 ρ, HasDerivAt Φ
        ((2 * (y₁ (x₀ - s) - y₂ (x₀ - s)) * (deriv y₁ (x₀ - s) - deriv y₂ (x₀ - s)) +
            2 * (deriv y₁ (x₀ - s) - deriv y₂ (x₀ - s)) *
              (6 * (y₁ (x₀ - s) + y₂ (x₀ - s)) * (y₁ (x₀ - s) - y₂ (x₀ - s))) +
            L * D (x₀ - s)) * Real.exp (-L * s)) s := by
      intro s hs
      have hzs : x₀ - s ∈ Set.Icc (x₀ - ρ) (x₀ + ρ) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hdD := ((hD_deriv (x₀ - s) hzs).comp s
        ((hasDerivAt_const s x₀).sub (hasDerivAt_id s))).neg
      have hdE := ((hasDerivAt_id s).const_mul (-L)).exp
      refine (hdD.mul hdE).congr_deriv ?_
      dsimp only [Pi.neg_apply, Function.comp_apply, id_eq]; ring
    have hmono : MonotoneOn Φ (Set.Icc 0 ρ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
        (fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hsc := interior_subset hs
          rw [(hΦ_deriv s hsc).deriv]
          have hzs : x₀ - s ∈ Set.Icc (x₀ - ρ) (x₀ + ρ) :=
            ⟨by linarith [hsc.2], by linarith [hsc.1]⟩
          have hlip := (abs_le.mp (hD_lip (x₀ - s) hzs)).1
          exact mul_nonneg (by linarith) (Real.exp_pos _).le)
    have hs_mem : x₀ - x ∈ Set.Icc 0 ρ :=
      ⟨by linarith, by linarith [(abs_le.mp hx_mem).1]⟩
    have hle := hmono ⟨le_rfl, hρ_pos.le⟩ hs_mem hs_mem.1
    dsimp [Φ] at hle
    rw [sub_zero, hD0, neg_zero, zero_mul, sub_sub_cancel] at hle
    have hneg : 0 ≤ -D x := nonneg_of_mul_nonneg_left hle (Real.exp_pos _)
    linarith

/-- **Local real-analyticity of Painlevé I solutions:** every classical $C^2$ solution of
$y''(x) = 6 y(x)^2 - x$ on an open subset `s ⊆ ℝ` is real-analytic on a neighborhood of every
point of `s` (`AnalyticOnNhd ℝ y s`). -/
theorem IsPainleveIOn.analyticOnNhd {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s) :
    AnalyticOnNhd ℝ y s := by
  intro x₀ hx₀
  obtain ⟨r_s, hrs_pos, hball_s⟩ := Metric.isOpen_iff.mp hy.isOpen x₀ hx₀
  obtain ⟨hz0, hz'0, hz_ode, han0⟩ :=
    painleveIPowerSeries_solves x₀ (y x₀) (deriv y x₀)
  let R := taylorMajorantBase x₀ (y x₀) (deriv y x₀)
  have hR6 : 6 ≤ R := six_le_taylorMajorantBase x₀ (y x₀) (deriv y x₀)
  let r₀ : ℝ := 1 / (8 * R ^ 2)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  let δ : ℝ := min r_s r₀
  have hδ_pos : 0 < δ := lt_min hrs_pos hr₀_pos
  have hδ_le_s : δ ≤ r_s := min_le_left _ _
  have hδ_le_r : δ ≤ r₀ := min_le_right _ _
  let z : ℝ → ℝ := fun h ↦ ∑' n : ℕ, painleveITaylorCoeff x₀ (y x₀) (deriv y x₀) n * h ^ n
  let y_ps : ℝ → ℝ := fun x ↦ z (x - x₀)
  have han0' : AnalyticAt ℝ z ((fun x : ℝ ↦ x - x₀) x₀) := by dsimp; rw [sub_self]; exact han0
  have hshift_an : AnalyticAt ℝ (fun x : ℝ ↦ x - x₀) x₀ := analyticAt_id.sub analyticAt_const
  have han_yps : AnalyticAt ℝ y_ps x₀ :=
    AnalyticAt.comp (g := z) (f := fun x : ℝ ↦ x - x₀) han0' hshift_an
  have hsub_s : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ s := fun x hx ↦
    hball_s (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hx.1, hδ_le_s], by linarith only [hx.2, hδ_le_s]⟩)
  have habs_lt : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), |x - x₀| < 1 / (8 * R ^ 2) := fun x hx ↦
    (abs_lt.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩).trans_le hδ_le_r
  have hyps_c2 : ContDiffOn ℝ 2 y_ps (Set.Ioo (x₀ - δ) (x₀ + δ)) := fun x hx ↦
    ((hz_ode (x - x₀) (habs_lt x hx)).1.comp x
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  have hyps_deriv : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), deriv y_ps x = deriv z (x - x₀) := by
    intro x hx
    have hd : DifferentiableAt ℝ z (x - x₀) :=
      (hz_ode (x - x₀) (habs_lt x hx)).1.differentiableAt (by norm_num)
    have hcomp : HasDerivAt y_ps (deriv z (x - x₀) * 1) x :=
      HasDerivAt.comp (h₂ := z) (h := fun w : ℝ ↦ w - x₀) x
        hd.hasDerivAt ((hasDerivAt_id' x).sub_const x₀)
    simpa only [mul_one] using hcomp.deriv
  have hz_c2 : ContDiffOn ℝ 2 z (Metric.ball (0 : ℝ) (1 / (8 * R ^ 2))) := fun h hh ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact (hz_ode h hh).1.contDiffWithinAt
  have hyps_ode : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ),
      deriv (deriv y_ps) x = 6 * (y_ps x) ^ 2 - x := by
    intro x hx
    have hh := habs_lt x hx
    have hmem_b : x - x₀ ∈ Metric.ball (0 : ℝ) (1 / (8 * R ^ 2)) := by
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have hd' : DifferentiableAt ℝ (deriv z) (x - x₀) :=
      ((hz_c2.deriv_of_isOpen Metric.isOpen_ball (by norm_num)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hmem_b)).differentiableAt one_ne_zero
    have heq_d : deriv y_ps =ᶠ[𝓝 x] fun w ↦ deriv z (w - x₀) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw
      exact hyps_deriv w hw
    have hd2_comp : HasDerivAt (fun w : ℝ ↦ deriv z (w - x₀))
        (deriv (deriv z) (x - x₀) * 1) x :=
      HasDerivAt.comp (h₂ := deriv z) (h := fun w : ℝ ↦ w - x₀) x
        hd'.hasDerivAt ((hasDerivAt_id' x).sub_const x₀)
    have hd2 : HasDerivAt (deriv y_ps) (deriv (deriv z) (x - x₀) * 1) x :=
      hd2_comp.congr_of_eventuallyEq heq_d
    rw [hd2.deriv, mul_one, (hz_ode (x - x₀) hh).2, add_sub_cancel]
  have hx₀_mem : x₀ ∈ Set.Ioo (x₀ - δ) (x₀ + δ) :=
    ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩
  have heq : Set.EqOn y y_ps (Set.Ioo (x₀ - δ) (x₀ + δ)) :=
    painleveI_local_unique hδ_pos (hy.contDiffOn.mono hsub_s) hyps_c2
      (fun x hx ↦ hy.deriv_deriv_eq (hsub_s hx)) hyps_ode
      (by dsimp [y_ps]; rw [sub_self]; exact hz0.symm)
      (by rw [hyps_deriv x₀ hx₀_mem, sub_self]; exact hz'0.symm)
  exact han_yps.congr (eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ioo (x₀ - δ) (x₀ + δ), isOpen_Ioo.mem_nhds hx₀_mem, heq.symm⟩)

/-- **Analytic (`ContDiffOn ℝ ⊤`) bootstrap for Painlevé I solutions:** every classical $C^2$
solution of $y''(x) = 6 y(x)^2 - x$ on an open subset `s ⊆ ℝ` satisfies `ContDiffOn ℝ ⊤ y s`. -/
theorem IsPainleveIOn.contDiffOn_top {y : ℝ → ℝ} {s : Set ℝ} (hy : IsPainleveIOn y s) :
    ContDiffOn ℝ ⊤ y s :=
  hy.analyticOnNhd.contDiffOn_of_completeSpace

end AnalyticBootstrap

end ODE

end
