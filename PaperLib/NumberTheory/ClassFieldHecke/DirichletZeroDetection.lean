module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticFunction.TruncatedMoebius
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.MoebiusMollifier
import TauCeti.NumberTheory.LSeries.SmoothedSum.MoebiusMollifier

/-!
# Type-I Mellin–Mollifier Zero Detection for Dirichlet L-Functions

This auxiliary module provides the (under standard Lean axioms) Mellin contour shift and Type-I zero
detector for
nonprincipal Dirichlet `L`-functions `DirichletCharacter.LFunction χ`, used by
`PaperLib.NumberTheory.LSeries.DirichletZeroDensity`.

## Main declarations

- `DirichletCharacter.exists_norm_Gamma_strip_exp_le`: uniform exponential decay of `Complex.Gamma`
  on `-1 / 2 ≤ w.re ≤ 2`, `1 / 12 ≤ ‖w‖`.
- `DirichletCharacter.exists_typeI_mollifier_detector`: for `Y` sufficiently large relative to
  `Q`, `H`, and `X₀`, any zero `ρ` of `χ.LFunction` (`χ ≠ 1`, `q ≤ Q`, `3 / 4 ≤ ρ.re`,
  `|ρ.im| ≤ H`) forces the smoothed mollifier sum over `X₀ < n ≤ ⌊Y ^ 2⌋₊` to have norm `≥ 1 / 4`.
-/

public noncomputable section

open Complex Real Filter MeasureTheory Finset RiemannZeta
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius DirichletCharacter

namespace DirichletCharacter

/-- Pointwise bound `‖χ.moebiusMollifier X₀ s‖ ≤ 2 * √X₀` on `Re s ≥ 1 / 2`. -/
private lemma norm_moebiusMollifier_le_two_sqrt {q : ℕ} (χ : DirichletCharacter ℂ q) {X₀ : ℕ}
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖χ.moebiusMollifier X₀ s‖ ≤ 2 * Real.sqrt (X₀ : ℝ) := by
  rw [DirichletCharacter.moebiusMollifier_def, show Finset.Ioc 0 X₀ = Finset.Icc 1 X₀ by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ m ∈ Finset.Icc 1 X₀,
      ‖χ m * (μ m : ℂ) / (m : ℂ) ^ s‖ ≤
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ : ‖(μ m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.1) (by linarith)
    have hsqrt : (m : ℝ) ^ (-1 / 2 : ℝ) ≤
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsq_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
      have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        have h1' := Real.sq_sqrt hm_pos.le
        have h2' : (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) - 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hm.1, Nat.cast_one]
        nlinarith
      have h2_le : 1 / (2 * Real.sqrt (m : ℝ)) ≤
          Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hrpow_inv : (m : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (m : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]; congr 1; ring
      have heq : (Real.sqrt (m : ℝ))⁻¹ = 2 * (1 / (2 * Real.sqrt (m : ℝ))) := by
        field_simp [hsq_pos.ne']
      linarith
    calc ‖χ m * (μ m : ℂ) / (m : ℂ) ^ s‖
        = ‖χ m‖ * ‖(μ m : ℂ)‖ * ‖(m : ℂ) ^ (-s)‖ := by
          rw [div_eq_mul_inv, ← Complex.cpow_neg, norm_mul, norm_mul]
      _ ≤ 1 * 1 * (m : ℝ) ^ (-1 / 2 : ℝ) := by gcongr; exact χ.norm_le_one m
      _ ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by linarith
  have htel : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N,
      2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) = 2 * Real.sqrt (N : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  exact (Finset.sum_le_sum h1).trans (htel X₀).le

/-- Uniform exponential decay of `Complex.Gamma w` on `-1 / 2 ≤ w.re ≤ 2`, `1 / 12 ≤ ‖w‖`. -/
theorem exists_norm_Gamma_strip_exp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 →
      (1 / 12 : ℝ) ≤ ‖w‖ → ‖Complex.Gamma w‖ ≤ C * Real.exp (-|w.im|) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 3) (by norm_num)
  set c₀ : ℝ := π / 2 - 1
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith [Real.pi_gt_three]
  have hpoly : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ (3 : ℕ) * Real.exp (-c₀ * y) ≤
      (8 : ℝ) * (6 / c₀ ^ 3 + 1) := by
    intro y hy
    have hcub_exp : (c₀ * y) ^ 3 / 6 ≤ Real.exp (c₀ * y) := by
      have h := Real.pow_div_factorial_le_exp (c₀ * y) (by positivity) 3
      norm_num [Nat.factorial] at h; exact h
    have hcub : (1 + y) ^ (3 : ℕ) ≤ 8 * (1 + y ^ 3) := by
      rcases le_or_gt y 1 with hy1 | hy1
      · have h1 := (pow_le_pow_left₀ (by linarith) (by linarith : 1 + y ≤ 2) 3).trans_eq
          (by norm_num : (2 : ℝ) ^ 3 = 8)
        nlinarith [pow_nonneg hy 3]
      · nlinarith [pow_le_pow_left₀ (by linarith) (by linarith : 1 + y ≤ 2 * y) 3]
    have hrat : (1 + y ^ 3) / Real.exp (c₀ * y) ≤ 6 / c₀ ^ 3 + 1 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h1 : (1 : ℝ) ≤ Real.exp (c₀ * y) := Real.one_le_exp (by positivity)
      have h2 : y ^ 3 ≤ (6 / c₀ ^ 3) * Real.exp (c₀ * y) := by
        rw [show y ^ 3 = (6 / c₀ ^ 3) * ((c₀ * y) ^ 3 / 6) by rw [mul_pow]; field_simp [hc₀.ne']]
        exact mul_le_mul_of_nonneg_left hcub_exp (by positivity)
      linarith
    rw [show -c₀ * y = -(c₀ * y) by ring, Real.exp_neg, ← div_eq_mul_inv]
    calc (1 + y) ^ 3 / Real.exp (c₀ * y) ≤ (8 * (1 + y ^ 3)) / Real.exp (c₀ * y) := by gcongr
      _ = 8 * ((1 + y ^ 3) / Real.exp (c₀ * y)) := by ring
      _ ≤ 8 * (6 / c₀ ^ 3 + 1) := by gcongr
  refine ⟨12 * c₂ * (8 * (6 / c₀ ^ 3 + 1)), by positivity, fun w hlo hhi hnorm ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; linarith
  have hst1 := (hst (w + 1) (by simp; linarith) (by simp; linarith)).2
  rw [show (w + 1).im = w.im by simp] at hst1
  have hpow_le : (1 + |w.im|) ^ ((w + 1).re - 1 / 2) ≤ (1 + |w.im|) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by simp; linarith)
  have hexp_split : Real.exp (-π * |w.im| / 2) = Real.exp (-c₀ * |w.im|) * Real.exp (-|w.im|) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c₀]; ring
  rw [show Complex.Gamma w = Complex.Gamma (w + 1) / w by
    rw [Complex.Gamma_add_one w hw0, mul_div_cancel_left₀ _ hw0], norm_div]
  calc ‖Complex.Gamma (w + 1)‖ / ‖w‖
      ≤ (c₂ * (1 + |w.im|) ^ ((w + 1).re - 1 / 2) * Real.exp (-π * |w.im| / 2)) / (1 / 12) :=
        div_le_div₀ (by positivity) hst1 (by norm_num) hnorm
    _ = 12 * c₂ * ((1 + |w.im|) ^ ((w + 1).re - 1 / 2) * Real.exp (-c₀ * |w.im|)) *
          Real.exp (-|w.im|) := by rw [hexp_split]; ring
    _ ≤ 12 * c₂ * ((1 + |w.im|) ^ (3 : ℕ) * Real.exp (-c₀ * |w.im|)) * Real.exp (-|w.im|) := by
        gcongr
    _ ≤ 12 * c₂ * (8 * (6 / c₀ ^ 3 + 1)) * Real.exp (-|w.im|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoly |w.im| (abs_nonneg _)) (by positivity))
          (Real.exp_pos _).le

/-- Elementary linear-times-exponential absorption: `(1 + y) * exp (-y) ≤ 2 * exp (-y / 2)`. -/
private lemma one_add_mul_exp_neg_le {y : ℝ} :
    (1 + y) * Real.exp (-y) ≤ 2 * Real.exp (-y / 2) := by
  have h1 : 1 + y ≤ 2 * Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hsplit : Real.exp (-y) = Real.exp (-y / 2) * Real.exp (-y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcan : Real.exp (y / 2) * Real.exp (-y / 2) = 1 := by
    rw [← Real.exp_add, show y / 2 + -y / 2 = 0 by ring, Real.exp_zero]
  calc (1 + y) * Real.exp (-y)
      ≤ (2 * Real.exp (y / 2)) * (Real.exp (-y / 2) * Real.exp (-y / 2)) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (Real.exp (y / 2) * Real.exp (-y / 2)) * Real.exp (-y / 2) := by ring
    _ = 2 * Real.exp (-y / 2) := by rw [hcan, mul_one]

/-- Mellin contour shift for an entire nonprincipal Dirichlet `L`-function vanishing at `ρ`. -/
private lemma mellin_mollifier_dirichlet_contour_shift {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {X₀ : ℕ} {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ}
    (hLρ : χ.LFunction ρ = 0) (hρ_lo : (3 / 4 : ℝ) ≤ ρ.re) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * χ.LFunction (w + ρ) * χ.moebiusMollifier X₀ (w + ρ)
    HasSum (fun n : ℕ ↦
        mollifierConv X₀ n * χ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ))
      (((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)) := by
  intro G
  have hY_pos : 0 < Y := by linarith
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h hLρ
  set u₀ : ℝ := 1 / 2 - ρ.re
  have hu₀_lo : (-1 / 2 : ℝ) < u₀ := by dsimp [u₀]; linarith
  have hu₀_hi : u₀ ≤ -1 / 4 := by dsimp [u₀]; linarith
  have hmoll_eq : ∀ n : ℕ, mollifierConv X₀ n =
      (ArithmeticFunction.truncatedMoebiusDivisorSum X₀ n : ℂ) := fun n ↦ by
    rw [ArithmeticFunction.truncatedMoebiusDivisorSum_apply, Int.cast_sum]
    by_cases hn : n = 0 <;> simp [mollifierConv, hn]
  have hhasSum := χ.hasSum_mul_moebiusMollifier_exp X₀ ρ (σ := 2) (x := Y⁻¹)
    (by norm_num) (by linarith) (inv_pos.mpr hY_pos)
  have hinv_cpow : ∀ z : ℂ, ((Y⁻¹ : ℝ) : ℂ) ^ (-z) = (Y : ℂ) ^ z := fun z ↦ by
    rw [ofReal_inv, inv_cpow_eq_ite]; split_ifs with h
    · exfalso; rw [Complex.arg_ofReal_of_nonneg hY_pos.le] at h; exact Real.pi_ne_zero h.symm
    · rw [Complex.cpow_neg, inv_inv]
  have hmel_eq : mellinInv 2
        (fun w ↦ Complex.Gamma w * (χ.LFunction (w + ρ) * χ.moebiusMollifier X₀ (w + ρ))) Y⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [smul_eq_mul, G]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hinv_cpow]; ring
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_exp_le
  set K_G : ℝ := CΓ * (2 * (q : ℝ) * (3 + |ρ.im|)) * (2 * Real.sqrt (X₀ : ℝ)) * 2
  have hG_pt_bd : ∀ w : ℂ, u₀ ≤ w.re → w.re ≤ 2 → (1 / 12 : ℝ) ≤ ‖w‖ →
      ‖G w‖ ≤ Y ^ w.re * K_G * Real.exp (-(1 / 2 : ℝ) * |w.im|) := fun w hlo hhi hnorm_w ↦ by
    have hre : (1 / 2 : ℝ) ≤ (w + ρ).re := by simp [u₀] at hlo ⊢; linarith
    have hGw := hΓ w (by linarith) hhi hnorm_w
    have hLw : ‖χ.LFunction (w + ρ)‖ ≤ 2 * (q : ℝ) * (3 + |ρ.im|) * (1 + |w.im|) := by
      have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < (w + ρ).re)
      have hnorm_le : ‖w + ρ‖ ≤ (3 + |ρ.im|) * (1 + |w.im|) := by
        have hre_abs : |(w + ρ).re| ≤ 3 := by rw [abs_of_pos (by linarith)]; simp; linarith
        have him_abs : |(w + ρ).im| ≤ |w.im| + |ρ.im| := by simpa using abs_add_le w.im ρ.im
        have := Complex.norm_le_abs_re_add_abs_im (w + ρ)
        nlinarith [abs_nonneg ρ.im, abs_nonneg w.im]
      calc ‖χ.LFunction (w + ρ)‖ ≤ (q : ℝ) * ‖w + ρ‖ / (w + ρ).re := h1
        _ ≤ (q : ℝ) * ((3 + |ρ.im|) * (1 + |w.im|)) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) hre
        _ = 2 * (q : ℝ) * (3 + |ρ.im|) * (1 + |w.im|) := by ring
    have hMw := norm_moebiusMollifier_le_two_sqrt χ (X₀ := X₀) hre
    dsimp only [G]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY_pos w]
    calc Y ^ w.re * ‖Complex.Gamma w‖ * ‖χ.LFunction (w + ρ)‖ * ‖χ.moebiusMollifier X₀ (w + ρ)‖
        ≤ Y ^ w.re * (CΓ * Real.exp (-|w.im|)) *
            (2 * (q : ℝ) * (3 + |ρ.im|) * (1 + |w.im|)) * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
      _ = Y ^ w.re * (CΓ * (2 * (q : ℝ) * (3 + |ρ.im|)) * (2 * Real.sqrt (X₀ : ℝ))) *
            ((1 + |w.im|) * Real.exp (-|w.im|)) := by ring
      _ ≤ Y ^ w.re * (CΓ * (2 * (q : ℝ) * (3 + |ρ.im|)) * (2 * Real.sqrt (X₀ : ℝ))) *
            (2 * Real.exp (-|w.im| / 2)) :=
          mul_le_mul_of_nonneg_left one_add_mul_exp_neg_le (by positivity)
      _ = Y ^ w.re * K_G * Real.exp (-(1 / 2 : ℝ) * |w.im|) := by dsimp [K_G]; ring_nf
  have hM_diff : Differentiable ℂ (fun z : ℂ ↦ χ.moebiusMollifier X₀ (z + ρ)) :=
    (χ.differentiable_moebiusMollifier X₀).comp (differentiable_id.add_const ρ)
  have hL_diff : Differentiable ℂ (fun z : ℂ ↦ χ.LFunction (z + ρ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.add_const ρ)
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ (Y : ℂ) ^ z) :=
    Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hY_pos.ne'))
  have hG_diff_pt : ∀ w : ℂ, (-3 / 4 : ℝ) < w.re → w ≠ 0 → DifferentiableAt ℂ G w := fun w hw hw0 ↦
    (((hpow_diff w).mul (Complex.differentiableAt_Gamma w fun m h ↦ by
      have hre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re h
      rcases m with _ | m; · exact hw0 (by simpa using h)
      · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)).mul (hL_diff w)).mul (hM_diff w)
  have hInt_line : ∀ u : ℝ, u₀ ≤ u → u ≤ 2 → (1 / 12 : ℝ) ≤ |u| →
      Integrable fun v : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I) := fun u hlo hhi hu_abs ↦ by
    have hu_nz : u ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu_abs; linarith
    let line : ℝ → ℂ := fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I
    have hline : Continuous line :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous fun v : ℝ ↦ G (line v) :=
      continuous_iff_continuousAt.mpr fun v ↦ by
        have hw_nz : line v ≠ 0 := fun h ↦
          hu_nz (by simpa [line] using congrArg Complex.re h)
        exact ContinuousAt.comp
          (hG_diff_pt (line v) (by simp [line]; linarith) hw_nz).continuousAt
          (hline.continuousAt (x := v))
    refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Y ^ u * K_G)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := hu_abs.trans (by simpa [w] using Complex.abs_re_le_norm w)
    simpa [w] using hG_pt_bd w (by simp [w]; linarith) (by simp [w]; linarith) hnorm_w
  have hInt_right : Integrable fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
    simpa using hInt_line 2 (by linarith) le_rfl (by norm_num)
  have hInt_left : Integrable fun v : ℝ ↦ G ((u₀ : ℂ) + (v : ℂ) * I) :=
    hInt_line u₀ le_rfl (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hGamma1_an0 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1)) 0 :=
    (Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (0 : ℝ) < ((0 : ℂ) + 1).re)] with z hz
      exact Complex.differentiableAt_Gamma z fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this
        linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])).comp
      (f := fun w : ℂ ↦ w + 1) (analyticAt_id.add analyticAt_const)
  have hnum_an0 : AnalyticAt ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w * Complex.Gamma (w + 1) *
      χ.LFunction (w + ρ) * χ.moebiusMollifier X₀ (w + ρ)) 0 :=
    (((hpow_diff.analyticAt 0).mul hGamma1_an0).mul (hL_diff.analyticAt 0)).mul
      (hM_diff.analyticAt 0)
  have hmero0 : MeromorphicAt G 0 := by
    have heq : G =ᶠ[𝓝[≠] 0] fun w ↦ (w - 0)⁻¹ * ((Y : ℂ) ^ w * Complex.Gamma (w + 1) *
        χ.LFunction (w + ρ) * χ.moebiusMollifier X₀ (w + ρ)) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; field_simp [hw]
    exact ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul
      hnum_an0.meromorphicAt).congr heq.symm
  have hres0 : TauCeti.Contour.residue G 0 = 0 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero0 ?_
    have hlim : Tendsto (fun w : ℂ ↦ (Y : ℂ) ^ w * Complex.Gamma (w + 1) *
        χ.LFunction (w + ρ) * χ.moebiusMollifier X₀ (w + ρ)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [hLρ] using hnum_an0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; ring)
  have hrect_eq : ∀ R : ℝ, 1 ≤ R →
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I))) = 0 := fun R hR ↦ by
    set z_bl : ℂ := (u₀ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w_tr : ℂ := (2 : ℂ) + (R : ℂ) * I
    set U : Set ℂ := {w : ℂ | (-3 / 4 : ℝ) < w.re ∧ w.re < 3}
    set S_sing : Finset ℂ := {0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun w hw ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, show z_bl.re = u₀ by simp [z_bl],
        show w_tr.re = 2 by simp [w_tr], Set.uIcc_of_le (by linarith)] at hw
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hG_diff : DifferentiableOn ℂ G (U \ (S_sing : Set ℂ)) := fun w ⟨hwU, hwS⟩ ↦
      (hG_diff_pt w hwU.1 fun h ↦
        hwS (Finset.mem_coe.mpr (by simp [S_sing, h]))).differentiableWithinAt
    have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_sing : Set ℂ) := by
      intro s hs hmem
      have hs0 : s = 0 := by simpa [S_sing] using hmem
      rw [hs0, Complex.frontier_rectangle z_bl w_tr, show z_bl.re = u₀ by simp [z_bl],
        show w_tr.re = 2 by simp [w_tr], show z_bl.im = -R by simp [z_bl],
        show w_tr.im = R by simp [w_tr], Set.uIcc_of_le (by linarith),
        Set.uIcc_of_le (by linarith)] at hs
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, Complex.zero_re, Complex.zero_im] at hs
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hrect_int := Complex.integral_rectBoundary (hG_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
    rw [show z_bl.re = u₀ by simp [z_bl], show w_tr.re = 2 by simp [w_tr],
      show z_bl.im = -R by simp [z_bl], show w_tr.im = R by simp [w_tr],
      show (∫ y in (-R)..R, G (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        ∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I) by simp only [ofReal_ofNat]] at hrect_int
    rw [hrect_int, show ∑ s ∈ S_sing,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s •
        TauCeti.Contour.residue G s = 0 by simp [S_sing, hres0]] at hres_thm
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hres_thm
    rw [smul_zero, mul_zero] at hmul; rw [← hmul]
    simp only [smul_eq_mul, ofReal_mul, ofReal_ofNat]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring_nf
  have hhor_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) :=
    fun sgn hsgn ↦ squeeze_zero_norm' (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        Y ^ (2 : ℝ) * K_G * Real.exp (-(1 / 2 : ℝ) * R)) (fun u hu ↦ ?_)).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hu
        set w : ℂ := (u : ℂ) + ((sgn * R : ℝ) : ℂ) * I
        have hw_re : w.re = u := by simp [w]
        have hw_im : |w.im| = R := by simp [w, abs_mul, hsgn, abs_of_pos (by linarith : 0 < R)]
        have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; rw [hw_im] at this; linarith
        have h1 := hG_pt_bd w (by rw [hw_re]; linarith [hu.1]) (by rw [hw_re]; exact hu.2) hnorm_w
        rw [hw_re, hw_im] at h1
        have hYu : Y ^ u ≤ Y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY hu.2
        exact h1.trans (by gcongr)
      · rw [abs_of_nonneg (by linarith : 0 ≤ 2 - u₀)]) (by
      have h1 : Tendsto (fun R : ℝ ↦ -(1 / 2 : ℝ) * R) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
          (fun R ↦ by dsimp [Function.comp]; ring)
      simpa [mul_assoc] using
        ((Real.tendsto_exp_atBot.comp h1).const_mul (Y ^ (2 : ℝ) * K_G)).mul_const (2 - u₀))
  have hlim_right := (intervalIntegral_tendsto_integral hInt_right
    tendsto_neg_atTop_atBot tendsto_id).const_mul ((2 * π : ℝ) : ℂ)⁻¹
  have hlim_left := (intervalIntegral_tendsto_integral hInt_left
    tendsto_neg_atTop_atBot tendsto_id).const_mul ((2 * π : ℝ) : ℂ)⁻¹
  have hlim_hor : Tendsto (fun R : ℝ ↦ (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop (𝓝 0) := by
    have h1 := hhor_zero 1 (by norm_num); have h2 := hhor_zero (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at h1 h2
    simpa using (h1.sub h2).const_mul (2 * (π : ℂ) * I)⁻¹
  have hlim_zero : Tendsto (fun R : ℝ ↦
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR; exact (hrect_eq R hR).symm)
  have heq_lim := tendsto_nhds_unique ((hlim_right.sub hlim_left).sub hlim_hor) hlim_zero
  rw [sub_zero, sub_eq_zero] at heq_lim; rw [hmel_eq, heq_lim] at hhasSum
  exact hhasSum.congr_fun fun n ↦ by
    rw [hmoll_eq n, neg_mul, ← div_eq_mul_inv, neg_div]; ring

/-- Tail bound for the exponentially smoothed mollifier sum beyond `Y ^ 2`. -/
private lemma tsum_tail_mollifier_le {q : ℕ} (χ : DirichletCharacter ℂ q) {X₀ : ℕ} {Y : ℝ}
    (hY : 8 ≤ Y) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    ‖∑' n : {n : ℕ // ⌊Y ^ 2⌋₊ < n},
        mollifierConv X₀ n.val * χ n.val * (n.val : ℂ) ^ (-ρ) *
          (Real.exp (-(n.val : ℝ) / Y) : ℂ)‖ ≤
      32 * Y ^ 2 * Real.exp (-Y / 2) := by
  have hY_pos : 0 < Y := by linarith
  have hstep : ∀ n : ℕ, ⌊Y ^ 2⌋₊ < n →
      ‖mollifierConv X₀ n * χ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤
        Real.exp (-Y / 2) * ((n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))) := by
    intro n hn
    have hn_ge : Y ^ 2 < (n : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
    have hn_pos : (0 : ℝ) < n := by nlinarith
    have hconv : ‖mollifierConv X₀ n‖ ≤ (n : ℝ) :=
      (norm_mollifierConv_le_iterDivCount X₀ n).trans (by exact_mod_cast iterDivCount_two_le n)
    have hpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ n by omega))
        (by linarith)
    have hexp : Real.exp (-(n : ℝ) / Y) ≤ Real.exp (-Y / 2) * Real.exp (-(n : ℝ) / (2 * Y)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : Y / 2 ≤ (n : ℝ) / (2 * Y) := by
        rw [div_le_div_iff₀ zero_lt_two (by positivity)]; nlinarith
      have h2 : -(n : ℝ) / Y = -(n : ℝ) / (2 * Y) - (n : ℝ) / (2 * Y) := by
        field_simp [hY_pos.ne']; ring
      linarith
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖mollifierConv X₀ n‖ * ‖χ n‖ * ‖(n : ℂ) ^ (-ρ)‖ * Real.exp (-(n : ℝ) / Y)
        ≤ (n : ℝ) * 1 * 1 * (Real.exp (-Y / 2) * Real.exp (-(n : ℝ) / (2 * Y))) := by
          gcongr; exact χ.norm_le_one n
      _ = Real.exp (-Y / 2) * ((n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))) := by ring
  set r : ℝ := Real.exp (-1 / (4 * Y))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have h1_sub_r : 1 / (8 * Y) ≤ 1 - r := by
    have hinv : r = (Real.exp (1 / (4 * Y)))⁻¹ := by
      dsimp only [r]; rw [← Real.exp_neg]; congr 1; ring
    have hle : r ≤ (1 + 1 / (4 * Y))⁻¹ :=
      hinv ▸ inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (4 * Y))])
    have h2 : 1 - (1 + 1 / (4 * Y))⁻¹ = 1 / (4 * Y + 1) := by
      have h4Y1 : (4 * Y + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hY_pos.ne', h4Y1]; ring
    have h3 : 1 / (8 * Y) ≤ 1 / (4 * Y + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  have hterm_geom : ∀ n : ℕ, (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) ≤ 4 * Y * r ^ n := fun n ↦ by
    have hmul : (n : ℝ) * Real.exp (-(n : ℝ) / (4 * Y)) ≤ 4 * Y := by
      have hexp_ge : (n : ℝ) / (4 * Y) ≤ Real.exp ((n : ℝ) / (4 * Y)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) / (4 * Y))]
      have h1 : (n : ℝ) ≤ 4 * Y * Real.exp ((n : ℝ) / (4 * Y)) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Y)).mp hexp_ge; linarith
      calc (n : ℝ) * Real.exp (-(n : ℝ) / (4 * Y))
          ≤ (4 * Y * Real.exp ((n : ℝ) / (4 * Y))) * Real.exp (-(n : ℝ) / (4 * Y)) := by gcongr
        _ = 4 * Y * (Real.exp ((n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / (4 * Y))) := by ring
        _ = 4 * Y := by
          rw [← Real.exp_add, show (n : ℝ) / (4 * Y) + -(n : ℝ) / (4 * Y) = 0 by ring,
            Real.exp_zero, mul_one]
    have hrn : r ^ n = Real.exp (-(n : ℝ) / (4 * Y)) := by
      dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
    have hsplit : Real.exp (-(n : ℝ) / (2 * Y)) =
        Real.exp (-(n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / (4 * Y)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hY_pos.ne']; ring
    rw [hsplit, hrn]
    calc (n : ℝ) * (Real.exp (-(n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / (4 * Y)))
        = ((n : ℝ) * Real.exp (-(n : ℝ) / (4 * Y))) * Real.exp (-(n : ℝ) / (4 * Y)) := by ring
      _ ≤ (4 * Y) * Real.exp (-(n : ℝ) / (4 * Y)) := by gcongr
  have hsum_geom : Summable (fun n : ℕ ↦ Real.exp (-Y / 2) * (4 * Y * r ^ n)) :=
    ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (4 * Y)).mul_left _
  have hsum_sub : Summable (fun n : {n : ℕ // ⌊Y ^ 2⌋₊ < n} ↦
      Real.exp (-Y / 2) * (4 * Y * r ^ n.val)) := hsum_geom.comp_injective Subtype.val_injective
  have hdom : ∀ n : {n : ℕ // ⌊Y ^ 2⌋₊ < n},
      ‖mollifierConv X₀ n.val * χ n.val * (n.val : ℂ) ^ (-ρ) *
        (Real.exp (-(n.val : ℝ) / Y) : ℂ)‖ ≤ Real.exp (-Y / 2) * (4 * Y * r ^ n.val) := fun n ↦
    (hstep n.val n.property).trans (mul_le_mul_of_nonneg_left (hterm_geom n.val)
        (Real.exp_pos _).le)
  have hsum_norm : Summable (fun n : {n : ℕ // ⌊Y ^ 2⌋₊ < n} ↦
      ‖mollifierConv X₀ n.val * χ n.val * (n.val : ℂ) ^ (-ρ) * (Real.exp
          (-(n.val : ℝ) / Y) : ℂ)‖) :=
    hsum_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have hinv_le : (1 - r)⁻¹ ≤ 8 * Y := by
    simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 1 / (8 * Y)) h1_sub_r
  calc ‖∑' n : {n : ℕ // ⌊Y ^ 2⌋₊ < n},
          mollifierConv X₀ n.val * χ n.val * (n.val : ℂ) ^ (-ρ) * (Real.exp (-(n.val : ℝ) / Y) : ℂ)‖
      ≤ ∑' n : {n : ℕ // ⌊Y ^ 2⌋₊ < n},
          ‖mollifierConv X₀ n.val * χ n.val * (n.val : ℂ) ^ (-ρ) * (Real.exp
              (-(n.val : ℝ) / Y) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : {n : ℕ // ⌊Y ^ 2⌋₊ < n}, Real.exp (-Y / 2) * (4 * Y * r ^ n.val) :=
        hsum_norm.tsum_le_tsum hdom hsum_sub
    _ ≤ ∑' n : ℕ, Real.exp (-Y / 2) * (4 * Y * r ^ n) :=
        hsum_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_geom
    _ = Real.exp (-Y / 2) * (4 * Y * (1 - r)⁻¹) := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    _ ≤ Real.exp (-Y / 2) * (4 * Y * (8 * Y)) := by gcongr
    _ = 32 * Y ^ 2 * Real.exp (-Y / 2) := by ring

/-- Pure Type-I zero detector for nonprincipal Dirichlet `L`-functions: for `Y` sufficiently large
relative to `Q`, `H`, and `X₀`, every zero `ρ` of `χ.LFunction` (`q ≤ Q`, `χ ≠ 1`) with
`3 / 4 ≤ ρ.re < 1` and `|ρ.im| ≤ H` forces the smoothed mollifier sum over `X₀ < n ≤ ⌊Y ^ 2⌋₊`
to have norm at least `1 / 4`. -/
theorem exists_typeI_mollifier_detector :
    ∃ C_det : ℝ, 1 ≤ C_det ∧ ∀ {Q q X₀ : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → q ≤ Q → 1 ≤ X₀ → ∀ {H Y : ℝ}, 1 ≤ H → 6144 ≤ Y →
        C_det * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H ≤ Y ^ (1 / 4 : ℝ) →
        ∀ {ρ : ℂ}, (3 / 4 : ℝ) ≤ ρ.re → |ρ.im| ≤ H → χ.LFunction ρ = 0 →
          (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊,
            mollifierConv X₀ n * χ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_exp_le
  set C_int : ℝ := 128 * CΓ
  refine ⟨max 1 (4 * C_int), le_max_left _ _,
    fun {Q q X₀} _ {χ} hχ hqQ hX₀ {H Y} hH hY hY_cond {ρ} hρ_lo hρ_im hLρ ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  have hshift := mellin_mollifier_dirichlet_contour_shift hχ (X₀ := X₀) hY_ge1 hLρ hρ_lo
  set F : ℕ → ℂ := fun n ↦
    mollifierConv X₀ n * χ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  have hsplit := hshift.summable.sum_add_tsum_compl (s := Finset.range (⌊Y ^ 2⌋₊ + 1))
  rw [hshift.tsum_eq] at hsplit
  have hX₀_le : X₀ ≤ ⌊Y ^ 2⌋₊ := by
    have h1 : Real.sqrt (X₀ : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      have hQ1 : (1 : ℝ) ≤ Q := by have := NeZero.pos q; exact_mod_cast (show 1 ≤ Q by omega)
      have hC1 : (1 : ℝ) ≤ max 1 (4 * C_int) := le_max_left _ _
      calc Real.sqrt (X₀ : ℝ) = 1 * 1 * Real.sqrt (X₀ : ℝ) * 1 := by ring
        _ ≤ max 1 (4 * C_int) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H := by gcongr
        _ ≤ Y ^ (1 / 4 : ℝ) := hY_cond
    have h2 : (X₀ : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (Nat.cast_nonneg X₀), ← Real.rpow_natCast,
        ← Real.rpow_mul hY_pos.le] at hsq
      norm_num at hsq; exact hsq
    exact Nat.le_floor (h2.trans (by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)))
  have hfin_eq : ∑ n ∈ Finset.range (⌊Y ^ 2⌋₊ + 1), F n =
      F 1 + ∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊, F n := by
    have hrange : Finset.range (⌊Y ^ 2⌋₊ + 1) =
        insert 0 (insert 1 (Finset.Icc 2 X₀ ∪ Finset.Ioc X₀ ⌊Y ^ 2⌋₊)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_Ioc]; omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
      Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
    have hmid : ∑ n ∈ Finset.Icc 2 X₀, F n = 0 := Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; simp [F, mollifierConv_eq_zero_of_le hn.1 hn.2]
    rw [hmid, zero_add, show F 0 = 0 by simp [F], zero_add]
  have hF1_ge : (3 / 4 : ℝ) ≤ ‖F 1‖ := by
    have hF1_eq : F 1 = (Real.exp (-1 / Y) : ℂ) := by simp [F, mollifierConv_one hX₀]
    rw [hF1_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_div]
    have h1 := Real.add_one_le_exp (-(1 / Y))
    have h2 : (1 : ℝ) / Y ≤ 1 / 8 := by rw [div_le_div_iff₀ hY_pos (by norm_num)]; linarith
    linarith
  have htail_compl : ‖∑' n : {x : ℕ // x ∉ Finset.range (⌊Y ^ 2⌋₊ + 1)}, F n.val‖ ≤ 1 / 4 := by
    let heqv : {x : ℕ // x ∉ Finset.range (⌊Y ^ 2⌋₊ + 1)} ≃ {n : ℕ // ⌊Y ^ 2⌋₊ < n} :=
      Equiv.subtypeEquivRight fun n ↦ by simp only [Finset.mem_range]; omega
    have htsum_eq : (∑' n : {x : ℕ // x ∉ Finset.range (⌊Y ^ 2⌋₊ + 1)}, F n.val) =
        ∑' n : {n : ℕ // ⌊Y ^ 2⌋₊ < n}, F n.val := by
      rw [← heqv.tsum_eq fun n ↦ F n.val]; exact tsum_congr fun _ ↦ rfl
    rw [htsum_eq]
    have hexp : 32 * Y ^ 2 * Real.exp (-Y / 2) ≤ 1 / 4 := by
      have h3 := Real.pow_div_factorial_le_exp (Y / 2) (by positivity) 3
      norm_num [Nat.factorial] at h3
      rw [show -Y / 2 = -(Y / 2) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      nlinarith
    exact (tsum_tail_mollifier_le (χ := χ) (X₀ := X₀) (by linarith) (by linarith)).trans hexp
  set I_shift : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) *
        Complex.Gamma (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) *
        χ.LFunction ((((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ) *
        χ.moebiusMollifier X₀ ((((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * I) + ρ)
  have hint : ‖I_shift‖ ≤ 1 / 4 := by
    set u : ℝ := 1 / 2 - ρ.re
    have hρ_le1 : ρ.re ≤ 1 := by
      by_contra hlt; push Not at hlt
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hlt.le hLρ
    have hu_lo : (-1 / 2 : ℝ) ≤ u := by dsimp [u]; linarith
    have hu_hi : u ≤ -1 / 4 := by dsimp [u]; linarith
    set g : ℝ → ℂ := fun t ↦
      (Y : ℂ) ^ ((u : ℂ) + (t : ℂ) * I) * Complex.Gamma ((u : ℂ) + (t : ℂ) * I) *
        χ.LFunction (((u : ℂ) + (t : ℂ) * I) + ρ) *
        χ.moebiusMollifier X₀ (((u : ℂ) + (t : ℂ) * I) + ρ)
    have hdom : ∀ t : ℝ, ‖g t‖ ≤
        Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) *
          Real.exp (-(1 / 2 : ℝ) * |t|) := fun t ↦ by
      set w : ℂ := (u : ℂ) + (t : ℂ) * I
      have hw_re : w.re = u := by simp [w]
      have hw_im : w.im = t := by simp [w]
      have hYw : ‖(Y : ℂ) ^ w‖ ≤ Y ^ (-1 / 4 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hw_re]
        exact Real.rpow_le_rpow_of_exponent_le hY_ge1 hu_hi
      have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w; rw [hw_re, abs_of_neg (by linarith)] at this; linarith
      have hGw : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|t|) := by
        simpa [hw_im] using hΓ w (by linarith) (by linarith) hnorm_w
      have hs_re : (w + ρ).re = 1 / 2 := by simp [w, u]
      have hLw : ‖χ.LFunction (w + ρ)‖ ≤ 2 * (Q : ℝ) * (H + 2) * (1 + |t|) := by
        have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (s := w + ρ)
          (by rw [hs_re]; norm_num)
        have hnorm : ‖w + ρ‖ ≤ (H + 2) * (1 + |t|) := by
          have := Complex.norm_le_abs_re_add_abs_im (w + ρ)
          rw [hs_re, abs_of_pos (by norm_num)] at this
          have him : |(w + ρ).im| ≤ |t| + |ρ.im| := by simpa [w] using abs_add_le t ρ.im
          nlinarith [abs_nonneg t]
        have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
        calc ‖χ.LFunction (w + ρ)‖ ≤ (q : ℝ) * ‖w + ρ‖ / (w + ρ).re := h1
          _ = 2 * (q : ℝ) * ‖w + ρ‖ := by rw [hs_re]; ring
          _ ≤ 2 * (Q : ℝ) * ((H + 2) * (1 + |t|)) := by gcongr
          _ = 2 * (Q : ℝ) * (H + 2) * (1 + |t|) := by ring
      have hMw := norm_moebiusMollifier_le_two_sqrt χ (X₀ := X₀) (by rw [hs_re])
      calc ‖g t‖ = ‖(Y : ℂ) ^ w‖ * ‖Complex.Gamma w‖ * ‖χ.LFunction (w + ρ)‖ *
              ‖χ.moebiusMollifier X₀ (w + ρ)‖ := by simp [g, w]
        _ ≤ Y ^ (-1 / 4 : ℝ) * (CΓ * Real.exp (-|t|)) *
              (2 * (Q : ℝ) * (H + 2) * (1 + |t|)) * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
        _ = Y ^ (-1 / 4 : ℝ) * (4 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) *
              ((1 + |t|) * Real.exp (-|t|)) := by ring
        _ ≤ Y ^ (-1 / 4 : ℝ) * (4 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) *
              (2 * Real.exp (-|t| / 2)) :=
            mul_le_mul_of_nonneg_left one_add_mul_exp_neg_le (by positivity)
        _ = Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) *
              Real.exp (-(1 / 2 : ℝ) * |t|) := by ring_nf
    have hK_int : Integrable (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * |t|)) volume :=
      integrable_exp_neg_abs_mul (by norm_num)
    have hK_eq : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * |t|) = 4 := by
      rw [integral_comp_abs (f := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t))]
      have h1 := integral_exp_neg_mul_rpow (p := 1) (b := 1 / 2) zero_lt_one (by norm_num)
      simp only [Real.rpow_one, div_one, neg_mul] at h1
      rw [show (1 / 2 : ℝ) ^ (-1 : ℝ) * Real.Gamma (1 + 1) = 2 by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num] at h1
      rw [show (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * x)) = 2 by
        simpa [neg_mul] using h1]
      norm_num
    have hint_le : ‖∫ t : ℝ, g t‖ ≤
        Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) * 4 := by
      calc ‖∫ t : ℝ, g t‖ ≤ ∫ t : ℝ, ‖g t‖ := norm_integral_le_integral_norm g
        _ ≤ ∫ t : ℝ, Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) *
              Real.exp (-(1 / 2 : ℝ) * |t|) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hK_int.const_mul _) (Eventually.of_forall hdom)
        _ = Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) * 4 := by
            rw [integral_const_mul, hK_eq]
    have hinv_le : (2 * π)⁻¹ ≤ 1 / 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    set P : ℝ := max 1 (4 * C_int) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H
    have hpos : 0 < P := by
      have : (0 : ℝ) < Q := by have := NeZero.pos q; exact_mod_cast (show 0 < Q by omega)
      have : (0 : ℝ) < Real.sqrt (X₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hX₀)
      have : (0 : ℝ) < max 1 (4 * C_int) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      dsimp [P]; positivity
    dsimp only [I_shift]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * π)⁻¹ * ‖∫ t : ℝ, g t‖
        ≤ (1 / 3) * (Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (H + 2)) * 4) := by
          gcongr
      _ ≤ (1 / 3) * (Y ^ (-1 / 4 : ℝ) * (8 * CΓ * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * (3 * H)) * 4) := by
          have : H + 2 ≤ 3 * H := by linarith
          gcongr
      _ = (C_int / 4) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H * (Y ^ (1 / 4 : ℝ))⁻¹ := by
          rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hY_pos.le]
          dsimp [C_int]; ring
      _ ≤ ((1 / 4) * P) * (Y ^ (1 / 4 : ℝ))⁻¹ := by
          have hC4 : C_int / 4 ≤ (1 / 4) * max 1 (4 * C_int) := by
            have := le_max_right (1 : ℝ) (4 * C_int); linarith
          have hmul : (C_int / 4) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H ≤ (1 / 4) * P := by
            dsimp [P]
            calc (C_int / 4) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H
                ≤ ((1 / 4) * max 1 (4 * C_int)) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H := by gcongr
              _ = (1 / 4) * (max 1 (4 * C_int) * (Q : ℝ) * Real.sqrt (X₀ : ℝ) * H) := by ring
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
      _ ≤ ((1 / 4) * P) * P⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hpos hY_cond) (by positivity)
      _ = 1 / 4 := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  have hF1_eq : F 1 = I_shift - (∑' n : {x : ℕ // x ∉ Finset.range (⌊Y ^ 2⌋₊ + 1)}, F n.val) -
      (∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊, F n) := by
    rw [hfin_eq] at hsplit; exact eq_sub_of_add_eq (eq_sub_of_add_eq hsplit)
  have htri : ‖F 1‖ ≤ ‖I_shift‖ + ‖∑' n : {x : ℕ // x ∉ Finset.range (⌊Y ^ 2⌋₊ + 1)}, F n.val‖ +
      ‖∑ n ∈ Finset.Ioc X₀ ⌊Y ^ 2⌋₊, F n‖ := by
    rw [hF1_eq]
    calc ‖_ - _ - _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_sub_le _ _
  linarith

end DirichletCharacter
