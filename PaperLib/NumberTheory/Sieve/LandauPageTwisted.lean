module

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import PaperLib.NumberTheory.Sieve.LandauPageZeros
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion

/-!
# Twisted Chebyshev Asymptotics in the Landau–Page Range

This module establishes uniform exponential-saving asymptotics up to `q ≤ exp (c₁ √(log x))`
(the Landau–Page range) for twisted Chebyshev sums `Chebyshev.psiTwist`, explicitly isolating the
secondary term `-x ^ β / β` arising from a possible simple real zero
`β ∈ [1 - c₀ / (log q + 2), 1)`.

## Main declarations

- `MeasureTheory.PolynomialSiegelWalfisz.psiTwist_exp_bound_with_rate`: twisted Chebyshev
  asymptotic up to `q ≤ exp (c₁ √(log x))` parameterized by an ambient Prime Number Theorem
  exponential decay rate `c_pnt`.
- `MeasureTheory.PolynomialSiegelWalfisz.exists_psiTwist_exp_bound_landauPage`: unconditional
  twisted Chebyshev asymptotic up to `q ≤ exp (c₁ √(log x))`.

## References

* JinHua Fei, *Hardy-Littlewood Conjecture and Exceptional real Zero*, arXiv:1407.7289 (2014)
  (source licensed under CC BY 4.0).
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Topology
open scoped ComplexConjugate LSeries.notation

namespace MeasureTheory.PolynomialSiegelWalfisz

private lemma psiTwist_strip_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {C_p C_r K_abs c₁ x y u α β : ℝ} {R : ℂ}
    (hC_p_pos : 0 < C_p) (hC_r_pos : 0 < C_r) (hK_abs_pos : 0 < K_abs) (hc₁_pos : 0 < c₁)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T →
      (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hrect_one : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T β : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T → β ≤ 1 →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0) →
        (χ.LFunction (β : ℂ) = 0 → meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ)) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T → r / 4 ≤ ‖z - (β : ℂ)‖ →
          ‖logDeriv χ.LFunction z‖ ≤ C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r)
    (hK_abs : ∀ t : ℝ, 3 ≤ t →
      Real.log t ^ (3 : ℝ) * Real.exp (-(2 * c₁) * Real.sqrt (Real.log t)) ≤ K_abs)
    (hx3 : 3 ≤ x) (hy_eq : y = (⌊x⌋₊ : ℝ) + 1 / 2) (hy3 : 3 ≤ y) (hy_le_2x : y ≤ 2 * x)
    (hu_eq : u = Real.log y) (hu4 : 4 ≤ u)
    (hα_pos : 0 < α) (hα_20 : α ≤ 1 / 20) (h4c1_α : 4 * c₁ ≤ α)
    (hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u)
    (hT2 : 2 ≤ Real.exp (α * Real.sqrt u))
    (hlog_qT : Real.log ((q : ℝ) * (Real.exp (α * Real.sqrt u) + 4)) ≤ 3 * Real.sqrt u)
    (hβ_left : 1 - (3 / 4) * (α / Real.sqrt u) < β) (hβ_le1 : β ≤ 1)
    (hG_ex : ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Set.uIcc (1 - α / Real.sqrt u) (1 + 1 / u) ×ℂ
        Set.uIcc (-Real.exp (α * Real.sqrt u)) (Real.exp (α * Real.sqrt u))) ∧
      ∀ s ∈ Set.uIcc (1 - α / Real.sqrt u) (1 + 1 / u) ×ℂ
          Set.uIcc (-Real.exp (α * Real.sqrt u)) (Real.exp (α * Real.sqrt u)),
        s ≠ (β : ℂ) → G s = (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s) - R * (s - (β : ℂ))⁻¹)
    (hzf_strip : ∀ w : ℂ, 1 - 3 * (α / Real.sqrt u) ≤ w.re →
      |w.im| ≤ Real.exp (α * Real.sqrt u) + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0)
    (hmult : χ.LFunction (β : ℂ) = 0 → meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ)) :
    ‖Chebyshev.psiTwist χ x - R‖ ≤
      2 * (C_p + 20 * (C_r * (4 + 2 / α) / α)) * K_abs * x *
        Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
  let N : ℕ := ⌊x⌋₊
  have hN : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  let r : ℝ := α / Real.sqrt u
  let T : ℝ := Real.exp (α * Real.sqrt u)
  let c : ℝ := 1 + 1 / u
  have hr_pos : 0 < r := by positivity
  have hsqrt_u2 : 2 ≤ Real.sqrt u := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hu4
  have hr20 : r ≤ 1 / 20 := (div_le_self hα_pos.le (by linarith)).trans hα_20
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗Λ) n‖ ≤ Λ n := fun n ↦ by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one n)
  have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r / 4 ≤ ‖z - (β : ℂ)‖ →
      ‖-logDeriv χ.LFunction z‖ ≤ (C_r * (4 + 2 / α) / α) * u ^ 2 := by
    intro z hz1 hz2 hz3 hz4
    have hc_le2 : c ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      dsimp only [c]; linarith
    rw [norm_neg]
    have h1 := hrect_one q χ hχ r T β hr_pos hr20 (by linarith) hβ_le1 hzf_strip hmult
      z hz1 (by linarith) hz3 hz4
    have hlog_sub : Real.log ((q : ℝ) * (T + 4) / r) =
        Real.log ((q : ℝ) * (T + 4)) + Real.log (Real.sqrt u / α) := by
      rw [show (q : ℝ) * (T + 4) / r = ((q : ℝ) * (T + 4)) * (Real.sqrt u / α) by
        dsimp only [r]; rw [div_div_eq_mul_div]; ring, Real.log_mul (by positivity) (by positivity)]
    have hsqrt_le_u : Real.sqrt u ≤ u := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hlog_r : Real.log (Real.sqrt u / α) ≤ u / α :=
      ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)).trans
        (div_le_div_of_nonneg_right hsqrt_le_u hα_pos.le)
    have hnum_le : Real.log ((q : ℝ) * (T + 4) / r) + 1 ≤ (4 + 2 / α) * u := by
      have hα1 : 1 ≤ 1 / α := (one_le_div hα_pos).mpr (by linarith)
      have h1_le_uα : 1 ≤ u / α := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ u * (1 / α) := mul_le_mul (by linarith) hα1 zero_le_one (by positivity)
          _ = u / α := by ring
      have h2a : u / α + 1 ≤ (2 / α) * u := by
        have : u / α + u / α = (2 / α) * u := by ring
        linarith
      dsimp only [T] at hlog_sub hlog_qT; linarith
    calc ‖logDeriv χ.LFunction z‖ ≤ C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r := h1
      _ ≤ C_r * ((4 + 2 / α) * u) / (α / Real.sqrt u) := by gcongr
      _ = C_r * (4 + 2 / α) / α * (u * Real.sqrt u) := by rw [div_div_eq_mul_div]; ring
      _ ≤ C_r * (4 + 2 / α) / α * (u * u) := by gcongr
      _ = (C_r * (4 + 2 / α) / α) * u ^ 2 := by ring
  obtain ⟨G, hG, hHG⟩ := hG_ex
  have hmain := perron_rect_shift_error_real hC_p_pos hperron hN hy_eq hu_eq
    (rfl : r = _) (rfl : T = _) (rfl : c = _) hα_pos hα_20 (by positivity) hu4 hT2 hβ_left hβ_le1
    hf_bd (F := fun s ↦ -logDeriv χ.LFunction s) (R := R)
    (fun t ↦ by
      have hre : 1 < ((c : ℂ) + t * I).re := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
      rw [χ.logDeriv_LFunction_eq_neg_LSeries hre, neg_neg])
    hG hHG hF_bd
  have hsum_eq : ∑ n ∈ Icc 1 N, (↗χ * ↗Λ) n = Chebyshev.psiTwist χ x := by
    rw [Chebyshev.psiTwist_def, show Icc 1 N = Ioc 0 N by ext n; simp [mem_Icc, mem_Ioc]; omega]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm]
  rw [hsum_eq] at hmain
  have habs : u ^ 3 * Real.exp (-(2 * c₁) * Real.sqrt u) ≤ K_abs := by
    simpa [← hu_eq, Real.rpow_natCast] using hK_abs y hy3
  have hexp_split : Real.exp (-α * Real.sqrt u) ≤
      Real.exp (-(2 * c₁) * Real.sqrt u) * Real.exp (-(2 * c₁) * Real.sqrt u) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hle : (4 * c₁) * Real.sqrt u ≤ α * Real.sqrt u :=
      mul_le_mul_of_nonneg_right h4c1_α (Real.sqrt_nonneg u)
    linarith
  have hexp_x : Real.exp (-(2 * c₁) * Real.sqrt u) ≤ Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c₁ * Real.sqrt (Real.log x) ≤ c₁ * (2 * Real.sqrt u) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₁_pos.le
    linarith
  have hM_nn : 0 ≤ C_p + 20 * (C_r * (4 + 2 / α) / α) := by positivity
  calc ‖Chebyshev.psiTwist χ x - R‖
      ≤ (C_p + 20 * (C_r * (4 + 2 / α) / α)) * y * u ^ 3 * Real.exp (-α * Real.sqrt u) := hmain
    _ ≤ (C_p + 20 * (C_r * (4 + 2 / α) / α)) * y * u ^ 3 *
          (Real.exp (-(2 * c₁) * Real.sqrt u) * Real.exp (-(2 * c₁) * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = (C_p + 20 * (C_r * (4 + 2 / α) / α)) * y * (u ^ 3 * Real.exp (-(2 * c₁) * Real.sqrt u)) *
          Real.exp (-(2 * c₁) * Real.sqrt u) := by ring
    _ ≤ (C_p + 20 * (C_r * (4 + 2 / α) / α)) * (2 * x) * K_abs *
          Real.exp (-c₁ * Real.sqrt (Real.log x)) := by gcongr
    _ = 2 * (C_p + 20 * (C_r * (4 + 2 / α) / α)) * K_abs * x *
          Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring

private lemma psiTwist_strip_zeroFree {c_vp α c₀ : ℝ}
    (hc_vp_pos : 0 < c_vp) (hc₀_pos : 0 < c₀) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hα_vp : 12 * α ≤ c_vp) (hα_c₀ : 9 * α ≤ c₀)
    (hc_vp : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 - c_vp / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2) ≤ s.re →
        (¬ χ.IsQuadratic ∨ s.im ≠ 0) → χ.LFunction s ≠ 0)
    (hLP : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
          (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
            χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
          (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
            ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ'.LFunction (β' : ℂ) = 0 → χ' = χ))
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {u β sgn : ℝ} (hu4 : 4 ≤ u) (hlogq_le : Real.log q ≤ Real.sqrt u)
    (hcase : (sgn = 0 ∧ β = 1 ∧
        ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 → χ.LFunction (β' : ℂ) ≠ 0) ∨
      (sgn = 1 ∧ 1 - c₀ / (Real.log q + 2) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0))
    (w : ℂ) (hw_re : 1 - 3 * (α / Real.sqrt u) ≤ w.re)
    (hw_im : |w.im| ≤ Real.exp (α * Real.sqrt u) + 1) (hwβ : w ≠ (β : ℂ)) :
    χ.LFunction w ≠ 0 := by
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlogq_nn : 0 ≤ Real.log q := Real.log_nonneg h1q
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith only [hu4])
  have hsqrt_u2 : 2 ≤ Real.sqrt u := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hu4
  by_cases hcond : ¬ χ.IsQuadratic ∨ w.im ≠ 0
  · refine hc_vp q χ hχ w ?_ hcond
    have hlog_w : Real.log ((q : ℝ) * (|w.im| + 3)) + 2 ≤ 4 * Real.sqrt u := by
      have h5 : (5 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_gt_d9]
      have hexp1 : (1 : ℝ) ≤ Real.exp (α * Real.sqrt u) :=
        Real.one_le_exp (mul_nonneg hα_pos.le hsqrt_pos.le)
      have hle_exp : |w.im| + 3 ≤ Real.exp (α * Real.sqrt u + 2) := by
        rw [Real.exp_add]
        nlinarith only [hw_im, h5, hexp1]
      have h1 : Real.log (|w.im| + 3) ≤ α * Real.sqrt u + 2 :=
        (Real.log_le_log (by positivity) hle_exp).trans_eq (Real.log_exp _)
      rw [Real.log_mul hq_pos.ne' (by positivity)]
      have hαu : α * Real.sqrt u ≤ Real.sqrt u :=
        mul_le_of_le_one_left hsqrt_pos.le hα_le1
      linarith only [h1, hsqrt_u2, hlogq_le, hαu]
    have h1w : 1 ≤ (q : ℝ) * (|w.im| + 3) :=
      one_le_mul_of_one_le_of_one_le h1q (by linarith [abs_nonneg w.im])
    have hlog_pos : 0 < Real.log ((q : ℝ) * (|w.im| + 3)) + 2 :=
      by linarith [Real.log_nonneg h1w]
    have hstep : 3 * (α / Real.sqrt u) ≤ c_vp / (4 * Real.sqrt u) := by
      rw [mul_div_assoc', div_le_div_iff₀ hsqrt_pos (mul_pos (by norm_num) hsqrt_pos)]
      calc 3 * α * (4 * Real.sqrt u) = (12 * α) * Real.sqrt u := by ring
        _ ≤ c_vp * Real.sqrt u := mul_le_mul_of_nonneg_right hα_vp hsqrt_pos.le
    linarith [hstep.trans (div_le_div_of_nonneg_left hc_vp_pos.le hlog_pos hlog_w)]
  · push Not at hcond
    obtain ⟨_, him0⟩ := hcond
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
    by_cases hw1 : 1 ≤ w.re
    · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hw1
    · push Not at hw1
      have hlg_le : Real.log q + 2 ≤ 2 * Real.sqrt u := by linarith only [hlogq_le, hsqrt_u2]
      have hstep : 3 * (α / Real.sqrt u) ≤ c₀ / (2 * Real.sqrt u) := by
        rw [mul_div_assoc', div_le_div_iff₀ hsqrt_pos (mul_pos zero_lt_two hsqrt_pos)]
        calc 3 * α * (2 * Real.sqrt u) = (6 * α) * Real.sqrt u := by ring
          _ ≤ c₀ * Real.sqrt u :=
              mul_le_mul_of_nonneg_right (by linarith only [hα_pos, hα_c₀]) hsqrt_pos.le
      have hstep2 : 3 * (α / Real.sqrt u) ≤ c₀ / (Real.log q + 2) := hstep.trans
        (div_le_div_of_nonneg_left hc₀_pos.le (add_pos_of_nonneg_of_pos hlogq_nn zero_lt_two)
          hlg_le)
      have hw_lo : 1 - c₀ / (Real.log q + 2) ≤ w.re := by linarith only [hw_re, hstep2]
      rw [hw_eq]
      rcases hcase with ⟨_, _, hnozero⟩ | ⟨_, hβ_lo, hβ_lt, hLβ⟩
      · exact hnozero w.re hw_lo hw1
      · obtain ⟨_, _, huniq_β, _⟩ := hLP q χ hχ β hβ_lo hβ_lt hLβ
        exact fun hLw0 ↦ hwβ (by rw [hw_eq]; congr 1; exact huniq_β w.re hw_lo hw1 hLw0)

private lemma psiTwist_exp_bound_far_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {C_p C_r K_abs c₁ c₀ α α' M_coef₂ C_bound x y u β sgn : ℝ}
    (hC_p_pos : 0 < C_p) (hC_r_pos : 0 < C_r) (hK_abs_pos : 0 < K_abs) (hc₁_pos : 0 < c₁)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T →
      (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hrect_one : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T β : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T → β ≤ 1 →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0) →
        (χ.LFunction (β : ℂ) = 0 → meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ)) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T → r / 4 ≤ ‖z - (β : ℂ)‖ →
          ‖logDeriv χ.LFunction z‖ ≤ C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r)
    (hK_abs : ∀ t : ℝ, 3 ≤ t →
      Real.log t ^ (3 : ℝ) * Real.exp (-(2 * c₁) * Real.sqrt (Real.log t)) ≤ K_abs)
    (hx3 : 3 ≤ x) (hy_eq : y = (⌊x⌋₊ : ℝ) + 1 / 2) (hy3 : 3 ≤ y)
    (hy_le_2x : y ≤ 2 * x) (hx_le_2y : x ≤ 2 * y) (hu_eq : u = Real.log y) (hu4 : 4 ≤ u)
    (hα_pos : 0 < α) (hα'_eq : α' = α / 5) (hα'_pos : 0 < α') (hα'_20 : α' ≤ 1 / 20)
    (hc₁_α : c₁ ≤ α / 20) (hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u)
    (hT2' : 2 ≤ Real.exp (α' * Real.sqrt u))
    (hlog_qT : Real.log ((q : ℝ) * (Real.exp (α * Real.sqrt u) + 4)) ≤ 3 * Real.sqrt u)
    (hM₂_eq : M_coef₂ = C_r * (4 + 2 / α') / α')
    (hcb : 2 * (C_p + 20 * M_coef₂) * K_abs + 6 ≤ C_bound)
    (hβ34 : 3 / 4 ≤ β) (hβ_le1 : β ≤ 1)
    (hcase : (sgn = 0 ∧ β = 1 ∧
        ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 → χ.LFunction (β' : ℂ) ≠ 0) ∨
      (sgn = 1 ∧ 1 - c₀ / (Real.log q + 2) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0))
    (hzf_strip : ∀ w : ℂ, 1 - 3 * (α / Real.sqrt u) ≤ w.re →
      |w.im| ≤ Real.exp (α * Real.sqrt u) + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0)
    (hβ_left : β ≤ 1 - (3 / 4) * (α / Real.sqrt u)) :
    ‖Chebyshev.psiTwist χ x + ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖ ≤
      C_bound * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
  have hy_pos : 0 < y := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hsqrt_u2 : 2 ≤ Real.sqrt u := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hu4
  have hsqrt_u1 : 1 ≤ Real.sqrt u := by linarith only [hsqrt_u2]
  have hsgn1 : sgn = 1 ∧ 1 - c₀ / (Real.log q + 2) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0 := by
    rcases hcase with ⟨_, rfl, _⟩ | h
    · exfalso; linarith [div_pos hα_pos (by positivity : 0 < Real.sqrt u)]
    · exact h
  obtain ⟨rfl, _, _, _⟩ := hsgn1
  have hle_T : Real.exp (α' * Real.sqrt u) ≤ Real.exp (α * Real.sqrt u) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by rw [hα'_eq]; linarith only [hα_pos]) (Real.sqrt_nonneg u))
  have hzf' : ∀ w : ℂ, 1 - 3 * (α' / Real.sqrt u) ≤ w.re →
      |w.im| ≤ Real.exp (α' * Real.sqrt u) + 1 → χ.LFunction w ≠ 0 := by
    intro w hw_re hw_im
    have hr_pos : 0 < α / Real.sqrt u := by positivity
    have h5 : α' / Real.sqrt u = (α / Real.sqrt u) / 5 := by rw [hα'_eq]; ring
    refine hzf_strip w (by linarith only [hw_re, hr_pos, h5])
      (by linarith only [hw_im, hle_T]) fun h ↦ ?_
    have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre
    linarith only [hre, hw_re, hβ_left, hr_pos, h5]
  have hlog_qT' : Real.log ((q : ℝ) * (Real.exp (α' * Real.sqrt u) + 4)) ≤ 3 * Real.sqrt u := by
    have hmul : (q : ℝ) * (Real.exp (α' * Real.sqrt u) + 4) ≤
        (q : ℝ) * (Real.exp (α * Real.sqrt u) + 4) := by gcongr
    exact (Real.log_le_log (by positivity) hmul).trans hlog_qT
  have hG_ex : ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Set.uIcc (1 - α' / Real.sqrt u) (1 + 1 / u) ×ℂ
        Set.uIcc (-Real.exp (α' * Real.sqrt u)) (Real.exp (α' * Real.sqrt u))) ∧
      ∀ s ∈ Set.uIcc (1 - α' / Real.sqrt u) (1 + 1 / u) ×ℂ
          Set.uIcc (-Real.exp (α' * Real.sqrt u)) (Real.exp (α' * Real.sqrt u)),
        s ≠ (1 : ℂ) →
          G s = (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s) - (0 : ℂ) * (s - (1 : ℂ))⁻¹ :=
    ⟨_, psiTwist_zeroFree_rect_diff hχ hy_pos
      (by have : 0 < 1 / u := by positivity
          have : 0 < α' / Real.sqrt u := by positivity
          linarith)
      (by linarith [div_le_self hα'_pos.le hsqrt_u1, hα'_20]) (by positivity)
      (fun z hz1 _ hz3 ↦ hzf' z
        (by linarith [div_pos hα'_pos (by positivity : 0 < Real.sqrt u)]) (by linarith)),
      fun _ _ _ ↦ by simp⟩
  have hmain := psiTwist_strip_bound hχ hC_p_pos hC_r_pos hK_abs_pos hc₁_pos hperron hrect_one
    hK_abs hx3 hy_eq hy3 hy_le_2x hu_eq hu4 hα'_pos hα'_20 (by rw [hα'_eq]; linarith)
    hsqrt_rel hT2' hlog_qT' (by linarith [div_pos hα'_pos (by positivity : 0 < Real.sqrt u)])
    le_rfl hG_ex (fun w hw1 hw2 _ ↦ hzf' w hw1 hw2)
    (fun h1 ↦ absurd h1 (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp)))
  rw [sub_zero] at hmain
  have hxβ_bd : ‖((1 : ℝ) : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)‖ ≤
      6 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    rw [Complex.ofReal_one, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (by linarith only [hβ34])]
    have hxp1 : x ^ β ≤ (2 * y) ^ β := Real.rpow_le_rpow (by linarith) hx_le_2y (by linarith)
    have hxp2 : (2 * y) ^ β ≤ 2 * y ^ β := by
      rw [Real.mul_rpow zero_le_two hy_pos.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le one_le_two hβ_le1).trans_eq (Real.rpow_one 2))
        (Real.rpow_nonneg hy_pos.le _)
    have hyp : y ^ β ≤ y ^ (1 - (3 / 4) * (α / Real.sqrt u)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_left
    have hyr :
        y ^ (1 - (3 / 4) * (α / Real.sqrt u)) = y * Real.exp (-(3 * α / 4) * Real.sqrt u) := by
      rw [Real.rpow_sub hy_pos, Real.rpow_one, div_eq_mul_inv,
        ← Real.rpow_neg hy_pos.le, Real.rpow_def_of_pos hy_pos, ← hu_eq]
      congr 2
      rw [show u * -((3 / 4) * (α / Real.sqrt u)) = -(3 * α / 4) * (u / Real.sqrt u) by ring,
        Real.div_sqrt]
    have hexp_r :
        Real.exp (-(3 * α / 4) * Real.sqrt u) ≤ Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hsqrt_rel])
    have hxβ_le' : x ^ β ≤ 4 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      have hnn := Real.exp_pos (-c₁ * Real.sqrt (Real.log x))
      calc x ^ β ≤ 2 * (y * Real.exp (-(3 * α / 4) * Real.sqrt u)) := by linarith
        _ ≤ 2 * ((2 * x) * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by gcongr
        _ = 4 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring
    rw [div_le_iff₀ (by linarith only [hβ34])]
    calc x ^ β ≤ 4 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := hxβ_le'
      _ = (16 / 3) * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) * (3 / 4) := by ring
      _ ≤ 6 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) * β := by gcongr; norm_num
  have htri := (norm_add_le (Chebyshev.psiTwist χ x)
    (((1 : ℝ) : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))).trans (add_le_add hmain hxβ_bd)
  rw [← hM₂_eq] at htri
  calc ‖Chebyshev.psiTwist χ x + ((1 : ℝ) : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)‖
      ≤ 2 * (C_p + 20 * M_coef₂) * K_abs * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) +
          6 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := htri
    _ = (2 * (C_p + 20 * M_coef₂) * K_abs + 6) * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
        ring
    _ ≤ C_bound * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
    _ = C_bound * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring

private lemma psiTwist_exp_bound_near_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {C_p C_r K_abs c₁ c₀ α M_coef₁ C_bound x y u β sgn : ℝ}
    (hC_p_pos : 0 < C_p) (hC_r_pos : 0 < C_r) (hK_abs_pos : 0 < K_abs) (hc₁_pos : 0 < c₁)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ), 3 ≤ N → 2 ≤ T →
      (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hrect_one : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T β : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T → β ≤ 1 →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0) →
        (χ.LFunction (β : ℂ) = 0 → meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ)) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T → r / 4 ≤ ‖z - (β : ℂ)‖ →
          ‖logDeriv χ.LFunction z‖ ≤ C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r)
    (hK_abs : ∀ t : ℝ, 3 ≤ t →
      Real.log t ^ (3 : ℝ) * Real.exp (-(2 * c₁) * Real.sqrt (Real.log t)) ≤ K_abs)
    (hLP : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
          (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
            χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
          (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
            ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ'.LFunction (β' : ℂ) = 0 → χ' = χ))
    (hx3 : 3 ≤ x) (hy_eq : y = (⌊x⌋₊ : ℝ) + 1 / 2) (hy3 : 3 ≤ y)
    (hy_le_2x : y ≤ 2 * x) (hu_eq : u = Real.log y) (hu4 : 4 ≤ u)
    (hα_pos : 0 < α) (hα_20 : α ≤ 1 / 20) (hc₁_α : c₁ ≤ α / 20)
    (hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u)
    (hT2 : 2 ≤ Real.exp (α * Real.sqrt u))
    (hlog_qT : Real.log ((q : ℝ) * (Real.exp (α * Real.sqrt u) + 4)) ≤ 3 * Real.sqrt u)
    (hM₁_eq : M_coef₁ = C_r * (4 + 2 / α) / α)
    (hcb : 2 * (C_p + 20 * M_coef₁) * K_abs + 1 ≤ C_bound)
    (hβ34 : 3 / 4 ≤ β) (hβ_le1 : β ≤ 1)
    (hcase : (sgn = 0 ∧ β = 1 ∧
        ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 → χ.LFunction (β' : ℂ) ≠ 0) ∨
      (sgn = 1 ∧ 1 - c₀ / (Real.log q + 2) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0))
    (hzf_strip : ∀ w : ℂ, 1 - 3 * (α / Real.sqrt u) ≤ w.re →
      |w.im| ≤ Real.exp (α * Real.sqrt u) + 1 → w ≠ (β : ℂ) → χ.LFunction w ≠ 0)
    (hβ_left : 1 - (3 / 4) * (α / Real.sqrt u) < β) :
    ‖Chebyshev.psiTwist χ x + ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖ ≤
      C_bound * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
  have hy_pos : 0 < y := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hsqrt_u2 : 2 ≤ Real.sqrt u := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt hu4
  have hsqrt_u1 : 1 ≤ Real.sqrt u := by linarith only [hsqrt_u2]
  let R : ℂ := if sgn = 0 then 0 else -((y : ℂ) ^ (β : ℂ) / (β : ℂ))
  have hG_ex : ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Set.uIcc (1 - α / Real.sqrt u) (1 + 1 / u) ×ℂ
        Set.uIcc (-Real.exp (α * Real.sqrt u)) (Real.exp (α * Real.sqrt u))) ∧
      ∀ s ∈ Set.uIcc (1 - α / Real.sqrt u) (1 + 1 / u) ×ℂ
          Set.uIcc (-Real.exp (α * Real.sqrt u)) (Real.exp (α * Real.sqrt u)),
        s ≠ (β : ℂ) →
          G s = (-logDeriv χ.LFunction s) * ((y : ℂ) ^ s / s) - R * (s - (β : ℂ))⁻¹ := by
    rcases hcase with ⟨rfl, rfl, hnozero⟩ | ⟨rfl, hβ_lo, hβ_lt, hLβ⟩
    · simp only [↓reduceIte, R]
      exact ⟨_, psiTwist_zeroFree_rect_diff hχ hy_pos
        (by linarith [div_pos zero_lt_one (by linarith : 0 < u),
          div_le_self hα_pos.le hsqrt_u1, hα_20])
        (by linarith [div_le_self hα_pos.le hsqrt_u1, hα_20]) (by positivity)
        (fun z hz1 _ hz3 ↦ by
          by_cases hz : z = (1 : ℂ)
          · rw [hz]; exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp)
          · exact hzf_strip z (by linarith [div_pos hα_pos (by positivity : 0 < Real.sqrt u)])
              (by linarith) hz),
        fun _ _ _ ↦ by simp⟩
    · obtain ⟨_, hord, _, _⟩ := hLP q χ hχ β hβ_lo hβ_lt hLβ
      simp only [one_ne_zero, ↓reduceIte, R]
      exact differentiableOn_landauPage_residue hχ hy_pos (by linarith)
        (by linarith [div_pos zero_lt_one (by linarith : 0 < u),
          div_le_self hα_pos.le hsqrt_u1, hα_20])
        (by linarith [div_le_self hα_pos.le hsqrt_u1, hα_20]) hLβ hord
        (fun s hs hsβ ↦ by
          rw [Complex.mem_reProdIm, Set.uIcc_of_le (by
            linarith [div_pos zero_lt_one (by linarith : 0 < u),
              div_le_self hα_pos.le hsqrt_u1, hα_20]),
            Set.uIcc_of_le (by linarith)] at hs
          exact hzf_strip s
            (by linarith [hs.1.1, div_pos hα_pos (by positivity : 0 < Real.sqrt u)])
            ((abs_le.mpr hs.2).trans (by linarith)) hsβ)
  have hmult : χ.LFunction (β : ℂ) = 0 → meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) := by
    intro h0
    rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hβ_lo, hβ_lt, hLβ⟩
    · exact absurd h0 (χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp))
    · exact (hLP q χ hχ β hβ_lo hβ_lt hLβ).2.1
  have hmain := psiTwist_strip_bound hχ hC_p_pos hC_r_pos hK_abs_pos hc₁_pos hperron hrect_one
    hK_abs hx3 hy_eq hy3 hy_le_2x hu_eq hu4 hα_pos hα_20 (by linarith) hsqrt_rel hT2 hlog_qT
    hβ_left hβ_le1 hG_ex hzf_strip hmult
  have hdiff_R : ‖(Chebyshev.psiTwist χ x + (sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)) -
      (Chebyshev.psiTwist χ x - R)‖ ≤ x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, _, hβ_lt, _⟩
    · have hzero : (Chebyshev.psiTwist χ x + ((0 : ℝ) : ℂ) * ((x ^ (1 : ℝ) : ℝ) : ℂ) /
          ((1 : ℝ) : ℂ)) - (Chebyshev.psiTwist χ x - R) = 0 := by
        simp only [↓reduceIte, Complex.ofReal_zero, zero_mul, zero_div, add_zero, sub_zero,
          sub_self, R]
      rw [hzero, norm_zero]
      positivity
    · simp only [one_ne_zero, ↓reduceIte, Complex.ofReal_one, one_mul, R]
      rw [show (Chebyshev.psiTwist χ x + ((x ^ β : ℝ) : ℂ) / (β : ℂ)) -
          (Chebyshev.psiTwist χ x - -((y : ℂ) ^ (β : ℂ) / (β : ℂ))) =
          ((x ^ β : ℝ) : ℂ) / (β : ℂ) - ((y ^ β : ℝ) : ℂ) / (β : ℂ) by
        rw [Complex.ofReal_cpow hy_pos.le β]; ring]
      rw [← sub_div, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (by linarith only [hβ34] : 0 < β)]
      have hmvt : |x ^ β - y ^ β| ≤ 1 / 2 := by
        have hderiv : ∀ t : ℝ, 1 ≤ t → HasDerivAt (fun s : ℝ ↦ s ^ β) (β * t ^ (β - 1)) t :=
          fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith))
        have hderiv_bd : ∀ t : ℝ, 1 ≤ t → |β * t ^ (β - 1)| ≤ 1 := fun t ht ↦ by
          rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))]
          nlinarith [Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith : β - 1 ≤ 0)]
        have habs_xy : |x - y| ≤ 1 / 2 := by
          have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
          have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          rw [hy_eq, abs_le]; constructor <;> linarith
        rcases eq_or_ne x y with rfl | hxy_ne
        · norm_num
        · rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
          · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ β)
              (fun s ↦ β * s ^ (β - 1)) hlt
              (fun s hs ↦ (hderiv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
              (fun s hs ↦ hderiv s (by linarith [hs.1]))
            rw [eq_div_iff (sub_ne_zero.mpr hxy_ne.symm)] at hslope
            rw [abs_sub_comm, ← hslope, abs_mul, abs_sub_comm]
            calc |β * c ^ (β - 1)| * |x - y|
                ≤ 1 * (1 / 2) := mul_le_mul (hderiv_bd c (by linarith [hc.1])) habs_xy
                  (abs_nonneg _) zero_le_one
              _ = 1 / 2 := one_mul _
          · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ β)
              (fun s ↦ β * s ^ (β - 1)) hgt
              (fun s hs ↦ (hderiv s (by linarith [hs.1])).continuousAt.continuousWithinAt)
              (fun s hs ↦ hderiv s (by linarith [hs.1]))
            rw [eq_div_iff (sub_ne_zero.mpr hxy_ne)] at hslope
            rw [← hslope, abs_mul]
            calc |β * c ^ (β - 1)| * |x - y|
                ≤ 1 * (1 / 2) := mul_le_mul (hderiv_bd c (by linarith [hc.1])) habs_xy
                  (abs_nonneg _) zero_le_one
              _ = 1 / 2 := one_mul _
      have h1_le_exp : (1 : ℝ) ≤ x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
        have hsq : Real.sqrt (Real.log x) ≤ Real.log x := by
          have : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith only [hlogx1])
          rwa [Real.sqrt_sq hlogx_pos.le] at this
        have hx_ge : Real.exp (c₁ * Real.sqrt (Real.log x)) ≤ x :=
          (Real.exp_le_exp.mpr (by
            nlinarith only [hsq, hc₁_pos, hc₁_α, hα_20, Real.sqrt_nonneg (Real.log x)])).trans_eq
            (Real.exp_log (by linarith))
        calc (1 : ℝ) = Real.exp (c₁ * Real.sqrt (Real.log x)) *
              Real.exp (-c₁ * Real.sqrt (Real.log x)) := by rw [← Real.exp_add]; simp
          _ ≤ x * Real.exp (-c₁ * Real.sqrt (Real.log x)) :=
              mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos _).le
      have hdiv1 : |x ^ β - y ^ β| / β ≤ 1 := by
        rw [div_le_one (by linarith only [hβ34])]; linarith only [hmvt, hβ34]
      linarith only [hdiv1, h1_le_exp]
  have htri := (norm_add_le (Chebyshev.psiTwist χ x - R)
    ((Chebyshev.psiTwist χ x + (sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)) -
      (Chebyshev.psiTwist χ x - R))).trans (add_le_add hmain hdiff_R)
  rw [add_sub_cancel, ← hM₁_eq] at htri
  calc ‖Chebyshev.psiTwist χ x + ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖
      ≤ 2 * (C_p + 20 * M_coef₁) * K_abs * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) +
          x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := htri
    _ = (2 * (C_p + 20 * M_coef₁) * K_abs + 1) * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
        ring
    _ ≤ C_bound * (x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_right hcb (by positivity)
    _ = C_bound * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by ring

/-- Twisted Chebyshev asymptotic up to `q ≤ exp (c₁ √(log x))` parameterized by an ambient
Prime Number Theorem exponential decay rate `c_pnt > 0`, ensuring `c₁ ≤ c_pnt` and
`c₁ ≤ 1 / 4`. -/
theorem psiTwist_exp_bound_with_rate {c_pnt : ℝ}
    (hc_pnt_pos : 0 < c_pnt) :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ c₁ ≤ c_pnt ∧ c₁ ≤ 1 / 4 ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ (β sgn x : ℝ),
          ((sgn = 0 ∧ β = 1 ∧
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 → χ.LFunction (β' : ℂ) ≠ 0) ∨
           (sgn = 1 ∧ 1 - c₀ / (Real.log q + 2) ≤ β ∧ β < 1 ∧ χ.LFunction (β : ℂ) = 0)) →
          2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          ‖Chebyshev.psiTwist χ x + ((sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ))‖ ≤
            C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨c₀, hc₀_pos, hc₀_40, hLP⟩ := exists_landauPage_real_zero_uniqueness
  obtain ⟨c_vp, hc_vp_pos, hc_vp⟩ := exists_LFunction_zeroFree_region
  obtain ⟨C_p, hC_p_pos, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r_pos, hrect_one⟩ := logDeriv_LFunction_bound_of_at_most_one_real_zero
  let α : ℝ := min (c₀ / 9) (min (c_vp / 20) (1 / 20))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hα_20 : α ≤ 1 / 20 := (min_le_right _ _).trans (min_le_right _ _)
  have hα_vp : 12 * α ≤ c_vp := by
    have : α ≤ c_vp / 20 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hα_c₀ : 9 * α ≤ c₀ := by have : α ≤ c₀ / 9 := min_le_left _ _; linarith
  let α' : ℝ := α / 5
  have hα'_pos : 0 < α' := by positivity
  have hα'_20 : α' ≤ 1 / 20 := by dsimp only [α']; linarith
  let c₁ : ℝ := min (α / 20) (min c_pnt (1 / 4))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (lt_min hc_pnt_pos (by norm_num))
  have hc₁_α : c₁ ≤ α / 20 := min_le_left _ _
  have hc₁_pnt : c₁ ≤ c_pnt := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁_4 : c₁ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ := rpow_log_mul_exp_neg_sqrt_le (2 * c₁) 3 (by positivity)
  let M_coef₁ : ℝ := C_r * (4 + 2 / α) / α
  let M_coef₂ : ℝ := C_r * (4 + 2 / α') / α'
  let C_big : ℝ := 2 * (C_p + 20 * max M_coef₁ M_coef₂) * K_abs + 6
  let u₀ : ℝ := max 8 (2 * ((Real.log 2 / α') ^ 2 + 1))
  let C_small : ℝ := (u₀ + 4 / 3) * Real.exp (c₁ * Real.sqrt u₀)
  refine ⟨c₀, c₁, max C_big C_small, hc₀_pos, hc₀_40, hc₁_pos, hc₁_pnt, hc₁_4,
    lt_max_of_lt_left (by positivity), hLP, fun q _ χ hχ β sgn x hcase hx2 hq_le ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hβ34 : (3 / 4 : ℝ) ≤ β := by
    rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hβ_lo, _, _⟩
    · norm_num
    · have : c₀ / (Real.log q + 2) ≤ 1 / 80 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.log_nonneg (by exact_mod_cast NeZero.pos q : (1 : ℝ) ≤ q)]
      linarith
  have hβ_le1 : β ≤ 1 := by rcases hcase with ⟨_, rfl, _⟩ | ⟨_, _, hlt, _⟩ <;> linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hsmall : Real.log x ≤ u₀
  · have hexp_ge : 1 ≤ Real.exp (c₁ * Real.sqrt u₀) * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hsmall])
    have hpsi_le : ‖Chebyshev.psiTwist χ x‖ ≤ x * Real.log x := by
      rw [Chebyshev.psiTwist_def]
      calc ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ n‖
          ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, ‖(vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt n := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one n)
        _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, Real.log x := Finset.sum_le_sum fun n hn ↦ by
            have hn_pos : 0 < n := (mem_Ioc.mp hn).1
            have hnx : (n : ℝ) ≤ x :=
              (Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
            exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hn_pos) hnx)
        _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hlogx_pos.le
    have hsgn_abs : |sgn| ≤ 1 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    have hxβ_le : ‖(sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)‖ ≤ (4 / 3) * x := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Real.norm_of_nonneg (by linarith only [hβ34])]
      have hxp : x ^ β ≤ x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_le1
      rw [div_le_iff₀ (by linarith only [hβ34])]
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) β]
    have htri := (norm_add_le _ _).trans (add_le_add hpsi_le hxβ_le)
    calc ‖Chebyshev.psiTwist χ x + (sgn : ℂ) * ((x ^ β : ℝ) : ℂ) / (β : ℂ)‖
        ≤ (u₀ + 4 / 3) * x := by nlinarith
      _ ≤ ((u₀ + 4 / 3) * x) *
            (Real.exp (c₁ * Real.sqrt u₀) * Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = C_small * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _
  · push Not at hsmall
    have hlogx_gt4 : 4 < Real.log x :=
      (by norm_num : (4 : ℝ) < 8).trans ((le_max_left _ _).trans_lt hsmall)
    have hx3 : 3 ≤ x := by
      have : Real.exp 4 < x := (Real.exp_lt_exp.mpr hlogx_gt4).trans_eq (Real.exp_log (by linarith))
      linarith [Real.add_one_le_exp (4 : ℝ)]
    set y : ℝ := (⌊x⌋₊ : ℝ) + 1 / 2
    have hy3 : (3 : ℝ) ≤ y := by
      have : (3 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
      dsimp only [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hy_le_2x : y ≤ 2 * x := by
      have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith); dsimp only [y]; linarith
    have hx_le_2y : x ≤ 2 * y := by
      have : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x; dsimp only [y]; linarith
    set u : ℝ := Real.log y
    have hlogx_le_2u : Real.log x ≤ 2 * u := by
      have h1 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) hx_le_2y
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h1
      linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ y)]
    have hu4 : 4 ≤ u := by have : (8 : ℝ) ≤ u₀ := le_max_left _ _; linarith
    have hsqrt_rel : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
      have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
    have hT2' : 2 ≤ Real.exp (α' * Real.sqrt u) := by
      have hu_T : (Real.log 2 / α') ^ 2 ≤ u := by
        have : 2 * ((Real.log 2 / α') ^ 2 + 1) ≤ u₀ := le_max_right _ _; linarith
      have hsq : Real.log 2 / α' ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (div_nonneg (Real.log_nonneg one_le_two) hα'_pos.le)]
        exact Real.sqrt_le_sqrt hu_T
      exact (Real.exp_log zero_lt_two).symm.trans_le
        (Real.exp_le_exp.mpr (by rwa [div_le_iff₀ hα'_pos, mul_comm] at hsq))
    have hT2 : 2 ≤ Real.exp (α * Real.sqrt u) :=
      hT2'.trans (Real.exp_le_exp.mpr (by dsimp only [α']; nlinarith [Real.sqrt_nonneg u]))
    have hlogq_le : Real.log q ≤ Real.sqrt u := by
      have h1 : Real.log q ≤ c₁ * Real.sqrt (Real.log x) := by
        have := Real.log_le_log hq_pos hq_le; rwa [Real.log_exp] at this
      have hsqrt_rel2 : Real.sqrt (Real.log x) ≤ 2 * Real.sqrt u := by linarith
      have hc21 : 2 * c₁ ≤ 1 := by dsimp only [c₁]; linarith
      calc Real.log q ≤ c₁ * Real.sqrt (Real.log x) := h1
        _ ≤ c₁ * (2 * Real.sqrt u) := mul_le_mul_of_nonneg_left hsqrt_rel2 hc₁_pos.le
        _ = (2 * c₁) * Real.sqrt u := by ring
        _ ≤ 1 * Real.sqrt u := mul_le_mul_of_nonneg_right hc21 (Real.sqrt_nonneg u)
        _ = Real.sqrt u := one_mul _
    have hlog_qT : Real.log ((q : ℝ) * (Real.exp (α * Real.sqrt u) + 4)) ≤ 3 * Real.sqrt u := by
      have h1 : Real.log (Real.exp (α * Real.sqrt u) + 4) ≤
          Real.log (3 * Real.exp (α * Real.sqrt u)) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h1
      have hlog3 : Real.log 3 ≤ 2 := by
        have : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
      have hsqrt_u2 : 2 ≤ Real.sqrt u := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [h4]; exact Real.sqrt_le_sqrt hu4
      have ha_sq : α * Real.sqrt u ≤ Real.sqrt u :=
        mul_le_of_le_one_left (Real.sqrt_nonneg u) (by linarith only [hα_20])
      rw [Real.log_mul hq_pos.ne' (by positivity)]
      linarith only [h1, hlog3, hsqrt_u2, hlogq_le, ha_sq]
    have hzf_strip := psiTwist_strip_zeroFree hc_vp_pos hc₀_pos hα_pos (by linarith only [hα_20])
      hα_vp hα_c₀ hc_vp hLP hχ hu4 hlogq_le hcase
    by_cases hβ_left : β ≤ 1 - (3 / 4) * (α / Real.sqrt u)
    · have hcb : 2 * (C_p + 20 * M_coef₂) * K_abs + 6 ≤ max C_big C_small := by
        have hM2 : M_coef₂ ≤ max M_coef₁ M_coef₂ := le_max_right _ _
        have h1 : 2 * (C_p + 20 * M_coef₂) * K_abs + 6 ≤ C_big := by
          dsimp only [C_big]; gcongr
        exact h1.trans (le_max_left _ _)
      exact psiTwist_exp_bound_far_zero hχ hC_p_pos hC_r_pos hK_abs_pos hc₁_pos hperron hrect_one
        hK_abs hx3 rfl hy3 hy_le_2x hx_le_2y rfl hu4 hα_pos rfl hα'_pos hα'_20 hc₁_α hsqrt_rel
        hT2' hlog_qT rfl hcb hβ34 hβ_le1 hcase hzf_strip hβ_left
    · push Not at hβ_left
      have hcb : 2 * (C_p + 20 * M_coef₁) * K_abs + 1 ≤ max C_big C_small := by
        have hM1 : M_coef₁ ≤ max M_coef₁ M_coef₂ := le_max_left _ _
        have h1 : 2 * (C_p + 20 * M_coef₁) * K_abs + 1 ≤ C_big := by
          dsimp only [C_big]; gcongr; norm_num
        exact h1.trans (le_max_left _ _)
      exact psiTwist_exp_bound_near_zero hχ hC_p_pos hC_r_pos hK_abs_pos hc₁_pos hperron hrect_one
        hK_abs hLP hx3 rfl hy3 hy_le_2x rfl hu4 hα_pos hα_20 hc₁_α hsqrt_rel hT2 hlog_qT rfl hcb
        hβ34 hβ_le1 hcase hzf_strip hβ_left

/-- **Twisted Chebyshev asymptotic up to `q ≤ exp (c₁ √(log x))` (Landau–Page range).**
There exist absolute constants `c₀, c₁, C > 0` with `c₀ ≤ 1 / 40` such that:
1. at most one nonprincipal character `χ` modulo `q` has a real zero
   `β ∈ [1 - c₀ / (log q + 2), 1)`, and any such `χ` is quadratic and `β` is simple and unique;
2. if `χ ≠ 1` has no real zero in `[1 - c₀ / (log q + 2), 1)`, then
   `‖Chebyshev.psiTwist χ x‖ ≤ C x exp(-c₁ √(log x))` whenever `2 ≤ x` and `q ≤ exp(c₁ √(log x))`;
3. if `χ ≠ 1` has a real zero `β ∈ [1 - c₀ / (log q + 2), 1)`, then
   `‖Chebyshev.psiTwist χ x + x ^ β / β‖ ≤ C x exp(-c₁ √(log x))` whenever `2 ≤ x` and
   `q ≤ exp(c₁ √(log x))`. -/
theorem exists_psiTwist_exp_bound_landauPage :
    ∃ c₀ c₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < c₁ ∧ 0 < C ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          χ.IsQuadratic ∧ meromorphicOrderAt χ.LFunction (β : ℂ) = (1 : ℤ) ∧
            (∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
              χ.LFunction (β' : ℂ) = 0 → β' = β) ∧
            (∀ (χ' : DirichletCharacter ℂ q), χ' ≠ 1 →
              ∀ β' : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β' → β' < 1 →
                χ'.LFunction (β' : ℂ) = 0 → χ' = χ)) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          (∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) ≠ 0) →
          ‖Chebyshev.psiTwist χ x‖ ≤ C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) ∧
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ β : ℝ, 1 - c₀ / (Real.log q + 2) ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          ∀ (x : ℝ), 2 ≤ x → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
            ‖Chebyshev.psiTwist χ x + ((x ^ β : ℝ) : ℂ) / (β : ℂ)‖ ≤
              C * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) := by
  obtain ⟨_, _, _, hc_pnt, _⟩ := exists_pnt_psi_exp_error
  obtain ⟨c₀, c₁, C, hc₀, hc₀_40, hc₁, _, _, hC, hLP, hunif⟩ :=
    psiTwist_exp_bound_with_rate hc_pnt
  refine ⟨c₀, c₁, C, hc₀, hc₀_40, hc₁, hC, hLP,
    fun q _ χ hχ x hx2 hq hno ↦ by simpa using hunif q χ hχ 1 0 x (Or.inl ⟨rfl, rfl, hno⟩) hx2 hq,
    fun q _ χ hχ β hβ_lo hβ_lt hLβ x hx2 hq ↦ by
      simpa using hunif q χ hχ β 1 x (Or.inr ⟨rfl, hβ_lo, hβ_lt, hLβ⟩) hx2 hq⟩

end MeasureTheory.PolynomialSiegelWalfisz
