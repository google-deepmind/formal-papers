module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniqueness of Real-Analytic Functions Along Exponential Curves and Quadratic Sums

Uniqueness theorems for real-analytic functions vanishing along incommensurable exponential curves
and symmetric quadratic sums, proved under standard Lean axioms.

## Main declarations

* `AnalyticOnNhd.irrational_linear_comb_injective`: injectivity of `(m, n) ↦ q * m + n` on
  `ℕ × ℕ` for irrational `q`.
* `AnalyticOnNhd.finset_sum_exp_eq_zero_imp`: linear independence of distinct real exponentials.
* `AnalyticOnNhd.exp_series_eq_zero_imp_coeff_eq_zero`: uniqueness of coefficients for globally
  convergent bivariate exponential series with irrational frequency ratio.
* `AnalyticOnNhd.eq_zero_of_exp_pair_eq_zero`: vanishing of entire real-analytic `f : ℝ × ℝ → ℝ`
  along `u ↦ (exp (q * u), exp u)` for positive irrational `q`.
* `AnalyticOnNhd.eq_zero_of_exp_quad_eq_zero`: four-variable extension for
  `(s, t) ↦ ((exp (q * s), exp (q * t)), (exp s, exp t))`.
* `AnalyticOnNhd.eq_zero_of_quadratic_sum_eq_zero`: vanishing of entire real-analytic functions
  `f₁, f₂, f₃ : ℝ → ℝ` with `f₁ 0 = 0`, `f₃ 0 = 0`, and
  `f₁ (u₁ ^ 2) + f₂ ((u₁ ^ 2 + u₂ ^ 2) ^ 2) + f₃ (u₂ ^ 2) = 0`.

## References

* Renato Vizuete, Julien M. Hendrickx, *Path-Based Conditions for the Identifiability of
  Non-additive Nonlinear Networks with Full Measurements*, arXiv:2510.20537 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Real Set Topology

namespace AnalyticOnNhd

/-- Injectivity of `(m, n) ↦ q * m + n` on `ℕ × ℕ` when `q : ℝ` is irrational. -/
theorem irrational_linear_comb_injective {q : ℝ} (hq : Irrational q) :
    Function.Injective (fun p : ℕ × ℕ ↦ q * (p.1 : ℝ) + (p.2 : ℝ)) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ heq
  dsimp only at heq
  by_cases hm : m₁ = m₂
  · subst hm; exact Prod.ext rfl (Nat.cast_injective (add_left_cancel heq))
  · have hne : ((m₁ : ℝ) - (m₂ : ℝ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hm)
    have hq_eq : q = (((n₂ : ℤ) - (n₁ : ℤ) : ℚ) / ((m₁ : ℤ) - (m₂ : ℤ) : ℚ) : ℚ) := by
      push_cast; rw [eq_div_iff hne]; linarith
    exact False.elim (hq ⟨((n₂ : ℤ) - (n₁ : ℤ) : ℚ) / ((m₁ : ℤ) - (m₂ : ℤ) : ℚ), hq_eq.symm⟩)

private lemma tendsto_finset_sum_zero {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ)
    (ht : ∀ i ∈ t, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ t, f i x) atTop (𝓝 0) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (ht a (mem_insert_self a s)).add (ih fun i hi ↦ ht i (mem_insert_of_mem hi))

/-- If a finite linear combination of real exponentials `∑ i ∈ s, c i * exp (lam i * t)` vanishes
for all `t : ℝ` and `lam` is injective on `s`, then all coefficients `c i` vanish. -/
theorem finset_sum_exp_eq_zero_imp {ι : Type*} (s : Finset ι) (c lam : ι → ℝ)
    (hinj : Set.InjOn lam (s : Set ι))
    (hsum : ∀ t : ℝ, ∑ i ∈ s, c i * Real.exp (lam i * t) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · intro i hi; simp at hi
    · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image lam hne
      have hci₀ : c i₀ = 0 := by
        have hlim : Tendsto (fun t : ℝ ↦ ∑ i ∈ s, c i * Real.exp ((lam i - lam i₀) * t))
            atTop (𝓝 (c i₀)) := by
          rw [show (fun t : ℝ ↦ ∑ i ∈ s, c i * Real.exp ((lam i - lam i₀) * t)) =
              fun t ↦ c i₀ + ∑ i ∈ s.erase i₀, c i * Real.exp ((lam i - lam i₀) * t) from
            funext fun t ↦ by rw [← Finset.add_sum_erase s _ hi₀]; simp]
          have hzero : Tendsto (fun t : ℝ ↦ ∑ i ∈ s.erase i₀,
              c i * Real.exp ((lam i - lam i₀) * t)) atTop (𝓝 0) := by
            refine tendsto_finset_sum_zero (s.erase i₀) _ fun i hi ↦ ?_
            have his := Finset.mem_of_mem_erase hi
            have hlt := lt_of_le_of_ne (hmax i his)
              (fun h ↦ Finset.ne_of_mem_erase hi (hinj his hi₀ h))
            simpa using (Real.tendsto_exp_atBot.comp
              (Tendsto.const_mul_atTop_of_neg (sub_lt_zero.mpr hlt) tendsto_id)).const_mul (c i)
          simpa using tendsto_const_nhds.add hzero
        have hident : (fun t : ℝ ↦ ∑ i ∈ s, c i * Real.exp ((lam i - lam i₀) * t)) =
            fun _ ↦ 0 := funext fun t ↦ by
          have h2 : ∑ i ∈ s, c i * Real.exp ((lam i - lam i₀) * t) =
              Real.exp (-(lam i₀ * t)) * ∑ i ∈ s, c i * Real.exp (lam i * t) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
          rw [h2, hsum t, mul_zero]
        exact tendsto_nhds_unique (hident ▸ hlim) tendsto_const_nhds
      intro i hi
      by_cases hii₀ : i = i₀
      · exact hii₀ ▸ hci₀
      · have hsum' : ∀ t : ℝ, ∑ j ∈ s.erase i₀, c j * Real.exp (lam j * t) = 0 := fun t ↦ by
          have h1 := hsum t
          rwa [← Finset.add_sum_erase s _ hi₀, hci₀, zero_mul, zero_add] at h1
        exact ih (s.erase i₀).card (hn ▸ Finset.card_erase_lt_of_mem hi₀) (s.erase i₀)
          (hinj.mono (Finset.erase_subset _ _)) hsum' rfl i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)

private lemma exp_series_imag_axis_zero {q : ℝ} (a : ℕ × ℕ → ℝ)
    (hsum_abs : ∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ ↦ |a p| * r ^ (p.1 + p.2))
    (hzero : ∀ t : ℝ, ∑' p : ℕ × ℕ, a p * Real.exp ((q * p.1 + p.2) * t) = 0) :
    ∀ θ : ℝ, ∑' p : ℕ × ℕ,
      (a p : ℂ) * Complex.exp ((((q * p.1 + p.2) * θ : ℝ) : ℂ) * Complex.I) = 0 := by
  let lam : ℕ × ℕ → ℝ := fun p ↦ q * p.1 + p.2
  let G : ℂ → ℂ := fun z ↦ ∑' p : ℕ × ℕ, (a p : ℂ) * Complex.exp ((lam p : ℂ) * z)
  have hG_diff : Differentiable ℂ G := fun z₀ ↦ by
    let R : ℝ := ‖z₀‖ + 1; let C : ℝ := (|q| + 1) * (R + 1); let r : ℝ := Real.exp C
    have hg : ∀ (p : ℕ × ℕ) (y : ℂ), y ∈ Metric.ball 0 R →
        HasDerivAt (fun z : ℂ ↦ (a p : ℂ) * Complex.exp ((lam p : ℂ) * z))
          ((a p : ℂ) * ((lam p : ℂ) * Complex.exp ((lam p : ℂ) * y))) y := fun p y _ ↦ by
      have h2 := ((Complex.hasDerivAt_exp _).comp y
        (by simpa using (hasDerivAt_id y).const_mul (lam p : ℂ))).const_mul (a p : ℂ)
      rwa [mul_comm (Complex.exp _) (lam p : ℂ)] at h2
    have hg' : ∀ (p : ℕ × ℕ) (y : ℂ), y ∈ Metric.ball 0 R →
        ‖(a p : ℂ) * ((lam p : ℂ) * Complex.exp ((lam p : ℂ) * y))‖ ≤
          |a p| * r ^ (p.1 + p.2) := fun ⟨m, n⟩ y hy ↦ by
      have hy_norm : ‖y‖ ≤ R := le_of_lt (by simpa using hy)
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hq0 : 0 ≤ |q| := abs_nonneg q
      have hlam : |lam (m, n)| ≤ (|q| + 1) * (m + n : ℝ) := by
        calc |q * (m : ℝ) + (n : ℝ)| ≤ |q * (m : ℝ)| + |(n : ℝ)| := abs_add_le _ _
          _ = |q| * (m : ℝ) + (n : ℝ) := by rw [abs_mul, abs_of_nonneg hm, abs_of_nonneg hn]
          _ ≤ (|q| + 1) * ((m : ℝ) + (n : ℝ)) := by nlinarith
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hre : ((lam (m, n) : ℂ) * y).re ≤ |lam (m, n)| * R := (Complex.re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hy_norm (abs_nonneg _))
      have h1 : |lam (m, n)| * Real.exp (((lam (m, n) : ℂ) * y).re) ≤ r ^ (m + n) := calc
        |lam (m, n)| * Real.exp (((lam (m, n) : ℂ) * y).re)
            ≤ Real.exp |lam (m, n)| * Real.exp (|lam (m, n)| * R) :=
              mul_le_mul (le_trans (by linarith) (Real.add_one_le_exp _))
                (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (|lam (m, n)| * (R + 1)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (C * (m + n : ℝ)) := Real.exp_le_exp.mpr
            (by have := mul_le_mul_of_nonneg_right hlam (by positivity : 0 ≤ R + 1)
                dsimp [C]; linarith)
        _ = r ^ (m + n) := by dsimp [r]; rw [← exp_natCast_mul]; push_cast; ring_nf
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    exact (hasDerivAt_tsum_of_isPreconnected (hsum_abs r (Real.exp_pos C)) Metric.isOpen_ball
      (Convex.isPreconnected (convex_ball 0 R)) hg hg'
      (Metric.mem_ball_self (by positivity : 0 < R))
      (Summable.of_norm_bounded (by simpa using hsum_abs 1 zero_lt_one)
        fun p ↦ by simp [Real.norm_eq_abs]) (by simp [R])).differentiableAt
  have hG_zero : EqOn G 0 Set.univ := by
    refine (hG_diff.differentiableOn.analyticOnNhd isOpen_univ
      ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0) ?_
    rw [Filter.Frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    rintro ⟨ε, hε, hball⟩
    have hx_pos : 0 < ε / 2 := by positivity
    have hGx : G ((ε / 2 : ℝ) : ℂ) = 0 := by
      have hterm : (fun p : ℕ × ℕ ↦ (a p : ℂ) * Complex.exp ((lam p : ℂ) * ((ε / 2 : ℝ) : ℂ))) =
          fun p ↦ ((a p * Real.exp (lam p * (ε / 2)) : ℝ) : ℂ) := funext fun p ↦ by
        rw [Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_exp]
      dsimp [G]; rw [hterm, ← Complex.ofReal_tsum, hzero (ε / 2), Complex.ofReal_zero]
    exact hball (Metric.mem_ball.mpr (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
      exact half_lt_self hε)) (Complex.ofReal_ne_zero.mpr hx_pos.ne') hGx
  intro θ
  have h := hG_zero (Set.mem_univ ((θ : ℂ) * Complex.I))
  dsimp [G, Pi.zero_apply] at h
  convert h using 2; ext p; dsimp [lam]; congr 2; push_cast; ring

/-- If a globally convergent bivariate exponential series
`∑' p : ℕ × ℕ, a p * exp ((q * p.1 + p.2) * t)` vanishes for all `t : ℝ` and `q : ℝ` is
irrational, then every coefficient `a p` is zero. -/
theorem exp_series_eq_zero_imp_coeff_eq_zero {q : ℝ} (hq : Irrational q)
    (a : ℕ × ℕ → ℝ)
    (hsum_abs : ∀ r : ℝ, 0 < r → Summable fun p : ℕ × ℕ ↦ |a p| * r ^ (p.1 + p.2))
    (hzero : ∀ t : ℝ, ∑' p : ℕ × ℕ, a p * Real.exp ((q * p.1 + p.2) * t) = 0) :
    ∀ p : ℕ × ℕ, a p = 0 := by
  let lam : ℕ × ℕ → ℝ := fun p ↦ q * p.1 + p.2
  have hinj : Function.Injective lam := irrational_linear_comb_injective hq
  have hG_imag := exp_series_imag_axis_zero a hsum_abs hzero
  intro p₀
  have hsum_one : Summable (fun p : ℕ × ℕ ↦ |a p|) := by simpa using hsum_abs 1 zero_lt_one
  let F : (ℕ × ℕ) → ℝ → ℂ := fun p θ ↦
    (a p : ℂ) * Complex.exp ((((lam p - lam p₀) * θ : ℝ) : ℂ) * Complex.I)
  have hF_sum_eq : ∀ θ : ℝ, ∑' p : ℕ × ℕ, F p θ = 0 := fun θ ↦ by
    have hrew : (fun p : ℕ × ℕ ↦ F p θ) =
        fun p ↦ Complex.exp ((-((lam p₀ * θ : ℝ) : ℂ)) * Complex.I) *
          ((a p : ℂ) * Complex.exp (((lam p * θ : ℝ) : ℂ) * Complex.I)) := funext fun p ↦ by
      dsimp [F]; rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrew, tsum_mul_left, hG_imag θ, mul_zero]
  have hT_bound : ∀ (T : ℝ), 0 < T →
      |a p₀| ≤ ∑' p : ℕ × ℕ,
        if p = p₀ then 0 else min (|a p|) (2 * |a p| / (|lam p - lam p₀| * T)) := fun T hT ↦ by
    let μT : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 T)
    have hnorm_int : ∀ p : ℕ × ℕ, ∫ θ, ‖F p θ‖ ∂μT = |a p| * T := fun p ↦ by
      simp_rw [show ∀ θ, ‖F p θ‖ = |a p| from fun θ ↦ by
        dsimp [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]]
      rw [MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
        MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_comm]
    have hF_sum_int : Summable (fun p : ℕ × ℕ ↦ ∫ θ, ‖F p θ‖ ∂μT) := by
      simp_rw [hnorm_int]; exact hsum_one.mul_right T
    have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun p ↦ (by dsimp [F]; fun_prop : Continuous (F p)).integrableOn_Ioc) hF_sum_int
    simp_rw [hF_sum_eq, MeasureTheory.integral_zero] at hint_tsum
    have hint_p₀ : ∫ θ, F p₀ θ ∂μT = (a p₀ : ℂ) * (T : ℂ) := by
      rw [← intervalIntegral.integral_of_le hT.le]
      simp_rw [show ∀ θ : ℝ, F p₀ θ = (a p₀ : ℂ) from fun θ ↦ by simp [F]]
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_comm]
    let g : ℕ × ℕ → ℂ := fun p ↦ if p = p₀ then 0 else ∫ θ, F p θ ∂μT
    have hg_abs_sum : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
        by_cases hp : p = p₀
        · simp only [g, hp, ↓reduceIte, norm_zero, hnorm_int]; positivity
        · simp only [g, hp, ↓reduceIte]; exact MeasureTheory.norm_integral_le_integral_norm _)
        hF_sum_int
    have haT_norm : |a p₀| * T ≤ ∑' p : ℕ × ℕ, ‖g p‖ := by
      have hfun : (fun p : ℕ × ℕ ↦ ∫ θ, F p θ ∂μT) =
          fun p ↦ (if p = p₀ then (a p₀ : ℂ) * (T : ℂ) else 0) + g p :=
        funext fun p ↦ by by_cases hp : p = p₀ <;> simp [g, hp, hint_p₀]
      have h1 : Summable (fun p : ℕ × ℕ ↦ if p = p₀ then (a p₀ : ℂ) * (T : ℂ) else 0) :=
        summable_of_ne_finset_zero (s := {p₀}) fun p hp ↦ by simp_all
      rw [hfun, h1.tsum_add (Summable.of_norm hg_abs_sum), tsum_ite_eq] at hint_tsum
      calc |a p₀| * T = ‖(a p₀ : ℂ) * (T : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_pos hT]
        _ = ‖-(∑' p : ℕ × ℕ, g p)‖ := by rw [eq_neg_of_add_eq_zero_left hint_tsum]
        _ ≤ ∑' p : ℕ × ℕ, ‖g p‖ := (norm_neg _).trans_le (norm_tsum_le_tsum_norm hg_abs_sum)
    have hg_bound : ∀ p : ℕ × ℕ, ‖g p‖ / T ≤
        if p = p₀ then 0 else min (|a p|) (2 * |a p| / (|lam p - lam p₀| * T)) := fun p ↦ by
      by_cases hp : p = p₀
      · simp [g, hp]
      · simp only [g, hp, ↓reduceIte, le_min_iff]
        refine ⟨(div_le_iff₀ hT).mpr (by simpa [hnorm_int] using
          MeasureTheory.norm_integral_le_integral_norm (F p) (μ := μT)), ?_⟩
        let c : ℂ := ((lam p - lam p₀ : ℝ) : ℂ) * Complex.I
        have hc_ne : c ≠ 0 := mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hp (hinj h))) Complex.I_ne_zero
        have hint_val : ∫ θ, F p θ ∂μT =
            (a p : ℂ) * ((Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ))) / c) := by
          rw [← intervalIntegral.integral_of_le hT.le]
          simp_rw [show ∀ θ : ℝ, F p θ = (a p : ℂ) * Complex.exp (c * (θ : ℂ)) from fun θ ↦ by
            dsimp [F, c]; congr 2; push_cast; ring, intervalIntegral.integral_const_mul]
          rw [integral_exp_mul_complex hc_ne]
        have hc_norm : ‖c‖ = |lam p - lam p₀| := by
          dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        have h1 : ‖Complex.exp (c * (T : ℂ))‖ = 1 := by
          rw [show c * (T : ℂ) = (((lam p - lam p₀) * T : ℝ) : ℂ) * Complex.I from by
            dsimp [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hnum : ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ))‖ ≤ 2 :=
          (norm_sub_le _ _).trans_eq (by simp [h1]; norm_num)
        rw [hint_val, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hc_norm]
        calc |a p| * (‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ))‖ /
              |lam p - lam p₀|) / T
            ≤ |a p| * (2 / |lam p - lam p₀|) / T := by gcongr
          _ = 2 * |a p| / (|lam p - lam p₀| * T) := by ring
    have hrhs_sum : Summable (fun p : ℕ × ℕ ↦
        if p = p₀ then 0 else min (|a p|) (2 * |a p| / (|lam p - lam p₀| * T))) :=
      Summable.of_nonneg_of_le
        (fun p ↦ by split_ifs <;> [exact le_rfl; exact le_min (abs_nonneg _) (by positivity)])
        (fun p ↦ by split_ifs <;> [exact abs_nonneg _; exact min_le_left _ _]) hsum_one
    calc |a p₀| ≤ (∑' p : ℕ × ℕ, ‖g p‖) / T := (le_div_iff₀ hT).mpr haT_norm
      _ = ∑' p : ℕ × ℕ, (‖g p‖ / T) := (tsum_div_const).symm
      _ ≤ ∑' p : ℕ × ℕ,
            (if p = p₀ then 0 else min (|a p|) (2 * |a p| / (|lam p - lam p₀| * T))) :=
          (hg_abs_sum.div_const T).tsum_le_tsum hg_bound hrhs_sum
  by_contra hap₀
  have hpos : 0 < |a p₀| := abs_pos.mpr hap₀
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hsum_one.hasSum) (|a p₀| / 4) (by positivity)
  have htsum_fin : ∀ (S₀ : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
      (∑' p : ℕ × ℕ, if p ∈ S₀ then f p else 0) = ∑ p ∈ S₀, f p := fun S₀ f ↦
    (tsum_eq_sum (s := S₀) fun p hp ↦ by simp [hp]).trans
      (Finset.sum_congr rfl fun p hp ↦ by simp [hp])
  have h2_sum : Summable (fun p : ℕ × ℕ ↦ if p ∈ S then (0 : ℝ) else |a p|) :=
    Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity)
      (fun p ↦ by split_ifs <;> [positivity; exact le_rfl]) hsum_one
  have htail_lt : ∑' p : ℕ × ℕ, (if p ∈ S then (0 : ℝ) else |a p|) < |a p₀| / 2 := by
    have hdist := hS S le_rfl; rw [Real.dist_eq] at hdist
    have h1 : Summable (fun p : ℕ × ℕ ↦ if p ∈ S then |a p| else 0) :=
      summable_of_ne_finset_zero (s := S) fun p hp ↦ by simp [hp]
    have hsplit_S : ∑' p : ℕ × ℕ, |a p| =
        (∑ p ∈ S, |a p|) + ∑' p : ℕ × ℕ, (if p ∈ S then (0 : ℝ) else |a p|) := by
      conv_lhs => rw [show (fun p : ℕ × ℕ ↦ |a p|) =
        fun p ↦ (if p ∈ S then |a p| else 0) + (if p ∈ S then 0 else |a p|) from
        funext fun p ↦ by split_ifs <;> simp]
      rw [h1.tsum_add h2_sum, htsum_fin S]
    linarith [(abs_lt.mp hdist).1]
  let B : ℝ := ∑ p ∈ S.erase p₀, (2 * |a p| / |lam p - lam p₀|)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun p _ ↦ by positivity
  let T₀ : ℝ := max 1 (4 * (B + 1) / |a p₀|)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let termT : ℕ × ℕ → ℝ := fun p ↦
    if p = p₀ then 0 else min (|a p|) (2 * |a p| / (|lam p - lam p₀| * T₀))
  have htermT_le : ∀ p : ℕ × ℕ, termT p ≤ |a p| := fun p ↦ by
    dsimp [termT]; split_ifs <;> [exact abs_nonneg _; exact min_le_left _ _]
  have htermT_sum : Summable termT := Summable.of_nonneg_of_le
    (fun p ↦ by
      dsimp [termT]; split_ifs <;> [exact le_rfl; exact le_min (abs_nonneg _) (by positivity)])
    htermT_le hsum_one
  have h1_sum : Summable (fun p : ℕ × ℕ ↦ if p ∈ S then termT p else 0) :=
    summable_of_ne_finset_zero (s := S) fun p hp ↦ by simp [hp]
  have htsum_le : ∑' p : ℕ × ℕ, termT p ≤
      (∑ p ∈ S, termT p) + ∑' p : ℕ × ℕ, (if p ∈ S then (0 : ℝ) else |a p|) := by
    refine (htermT_sum.tsum_le_tsum (fun p ↦ ?_) (h1_sum.add h2_sum)).trans_eq ?_
    · by_cases hpS : p ∈ S <;> simp [hpS, htermT_le p]
    · rw [h1_sum.tsum_add h2_sum, htsum_fin S]
  have hfin_le : ∑ p ∈ S, termT p ≤ B / T₀ := by
    have herase : ∑ p ∈ S, termT p = ∑ p ∈ S.erase p₀, termT p := by
      by_cases hp₀S : p₀ ∈ S
      · rw [← Finset.add_sum_erase S _ hp₀S]; simp [termT]
      · rw [Finset.erase_eq_of_notMem hp₀S]
    rw [herase, Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [termT, Finset.ne_of_mem_erase hp, ↓reduceIte]
    exact (min_le_right _ _).trans_eq (by ring)
  have hBT₀ : B / T₀ < |a p₀| / 4 := by
    have hmul : 4 * (B + 1) ≤ T₀ * |a p₀| := (div_le_iff₀ hpos).mp (le_max_right _ _)
    rw [div_lt_div_iff₀ hT₀_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  linarith [hT_bound T₀ hT₀_pos]

private lemma multilinear_pair_diag_expansion :
    ∀ (k : ℕ) (Q : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ),
      ∃ c : Fin (k + 1) → ℝ,
        (∀ x y : ℝ, Q (fun _ ↦ (x, y)) =
          ∑ j : Fin (k + 1), c j * x ^ (j : ℕ) * y ^ (k - (j : ℕ))) ∧
        (∀ j : Fin (k + 1), |c j| ≤ (Nat.choose k j : ℝ) * ‖Q‖) := by
  intro k
  induction k with
  | zero =>
    intro Q
    refine ⟨fun _ ↦ Q 0, fun x y ↦ ?_, fun j ↦ ?_⟩
    · simp [Subsingleton.elim (fun _ : Fin 0 ↦ (x, y)) 0]
    · fin_cases j
      simpa only [Real.norm_eq_abs, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Subsingleton.elim (0 : Fin 0 → ℝ × ℝ) ![]] using Q.le_opNorm ![]
  | succ k ih =>
    intro Q
    let Q₁ := Q.curryLeft ((1 : ℝ), (0 : ℝ))
    let Q₂ := Q.curryLeft ((0 : ℝ), (1 : ℝ))
    obtain ⟨c₁, hc₁_eq, hc₁_norm⟩ := ih Q₁
    obtain ⟨c₂, hc₂_eq, hc₂_norm⟩ := ih Q₂
    have hQ₁_norm : ‖Q₁‖ ≤ ‖Q‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by simp [Prod.norm_def])
    have hQ₂_norm : ‖Q₂‖ ≤ ‖Q‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by simp [Prod.norm_def])
    let extC : (Fin (k + 1) → ℝ) → ℕ → ℝ := fun c' j ↦ if h : j < k + 1 then c' ⟨j, h⟩ else 0
    have hext_bound : ∀ (c' : Fin (k + 1) → ℝ) (Q' : ℝ × ℝ [×k]→L[ℝ] ℝ),
        (∀ j : Fin (k + 1), |c' j| ≤ (Nat.choose k j : ℝ) * ‖Q'‖) → ‖Q'‖ ≤ ‖Q‖ →
        ∀ j : ℕ, |extC c' j| ≤ (Nat.choose k j : ℝ) * ‖Q‖ := fun c' Q' hc' hQ' j ↦ by
      dsimp [extC]; split_ifs with hj
      · exact (hc' ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_left hQ' (Nat.cast_nonneg _))
      · rw [abs_zero]; positivity
    refine ⟨fun m ↦ (if m.val = 0 then 0 else extC c₁ (m.val - 1)) + extC c₂ m.val,
      fun x y ↦ ?_, fun m ↦ ?_⟩
    · have hdecomp : Q (fun _ ↦ (x, y)) =
          x * Q₁ (fun _ ↦ (x, y)) + y * Q₂ (fun _ ↦ (x, y)) := by
        have hcons : (fun _ : Fin (k + 1) ↦ (x, y)) =
            Fin.cons (x, y) (fun _ : Fin k ↦ (x, y)) := by
          funext i; induction i using Fin.cases with | zero => rfl | succ i => rfl
        have hcl : Q.curryLeft (x, y) = x • Q₁ + y • Q₂ := by
          rw [show (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
            map_add, map_smul, map_smul]
        rw [hcons, ← Q.curryLeft_apply, hcl]; simp [smul_eq_mul]
      rw [hdecomp, hc₁_eq x y, hc₂_eq x y, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
        ((if m = 0 then 0 else extC c₁ (m - 1)) + extC c₂ m) * x ^ m * y ^ (k + 1 - m)) (k + 2)]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hsum1 : ∑ m ∈ Finset.range (k + 2),
          (if m = 0 then 0 else extC c₁ (m - 1)) * x ^ m * y ^ (k + 1 - m) =
          x * ∑ j : Fin (k + 1), c₁ j * x ^ (j : ℕ) * y ^ (k - (j : ℕ)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
        rw [← Fin.sum_univ_eq_sum_range
          (fun j : ℕ ↦ extC c₁ j * x ^ (j + 1) * y ^ (k + 1 - (j + 1))) (k + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [extC, j.isLt, ↓reduceDIte]
        rw [show k + 1 - (j.val + 1) = k - j.val by omega]; ring
      have hsum2 : ∑ m ∈ Finset.range (k + 2), extC c₂ m * x ^ m * y ^ (k + 1 - m) =
          y * ∑ j : Fin (k + 1), c₂ j * x ^ (j : ℕ) * y ^ (k - (j : ℕ)) := by
        rw [Finset.sum_range_succ]
        simp only [extC, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
        rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ extC c₂ j * x ^ j * y ^ (k + 1 - j)) (k + 1),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [extC, j.isLt, ↓reduceDIte]
        rw [show k + 1 - j.val = (k - j.val) + 1 by omega, pow_succ]; ring
      rw [hsum1, hsum2]
    · rcases m with ⟨_ | j, hm⟩
      · simpa using hext_bound c₂ Q₂ hc₂_norm hQ₂_norm 0
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        calc |extC c₁ j + extC c₂ (j + 1)| ≤ |extC c₁ j| + |extC c₂ (j + 1)| := abs_add_le _ _
          _ ≤ (Nat.choose k j : ℝ) * ‖Q‖ + (Nat.choose k (j + 1) : ℝ) * ‖Q‖ :=
            add_le_add (hext_bound c₁ Q₁ hc₁_norm hQ₁_norm j)
              (hext_bound c₂ Q₂ hc₂_norm hQ₂_norm (j + 1))
          _ = (Nat.choose (k + 1) (j + 1) : ℝ) * ‖Q‖ := by
            rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]

private def sigmaFinEquivProd : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun x := (x.2.val, x.1 - x.2.val)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv x := by
    rcases x with ⟨k, ⟨j, hj⟩⟩
    ext
    · simp only; omega
    · simp only; rw [Fin.heq_ext_iff (by omega)]
  right_inv p := by rcases p with ⟨m, n⟩; ext <;> simp

private lemma nat_add_one_le_two_pow : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_add_one_le_two_pow k
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢; rw [pow_succ']; linarith

private lemma power_series_pair_expansion {f : ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    ∃ (R : ℝ) (a : ℕ × ℕ → ℝ), 0 < R ∧
      Summable (fun p : ℕ × ℕ ↦ |a p| * R ^ (p.1 + p.2)) ∧
      ∀ x y : ℝ, max |x| |y| < R →
        f (x, y) = ∑' p : ℕ × ℕ, a p * x ^ p.1 * y ^ p.2 := by
  obtain ⟨P, r, hP⟩ := hf 0 (Set.mem_univ 0)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hP.r_pos
  have hr₀_real : 0 < (r₀ : ℝ) := ENNReal.coe_pos.mp hr₀_pos
  let R : ℝ := (r₀ : ℝ) / 8
  have hR_pos : 0 < R := by positivity
  let R₄ : NNReal := Real.toNNReal (4 * R)
  have hR₄_coe : (R₄ : ℝ) = 4 * R := Real.coe_toNNReal (4 * R) (by positivity)
  have hP_sum : Summable (fun k : ℕ ↦ ‖P k‖ * (4 * R) ^ k) := by
    have hR₄_lt : (R₄ : ENNReal) < P.radius := by
      refine lt_of_lt_of_le (lt_trans (ENNReal.coe_lt_coe.mpr ?_) hr₀_lt) hP.r_le
      rw [← NNReal.coe_lt_coe, hR₄_coe]; dsimp [R]; linarith
    simpa [hR₄_coe] using P.summable_norm_mul_pow hR₄_lt
  choose c hc_eq hc_norm using fun k : ℕ ↦ multilinear_pair_diag_expansion k (P k)
  let a : ℕ × ℕ → ℝ :=
    fun p ↦ c (p.1 + p.2) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩
  have hsigma_sum : Summable (fun x : (Σ k : ℕ, Fin (k + 1)) ↦ ‖P x.1‖ * (2 * R) ^ x.1) := by
    rw [summable_sigma_of_nonneg (fun x ↦ by positivity)]
    refine ⟨fun k ↦ Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ by positivity) (fun k ↦ ?_) hP_sum
    have hconst : (fun b : Fin (k + 1) ↦
        ‖P (⟨k, b⟩ : Σ m, Fin (m + 1)).1‖ * (2 * R) ^ (⟨k, b⟩ : Σ m, Fin (m + 1)).1) =
        fun _ ↦ ‖P k‖ * (2 * R) ^ k := funext fun _ ↦ rfl
    rw [tsum_fintype, hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc ((k + 1 : ℕ) : ℝ) * (‖P k‖ * (2 * R) ^ k)
        ≤ (2 : ℝ) ^ k * (‖P k‖ * (2 * R) ^ k) :=
          mul_le_mul_of_nonneg_right (by simpa using nat_add_one_le_two_pow k) (by positivity)
      _ = ‖P k‖ * (4 * R) ^ k := by
          rw [mul_pow, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have ha_sum : Summable (fun p : ℕ × ℕ ↦ |a p| * R ^ (p.1 + p.2)) := by
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_)
      ((sigmaFinEquivProd.symm.summable_iff).mpr hsigma_sum)
    have hch : ((p.1 + p.2).choose p.1 : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) := by
      exact_mod_cast Nat.choose_le_two_pow (p.1 + p.2) p.1
    calc |a p| * R ^ (p.1 + p.2)
        ≤ ((2 : ℝ) ^ (p.1 + p.2) * ‖P (p.1 + p.2)‖) * R ^ (p.1 + p.2) := by
          gcongr
          exact (hc_norm (p.1 + p.2) ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩).trans
            (mul_le_mul_of_nonneg_right hch (norm_nonneg _))
      _ = ‖P (p.1 + p.2)‖ * (2 * R) ^ (p.1 + p.2) := by rw [mul_pow]; ring
  refine ⟨R, a, hR_pos, ha_sum, fun x y hxy ↦ ?_⟩
  have hball : (x, y) ∈ Metric.eball (0 : ℝ × ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right]
    calc ‖(x, y)‖ₑ = (‖(x, y)‖₊ : ENNReal) := eNorm_eq_nnNorm _
      _ < (r₀ : ENNReal) := ENNReal.coe_lt_coe.mpr (by
          rw [← NNReal.coe_lt_coe, coe_nnNorm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          dsimp [R] at hxy; linarith)
      _ < r := hr₀_lt
  have hg_sum : Summable (fun z : (Σ k : ℕ, Fin (k + 1)) ↦
      c z.1 z.2 * x ^ z.2.val * y ^ (z.1 - z.2.val)) := by
    refine Summable.of_norm_bounded hsigma_sum ?_
    rintro ⟨k, ⟨j, hj⟩⟩
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
    have hxR : |x| ≤ R := le_trans (le_max_left _ _) hxy.le
    have hyR : |y| ≤ R := le_trans (le_max_right _ _) hxy.le
    have hch : (k.choose j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.choose_le_two_pow k j
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    calc |c k ⟨j, hj⟩| * |x| ^ j * |y| ^ (k - j)
        ≤ ((2 : ℝ) ^ k * ‖P k‖) * R ^ j * R ^ (k - j) := by
          gcongr
          exact (hc_norm k ⟨j, hj⟩).trans (mul_le_mul_of_nonneg_right hch (norm_nonneg _))
      _ = ‖P k‖ * (2 * R) ^ k := by
          rw [mul_assoc _ (R ^ j), ← pow_add, Nat.add_sub_of_le hj_le, mul_pow]; ring
  have hterm : (fun k : ℕ ↦ P k (fun _ ↦ (x, y))) =
      fun k ↦ ∑' j : Fin (k + 1), c k j * x ^ (j : ℕ) * y ^ (k - (j : ℕ)) :=
    funext fun k ↦ by rw [hc_eq k x y, tsum_fintype]
  rw [show f (x, y) = ∑' k : ℕ, P k (fun _ ↦ (x, y)) from by
    simpa using (hP.hasSum hball).tsum_eq.symm, hterm,
    ← hg_sum.tsum_sigma' (fun _ ↦ Summable.of_finite), ← sigmaFinEquivProd.tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [sigmaFinEquivProd, Equiv.coe_fn_mk, a]
  congr 2
  exact congrArg (fun z : Σ k : ℕ, Fin (k + 1) ↦ c z.1 z.2)
    (sigmaFinEquivProd.left_inv ⟨m, n⟩).symm

/-- If `f : ℝ × ℝ → ℝ` is real-analytic on all of `ℝ × ℝ` and vanishes along the exponential curve
`u ↦ (exp (q * u), exp u)` for a positive irrational number `q`, then `f = 0` everywhere on
`ℝ × ℝ`. -/
theorem eq_zero_of_exp_pair_eq_zero {q : ℝ} (hq : Irrational q) (hq_pos : 0 < q)
    {f : ℝ × ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hzero : ∀ u : ℝ, f (Real.exp (q * u), Real.exp u) = 0) :
    ∀ p : ℝ × ℝ, f p = 0 := by
  obtain ⟨R, a, hR_pos, ha_sum, hf_eq⟩ := power_series_pair_expansion hf
  let lam : ℕ × ℕ → ℝ := fun p ↦ q * p.1 + p.2
  have hinj : Function.Injective lam := irrational_linear_comb_injective hq
  let u₀ : ℝ := min (Real.log R / q) (Real.log R) - 1
  have hu₀_exp : Real.exp u₀ < R := by
    rw [← Real.exp_log hR_pos]
    exact Real.exp_lt_exp.mpr (by linarith [min_le_right (Real.log R / q) (Real.log R)])
  have hqu₀_exp : Real.exp (q * u₀) < R := by
    rw [← Real.exp_log hR_pos]
    have hle : u₀ ≤ Real.log R / q - 1 := by linarith [min_le_left (Real.log R / q) (Real.log R)]
    have hmul : q * u₀ ≤ q * (Real.log R / q - 1) := mul_le_mul_of_nonneg_left hle hq_pos.le
    have hsimp : q * (Real.log R / q - 1) = Real.log R - q := by field_simp [hq_pos.ne']
    exact Real.exp_lt_exp.mpr (by linarith)
  let b : ℕ × ℕ → ℝ := fun p ↦ a p * Real.exp (lam p * u₀)
  have hb_sum : Summable (fun p : ℕ × ℕ ↦ |b p|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) ha_sum
    have hexp : Real.exp (lam p * u₀) = (Real.exp (q * u₀)) ^ p.1 * (Real.exp u₀) ^ p.2 := by
      dsimp [lam]; rw [add_mul, Real.exp_add, ← exp_natCast_mul, ← exp_natCast_mul]; ring_nf
    rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp, pow_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) hqu₀_exp.le _)
        (pow_le_pow_left₀ (Real.exp_nonneg _) hu₀_exp.le _) (by positivity) (by positivity))
      (abs_nonneg _)
  have hb_zero : ∀ t : ℝ, 0 ≤ t → ∑' p : ℕ × ℕ, b p * Real.exp (-(lam p * t)) = 0 := by
    intro t ht
    have hq0 : 0 ≤ q := hq_pos.le
    have h1 : |Real.exp (q * (u₀ - t))| < R := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith)) hqu₀_exp
    have h2 : |Real.exp (u₀ - t)| < R := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hu₀_exp
    have hfx := hf_eq (Real.exp (q * (u₀ - t))) (Real.exp (u₀ - t)) (max_lt h1 h2)
    rw [hzero (u₀ - t)] at hfx
    have hsum_eq : (∑' p : ℕ × ℕ, b p * Real.exp (-(lam p * t))) =
        ∑' p : ℕ × ℕ, a p * (Real.exp (q * (u₀ - t))) ^ p.1 * (Real.exp (u₀ - t)) ^ p.2 := by
      refine tsum_congr fun p ↦ ?_
      dsimp [b, lam]
      rw [← exp_natCast_mul, ← exp_natCast_mul, mul_assoc (a p), ← Real.exp_add,
        mul_assoc (a p), ← Real.exp_add]
      congr 2; ring
    rw [hsum_eq, ← hfx]
  have ha_zero : ∀ p : ℕ × ℕ, a p = 0 := by
    intro p₀
    suffices hb₀ : b p₀ = 0 by exact (mul_eq_zero.mp hb₀).resolve_right (Real.exp_pos _).ne'
    by_contra hb₀
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (lam p₀ / q)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (lam p₀)
    let N : ℕ := max N₁ N₂
    let S : Finset (ℕ × ℕ) :=
      (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ lam p ≤ lam p₀ ∧ b p ≠ 0)
    have hmem_S : ∀ p : ℕ × ℕ, lam p ≤ lam p₀ → b p ≠ 0 → p ∈ S := by
      intro p hle hbp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hp1_le : (p.1 : ℝ) ≤ lam p₀ / q := by
        rw [le_div_iff₀ hq_pos]
        have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
        dsimp [lam] at hle; linarith
      have hp2_le : (p.2 : ℝ) ≤ lam p₀ := by
        have : (0 : ℝ) ≤ q * p.1 := by positivity
        dsimp [lam] at hle; linarith
      exact ⟨⟨Nat.cast_lt.mp (lt_of_le_of_lt hp1_le
          (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_max_left _ _)))),
        Nat.cast_lt.mp (lt_of_le_of_lt hp2_le
          (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_max_right _ _))))⟩, hle, hbp⟩
    obtain ⟨p₁, hp₁S, hp₁_min⟩ := S.exists_min_image lam ⟨p₀, hmem_S p₀ le_rfl hb₀⟩
    have hp₁_mem := Finset.mem_filter.mp hp₁S
    have hlam_ge : ∀ p : ℕ × ℕ, b p ≠ 0 → lam p₁ ≤ lam p := fun p hbp ↦ by
      by_cases hle : lam p ≤ lam p₀
      · exact hp₁_min p (hmem_S p hle hbp)
      · exact le_trans hp₁_mem.2.1 (le_of_not_ge hle)
    let F : ℝ → ℕ × ℕ → ℝ := fun t p ↦ b p * Real.exp (-(lam p - lam p₁) * t)
    let L : ℕ × ℕ → ℝ := fun p ↦ if p = p₁ then b p₁ else 0
    have hF_tend : ∀ p : ℕ × ℕ, Tendsto (fun t : ℝ ↦ F t p) atTop (𝓝 (L p)) := fun p ↦ by
      by_cases hp : p = p₁
      · subst hp; simp [F, L]
      · simp only [L, hp, ↓reduceIte]
        by_cases hbp : b p = 0
        · simp [F, hbp]
        · have hlt := lt_of_le_of_ne (hlam_ge p hbp) (fun h ↦ hp (hinj h.symm))
          simpa [F] using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (sub_pos.mpr hlt)) tendsto_id)).const_mul (b p)
    have hF_bound : ∀ᶠ t : ℝ in atTop, ∀ p : ℕ × ℕ, ‖F t p‖ ≤ |b p| := by
      rw [eventually_atTop]
      refine ⟨0, fun t ht p ↦ ?_⟩
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hbp : b p = 0
      · simp [hbp]
      · have hle : -(lam p - lam p₁) * t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (hlam_ge p hbp))) ht
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hle) (abs_nonneg _)).trans_eq
          (mul_one _)
    have htend_tsum := tendsto_tsum_of_dominated_convergence hb_sum hF_tend hF_bound
    rw [tsum_ite_eq] at htend_tsum
    have hF_zero : ∀ᶠ t : ℝ in atTop, (∑' p : ℕ × ℕ, F t p) = 0 := by
      rw [eventually_atTop]
      refine ⟨0, fun t ht ↦ ?_⟩
      have hrew : (fun p : ℕ × ℕ ↦ F t p) =
          fun p ↦ Real.exp (lam p₁ * t) * (b p * Real.exp (-(lam p * t))) := funext fun p ↦ by
        dsimp [F]; rw [mul_left_comm (Real.exp (lam p₁ * t)), ← Real.exp_add]; congr 2; ring
      rw [hrew, tsum_mul_left, hb_zero t ht, mul_zero]
    exact hp₁_mem.2.2 (tendsto_nhds_unique htend_tsum
      (tendsto_const_nhds.congr' (hF_zero.mono fun _ h ↦ h.symm)))
  have hev_zero : f =ᶠ[𝓝 (0 : ℝ × ℝ)] 0 := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball (0 : ℝ × ℝ) R, Metric.ball_mem_nhds 0 hR_pos, fun ⟨x, y⟩ hz ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
    rw [hf_eq x y hz]; simp [ha_zero]
  intro p
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (0 : ℝ × ℝ)) hev_zero (Set.mem_univ p)

/-- Four-variable extension of `eq_zero_of_exp_pair_eq_zero`: if `f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ` is
real-analytic on all of `(ℝ × ℝ) × (ℝ × ℝ)` and vanishes for all `s, t : ℝ` at
`((exp (q * s), exp (q * t)), (exp s, exp t))` for a positive irrational `q`, then `f = 0`
everywhere. -/
theorem eq_zero_of_exp_quad_eq_zero {q : ℝ} (hq : Irrational q) (hq_pos : 0 < q)
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hzero : ∀ s t : ℝ,
      f ((Real.exp (q * s), Real.exp (q * t)), (Real.exp s, Real.exp t)) = 0) :
    ∀ p : (ℝ × ℝ) × (ℝ × ℝ), f p = 0 := by
  have hslice : ∀ (t x₀ y₀ : ℝ), f ((x₀, Real.exp (q * t)), (y₀, Real.exp t)) = 0 := by
    intro t x₀ y₀
    let φ : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((p.1, Real.exp (q * t)), (p.2, Real.exp t))
    have hφ : AnalyticOnNhd ℝ φ Set.univ := fun p _ ↦
      (analyticAt_fst.prod analyticAt_const).prod (analyticAt_snd.prod analyticAt_const)
    exact eq_zero_of_exp_pair_eq_zero hq hq_pos (hf.comp hφ (Set.mapsTo_univ _ _))
      (fun s ↦ hzero s t) (x₀, y₀)
  rintro ⟨⟨x₀, u⟩, ⟨y₀, v⟩⟩
  let ψ : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun p ↦ ((x₀, p.1), (y₀, p.2))
  have hψ : AnalyticOnNhd ℝ ψ Set.univ := fun p _ ↦
    (analyticAt_const.prod analyticAt_fst).prod (analyticAt_const.prod analyticAt_snd)
  exact eq_zero_of_exp_pair_eq_zero hq hq_pos (hf.comp hψ (Set.mapsTo_univ _ _))
    (fun t ↦ hslice t x₀ y₀) (u, v)

/-- Uniqueness for symmetric quadratic sums of entire real-analytic functions: if
`f₁, f₂, f₃ : ℝ → ℝ` are real-analytic on all of `ℝ` with `f₁ 0 = 0`, `f₃ 0 = 0`, and
`f₁ (u₁ ^ 2) + f₂ ((u₁ ^ 2 + u₂ ^ 2) ^ 2) + f₃ (u₂ ^ 2) = 0` for all `u₁, u₂ : ℝ`, then
`f₁ = 0`, `f₂ = 0`, and `f₃ = 0`. -/
theorem eq_zero_of_quadratic_sum_eq_zero {f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : AnalyticOnNhd ℝ f₁ Set.univ)
    (hf₂ : AnalyticOnNhd ℝ f₂ Set.univ)
    (hf₃ : AnalyticOnNhd ℝ f₃ Set.univ)
    (h0₁ : f₁ 0 = 0) (h0₃ : f₃ 0 = 0)
    (hzero : ∀ u₁ u₂ : ℝ, f₁ (u₁ ^ 2) + f₂ ((u₁ ^ 2 + u₂ ^ 2) ^ 2) + f₃ (u₂ ^ 2) = 0) :
    f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0 := by
  have hf₁_nonneg : ∀ x : ℝ, 0 ≤ x → f₁ x = -f₂ (x ^ 2) := fun x hx ↦ by
    have h := hzero (Real.sqrt x) 0; rw [Real.sq_sqrt hx] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, h0₃] at h
    linarith
  have hf₃_nonneg : ∀ x : ℝ, 0 ≤ x → f₃ x = -f₂ (x ^ 2) := fun x hx ↦ by
    have h := hzero 0 (Real.sqrt x); rw [Real.sq_sqrt hx] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, h0₁] at h
    linarith
  have hscale_nonneg : ∀ y : ℝ, 0 ≤ y → f₂ (4 * y) = 2 * f₂ y := fun y hy ↦ by
    let x := Real.sqrt (Real.sqrt y)
    have h := hzero x x
    have hx2 : x ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
    have hxy : (x ^ 2) ^ 2 = y := by rw [hx2, Real.sq_sqrt hy]
    have h4 : (x ^ 2 + x ^ 2) ^ 2 = 4 * y := by
      calc (x ^ 2 + x ^ 2) ^ 2 = 4 * (x ^ 2) ^ 2 := by ring
        _ = 4 * y := by rw [hxy]
    rw [h4, hf₁_nonneg (x ^ 2) (sq_nonneg x), hf₃_nonneg (x ^ 2) (sq_nonneg x), hxy] at h
    linarith
  have hscale : ∀ y : ℝ, f₂ (4 * y) = 2 * f₂ y := fun y ↦ by
    let g : ℝ → ℝ := fun t ↦ f₂ (4 * t) - 2 * f₂ t
    have hg_an : AnalyticOnNhd ℝ g Set.univ :=
      (hf₂.comp (fun t _ ↦ analyticAt_const.mul analyticAt_id) (Set.mapsTo_univ _ _)).sub
        (analyticOnNhd_const.mul hf₂)
    have hmem : ∀ᶠ t in 𝓝[≠] (1 : ℝ), t ∈ Set.Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have hfreq : ∃ᶠ t in 𝓝[≠] (1 : ℝ), g t = 0 :=
      (hmem.mono fun t ht ↦ sub_eq_zero.mpr (hscale_nonneg t ht.le)).frequently
    exact sub_eq_zero.mp (hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ (1 : ℝ)) hfreq (Set.mem_univ y))
  have hderiv_zero : ∀ k : ℕ, iteratedDeriv k f₂ 0 = 0 := fun k ↦ by
    have h1 : iteratedDeriv k (fun y : ℝ ↦ f₂ (4 * y)) 0 = 4 ^ k * iteratedDeriv k f₂ 0 := by
      simpa using congrArg (fun φ : ℝ → ℝ ↦ φ 0)
        (iteratedDeriv_comp_const_mul (hf₂.contDiff.of_le le_top) 4)
    have h2 : iteratedDeriv k (fun y : ℝ ↦ 2 * f₂ y) 0 = 2 * iteratedDeriv k f₂ 0 :=
      iteratedDeriv_const_mul_field 2 f₂
    have heq : 4 ^ k * iteratedDeriv k f₂ 0 = 2 * iteratedDeriv k f₂ 0 := by
      rw [← h1, ← h2, show (fun y : ℝ ↦ f₂ (4 * y)) = fun y : ℝ ↦ 2 * f₂ y from funext hscale]
    have hpow_ne : (4 : ℝ) ^ k ≠ 2 := by
      cases k with
      | zero => norm_num
      | succ n =>
        have hle : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
        linarith
    exact (mul_eq_zero.mp (by linarith : ((4 : ℝ) ^ k - 2) * iteratedDeriv k f₂ 0 = 0)).resolve_left
      (sub_ne_zero.mpr hpow_ne)
  have hf₂_zero : f₂ = 0 := by
    obtain ⟨P, r, hP⟩ := hf₂ 0 (Set.mem_univ 0)
    have hev : f₂ =ᶠ[𝓝 (0 : ℝ)] 0 := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Metric.eball (0 : ℝ) r, Metric.eball_mem_nhds 0 hP.r_pos, fun y hy ↦ ?_⟩
      have hsum := hP.hasSum_iteratedFDeriv hy
      have hzero_term : ∀ n : ℕ,
          ((Nat.factorial n : ℕ) : ℝ)⁻¹ • iteratedFDeriv ℝ n f₂ 0 (fun _ ↦ y) = 0 := fun n ↦ by
        have hsmul : (fun _ : Fin n ↦ y) = fun _ : Fin n ↦ y • (1 : ℝ) := by ext; simp
        rw [hsmul, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
        change ((Nat.factorial n : ℕ) : ℝ)⁻¹ * (y ^ n * iteratedDeriv n f₂ 0) = 0
        rw [hderiv_zero n, mul_zero, mul_zero]
      simp_rw [hzero_term] at hsum; simpa using hsum.tsum_eq.symm
    funext y
    exact hf₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) hev (Set.mem_univ y)
  have hvan_of : ∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ →
      (∀ x : ℝ, 0 ≤ x → f x = -f₂ (x ^ 2)) → f = 0 := fun f hf hneg ↦ by
    have hmem : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ∈ Set.Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have hfreq : ∃ᶠ x in 𝓝[≠] (1 : ℝ), f x = 0 :=
      (hmem.mono fun x hx ↦ by simp [hneg x hx.le, hf₂_zero]).frequently
    funext x
    exact hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (1 : ℝ)) hfreq (Set.mem_univ x)
  exact ⟨hvan_of f₁ hf₁ hf₁_nonneg, hf₂_zero, hvan_of f₃ hf₃ hf₃_nonneg⟩

end AnalyticOnNhd

end
