module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Cazenave–Scialom $L^q$–$L^p$ Volterra Integral Inequality

This module establishes the Cazenave–Scialom nonlinear $L^q$–$L^p$ Volterra integral inequality
in both its pointwise/almost-everywhere form and its genuine $L^q$–$L^p$ norm form, built on
`TauCeti.le_mul_exp_of_le_add_mul_integral`:

* **Nonlinear $L^p$-root Volterra–Grönwall inequality**: for $p \ge 1$, $a, b \ge 0$, and
  nonnegative $f$ with $f^p \in L^1(t_0, T)$, convexity of $x \mapsto x^p$ reduces
  $f(t) \le a + b (\int_{t_0}^t f(s)^p\,ds)^{1/p}$ to `TauCeti.le_mul_exp_of_le_add_mul_integral`
  for $g = f^p$, giving $f(t) \le 2^{1 - 1/p} a \exp(2^{p - 1} b^p (t - t_0) / p)$ (recovering the
  sharp bound $a e^{b (t - t_0)}$ at $p = 1$).
* **Pointwise Cazenave–Scialom $L^q$–$L^p$ a priori bound & uniqueness**: for
  $1 \le p \le q \le \infty$, nonnegative $f \in L^q(t_0, T)$ satisfies the explicit $L^q$ bound
  and uniform linear-in-$a$ estimate $\|f\|_{L^q(t_0, T)} \le C(p, q, b, t_0, T) \, a$ with
  $C > 0$ independent of $a$ and $f$; at $a = 0$ this implies $f = 0$ a.e. on $(t_0, T)$.
* **Norm-form Cazenave–Scialom $L^q$–$L^p$ inequality**: for extended-real exponents
  $1 \le p < q \le \infty$ and $b \ge 0$, there exists $K = K(t_0, T, p, q, b) > 0$ such that
  every normed-space-valued function $f \in L^q(t_0, T; E)$ satisfying
  $\|f\|_{L^q(t_0, t)} \le a + b \|f\|_{L^p(t_0, t)}$ for all $t \in (t_0, T)$ obeys
  $\|f\|_{L^q(t_0, t)} \le K a$ for all $t \le T$ (in particular on the full interval $(t_0, T)$),
  without requiring nonnegativity or any pointwise/essential bound on $f$. Setting $a = 0$ yields
  norm-form homogeneous uniqueness.
* **Equality, active, unbounded, and sharpness witnesses**: exact attainment by
  $a e^{b (t - t_0)}$ at $p = 1$, an active growing $p = 2$ witness $f(t) = 1 + t$ on $[0, 1]$,
  an active unbounded $L^2(0, 1) \setminus L^\infty(0, 1)$ witness $f(t) = t^{-1/4}$ for the
  norm-form inequality at $(p, q) = (1, 2)$, a counterexample showing nonnegativity is essential
  for pointwise homogeneous vanishing, and a counterexample showing strict inequality $p < q$ is
  essential for the norm-form inequality.

## Main declarations

* `MeasureTheory.ae_le_mul_exp_of_ae_le_add_rpow_setIntegral`,
  `MeasureTheory.le_mul_exp_of_le_add_rpow_intervalIntegral`: pointwise and a.e. $L^p$-root bounds.
* `MeasureTheory.eLpNorm_le_of_ae_le_add_rpow_setIntegral`,
  `MeasureTheory.cazenaveScialom_eLpNorm_le_Ioo`,
  `MeasureTheory.cazenaveScialom_eLpNorm_le`: pointwise Cazenave–Scialom $L^q$–$L^p$ estimates.
* `MeasureTheory.cazenaveScialom_ae_eq_zero_of_zero`: pointwise homogeneous uniqueness ($a = 0$).
* `MeasureTheory.cazenaveScialom_norm_Ioo`,
  `MeasureTheory.cazenaveScialom_norm_eLpNorm_le_Ioo`,
  `MeasureTheory.cazenaveScialom_norm_ae_eq_zero_of_zero`: norm-form Cazenave–Scialom $L^q$–$L^p$
  inequality for $1 \le p < q \le \infty$ and homogeneous uniqueness.
* `MeasureTheory.cazenaveScialom_p_one_equality_witness`,
  `MeasureTheory.cazenaveScialom_p_two_witness`,
  `MeasureTheory.cazenaveScialom_zero_counterexample_without_nonneg`,
  `MeasureTheory.cazenaveScialom_norm_unbounded_witness`,
  `MeasureTheory.cazenaveScialom_norm_counterexample_eq_exp`: witnesses and sharpness.
-/

public section

open Filter Set intervalIntegral
open scoped BigOperators ENNReal Nat Topology

namespace MeasureTheory

/-! ### 1. Nonlinear $L^p$-Root Volterra–Grönwall Inequality -/

section NonlinearRpowVolterra

private lemma rpow_le_add_mul_of_le_add_mul_rpow_inv {x a b p I : ℝ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hI : 0 ≤ I)
    (h : x ≤ a + b * I ^ (1 / p)) :
    x ^ p ≤ 2 ^ (p - 1) * a ^ p + (2 ^ (p - 1) * b ^ p) * I := by
  have hp_pos : 0 < p := by linarith
  have hI_rpow : 0 ≤ I ^ (1 / p) := Real.rpow_nonneg hI _
  have hstep1 : x ^ p ≤ (a + b * I ^ (1 / p)) ^ p :=
    Real.rpow_le_rpow hx h hp_pos.le
  have hconv : (a + b * I ^ (1 / p)) ^ p ≤
      2 ^ (p - 1) * (a ^ p + (b * I ^ (1 / p)) ^ p) := by
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow
      ⟨a, ha⟩ ⟨b * I ^ (1 / p), mul_nonneg hb hI_rpow⟩ hp
    exact_mod_cast hnn
  have hterm : (b * I ^ (1 / p)) ^ p = b ^ p * I := by
    rw [Real.mul_rpow hb hI_rpow, ← Real.rpow_mul hI, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  refine (hstep1.trans hconv).trans_eq ?_
  rw [hterm]
  ring

private lemma le_mul_exp_of_rpow_le_mul_exp {x a p E : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : x ^ p ≤ 2 ^ (p - 1) * a ^ p * Real.exp E) :
    x ≤ 2 ^ (1 - 1 / p) * a * Real.exp (E / p) := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx p) h (by positivity : 0 ≤ 1 / p)
  have hlhs : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hrhs : (2 ^ (p - 1) * a ^ p * Real.exp E) ^ (1 / p) =
      2 ^ (1 - 1 / p) * a * Real.exp (E / p) := by
    rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg ha p)) (Real.exp_nonneg E),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg ha p),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one,
      ← Real.exp_mul, mul_one_div E p,
      show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp.ne']]
  linarith [h1, hlhs, hrhs]

/-- **Almost-everywhere $L^p$-root Volterra–Grönwall inequality.** If `1 ≤ p`, `0 ≤ a`, `0 ≤ b`,
`0 ≤ f` a.e. on `(t₀, T)`, `f ^ p ∈ L¹(t₀, T)`, and
`f t ≤ a + b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)` for a.e. `t ∈ (t₀, T)`, then
`f t ≤ 2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * (t - t₀) / p)` for a.e.
`t ∈ (t₀, T)`. At `p = 1`, this specializes to the sharp bound `a * Real.exp (b * (t - t₀))`. -/
theorem ae_le_mul_exp_of_ae_le_add_rpow_setIntegral {f : ℝ → ℝ} {t₀ T p a b : ℝ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ioo t₀ T)] f)
    (hf_int : IntegrableOn (fun s ↦ f s ^ p) (Ioo t₀ T) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
      f t ≤ a + b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
      f t ≤ 2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * (t - t₀) / p) := by
  have hp_pos : 0 < p := by linarith
  have hg_ineq : ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
      f t ^ p ≤ 2 ^ (p - 1) * a ^ p + (2 ^ (p - 1) * b ^ p) * ∫ s in t₀..t, f s ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_nn, hineq] with t ht hft hle
    have hI : 0 ≤ ∫ s in Ioo t₀ t, f s ^ p := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl) hf_nn]
        with s hs
      exact Real.rpow_nonneg hs p
    have hstep := rpow_le_add_mul_of_le_add_mul_rpow_inv hp ha hb hft hI hle
    rwa [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hf_int_Icc : IntegrableOn (fun s ↦ f s ^ p) (Icc t₀ T) volume :=
    hf_int.congr_set_ae Ioo_ae_eq_Icc.symm
  have hg_ineq_Icc : ∀ᵐ t ∂volume.restrict (Icc t₀ T),
      f t ^ p ≤ 2 ^ (p - 1) * a ^ p + (2 ^ (p - 1) * b ^ p) * ∫ s in t₀..t, f s ^ p := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_nn, hg_ineq] with t ht hft hgt_in
  have hgt := TauCeti.le_mul_exp_of_le_add_mul_integral hf_int_Icc
    (by positivity : 0 ≤ 2 ^ (p - 1) * b ^ p) hg_ineq_Icc (Ioo_subset_Icc_self ht) hgt_in
  exact le_mul_exp_of_rpow_le_mul_exp hp_pos ha hft hgt

/-- **Pointwise $L^p$-root Volterra–Grönwall inequality on `[t₀, T]`.** If `1 ≤ p`, `0 ≤ a`,
`0 ≤ b`, `0 ≤ f` on `[t₀, T]`, `f ^ p ∈ L¹([t₀, T])`, and
`f t ≤ a + b * (∫ s in t₀..t, f s ^ p) ^ (1 / p)` for every `t ∈ [t₀, T]`, then
`f t ≤ 2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * (t - t₀) / p)` for every
`t ∈ [t₀, T]`. -/
theorem le_mul_exp_of_le_add_rpow_intervalIntegral {f : ℝ → ℝ} {t₀ T p a b : ℝ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_nn : ∀ t ∈ Icc t₀ T, 0 ≤ f t)
    (hf_int : IntegrableOn (fun s ↦ f s ^ p) (Icc t₀ T) volume)
    (hineq : ∀ t ∈ Icc t₀ T, f t ≤ a + b * (∫ s in t₀..t, f s ^ p) ^ (1 / p)) :
    ∀ t ∈ Icc t₀ T,
      f t ≤ 2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * (t - t₀) / p) := by
  have hp_pos : 0 < p := by linarith
  have hg_ineq : ∀ t ∈ Icc t₀ T,
      f t ^ p ≤ 2 ^ (p - 1) * a ^ p + (2 ^ (p - 1) * b ^ p) * ∫ s in t₀..t, f s ^ p := by
    intro t ht
    have hI : 0 ≤ ∫ s in t₀..t, f s ^ p :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        Real.rpow_nonneg (hf_nn s ⟨hs.1, hs.2.trans ht.2⟩) p
    exact rpow_le_add_mul_of_le_add_mul_rpow_inv hp ha hb (hf_nn t ht) hI (hineq t ht)
  intro t ht
  have hgt := TauCeti.le_mul_exp_of_le_add_mul_integral hf_int
    (by positivity : 0 ≤ 2 ^ (p - 1) * b ^ p)
    (ae_restrict_of_forall_mem measurableSet_Icc hg_ineq) ht (hg_ineq t ht)
  exact le_mul_exp_of_rpow_le_mul_exp hp_pos ha (hf_nn t ht) hgt

end NonlinearRpowVolterra

/-! ### 3. Cazenave–Scialom $L^q$–$L^p$ Estimates and Homogeneous Uniqueness -/

section CazenaveScialomLp

/-- **Explicit Cazenave–Scialom $L^q$–$L^p$ Volterra inequality.** For `1 ≤ p` with
`ENNReal.ofReal p ≤ q`, `0 ≤ a`, `0 ≤ b`, and a nonnegative function `f ∈ L^q(t₀, T)` satisfying
`f t ≤ a + b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)` a.e. on `(t₀, T)`, the `L^q` seminorm on
`(t₀, T)` obeys
`eLpNorm f q ≤ ENNReal.ofReal (2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * M / p))`
times `(volume (Ioo t₀ T)) ^ (1 / q.toReal)`, where `M = max (T - t₀) 0`. -/
theorem eLpNorm_le_of_ae_le_add_rpow_setIntegral {f : ℝ → ℝ} {t₀ T p a b : ℝ} {q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : ENNReal.ofReal p ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ioo t₀ T)] f)
    (hf_mem : MemLp f q (volume.restrict (Ioo t₀ T)))
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
      f t ≤ a + b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)) :
    eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤
      ENNReal.ofReal (2 ^ (1 - 1 / p) * a *
          Real.exp (2 ^ (p - 1) * b ^ p * max (T - t₀) 0 / p)) *
        volume (Ioo t₀ T) ^ (1 / q.toReal) := by
  let μ : Measure ℝ := volume.restrict (Ioo t₀ T)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hp_pos : 0 < p := by linarith
  have hfp_mem : MemLp f (ENNReal.ofReal p) μ := hf_mem.mono_exponent hpq
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hfp_norm_int : Integrable (fun s ↦ ‖f s‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using
      hfp_mem.integrable_norm_rpow hp_ne_zero ENNReal.ofReal_ne_top
  have hfp_int : IntegrableOn (fun s ↦ f s ^ p) (Ioo t₀ T) volume := by
    refine hfp_norm_int.congr ?_
    filter_upwards [hf_nn] with s hs
    rw [Real.norm_of_nonneg hs]
  have hae := ae_le_mul_exp_of_ae_le_add_rpow_setIntegral hp ha hb hf_nn hfp_int hineq
  let K : ℝ := 2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * max (T - t₀) 0 / p)
  have hK_nn : 0 ≤ K := by positivity
  have hnorm_le : ∀ᵐ t ∂μ, ‖f t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_nn, hae] with t ht hft hle
    rw [Real.norm_of_nonneg hft]
    refine hle.trans ?_
    have hexp_le : Real.exp (2 ^ (p - 1) * b ^ p * (t - t₀) / p) ≤
        Real.exp (2 ^ (p - 1) * b ^ p * max (T - t₀) 0 / p) := by
      refine Real.exp_le_exp.mpr ?_
      have hsub : t - t₀ ≤ max (T - t₀) 0 := (sub_le_sub_right ht.2.le t₀).trans (le_max_left _ _)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub (by positivity)) hp_pos.le
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hle_const : eLpNorm f q μ ≤ eLpNorm (fun _ ↦ K) q μ :=
    eLpNorm_mono_ae_real hf_mem.aestronglyMeasurable hnorm_le
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, nonpos_iff_eq_zero] at hpq
    exact hp_ne_zero hpq
  refine hle_const.trans ?_
  by_cases hμ : μ = 0
  · rw [hμ, eLpNorm_measure_zero]
    exact bot_le
  · rw [eLpNorm_const K hq0 hμ, Real.eNorm_eq_ofReal hK_nn,
      Measure.restrict_apply_univ]

/-- **Cazenave–Scialom $L^q$–$L^p$ Volterra integral inequality on `(t₀, T)`.** For `1 ≤ p` with
`ENNReal.ofReal p ≤ q` and `0 ≤ b`, there exists a constant `C > 0` depending only on
`p, q, b, t₀, T` such that every nonnegative `f ∈ L^q(t₀, T)` satisfying
`f t ≤ a + b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)` a.e. on `(t₀, T)` (for any `a ≥ 0`) obeys
`eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤ ENNReal.ofReal (C * a)`. -/
theorem cazenaveScialom_eLpNorm_le_Ioo {t₀ T p b : ℝ} {q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : ENNReal.ofReal p ≤ q) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ), 0 ≤ a → ∀ (f : ℝ → ℝ),
      (∀ᵐ t ∂volume.restrict (Ioo t₀ T), 0 ≤ f t) →
      MemLp f q (volume.restrict (Ioo t₀ T)) →
      (∀ᵐ t ∂volume.restrict (Ioo t₀ T),
        f t ≤ a + b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)) →
      eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤ ENNReal.ofReal (C * a) := by
  let E : ℝ := 2 ^ (1 - 1 / p) * Real.exp (2 ^ (p - 1) * b ^ p * max (T - t₀) 0 / p)
  have hE_pos : 0 < E := by positivity
  let M : ℝ := if q = ⊤ then 1 else max (T - t₀) 1 ^ (1 / q.toReal)
  have hM_pos : 0 < M := by
    by_cases hq : q = ⊤
    · simp [M, hq]
    · simp only [M, hq, ↓reduceIte]
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  refine ⟨E * M, mul_pos hE_pos hM_pos, fun a ha f hf_nn hf_mem hineq ↦ ?_⟩
  have hbase := eLpNorm_le_of_ae_le_add_rpow_setIntegral hp hpq ha hb hf_nn hf_mem hineq
  have hK_eq : 2 ^ (1 - 1 / p) * a * Real.exp (2 ^ (p - 1) * b ^ p * max (T - t₀) 0 / p) =
      E * a := by
    dsimp only [E]; ring
  rw [hK_eq] at hbase
  refine hbase.trans ?_
  by_cases hq : q = ⊤
  · simp [M, hq]
  · simp only [M, hq, ↓reduceIte, Real.volume_Ioo]
    have hq_nonneg : 0 ≤ 1 / q.toReal := by positivity
    have hvol_le : ENNReal.ofReal (T - t₀) ^ (1 / q.toReal) ≤
        ENNReal.ofReal (max (T - t₀) 1 ^ (1 / q.toReal)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (le_trans zero_le_one (le_max_right _ _)) hq_nonneg]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hq_nonneg
    calc ENNReal.ofReal (E * a) * ENNReal.ofReal (T - t₀) ^ (1 / q.toReal)
        ≤ ENNReal.ofReal (E * a) * ENNReal.ofReal (max (T - t₀) 1 ^ (1 / q.toReal)) := by gcongr
      _ = ENNReal.ofReal (E * a * max (T - t₀) 1 ^ (1 / q.toReal)) :=
          (ENNReal.ofReal_mul (mul_nonneg hE_pos.le ha)).symm
      _ = ENNReal.ofReal (E * max (T - t₀) 1 ^ (1 / q.toReal) * a) := by
          congr 1; ring

/-- **Cazenave–Scialom $L^q$–$L^p$ Volterra integral inequality on `(0, T)`.** Specialization of
`cazenaveScialom_eLpNorm_le_Ioo` to `t₀ = 0`. -/
theorem cazenaveScialom_eLpNorm_le {T p b : ℝ} {q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : ENNReal.ofReal p ≤ q) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ), 0 ≤ a → ∀ (f : ℝ → ℝ),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 ≤ f t) →
      MemLp f q (volume.restrict (Ioo 0 T)) →
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        f t ≤ a + b * (∫ s in Ioo 0 t, f s ^ p) ^ (1 / p)) →
      eLpNorm f q (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal (C * a) :=
  cazenaveScialom_eLpNorm_le_Ioo hp hpq hb

/-- **Homogeneous uniqueness corollary (`a = 0`).** If `1 ≤ p`, `0 ≤ b`, `0 ≤ f` a.e. on
`(t₀, T)`, `f ^ p ∈ L¹(t₀, T)`, and `f t ≤ b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)` a.e. on
`(t₀, T)`, then `f = 0` a.e. on `(t₀, T)`. -/
theorem cazenaveScialom_ae_eq_zero_of_zero {f : ℝ → ℝ} {t₀ T p b : ℝ}
    (hp : 1 ≤ p) (hb : 0 ≤ b)
    (hf_nn : 0 ≤ᵐ[volume.restrict (Ioo t₀ T)] f)
    (hf_int : IntegrableOn (fun s ↦ f s ^ p) (Ioo t₀ T) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
      f t ≤ b * (∫ s in Ioo t₀ t, f s ^ p) ^ (1 / p)) :
    f =ᵐ[volume.restrict (Ioo t₀ T)] 0 := by
  have hbound := ae_le_mul_exp_of_ae_le_add_rpow_setIntegral hp le_rfl hb hf_nn hf_int
    (by simpa only [zero_add] using hineq)
  filter_upwards [hf_nn, hbound] with t hft hle
  simp only [mul_zero, zero_mul] at hle
  exact le_antisymm hle hft

end CazenaveScialomLp

/-! ### 4. Norm-Form Cazenave–Scialom $L^q$–$L^p$ Inequality -/

section CazenaveScialomNorm

private lemma eLpNorm_restrict_Ioo_le_add {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {t₀ s t : ℝ} (ht₀s : t₀ ≤ s) (hst : s ≤ t) :
    eLpNorm f p (volume.restrict (Ioo t₀ t)) ≤
      eLpNorm f p (volume.restrict (Ioo t₀ s)) + eLpNorm f p (volume.restrict (Ioo s t)) := by
  have hae : (Ioo t₀ s ∪ Ioo s t : Set ℝ) =ᵐ[volume] Ioo t₀ t := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun x hx ↦ ?_) (measure_singleton s)⟩
    · rw [sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo_right hst) (Ioo_subset_Ioo_left ht₀s)),
        measure_empty]
    · rcases lt_trichotomy x s with hlt | hEq | hgt
      exacts [(hx.2 (Or.inl ⟨hx.1.1, hlt⟩)).elim, hEq, (hx.2 (Or.inr ⟨hgt, hx.1.2⟩)).elim]
  have hdisj : Disjoint (Ioo t₀ s) (Ioo s t) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂.1
  rw [← Measure.restrict_congr_set hae,
    ← eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_Ioo.union measurableSet_Ioo).nullMeasurableSet,
    Set.indicator_union_of_disjoint hdisj]
  exact (eLpNorm_add_le hp).trans_eq <| by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]

private lemma eLpNorm_restrict_Ioo_le_of_forall_lt {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} {q R : ℝ≥0∞} (ht₀T : t₀ < T) (hq : q ≠ 0)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo t₀ T)))
    (hbound : ∀ t ∈ Ioo t₀ T, eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤ R) :
    eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤ R := by
  let u : ℕ → ℝ := fun n ↦ T - (T - t₀) / ((n : ℝ) + 2)
  have hu_mem : ∀ n, u n ∈ Ioo t₀ T := fun n ↦ by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ht₀T) hn],
      by linarith [div_pos (sub_pos.mpr ht₀T) (zero_lt_one.trans hn)]⟩
  have hu_mono : Monotone u := fun m n hmn ↦ by
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [div_le_div_of_nonneg_left (sub_pos.mpr ht₀T).le (by positivity) hle]
  have hu_union : (⋃ n : ℕ, Ioo t₀ (u n)) = Ioo t₀ T := by
    refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
    · rcases mem_iUnion.mp hx with ⟨n, hx₁, hx₂⟩; exact ⟨hx₁, hx₂.trans (hu_mem n).2⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt ((T - t₀) / (T - x))
      have hlt : (T - t₀) / ((n : ℝ) + 2) < T - x := (div_lt_iff₀ (by positivity)).mpr <|
        ((div_lt_iff₀ (sub_pos.mpr hx₂)).mp (hn.trans (by linarith))).trans_eq (mul_comm _ _)
      exact mem_iUnion.mpr ⟨n, hx₁, by dsimp only [u]; linarith⟩
  have hmeas_u : ∀ n, AEStronglyMeasurable f (volume.restrict (Ioo t₀ (u n))) := fun n ↦
    hf_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (hu_mem n).2.le) le_rfl)
  by_cases hq_top : q = ⊤
  · rw [hq_top, eLpNorm_exponent_top hf_meas, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le R ?_
    have hnull : ∀ n, volume ({x | ¬ ‖f x‖ₑ ≤ R} ∩ Ioo t₀ (u n)) = 0 := fun n ↦ by
      have hn_le : eLpNormEssSup f (volume.restrict (Ioo t₀ (u n))) ≤ R := by
        simpa only [hq_top, eLpNorm_exponent_top (hmeas_u n)] using hbound (u n) (hu_mem n)
      simpa only [ae_iff, Measure.restrict_apply' measurableSet_Ioo] using
        (eNorm_ae_le_eLpNormEssSup f _).mono fun _ hx ↦ hx.trans hn_le
    change ∀ᵐ x ∂volume.restrict (Ioo t₀ T), ‖f x‖ₑ ≤ R
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo, ← hu_union, inter_iUnion]
    exact measure_iUnion_null hnull
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top hf_meas, ← hu_union,
      setLIntegral_iUnion_of_directed _ (fun m n ↦ ⟨max m n,
        Ioo_subset_Ioo_right (hu_mono (le_max_left m n)),
        Ioo_subset_Ioo_right (hu_mono (le_max_right m n))⟩)]
    have hsup_le : (⨆ n, ∫⁻ x in Ioo t₀ (u n), ‖f x‖ₑ ^ q.toReal) ≤ R ^ q.toReal :=
      iSup_le fun n ↦ by
        have hn_le := hbound (u n) (hu_mem n)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq hq_top (hmeas_u n)] at hn_le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] using
          ENNReal.rpow_le_rpow hn_le hq_pos.le
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow hsup_le (one_div_nonneg.mpr hq_pos.le)

private lemma norm_step_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T a b δ θ : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p < q) (hθ : θ = 1 / p.toReal - 1 / q.toReal) (hθ_pos : 0 < θ)
    (hb : 0 ≤ b) (hδ_pos : 0 < δ) (hbδ : b * δ ^ θ ≤ 1 / 2)
    (hf_mem : MemLp f q (volume.restrict (Ioo t₀ T)))
    {s t : ℝ} (ht₀s : t₀ ≤ s) (hst : s ≤ t) (htT : t < T) (hts : t - s ≤ δ)
    (ht_ineq : eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤
      ENNReal.ofReal a + ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo t₀ t))) :
    eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤
      ENNReal.ofReal (2 * a) +
        ENNReal.ofReal (2 * b * (T - t₀) ^ θ) * eLpNorm f q (volume.restrict (Ioo t₀ s)) := by
  let X : ℝ≥0∞ := eLpNorm f q (volume.restrict (Ioo t₀ t))
  let Y : ℝ≥0∞ := eLpNorm f q (volume.restrict (Ioo t₀ s))
  have ht₀T : 0 ≤ T - t₀ := sub_nonneg.mpr (ht₀s.trans (hst.trans htT.le))
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hholder : ∀ {l r M : ℝ}, 0 ≤ M → r - l ≤ M →
      eLpNorm f p (volume.restrict (Ioo l r)) ≤
        eLpNorm f q (volume.restrict (Ioo l r)) * ENNReal.ofReal (M ^ θ) := fun hM hrl ↦ by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq.le hp_pos).trans ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ← hθ,
      ← ENNReal.ofReal_rpow_of_nonneg hM hθ_pos.le]
    gcongr
  have hleft : ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo t₀ s)) ≤
      ENNReal.ofReal (b * (T - t₀) ^ θ) * Y :=
    calc ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo t₀ s))
        ≤ ENNReal.ofReal b * (Y * ENNReal.ofReal ((T - t₀) ^ θ)) := by
          gcongr; exact hholder ht₀T (sub_le_sub_right (hst.trans htT.le) t₀)
      _ = ENNReal.ofReal (b * (T - t₀) ^ θ) * Y := by rw [ENNReal.ofReal_mul hb]; ring
  have hright : ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo s t)) ≤ (2 : ℝ≥0∞)⁻¹ * X :=
    calc ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo s t))
        ≤ ENNReal.ofReal b * (X * ENNReal.ofReal (δ ^ θ)) := by
          gcongr
          refine (hholder hδ_pos.le hts).trans ?_
          have hq_sub : eLpNorm f q (volume.restrict (Ioo s t)) ≤ X :=
            eLpNorm_mono_measure f (Measure.restrict_mono (Ioo_subset_Ioo_left ht₀s) le_rfl)
          gcongr
      _ = ENNReal.ofReal (b * δ ^ θ) * X := by rw [ENNReal.ofReal_mul hb]; ring
      _ ≤ ENNReal.ofReal (1 / 2) * X := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ * X := by
            rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hsplit := eLpNorm_restrict_Ioo_le_add f hp ht₀s hst
  have hcomb : (2 : ℝ≥0∞)⁻¹ * X + (2 : ℝ≥0∞)⁻¹ * X ≤
      (ENNReal.ofReal a + ENNReal.ofReal (b * (T - t₀) ^ θ) * Y) + (2 : ℝ≥0∞)⁻¹ * X := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    calc X ≤ ENNReal.ofReal a + ENNReal.ofReal b *
            (eLpNorm f p (volume.restrict (Ioo t₀ s)) +
              eLpNorm f p (volume.restrict (Ioo s t))) := ht_ineq.trans (by gcongr)
      _ = (ENNReal.ofReal a + ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo t₀ s))) +
            ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo s t)) := by rw [mul_add, add_assoc]
      _ ≤ (ENNReal.ofReal a + ENNReal.ofReal (b * (T - t₀) ^ θ) * Y) + (2 : ℝ≥0∞)⁻¹ * X :=
            add_le_add (add_le_add le_rfl hleft) hright
  have hX_ne : X ≠ ⊤ := ((eLpNorm_mono_measure f
    (Measure.restrict_mono (Ioo_subset_Ioo_right htT.le) le_rfl)).trans_lt hf_mem.eLpNorm_lt_top).ne
  have hhalf := (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) hX_ne)).mp hcomb
  have hmul : 2 * ((2 : ℝ≥0∞)⁻¹ * X) ≤
      2 * (ENNReal.ofReal a + ENNReal.ofReal (b * (T - t₀) ^ θ) * Y) := by gcongr
  rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, mul_add,
    ← mul_assoc] at hmul
  exact hmul.trans_eq <| by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul two_pos.le,
      ← ENNReal.ofReal_mul two_pos.le, ← mul_assoc]

/-- **Norm-form Cazenave–Scialom $L^q$–$L^p$ Volterra inequality.** For extended-real exponents
`1 ≤ p < q ≤ ∞` and `0 ≤ b`, there exists a constant `K > 0` depending only on `t₀, T, p, q, b`
such that for every normed additive commutative group `E`, every `a ≥ 0`, and every
`f ∈ L^q(t₀, T; E)` obeying `‖f‖_{L^q(t₀, t)} ≤ a + b * ‖f‖_{L^p(t₀, t)}` (in `eLpNorm` form) for
all `t ∈ (t₀, T)`, one has `eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤ ENNReal.ofReal (K * a)` for
every `t ≤ T` (in particular on the full interval `(t₀, T)`). Neither nonnegativity nor any
pointwise or essential bound on `f` is required. -/
theorem cazenaveScialom_norm_Ioo.{u} {t₀ T : ℝ} {p q : ℝ≥0∞} {b : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E : Type u} [NormedAddCommGroup E] {a : ℝ} {f : ℝ → E}, 0 ≤ a →
      MemLp f q (volume.restrict (Ioo t₀ T)) →
      (∀ t ∈ Ioo t₀ T,
        eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤
          ENNReal.ofReal a + ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo t₀ t))) →
      ∀ t ≤ T,
        eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤ ENNReal.ofReal (K * a) := by
  by_cases ht₀T : T ≤ t₀
  · exact ⟨1, zero_lt_one, fun _ _ _ t ht ↦ by simp [Ioo_eq_empty (not_lt.mpr (ht.trans ht₀T))]⟩
  push Not at ht₀T
  have hp_real_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' (hpq.trans_le le_top).ne
  let θ : ℝ := 1 / p.toReal - 1 / q.toReal
  have hθ_pos : 0 < θ := by
    by_cases hq_top : q = ⊤
    · simp [θ, hq_top, hp_real_pos]
    · exact sub_pos.mpr
        (one_div_lt_one_div_of_lt hp_real_pos (ENNReal.toReal_strict_mono hq_top hpq))
  let δ : ℝ := (1 / (2 * (b + 1))) ^ (1 / θ)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hbδ : b * δ ^ θ ≤ 1 / 2 := by
    rw [show δ ^ θ = 1 / (2 * (b + 1)) by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
  let L : ℝ := 2 * b * (T - t₀) ^ θ
  have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (Real.rpow_nonneg (sub_pos.mpr ht₀T).le _)
  let C : ℕ → ℝ := Nat.rec 0 (fun _ prev ↦ 2 + L * prev)
  have hC_succ : ∀ k, C (k + 1) = 2 + L * C k := fun _ ↦ rfl
  have hC_nn : ∀ k, 0 ≤ C k := fun k ↦ by induction k with | zero => rfl | succ k ih => positivity
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun k ↦ by
    induction k with
    | zero => change (0 : ℝ) ≤ 2 + L * 0; linarith
    | succ k ih => exact add_le_add_right (mul_le_mul_of_nonneg_left ih hL_nn) 2
  let N : ℕ := Nat.ceil ((T - t₀) / δ)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr ht₀T) hδ_pos)
  have hC_N_pos : 0 < C N := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    rw [hm, hC_succ]; linarith [mul_nonneg hL_nn (hC_nn m)]
  have hT_le : T ≤ t₀ + (N : ℝ) * δ := by
    linarith [(div_le_iff₀ hδ_pos).mp (Nat.le_ceil ((T - t₀) / δ))]
  refine ⟨C N, hC_N_pos, fun {E} _ {a} {f} ha hf_mem hineq t ht ↦ ?_⟩
  have hind : ∀ k : ℕ, ∀ r ∈ Ioo t₀ T, r ≤ t₀ + (k : ℝ) * δ →
      eLpNorm f q (volume.restrict (Ioo t₀ r)) ≤ ENNReal.ofReal (C k * a) := by
    intro k; induction k with
    | zero => intro r hr hrle; simp at hrle; linarith [hr.1]
    | succ k ih =>
      intro r hr hrle
      by_cases hprev : r ≤ t₀ + (k : ℝ) * δ
      · exact (ih r hr hprev).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC_mono (Nat.le_succ k)) ha))
      · push Not at hprev
        let s : ℝ := t₀ + (k : ℝ) * δ
        have ht₀s : t₀ ≤ s := le_add_of_nonneg_right (by positivity)
        have hY : eLpNorm f q (volume.restrict (Ioo t₀ s)) ≤ ENNReal.ofReal (C k * a) := by
          rcases eq_or_lt_of_le ht₀s with hs_eq | hs_gt
          · simp [← hs_eq]
          · exact ih s ⟨hs_gt, hprev.trans hr.2⟩ le_rfl
        refine (norm_step_bound hp hpq rfl hθ_pos hb hδ_pos hbδ hf_mem ht₀s hprev.le hr.2
          (by dsimp only [s]; push_cast at hrle; linarith) (hineq r hr)).trans ?_
        calc ENNReal.ofReal (2 * a) + ENNReal.ofReal L * eLpNorm f q (volume.restrict (Ioo t₀ s))
            ≤ ENNReal.ofReal (2 * a) + ENNReal.ofReal L * ENNReal.ofReal (C k * a) := by gcongr
          _ = ENNReal.ofReal (C (k + 1) * a) := by
              rw [← ENNReal.ofReal_mul hL_nn, ← ENNReal.ofReal_add (by positivity)
                (mul_nonneg hL_nn (mul_nonneg (hC_nn k) ha)), hC_succ]
              congr 1; ring
  exact (eLpNorm_mono_measure f (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl)).trans <|
    eLpNorm_restrict_Ioo_le_of_forall_lt ht₀T (zero_lt_one.trans (hp.trans_lt hpq)).ne'
      hf_mem.aestronglyMeasurable fun r hr ↦ hind N r hr (hr.2.le.trans hT_le)

/-- **Norm-form Cazenave–Scialom $L^q$–$L^p$ inequality on `(t₀, T)` (real `p` specialization).**
For `1 ≤ p` with `ENNReal.ofReal p < q` and `0 ≤ b`, there exists `K > 0` depending only on
`t₀, T, p, q, b` such that every `f ∈ L^q(t₀, T)` satisfying
`‖f‖_{L^q(t₀, t)} ≤ a + b * ‖f‖_{L^p(t₀, t)}` (in `eLpNorm` form) for all `t ∈ (t₀, T)` obeys
`eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤ ENNReal.ofReal (K * a)`. -/
theorem cazenaveScialom_norm_eLpNorm_le_Ioo {t₀ T p b : ℝ} {q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : ENNReal.ofReal p < q) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ), 0 ≤ a → ∀ (f : ℝ → ℝ),
      MemLp f q (volume.restrict (Ioo t₀ T)) →
      (∀ t ∈ Ioo t₀ T,
        eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤
          ENNReal.ofReal a +
            ENNReal.ofReal b * eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t))) →
      eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤ ENNReal.ofReal (K * a) := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  obtain ⟨K, hK, hbound⟩ := cazenaveScialom_norm_Ioo (t₀ := t₀) (T := T) hp' hpq hb
  exact ⟨K, hK, fun a ha f hf_mem hineq ↦ hbound ha hf_mem hineq T le_rfl⟩

/-- **Norm-form homogeneous uniqueness (`a = 0`).** If `1 ≤ p < q ≤ ∞`, `0 ≤ b`,
`f ∈ L^q(t₀, T; E)`, and `‖f‖_{L^q(t₀, t)} ≤ b * ‖f‖_{L^p(t₀, t)}` (in `eLpNorm` form) for all
`t ∈ (t₀, T)`, then `f = 0` a.e. on `(t₀, T)`. -/
theorem cazenaveScialom_norm_ae_eq_zero_of_zero {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {t₀ T : ℝ} {p q : ℝ≥0∞} {b : ℝ}
    (hp : 1 ≤ p) (hpq : p < q) (hb : 0 ≤ b)
    (hf_mem : MemLp f q (volume.restrict (Ioo t₀ T)))
    (hineq : ∀ t ∈ Ioo t₀ T,
      eLpNorm f q (volume.restrict (Ioo t₀ t)) ≤
        ENNReal.ofReal b * eLpNorm f p (volume.restrict (Ioo t₀ t))) :
    f =ᵐ[volume.restrict (Ioo t₀ T)] 0 := by
  obtain ⟨K, _, hbound⟩ := cazenaveScialom_norm_Ioo (t₀ := t₀) (T := T) hp hpq hb
  have hle : eLpNorm f q (volume.restrict (Ioo t₀ T)) ≤ 0 := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using hbound le_rfl hf_mem
      (fun t ht ↦ by simpa only [ENNReal.ofReal_zero, zero_add] using hineq t ht) T le_rfl
  exact (eLpNorm_eq_zero_iff (zero_lt_one.trans (hp.trans_lt hpq)).ne').mp
    (nonpos_iff_eq_zero.mp hle)

end CazenaveScialomNorm

/-! ### 5. Equality, Active, Unbounded, and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Exact equality witness at `p = 1`.** For every `a ≥ 0` and `b, t₀, T : ℝ`, the exponential
profile `f(t) = a * Real.exp (b * (t - t₀))` is nonnegative and integrable on `[t₀, T]`, attains
exact equality `f(t) = a + b * (∫ s in t₀..t, f(s) ^ 1) ^ (1 / 1)` at every `t ∈ [t₀, T]`, and
coincides pointwise with the bound of `le_mul_exp_of_le_add_rpow_intervalIntegral` at `p = 1`. -/
theorem cazenaveScialom_p_one_equality_witness {t₀ T a b : ℝ} (ha : 0 ≤ a) :
    (∀ t ∈ Icc t₀ T, 0 ≤ a * Real.exp (b * (t - t₀))) ∧
    IntegrableOn (fun s ↦ (a * Real.exp (b * (s - t₀))) ^ (1 : ℝ)) (Icc t₀ T) volume ∧
    (∀ t ∈ Icc t₀ T,
      a * Real.exp (b * (t - t₀)) =
        a + b * (∫ s in t₀..t, (a * Real.exp (b * (s - t₀))) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) ∧
    (∀ t ∈ Icc t₀ T,
      2 ^ (1 - 1 / (1 : ℝ)) * a *
        Real.exp (2 ^ ((1 : ℝ) - 1) * b ^ (1 : ℝ) * (t - t₀) / 1) =
          a * Real.exp (b * (t - t₀))) := by
  refine ⟨fun t _ ↦ mul_nonneg ha (Real.exp_nonneg _), ?_, ?_, fun _ _ ↦ by simp⟩
  · have hcont : Continuous (fun s : ℝ ↦ a * Real.exp (b * (s - t₀))) := by fun_prop
    simpa only [Real.rpow_one] using hcont.continuousOn.integrableOn_Icc
  · intro t _
    simp only [Real.rpow_one, div_one]
    by_cases hb : b = 0
    · simp [hb]
    · have hderiv : ∀ x ∈ uIcc t₀ t,
          HasDerivAt (fun s ↦ (a / b) * Real.exp (b * (s - t₀)))
            (a * Real.exp (b * (x - t₀))) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun s ↦ b * (s - t₀)) b x := by
          simpa only [mul_one] using ((hasDerivAt_id' x).sub_const t₀).const_mul b
        convert (h1.exp).const_mul (a / b) using 1; field_simp [hb]
      have hcont : Continuous (fun s : ℝ ↦ a * Real.exp (b * (s - t₀))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t₀ t)]
      simp only [sub_self, mul_zero, Real.exp_zero]; field_simp [hb]; ring

/-- **Active positive `p = 2` witness.** On `[0, 1]` with `a = 1`, `b = 1`, `p = 2`, the strictly
growing affine function `f(t) = 1 + t` lies in `L²(0, 1)`, satisfies `f(1) = 2 > 1`, obeys the
Volterra inequality `f(t) ≤ 1 + (∫ s in 0..t, f(s) ^ 2) ^ (1 / 2)` at every `t ∈ [0, 1]`, and
satisfies the resulting Cazenave–Scialom bound `1 + t ≤ 2 ^ (1 / 2) * exp t`. -/
theorem cazenaveScialom_p_two_witness :
    let f : ℝ → ℝ := fun t ↦ 1 + t
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) ∧
    1 < f 1 ∧
    MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 1 + 1 * (∫ s in (0 : ℝ)..t, f s ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 2 ^ (1 - 1 / (2 : ℝ)) * 1 *
      Real.exp (2 ^ ((2 : ℝ) - 1) * (1 : ℝ) ^ (2 : ℝ) * (t - 0) / 2)) := by
  intro f
  have hf_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht ↦ by dsimp only [f]; linarith [ht.1]
  have hfsq_eq : (fun s : ℝ ↦ f s ^ (2 : ℝ)) = fun s ↦ (1 + s) ^ 2 := by
    ext s; dsimp only [f]; norm_cast
  have hfsq_cont : Continuous (fun s : ℝ ↦ f s ^ (2 : ℝ)) := by rw [hfsq_eq]; fun_prop
  have hineq : ∀ t ∈ Icc (0 : ℝ) 1,
      f t ≤ 1 + 1 * (∫ s in (0 : ℝ)..t, f s ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := fun t ht ↦ by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun s ↦ s + s ^ 2 + s ^ 3 / 3) (f x ^ (2 : ℝ)) x := fun x _ ↦ by
      convert (((hasDerivAt_id' x).add (hasDerivAt_pow 2 x)).add
        ((hasDerivAt_pow 3 x).div_const 3)) using 1
      rw [congrFun hfsq_eq x]; norm_num; ring
    have heval : (∫ s in (0 : ℝ)..t, f s ^ (2 : ℝ)) = t + t ^ 2 + t ^ 3 / 3 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hfsq_cont.intervalIntegrable 0 t)]
      ring
    rw [heval, one_mul]
    have ht_sq : t ^ (2 : ℝ) ≤ t + t ^ 2 + t ^ 3 / 3 := by
      have : 0 ≤ t ^ 3 / 3 := div_nonneg (pow_nonneg ht.1 3) (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; linarith [ht.1]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht.1 _) ht_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul ht.1, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hpow
    dsimp only [f]; linarith
  have hmem : MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine (memLp_const (2 : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by dsimp only [f]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (by dsimp only [f]; linarith [ht.1])]; dsimp only [f]; linarith [ht.2]
  exact ⟨hf_nn, by dsimp only [f]; norm_num, hmem, hineq,
    le_mul_exp_of_le_add_rpow_intervalIntegral (by norm_num) zero_le_one zero_le_one
      hf_nn hfsq_cont.continuousOn.integrableOn_Icc hineq⟩

/-- **Hypothesis-sharpness witness for homogeneous uniqueness.** Dropping a.e. nonnegativity from
`cazenaveScialom_ae_eq_zero_of_zero` is false: at `p = 1`, `b = 1` on `(0, 1)`, the constant
function `f(t) = -1` satisfies `f ^ 1 ∈ L¹(0, 1)` and `f(t) ≤ 1 * (∫ s in Ioo 0 t, f(s) ^ 1) ^ 1`
for all `t ∈ (0, 1)`, yet is not a.e. equal to `0` on `(0, 1)`. -/
theorem cazenaveScialom_zero_counterexample_without_nonneg :
    ∃ f : ℝ → ℝ,
      IntegrableOn (fun s ↦ f s ^ (1 : ℝ)) (Ioo (0 : ℝ) 1) volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        f t ≤ 1 * (∫ s in Ioo (0 : ℝ) t, f s ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) ∧
      ¬ (f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0) := by
  refine ⟨fun _ ↦ (-1 : ℝ), by simpa only [Real.rpow_one] using integrableOn_const (by simp),
    ?_, fun hzero ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Real.rpow_one, div_one, one_mul, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1.le]
    linarith [ht.2]
  · have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨fun h ↦ by
      exact (by simp : volume (Ioo (0 : ℝ) 1) ≠ 0) (by simpa using congrArg (· univ) h)⟩
    obtain ⟨_, ht⟩ := (hzero : ∀ᵐ _ ∂volume.restrict (Ioo (0 : ℝ) 1), (-1 : ℝ) = 0).exists
    norm_num at ht

/-- **Active unbounded witness for the norm-form Cazenave–Scialom inequality.** On `(0, 1)` with
`p = 1`, `q = 2`, `a = 1`, `b = 1`, the singular power function `f(t) = t ^ (-1 / 4)` lies in
`L²(0, 1)` but not in `L∞(0, 1)` (strictly separating the norm-form theorem from the pointwise
theorem), exceeds `a = 1` in `L²(0, 1)` norm (`‖f‖_{L²(0, 1)} = √2 > 1`), and satisfies
`‖f‖_{L²(0, t)} ≤ 1 + ‖f‖_{L¹(0, t)}` for every `t ∈ (0, 1)`. -/
theorem cazenaveScialom_norm_unbounded_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ (-(1 / 4 : ℝ))
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ¬ MemLp f ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ENNReal.ofReal 1 < eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) t)) ≤
        ENNReal.ofReal 1 + ENNReal.ofReal 1 * eLpNorm f 1 (volume.restrict (Ioo (0 : ℝ) t))) := by
  intro f
  have hf_meas : Measurable f := measurable_id.pow_const _
  have hlint : ∀ {r t : ℝ}, -1 < r → 0 < t →
      ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ r) = ENNReal.ofReal (t ^ (r + 1) / (r + 1)) := by
    intro r t hr ht
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ r) (Ioo (0 : ℝ) t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)).mono_set Ioo_subset_Ioc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ Real.rpow_nonneg hs.1.le r),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]
  have hl2 : ∀ t : ℝ, 0 < t → eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) t)) =
      ENNReal.ofReal ((2 * t ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ)) := fun t ht ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf_meas.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hc : ∫⁻ s in Ioo (0 : ℝ) t, ‖f s‖ₑ ^ (2 : ℝ) =
        ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) :=
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hs.1.le _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.1.le _) (by norm_num),
          ← Real.rpow_mul hs.1.le]; norm_num
    rw [hc, hlint (by norm_num) ht, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 2; norm_num; ring
  have hl1 : ∀ t : ℝ, 0 < t → eLpNorm f 1 (volume.restrict (Ioo (0 : ℝ) t)) =
      ENNReal.ofReal (4 / 3 * t ^ (3 / 4 : ℝ)) := fun t ht ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable,
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hs.1.le _), hlint (by norm_num) ht]
    congr 1; norm_num; ring
  refine ⟨memLp_iff.mpr (by
    rw [inhmgELpNorm_eq_eLpNorm one_le_two, hl2 1 zero_lt_one]; exact ENNReal.ofReal_lt_top),
    ?_, ?_, ?_⟩
  · intro htop
    let C : ℝ := (eLpNorm f ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).toReal
    have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖f x‖ₑ ≤ ENNReal.ofReal C := by
      have h1 := eNorm_ae_le_eLpNormEssSup f (volume.restrict (Ioo (0 : ℝ) 1))
      rwa [← eLpNorm_exponent_top hf_meas.aestronglyMeasurable,
        ← ENNReal.ofReal_toReal htop.eLpNorm_lt_top.ne] at h1
    let M : ℝ := max C 1 + 1
    have hM_pos : 0 < M := by linarith [le_max_right C 1]
    let δ : ℝ := min (1 / 2) (M ^ (-(4 : ℝ)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
    have : NeZero (volume.restrict (Ioo (0 : ℝ) δ)) := ⟨fun h ↦
      (by simp [hδ_pos] : volume (Ioo (0 : ℝ) δ) ≠ 0) (by simpa using congrArg (· univ) h)⟩
    have hδ_le : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨x, hx, hle⟩ := ((ae_restrict_mem measurableSet_Ioo).and
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hδ_le) le_rfl) hae)).exists
    have hfx_le : x ^ (-(1 / 4 : ℝ)) ≤ C := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _) ▸ hle)
    have hpow := Real.rpow_lt_rpow_of_neg hx.1 (hx.2.trans_le (min_le_right _ _))
      (by norm_num : -(1 / 4 : ℝ) < 0)
    rw [← Real.rpow_mul hM_pos.le, show (-(4 : ℝ)) * (-(1 / 4 : ℝ)) = 1 by norm_num,
      Real.rpow_one] at hpow
    linarith [le_max_left C 1]
  · rw [hl2 1 zero_lt_one, Real.one_rpow, mul_one,
      ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos two_pos _)]
    exact Real.one_lt_rpow one_lt_two (by norm_num)
  · intro t ht
    have ht_nn : 0 ≤ t := ht.1.le
    rw [hl2 t ht.1, hl1 t ht.1, ← ENNReal.ofReal_mul zero_le_one, one_mul,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    let u : ℝ := t ^ (1 / 4 : ℝ)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg ht_nn _
    have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    rw [show (2 * t ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * u by
        rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg ht_nn _), ← Real.rpow_mul ht_nn]
        norm_num [u],
      show t ^ (3 / 4 : ℝ) = u ^ 3 by rw [← Real.rpow_natCast u 3, ← Real.rpow_mul ht_nn]; norm_num]
    nlinarith [sq_nonneg (2 * u - 1), mul_nonneg (sq_nonneg (2 * u - 1)) hu_nn,
      mul_le_mul_of_nonneg_right hsqrt2 hu_nn]

/-- **Hypothesis-sharpness counterexample at `p = q`.** Strict inequality `p < q` cannot be
relaxed to `p = q` in `cazenaveScialom_norm_Ioo`: for every `p ≥ 1` and every `K : ℝ`, the
constant function `f ≡ 1` lies in `L^p(0, 1)` and satisfies the homogeneous norm inequality
`‖f‖_{L^p(0, t)} ≤ 0 + 1 * ‖f‖_{L^p(0, t)}` for all `t ∈ (0, 1)`, yet
`‖f‖_{L^p(0, 1)} = 1 > 0 = K * 0`. -/
theorem cazenaveScialom_norm_counterexample_eq_exp {p : ℝ≥0∞} (hp : 1 ≤ p) (K : ℝ) :
    ∃ f : ℝ → ℝ,
      MemLp f p (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        eLpNorm f p (volume.restrict (Ioo (0 : ℝ) t)) ≤
          ENNReal.ofReal 0 + ENNReal.ofReal 1 * eLpNorm f p (volume.restrict (Ioo (0 : ℝ) t))) ∧
      ¬ eLpNorm f p (volume.restrict (Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal (K * 0) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨fun _ ↦ (1 : ℝ), memLp_const (1 : ℝ), fun _ _ ↦ by simp, ?_⟩
  have hμ : volume.restrict (Ioo (0 : ℝ) 1) ≠ 0 := fun h ↦
    (by simp : volume (Ioo (0 : ℝ) 1) ≠ 0) (by simpa using congrArg (· univ) h)
  rw [eLpNorm_const (1 : ℝ) (zero_lt_one.trans_le hp).ne' hμ, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
    Real.eNorm_eq_ofReal zero_le_one, ENNReal.ofReal_one, mul_zero, ENNReal.ofReal_zero]
  simp

end Witnesses

end MeasureTheory
