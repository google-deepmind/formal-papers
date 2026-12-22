/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import PaperLib.NumberTheory.SmoothNumbers.Dickman

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace Transform and Total Integral of the Dickman--de Bruijn Function

This module formalizes, under standard Lean axioms, the Laplace transform $\widehat{\rho}(s)$ of
the Dickman--de Bruijn function $\rho : \mathbb{R} \to \mathbb{R}$, its differential equation
and $s \to \infty$ asymptotic, Euler's integral representation of harmonic numbers and the
exponential-integral identity for $\gamma$, and the exact evaluation
$\int_0^\infty \rho(u)\,\mathrm{d}u = e^\gamma$:
* global exponential-tail upper bounds $\rho(u) \le \exp(-c u)$ for $c \ge 0$ and
  $u \ge \exp(c + 2)$, yielding global integrability of $\rho(u)$, $e^{-s u} \rho(u)$, and
  $u e^{-s u} \rho(u)$ on $(0, \infty)$ for every real parameter $s \in \mathbb{R}$;
* the Laplace transform $\widehat{\rho}(s) = \int_0^\infty e^{-s u} \rho(u)\,\mathrm{d}u$
  (`PaperLib.SmoothNumbers.dickmanLaplace`), its strict positivity and continuity on
  $\mathbb{R}$, its global differentiability on $\mathbb{R}$, the ordinary differential equation
  $\widehat{\rho}'(s) = -\frac{1 - e^{-s}}{s} \widehat{\rho}(s)$ for $s > 0$, and the scaling
  asymptotic $s \widehat{\rho}(s) \to 1$ as $s \to \infty$;
* Euler's integral formula $H_n = \int_0^1 \frac{1 - (1 - t)^n}{t}\,\mathrm{d}t$ for harmonic
  numbers and the exponential-integral identity
  $\int_0^1 \frac{1 - e^{-s}}{s}\,\mathrm{d}s - \int_1^\infty \frac{e^{-s}}{s}\,\mathrm{d}s
  = \gamma$;
* the total integral $\int_0^\infty \rho(u)\,\mathrm{d}u = e^\gamma$, the improper interval limit
  $\int_0^B \rho(u)\,\mathrm{d}u \to e^\gamma$ as $B \to \infty$, and the strict finite-horizon
  bound $\int_0^B \rho(u)\,\mathrm{d}u < e^\gamma$ for every $B \in \mathbb{R}$.

## Main definitions

- `PaperLib.SmoothNumbers.dickmanLaplace`: the Laplace transform
  $\widehat{\rho}(s) = \int_0^\infty e^{-s u} \rho(u)\,\mathrm{d}u$ of the Dickman--de Bruijn
  function.

## Main results

- `PaperLib.SmoothNumbers.dickmanRho_le_exp_neg_mul`,
  `PaperLib.SmoothNumbers.dickmanRho_integrableOn_Ioi`,
  `PaperLib.SmoothNumbers.integrableOn_dickmanRho_Ici`,
  `PaperLib.SmoothNumbers.integrableOn_exp_neg_mul_dickmanRho_Ioi`,
  `PaperLib.SmoothNumbers.integrableOn_mul_exp_neg_mul_dickmanRho_Ioi`: linear-exponential tail
  bounds and global integrability of $\rho$ and its Laplace integrands on $(0, \infty)$ and
  $[0, \infty)$.
- `PaperLib.SmoothNumbers.dickmanLaplace_pos`, `PaperLib.SmoothNumbers.continuous_dickmanLaplace`:
  strict positivity and continuity of $\widehat{\rho}$ on $\mathbb{R}$.
- `PaperLib.SmoothNumbers.mul_dickmanRho_eq_integral_max`,
  `PaperLib.SmoothNumbers.integral_Ioi_mul_exp_neg_mul_dickmanRho`,
  `PaperLib.SmoothNumbers.differentiableAt_dickmanLaplace`,
  `PaperLib.SmoothNumbers.hasDerivAt_dickmanLaplace`,
  `PaperLib.SmoothNumbers.deriv_dickmanLaplace`,
  `PaperLib.SmoothNumbers.tendsto_mul_dickmanLaplace_atTop`: integral recurrence on $[0, \infty)$,
  differential equation for $\widehat{\rho}$ on $(0, \infty)$, and $s \widehat{\rho}(s) \to 1$ as
  $s \to \infty$.
- `PaperLib.Real.harmonic_eq_integral`,
  `PaperLib.Real.integral_one_sub_exp_neg_div_sub_eq_eulerMascheroniConstant`: Euler's
  harmonic-number integral and the exponential-integral formula for $\gamma$.
- `PaperLib.SmoothNumbers.integral_Ioi_dickmanRho_eq_exp_eulerMascheroniConstant`,
  `PaperLib.SmoothNumbers.integral_Ici_dickmanRho_eq_exp_eulerMascheroniConstant`,
  `PaperLib.SmoothNumbers.dickmanLaplace_zero_eq_exp_eulerMascheroniConstant`,
  `PaperLib.SmoothNumbers.tendsto_intervalIntegral_dickmanRho_atTop`,
  `PaperLib.SmoothNumbers.intervalIntegral_dickmanRho_lt_exp_eulerMascheroniConstant`: total
  integral $e^\gamma$, interval-integral convergence, and strict upper bound at finite cutoffs.

## References

* N. G. de Bruijn, *On the number of positive integers $\le x$ and free of prime factors $> y$*,
  Indag. Math. **13** (1951), 50–60, doi:10.1016/s1385-7258(51)50008-2.
* A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres
  Bordeaux **5** (1993), 411–484, doi:10.5802/jtnb.101.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511618314.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, American Mathematical Society, 2015, doi:10.1090/gsm/163.
* Qiyu Yang, Shengbo Zhao, *An Omega result for partial sums of the Riemann zeta function*,
  arXiv:2609.18938 (2026) (source licensed under CC BY 4.0).

## Tags

Dickman function, Laplace transform, Euler-Mascheroni constant, smooth numbers
-/

public section

namespace PaperLib.SmoothNumbers

/-! ### Integrability of `dickmanRho` and Definition of `dickmanLaplace` -/

section DickmanLaplaceBasic

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-- Linear-exponential tail bound for the Dickman--de Bruijn function: for every $c \ge 0$ and
$u \ge \exp(c + 2)$, $\rho(u) \le \exp(-c u)$. -/
theorem dickmanRho_le_exp_neg_mul {c u : ℝ} (hc : 0 ≤ c) (hu : Real.exp (c + 2) ≤ u) :
    dickmanRho u ≤ Real.exp (-c * u) := by
  have hu1 : 1 ≤ u := (Real.one_le_exp (by linarith)).trans hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlog : c + 2 ≤ Real.log u := by
    rw [← Real.log_exp (c + 2)]
    exact Real.log_le_log (Real.exp_pos _) hu
  refine (dickmanRho_le_exp_neg_mul_log_add_two_mul hu1).trans (Real.exp_le_exp.mpr ?_)
  have hmul : (c + 2) * u ≤ u * Real.log u := by
    nlinarith [mul_le_mul_of_nonneg_right hlog hu0.le]
  linarith

private lemma integrableOn_Ioc_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntegrableOn f (Ioc a b) volume := by
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf.intervalIntegrable a b)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hab)]
    exact integrableOn_empty

private lemma integrableOn_Ioi_of_continuous_of_le_exp_neg {f : ℝ → ℝ}
    (hf : Continuous f) {T : ℝ} (hT : 0 ≤ T)
    (hbd : ∀ u : ℝ, T < u → 0 ≤ f u ∧ f u ≤ Real.exp (-u)) :
    IntegrableOn f (Ioi (0 : ℝ)) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  refine IntegrableOn.union (integrableOn_Ioc_of_continuous hf 0 T) ?_
  refine (integrableOn_exp_neg_Ioi T).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : T < u)
  obtain ⟨hnn, hle⟩ := hbd u hu
  rwa [Real.norm_eq_abs, abs_of_nonneg hnn]

/-- The Dickman--de Bruijn function $\rho$ is integrable on $(0, \infty)$. -/
theorem dickmanRho_integrableOn_Ioi : IntegrableOn dickmanRho (Ioi (0 : ℝ)) volume := by
  refine integrableOn_Ioi_of_continuous_of_le_exp_neg continuous_dickmanRho
    (Real.exp_pos 3).le fun u hu ↦ ⟨dickmanRho_nonneg u, ?_⟩
  have h3 : Real.exp (1 + 2) ≤ u := by
    norm_num
    exact hu.le
  simpa using dickmanRho_le_exp_neg_mul zero_le_one h3

/-- The Dickman--de Bruijn function $\rho$ is integrable on $[0, \infty)$. -/
theorem integrableOn_dickmanRho_Ici : IntegrableOn dickmanRho (Ici (0 : ℝ)) volume :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi dickmanRho_integrableOn_Ioi

/-- For every real $s \in \mathbb{R}$, the Laplace integrand $u \mapsto e^{-s u} \rho(u)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_dickmanRho_Ioi (s : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * dickmanRho u) (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-s * u) * dickmanRho u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_dickmanRho
  refine integrableOn_Ioi_of_continuous_of_le_exp_neg hcont (Real.exp_pos (|s| + 3)).le
    fun u hu ↦ ⟨mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u), ?_⟩
  have hu0 : 0 < u := (Real.exp_pos _).trans hu
  have hrho : dickmanRho u ≤ Real.exp (-(|s| + 1) * u) :=
    dickmanRho_le_exp_neg_mul (by positivity) (by
      have heq : |s| + 1 + 2 = |s| + 3 := by ring
      rw [heq]
      exact hu.le)
  have hexp : Real.exp (-s * u) ≤ Real.exp (|s| * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs s) hu0.le)
  calc
    Real.exp (-s * u) * dickmanRho u
      ≤ Real.exp (|s| * u) * Real.exp (-(|s| + 1) * u) :=
        mul_le_mul hexp hrho (dickmanRho_nonneg u) (Real.exp_pos _).le
    _ = Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- For every real $s \in \mathbb{R}$, the weighted Laplace integrand
$u \mapsto u e^{-s u} \rho(u)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_mul_exp_neg_mul_dickmanRho_Ioi (s : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u) * dickmanRho u) (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun u : ℝ ↦ u * Real.exp (-s * u) * dickmanRho u) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      continuous_dickmanRho
  refine integrableOn_Ioi_of_continuous_of_le_exp_neg hcont (Real.exp_pos (|s| + 4)).le
    fun u hu ↦ ?_
  have hu0 : 0 < u := (Real.exp_pos _).trans hu
  refine ⟨mul_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le) (dickmanRho_nonneg u), ?_⟩
  have hrho : dickmanRho u ≤ Real.exp (-(|s| + 2) * u) :=
    dickmanRho_le_exp_neg_mul (by positivity) (by
      have heq : |s| + 2 + 2 = |s| + 4 := by ring
      rw [heq]
      exact hu.le)
  have hexp : Real.exp (-s * u) ≤ Real.exp (|s| * u) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs s) hu0.le)
  have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc
    u * Real.exp (-s * u) * dickmanRho u
      ≤ (Real.exp u * Real.exp (|s| * u)) * Real.exp (-(|s| + 2) * u) :=
        mul_le_mul (mul_le_mul hu_exp hexp (Real.exp_pos _).le (Real.exp_pos _).le) hrho
          (dickmanRho_nonneg u) (by positivity)
    _ = Real.exp (-u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- The Laplace transform $\widehat{\rho}(s) := \int_0^\infty e^{-s u} \rho(u)\,\mathrm{d}u$ of
the Dickman--de Bruijn function, defined for all real $s \in \mathbb{R}$. -/
noncomputable def dickmanLaplace (s : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * dickmanRho u

/-- Unfolding definition of `PaperLib.SmoothNumbers.dickmanLaplace`. -/
theorem dickmanLaplace_def (s : ℝ) :
    dickmanLaplace s = ∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * dickmanRho u := by
  rfl

/-- At $s = 0$, $\widehat{\rho}(0) = \int_0^\infty \rho(u)\,\mathrm{d}u$. -/
@[simp, grind =]
theorem dickmanLaplace_zero : dickmanLaplace 0 = ∫ u in Ioi (0 : ℝ), dickmanRho u := by
  simp [dickmanLaplace_def]

/-- For every real $s \in \mathbb{R}$, the Laplace transform $\widehat{\rho}(s)$ is strictly
positive. -/
theorem dickmanLaplace_pos (s : ℝ) : 0 < dickmanLaplace s := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-s * u) * dickmanRho u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_dickmanRho
  have hmono : ∫ u in Ioc (0 : ℝ) 1, Real.exp (-s * u) * dickmanRho u ≤ dickmanLaplace s := by
    refine setIntegral_mono_set (integrableOn_exp_neg_mul_dickmanRho_Ioi s) ?_
      (Eventually.of_forall fun u (hu : u ∈ Ioc (0 : ℝ) 1) ↦ hu.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    exact mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u)
  have hpos : 0 < ∫ u in (0 : ℝ)..1, Real.exp (-s * u) * dickmanRho u :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun u _ ↦ mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg u))
      ⟨1, ⟨zero_le_one, le_rfl⟩, mul_pos (Real.exp_pos _) (dickmanRho_pos 1)⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at hpos
  exact hpos.trans_le hmono

/-- The Laplace transform $\widehat{\rho}$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_dickmanLaplace : Continuous dickmanLaplace := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hcont_on : ContinuousOn dickmanLaplace (Ici (s₀ - 1)) := by
    refine continuousOn_of_dominated
      (bound := fun u ↦ Real.exp (-(s₀ - 1) * u) * dickmanRho u) ?_ ?_
      (integrableOn_exp_neg_mul_dickmanRho_Ioi (s₀ - 1)) ?_
    · intro s _
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_dickmanRho).aestronglyMeasurable
    · intro s (hs : s₀ - 1 ≤ s)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (dickmanRho_pos u))]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) hu.le))
        (dickmanRho_nonneg u)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul
        continuous_const).continuousOn
  exact hcont_on.continuousAt (Ici_mem_nhds (by linarith))

end DickmanLaplaceBasic

/-! ### Differential Equation and Large-`s` Asymptotic of `dickmanLaplace` -/

section DickmanLaplaceODE

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-- Integral recurrence for the Dickman--de Bruijn function on $[0, \infty)$: for every $u \ge 0$,
$u \rho(u) = \int_{\max(0, u - 1)}^u \rho(t)\,\mathrm{d}t$. -/
theorem mul_dickmanRho_eq_integral_max {u : ℝ} (hu : 0 ≤ u) :
    u * dickmanRho u = ∫ t in max (0 : ℝ) (u - 1)..u, dickmanRho t := by
  by_cases hu1 : u ≤ 1
  · have hmax : max (0 : ℝ) (u - 1) = 0 := max_eq_left (by linarith)
    rw [hmax, dickmanRho_of_le_one hu1, mul_one]
    have hcongr : (∫ t in (0 : ℝ)..u, dickmanRho t) = ∫ _t in (0 : ℝ)..u, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hu] at ht
      exact dickmanRho_of_le_one (ht.2.trans hu1)
    simp [hcongr]
  · have hu1' : 1 ≤ u := le_of_not_ge hu1
    have hmax : max (0 : ℝ) (u - 1) = u - 1 := max_eq_right (by linarith)
    rw [hmax]
    exact mul_dickmanRho_eq_integral hu1'

private lemma intervalIntegral_exp_neg_mul_unit {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ u in t..(t + 1), Real.exp (-s * u) = ((1 - Real.exp (-s)) / s) * Real.exp (-s * t) := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ -Real.exp (-s * u) / s)
    (f' := fun u : ℝ ↦ Real.exp (-s * u))
    (fun u _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
        simpa using (hasDerivAt_id u).const_mul (-s)
      refine ((hd.exp.neg).div_const s).congr_deriv ?_
      field_simp [hs_ne])
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t (t + 1))
  rw [hftc]
  have hexp : Real.exp (-s * (t + 1)) = Real.exp (-s * t) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  field_simp [hs_ne]
  ring

/-- Fubini identity for the weighted Laplace integral of $\rho$: for every $s > 0$,
$\int_0^\infty u e^{-s u} \rho(u)\,\mathrm{d}u = \frac{1 - e^{-s}}{s} \widehat{\rho}(s)$. -/
theorem integral_Ioi_mul_exp_neg_mul_dickmanRho {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-s * u) * dickmanRho u =
      ((1 - Real.exp (-s)) / s) * dickmanLaplace s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ p.2 + 1}
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-s * p.1) * dickmanRho p.2
  let K : ℝ → ℝ → ℝ := fun u t ↦ S.indicator g (u, t)
  have hS_meas : MeasurableSet S :=
    ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst (continuous_snd.add continuous_const))).measurableSet
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (continuous_dickmanRho.comp continuous_snd)
  have hK_meas : Measurable (Function.uncurry K) := hg_cont.measurable.indicator hS_meas
  -- Step 1: evaluate the `u`-slices `u ↦ K u t` for `t > 0`
  have hslice_t_eq : ∀ t : ℝ, 0 < t →
      (fun u : ℝ ↦ K u t) = (Icc t (t + 1)).indicator
        (fun u : ℝ ↦ Real.exp (-s * u) * dickmanRho t) := by
    intro t _
    ext u
    simp [K, S, g, Set.indicator_apply]
  have hslice_t_int : ∀ t : ℝ, 0 < t → Integrable (fun u : ℝ ↦ K u t) μ := by
    intro t ht
    rw [hslice_t_eq t ht, integrable_indicator_iff measurableSet_Icc]
    have hcont_u : Continuous (fun u : ℝ ↦ Real.exp (-s * u) * dickmanRho t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hIcc : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * dickmanRho t) (Icc t (t + 1)) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact integrableOn_Ioc_of_continuous hcont_u t (t + 1)
    exact hIcc.mono_measure Measure.restrict_le_self
  have hslice_t_val : ∀ t : ℝ, 0 < t →
      ∫ u, K u t ∂μ = ((1 - Real.exp (-s)) / s) * (Real.exp (-s * t) * dickmanRho t) := by
    intro t ht
    have hinter : Icc t (t + 1) ∩ Ioi (0 : ℝ) = Icc t (t + 1) :=
      inter_eq_left.mpr fun u hu ↦ ht.trans_le hu.1
    rw [hslice_t_eq t ht, MeasureTheory.integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
      intervalIntegral_exp_neg_mul_unit hs t]
    ring
  -- Step 2: deduce product integrability of `K` on `μ ⊗ μ` via Tonelli
  have hK_nonneg : ∀ u t : ℝ, 0 ≤ K u t := fun u t ↦
    Set.indicator_nonneg (fun p _ ↦ mul_nonneg (Real.exp_pos _).le (dickmanRho_nonneg p.2)) (u, t)
  have hprod_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hslice_t_int t ht
    · refine ((integrableOn_exp_neg_mul_dickmanRho_Ioi s).const_mul
        ((1 - Real.exp (-s)) / s)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnorm : (fun u : ℝ ↦ ‖Function.uncurry K (u, t)‖) = fun u : ℝ ↦ K u t :=
        funext fun u ↦ Real.norm_of_nonneg (hK_nonneg u t)
      rw [hnorm, hslice_t_val t ht]
  -- Step 3: evaluate the `t`-slices `t ↦ K u t` for `u > 0`
  have hslice_u_val : ∀ u : ℝ, 0 < u →
      ∫ t, K u t ∂μ = u * Real.exp (-s * u) * dickmanRho u := by
    intro u hu
    have heq : (fun t : ℝ ↦ K u t) =
        (Icc (u - 1) u).indicator (fun t : ℝ ↦ Real.exp (-s * u) * dickmanRho t) := by
      ext t
      by_cases ht : u - 1 ≤ t ∧ t ≤ u
      · have hs_mem : (u, t) ∈ S := ⟨ht.2, by linarith [ht.1]⟩
        have ht_mem : t ∈ Icc (u - 1) u := ht
        dsimp only [K]
        rw [Set.indicator_of_mem hs_mem, Set.indicator_of_mem ht_mem]
      · have hs_nmem : (u, t) ∉ S := fun hs_mem ↦ ht ⟨by linarith [hs_mem.2], hs_mem.1⟩
        have ht_nmem : t ∉ Icc (u - 1) u := ht
        dsimp only [K]
        rw [Set.indicator_of_notMem hs_nmem, Set.indicator_of_notMem ht_nmem]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc]
    have hinter_int : ∫ t in Icc (u - 1) u ∩ Ioi (0 : ℝ), Real.exp (-s * u) * dickmanRho t =
        ∫ t in Ioc (max (0 : ℝ) (u - 1)) u, Real.exp (-s * u) * dickmanRho t := by
      by_cases hu1 : u ≤ 1
      · have hset : Icc (u - 1) u ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) u := by
          ext t
          simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
        rw [hset, max_eq_left (by linarith : u - 1 ≤ 0)]
      · have hset : Icc (u - 1) u ∩ Ioi (0 : ℝ) = Icc (u - 1) u :=
          inter_eq_left.mpr fun t ht ↦ (by linarith [ht.1] : 0 < t)
        rw [hset, max_eq_right (by linarith : (0 : ℝ) ≤ u - 1), integral_Icc_eq_integral_Ioc]
    rw [hinter_int, ← intervalIntegral.integral_of_le (max_le hu.le (by linarith)),
      intervalIntegral.integral_const_mul, ← mul_dickmanRho_eq_integral_max hu.le]
    ring
  -- Step 4: apply Fubini's theorem to swap the order of integration
  calc
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-s * u) * dickmanRho u
      = ∫ u, (∫ t, K u t ∂μ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact (hslice_u_val u hu).symm
    _ = ∫ t, (∫ u, K u t ∂μ) ∂μ := integral_integral_swap hprod_int
    _ = ∫ t, ((1 - Real.exp (-s)) / s) * (Real.exp (-s * t) * dickmanRho t) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hslice_t_val t ht
    _ = ((1 - Real.exp (-s)) / s) * dickmanLaplace s := by
        rw [MeasureTheory.integral_const_mul, dickmanLaplace_def]

private lemma hasDerivAt_dickmanLaplace_integral (s : ℝ) :
    HasDerivAt dickmanLaplace
      (-(∫ u in Ioi (0 : ℝ), u * Real.exp (-s * u) * dickmanRho u)) s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x u ↦ Real.exp (-x * u) * dickmanRho u
  let F' : ℝ → ℝ → ℝ := fun x u ↦ -(u * Real.exp (-x * u) * dickmanRho u)
  have hmeas_F : ∀ x : ℝ, AEStronglyMeasurable (F x) μ := fun x ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_dickmanRho).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' s) μ :=
    (((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      continuous_dickmanRho).neg).aestronglyMeasurable
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (s - 1) (s + 1)) (F := F) (F' := F')
    (bound := fun u : ℝ ↦ u * Real.exp (-(s - 1) * u) * dickmanRho u)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall hmeas_F)
    (integrableOn_exp_neg_mul_dickmanRho_Ioi s)
    hmeas_F'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) x hx
      dsimp only [F']
      rw [norm_neg, Real.norm_eq_abs,
        abs_of_pos (mul_pos (mul_pos hu (Real.exp_pos _)) (dickmanRho_pos u))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx.1.le) hu.le)) hu.le)
        (dickmanRho_nonneg u))
    (integrableOn_mul_exp_neg_mul_dickmanRho_Ioi (s - 1))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ x _
      have hd : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
        simpa [neg_mul] using ((hasDerivAt_id x).neg).mul_const u
      refine (hd.exp.mul_const (dickmanRho u)).congr_deriv ?_
      dsimp only [F']
      ring)).2
  dsimp only [μ, F, F'] at hmain
  rwa [MeasureTheory.integral_neg, ← funext dickmanLaplace_def] at hmain

/-- For every real $s \in \mathbb{R}$, the Laplace transform $\widehat{\rho}$ is differentiable at
$s$. -/
@[fun_prop]
theorem differentiableAt_dickmanLaplace (s : ℝ) : DifferentiableAt ℝ dickmanLaplace s :=
  (hasDerivAt_dickmanLaplace_integral s).differentiableAt

/-- Differential equation for the Laplace transform of the Dickman--de Bruijn function: for every
$s > 0$, $\widehat{\rho}$ has derivative $-\frac{1 - e^{-s}}{s} \widehat{\rho}(s)$ at $s$. -/
theorem hasDerivAt_dickmanLaplace {s : ℝ} (hs : 0 < s) :
    HasDerivAt dickmanLaplace (-((1 - Real.exp (-s)) / s) * dickmanLaplace s) s := by
  have h := hasDerivAt_dickmanLaplace_integral s
  rw [integral_Ioi_mul_exp_neg_mul_dickmanRho hs, ← neg_mul] at h
  exact h

/-- Derivative formula for the Laplace transform of $\rho$: for every $s > 0$,
$\widehat{\rho}'(s) = -\frac{1 - e^{-s}}{s} \widehat{\rho}(s)$. -/
theorem deriv_dickmanLaplace {s : ℝ} (hs : 0 < s) :
    deriv dickmanLaplace s = -((1 - Real.exp (-s)) / s) * dickmanLaplace s :=
  (hasDerivAt_dickmanLaplace hs).deriv

/-- Large-parameter scaling limit of the Laplace transform of $\rho$:
$\lim_{s \to \infty} s \widehat{\rho}(s) = 1$. -/
theorem tendsto_mul_dickmanLaplace_atTop :
    Tendsto (fun s : ℝ ↦ s * dickmanLaplace s) atTop (𝓝 1) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hlim_int : Tendsto (fun s : ℝ ↦ ∫ v, Real.exp (-v) * dickmanRho (v / s) ∂μ)
      atTop (𝓝 (∫ v, Real.exp (-v) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun v : ℝ ↦ Real.exp (-v)) ?_ ?_ (integrableOn_exp_neg_Ioi 0) ?_
    · exact Eventually.of_forall fun s ↦
        ((Real.continuous_exp.comp continuous_neg).mul
          (continuous_dickmanRho.comp (continuous_id.div_const s))).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (dickmanRho_pos _))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (dickmanRho_le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      have hv0 : Tendsto (fun s : ℝ ↦ v / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hrho : Tendsto (fun s : ℝ ↦ dickmanRho (v / s)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, dickmanRho_zero] using
          continuous_dickmanRho.continuousAt.tendsto.comp hv0
      simpa only [mul_one] using tendsto_const_nhds.mul hrho
  rw [show ∫ v, Real.exp (-v) ∂μ = 1 from integral_exp_neg_Ioi_zero] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hchg := integral_comp_mul_left_Ioi'
    (fun v : ℝ ↦ Real.exp (-v) * dickmanRho (v / s)) 0 hs
  simp only [mul_zero, smul_eq_mul] at hchg
  rw [← hchg, dickmanLaplace_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [mul_div_cancel_left₀ u hs.ne', neg_mul]

end DickmanLaplaceODE

end PaperLib.SmoothNumbers

/-! ### Euler--Mascheroni Exponential Integral Identity -/

namespace PaperLib.Real

section EulerMascheroniIntegral

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

private lemma intervalIntegrable_one_sub_pow_div (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - (1 - t) ^ n) / t) volume 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpoly : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 1
    refine (ih.add hpoly).congr fun t ht ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have ht0 : t ≠ 0 := ht.1.ne'
    field_simp [ht0]
    ring

/-- Euler's integral representation of harmonic numbers: for every $n \in \mathbb{N}$,
$H_n = \int_0^1 \frac{1 - (1 - t)^n}{t}\,\mathrm{d}t$. -/
theorem harmonic_eq_integral (n : ℕ) :
    (harmonic n : ℝ) = ∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ n) / t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcongr : (∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ (n + 1)) / t) =
        ∫ t in (0 : ℝ)..1, ((1 - (1 - t) ^ n) / t + (1 - t) ^ n) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht.1.ne'
      field_simp [ht0]
      ring
    have hpoly_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n) volume 0 1 :=
      ((continuous_const.sub continuous_id).pow n).intervalIntegrable 0 1
    have hpow : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / ((n : ℝ) + 1) := by
      have hsub := integral_comp_sub_left (fun u : ℝ ↦ u ^ n) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_self, sub_zero] at hsub
      rw [hsub, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    rw [harmonic_succ, Rat.cast_add, ih, hcongr,
      intervalIntegral.integral_add (intervalIntegrable_one_sub_pow_div n) hpoly_int, hpow]
    push_cast
    ring

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma norm_one_sub_one_sub_div_pow_div_le_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 - (1 - s / (n : ℝ)) ^ n) / s‖ ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx1 : s / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hs1.trans (by exact_mod_cast hn))
  have hpow_le1 : (1 - s / (n : ℝ)) ^ n ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hx1) (sub_le_self 1 (div_nonneg hs0.le hn_pos.le))
  have hbern : 1 - s ≤ (1 - s / (n : ℝ)) ^ n := by
    have hb := one_sub_mul_le_one_sub_pow hx1 n
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hb
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow_le1) hs0.le)]
  exact (div_le_one hs0).mpr (by linarith)

private lemma one_sub_pow_le_exp_neg {s : ℝ} {n : ℕ} (hs0 : 0 ≤ s) (hsn : s ≤ (n : ℝ)) :
    (1 - s / (n : ℝ)) ^ n ≤ Real.exp (-s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs_zero : s = 0 := le_antisymm (by simpa using hsn) hs0
    simp [hs_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstep : 1 - s / (n : ℝ) ≤ Real.exp (-(s / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-(s / (n : ℝ)))]
    have hnonneg : 0 ≤ 1 - s / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hsn)
    calc
      (1 - s / (n : ℝ)) ^ n ≤ (Real.exp (-(s / (n : ℝ)))) ^ n :=
        pow_le_pow_left₀ hnonneg hstep n
      _ = Real.exp (-s) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp [hn_pos.ne']

private lemma harmonic_sub_log_eq_integrals {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : ℝ) - Real.log (n : ℝ) =
      (∫ s in (0 : ℝ)..1, (1 - (1 - s / (n : ℝ)) ^ n) / s) -
        ∫ s in Ioi (1 : ℝ),
          (Iic (n : ℝ)).indicator (fun s : ℝ ↦ (1 - s / (n : ℝ)) ^ n / s) s := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let fn : ℝ → ℝ := fun s ↦ (1 - (1 - s / (n : ℝ)) ^ n) / s
  have hchg : (harmonic n : ℝ) = ∫ s in (0 : ℝ)..(n : ℝ), fn s := by
    rw [harmonic_eq_integral n]
    have hcomp := inv_smul_integral_comp_div (f := fun t : ℝ ↦ (1 - (1 - t) ^ n) / t)
      (a := (0 : ℝ)) (b := (n : ℝ)) (n : ℝ)
    have hcomp' : (∫ t in (0 : ℝ)..1, (1 - (1 - t) ^ n) / t) =
        ∫ s in (0 : ℝ)..(n : ℝ), (n : ℝ)⁻¹ * ((1 - (1 - s / (n : ℝ)) ^ n) / (s / (n : ℝ))) := by
      simpa only [zero_div, div_self hn_ne, smul_eq_mul,
        intervalIntegral.integral_const_mul] using hcomp.symm
    rw [hcomp']
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [fn]
    rw [inv_mul_eq_div, div_div, div_mul_cancel₀ _ hn_ne]
  have hfn_01 : IntervalIntegrable fn volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (((measurable_const.sub ((measurable_const.sub (measurable_id.div_const
        (n : ℝ))).pow_const n)).div measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact norm_one_sub_one_sub_div_pow_div_le_one hs.1 hs.2 hn
  have hinv_1n : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 1 (n : ℝ) := by
    refine (continuousOn_inv₀.mono ?_).intervalIntegrable
    rw [uIcc_of_le hn1]
    exact fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
  have hpow_1n : IntervalIntegrable (fun s : ℝ ↦ (1 - s / (n : ℝ)) ^ n / s) volume 1 (n : ℝ) := by
    refine (((continuous_const.sub (continuous_id.div_const (n : ℝ))).pow n).continuousOn.div
      continuousOn_id ?_).intervalIntegrable
    rw [uIcc_of_le hn1]
    exact fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'
  have hfn_1n : IntervalIntegrable fn volume 1 (n : ℝ) := by
    refine (hinv_1n.sub hpow_1n).congr fun s _ ↦ ?_
    dsimp only [fn]
    ring
  rw [hchg, ← integral_add_adjacent_intervals hfn_01 hfn_1n]
  have htail : ∫ s in (1 : ℝ)..(n : ℝ), fn s =
      Real.log (n : ℝ) - ∫ s in (1 : ℝ)..(n : ℝ), (1 - s / (n : ℝ)) ^ n / s := by
    have heq : (∫ s in (1 : ℝ)..(n : ℝ), fn s) =
        ∫ s in (1 : ℝ)..(n : ℝ), (s⁻¹ - (1 - s / (n : ℝ)) ^ n / s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [fn]
      ring
    have h0 : (0 : ℝ) ∉ uIcc 1 (n : ℝ) := by
      rw [uIcc_of_le hn1]
      intro hmem
      linarith [hmem.1]
    rw [heq, intervalIntegral.integral_sub hinv_1n hpow_1n, integral_inv h0, div_one]
  have hind : ∫ s in Ioi (1 : ℝ),
      (Iic (n : ℝ)).indicator (fun s : ℝ ↦ (1 - s / (n : ℝ)) ^ n / s) s =
      ∫ s in (1 : ℝ)..(n : ℝ), (1 - s / (n : ℝ)) ^ n / s := by
    rw [setIntegral_indicator measurableSet_Iic, show Ioi (1 : ℝ) ∩ Iic (n : ℝ) = Ioc 1 (n : ℝ)
      from Ioi_inter_Iic, ← intervalIntegral.integral_of_le hn1]
  rw [htail, hind]
  ring

private lemma norm_one_sub_exp_neg_div_le_one {s : ℝ} (hs : 0 < s) :
    ‖(1 - Real.exp (-s)) / s‖ ≤ 1 := by
  have hnn : 0 ≤ 1 - Real.exp (-s) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hs.le)]
  exact (div_le_one hs).mpr (by linarith [Real.add_one_le_exp (-s)])

private lemma integrableOn_one_sub_exp_neg_div_Ioc (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) (Ioc 0 a) volume := by
  by_cases ha : 0 < a
  · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (((measurable_const.sub (Real.measurable_exp.comp measurable_neg)).div
        measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact norm_one_sub_exp_neg_div_le_one hs.1
  · rw [Ioc_eq_empty_of_le (le_of_not_gt ha)]
    exact integrableOn_empty

private lemma integrableOn_exp_neg_div_Ioi_one :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s) / s) (Ioi (1 : ℝ)) volume := by
  refine (integrableOn_exp_neg_Ioi 1).mono'
    (((Real.measurable_exp.comp measurable_neg).div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (zero_lt_one.trans hs))]
  exact div_le_self (Real.exp_pos _).le hs.le

/-- Exponential-integral representation of the Euler--Mascheroni constant:
$\int_0^1 \frac{1 - e^{-s}}{s}\,\mathrm{d}s -
\int_1^\infty \frac{e^{-s}}{s}\,\mathrm{d}s = \gamma$. -/
theorem integral_one_sub_exp_neg_div_sub_eq_eulerMascheroniConstant :
    (∫ s in (0 : ℝ)..1, (1 - Real.exp (-s)) / s) -
        (∫ s in Ioi (1 : ℝ), Real.exp (-s) / s) =
      Real.eulerMascheroniConstant := by
  -- Step 1: pass the `(0, 1]` integral to the limit via dominated convergence
  have hlim1 : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..1, (1 - (1 - s / (n : ℝ)) ^ n) / s)
      atTop (𝓝 (∫ s in (0 : ℝ)..1, (1 - Real.exp (-s)) / s)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_of_dominated_convergence (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      exact (((measurable_const.sub ((measurable_const.sub (measurable_id.div_const
        (n : ℝ))).pow_const n)).div measurable_id).aestronglyMeasurable)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact norm_one_sub_one_sub_div_pow_div_le_one hs.1 hs.2 hn
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have hp : Tendsto (fun n : ℕ ↦ (1 - s / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-s))) := by
        simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-s)
      exact (tendsto_const_nhds.sub hp).div_const s
  -- Step 2: pass the `(1, ∞)` tail integral to the limit via dominated convergence
  have hlim2 : Tendsto (fun n : ℕ ↦ ∫ s in Ioi (1 : ℝ),
      (Iic (n : ℝ)).indicator (fun s : ℝ ↦ (1 - s / (n : ℝ)) ^ n / s) s)
      atTop (𝓝 (∫ s in Ioi (1 : ℝ), Real.exp (-s) / s)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun s : ℝ ↦ Real.exp (-s)) ?_
      (integrableOn_exp_neg_Ioi 1) ?_ ?_
    · intro n
      exact ((((measurable_const.sub (measurable_id.div_const (n : ℝ))).pow_const n).div
        measurable_id).indicator measurableSet_Iic).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      by_cases hsn : s ≤ (n : ℝ)
      · have hs0 : 0 < s := zero_lt_one.trans hs
        have hn_pos : (0 : ℝ) < n := hs0.trans_le hsn
        have hpow_nn : 0 ≤ (1 - s / (n : ℝ)) ^ n :=
          pow_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hsn)) n
        have hnonneg : 0 ≤ (1 - s / (n : ℝ)) ^ n / s := div_nonneg hpow_nn hs0.le
        rw [indicator_of_mem hsn, Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact (div_le_self hpow_nn hs.le).trans (one_sub_pow_le_exp_neg hs0.le hsn)
      · rw [indicator_of_notMem hsn, norm_zero]
        exact (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hp : Tendsto (fun n : ℕ ↦ (1 - s / (n : ℝ)) ^ n / s)
          atTop (𝓝 (Real.exp (-s) / s)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 - s / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-s))) := by
          simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-s)
        exact h1.div_const s
      refine hp.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with n hsn
      exact (indicator_of_mem hsn _).symm
  -- Step 3: match the difference with `H_n - log n → γ`
  have hdiff : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ)) atTop
      (𝓝 ((∫ s in (0 : ℝ)..1, (1 - Real.exp (-s)) / s) -
        ∫ s in Ioi (1 : ℝ), Real.exp (-s) / s)) := by
    refine (hlim1.sub hlim2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (harmonic_sub_log_eq_integrals hn).symm
  exact tendsto_nhds_unique hdiff Real.tendsto_harmonic_sub_log

end EulerMascheroniIntegral

end PaperLib.Real

/-! ### Total Integral `∫_0^∞ ρ(u) du = e^γ` and Finite-Cutoff Strictness -/

namespace PaperLib.SmoothNumbers

section DickmanTotalIntegral

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

private lemma log_dickmanLaplace_eq_of_pos_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log (dickmanLaplace ε) =
      (∫ s in ε..1, (1 - Real.exp (-s)) / s) - ∫ s in Ioi (1 : ℝ), Real.exp (-s) / s := by
  have hstep : ∀ R : ℝ, 1 ≤ R →
      Real.log (dickmanLaplace ε) =
        Real.log (R * dickmanLaplace R) + (∫ s in ε..1, (1 - Real.exp (-s)) / s) -
          ∫ s in (1 : ℝ)..R, Real.exp (-s) / s := by
    intro R hR
    have hεR : ε ≤ R := hε1.trans hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hcont_f : ContinuousOn (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) (Ioi 0) :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn.div
        continuousOn_id fun _ hs ↦ hs.ne'
    have hint_εR : IntervalIntegrable (fun s : ℝ ↦ -((1 - Real.exp (-s)) / s)) volume ε R :=
      ((hcont_f.mono (by rw [uIcc_of_le hεR]; exact fun s hs ↦ hε0.trans_le hs.1)).neg)
        |>.intervalIntegrable
    have hftc := integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.log (dickmanLaplace s))
      (f' := fun s : ℝ ↦ -((1 - Real.exp (-s)) / s))
      (fun s hs ↦ by
        rw [uIcc_of_le hεR] at hs
        have hs0 : 0 < s := hε0.trans_le hs.1
        refine ((hasDerivAt_dickmanLaplace hs0).log (dickmanLaplace_pos s).ne').congr_deriv ?_
        have hne : dickmanLaplace s ≠ 0 := (dickmanLaplace_pos s).ne'
        field_simp [hne])
      hint_εR
    have hint_ε1 : IntervalIntegrable (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) volume ε 1 :=
      (hcont_f.mono (by rw [uIcc_of_le hε1]; exact fun s hs ↦ hε0.trans_le hs.1))
        |>.intervalIntegrable
    have hint_1R : IntervalIntegrable (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) volume 1 R :=
      (hcont_f.mono (by rw [uIcc_of_le hR]; exact fun s hs ↦ zero_lt_one.trans_le hs.1))
        |>.intervalIntegrable
    have hinv_1R : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 1 R :=
      (continuousOn_inv₀.mono (by
        rw [uIcc_of_le hR]
        exact fun s hs ↦ (zero_lt_one.trans_le hs.1).ne')).intervalIntegrable
    have hexp_1R : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) / s) volume 1 R :=
      (((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id (by
        rw [uIcc_of_le hR]
        exact fun s hs ↦ (zero_lt_one.trans_le hs.1).ne'))).intervalIntegrable
    have hsplit_1R : ∫ s in (1 : ℝ)..R, (1 - Real.exp (-s)) / s =
        Real.log R - ∫ s in (1 : ℝ)..R, Real.exp (-s) / s := by
      have heq : (∫ s in (1 : ℝ)..R, (1 - Real.exp (-s)) / s) =
          ∫ s in (1 : ℝ)..R, (s⁻¹ - Real.exp (-s) / s) :=
        intervalIntegral.integral_congr fun s _ ↦ by ring
      have h0 : (0 : ℝ) ∉ uIcc 1 R := by
        rw [uIcc_of_le hR]
        intro hmem
        linarith [hmem.1]
      rw [heq, intervalIntegral.integral_sub hinv_1R hexp_1R, integral_inv h0, div_one]
    rw [intervalIntegral.integral_neg, ← integral_add_adjacent_intervals hint_ε1 hint_1R,
      hsplit_1R] at hftc
    have hlog_mul : Real.log (R * dickmanLaplace R) = Real.log R + Real.log (dickmanLaplace R) :=
      Real.log_mul hR0.ne' (dickmanLaplace_pos R).ne'
    linarith
  have hlim_log : Tendsto (fun R : ℝ ↦ Real.log (R * dickmanLaplace R)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_mul_dickmanLaplace_atTop
  have hlim_tail : Tendsto (fun R : ℝ ↦ ∫ s in (1 : ℝ)..R, Real.exp (-s) / s)
      atTop (𝓝 (∫ s in Ioi (1 : ℝ), Real.exp (-s) / s)) :=
    intervalIntegral_tendsto_integral_Ioi 1 Real.integrableOn_exp_neg_div_Ioi_one tendsto_id
  have hlim_rhs : Tendsto
      (fun R : ℝ ↦ Real.log (R * dickmanLaplace R) + (∫ s in ε..1, (1 - Real.exp (-s)) / s) -
        ∫ s in (1 : ℝ)..R, Real.exp (-s) / s)
      atTop (𝓝 ((∫ s in ε..1, (1 - Real.exp (-s)) / s) -
        ∫ s in Ioi (1 : ℝ), Real.exp (-s) / s)) := by
    simpa only [zero_add] using (hlim_log.add tendsto_const_nhds).sub hlim_tail
  refine tendsto_nhds_unique (tendsto_const_nhds) (hlim_rhs.congr' ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  exact (hstep R hR).symm

/-- Total integral of the Dickman--de Bruijn function on $(0, \infty)$:
$\int_0^\infty \rho(u)\,\mathrm{d}u = e^\gamma$. -/
theorem integral_Ioi_dickmanRho_eq_exp_eulerMascheroniConstant :
    ∫ u in Ioi (0 : ℝ), dickmanRho u = Real.exp Real.eulerMascheroniConstant := by
  have hint_01 : IntervalIntegrable (fun s : ℝ ↦ (1 - Real.exp (-s)) / s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Real.integrableOn_one_sub_exp_neg_div_Ioc 1)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_le1 : ∀ k : ℕ, ε k ≤ 1 := fun k ↦ by
    dsimp [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- Step 1: take `k → ∞` in `log (dickmanLaplace (ε k))`
  have hlim_lhs : Tendsto (fun k : ℕ ↦ Real.log (dickmanLaplace (ε k)))
      atTop (𝓝 (Real.log (dickmanLaplace 0))) :=
    ((Real.continuousAt_log (dickmanLaplace_pos 0).ne').tendsto.comp
      continuous_dickmanLaplace.continuousAt.tendsto).comp hε_lim
  have hlim_head : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..ε k, (1 - Real.exp (-s)) / s)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) hε_lim
    rw [intervalIntegral.integral_of_le (hε_pos k).le]
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) (ε k))
      measure_Ioc_lt_top (C := (1 : ℝ)) fun s hs ↦ Real.norm_one_sub_exp_neg_div_le_one hs.1
    simpa [Real.volume_real_Ioc_of_le (hε_pos k).le] using hbd
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ s in ε k..1, (1 - Real.exp (-s)) / s)
      atTop (𝓝 (∫ s in (0 : ℝ)..1, (1 - Real.exp (-s)) / s)) := by
    have hsub : Tendsto
        (fun k : ℕ ↦ (∫ s in (0 : ℝ)..1, (1 - Real.exp (-s)) / s) -
          ∫ s in (0 : ℝ)..ε k, (1 - Real.exp (-s)) / s)
        atTop (𝓝 (∫ s in (0 : ℝ)..1, (1 - Real.exp (-s)) / s)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim_head
    refine hsub.congr fun k ↦ ?_
    have hadj := integral_add_adjacent_intervals
      (hint_01.mono_set (by
        rw [uIcc_of_le (hε_pos k).le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl (hε_le1 k)))
      (hint_01.mono_set (by
        rw [uIcc_of_le (hε_le1 k), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (hε_pos k).le le_rfl))
    linarith
  -- Step 2: equate `log (dickmanLaplace 0)` with `γ` and exponentiate
  have hlog_eq : Real.log (dickmanLaplace 0) = Real.eulerMascheroniConstant := by
    rw [← Real.integral_one_sub_exp_neg_div_sub_eq_eulerMascheroniConstant]
    refine tendsto_nhds_unique hlim_lhs ((hlim_int.sub tendsto_const_nhds).congr fun k ↦ ?_)
    exact (log_dickmanLaplace_eq_of_pos_le_one (hε_pos k) (hε_le1 k)).symm
  have hexp := congrArg Real.exp hlog_eq
  rwa [Real.exp_log (dickmanLaplace_pos 0), dickmanLaplace_zero] at hexp

/-- Total integral of the Dickman--de Bruijn function on $[0, \infty)$:
$\int_{[0, \infty)} \rho(u)\,\mathrm{d}u = e^\gamma$. -/
theorem integral_Ici_dickmanRho_eq_exp_eulerMascheroniConstant :
    ∫ u in Ici (0 : ℝ), dickmanRho u = Real.exp Real.eulerMascheroniConstant := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_dickmanRho_eq_exp_eulerMascheroniConstant]

/-- Evaluation of `PaperLib.SmoothNumbers.dickmanLaplace` at $s = 0$:
$\widehat{\rho}(0) = e^\gamma$. -/
theorem dickmanLaplace_zero_eq_exp_eulerMascheroniConstant :
    dickmanLaplace 0 = Real.exp Real.eulerMascheroniConstant := by
  rw [dickmanLaplace_zero, integral_Ioi_dickmanRho_eq_exp_eulerMascheroniConstant]

/-- Improper interval-integral convergence for the Dickman--de Bruijn function:
$\lim_{B \to \infty} \int_0^B \rho(u)\,\mathrm{d}u = e^\gamma$. -/
theorem tendsto_intervalIntegral_dickmanRho_atTop :
    Tendsto (fun B : ℝ ↦ ∫ u in (0 : ℝ)..B, dickmanRho u) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  rw [← integral_Ioi_dickmanRho_eq_exp_eulerMascheroniConstant]
  exact intervalIntegral_tendsto_integral_Ioi 0 dickmanRho_integrableOn_Ioi tendsto_id

/-- Strict finite-cutoff upper bound: for every real cutoff $B \in \mathbb{R}$,
$\int_0^B \rho(u)\,\mathrm{d}u < e^\gamma$. -/
theorem intervalIntegral_dickmanRho_lt_exp_eulerMascheroniConstant (B : ℝ) :
    ∫ u in (0 : ℝ)..B, dickmanRho u < Real.exp Real.eulerMascheroniConstant := by
  by_cases hB : B ≤ 0
  · have hnonpos : ∫ u in (0 : ℝ)..B, dickmanRho u ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hB fun u _ ↦ dickmanRho_nonneg u)
    exact hnonpos.trans_lt (Real.exp_pos _)
  · push Not at hB
    have hsplit := intervalIntegral.integral_interval_add_Ioi dickmanRho_integrableOn_Ioi
      (dickmanRho_integrableOn_Ioi.mono_set (Ioi_subset_Ioi hB.le))
    rw [integral_Ioi_dickmanRho_eq_exp_eulerMascheroniConstant] at hsplit
    have hmono : ∫ u in Ioc B (B + 1), dickmanRho u ≤ ∫ u in Ioi B, dickmanRho u := by
      refine setIntegral_mono_set (dickmanRho_integrableOn_Ioi.mono_set (Ioi_subset_Ioi hB.le)) ?_
        (Eventually.of_forall fun u (hu : u ∈ Ioc B (B + 1)) ↦ hu.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact dickmanRho_nonneg u
    have hpos : 0 < ∫ u in B..(B + 1), dickmanRho u :=
      intervalIntegral.integral_pos (by linarith) continuous_dickmanRho.continuousOn
        (fun u _ ↦ dickmanRho_nonneg u) ⟨B, ⟨le_rfl, by linarith⟩, dickmanRho_pos B⟩
    rw [intervalIntegral.integral_of_le (by linarith)] at hpos
    linarith

end DickmanTotalIntegral

end PaperLib.SmoothNumbers
