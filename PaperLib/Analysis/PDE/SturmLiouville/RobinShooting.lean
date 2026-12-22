module

public import PaperLib.Analysis.PDE.SturmLiouville.IntervalSpectrum

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shooting Solution and Ground-State Positivity for 1D Robin Eigenproblems

This module develops the canonical shooting family, boundary characteristic matching functional,
Wronskian monotonicity identity, and ground-state positivity and uniqueness for the
one-dimensional outward-normal Robin eigenvalue problem of
$-d\varphi'' - b\varphi' = \lambda\varphi$ on $[0, \ell]$ ($\ell > 0$, $\sigma > 0$, $d > 0$)
under standard Lean axioms:

1. **Canonical shooting solution and characteristic matching**: `SturmLiouville.robinTrial`
   (solving $L_{d,b,\lambda}\varphi = 0$ with $\varphi(0) = \sigma$, $\varphi'(0) = 1$) and
   `SturmLiouville.robinMatch` ($\varphi_\lambda(\ell) + \sigma\varphi_\lambda'(\ell)$), together
   with positivity at $\lambda = 0$ (`robinMatch_zero_pos`) and alternating signs at the Dirichlet
   eigenvalues (`robinMatch_dirichletEigenval1D`).
2. **Ground-state positivity, Wronskian comparison, and root existence**: strict positivity on
   $[0, \ell]$ of `robinTrial σ d b lam` for $0 < \lambda < \lambda_1^{\mathrm{D}}(\ell, d, b)$
   (`robinTrial_groundState_pos`), uniqueness of the ground-state root in
   $(0, \lambda_1^{\mathrm{D}})$ (`existsUnique_robinMatch_zero_Ioo_groundState`), root existence
   (`exists_robinMatch_zero_Ioo_succ`), endpoint sign parity (`robinTrial_end_mul_pos_succ`), and
   interval Wronskian monotonicity (`robinTrial_wronskian_sub_pos`).

## Main declarations

* `SturmLiouville.robinTrial`, `SturmLiouville.robinTrial_def`,
  `SturmLiouville.robinTrial_apply`, `SturmLiouville.robinTrial_zero`,
  `SturmLiouville.deriv_robinTrial_zero`, `SturmLiouville.contDiff_robinTrial`,
  `SturmLiouville.advDiffOp1D_robinTrial_eq_zero`.
* `SturmLiouville.robinMatch`, `SturmLiouville.robinMatch_def`,
  `SturmLiouville.robinMatch_eq_bc`, `SturmLiouville.robinMatch_zero_pos`,
  `SturmLiouville.robinMatch_dirichletEigenval1D`.
* `SturmLiouville.robinTrial_groundState_pos`,
  `SturmLiouville.robinTrial_end_mul_pos_succ`,
  `SturmLiouville.robinTrial_wronskian_integral`,
  `SturmLiouville.robinTrial_wronskian_end_eq_zero`,
  `SturmLiouville.robinTrial_wronskian_sub_pos`,
  `SturmLiouville.existsUnique_robinMatch_zero_Ioo_groundState`,
  `SturmLiouville.exists_robinMatch_zero_Ioo_succ`.

## References

* Yurij Salmaniw, Alexander P Browning, *Structural identifiability of linear-in-parameter
  parabolic PDEs through auxiliary elliptic operators*, arXiv:2411.17553 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SturmLiouville

/-! ### Private Calculus, Integral, and Mode Helpers -/

private lemma hasDerivAt_rexp_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (r * Real.exp (r * x)) x := by
  simpa only [mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id' x).const_mul r).exp

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := by
  simpa only [mul_one, mul_comm (Real.cos _)] using ((hasDerivAt_id' x).const_mul ω).sin

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-(ω * Real.sin (ω * x))) x := by
  convert ((hasDerivAt_id' x).const_mul ω).cos using 1; simp only [mul_one]; ring

private lemma iteratedDeriv_two_sin_mul (ω x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (ω * t)) x = -(ω ^ 2 * Real.sin (ω * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun t : ℝ ↦ Real.sin (ω * t)) = fun t : ℝ ↦ ω * Real.cos (ω * t) from
      funext fun t ↦ (hasDerivAt_sin_mul ω t).deriv]
  have h : HasDerivAt (fun t : ℝ ↦ ω * Real.cos (ω * t)) (-(ω ^ 2 * Real.sin (ω * x))) x := by
    convert (hasDerivAt_cos_mul ω x).const_mul ω using 1
    generalize Real.sin (ω * x) = s; ring
  exact h.deriv

private lemma hasDerivAt_of_contDiff_two {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    HasDerivAt φ (deriv φ x) x ∧ HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
  refine ⟨(hφ.differentiable (by norm_num) x).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hφ.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt

private lemma intervalIntegral_pos_of_nonnegOn_Icc_of_ne_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hgx₀ : g x₀ ≠ 0) :
    0 < ∫ x in a..b, g x := by
  have hnonneg_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc a b), 0 ≤ g x :=
    Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun x hx ↦
      hg_nonneg x (Set.Ioc_subset_Icc_self hx)
  have hnonneg_int : 0 ≤ ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact MeasureTheory.integral_nonneg_of_ae hnonneg_ae
  refine lt_of_le_of_ne hnonneg_int fun heq ↦ ?_
  have hae : g =ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hnonneg_ae
      (hg_cont.intervalIntegrable a b)).mp heq.symm
  have hIoo : Set.EqOn g 0 (Set.Ioo a b) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      (MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae)
      isOpen_Ioo hg_cont.continuousOn continuousOn_const
  have hIcc : Set.EqOn g 0 (Set.Icc a b) :=
    hIoo.of_subset_closure hg_cont.continuousOn continuousOn_const
      Set.Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  exact hgx₀ (hIcc hx₀)

private lemma hasDerivAt_integratingFactor_energy {d b lam : ℝ} (hd : d ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {s : Set ℝ}
    (hsol : ∀ x ∈ s, advDiffOp1D d b lam φ x = 0) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (fun t : ℝ ↦ d * Real.exp (b * t / d) * φ t * deriv φ t)
      (d * Real.exp (b * x / d) * deriv φ x ^ 2 -
        lam * Real.exp (b * x / d) * φ x ^ 2) x := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiff_two hφ x
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t / d))
      ((b / d) * Real.exp (b * x / d)) x := by
    convert hasDerivAt_rexp_mul (b / d) x using 3 <;> ring
  have h1 : HasDerivAt (fun t : ℝ ↦ d * Real.exp (b * t / d) * φ t)
      (b * Real.exp (b * x / d) * φ x + d * Real.exp (b * x / d) * deriv φ x) x := by
    convert (hexp.const_mul d).fun_mul hd1 using 1; field_simp [hd]
  have hode := hsol x hx; rw [advDiffOp1D_apply] at hode
  have hsub : d * iteratedDeriv 2 φ x + b * deriv φ x = -lam * φ x := by linarith
  convert h1.fun_mul hd2 using 1
  calc
    d * Real.exp (b * x / d) * deriv φ x ^ 2 - lam * Real.exp (b * x / d) * φ x ^ 2
        = Real.exp (b * x / d) * φ x * (-lam * φ x) +
            d * Real.exp (b * x / d) * deriv φ x ^ 2 := by ring
    _ = Real.exp (b * x / d) * φ x * (d * iteratedDeriv 2 φ x + b * deriv φ x) +
          d * Real.exp (b * x / d) * deriv φ x ^ 2 := by rw [hsub]
    _ = (b * Real.exp (b * x / d) * φ x + d * Real.exp (b * x / d) * deriv φ x) * deriv φ x +
          d * Real.exp (b * x / d) * φ x * iteratedDeriv 2 φ x := by ring

private def modeCos (μ x : ℝ) : ℝ :=
  if 0 ≤ μ then Real.cos (Real.sqrt μ * x) else Real.cosh (Real.sqrt (-μ) * x)

private def modeSin (μ x : ℝ) : ℝ :=
  if 0 < μ then Real.sin (Real.sqrt μ * x) / Real.sqrt μ
  else if μ = 0 then x
  else Real.sinh (Real.sqrt (-μ) * x) / Real.sqrt (-μ)

private lemma hasDerivAt_modeCos (μ x : ℝ) :
    HasDerivAt (modeCos μ) (-μ * modeSin μ x) x := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · have hfn : modeCos μ = fun t : ℝ ↦ Real.cos (Real.sqrt μ * t) :=
      funext fun _ ↦ ite_eq_left hμ.le
    rw [hfn, modeSin, ite_eq_left hμ]
    convert hasDerivAt_cos_mul (Real.sqrt μ) x using 1
    field_simp [(Real.sqrt_pos.mpr hμ).ne']
    rw [Real.sq_sqrt hμ.le]
  · have hfn : modeCos 0 = fun _ : ℝ ↦ (1 : ℝ) := by ext t; simp [modeCos]
    rw [hfn, neg_zero, zero_mul]; exact hasDerivAt_const x 1
  · have hfn : modeCos μ = fun t : ℝ ↦ Real.cosh (Real.sqrt (-μ) * t) :=
      funext fun _ ↦ ite_eq_right (not_le.mpr hμ)
    have hneg : 0 < -μ := neg_pos.mpr hμ
    rw [hfn, modeSin, ite_eq_right (not_lt.mpr hμ.le), ite_eq_right hμ.ne]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-μ) * t) (Real.sqrt (-μ)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (Real.sqrt (-μ))
    convert hlin.cosh using 1
    field_simp [(Real.sqrt_pos.mpr hneg).ne']
    rw [Real.sq_sqrt hneg.le]; ring

private lemma hasDerivAt_modeSin (μ x : ℝ) :
    HasDerivAt (modeSin μ) (modeCos μ x) x := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · have hfn : modeSin μ = fun t : ℝ ↦ Real.sin (Real.sqrt μ * t) / Real.sqrt μ :=
      funext fun _ ↦ ite_eq_left hμ
    rw [hfn, modeCos, ite_eq_left hμ.le]
    convert (hasDerivAt_sin_mul (Real.sqrt μ) x).div_const (Real.sqrt μ) using 1
    field_simp [(Real.sqrt_pos.mpr hμ).ne']
  · have hfn : modeSin 0 = id := by ext t; simp [modeSin]
    rw [hfn, modeCos, ite_eq_left le_rfl, Real.sqrt_zero, zero_mul, Real.cos_zero]
    exact hasDerivAt_id x
  · have hfn : modeSin μ = fun t : ℝ ↦ Real.sinh (Real.sqrt (-μ) * t) / Real.sqrt (-μ) :=
      funext fun _ ↦ (ite_eq_right (not_lt.mpr hμ.le)).trans (ite_eq_right hμ.ne)
    have hneg : 0 < -μ := neg_pos.mpr hμ
    rw [hfn, modeCos, ite_eq_right (not_le.mpr hμ)]
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-μ) * t) (Real.sqrt (-μ)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (Real.sqrt (-μ))
    convert hlin.sinh.div_const (Real.sqrt (-μ)) using 1
    field_simp [(Real.sqrt_pos.mpr hneg).ne']

private lemma contDiff_modeCos (μ : ℝ) : ContDiff ℝ 2 (modeCos μ) := by
  by_cases hμ : 0 ≤ μ
  · rw [show modeCos μ = fun t : ℝ ↦ Real.cos (Real.sqrt μ * t) from
      funext fun _ ↦ ite_eq_left hμ]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · rw [show modeCos μ = fun t : ℝ ↦ Real.cosh (Real.sqrt (-μ) * t) from
      funext fun _ ↦ ite_eq_right hμ]
    exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_modeSin (μ : ℝ) : ContDiff ℝ 2 (modeSin μ) := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [show modeSin μ = fun t : ℝ ↦ Real.sin (Real.sqrt μ * t) / Real.sqrt μ from
      funext fun _ ↦ ite_eq_left hμ]
    exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  · rw [show modeSin 0 = id from by ext t; simp [modeSin]]; exact contDiff_id
  · rw [show modeSin μ = fun t : ℝ ↦ Real.sinh (Real.sqrt (-μ) * t) / Real.sqrt (-μ) from
      funext fun _ ↦ (ite_eq_right (not_lt.mpr hμ.le)).trans (ite_eq_right hμ.ne)]
    exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _

private lemma tendsto_slope_sqrt {g : ℝ → ℝ} (hg : HasDerivAt g 1 0) (hg0 : g 0 = 0) (x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ g (Real.sqrt t * x) / Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, hg0, zero_div]; exact tendsto_const_nhds
  · have hslope := hg.tendsto_slope_zero; simp only [sub_zero, hg0] at hslope
    have hsqrt_tend : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt t * x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          convert (Real.continuous_sqrt.continuousWithinAt.mul_const x).tendsto using 1
          simp)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
          mul_ne_zero (Real.sqrt_pos.mpr ht).ne' hx)
    have hmul := (hslope.comp hsqrt_tend).const_mul x; rw [mul_one] at hmul
    refine hmul.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    dsimp only [Function.comp_apply]; simp only [smul_eq_mul, zero_add]; field_simp [hs, hx]

private lemma continuous_modeCos (x : ℝ) : Continuous (fun μ : ℝ ↦ modeCos μ x) :=
  continuous_if_le continuous_const continuous_id
    (Real.continuous_cos.comp (Real.continuous_sqrt.mul continuous_const)).continuousOn
    (Real.continuous_cosh.comp
      ((Real.continuous_sqrt.comp continuous_neg).mul continuous_const)).continuousOn
    fun μ hμ ↦ by rw [← hμ]; simp

private lemma continuous_modeSin (x : ℝ) : Continuous (fun μ : ℝ ↦ modeSin μ x) := by
  rw [continuous_iff_continuousAt]
  intro μ
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · refine ((Real.continuous_sin.comp (Real.continuous_sqrt.mul
      (continuous_const : Continuous fun _ : ℝ ↦ x))).continuousAt.div
      Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hμ).ne').congr
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hμ)
        fun t (ht : 0 < t) ↦ (ite_eq_left ht).symm)
  · refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, show modeSin 0 x = x from by simp [modeSin]]
      have hneg : Filter.Tendsto (fun t : ℝ ↦ -t)
          (nhdsWithin 0 (Set.Iio 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ neg_pos.mpr ht)
        simpa only [neg_zero] using
          (continuous_neg (G := ℝ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
      have hsinh : HasDerivAt Real.sinh 1 0 := by
        simpa only [Real.cosh_zero] using Real.hasDerivAt_sinh 0
      refine ((tendsto_slope_sqrt hsinh Real.sinh_zero x).comp hneg).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t < 0) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [modeSin, ite_eq_right (not_lt.mpr ht.le), ite_eq_right ht.ne]
    · rw [ContinuousWithinAt, show modeSin 0 x = x from by simp [modeSin]]
      have hsin : HasDerivAt Real.sin 1 0 := by
        simpa only [Real.cos_zero] using Real.hasDerivAt_sin 0
      refine (tendsto_slope_sqrt hsin Real.sin_zero x).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin
          fun t (ht : 0 < t) ↦ (ite_eq_left ht).symm)
  · refine ((Real.continuous_sinh.comp ((Real.continuous_sqrt.comp continuous_neg).mul
      (continuous_const : Continuous fun _ : ℝ ↦ x))).continuousAt.div
      (Real.continuous_sqrt.comp continuous_neg).continuousAt
      (Real.sqrt_pos.mpr (neg_pos.mpr hμ)).ne').congr
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hμ) fun t (ht : t < 0) ↦
        ((ite_eq_right (not_lt.mpr ht.le)).trans (ite_eq_right ht.ne)).symm)

private lemma modeCos_sq_add_mul_modeSin_sq (μ x : ℝ) :
    modeCos μ x ^ 2 + μ * modeSin μ x ^ 2 = 1 := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [modeCos, ite_eq_left hμ.le, modeSin, ite_eq_left hμ, div_pow, Real.sq_sqrt hμ.le,
      mul_div_cancel₀ _ hμ.ne', Real.cos_sq_add_sin_sq]
  · simp [modeCos]
  · have hneg : 0 < -μ := neg_pos.mpr hμ
    rw [modeCos, ite_eq_right (not_le.mpr hμ), modeSin, ite_eq_right (not_lt.mpr hμ.le),
      ite_eq_right hμ.ne, div_pow, Real.sq_sqrt hneg.le]
    have hmul : μ * (Real.sinh (Real.sqrt (-μ) * x) ^ 2 / (-μ)) =
        -(Real.sinh (Real.sqrt (-μ) * x) ^ 2) := by field_simp [hμ.ne]
    rw [hmul]; exact Real.cosh_sq_sub_sinh_sq _

private def robinTrialGauge (σ d b lam x : ℝ) : ℝ :=
  let μ := lam / d - b ^ 2 / (4 * d ^ 2)
  σ * modeCos μ x + (1 + σ * b / (2 * d)) * modeSin μ x

private lemma deriv_robinTrialGauge (σ d b lam x : ℝ) :
    let μ := lam / d - b ^ 2 / (4 * d ^ 2)
    deriv (robinTrialGauge σ d b lam) x =
      -μ * σ * modeSin μ x + (1 + σ * b / (2 * d)) * modeCos μ x := by
  set μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  have h := ((hasDerivAt_modeCos μ x).const_mul σ).fun_add
    ((hasDerivAt_modeSin μ x).const_mul (1 + σ * b / (2 * d)))
  have hval : σ * (-μ * modeSin μ x) + (1 + σ * b / (2 * d)) * modeCos μ x =
      -μ * σ * modeSin μ x + (1 + σ * b / (2 * d)) * modeCos μ x := by ring
  exact (hval ▸ h).deriv

private lemma robinTrialGauge_smooth_and_id2 (σ d b lam : ℝ) :
    ContDiff ℝ 2 (robinTrialGauge σ d b lam) ∧
      ∀ x : ℝ, iteratedDeriv 2 (robinTrialGauge σ d b lam) x =
        -(lam / d - b ^ 2 / (4 * d ^ 2)) * robinTrialGauge σ d b lam x := by
  set μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  refine ⟨(contDiff_const.mul (contDiff_modeCos μ)).add
    (contDiff_const.mul (contDiff_modeSin μ)), fun x ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_robinTrialGauge σ d b lam)]
  have h2 : HasDerivAt
      (fun t : ℝ ↦ -μ * σ * modeSin μ t + (1 + σ * b / (2 * d)) * modeCos μ t)
      (-μ * σ * modeCos μ x + (1 + σ * b / (2 * d)) * (-μ * modeSin μ x)) x :=
    ((hasDerivAt_modeSin μ x).const_mul (-μ * σ)).fun_add
      ((hasDerivAt_modeCos μ x).const_mul (1 + σ * b / (2 * d)))
  rw [h2.deriv]; dsimp only [robinTrialGauge]; ring

private lemma robinTrialGauge_zero (σ d b lam : ℝ) :
    robinTrialGauge σ d b lam 0 = σ := by
  simp [robinTrialGauge, modeCos, modeSin]

/-! ### 1. Shooting Trial Solution and Outward-Normal Characteristic Matching -/

/-- Canonical trial solution of $-d\varphi'' - b\varphi' = \lambda\varphi$ satisfying
$\varphi(0) = \sigma$ and $\varphi'(0) = 1$, hence $\varphi(0) - \sigma\varphi'(0) = 0$. -/
def robinTrial (σ d b lam x : ℝ) : ℝ :=
  let μ := lam / d - b ^ 2 / (4 * d ^ 2)
  Real.exp (-(b * x / (2 * d))) *
    (σ * (if 0 ≤ μ then Real.cos (Real.sqrt μ * x) else Real.cosh (Real.sqrt (-μ) * x)) +
      (1 + σ * b / (2 * d)) *
        (if 0 < μ then Real.sin (Real.sqrt μ * x) / Real.sqrt μ
         else if μ = 0 then x
         else Real.sinh (Real.sqrt (-μ) * x) / Real.sqrt (-μ)))

/-- Function-level definitional unfolding of `robinTrial`. -/
theorem robinTrial_def (σ d b lam : ℝ) :
    robinTrial σ d b lam = fun x ↦
      let μ := lam / d - b ^ 2 / (4 * d ^ 2)
      Real.exp (-(b * x / (2 * d))) *
        (σ * (if 0 ≤ μ then Real.cos (Real.sqrt μ * x) else Real.cosh (Real.sqrt (-μ) * x)) +
          (1 + σ * b / (2 * d)) *
            (if 0 < μ then Real.sin (Real.sqrt μ * x) / Real.sqrt μ
             else if μ = 0 then x
             else Real.sinh (Real.sqrt (-μ) * x) / Real.sqrt (-μ))) := by
  rfl

/-- Pointwise evaluation of `robinTrial`. -/
theorem robinTrial_apply (σ d b lam x : ℝ) :
    robinTrial σ d b lam x =
      let μ := lam / d - b ^ 2 / (4 * d ^ 2)
      Real.exp (-(b * x / (2 * d))) *
        (σ * (if 0 ≤ μ then Real.cos (Real.sqrt μ * x) else Real.cosh (Real.sqrt (-μ) * x)) +
          (1 + σ * b / (2 * d)) *
            (if 0 < μ then Real.sin (Real.sqrt μ * x) / Real.sqrt μ
             else if μ = 0 then x
             else Real.sinh (Real.sqrt (-μ) * x) / Real.sqrt (-μ))) := by
  rfl

private lemma robinTrial_eq_gauge (σ d b lam x : ℝ) :
    robinTrial σ d b lam x = liouvilleGaugeInv d b (robinTrialGauge σ d b lam) x := by
  rw [robinTrial_apply, liouvilleGaugeInv_apply]; rfl

private lemma deriv_robinTrial {σ d b lam : ℝ} (hd : d ≠ 0) (x : ℝ) :
    deriv (robinTrial σ d b lam) x =
      Real.exp (-(b * x / (2 * d))) *
        (modeCos (lam / d - b ^ 2 / (4 * d ^ 2)) x -
          ((lam / d) * σ + b / (2 * d)) * modeSin (lam / d - b ^ 2 / (4 * d ^ 2)) x) := by
  set μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  have hg :=
    ((robinTrialGauge_smooth_and_id2 σ d b lam).1.differentiable (by norm_num) x).hasDerivAt
  have hderiv := (hasDerivAt_liouvilleGaugeInv (b := b) hd hg).deriv
  have hfn : robinTrial σ d b lam = liouvilleGaugeInv d b (robinTrialGauge σ d b lam) :=
    funext (robinTrial_eq_gauge σ d b lam)
  rw [hfn, hderiv, deriv_robinTrialGauge]; dsimp only [robinTrialGauge, μ]
  generalize modeCos (lam / d - b ^ 2 / (4 * d ^ 2)) x = c
  generalize modeSin (lam / d - b ^ 2 / (4 * d ^ 2)) x = s
  field_simp [hd]; ring

/-- Value of `robinTrial` at $x = 0$: $\varphi_\lambda(0) = \sigma$. -/
@[simp, grind =]
theorem robinTrial_zero (σ d b lam : ℝ) : robinTrial σ d b lam 0 = σ := by
  rw [robinTrial_eq_gauge, liouvilleGaugeInv_apply, robinTrialGauge_zero]; simp

/-- Derivative of `robinTrial` at $x = 0$: $\varphi_\lambda'(0) = 1$ (valid for all
$d \in \mathbb{R}$, with `d = 0` giving `fun x ↦ σ + x`). -/
@[simp, grind =]
theorem deriv_robinTrial_zero (σ d b lam : ℝ) : deriv (robinTrial σ d b lam) 0 = 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hfn : robinTrial σ 0 b lam = fun x : ℝ ↦ σ + x := by
      ext x; simp [robinTrial_apply]
    rw [hfn]
    simpa only [zero_add] using ((hasDerivAt_id' (0 : ℝ)).const_add σ).deriv
  · rw [deriv_robinTrial hd 0]; simp [modeCos, modeSin]

/-- Global $C^2(\mathbb{R})$ regularity of `robinTrial σ d b lam`. -/
theorem contDiff_robinTrial (σ d b lam : ℝ) : ContDiff ℝ 2 (robinTrial σ d b lam) := by
  have hfn : robinTrial σ d b lam = liouvilleGaugeInv d b (robinTrialGauge σ d b lam) :=
    funext (robinTrial_eq_gauge σ d b lam)
  rw [hfn]
  exact contDiff_liouvilleGaugeInv (robinTrialGauge_smooth_and_id2 σ d b lam).1 d b

/-- Pointwise differential equation $d\varphi_\lambda'' + b\varphi_\lambda' + \lambda\varphi_\lambda
= 0$ on $\mathbb{R}$ for `robinTrial σ d b lam` whenever $d \neq 0$. -/
theorem advDiffOp1D_robinTrial_eq_zero {σ d b lam : ℝ} (hd : d ≠ 0) (x : ℝ) :
    advDiffOp1D d b lam (robinTrial σ d b lam) x = 0 := by
  obtain ⟨_, hid2⟩ := robinTrialGauge_smooth_and_id2 σ d b lam
  have hsmooth := contDiff_robinTrial σ d b lam
  have hred := (advDiffOp1D_eq_zero_iff_liouvilleGauge (b := b) (lam := lam)
    hd hsmooth.contDiffAt (x := x)).mpr
  have hgauge_eq : liouvilleGauge d b (robinTrial σ d b lam) = robinTrialGauge σ d b lam := by
    rw [show robinTrial σ d b lam = liouvilleGaugeInv d b (robinTrialGauge σ d b lam) from
      funext (robinTrial_eq_gauge σ d b lam)]
    exact liouvilleGauge_liouvilleGaugeInv d b _
  rw [hgauge_eq, hid2 x] at hred; rw [advDiffOp1D_apply]
  linarith [hred (by ring)]

/-- Outward-normal Robin characteristic matching functional
$M(\lambda) = \varphi_\lambda(\ell) + \sigma\varphi_\lambda'(\ell)$ for `robinTrial`. -/
def robinMatch (ℓ σ d b lam : ℝ) : ℝ :=
  robinTrial σ d b lam ℓ + σ * deriv (robinTrial σ d b lam) ℓ

/-- Function-level definitional unfolding of `robinMatch`. -/
theorem robinMatch_def (ℓ σ d b : ℝ) :
    robinMatch ℓ σ d b = fun lam ↦
      robinTrial σ d b lam ℓ + σ * deriv (robinTrial σ d b lam) ℓ := by
  rfl

/-- Right-endpoint boundary residual identity for `robinMatch`. -/
@[simp, grind =]
theorem robinMatch_eq_bc (ℓ σ d b lam : ℝ) :
    robinMatch ℓ σ d b lam =
      robinTrial σ d b lam ℓ + σ * deriv (robinTrial σ d b lam) ℓ := by
  rfl

private lemma robinMatch_eq_formula (ℓ σ d b lam : ℝ) :
    robinMatch ℓ σ d b lam =
      let μ := lam / d - b ^ 2 / (4 * d ^ 2)
      Real.exp (-(b * ℓ / (2 * d))) *
        (2 * σ * modeCos μ ℓ + (1 - (lam / d) * σ ^ 2) * modeSin μ ℓ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hfn : robinTrial σ 0 b lam = fun x : ℝ ↦ σ + x := by
      ext x; simp [robinTrial_apply]
    have hdℓ : deriv (robinTrial σ 0 b lam) ℓ = 1 := by
      rw [hfn]; simpa only [zero_add] using ((hasDerivAt_id' ℓ).const_add σ).deriv
    rw [robinMatch_eq_bc, hdℓ, hfn]
    simp [modeCos, modeSin]; ring
  · rw [robinMatch_eq_bc, robinTrial_eq_gauge, liouvilleGaugeInv_apply, deriv_robinTrial hd ℓ]
    dsimp only [robinTrialGauge]
    generalize modeCos (lam / d - b ^ 2 / (4 * d ^ 2)) ℓ = c
    generalize modeSin (lam / d - b ^ 2 / (4 * d ^ 2)) ℓ = s
    field_simp [hd]; ring

private lemma continuous_robinMatch (ℓ σ d b : ℝ) : Continuous (robinMatch ℓ σ d b) := by
  rw [show robinMatch ℓ σ d b = fun lam : ℝ ↦
      let μ := lam / d - b ^ 2 / (4 * d ^ 2)
      Real.exp (-(b * ℓ / (2 * d))) *
        (2 * σ * modeCos μ ℓ + (1 - (lam / d) * σ ^ 2) * modeSin μ ℓ) from
      funext (robinMatch_eq_formula ℓ σ d b)]
  have hμ : Continuous (fun lam : ℝ ↦ lam / d - b ^ 2 / (4 * d ^ 2)) :=
    (continuous_id.div_const d).sub continuous_const
  exact continuous_const.mul
    ((continuous_const.mul ((continuous_modeCos ℓ).comp hμ)).add
      ((continuous_const.sub ((continuous_id.div_const d).mul continuous_const)).mul
        ((continuous_modeSin ℓ).comp hμ)))

/-- Strict positivity of `robinMatch ℓ σ d b 0` when $\ell, \sigma, d > 0$. -/
theorem robinMatch_zero_pos {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) :
    0 < robinMatch ℓ σ d b 0 := by
  let φ : ℝ → ℝ := robinTrial σ d b 0
  have hφ_smooth : ContDiff ℝ 2 φ := contDiff_robinTrial σ d b 0
  let F : ℝ → ℝ := fun t ↦ d * Real.exp (b * t / d) * φ t * deriv φ t
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (d * Real.exp (b * x / d) * deriv φ x ^ 2) x :=
    fun x ↦ by
      convert hasDerivAt_integratingFactor_energy hd.ne' hφ_smooth
        (fun t _ ↦ advDiffOp1D_robinTrial_eq_zero hd.ne' t) (Set.mem_univ x) using 1
      ring
  have hF_mono : Monotone F :=
    monotone_of_deriv_nonneg (fun x ↦ (hF_deriv x).differentiableAt) fun x ↦ by
      rw [(hF_deriv x).deriv]; positivity
  have hφ0 : φ 0 = σ := robinTrial_zero σ d b 0
  have hdφ0 : deriv φ 0 = 1 := deriv_robinTrial_zero σ d b 0
  have hF_pos : ∀ x : ℝ, 0 ≤ x → 0 < F x := fun x hx ↦ by
    have hF0 : F 0 = d * σ := by dsimp only [F]; rw [hφ0, hdφ0]; simp
    linarith [hF_mono hx, mul_pos hd hσ]
  have hφℓ_pos : 0 < φ ℓ := by
    by_contra! hle
    have hle0 : 0 ≤ φ 0 := by rw [hφ0]; exact hσ.le
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hℓ.le hφ_smooth.continuous.continuousOn
      ⟨hle, hle0⟩
    have hFc := hF_pos c hc.1; dsimp only [F] at hFc
    rw [hc0, mul_zero, zero_mul] at hFc; exact hFc.false
  have hdφℓ_pos : 0 < deriv φ ℓ := by
    have hFℓ := hF_pos ℓ hℓ.le; dsimp only [F] at hFℓ
    exact pos_of_mul_pos_right hFℓ (mul_pos (mul_pos hd (Real.exp_pos _)) hφℓ_pos).le
  rw [robinMatch_eq_bc]; change 0 < φ ℓ + σ * deriv φ ℓ
  linarith [mul_pos hσ hdφℓ_pos]

/-- Explicit alternating value of `robinMatch` at the Dirichlet eigenvalues
$\lambda_k^{\mathrm{D}}(\ell, d, b)$ ($k \ge 1$). -/
theorem robinMatch_dirichletEigenval1D {ℓ σ d b : ℝ} {k : ℕ}
    (hd : d ≠ 0) (hℓ : 0 < ℓ) (hk : 0 < k) :
    robinMatch ℓ σ d b (dirichletEigenval1D ℓ d b k) =
      Real.exp (-(b * ℓ / (2 * d))) * (2 * σ * (-1 : ℝ) ^ k) := by
  have hμ : dirichletEigenval1D ℓ d b k / d - b ^ 2 / (4 * d ^ 2) =
      (k * Real.pi / ℓ) ^ 2 := by
    rw [dirichletEigenval1D_apply]; field_simp [hd]; ring
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hω : 0 < (k : ℝ) * Real.pi / ℓ := by positivity
  have hcos : modeCos ((k * Real.pi / ℓ) ^ 2) ℓ = (-1 : ℝ) ^ k := by
    rw [modeCos, ite_eq_left (sq_nonneg _), Real.sqrt_sq hω.le,
      div_mul_cancel₀ _ hℓ.ne', Real.cos_nat_mul_pi]
  have hsin : modeSin ((k * Real.pi / ℓ) ^ 2) ℓ = 0 := by
    rw [modeSin, ite_eq_left (sq_pos_of_pos hω), Real.sqrt_sq hω.le,
      div_mul_cancel₀ _ hℓ.ne', Real.sin_nat_mul_pi, zero_div]
  rw [robinMatch_eq_formula]; dsimp only
  rw [hμ, hcos, hsin, mul_zero, add_zero]

/-! ### 2. Wronskian Monotonicity, Ground-State Positivity, and Root Existence -/

private lemma robinMatch_root_in_Ioo {ℓ σ d b a u : ℝ} (hab : a < u)
    {s : ℝ} (hs : s ≠ 0) (ha : 0 < s * robinMatch ℓ σ d b a)
    (hu : s * robinMatch ℓ σ d b u < 0) :
    ∃ μ : ℝ, a < μ ∧ μ < u ∧ robinMatch ℓ σ d b μ = 0 := by
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Icc' hab.le
    (continuous_const.mul (continuous_robinMatch ℓ σ d b)).continuousOn ⟨hu.le, ha.le⟩
  exact ⟨μ, lt_of_le_of_ne hμ_mem.1 (fun h ↦ ha.ne' (h ▸ hμ_eq)),
    lt_of_le_of_ne hμ_mem.2 (fun h ↦ hu.ne (h ▸ hμ_eq)),
    (mul_eq_zero.mp hμ_eq).resolve_left hs⟩

private lemma isSturmLiouvilleSolOn_of_id2 {μ : ℝ} {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hid2 : ∀ x : ℝ, iteratedDeriv 2 y x = -μ * y x) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ μ) y (deriv y) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiff_two hy t
  rw [hid2 t] at hd2
  exact ⟨zero_lt_one, by simpa only [div_one] using hd1.hasDerivWithinAt,
    by simpa only [neg_mul] using hd2.hasDerivWithinAt⟩

private lemma isSturmLiouvilleSolOn_dirichletMode (ℓ : ℝ) (k : ℕ) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (k * Real.pi / ℓ) ^ 2)
      (fun x ↦ Real.sin (k * Real.pi * x / ℓ))
      (deriv fun x ↦ Real.sin (k * Real.pi * x / ℓ)) S := by
  have hfn : (fun x : ℝ ↦ Real.sin (k * Real.pi * x / ℓ)) =
      fun x : ℝ ↦ Real.sin ((k * Real.pi / ℓ) * x) := funext fun x ↦ by ring_nf
  have hcd : ContDiff ℝ 2 (fun x : ℝ ↦ Real.sin (k * Real.pi * x / ℓ)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const ℓ)
  exact isSturmLiouvilleSolOn_of_id2 hcd (fun x ↦ by
    rw [hfn, iteratedDeriv_two_sin_mul]; simp only [mul_div_right_comm]; ring) S

private lemma robinTrialGauge_end_mul_pos {ℓ σ d b lam sgn : ℝ}
    (hσ : 0 < σ) (hd : 0 < d) (hlam : 0 < lam)
    (hmatch : robinMatch ℓ σ d b lam = 0)
    (hsgn : 0 < sgn * modeSin (lam / d - b ^ 2 / (4 * d ^ 2)) ℓ) :
    0 < sgn * robinTrialGauge σ d b lam ℓ := by
  set μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  set c : ℝ := modeCos μ ℓ
  set s : ℝ := modeSin μ ℓ
  set p₀ : ℝ := 1 / σ + b / (2 * d)
  set p₁ : ℝ := 1 / σ - b / (2 * d)
  have hm : 2 * σ * c + (1 - (lam / d) * σ ^ 2) * s = 0 := by
    rw [robinMatch_eq_formula] at hmatch
    exact (mul_eq_zero.mp hmatch).resolve_left (Real.exp_ne_zero _)
  have hc2 : c ^ 2 + μ * s ^ 2 = 1 := modeCos_sq_add_mul_modeSin_sq μ ℓ
  have hsq : (1 - lam / d * σ ^ 2) ^ 2 * s ^ 2 = 4 * σ ^ 2 * c ^ 2 := by
    linear_combination ((1 - lam / d * σ ^ 2) * s - 2 * σ * c) * hm
  have hμs : μ * s ^ 2 = 1 - c ^ 2 := by linarith
  have halg : (p₀ ^ 2 + μ) * (p₁ ^ 2 + μ) =
      (1 - lam / d * σ ^ 2) ^ 2 / σ ^ 4 + (4 / σ ^ 2) * μ := by
    dsimp only [p₀, p₁, μ]; field_simp [hσ.ne', hd.ne']; ring
  have hprod_eq : (p₀ ^ 2 + μ) * (p₁ ^ 2 + μ) * s ^ 2 = 4 / σ ^ 2 := by
    calc (p₀ ^ 2 + μ) * (p₁ ^ 2 + μ) * s ^ 2
        = ((1 - lam / d * σ ^ 2) ^ 2 * s ^ 2) / σ ^ 4 + (4 / σ ^ 2) * (μ * s ^ 2) := by
            rw [halg]; ring
      _ = (4 * σ ^ 2 * c ^ 2) / σ ^ 4 + (4 / σ ^ 2) * (1 - c ^ 2) := by rw [hsq, hμs]
      _ = 4 / σ ^ 2 := by field_simp [hσ.ne']; ring
  have hprod_pos : 0 < (p₀ ^ 2 + μ) * (p₁ ^ 2 + μ) :=
    pos_of_mul_pos_left (hprod_eq ▸ by positivity : 0 < (p₀ ^ 2 + μ) * (p₁ ^ 2 + μ) * s ^ 2)
      (sq_nonneg s)
  have hsum_pos : 0 < (p₀ ^ 2 + μ) + (p₁ ^ 2 + μ) := by
    have hsum : (p₀ ^ 2 + μ) + (p₁ ^ 2 + μ) = 2 / σ ^ 2 + 2 * lam / d := by
      dsimp only [p₀, p₁, μ]; field_simp [hσ.ne', hd.ne']; ring
    rw [hsum]; positivity
  have hp₀_pos : 0 < p₀ ^ 2 + μ := by
    by_contra! hle
    have hp₁ : 0 < p₁ ^ 2 + μ := by linarith
    have hnp : (p₀ ^ 2 + μ) * (p₁ ^ 2 + μ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hp₁.le
    linarith
  have hgauge : (2 / σ ^ 2) * robinTrialGauge σ d b lam ℓ = (p₀ ^ 2 + μ) * s := by
    have hdiff : (2 / σ ^ 2) * (σ * c + (1 + σ * b / (2 * d)) * s) -
        (p₀ ^ 2 + μ) * s = (1 / σ ^ 2) * (2 * σ * c + (1 - lam / d * σ ^ 2) * s) := by
      dsimp only [p₀, μ]; field_simp [hσ.ne', hd.ne']; ring
    rw [hm, mul_zero, sub_eq_zero] at hdiff
    exact hdiff
  have hmul : (2 / σ ^ 2) * (sgn * robinTrialGauge σ d b lam ℓ) =
      (p₀ ^ 2 + μ) * (sgn * s) := by
    calc (2 / σ ^ 2) * (sgn * robinTrialGauge σ d b lam ℓ)
        = sgn * ((2 / σ ^ 2) * robinTrialGauge σ d b lam ℓ) := by ring
      _ = sgn * ((p₀ ^ 2 + μ) * s) := by rw [hgauge]
      _ = (p₀ ^ 2 + μ) * (sgn * s) := by ring
  exact pos_of_mul_pos_right (hmul.symm ▸ mul_pos hp₀_pos hsgn) (by positivity)

private lemma modeSin_pos_of_lt {ℓ μ : ℝ} (hℓ : 0 < ℓ) (hμ : μ < (Real.pi / ℓ) ^ 2) :
    0 < modeSin μ ℓ := by
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · rw [modeSin, ite_eq_left hpos]
    have hsq : Real.sqrt μ < Real.pi / ℓ := (Real.sqrt_lt' (by positivity)).mpr hμ
    have hlt : Real.sqrt μ * ℓ < Real.pi := (lt_div_iff₀ hℓ).mp hsq
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (Real.sqrt_pos.mpr hpos) hℓ) hlt)
      (Real.sqrt_pos.mpr hpos)
  · simp [modeSin, hℓ]
  · rw [modeSin, ite_eq_right (not_lt.mpr hneg.le), ite_eq_right hneg.ne]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hneg)) hℓ))
      (Real.sqrt_pos.mpr (neg_pos.mpr hneg))

private lemma neg_one_pow_mul_modeSin_pos {ℓ μ : ℝ} {n : ℕ} (hℓ : 0 < ℓ)
    (hlo : (((n + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 < μ)
    (hhi : μ < (((n + 2 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2) :
    0 < (-1 : ℝ) ^ (n + 1) * modeSin μ ℓ := by
  have hμ : 0 < μ := (sq_nonneg _).trans_lt hlo
  rw [modeSin, ite_eq_left hμ]
  have hlo' : ((n + 1 : ℕ) : ℝ) * Real.pi < Real.sqrt μ * ℓ :=
    (div_lt_iff₀ hℓ).mp (Real.lt_sqrt_of_sq_lt hlo)
  have hhi' : Real.sqrt μ * ℓ < ((n + 2 : ℕ) : ℝ) * Real.pi :=
    (lt_div_iff₀ hℓ).mp ((Real.sqrt_lt' (by positivity)).mpr hhi)
  set t : ℝ := Real.sqrt μ * ℓ - ((n + 1 : ℕ) : ℝ) * Real.pi
  have ht_pos : 0 < t := sub_pos.mpr hlo'
  have ht_lt : t < Real.pi := by
    have hcast : (((n + 2 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hhi'; linarith
  have hsin : Real.sin (Real.sqrt μ * ℓ) = (-1 : ℝ) ^ (n + 1) * Real.sin t := by
    rw [show Real.sqrt μ * ℓ = t + ((n + 1 : ℕ) : ℝ) * Real.pi by dsimp [t]; ring,
      Real.sin_add_nat_mul_pi]
  rw [hsin, show (-1 : ℝ) ^ (n + 1) * ((-1 : ℝ) ^ (n + 1) * Real.sin t / Real.sqrt μ) =
      (((-1 : ℝ) ^ (n + 1)) ^ 2) * (Real.sin t / Real.sqrt μ) by ring,
    ← pow_mul, mul_comm (n + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt) (Real.sqrt_pos.mpr hμ)

private lemma robinTrialGauge_groundState_pos {ℓ σ d b lam : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) (hlam_pos : 0 < lam)
    (hlam_lt : lam < dirichletEigenval1D ℓ d b 1) (hmatch : robinMatch ℓ σ d b lam = 0) :
    ∀ x ∈ Set.Icc 0 ℓ, 0 < robinTrialGauge σ d b lam x := by
  set μ : ℝ := lam / d - b ^ 2 / (4 * d ^ 2)
  set y : ℝ → ℝ := robinTrialGauge σ d b lam
  obtain ⟨hy_cd, hy_id2⟩ := robinTrialGauge_smooth_and_id2 σ d b lam
  have hy_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ μ) y (deriv y) (Set.Icc 0 ℓ) :=
    isSturmLiouvilleSolOn_of_id2 hy_cd hy_id2 _
  have hμ_lt : μ < (Real.pi / ℓ) ^ 2 := by
    rw [dirichletEigenval1D_apply] at hlam_lt
    dsimp only [μ]; simp only [Nat.cast_one, one_mul] at hlam_lt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith [hlam_lt, show b ^ 2 / (4 * d ^ 2) * d =
      b ^ 2 / (4 * d) by field_simp [hd.ne']]
  have hy0_pos : 0 < y 0 := by dsimp only [y]; rw [robinTrialGauge_zero]; exact hσ
  have hyℓ_pos : 0 < y ℓ := by
    simpa only [one_mul] using robinTrialGauge_end_mul_pos (sgn := 1) hσ hd hlam_pos hmatch
      (by simpa only [one_mul] using modeSin_pos_of_lt hℓ hμ_lt)
  by_contra! hle
  obtain ⟨x₀, hx₀, hyx₀⟩ := hle
  obtain ⟨z₀, hz₀, hyz₀⟩ := intermediate_value_Icc' hx₀.1 hy_cd.continuous.continuousOn
    ⟨hyx₀, hy0_pos.le⟩
  let Z : Set ℝ := {x ∈ Set.Icc 0 ℓ | y x = 0}
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_eq hy_cd.continuous continuous_const)
  have hZ_ne : Z.Nonempty := ⟨z₀, ⟨hz₀.1, hz₀.2.trans hx₀.2⟩, hyz₀⟩
  have hZ_sub : Z ⊆ Set.Icc 0 ℓ := fun _ h ↦ h.1
  let t₁ := sInf Z
  let t₂ := sSup Z
  have ht₁_mem : t₁ ∈ Z := hZ_closed.csInf_mem hZ_ne (bddBelow_Icc.mono hZ_sub)
  have ht₂_mem : t₂ ∈ Z := hZ_closed.csSup_mem hZ_ne (bddAbove_Icc.mono hZ_sub)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ hy0_pos.ne' (h ▸ ht₁_mem.2)
  have ht₂_lt : t₂ < ℓ := lt_of_le_of_ne ht₂_mem.1.2 fun h ↦ hyℓ_pos.ne' (h.symm ▸ ht₂_mem.2)
  have hleft_pos : ∀ x ∈ Set.Ico 0 t₁, 0 < y x := fun x hx ↦ by
    by_contra! hnx
    obtain ⟨w, hw, hyw⟩ := intermediate_value_Icc' hx.1 hy_cd.continuous.continuousOn
      ⟨hnx, hy0_pos.le⟩
    have hw_le : t₁ ≤ w := csInf_le (bddBelow_Icc.mono hZ_sub)
      ⟨⟨hw.1, hw.2.trans hx.2.le |>.trans ht₁_mem.1.2⟩, hyw⟩
    linarith [hw.2, hx.2]
  have hright_pos : ∀ x ∈ Set.Ioc t₂ ℓ, 0 < y x := fun x hx ↦ by
    by_contra! hnx
    obtain ⟨w, hw, hyw⟩ := intermediate_value_Icc hx.2 hy_cd.continuous.continuousOn
      ⟨hnx, hyℓ_pos.le⟩
    have hw_le : w ≤ t₂ := le_csSup (bddAbove_Icc.mono hZ_sub)
      ⟨⟨ht₂_mem.1.1.trans hx.1.le |>.trans hw.1, hw.2⟩, hyw⟩
    linarith [hw.1, hx.1]
  have hy'_ne : ∀ t ∈ Set.Icc 0 ℓ, y t = 0 → deriv y t ≠ 0 := fun t ht hyt ↦
    ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const continuousOn_const hy_sl
      ⟨0, ⟨le_rfl, hℓ.le⟩, hy0_pos.ne'⟩ ht hyt
  rcases eq_or_lt_of_le (csInf_le (bddBelow_Icc.mono hZ_sub) ht₂_mem : t₁ ≤ t₂) with h_eq | h_lt
  · have hmin : IsLocalMin y t₁ := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht₁_pos, h_eq ▸ ht₂_lt⟩) fun x hx ↦ ?_
      rw [ht₁_mem.2]
      rcases lt_trichotomy x t₁ with hlt | rfl | hgt
      · exact (hleft_pos x ⟨hx.1.le, hlt⟩).le
      · exact ht₁_mem.2.ge
      · exact (hright_pos x ⟨h_eq ▸ hgt, hx.2.le⟩).le
    exact hy'_ne t₁ ht₁_mem.1 ht₁_mem.2 hmin.deriv_eq_zero
  · have hy_nontriv : ∃ t ∈ Set.Icc t₁ t₂, y t ≠ 0 := by
      by_contra hall; push Not at hall
      have hdv : HasDerivWithinAt y 0 (Set.Icc t₁ t₂) t₁ :=
        (hasDerivWithinAt_const t₁ (Set.Icc t₁ t₂) (0 : ℝ)).congr (fun s hs ↦ hall s hs)
          (hall t₁ ⟨le_rfl, h_lt.le⟩)
      have hdv' : HasDerivWithinAt y (deriv y t₁) (Set.Icc t₁ t₂) t₁ :=
        (hy_cd.differentiable (by norm_num) t₁).hasDerivAt.hasDerivWithinAt
      have hu := uniqueDiffOn_Icc h_lt t₁ ⟨le_rfl, h_lt.le⟩
      exact hy'_ne t₁ ht₁_mem.1 ht₁_mem.2 ((hdv'.derivWithin hu).symm.trans (hdv.derivWithin hu))
    obtain ⟨t_nz, ht_nz_mem, ht_nz_ne⟩ := hy_nontriv
    have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc 0 ℓ :=
      fun t ht ↦ ⟨ht₁_mem.1.1.trans ht.1, ht.2.trans ht₂_mem.1.2⟩
    have hmode_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (Real.pi / ℓ) ^ 2)
        (fun x ↦ Real.sin (Real.pi * x / ℓ))
        (deriv fun x ↦ Real.sin (Real.pi * x / ℓ)) (Set.Icc t₁ t₂) := by
      simpa only [Nat.cast_one, one_mul] using
        isSturmLiouvilleSolOn_dirichletMode ℓ 1 (Set.Icc t₁ t₂)
    obtain ⟨r, hr, hsin⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q h_lt continuousOn_const
      continuousOn_const continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ hμ_lt.le) (hy_sl.mono hsub) hmode_sl
      ht₁_mem.2 ht₂_mem.2 ⟨t_nz, ht_nz_mem, hμ_lt, ht_nz_ne⟩
    have hr_ioo : r ∈ Set.Ioo 0 ℓ := ⟨ht₁_pos.trans hr.1, hr.2.trans ht₂_lt⟩
    have hpos_sin : 0 < Real.sin (Real.pi * r / ℓ) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hr_ioo.1) hℓ)
        ((div_lt_iff₀ hℓ).mpr (mul_lt_mul_of_pos_left hr_ioo.2 Real.pi_pos))
    exact hpos_sin.ne' hsin

/-- Strict positivity on $[0, \ell]$ of the ground-state outward-normal Robin trial eigenfunction
for $0 < \lambda < \lambda_1^{\mathrm{D}}(\ell, d, b)$ with $\ell, \sigma, d > 0$. -/
theorem robinTrial_groundState_pos {ℓ σ d b lam : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlam_pos : 0 < lam) (hlam_lt : lam < dirichletEigenval1D ℓ d b 1)
    (hmatch : robinMatch ℓ σ d b lam = 0) :
    ∀ x ∈ Set.Icc 0 ℓ, 0 < robinTrial σ d b lam x := fun x hx ↦ by
  rw [robinTrial_eq_gauge, liouvilleGaugeInv_apply]
  exact mul_pos (Real.exp_pos _)
    (robinTrialGauge_groundState_pos hℓ hσ hd hlam_pos hlam_lt hmatch x hx)

/-- Right-endpoint sign parity of `robinTrial` for any matching root in
$(\lambda_{n+1}^{\mathrm{D}}(\ell, d, b), \lambda_{n+2}^{\mathrm{D}}(\ell, d, b))$ when
$\ell, \sigma, d > 0$. -/
theorem robinTrial_end_mul_pos_succ {ℓ σ d b lam : ℝ} {n : ℕ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (hlo : dirichletEigenval1D ℓ d b (n + 1) < lam)
    (hhi : lam < dirichletEigenval1D ℓ d b (n + 2))
    (hmatch : robinMatch ℓ σ d b lam = 0) :
    0 < (-1 : ℝ) ^ (n + 1) * robinTrial σ d b lam ℓ := by
  have hcalc : b ^ 2 / (4 * d ^ 2) * d = b ^ 2 / (4 * d) := by field_simp [hd.ne']
  have hμ_lo : (((n + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 < lam / d - b ^ 2 / (4 * d ^ 2) := by
    rw [dirichletEigenval1D_apply] at hlo
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; linarith
  have hμ_hi : lam / d - b ^ 2 / (4 * d ^ 2) < (((n + 2 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 := by
    rw [dirichletEigenval1D_apply] at hhi
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith
  have hlam_pos : 0 < lam := (dirichletEigenval1D_pos hd hℓ (Nat.succ_pos n)).trans hlo
  have hyℓ := robinTrialGauge_end_mul_pos hσ hd hlam_pos hmatch
    (neg_one_pow_mul_modeSin_pos hℓ hμ_lo hμ_hi)
  rw [robinTrial_eq_gauge, liouvilleGaugeInv_apply]
  calc
    0 < Real.exp (-(b * ℓ / (2 * d))) * ((-1 : ℝ) ^ (n + 1) * robinTrialGauge σ d b lam ℓ) :=
      mul_pos (Real.exp_pos _) hyℓ
    _ = (-1 : ℝ) ^ (n + 1) *
        (Real.exp (-(b * ℓ / (2 * d))) * robinTrialGauge σ d b lam ℓ) := by ring

/-- Weighted Wronskian integral identity for `robinTrial` across any interval $[a, u]$ when
$d \neq 0$. -/
theorem robinTrial_wronskian_integral {σ d b lam₁ lam₂ a u : ℝ} (hd : d ≠ 0) :
    let u₁ := robinTrial σ d b lam₁
    let u₂ := robinTrial σ d b lam₂
    let E : ℝ → ℝ := fun t ↦ Real.exp (b * t / d) *
      TauCeti.scalarWronskian u₁ (deriv u₁) u₂ (deriv u₂) t
    E a - E u = ∫ x in a..u, ((lam₂ - lam₁) / d) * Real.exp (b * x / d) * u₁ x * u₂ x := by
  intro u₁ u₂ E
  have h1 := contDiff_robinTrial σ d b lam₁
  have h2 := contDiff_robinTrial σ d b lam₂
  have hg_cont : Continuous fun x : ℝ ↦
      -((lam₂ - lam₁) / d) * Real.exp (b * x / d) * u₁ x * u₂ x :=
    ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const d))).mul h1.continuous).mul h2.continuous
  have hderiv : ∀ x ∈ Set.uIcc a u,
      HasDerivAt E (-((lam₂ - lam₁) / d) * Real.exp (b * x / d) * u₁ x * u₂ x) x := by
    intro x _
    have hw := hasDerivAt_exp_mul_scalarWronskian (d := d) (b := b) (c := lam₁)
      hd (h1.contDiffAt (x := x)) (h2.contDiffAt (x := x))
    have hode₁ : advDiffOp1D d b lam₁ u₁ x = 0 := advDiffOp1D_robinTrial_eq_zero hd x
    have hode₂ : advDiffOp1D d b lam₁ u₂ x = (lam₁ - lam₂) * u₂ x := by
      have h2x := advDiffOp1D_robinTrial_eq_zero (σ := σ) (d := d) (b := b) (lam := lam₂) hd x
      change advDiffOp1D d b lam₂ u₂ x = 0 at h2x
      rw [advDiffOp1D_apply] at h2x ⊢
      linarith
    convert hw using 1
    rw [hode₁, hode₂]
    field_simp [hd]
    ring
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable a u)
  rw [show E a - E u = -(E u - E a) from by ring, ← hint, ← intervalIntegral.integral_neg]
  congr 1; ext x; ring

/-- Endpoint vanishing of `TauCeti.scalarWronskian` at $x = 0$ and (for roots of `robinMatch` with
$\sigma \neq 0$) at $x = \ell$. -/
theorem robinTrial_wronskian_end_eq_zero {ℓ σ d b lam₁ lam₂ : ℝ} (hσ : σ ≠ 0)
    (hmatch₁ : robinMatch ℓ σ d b lam₁ = 0) (hmatch₂ : robinMatch ℓ σ d b lam₂ = 0) :
    TauCeti.scalarWronskian (robinTrial σ d b lam₁) (deriv (robinTrial σ d b lam₁))
      (robinTrial σ d b lam₂) (deriv (robinTrial σ d b lam₂)) 0 = 0 ∧
      TauCeti.scalarWronskian (robinTrial σ d b lam₁) (deriv (robinTrial σ d b lam₁))
        (robinTrial σ d b lam₂) (deriv (robinTrial σ d b lam₂)) ℓ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.scalarWronskian_apply, robinTrial_zero, robinTrial_zero,
      deriv_robinTrial_zero, deriv_robinTrial_zero]
    ring
  · rw [robinMatch_eq_bc] at hmatch₁ hmatch₂
    rw [TauCeti.scalarWronskian_apply]
    have hmul : σ * (robinTrial σ d b lam₁ ℓ * deriv (robinTrial σ d b lam₂) ℓ -
        deriv (robinTrial σ d b lam₁) ℓ * robinTrial σ d b lam₂ ℓ) = 0 := by
      linear_combination robinTrial σ d b lam₁ ℓ * hmatch₂ - robinTrial σ d b lam₂ ℓ * hmatch₁
    exact (mul_eq_zero.mp hmul).resolve_left hσ

/-- Strict decrease of the weighted Wronskian `E` across $[a, u]$ whenever `lam₁ < lam₂`, $d > 0$,
and the product `robinTrial σ d b lam₁ * robinTrial σ d b lam₂` is nonnegative on $[a, u]$ and
nonzero at some point of $[a, u]$. -/
theorem robinTrial_wronskian_sub_pos {σ d b lam₁ lam₂ a u : ℝ}
    (hd : 0 < d) (hau : a < u) (hlt : lam₁ < lam₂)
    (hnonneg : ∀ x ∈ Set.Icc a u, 0 ≤ robinTrial σ d b lam₁ x * robinTrial σ d b lam₂ x)
    (hne : ∃ x₀ ∈ Set.Icc a u, robinTrial σ d b lam₁ x₀ * robinTrial σ d b lam₂ x₀ ≠ 0) :
    let u₁ := robinTrial σ d b lam₁
    let u₂ := robinTrial σ d b lam₂
    let E : ℝ → ℝ := fun t ↦ Real.exp (b * t / d) *
      TauCeti.scalarWronskian u₁ (deriv u₁) u₂ (deriv u₂) t
    0 < E a - E u := by
  intro u₁ u₂ E
  have hint := robinTrial_wronskian_integral (σ := σ) (d := d) (b := b) (lam₁ := lam₁)
    (lam₂ := lam₂) (a := a) (u := u) hd.ne'
  dsimp only at hint
  rw [hint]
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  have hg_cont : Continuous fun x : ℝ ↦
      ((lam₂ - lam₁) / d) * Real.exp (b * x / d) * u₁ x * u₂ x :=
    ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).div_const d))).mul
      (contDiff_robinTrial σ d b lam₁).continuous).mul
      (contDiff_robinTrial σ d b lam₂).continuous
  have hdiff_pos : 0 < (lam₂ - lam₁) / d := div_pos (sub_pos.mpr hlt) hd
  refine intervalIntegral_pos_of_nonnegOn_Icc_of_ne_zero hau hg_cont (fun x hx ↦ ?_) hx₀ ?_
  · have hprod : ((lam₂ - lam₁) / d) * Real.exp (b * x / d) * u₁ x * u₂ x =
        (((lam₂ - lam₁) / d) * Real.exp (b * x / d)) * (u₁ x * u₂ x) := by ring
    rw [hprod]
    exact mul_nonneg (mul_pos hdiff_pos (Real.exp_pos _)).le (hnonneg x hx)
  · have hprod : ((lam₂ - lam₁) / d) * Real.exp (b * x₀ / d) * u₁ x₀ * u₂ x₀ =
        (((lam₂ - lam₁) / d) * Real.exp (b * x₀ / d)) * (u₁ x₀ * u₂ x₀) := by ring
    rw [hprod]
    exact mul_ne_zero (mul_pos hdiff_pos (Real.exp_pos _)).ne' hx₀_ne

private lemma robinMatch_groundState_root_contradiction {ℓ σ d b lam₁ lam₂ : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) (hlt : lam₁ < lam₂)
    (hm₁ : lam₁ ∈ Set.Ioo 0 (dirichletEigenval1D ℓ d b 1) ∧ robinMatch ℓ σ d b lam₁ = 0)
    (hm₂ : lam₂ ∈ Set.Ioo 0 (dirichletEigenval1D ℓ d b 1) ∧ robinMatch ℓ σ d b lam₂ = 0) :
    False := by
  obtain ⟨hw0, hwℓ⟩ := robinTrial_wronskian_end_eq_zero hσ.ne' hm₁.2 hm₂.2
  have hpos := robinTrial_wronskian_sub_pos (σ := σ) (d := d) (b := b) hd hℓ hlt
    (fun x hx ↦ mul_nonneg
      (robinTrial_groundState_pos hℓ hσ hd hm₁.1.1 hm₁.1.2 hm₁.2 x hx).le
      (robinTrial_groundState_pos hℓ hσ hd hm₂.1.1 hm₂.1.2 hm₂.2 x hx).le)
    ⟨0, ⟨le_rfl, hℓ.le⟩, by rw [robinTrial_zero, robinTrial_zero]; exact mul_ne_zero hσ.ne' hσ.ne'⟩
  dsimp only at hpos
  rw [hw0, hwℓ, mul_zero, mul_zero, sub_self] at hpos
  exact hpos.false

/-- Unique existence of the ground-state outward-normal Robin eigenvalue in
$(0, \lambda_1^{\mathrm{D}}(\ell, d, b))$ for $\ell, \sigma, d > 0$. -/
theorem existsUnique_robinMatch_zero_Ioo_groundState {ℓ σ d b : ℝ}
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d) :
    ∃! lam : ℝ,
      lam ∈ Set.Ioo 0 (dirichletEigenval1D ℓ d b 1) ∧ robinMatch ℓ σ d b lam = 0 := by
  have hlam1_pos : 0 < dirichletEigenval1D ℓ d b 1 := dirichletEigenval1D_pos hd hℓ one_pos
  have h0_pos : 0 < (1 : ℝ) * robinMatch ℓ σ d b 0 := by
    rw [one_mul]; exact robinMatch_zero_pos hℓ hσ hd
  have h1_neg : (1 : ℝ) * robinMatch ℓ σ d b (dirichletEigenval1D ℓ d b 1) < 0 := by
    rw [one_mul, robinMatch_dirichletEigenval1D hd.ne' hℓ one_pos, pow_one]
    have hexp : 0 < Real.exp (-(b * ℓ / (2 * d))) := Real.exp_pos _; nlinarith
  obtain ⟨lam₀, hlam₀_gt, hlam₀_lt, hlam₀_eq⟩ :=
    robinMatch_root_in_Ioo hlam1_pos one_ne_zero h0_pos h1_neg
  refine ⟨lam₀, ⟨⟨hlam₀_gt, hlam₀_lt⟩, hlam₀_eq⟩, fun lam hm ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact robinMatch_groundState_root_contradiction hℓ hσ hd hlt hm ⟨⟨hlam₀_gt, hlam₀_lt⟩, hlam₀_eq⟩
  · exact robinMatch_groundState_root_contradiction hℓ hσ hd hlt ⟨⟨hlam₀_gt, hlam₀_lt⟩, hlam₀_eq⟩ hm

/-- Existence of an excited outward-normal Robin matching root in
$(\lambda_{n+1}^{\mathrm{D}}(\ell, d, b), \lambda_{n+2}^{\mathrm{D}}(\ell, d, b))$ for every
$n \in \mathbb{N}$ when $\ell, \sigma, d > 0$. -/
theorem exists_robinMatch_zero_Ioo_succ {ℓ σ d b : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (hd : 0 < d)
    (n : ℕ) :
    ∃ lam : ℝ, dirichletEigenval1D ℓ d b (n + 1) < lam ∧
      lam < dirichletEigenval1D ℓ d b (n + 2) ∧ robinMatch ℓ σ d b lam = 0 := by
  have hab : dirichletEigenval1D ℓ d b (n + 1) < dirichletEigenval1D ℓ d b (n + 2) := by
    rw [dirichletEigenval1D_apply, dirichletEigenval1D_apply]; gcongr; norm_num
  have ha_pos : 0 < (-1 : ℝ) ^ (n + 1) *
      robinMatch ℓ σ d b (dirichletEigenval1D ℓ d b (n + 1)) := by
    rw [robinMatch_dirichletEigenval1D hd.ne' hℓ (Nat.succ_pos n)]
    have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hcalc : (-1 : ℝ) ^ (n + 1) *
        (Real.exp (-(b * ℓ / (2 * d))) * (2 * σ * (-1 : ℝ) ^ (n + 1))) =
        Real.exp (-(b * ℓ / (2 * d))) * (2 * σ) := by
      calc
        (-1 : ℝ) ^ (n + 1) *
            (Real.exp (-(b * ℓ / (2 * d))) * (2 * σ * (-1 : ℝ) ^ (n + 1)))
            = Real.exp (-(b * ℓ / (2 * d))) *
                (2 * σ * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1))) := by ring
        _ = Real.exp (-(b * ℓ / (2 * d))) * (2 * σ) := by rw [hpow, mul_one]
    rw [hcalc]; positivity
  have hb_neg : (-1 : ℝ) ^ (n + 1) *
      robinMatch ℓ σ d b (dirichletEigenval1D ℓ d b (n + 2)) < 0 := by
    rw [robinMatch_dirichletEigenval1D hd.ne' hℓ (Nat.succ_pos (n + 1))]
    have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 2) = -1 := by
      rw [pow_succ (-1 : ℝ) (n + 1), ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
        neg_one_sq, one_pow, one_mul]
    have hcalc : (-1 : ℝ) ^ (n + 1) *
        (Real.exp (-(b * ℓ / (2 * d))) * (2 * σ * (-1 : ℝ) ^ (n + 2))) =
        -(Real.exp (-(b * ℓ / (2 * d))) * (2 * σ)) := by
      calc
        (-1 : ℝ) ^ (n + 1) *
            (Real.exp (-(b * ℓ / (2 * d))) * (2 * σ * (-1 : ℝ) ^ (n + 2)))
            = Real.exp (-(b * ℓ / (2 * d))) *
                (2 * σ * ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 2))) := by ring
        _ = -(Real.exp (-(b * ℓ / (2 * d))) * (2 * σ)) := by rw [hpow]; ring
    rw [hcalc]
    have hexp : 0 < Real.exp (-(b * ℓ / (2 * d))) := Real.exp_pos _
    nlinarith
  exact robinMatch_root_in_Ioo hab (pow_ne_zero _ (by norm_num)) ha_pos hb_neg

end SturmLiouville

end
