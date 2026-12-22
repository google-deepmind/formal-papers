/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.DirichletCharacter.Even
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
# Full All-$T$ Explicit Formula for Primitive Dirichlet $L$-Functions

This module evaluates the exact `s = 0` residue and all negative trivial-zero residues in the
contour-shift integral of `-logDeriv χ.LFunction s * x ^ s / s` for a primitive nonprincipal
complex Dirichlet character `χ` modulo `q`, and combines the resulting all-`T ≥ 2` contour-shift
formula with the refined truncated Perron bound (`Real.distOtherPrimePow`) to establish the full
truncated explicit formula for `DirichletCharacter.psiZero` valid for all `x, T ≥ 2`.

## Main declarations

* `DirichletCharacter.dirichletExplicitConst`, `DirichletCharacter.dirichletExplicitConst_def`:
  the explicit constant `C*(χ) = (L'/L)(1, χ⁻¹) + log (q / (2 * π)) - γ`.
* `DirichletCharacter.neg_logDeriv_LFunction_zero_eq_of_odd`,
  `DirichletCharacter.residue_explicitIntegrand_zero_of_odd_eq`,
  `DirichletCharacter.residue_explicitIntegrand_zero_of_even_eq`,
  `DirichletCharacter.residue_explicitIntegrand_zero_eq`: exact `s = 0` residue evaluation.
* `DirichletCharacter.exists_norm_logDeriv_LFunction_left_halfPlane_le`: uniform left half-plane
  bound `‖logDeriv χ.LFunction z‖ ≤ C * log (q * (‖z‖ + 4))` away from `-ℕ`.
* `DirichletCharacter.exists_contour_shift_explicit_formula_all_T`: all-`T ≥ 2` contour-shift
  identity relating the truncated Perron integral to the nontrivial and trivial zero sums.
* `DirichletCharacter.exists_psiZero_explicit_formula_all_T`: full all-`T ≥ 2` truncated explicit
  formula for `psiZero x χ`.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace DirichletCharacter

/-! ### Section 1: Explicit constant and exact `s = 0` residue via the functional equation -/

/-- The constant term `C*(χ) = (L'/L)(1, χ⁻¹) + log(q / (2π)) - γ` in the explicit formula
for a nonprincipal primitive Dirichlet character `χ` modulo `q`. -/
noncomputable def dirichletExplicitConst {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : ℂ :=
  logDeriv χ⁻¹.LFunction 1 + (Real.log ((q : ℝ) / (2 * π)) : ℂ) -
    (Real.eulerMascheroniConstant : ℂ)

/-- Definitional expansion of `DirichletCharacter.dirichletExplicitConst`. -/
theorem dirichletExplicitConst_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    dirichletExplicitConst χ = logDeriv χ⁻¹.LFunction 1 +
      (Real.log ((q : ℝ) / (2 * π)) : ℂ) - (Real.eulerMascheroniConstant : ℂ) := rfl

private lemma analyticAt_ofReal_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
  (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
    (Or.inl (ofReal_ne_zero.mpr hx.ne'))).analyticAt s

private lemma meromorphicAt_explicitIntegrand_full {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) s := by
  have hm := (analyticAt_LFunction_of_ne_one hne s).meromorphicAt
  have hld : MeromorphicAt (logDeriv χ.LFunction) s := by
    rw [funext (logDeriv_apply _)]; exact hm.deriv.div hm
  exact (hld.neg.mul (analyticAt_ofReal_cpow hx s).meromorphicAt).div analyticAt_id.meromorphicAt

private lemma residue_explicitIntegrand_ne_zero_full {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x)
    {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) ρ =
      -(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_explicitIntegrand_full hne hx ρ) ?_
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (analyticAt_LFunction_of_ne_one hne ρ).meromorphicAt (meromorphicOrderAt_LFunction_eq hne ρ)
  have hf_cont : ContinuousAt (fun z : ℂ ↦
      (-((dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z)) ρ :=
    ((continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (AnalyticAt.logDeriv hg_an hg_ne).continuousAt)).neg).mul
      ((analyticAt_ofReal_cpow hx ρ).continuousAt.div continuousAt_id hρ0)
  have hlim : Tendsto (fun z : ℂ ↦
        (-((dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) * ((x : ℂ) ^ z / z))
      (𝓝[≠] ρ) (𝓝 (-(dirichletZeroOrder χ ρ : ℂ) * (x : ℂ) ^ ρ / ρ)) :=
    (hf_cont.tendsto.mono_left nhdsWithin_le_nhds).trans (le_of_eq (congrArg 𝓝 (by ring)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  have hgz' : logDeriv χ.LFunction z =
      (dirichletZeroOrder χ ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_natCast] using hgz
  rw [hgz']; field_simp [sub_ne_zero.mpr hzρ]

private lemma neg_logDeriv_LFunction_one_sub_of_trig {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {T : ℂ → ℂ} {w : ℂ} (hw : 0 < w.re) (hLw : χ⁻¹.LFunction w ≠ 0) (hTw : T w ≠ 0)
    (hT_diff : DifferentiableAt ℂ T w)
    (hfe : ∀ {u : ℂ}, 0 < u.re → χ.LFunction (1 - u) =
      χ.rootNumber * (q : ℂ) ^ (u - 1 / 2) * Complex.Gammaℂ u * T u * χ⁻¹.LFunction u) :
    -logDeriv χ.LFunction (1 - w) =
      (Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma w + logDeriv T w +
        logDeriv χ⁻¹.LFunction w := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h2pi_ne : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hroot_ne : χ.rootNumber ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_rootNumber hχ]; exact one_ne_zero)
  have hwnot : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h; simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_ne := Complex.Gamma_ne_zero hwnot
  have hG_diff := Complex.differentiableAt_Gamma w hwnot
  have hL_diff := (analyticAt_LFunction_of_ne_one (inv_ne_one.mpr hne) w).differentiableAt
  have hq_pow_ne : (q : ℂ) ^ (w - 1 / 2) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hq_ne]
  have h2pi_pow_ne : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, h2pi_ne]
  have hq_hd : HasDerivAt (fun u : ℂ ↦ (q : ℂ) ^ (u - 1 / 2))
      ((q : ℂ) ^ (w - 1 / 2) * Complex.log (q : ℂ) * 1) w :=
    ((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hq_ne)
  have h2pi_hd : HasDerivAt (fun u : ℂ ↦ (2 * (π : ℂ)) ^ (-u))
      ((2 * (π : ℂ)) ^ (-w) * Complex.log (2 * (π : ℂ)) * (-1)) w :=
    (hasDerivAt_id w).neg.const_cpow (Or.inl h2pi_ne)
  let P : ℂ → ℂ := fun u ↦ (q : ℂ) ^ (u - 1 / 2) * (2 * (π : ℂ)) ^ (-u)
  let G : ℂ → ℂ := fun u ↦ Complex.Gamma u * χ⁻¹.LFunction u
  have hev : (fun u : ℂ ↦ χ.LFunction (1 - u)) =ᶠ[𝓝 w]
      fun u ↦ (χ.rootNumber * 2) * (P u * G u) * T u := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with u hu
    dsimp only [P, G]; rw [hfe hu, Complex.Gammaℂ_def]; ring
  have hsub_hd : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
    simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
  have hlhs : -logDeriv χ.LFunction (1 - w) =
      logDeriv (fun u : ℂ ↦ χ.LFunction (1 - u)) w := by
    change -logDeriv χ.LFunction (1 - w) = logDeriv (χ.LFunction ∘ fun u : ℂ ↦ 1 - u) w
    rw [logDeriv_comp (analyticAt_LFunction_of_ne_one hne (1 - w)).differentiableAt
      hsub_hd.differentiableAt, hsub_hd.deriv]; ring
  rw [hlhs, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply]
  have hc_ne := mul_ne_zero hroot_ne two_ne_zero
  have hp_ne := mul_ne_zero hq_pow_ne h2pi_pow_ne
  have hg_ne := mul_ne_zero hG_ne hLw
  have hp_df : DifferentiableAt ℂ P w := hq_hd.differentiableAt.mul h2pi_hd.differentiableAt
  have hg_df : DifferentiableAt ℂ G w := hG_diff.mul hL_diff
  rw [logDeriv_fun_mul (f := fun u : ℂ ↦ (χ.rootNumber * 2) * (P u * G u)) (g := T) w
        (mul_ne_zero hc_ne (mul_ne_zero hp_ne hg_ne)) hTw
        ((differentiableAt_const _).mul (hp_df.mul hg_df)) hT_diff,
    logDeriv_const_mul w _ hc_ne, logDeriv_fun_mul (f := P) (g := G) w hp_ne hg_ne hp_df hg_df,
    logDeriv_fun_mul (f := fun u : ℂ ↦ (q : ℂ) ^ (u - 1 / 2))
      (g := fun u : ℂ ↦ (2 * (π : ℂ)) ^ (-u)) w hq_pow_ne h2pi_pow_ne
      hq_hd.differentiableAt h2pi_hd.differentiableAt,
    logDeriv_fun_mul (f := Complex.Gamma) (g := χ⁻¹.LFunction) w hG_ne hLw hG_diff hL_diff]
  have hld_q : logDeriv (fun u : ℂ ↦ (q : ℂ) ^ (u - 1 / 2)) w =
      (Real.log (q : ℝ) : ℂ) := by
    rw [logDeriv_apply, hq_hd.deriv, mul_one, mul_div_cancel_left₀ _ hq_pow_ne,
      ← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
  have hld_2pi : logDeriv (fun u : ℂ ↦ (2 * (π : ℂ)) ^ (-u)) w =
      -(Real.log (2 * π) : ℂ) := by
    rw [logDeriv_apply, h2pi_hd.deriv,
      show (2 * (π : ℂ)) ^ (-w) * Complex.log (2 * (π : ℂ)) * -1 =
        (2 * (π : ℂ)) ^ (-w) * (-Complex.log (2 * (π : ℂ))) by ring,
      mul_div_cancel_left₀ _ h2pi_pow_ne,
      show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_log h2pi_pos.le]
  rw [hld_q, hld_2pi, ← Complex.digamma_def, Real.log_div hq_pos.ne' h2pi_pos.ne',
    Complex.ofReal_sub]; ring

private lemma neg_logDeriv_LFunction_one_sub_of_odd {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) {w : ℂ}
    (hw : 0 < w.re) (hLw : χ⁻¹.LFunction w ≠ 0) (hsin : Complex.sin (π * w / 2) ≠ 0) :
    -logDeriv χ.LFunction (1 - w) = (Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma w +
      (π : ℂ) / 2 * Complex.cos (π * w / 2) / Complex.sin (π * w / 2) +
      logDeriv χ⁻¹.LFunction w := by
  have hsin_hd : HasDerivAt (fun u : ℂ ↦ Complex.sin (π * u / 2))
      (Complex.cos (π * w / 2) * ((π : ℂ) / 2)) w :=
    (((hasDerivAt_id w).const_mul (π : ℂ)).div_const 2 |>.congr_deriv (by ring)).csin
  rw [neg_logDeriv_LFunction_one_sub_of_trig hχ hne hw hLw hsin hsin_hd.differentiableAt
    (fun hu ↦ LFunction_one_sub_eq_of_odd hχ hne ho hu), logDeriv_apply, hsin_hd.deriv]; ring

private lemma neg_logDeriv_LFunction_one_sub_of_even {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) {w : ℂ}
    (hw : 0 < w.re) (hLw : χ⁻¹.LFunction w ≠ 0) (hcos : Complex.cos (π * w / 2) ≠ 0) :
    -logDeriv χ.LFunction (1 - w) = (Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma w -
      (π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2) +
      logDeriv χ⁻¹.LFunction w := by
  have hcos_hd : HasDerivAt (fun u : ℂ ↦ Complex.cos (π * u / 2))
      (-Complex.sin (π * w / 2) * ((π : ℂ) / 2)) w :=
    (((hasDerivAt_id w).const_mul (π : ℂ)).div_const 2 |>.congr_deriv (by ring)).ccos
  rw [neg_logDeriv_LFunction_one_sub_of_trig hχ hne hw hLw hcos hcos_hd.differentiableAt
    (fun hu ↦ LFunction_one_sub_eq_of_even hχ hne he hu), logDeriv_apply, hcos_hd.deriv]; ring

/-- For an odd primitive nonprincipal character `χ`, `-logDeriv χ.LFunction 0` equals
`dirichletExplicitConst χ`. -/
theorem neg_logDeriv_LFunction_zero_eq_of_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) :
    -logDeriv χ.LFunction 0 = dirichletExplicitConst χ := by
  have h := neg_logDeriv_LFunction_one_sub_of_odd hχ hne ho (w := 1) (by simp)
    (LFunction_apply_one_ne_zero (inv_ne_one.mpr hne))
    (by rw [mul_one, Complex.sin_pi_div_two]; exact one_ne_zero)
  rw [sub_self, mul_one, Complex.cos_pi_div_two, Complex.sin_pi_div_two, Complex.digamma_one] at h
  rw [h, dirichletExplicitConst_def]; ring

/-- Exact `s = 0` residue for an odd primitive nonprincipal character `χ`:
`residue (fun z ↦ -logDeriv χ.LFunction z * x ^ z / z) 0 = dirichletExplicitConst χ`. -/
theorem residue_explicitIntegrand_zero_of_odd_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 =
      dirichletExplicitConst χ := by
  refine (TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_explicitIntegrand_full hne hx 0) ?_).trans
    (neg_logDeriv_LFunction_zero_eq_of_odd hχ hne ho)
  have hL0 : χ.LFunction 0 ≠ 0 := fun h0 ↦
    Odd.not_even χ ho ((PaperLib.DirichletCharacter.LFunction_zero_eq_zero_iff_even hχ hne).mp h0)
  have hcont : ContinuousAt (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z) 0 :=
    ((AnalyticAt.logDeriv
      (analyticAt_LFunction_of_ne_one hne 0) hL0).neg.mul
      (analyticAt_ofReal_cpow hx 0)).continuousAt
  refine (show Tendsto (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z) (𝓝[≠] 0)
      (𝓝 (-logDeriv χ.LFunction 0)) by
    simpa only [Complex.cpow_zero, mul_one] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [sub_zero]; field_simp [hz]

private lemma tendsto_cot_sub_inv_zero :
    Tendsto (fun ε : ℝ ↦ (π / 2) * Real.cos (π * ε / 2) / Real.sin (π * ε / 2) - ε⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |(π / 2) * Real.cos (π * ε / 2) / Real.sin (π * ε / 2) - ε⁻¹| ≤
        π ^ 3 / 16 * ε := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hε_pos : 0 < ε := hε.1
    set u : ℝ := π * ε / 2
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hsin_lo := Real.mul_le_sin hu_pos.le (by dsimp only [u]; nlinarith [Real.pi_pos, hε.2])
    have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le (by positivity) hsin_lo
    have hnum_abs : |u * Real.cos u - Real.sin u| ≤ u ^ 3 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [hu_pos, (Real.sin_lt hu_pos).le, Real.cos_le_one u,
        Real.one_sub_sq_div_two_le_cos (x := u), Real.sin_gt_sub_cube hu_pos]
    rw [show (π / 2) * Real.cos u / Real.sin u - ε⁻¹ =
        (u * Real.cos u - Real.sin u) / (ε * Real.sin u) by
      rw [show π / 2 = u / ε by dsimp only [u]; field_simp [hε_pos.ne']]
      field_simp [hε_pos.ne', hsin_pos.ne'], abs_div, abs_of_pos (mul_pos hε_pos hsin_pos)]
    exact (div_le_div₀ (by positivity) hnum_abs (by positivity)
      (mul_le_mul_of_nonneg_left hsin_lo hε_pos.le)).trans_eq
      (by dsimp only [u]; field_simp [hε_pos.ne', Real.pi_ne_zero]; ring)
  exact squeeze_zero_norm' hsq (by
    simpa using (tendsto_const_nhds (x := π ^ 3 / 16)).mul
      ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds))

/-- Exact `s = 0` residue for an even primitive nonprincipal character `χ`:
`residue (fun z ↦ -logDeriv χ.LFunction z * x ^ z / z) 0 =
  dirichletExplicitConst χ - Real.log x`. -/
theorem residue_explicitIntegrand_zero_of_even_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 =
      dirichletExplicitConst χ - (Real.log x : ℂ) := by
  have hord : meromorphicOrderAt χ.LFunction 0 = ((1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_LFunction_eq hne 0, dirichletZeroOrder_zero_of_even hχ hne he]; simp
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (analyticAt_LFunction_of_ne_one hne 0).meromorphicAt hord
  have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
  set h : ℂ → ℂ := fun z ↦ -((1 + z * logDeriv g z) * (x : ℂ) ^ z)
  have hh_an : AnalyticAt ℂ h 0 :=
    ((analyticAt_const.add (analyticAt_id.mul hlogg_an)).mul (analyticAt_ofReal_cpow hx 0)).neg
  have hfg : (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) =ᶠ[𝓝[≠] 0]
      fun z ↦ h z / (z - 0) ^ (1 + 1) := by
    filter_upwards [self_mem_nhdsWithin, hgerm] with z (hz : z ≠ 0) hgz
    dsimp only [h]
    rw [show logDeriv χ.LFunction z = (1 : ℂ) * (z - 0)⁻¹ + logDeriv g z by
      simpa only [Int.cast_one] using hgz]
    simp only [sub_zero, one_mul]; field_simp [hz]; ring
  have hres : TauCeti.Contour.residue
      (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 =
      -(logDeriv g 0 + (Real.log x : ℂ)) := by
    rw [TauCeti.Contour.residue_congr_nhdsNE hfg,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt hh_an 1,
      iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    have hd1 : HasDerivAt (fun z : ℂ ↦ 1 + z * logDeriv g z) (logDeriv g 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul hlogg_an.differentiableAt.hasDerivAt).const_add 1
    have hd2 : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ z) (Real.log x : ℂ) 0 := by
      simpa [Complex.cpow_zero, Complex.ofReal_log hx.le] using
        (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact ((hd1.mul hd2).neg.congr_deriv (by simp [Complex.cpow_zero])).deriv
  have hofReal : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hmap : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hofReal
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact ofReal_ne_zero.mpr hε.ne')
  have h1sub : Tendsto (fun ε : ℝ ↦ (1 : ℂ) - (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub hofReal
  have hL1_ne : χ⁻¹.LFunction 1 ≠ 0 := LFunction_apply_one_ne_zero (inv_ne_one.mpr hne)
  have hL_ev_ne : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), χ⁻¹.LFunction (1 - (ε : ℂ)) ≠ 0 :=
    h1sub.eventually
      ((analyticAt_LFunction_of_ne_one (inv_ne_one.mpr hne) 1).continuousAt.eventually_ne hL1_ne)
  have hlim1 : Tendsto (fun ε : ℝ ↦ -logDeriv g (ε : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-logDeriv g 0)) := hlogg_an.continuousAt.neg.tendsto.comp hofReal
  have hdig_cont : ContinuousAt Complex.digamma 1 := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hG_diffOn : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
      (Complex.differentiableAt_Gamma z fun m hm ↦ by
        have := congrArg Complex.re hm; simp only [neg_re, natCast_re] at this
        have hz_re : (0 : ℝ) < z.re := hz
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    rw [Complex.digamma_def]
    exact (AnalyticAt.logDeriv
      (hG_diffOn.analyticAt (hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)))
      (by rw [Complex.Gamma_one]; exact one_ne_zero)).continuousAt
  have hlogL_cont : ContinuousAt (logDeriv χ⁻¹.LFunction) 1 :=
    (AnalyticAt.logDeriv
      (analyticAt_LFunction_of_ne_one (inv_ne_one.mpr hne) 1) hL1_ne).continuousAt
  have hlim2 : Tendsto (fun ε : ℝ ↦
      (Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma (1 - (ε : ℂ)) +
        logDeriv χ⁻¹.LFunction (1 - (ε : ℂ)) -
        (((π / 2) * Real.cos (π * ε / 2) / Real.sin (π * ε / 2) - ε⁻¹ : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (dirichletExplicitConst χ)) := by
    have ht := (((tendsto_const_nhds (x := (Real.log ((q : ℝ) / (2 * π)) : ℂ))).add
      (hdig_cont.tendsto.comp h1sub)).add (hlogL_cont.tendsto.comp h1sub)).sub
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_cot_sub_inv_zero)
    exact ht.trans (le_of_eq (congrArg 𝓝
      (by rw [Complex.digamma_one, ofReal_zero, dirichletExplicitConst_def]; ring)))
  have heq_ev : (fun ε : ℝ ↦ -logDeriv g (ε : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦
      (Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma (1 - (ε : ℂ)) +
        logDeriv χ⁻¹.LFunction (1 - (ε : ℂ)) -
        (((π / 2) * Real.cos (π * ε / 2) / Real.sin (π * ε / 2) - ε⁻¹ : ℝ) : ℂ) := by
    filter_upwards [hmap.eventually hgerm, hL_ev_ne,
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hge hLne hε
    have hge' : logDeriv χ.LFunction (ε : ℂ) = (ε : ℂ)⁻¹ + logDeriv g (ε : ℂ) := by
      simpa only [Int.cast_one, one_mul, sub_zero] using hge
    have harg_sub : (π : ℂ) * (1 - (ε : ℂ)) / 2 =
        (π : ℂ) / 2 - (π : ℂ) * (ε : ℂ) / 2 := by ring
    have hcos_eq : Complex.cos (π * (1 - (ε : ℂ)) / 2) = Complex.sin (π * (ε : ℂ) / 2) := by
      rw [harg_sub, Complex.cos_pi_div_two_sub]
    have hsin_eq : Complex.sin (π * (1 - (ε : ℂ)) / 2) = Complex.cos (π * (ε : ℂ) / 2) := by
      rw [harg_sub, Complex.sin_pi_div_two_sub]
    have harg_c : (π : ℂ) * (ε : ℂ) / 2 = ((π * ε / 2 : ℝ) : ℂ) := by push_cast; ring
    have hsin_ne : Complex.sin (π * (ε : ℂ) / 2) ≠ 0 := by
      rw [harg_c, ← Complex.ofReal_sin, ofReal_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [mul_pos Real.pi_pos hε.1]) (by nlinarith [Real.pi_pos, hε.2])).ne'
    have hfe := neg_logDeriv_LFunction_one_sub_of_even hχ hne he (w := 1 - (ε : ℂ))
      (by simp; linarith [hε.2]) hLne (by rw [hcos_eq]; exact hsin_ne)
    rw [sub_sub_cancel, hge', hcos_eq, hsin_eq] at hfe
    have htrig :
        (((π / 2) * Real.cos (π * ε / 2) / Real.sin (π * ε / 2) - ε⁻¹ : ℝ) : ℂ) =
          (π : ℂ) / 2 * Complex.cos (π * (ε : ℂ) / 2) / Complex.sin (π * (ε : ℂ) / 2) -
            (ε : ℂ)⁻¹ := by
      push_cast; rw [harg_c, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [htrig]; linear_combination hfe
  rw [hres, neg_add, tendsto_nhds_unique hlim1 (hlim2.congr' heq_ev.symm)]; ring

/-- Unified parity formula for the `s = 0` residue of `-logDeriv χ.LFunction z * x ^ z / z`:
`dirichletExplicitConst χ - ((1 + χ (-1)) / 2) * log x`. -/
theorem residue_explicitIntegrand_zero_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue (fun z : ℂ ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 =
      dirichletExplicitConst χ - ((1 + χ (-1)) / 2 : ℂ) * (Real.log x : ℂ) := by
  rcases χ.even_or_odd with he | ho
  · rw [residue_explicitIntegrand_zero_of_even_eq hχ hne he hx, show χ (-1) = 1 from he]; ring
  · rw [residue_explicitIntegrand_zero_of_odd_eq hχ hne ho hx, show χ (-1) = -1 from ho]; ring

/-! ### Section 2: Uniform left half-plane bound on `logDeriv χ.LFunction z` -/

private lemma one_eighth_le_abs_sin_real {θ : ℝ}
    (hθ : ∀ k : ℤ, π / 16 ≤ |θ - (k : ℝ) * π|) :
    (1 / 8 : ℝ) ≤ |Real.sin θ| := by
  set k : ℤ := round (θ / π)
  set r : ℝ := θ - (k : ℝ) * π
  have hr_abs : |r| ≤ π / 2 := by
    have h := abs_sub_round (θ / π)
    rw [show r = (θ / π - (k : ℝ)) * π by dsimp only [r, k]; field_simp [Real.pi_ne_zero],
      abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  rw [show θ = r + (k : ℝ) * π by dsimp only [r]; ring, Real.sin_add_int_mul_pi, abs_mul,
    show |((-1 : ℝ) ^ k)| = 1 by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, show m + m = 2 * m by ring, zpow_mul]; norm_num
      · rw [hm, zpow_add₀ (by norm_num), zpow_mul]; norm_num,
    one_mul, show |Real.sin r| = Real.sin |r| by
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr
          (by linarith [abs_of_nonneg hr ▸ hr_abs, Real.pi_pos]))]
      · rw [abs_of_neg hr, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -r) (by linarith)
            (by linarith [abs_of_neg hr ▸ hr_abs, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith)]]
  calc (1 / 8 : ℝ) = (2 / π) * (π / 16) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ (2 / π) * |r| := by gcongr; exact hθ k
    _ ≤ Real.sin |r| := Real.mul_le_sin (abs_nonneg r) hr_abs

private lemma norm_cos_div_sin_le {z : ℂ}
    (hz : ∀ k : ℤ, π / 8 ≤ ‖z - (k : ℂ) * π‖) :
    Complex.sin z ≠ 0 ∧ ‖Complex.cos z / Complex.sin z‖ ≤ 9 := by
  set a : ℝ := z.re; set b : ℝ := z.im
  have hz_eq : z = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im z).symm
  have hnorm_sin_sq : ‖Complex.sin z‖ ^ 2 = (Real.sin a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.sin z =
      (Real.sin a * Real.cosh b : ℝ) + (Real.cos a * Real.sinh b : ℝ) * I by
      rw [hz_eq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hnorm_cos_sq : ‖Complex.cos z‖ ^ 2 = (Real.cos a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.cos z =
      (Real.cos a * Real.cosh b : ℝ) + (-(Real.sin a * Real.sinh b) : ℝ) * I by
      rw [hz_eq, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hsinh_ge : |b| ≤ |Real.sinh b| := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
      exact Real.self_le_sinh_iff.mpr hb
    · rw [abs_of_neg hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb.le), ← Real.sinh_neg]
      exact Real.self_le_sinh_iff.mpr (by linarith)
  have hsin_lb : (1 / 8 : ℝ) ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    by_cases hb : 1 / 8 ≤ |b|
    · have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sinh b) ^ 2 := by rw [← sq_abs (Real.sinh b)]; nlinarith
      linarith [sq_nonneg (Real.sin a)]
    · push Not at hb
      have hsin_a := one_eighth_le_abs_sin_real (θ := a) fun k ↦ by
        have htri : ‖z - (k : ℂ) * π‖ ≤ |a - (k : ℝ) * π| + |b| := by
          rw [show z - (k : ℂ) * π = ((a - (k : ℝ) * π : ℝ) : ℂ) + (b : ℂ) * I by
            rw [hz_eq]; push_cast; ring]
          exact (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_I, mul_one])
        linarith [hz k, Real.two_le_pi]
      have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sin a) ^ 2 := by rw [← sq_abs (Real.sin a)]; nlinarith
      linarith [sq_nonneg (Real.sinh b)]
  have hsin_ne : Complex.sin z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hsin_lb; norm_num at hsin_lb
  refine ⟨hsin_ne, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hsin_ne)]
  have hcos_le : ‖Complex.cos z‖ ^ 2 ≤ 81 * ‖Complex.sin z‖ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a)]
  nlinarith [norm_nonneg (Complex.cos z), norm_nonneg (Complex.sin z)]

/-- Uniform left half-plane bound on `logDeriv χ.LFunction z`: there exists an absolute constant
`C > 0` such that for every primitive nonprincipal character `χ : DirichletCharacter ℂ q` and
every `z : ℂ` with `z.re ≤ -1 / 2` and `∀ n : ℕ, 1 / 4 ≤ ‖z + n‖`,
`‖logDeriv χ.LFunction z‖ ≤ C * Real.log ((q : ℝ) * (‖z‖ + 4))`. -/
theorem exists_norm_logDeriv_LFunction_left_halfPlane_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ z : ℂ, z.re ≤ -1 / 2 →
        (∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖) →
        ‖logDeriv χ.LFunction z‖ ≤ C * Real.log ((q : ℝ) * (‖z‖ + 4)) := by
  set C_dir : ℝ := -(logDeriv riemannZeta ((3 / 2 : ℝ) : ℂ)).re
  have hC_dir_nn : 0 ≤ C_dir :=
    (norm_nonneg _).trans
      (norm_logDeriv_LFunction_le_of_le_re (1 : DirichletCharacter ℂ 1)
        (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num) (by simp))
  set C_abs : ℝ := 2 + (5 + π) + 9 * (π / 2) + C_dir
  refine ⟨C_abs / Real.log 2 + 2, by positivity, fun {q} _ χ hχ hne z hz_re hdist ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  set w : ℂ := 1 - z
  have hw_re : (3 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_pos : 0 < w.re := by linarith
  have hw_norm_ge : (3 / 2 : ℝ) ≤ ‖w‖ :=
    hw_re.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_norm_le : ‖w‖ ≤ ‖z‖ + 4 :=
    (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
  have hLw_ne : χ⁻¹.LFunction w ≠ 0 :=
    χ⁻¹.LFunction_ne_zero_of_one_le_re (Or.inl (inv_ne_one.mpr hne)) (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (‖z‖ + 4)) :=
    Real.log_le_log zero_lt_two (by nlinarith [norm_nonneg z])
  have hlog_q2pi : ‖(Real.log ((q : ℝ) / (2 * π)) : ℂ)‖ ≤
      Real.log ((q : ℝ) * (‖z‖ + 4)) + 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.log_div hq_pos.ne' h2pi_pos.ne', abs_le]
    have hq_le := Real.log_le_log hq_pos
      (by nlinarith [norm_nonneg z] : (q : ℝ) ≤ q * (‖z‖ + 4))
    have hlog2pi_le : Real.log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp h2pi_pos,
        show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]
    exact ⟨by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q)],
      by linarith [Real.log_nonneg (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * π)]⟩
  have hdig_bd : ‖Complex.digamma w‖ ≤ Real.log ((q : ℝ) * (‖z‖ + 4)) + (5 + π) := by
    have harg_le : |w.arg| ≤ π - π / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)]
    have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le
      (by positivity : (0 : ℝ) < π / 2) (by linarith [Real.pi_pos]) harg_le
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsect
    have hsect' : ‖Complex.digamma w - Complex.log w‖ ≤ 5 :=
      hsect.trans ((div_le_iff₀ (by linarith : (0 : ℝ) < ‖w‖)).mpr (by linarith))
    have hlogw : ‖Complex.log w‖ ≤ Real.log ‖w‖ + π :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))]
            linarith [abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩])
    have hlogw_le := Real.log_le_log (by linarith)
      (by nlinarith [norm_nonneg z] : ‖w‖ ≤ q * (‖z‖ + 4))
    have htri := norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
    rw [sub_add_cancel] at htri; linarith
  have hL_bd : ‖logDeriv χ⁻¹.LFunction w‖ ≤ C_dir :=
    norm_logDeriv_LFunction_le_of_le_re χ⁻¹ (by norm_num) hw_re
  have hz_int : ∀ k : ℤ, (1 / 4 : ℝ) ≤ ‖z - (k : ℂ)‖ := fun k ↦ by
    rcases le_or_gt k 0 with hk | hk
    · lift (-k) to ℕ using (by omega) with n hn
      rw [show (k : ℂ) = -(n : ℂ) by exact_mod_cast (by omega : k = -(n : ℤ)), sub_neg_eq_add]
      exact hdist n
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hre := Complex.abs_re_le_norm (z - (k : ℂ))
      rw [show (z - (k : ℂ)).re = z.re - (k : ℝ) by simp,
        abs_of_neg (by linarith : z.re - (k : ℝ) < 0)] at hre; linarith
  have htrig_bd : ∃ T : ℂ, -logDeriv χ.LFunction z =
      (Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma w + T +
        logDeriv χ⁻¹.LFunction w ∧ ‖T‖ ≤ 9 * (π / 2) := by
    rcases χ.even_or_odd with he | ho
    · obtain ⟨hsin_ne, hcot_le⟩ := norm_cos_div_sin_le (z := π * w / 2 - π / 2) fun k ↦ by
        rw [show (π * w / 2 - π / 2) - (k : ℂ) * π =
            -((π : ℂ) / 2) * (z - ((-2 * k : ℤ) : ℂ)) by dsimp only [w]; push_cast; ring,
          norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_ofNat]
        exact (by ring : π / 8 = (π / 2) * (1 / 4)).trans_le
          (mul_le_mul_of_nonneg_left (hz_int (-2 * k)) (by positivity))
      have hcos_eq : Complex.cos (π * w / 2) = -Complex.sin (π * w / 2 - π / 2) := by
        rw [Complex.sin_sub_pi_div_two]; ring
      have hfe := neg_logDeriv_LFunction_one_sub_of_even hχ hne he hw_pos hLw_ne
        (by rw [hcos_eq]; exact neg_ne_zero.mpr hsin_ne)
      rw [show 1 - w = z by dsimp only [w]; ring] at hfe
      refine ⟨-((π : ℂ) / 2 * Complex.sin (π * w / 2) / Complex.cos (π * w / 2)),
        by rw [hfe]; ring, ?_⟩
      rw [norm_neg, mul_div_assoc, norm_mul, show Complex.sin (π * w / 2) =
          Complex.cos (π * w / 2 - π / 2) from (Complex.cos_sub_pi_div_two _).symm,
        hcos_eq, div_neg, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_ofNat]; nlinarith [Real.pi_pos]
    · obtain ⟨hsin_ne, hcot_le⟩ := norm_cos_div_sin_le (z := π * w / 2) fun k ↦ by
        rw [show (π * w / 2) - (k : ℂ) * π =
            -((π : ℂ) / 2) * (z - ((1 - 2 * k : ℤ) : ℂ)) by dsimp only [w]; push_cast; ring,
          norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_ofNat]
        exact (by ring : π / 8 = (π / 2) * (1 / 4)).trans_le
          (mul_le_mul_of_nonneg_left (hz_int (1 - 2 * k)) (by positivity))
      have hfe := neg_logDeriv_LFunction_one_sub_of_odd hχ hne ho hw_pos hLw_ne hsin_ne
      rw [show 1 - w = z by dsimp only [w]; ring] at hfe
      refine ⟨(π : ℂ) / 2 * Complex.cos (π * w / 2) / Complex.sin (π * w / 2), hfe, ?_⟩
      rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_ofNat]; nlinarith [Real.pi_pos]
  obtain ⟨T, hfe, hT_bd⟩ := htrig_bd
  rw [← norm_neg (logDeriv χ.LFunction z), hfe]
  have h1 := norm_add_le
    ((Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma w + T) (logDeriv χ⁻¹.LFunction w)
  have h2 := norm_add_le ((Real.log ((q : ℝ) / (2 * π)) : ℂ) + Complex.digamma w) T
  have h3 := norm_add_le (Real.log ((q : ℝ) / (2 * π)) : ℂ) (Complex.digamma w)
  have hC_nn : 0 ≤ C_abs := by dsimp only [C_abs]; positivity
  have hmul : C_abs ≤ C_abs * (Real.log ((q : ℝ) * (‖z‖ + 4)) / Real.log 2) :=
    (mul_one C_abs).symm.trans_le (mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_ge) hC_nn)
  dsimp only [C_abs] at hmul ⊢
  linarith [show 2 * Real.log ((q : ℝ) * (‖z‖ + 4)) +
      (2 + (5 + π) + 9 * (π / 2) + C_dir) * (Real.log ((q : ℝ) * (‖z‖ + 4)) / Real.log 2) =
    ((2 + (5 + π) + 9 * (π / 2) + C_dir) / Real.log 2 + 2) *
      Real.log ((q : ℝ) * (‖z‖ + 4)) by ring]

/-! ### Section 3: Negative trivial-zero residues, rectangle shift, and `M → ∞` -/

private lemma nat_eq_of_neg_two_mul_eq {a b : ℕ} (h : -(2 * (a : ℂ)) = -(2 * (b : ℂ))) : a = b := by
  have hre := congrArg Complex.re h
  simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at hre
  exact_mod_cast (by linarith : (a : ℝ) = b)

private lemma nat_eq_of_neg_two_mul_add_one_eq {a b : ℕ}
    (h : -(2 * (a : ℂ) + 1) = -(2 * (b : ℂ) + 1)) : a = b :=
  nat_eq_of_neg_two_mul_eq (by linear_combination h)

private lemma cpow_neg_natCast_eq {x : ℝ} (n : ℕ) :
    (x : ℂ) ^ (-(n : ℂ)) = (((x⁻¹) ^ n : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow]; push_cast; rfl

private lemma dirichletZeroOrder_neg_two_mul_of_even {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (he : χ.Even) (k : ℕ) : dirichletZeroOrder χ (-(2 * (k : ℂ))) = 1 := by
  have hord := PaperLib.DirichletCharacter.analyticOrderAt_LFunction_of_even_of_re_nonpos
    hχ hne he (s := -(2 * (k : ℂ))) (by simp)
  have hsub : Subsingleton {n : ℕ // -(2 * (k : ℂ)) = -(2 * (n : ℂ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (nat_eq_of_neg_two_mul_eq (ha.symm.trans hb))⟩
  have hne_sub : Nonempty {n : ℕ // -(2 * (k : ℂ)) = -(2 * (n : ℂ))} := ⟨⟨k, rfl⟩⟩
  rw [@Nat.card_unique _ hne_sub hsub, Nat.cast_one] at hord
  rw [dirichletZeroOrder_def, analyticOrderNatAt, hord, ENat.toNat_one]

private lemma dirichletZeroOrder_neg_two_mul_add_one_of_odd {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (ho : χ.Odd) (k : ℕ) : dirichletZeroOrder χ (-(2 * (k : ℂ) + 1)) = 1 := by
  have hord := PaperLib.DirichletCharacter.analyticOrderAt_LFunction_of_odd_of_re_nonpos
    hχ hne ho (s := -(2 * (k : ℂ) + 1)) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsub : Subsingleton {n : ℕ // -(2 * (k : ℂ) + 1) + 1 = -(2 * (n : ℂ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| nat_eq_of_neg_two_mul_eq <| by
      linear_combination ha.symm.trans hb⟩
  have hne_sub : Nonempty {n : ℕ // -(2 * (k : ℂ) + 1) + 1 = -(2 * (n : ℂ))} := ⟨⟨k, by ring⟩⟩
  rw [@Nat.card_unique _ hne_sub hsub, Nat.cast_one] at hord
  rw [dirichletZeroOrder_def, analyticOrderNatAt, hord, ENat.toNat_one]

private noncomputable def negTrivialZeroFinset {q : ℕ} (χ : DirichletCharacter ℂ q)
    (M : ℕ) : Finset ℂ := by
  classical
  exact if χ.Even then (Finset.Icc 1 M).image (fun k : ℕ ↦ -(2 * (k : ℂ)))
    else (Finset.range M).image (fun k : ℕ ↦ -(2 * (k : ℂ) + 1))

private lemma mem_negTrivialZeroFinset_of_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {M : ℕ} {s : ℂ}
    (hLs : χ.LFunction s = 0) (hre_lo : -(2 * (M : ℝ) + 1) < s.re) (hre_hi : s.re ≤ 0)
    (hs0 : s ≠ 0) : s ∈ negTrivialZeroFinset χ M := by
  classical
  unfold negTrivialZeroFinset
  rcases (PaperLib.DirichletCharacter.LFunction_eq_zero_iff_exists_of_re_nonpos
      hχ hne hre_hi).mp hLs with
    ⟨he, k, rfl⟩ | ⟨ho, k, hk⟩
  · simp only [he, ↓reduceIte, Finset.mem_image, Finset.mem_Icc]
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero] at hre_lo
    have hk_lt : k < M + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (M : ℝ) + 1)
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact False.elim (hs0 (by simp))
    · exact ⟨k, ⟨hpos, by omega⟩, rfl⟩
  · simp only [Odd.not_even χ ho, ↓reduceIte, Finset.mem_image, Finset.mem_range]
    have hseq : s = -(2 * (k : ℂ) + 1) := by linear_combination hk
    rw [hseq] at hre_lo
    simp only [neg_re, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero, one_re] at hre_lo
    exact ⟨k, by exact_mod_cast (by linarith : (k : ℝ) < (M : ℝ)), hseq.symm⟩

private lemma tendsto_residue_zero_add_sum_negTrivialZeroFinset {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {x : ℝ} (hx2 : 2 ≤ x) :
    Tendsto (fun M : ℕ ↦
        TauCeti.Contour.residue (fun z ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) 0 +
          ∑ s ∈ negTrivialZeroFinset χ M,
            TauCeti.Contour.residue (fun z ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z) s)
      atTop (𝓝 (dirichletExplicitConst χ - (1 / 2 : ℂ) * (Real.log (x - 1) : ℂ) -
        (1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ))) := by
  classical
  set F : ℂ → ℂ := fun z ↦ -logDeriv χ.LFunction z * (x : ℂ) ^ z / z
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hxp1_pos : 0 < x + 1 := by linarith
  have hinv_lt : |x⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hx_pos)]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsum_pos := (Real.hasSum_pow_div_log_of_abs_lt_one hinv_lt).tendsto_sum_nat
  have hsum_neg :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_neg] : |-x⁻¹| < 1)).tendsto_sum_nat
  rw [show -Real.log (1 - x⁻¹) = Real.log x - Real.log (x - 1) by
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp [hx_pos.ne'],
      Real.log_div hx1_pos.ne' hx_pos.ne']; ring] at hsum_pos
  rw [show -Real.log (1 - (-x⁻¹)) = Real.log x - Real.log (x + 1) by
    rw [show 1 - (-x⁻¹) = (x + 1) / x by field_simp [hx_pos.ne']; ring,
      Real.log_div hxp1_pos.ne' hx_pos.ne']; ring] at hsum_neg
  have hpair : ∀ (a : ℝ) (M : ℕ), ∑ i ∈ Finset.range (2 * M), a ^ (i + 1) / ((i : ℝ) + 1) =
      (∑ k ∈ Finset.range M, a ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        (∑ k ∈ Finset.range M, a ^ (2 * k + 2) / (2 * (k : ℝ) + 2)) := fun a M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; ring
  have hmul2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hpos_2M := hsum_pos.comp hmul2; have hneg_2M := hsum_neg.comp hmul2
  have hodd_cancel : ∀ k : ℕ, (-x⁻¹) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) =
      -((x⁻¹) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := fun k ↦ by rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  have heven_eq : ∀ k : ℕ, (-x⁻¹) ^ (2 * k + 2) / (2 * (k : ℝ) + 2) =
      (x⁻¹) ^ (2 * k + 2) / (2 * (k : ℝ) + 2) := fun k ↦ by rw [Even.neg_pow ⟨k + 1, by omega⟩]
  have heven_lim : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (x⁻¹) ^ (2 * k + 2) / (2 * (k : ℝ) + 2)) atTop
      (𝓝 (Real.log x - (1 / 2 : ℝ) * Real.log (x - 1) - (1 / 2 : ℝ) * Real.log (x + 1))) := by
    have h := (hpos_2M.add hneg_2M).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (Real.log x - Real.log (x - 1) + (Real.log x - Real.log (x + 1))) =
      Real.log x - (1 / 2 : ℝ) * Real.log (x - 1) - (1 / 2 : ℝ) * Real.log (x + 1) by ring] at h
    refine h.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]; rw [hpair x⁻¹ M, hpair (-x⁻¹) M]
    simp_rw [hodd_cancel, heven_eq, Finset.sum_neg_distrib]; ring
  have hodd_lim : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range M, (x⁻¹) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) atTop
      (𝓝 (-(1 / 2 : ℝ) * Real.log (x - 1) + (1 / 2 : ℝ) * Real.log (x + 1))) := by
    have h := (hpos_2M.sub hneg_2M).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (Real.log x - Real.log (x - 1) - (Real.log x - Real.log (x + 1))) =
      -(1 / 2 : ℝ) * Real.log (x - 1) + (1 / 2 : ℝ) * Real.log (x + 1) by ring] at h
    refine h.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]; rw [hpair x⁻¹ M, hpair (-x⁻¹) M]
    simp_rw [hodd_cancel, heven_eq, Finset.sum_neg_distrib]; ring
  rcases χ.even_or_odd with he | ho
  · rw [show χ (-1) = 1 from he]
    have hterm_eq : ∀ M : ℕ, TauCeti.Contour.residue F 0 +
          ∑ s ∈ negTrivialZeroFinset χ M, TauCeti.Contour.residue F s =
        (dirichletExplicitConst χ - (Real.log x : ℂ)) +
          (((∑ k ∈ Finset.range M, (x⁻¹) ^ (2 * k + 2) / (2 * (k : ℝ) + 2)) : ℝ) : ℂ) := fun M ↦ by
      rw [residue_explicitIntegrand_zero_of_even_eq hχ hne he hx_pos]; congr 1
      unfold negTrivialZeroFinset; simp only [he, ↓reduceIte]
      rw [Finset.sum_image (fun a _ b _ hab ↦ nat_eq_of_neg_two_mul_eq hab)]
      have hIcc_eq : Finset.Icc 1 M = (Finset.range M).image (· + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun _ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne0 : (-(2 * ((k + 1 : ℕ) : ℂ))) ≠ 0 := fun h0 ↦ by
        have := nat_eq_of_neg_two_mul_eq (a := k + 1) (b := 0) (by simpa using h0); omega
      rw [residue_explicitIntegrand_ne_zero_full hne hx_pos hne0,
        dirichletZeroOrder_neg_two_mul_of_even hχ hne he (k + 1),
        show -(2 * ((k + 1 : ℕ) : ℂ)) = -((2 * k + 2 : ℕ) : ℂ) by push_cast; ring,
        cpow_neg_natCast_eq (2 * k + 2)]; push_cast
      have hden : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (2 * (k : ℝ) + 2) ≠ 0)
      field_simp [hden]
    simp_rw [hterm_eq]
    exact ((tendsto_const_nhds (x := dirichletExplicitConst χ - (Real.log x : ℂ))).add
      ((Complex.continuous_ofReal.tendsto _).comp heven_lim)).trans
      (le_of_eq (by congr 1; push_cast; ring))
  · rw [show χ (-1) = -1 from ho]
    have hterm_eq : ∀ M : ℕ, TauCeti.Contour.residue F 0 +
          ∑ s ∈ negTrivialZeroFinset χ M, TauCeti.Contour.residue F s =
        dirichletExplicitConst χ +
          (((∑ k ∈ Finset.range M, (x⁻¹) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) : ℝ) : ℂ) := fun M ↦ by
      rw [residue_explicitIntegrand_zero_of_odd_eq hχ hne ho hx_pos]; congr 1
      unfold negTrivialZeroFinset; simp only [Odd.not_even χ ho, ↓reduceIte]
      rw [Finset.sum_image (fun a _ b _ hab ↦ nat_eq_of_neg_two_mul_add_one_eq hab),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne0 : (-(2 * (k : ℂ) + 1)) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [neg_re, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
          mul_zero, sub_zero, one_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [residue_explicitIntegrand_ne_zero_full hne hx_pos hne0,
        dirichletZeroOrder_neg_two_mul_add_one_of_odd hχ hne ho k,
        show -(2 * (k : ℂ) + 1) = -((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
        cpow_neg_natCast_eq (2 * k + 1)]; push_cast
      have hden : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (k : ℝ) + 1) ≠ 0)
      field_simp [hden]
    simp_rw [hterm_eq]
    exact ((tendsto_const_nhds (x := dirichletExplicitConst χ)).add
      ((Complex.continuous_ofReal.tendsto _).comp hodd_lim)).trans
      (le_of_eq (by congr 1; push_cast; ring))

private lemma rect_contour_shift_neg_two_mul_half {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {x c T' : ℝ} (hx_pos : 0 < x) (hc_gt1 : 1 < c) (hT'_pos : 0 < T')
    (hno_zero : ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≠ T') (M : ℕ) :
    let F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
    let a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    ((2 * π : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T')..T', (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
          TauCeti.perronIntegrand x c t) =
      ((TauCeti.Contour.residue F 0 +
          ∑ s ∈ negTrivialZeroFinset χ M, TauCeti.Contour.residue F s) -
        ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in a..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in a..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) := by
  classical
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  have ha_lt : a < 0 := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
  set z_bl : ℂ := (a : ℂ) - (T' : ℂ) * I; set w_tr : ℂ := (c : ℂ) + (T' : ℂ) * I
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ :
      z_bl.re = a ∧ z_bl.im = -T' ∧ w_tr.re = c ∧ w_tr.im = T' := by simp [z_bl, w_tr]
  set U : Set ℂ := Set.Ioo (-(2 * (M : ℝ) + 1)) (c + 1) ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by rw [hz_re, hw_re]; linarith),
      Set.uIcc_of_le (by rw [hz_im, hw_im]; linarith)] at hs
    exact ⟨⟨by dsimp only [a] at hz_re; linarith [hs.1.1, hz_re],
      by linarith [hs.1.2, hw_re]⟩, ⟨by linarith [hs.2.1, hz_im], by linarith [hs.2.2, hw_im]⟩⟩
  set S_triv : Finset ℂ := insert 0 (negTrivialZeroFinset χ M)
  set S_nontriv : Finset ℂ := dirichletZeroFinset χ (-(T' + 1)) (T' + 1)
  set S_all : Finset ℂ := S_triv ∪ S_nontriv
  have htriv_in_box : ∀ s ∈ S_triv, a < s.re ∧ s.re ≤ 0 ∧ s.im = 0 := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs_neg
    · exact ⟨ha_lt, by simp, zero_im⟩
    · unfold negTrivialZeroFinset at hs_neg; split_ifs at hs_neg with he
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs_neg
        have hkM : (k : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        exact ⟨by simp [a]; linarith [Nat.cast_nonneg (α := ℝ) k], by simp, by simp⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs_neg
        have hkM : (k : ℝ) + 1 ≤ M := by exact_mod_cast (Finset.mem_range.mp hk)
        exact ⟨by simp [a]; linarith [Nat.cast_nonneg (α := ℝ) k],
          by simp; linarith [Nat.cast_nonneg (α := ℝ) k], by simp⟩
  have hdisj : Disjoint S_triv S_nontriv := Finset.disjoint_left.mpr fun s hs_triv hs_nt ↦ by
    linarith [(htriv_in_box s hs_triv).2.1, ((mem_dirichletZeroFinset hne).mp hs_nt).2.1]
  have h0_not_neg : (0 : ℂ) ∉ negTrivialZeroFinset χ M := by
    unfold negTrivialZeroFinset; split_ifs with he <;> simp only [Finset.mem_image, not_exists]
    · rintro k ⟨hk, h0⟩
      linarith [(Finset.mem_Icc.mp hk).1, nat_eq_of_neg_two_mul_eq (b := 0) (by simpa using h0)]
    · rintro k ⟨_, h0⟩; have hre := congrArg Complex.re h0
      simp only [neg_re, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero, one_re, zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_self _ _
    have hLs : χ.LFunction s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <| by
      rcases re_mem_Ioo_or_im_eq_zero_of_LFunction_eq_zero hχ hne h0 with
        ⟨hgt0, hlt1⟩ | ⟨_, hle0⟩
      · exact Finset.mem_union_right _ ((mem_dirichletZeroFinset hne).mpr
          ⟨h0, hgt0, hlt1, hsU.2.1.le, hsU.2.2.le⟩)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (mem_negTrivialZeroFinset_of_zero hχ hne h0 hsU.1.1 hle0 hs0))
    exact (((AnalyticAt.logDeriv
      (analyticAt_LFunction_of_ne_one hne s) hLs).differentiableAt.neg.mul
      (analyticAt_ofReal_cpow hx_pos s).differentiableAt).div
      differentiableAt_id hs0).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with htriv | hnt
    · obtain ⟨hre_lo, hre_hi, him0⟩ := htriv_in_box s htriv
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · obtain ⟨hL, hgt0, hlt1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hnt
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hL (by rw [him, abs_neg, abs_of_pos hT'_pos])
      · exact hno_zero s hL (by rw [him, abs_of_pos hT'_pos])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set R_rhs : ℂ := (TauCeti.Contour.residue F 0 +
      ∑ s ∈ negTrivialZeroFinset χ M, TauCeti.Contour.residue F s) -
    ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
      (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = R_rhs := by
    rw [Finset.sum_union hdisj]
    have htriv_sum : ∑ s ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue F s =
        TauCeti.Contour.residue F 0 +
          ∑ s ∈ negTrivialZeroFinset χ M, TauCeti.Contour.residue F s := by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, h2, h3⟩ := htriv_in_box s hs
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, h3]
          exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul],
        Finset.sum_insert h0_not_neg]
    have hsub_box : dirichletZeroFinset χ (-T') T' ⊆ S_nontriv := fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
      exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, by linarith, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ S_nontriv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
          -((dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hL, hgt0, hlt1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne (abs_le.mpr ⟨hlo, hhi⟩) (hno_zero ρ hL)
        have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩), one_mul,
          residue_explicitIntegrand_ne_zero_full hne hx_pos hρ0]; ring
      · intro ρ hρ hnot
        obtain ⟨hL, hgt0, hlt1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hρ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot ((mem_dirichletZeroFinset hne).mpr
            ⟨hL, hgt0, hlt1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2], zero_mul]
    rw [htriv_sum, hsum_zeros, Finset.sum_neg_distrib]; dsimp only [R_rhs]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int] at hres
  simp only [smul_eq_mul] at hres
  rw [hsum_res] at hres
  rw [intervalIntegral.integral_congr
    (g := fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * I)) fun t _ ↦ by
      simp only [F, TauCeti.perronIntegrand_def, mul_div_assoc]]
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hres' : (∫ σ in a..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ σ in a..c, F ((σ : ℂ) + (T' : ℂ) * I)) +
      I * (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) = 2 * (π : ℂ) * I * R_rhs := by
    simpa only [ofReal_neg] using hres
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) (show
      I * (∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * R_rhs + ((∫ σ in a..c, F ((σ : ℂ) + (T' : ℂ) * I)) -
          (∫ σ in a..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
          I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) by linear_combination hres')
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y in (-T')..T', F ((c : ℂ) + (y : ℂ) * I) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

private lemma tendsto_left_vertical_integral_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {x T' : ℝ} (hx2 : 2 ≤ x) (hT'_pos : 0 < T') :
    Tendsto (fun M : ℕ ↦ ∫ y in (-T')..T',
        (-logDeriv χ.LFunction (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I) /
          (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_LFunction_left_halfPlane_le
  have hx_pos : 0 < x := by linarith
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hbd : ∀ M : ℕ, 1 ≤ M →
      ‖∫ y in (-T')..T', F (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        (2 * T' * C_lhs) * ((q : ℝ) * ((T' + 5) + 2 * (M : ℝ))) *
          x ^ (-(2 * (M : ℝ))) := fun M hM1 ↦ by
    set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have ha_neg : a ≤ -5 / 2 := by dsimp only [a]; linarith
    have hpt : ∀ y ∈ Set.uIoc (-T') T', ‖F ((a : ℂ) + (y : ℂ) * I)‖ ≤
        C_lhs * ((q : ℝ) * ((T' + 5) + 2 * (M : ℝ))) * x ^ (-(2 * (M : ℝ))) := fun y hy ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := (a : ℂ) + (y : ℂ) * I
      have hz_re : z.re = a := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
        have hre := Complex.abs_re_le_norm (z + (n : ℂ))
        rw [show (z + (n : ℂ)).re = (n : ℝ) - 2 * (M : ℝ) - 1 / 2 by simp [z, a]; ring] at hre
        refine (?_ : (1 / 4 : ℝ) ≤ |(n : ℝ) - 2 * (M : ℝ) - 1 / 2|).trans hre
        by_cases hle : n ≤ 2 * M
        · have hle_r : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)]; linarith
        · have hge_r : 2 * (M : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast (by omega : 2 * M + 1 ≤ n)
          rw [abs_of_pos (by linarith)]; linarith
      have hld := hlhs χ hχ hne z (by rw [hz_re]; linarith) hdist
      have hnorm_z_le : ‖z‖ + 4 ≤ (T' + 5) + 2 * (M : ℝ) := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        have ha_abs : |a| = 2 * (M : ℝ) + 1 / 2 := by
          dsimp only [a]; rw [abs_neg, abs_of_pos (by positivity)]
        linarith [abs_le.mpr ⟨hy.1.le, hy.2⟩]
      have hlog_le : Real.log ((q : ℝ) * (‖z‖ + 4)) ≤ (q : ℝ) * ((T' + 5) + 2 * (M : ℝ)) :=
        (Real.log_le_self (by positivity)).trans (by gcongr)
      have hpow_le : ‖(x : ℂ) ^ z‖ ≤ x ^ (-(2 * (M : ℝ))) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hz_re]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [a]; linarith)
      have hden_ge : (1 : ℝ) ≤ ‖z‖ := by
        have hre := Complex.abs_re_le_norm z; rw [hz_re, abs_of_neg (by linarith)] at hre; linarith
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_le hC_lhs.le)) hpow_le
          (norm_nonneg _) (by positivity)) zero_lt_one hden_ge).trans_eq (div_one _)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [show |T' - (-T')| = 2 * T' by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring]
    exact le_of_eq (by ring)
  set r : ℝ := (x ^ (2 : ℕ))⁻¹
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hrpow : ∀ M : ℕ, x ^ (-(2 * (M : ℝ))) = r ^ M := fun M ↦ by
    rw [Real.rpow_neg hx_pos.le, show 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, inv_pow]
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      (2 * T' * C_lhs) * ((q : ℝ) * ((T' + 5) + 2 * (M : ℝ))) *
        x ^ (-(2 * (M : ℝ)))) atTop (𝓝 0) := by
    simp_rw [hrpow]
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
    have h2 : Tendsto (fun M : ℕ ↦ (M : ℝ) * r ^ M) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_pos.le hr_lt1
    have hcomb := ((tendsto_const_nhds (x := (2 * T' * C_lhs) * ((q : ℝ) * (T' + 5)))).mul h1).add
      ((tendsto_const_nhds (x := (2 * T' * C_lhs) * (2 * (q : ℝ)))).mul h2)
    simp only [mul_zero, add_zero] at hcomb; exact hcomb.congr fun M ↦ by ring
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 1] with M hM; exact hbd M hM

/-! ### Section 4: Horizontal edge bounds, all-`T` contour shift, and full explicit formula -/

private lemma log_q_T_add_four_le {q T x : ℝ} (hq3 : 3 ≤ q) (hT : 2 ≤ T) (hx2 : 2 ≤ x) :
    12 ≤ q * T * x ∧ 1 ≤ Real.log (q * T * x) ∧
      Real.log (q * (T + 4)) ≤ 3 * Real.log (q * T * x) ∧
      Real.log (q * (T + 5)) ≤ 4 * Real.log (q * T * x) := by
  have hqT : 6 ≤ q * T := by nlinarith
  have hqTx : 12 ≤ q * T * x := by nlinarith
  have h1 : 1 ≤ Real.log (q * T * x) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hsq : 12 * (q * T * x) ≤ (q * T * x) ^ (2 : ℕ) := by nlinarith
  have hle3 : q * (T + 4) ≤ (q * T * x) ^ (3 : ℕ) := by
    have : q * (T + 4) ≤ 3 * (q * T * x) := by nlinarith
    rw [show (q * T * x) ^ (3 : ℕ) = (q * T * x) ^ (2 : ℕ) * (q * T * x) by ring]; nlinarith
  have hle4 : q * (T + 5) ≤ (q * T * x) ^ (4 : ℕ) := by
    have : q * (T + 5) ≤ 4 * (q * T * x) := by nlinarith
    rw [show (q * T * x) ^ (4 : ℕ) = (q * T * x) ^ (2 : ℕ) * (q * T * x) ^ (2 : ℕ) by ring]
    nlinarith
  exact ⟨hqTx, h1, (Real.log_le_log (by nlinarith) hle3).trans_eq (by rw [Real.log_pow]; ring),
    (Real.log_le_log (by nlinarith) hle4).trans_eq (by rw [Real.log_pow]; ring)⟩

private lemma integral_rpow_exp_line {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (a b : ℝ) :
    ∫ σ in a..b, r ^ σ = (r ^ b - r ^ a) / Real.log r := by
  have hlog : Real.log r ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  have hcont : Continuous fun σ : ℝ ↦ r ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hr.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun σ : ℝ ↦ r ^ σ / Real.log r) (f' := fun σ : ℝ ↦ r ^ σ)
    (fun σ _ ↦ (((hasDerivAt_id σ).const_rpow hr).div_const (Real.log r)).congr_deriv
      (by dsimp; field_simp [hlog])) (hcont.intervalIntegrable a b), sub_div]

private lemma integral_neg_mul_two_rpow_le (a : ℝ) (ha : a ≤ -1 / 2) :
    ∫ σ in a..(-1 / 2 : ℝ), (-σ) * (2 : ℝ) ^ σ ≤ 2 / (Real.log 2) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont2 : Continuous fun σ : ℝ ↦ (2 : ℝ) ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl two_ne_zero
  set F_anti : ℝ → ℝ := fun σ ↦
    ((-σ) * Real.log 2 + 1) * (2 : ℝ) ^ σ / (Real.log 2) ^ 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F_anti) (f' := fun σ : ℝ ↦ (-σ) * (2 : ℝ) ^ σ) (a := a) (b := -1 / 2)
    (fun σ _ ↦ by
      dsimp only [F_anti]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (-u) * Real.log 2 + 1) (-Real.log 2) σ := by
        simpa using ((hasDerivAt_id σ).neg.mul_const (Real.log 2)).add_const 1
      have hd2 : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) ^ u) ((2 : ℝ) ^ σ * Real.log 2) σ :=
        ((hasDerivAt_id σ).const_rpow zero_lt_two).congr_deriv (by dsimp; ring)
      exact ((hd1.mul hd2).div_const ((Real.log 2) ^ 2)).congr_deriv
        (by field_simp [hlog2.ne']; ring))
    ((continuous_id.neg.mul hcont2).intervalIntegrable _ _)]
  have hFa_nn : 0 ≤ F_anti a := by
    dsimp only [F_anti]
    have : 0 ≤ (-a) * Real.log 2 + 1 := add_nonneg (mul_nonneg (by linarith) hlog2.le) zero_le_one
    positivity
  have hF_top : F_anti (-1 / 2) ≤ 2 / (Real.log 2) ^ 2 := by
    dsimp only [F_anti]
    have hpow_le1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_two : (1 : ℝ) ≤ 2)
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have hpow_nn := Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (-1 / 2 : ℝ)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.exp_one_gt_d9]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

private lemma norm_horizontal_explicitIntegrand_all_T_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) {x T y C_hor C_lhs : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hy_lo : T ≤ |y|) (hy_hi : |y| ≤ T + 1)
    (hno_y : ∀ ρ : ℂ, χ.LFunction ρ = 0 → ρ.im ≠ y) (hC_hor : 0 < C_hor) (hC_lhs : 0 < C_lhs)
    (hhor_bd : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * (Real.log ((q : ℝ) * (T + 4))) ^ 2)
    (hlhs_bd : ∀ z : ℂ, z.re ≤ -1 / 2 → (∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖) →
      ‖logDeriv χ.LFunction z‖ ≤ C_lhs * Real.log ((q : ℝ) * (‖z‖ + 4))) (M : ℕ) :
    ‖∫ σ in (-(2 * (M : ℝ) + 1 / 2))..(1 + 1 / Real.log x),
        -logDeriv χ.LFunction ((σ : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (9 * C_hor * Real.exp 1 / Real.log 2 + 10 * C_lhs / (Real.log 2) ^ 2) *
        (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  obtain ⟨_, hlogqTx_ge1, hlog_T4, hlog_T5⟩ := log_q_T_add_four_le hq3 hT hx2
  set c : ℝ := 1 + 1 / Real.log x; set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
  have ha_le : a ≤ -1 / 2 := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hc_ge : (-1 / 2 : ℝ) ≤ c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_le3 : c ≤ 3 := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt zero_lt_two]
      have : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have : 1 / Real.log x ≤ 1 / Real.log 2 := by gcongr
    dsimp only [c]; linarith [(div_le_iff₀ hlog2).mpr (by linarith : (1 : ℝ) ≤ 2 * Real.log 2)]
  have hcont_line : Continuous fun σ : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun σ ↦ ?_
    set z : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have him0 : y = 0 := by simpa [z] using congrArg Complex.im h0
      rw [him0, abs_zero] at hy_lo; linarith
    have hLz : χ.LFunction z ≠ 0 := fun h0 ↦ hno_y z h0 (by simp [z])
    exact ContinuousAt.comp (g := F) (f := fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * I)
      (((AnalyticAt.logDeriv
        (analyticAt_LFunction_of_ne_one hne z) hLz).continuousAt.neg.mul
        (analyticAt_ofReal_cpow hx_pos z).continuousAt).div continuousAt_id hz0)
      ((Complex.continuous_ofReal.add continuous_const).continuousAt (x := σ))
  change ‖∫ σ in a..c, F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_line.intervalIntegrable a (-1 / 2)) (hcont_line.intervalIntegrable (-1 / 2) c)]
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]; rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hcont_x : Continuous fun σ : ℝ ↦ x ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl hx_pos.ne'
  have hcont_2 : Continuous fun σ : ℝ ↦ (2 : ℝ) ^ σ :=
    Continuous.rpow continuous_const continuous_id fun _ ↦ Or.inl two_ne_zero
  have hpart_right : ‖∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (9 * C_hor * Real.exp 1 / Real.log 2) * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
    have hle_int : ‖∫ σ in (-1 / 2 : ℝ)..c, F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ σ in (-1 / 2 : ℝ)..c, (9 * C_hor * (Real.log ((q : ℝ) * T * x)) ^ 2 / T) * x ^ σ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hc_ge ?_
        ((continuous_const.mul hcont_x).intervalIntegrable _ _)
      filter_upwards with σ hσ
      have hld := hhor_bd σ hσ.1.le (hσ.2.trans hc_le3)
      have hsq : (Real.log ((q : ℝ) * (T + 4))) ^ 2 ≤ 9 * (Real.log ((q : ℝ) * T * x)) ^ 2 := by
        nlinarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (q : ℝ) * (T + 4))]
      have hpow : ‖(x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)‖ = x ^ σ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
      have hden : T ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ :=
        hy_lo.trans (by simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * I))
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg, hpow]
      exact (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (hld.trans (mul_le_mul_of_nonneg_left hsq hC_hor.le))
          (by positivity)) (by linarith) hden).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul,
      integral_rpow_exp_line hx_pos (by linarith) (-1 / 2) c, hxc] at hle_int
    have hrpow_bound : (x * Real.exp 1 - x ^ (-1 / 2 : ℝ)) / Real.log x ≤
        (Real.exp 1 / Real.log 2) * x :=
      (div_le_div₀ (by positivity) (sub_le_self _ (by positivity)) hlog2 hlogx_ge).trans_eq
        (by ring)
    exact hle_int.trans ((mul_le_mul_of_nonneg_left hrpow_bound (by positivity)).trans_eq (by ring))
  have hpart_left : ‖∫ σ in a..(-1 / 2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (10 * C_lhs / (Real.log 2) ^ 2) * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
    have hcont_g1 : Continuous fun u : ℝ ↦ 4 * Real.log ((q : ℝ) * T * x) * (2 : ℝ) ^ u :=
      continuous_const.mul hcont_2
    have hcont_g2 : Continuous fun u : ℝ ↦ (-u) * (2 : ℝ) ^ u := continuous_id.neg.mul hcont_2
    have hle_int : ‖∫ σ in a..(-1 / 2 : ℝ), F ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        ∫ σ in a..(-1 / 2 : ℝ),
          (C_lhs / T) * (4 * Real.log ((q : ℝ) * T * x) * (2 : ℝ) ^ σ + (-σ) * (2 : ℝ) ^ σ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha_le ?_
        ((continuous_const.mul (hcont_g1.add hcont_g2)).intervalIntegrable _ _)
      filter_upwards with σ hσ
      set z : ℂ := (σ : ℂ) + (y : ℂ) * I
      have hz_re : z.re = σ := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
        have him := Complex.abs_im_le_norm (z + (n : ℂ))
        rw [show (z + (n : ℂ)).im = y by simp [z]] at him; linarith
      have hld := hlhs_bd z (by rw [hz_re]; exact hσ.2) hdist
      have hσ_neg : σ < 0 := by linarith [hσ.2]
      have hnorm_z_le : ‖z‖ + 4 ≤ (T + 5) + (-σ) := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        rw [abs_of_neg hσ_neg] at htri; linarith [hy_hi]
      have hlog_z : Real.log ((q : ℝ) * (‖z‖ + 4)) ≤ 4 * Real.log ((q : ℝ) * T * x) + (-σ) := by
        have hmul_le : (q : ℝ) * (‖z‖ + 4) ≤ ((q : ℝ) * (T + 5)) * (1 + (-σ)) := by
          have h1 := (mul_le_mul_of_nonneg_left hnorm_z_le (by linarith : (0 : ℝ) ≤ q)).trans_eq
            (by ring : (q : ℝ) * ((T + 5) + (-σ)) = (q : ℝ) * (T + 5) + (q : ℝ) * (-σ))
          have h2 : (q : ℝ) * (-σ) ≤ ((q : ℝ) * (T + 5)) * (-σ) := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by linarith) (by linarith)) (by linarith)
          linarith [show (q : ℝ) * (T + 5) + ((q : ℝ) * (T + 5)) * (-σ) =
            ((q : ℝ) * (T + 5)) * (1 + (-σ)) by ring]
        have hlog_1s := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (-σ))
        exact (Real.log_le_log (by positivity) hmul_le).trans
          ((Real.log_mul (by positivity) (by linarith)).trans_le (by linarith))
      have hpow_le : ‖(x : ℂ) ^ z‖ ≤ (2 : ℝ) ^ σ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hz_re,
          show σ = -(-σ) by ring, Real.rpow_neg hx_pos.le, Real.rpow_neg zero_le_two]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow zero_le_two hx2 (by linarith))
      have hden_ge : T ≤ ‖z‖ := hy_lo.trans (by simpa [z] using Complex.abs_im_le_norm z)
      have hfac_nn : 0 ≤ C_lhs * (4 * Real.log ((q : ℝ) * T * x) + (-σ)) :=
        mul_nonneg hC_lhs.le (by linarith)
      dsimp only [F]; rw [norm_div, norm_mul, norm_neg]
      exact (div_le_div₀ (mul_nonneg hfac_nn (Real.rpow_nonneg zero_le_two σ))
        (mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_z hC_lhs.le)) hpow_le
          (norm_nonneg _) hfac_nn) (by linarith) hden_ge).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont_g1.intervalIntegrable a (-1 / 2))
        (hcont_g2.intervalIntegrable a (-1 / 2)), intervalIntegral.integral_const_mul,
      integral_rpow_exp_line zero_lt_two (by norm_num) a (-1 / 2)] at hle_int
    have hint1 : ((2 : ℝ) ^ (-1 / 2 : ℝ) - (2 : ℝ) ^ a) / Real.log 2 ≤ 2 / (Real.log 2) ^ 2 := by
      have h1 : (2 : ℝ) ^ (-1 / 2 : ℝ) - (2 : ℝ) ^ a ≤ 1 := by
        have := Real.rpow_le_one_of_one_le_of_nonpos (one_le_two : (1 : ℝ) ≤ 2)
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        linarith [Real.rpow_pos_of_pos zero_lt_two a]
      have hlog2_le2 : Real.log 2 ≤ 2 := by
        rw [Real.log_le_iff_le_exp zero_lt_two,
          show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        nlinarith [Real.exp_one_gt_d9]
      exact (div_le_div_of_nonneg_right h1 hlog2.le).trans
        ((by field_simp [hlog2.ne'] : 1 / Real.log 2 = Real.log 2 / (Real.log 2) ^ 2).trans_le
          (div_le_div_of_nonneg_right hlog2_le2 (by positivity)))
    have hint2 := integral_neg_mul_two_rpow_le a ha_le
    set LqTx : ℝ := Real.log ((q : ℝ) * T * x)
    have hL_sq : LqTx ≤ LqTx ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hlogqTx_ge1 (by linarith : 0 ≤ LqTx)
    have hterm1 : 4 * LqTx * (((2 : ℝ) ^ (-1 / 2 : ℝ) - (2 : ℝ) ^ a) / Real.log 2) ≤
        8 / (Real.log 2) ^ 2 * LqTx ^ 2 :=
      (mul_le_mul (by linarith : 4 * LqTx ≤ 4 * LqTx ^ 2) hint1
        (div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le one_le_two ha_le))
          hlog2.le) (by positivity)).trans_eq (by ring)
    have hterm2 : ∫ σ in a..(-1 / 2 : ℝ), (-σ) * (2 : ℝ) ^ σ ≤ 2 / (Real.log 2) ^ 2 * LqTx ^ 2 :=
      hint2.trans ((mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left (hlogqTx_ge1.trans hL_sq) (by positivity)))
    have hsum_int : 4 * LqTx * (((2 : ℝ) ^ (-1 / 2 : ℝ) - (2 : ℝ) ^ a) / Real.log 2) +
          ∫ σ in a..(-1 / 2 : ℝ), (-σ) * (2 : ℝ) ^ σ ≤ (10 / (Real.log 2) ^ 2) * (x * LqTx ^ 2) :=
      ((add_le_add hterm1 hterm2).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left ((one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ x) (sq_nonneg LqTx)))
          (by positivity))
    exact hle_int.trans ((mul_le_mul_of_nonneg_left hsum_int (by positivity)).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add hpart_left hpart_right).trans_eq (by ring))

private lemma norm_zero_sum_sdiff_all_T_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) {x T T' C_cnt : ℝ} (hx2 : 2 ≤ x) (hT : 2 ≤ T) (hT'hi : T' ≤ T + 1)
    (hC_cnt : 0 < C_cnt) (hcnt : ∀ u : ℝ, (dirichletZeroCount χ (u - 1) (u + 1) : ℝ) ≤
      C_cnt * Real.log ((q : ℝ) * (|u| + 4))) :
    ‖∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      6 * C_cnt * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
  classical
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hx_pos : 0 < x := by linarith
  obtain ⟨_, hlogqTx_ge1, hlog_T4, _⟩ := log_q_T_add_four_le hq3 hT hx2
  set S_diff : Finset ℂ := dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T
  have hsub_bands : S_diff ⊆
      dirichletZeroFinset χ (T - 1) (T + 1) ∪ dirichletZeroFinset χ (-T - 1) (-T + 1) := by
    intro ρ hρ
    obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hT'
    rw [Finset.mem_union, mem_dirichletZeroFinset hne, mem_dirichletZeroFinset hne]
    by_cases hgt : T < ρ.im
    · exact Or.inl ⟨hL, h0, h1, by linarith, by linarith⟩
    · have hlt : ρ.im < -T := by
        by_contra hge; push Not at hge
        exact hnotT ((mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, hge, le_of_not_gt hgt⟩)
      exact Or.inr ⟨hL, h0, h1, by linarith, by linarith⟩
  have hcnt_sum : ((∑ ρ ∈ S_diff, dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤
      6 * C_cnt * Real.log ((q : ℝ) * T * x) := by
    have hunion : ∑ ρ ∈ dirichletZeroFinset χ (T - 1) (T + 1) ∪
          dirichletZeroFinset χ (-T - 1) (-T + 1), dirichletZeroOrder χ ρ ≤
        dirichletZeroCount χ (T - 1) (T + 1) + dirichletZeroCount χ (-T - 1) (-T + 1) := by
      have := Finset.sum_union_inter (s₁ := dirichletZeroFinset χ (T - 1) (T + 1))
        (s₂ := dirichletZeroFinset χ (-T - 1) (-T + 1)) (f := dirichletZeroOrder χ)
      rw [dirichletZeroCount_def, dirichletZeroCount_def]; omega
    have hc1 := hcnt T; rw [abs_of_nonneg (by linarith)] at hc1
    have hc2 := hcnt (-T); rw [abs_neg, abs_of_nonneg (by linarith)] at hc2
    have hcast : ((∑ ρ ∈ S_diff, dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤
      (dirichletZeroCount χ (T - 1) (T + 1) : ℝ) +
        (dirichletZeroCount χ (-T - 1) (-T + 1) : ℝ) :=
      by exact_mod_cast (Finset.sum_le_sum_of_subset hsub_bands).trans hunion
    nlinarith
  calc ‖∑ ρ ∈ S_diff, (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
      ≤ ∑ ρ ∈ S_diff, (dirichletZeroOrder χ ρ : ℝ) * (x / T) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ by
          obtain ⟨hT', hnotT⟩ := Finset.mem_sdiff.mp hρ
          obtain ⟨hL, h0, h1, _, _⟩ := (mem_dirichletZeroFinset hne).mp hT'
          have him_gt : T < |ρ.im| := by
            by_contra hle; push Not at hle
            exact hnotT ((mem_dirichletZeroFinset hne).mpr
              ⟨hL, h0, h1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
          have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) h1.le).trans_eq (Real.rpow_one x)
          rw [norm_mul, norm_div, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (div_le_div₀ hx_pos.le hpow (by linarith)
              (him_gt.le.trans (Complex.abs_im_le_norm ρ))) (Nat.cast_nonneg _))
    _ = ((∑ ρ ∈ S_diff, dirichletZeroOrder χ ρ : ℕ) : ℝ) * (x / T) := by
        rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ (6 * C_cnt * Real.log ((q : ℝ) * T * x)) * (x / T) := by gcongr
    _ ≤ (6 * C_cnt * (Real.log ((q : ℝ) * T * x)) ^ 2) * (x / T) := by
        have : Real.log ((q : ℝ) * T * x) ≤ (Real.log ((q : ℝ) * T * x)) ^ 2 := by nlinarith
        gcongr
    _ = 6 * C_cnt * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by ring

/-- **All-`T ≥ 2` contour-shift identity and bound for primitive Dirichlet `L`-functions**:
there exists an absolute constant `C > 0` such that for every primitive nonprincipal character
`χ : DirichletCharacter ℂ q` and all real `x ≥ 2`, `T ≥ 2`, there exists `T' ∈ [T, T + 1]`
for which the truncated Perron integral on `Re s = 1 + 1 / log x` from `-T'` to `T'` equals
`-∑_{|Im ρ| ≤ T} m_ρ * (x ^ ρ / ρ) - (1 / 2) * log (x - 1) -
  (1 / 2) * χ (-1) * log (x + 1) + dirichletExplicitConst χ`
up to an error of norm at most `C * (x / T * (log (q * T * x)) ^ 2)`. -/
theorem exists_contour_shift_explicit_formula_all_T :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T →
        ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
          ‖(let c : ℝ := 1 + 1 / Real.log x
            ((2 * π : ℝ) : ℂ)⁻¹ *
              (∫ t in (-T')..T', (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
                TauCeti.perronIntegrand x c t) -
            (-(∑ ρ ∈ dirichletZeroFinset χ (-T) T,
                (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
              (1 / 2 : ℂ) * (Real.log (x - 1) : ℂ) -
              (1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ) +
              dirichletExplicitConst χ))‖ ≤
            C * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
  classical
  obtain ⟨C_hor, hC_hor, hhor⟩ := exists_horizontal_line_logDeriv_LFunction_le
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_LFunction_left_halfPlane_le
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_dirichletZeroCount_unit_band_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_two : ℝ := -(logDeriv riemannZeta ((2 : ℝ) : ℂ)).re
  have hC_two_nn : 0 ≤ C_two :=
    (norm_nonneg _).trans
      (norm_logDeriv_LFunction_le_of_le_re (1 : DirichletCharacter ℂ 1)
        (s := ((2 : ℝ) : ℂ)) one_lt_two (by simp))
  set C_hor' : ℝ := C_hor + C_two / (Real.log 2) ^ 2
  set C_edge : ℝ := 9 * C_hor' * Real.exp 1 / Real.log 2 + 10 * C_lhs / (Real.log 2) ^ 2
  set C_tot : ℝ := (2 * C_edge) / (2 * π) + 6 * C_cnt
  refine ⟨C_tot, by positivity, fun {q} _ χ hχ hne x T hx2 hT ↦ ?_⟩
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  obtain ⟨T', hT'lo, hT'hi, hno_zero, hhor_bd⟩ := hhor χ hχ hne T hT
  have hT'_pos : 0 < T' := by linarith
  refine ⟨T', hT'lo, hT'hi, ?_⟩
  set F : ℂ → ℂ := fun s ↦ -logDeriv χ.LFunction s * (x : ℂ) ^ s / s
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    (∫ t in (-T')..T', (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t)
  set Z_T : ℂ :=
    ∑ ρ ∈ dirichletZeroFinset χ (-T) T, (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
  set Z_main : ℂ := -Z_T - (1 / 2 : ℂ) * (Real.log (x - 1) : ℂ) -
    (1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ) + dirichletExplicitConst χ
  change ‖I_per - Z_main‖ ≤ C_tot * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2)
  have hlogT_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (T + 4)) :=
    Real.log_le_log zero_lt_two (by nlinarith)
  have hhor_ext : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv χ.LFunction ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
        C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 ∧
      ‖logDeriv χ.LFunction ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)‖ ≤
        C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := fun σ hσlo _ ↦ by
    rcases le_or_gt σ 2 with hle2 | hgt2
    · obtain ⟨htop, hbot⟩ := hhor_bd σ (by linarith) hle2
      have hsub_eq : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I := by push_cast; ring
      rw [hsub_eq]
      have hC_le : C_hor ≤ C_hor' := by
        dsimp only [C_hor']; linarith [div_nonneg hC_two_nn (sq_nonneg (Real.log 2))]
      exact ⟨htop.trans (by gcongr), hbot.trans (by gcongr)⟩
    · have hC2_le : C_two ≤ C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by
        have hsq : (Real.log 2) ^ 2 ≤ (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by gcongr
        calc C_two = (C_two / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hlog2.ne']
          _ ≤ (C_two / (Real.log 2) ^ 2) * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by gcongr
          _ ≤ C_hor' * (Real.log ((q : ℝ) * (T + 4))) ^ 2 := by
              dsimp only [C_hor']; nlinarith [sq_nonneg (Real.log ((q : ℝ) * (T + 4)))]
      exact ⟨(norm_logDeriv_LFunction_le_of_le_re χ one_lt_two (by simp; linarith)).trans hC2_le,
        (norm_logDeriv_LFunction_le_of_le_re χ one_lt_two (by simp; linarith)).trans hC2_le⟩
  have hsub_T : dirichletZeroFinset χ (-T) T ⊆ dirichletZeroFinset χ (-T') T' :=
    fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (mem_dirichletZeroFinset hne).mp hρ
      exact (mem_dirichletZeroFinset hne).mpr ⟨hL, h0, h1, by linarith, by linarith⟩
  have hsplit_Z : ∑ ρ ∈ dirichletZeroFinset χ (-T') T',
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) = Z_T +
      (∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) :=
    (Finset.sum_sdiff hsub_T).symm.trans (add_comm _ _)
  have hshift_bd := norm_zero_sum_sdiff_all_T_le hne hx2 hT hT'hi hC_cnt (hcnt χ hχ hne)
  set R_triv : ℕ → ℂ := fun M ↦
    TauCeti.Contour.residue F 0 + ∑ s ∈ negTrivialZeroFinset χ M, TauCeti.Contour.residue F s
  set I_left : ℕ → ℂ := fun M ↦
    ∫ y in (-T')..T', F (((-(2 * (M : ℝ) + 1 / 2) : ℝ) : ℂ) + (y : ℂ) * I)
  have hnorm_2piI : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  set E_seq : ℕ → ℂ := fun M ↦ I_per - (R_triv M - Z_T) - (2 * (π : ℂ) * I)⁻¹ * (I * I_left M)
  have hE_lim : Tendsto E_seq atTop (𝓝 (I_per - Z_main)) :=
    (((tendsto_const_nhds (x := I_per)).sub
      ((tendsto_residue_zero_add_sum_negTrivialZeroFinset hχ hne hx2).sub
        (tendsto_const_nhds (x := Z_T)))).sub
      ((tendsto_const_nhds (x := (2 * (π : ℂ) * I)⁻¹)).mul
        ((tendsto_const_nhds (x := (I : ℂ))).mul
          (tendsto_left_vertical_integral_zero hχ hne hx2 hT'_pos)))).trans
      (le_of_eq (congrArg 𝓝 (by dsimp only [Z_main]; ring)))
  refine le_of_tendsto hE_lim.norm (Eventually.of_forall fun M ↦ ?_)
  have hrect := rect_contour_shift_neg_two_mul_half hχ hne hx_pos hc_gt1 hT'_pos hno_zero M
  set a : ℝ := -(2 * (M : ℝ) + 1 / 2)
  set I_top : ℂ := ∫ σ in a..c, F ((σ : ℂ) + (T' : ℂ) * I)
  set I_bot : ℂ := ∫ σ in a..c, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
  have hE_eq : E_seq M = (2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot) -
      ∑ ρ ∈ dirichletZeroFinset χ (-T') T' \ dirichletZeroFinset χ (-T) T,
        (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    dsimp only [E_seq, I_per, R_triv, I_left, I_top, I_bot, a]
    linear_combination hrect - hsplit_Z
  have hI_top : ‖I_top‖ ≤ C_edge * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) :=
    norm_horizontal_explicitIntegrand_all_T_le hne hx2 hT
      (by rwa [abs_of_pos hT'_pos]) (by rwa [abs_of_pos hT'_pos])
      (fun ρ hL hEq ↦ hno_zero ρ hL (by rw [hEq, abs_of_pos hT'_pos]))
      (by positivity) hC_lhs (fun σ h1 h2 ↦ (hhor_ext σ h1 h2).1) (hlhs χ hχ hne) M
  have hI_bot : ‖I_bot‖ ≤ C_edge * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) :=
    norm_horizontal_explicitIntegrand_all_T_le hne hx2 hT
      (by rwa [abs_neg, abs_of_pos hT'_pos]) (by rwa [abs_neg, abs_of_pos hT'_pos])
      (fun ρ hL hEq ↦ hno_zero ρ hL (by rw [hEq, abs_neg, abs_of_pos hT'_pos]))
      (by positivity) hC_lhs (fun σ h1 h2 ↦ (hhor_ext σ h1 h2).2) (hlhs χ hχ hne) M
  rw [hE_eq]
  have h2pi_edge : ‖(2 * (π : ℂ) * I)⁻¹ * (I_top - I_bot)‖ ≤
      ((2 * C_edge) / (2 * π)) * (x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
    rw [norm_mul, hnorm_2piI]
    exact (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hI_top hI_bot)) (by positivity)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans
    ((add_le_add h2pi_edge hshift_bd).trans_eq (by dsimp only [C_tot]; ring))

/-- **Full Truncated Explicit Formula for Primitive Dirichlet Characters for All `x, T ≥ 2`**:
there exists an absolute constant `C > 0` such that for every primitive nonprincipal character
`χ : DirichletCharacter ℂ q` and all real `x ≥ 2`, `T ≥ 2`,
`‖psiZero x χ - (-∑_{|Im ρ| ≤ T} m_ρ * (x ^ ρ / ρ) - (1 / 2) * log (x - 1) -
  (1 / 2) * χ (-1) * log (x + 1) + dirichletExplicitConst χ)‖`
is bounded by
`C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
  x / T * (log (q * T * x)) ^ 2)`. -/
theorem exists_psiZero_explicit_formula_all_T :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 →
      ∀ (x T : ℝ), 2 ≤ x → 2 ≤ T →
        ‖psiZero x χ -
          (-(∑ ρ ∈ dirichletZeroFinset χ (-T) T,
              (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
            (1 / 2 : ℂ) * (Real.log (x - 1) : ℂ) -
            (1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ) +
            dirichletExplicitConst χ)‖ ≤
          C * (Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) +
            x / T * (Real.log ((q : ℝ) * T * x)) ^ 2) := by
  obtain ⟨C_per, hC_per, hper⟩ := exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow
  obtain ⟨C_sh, hC_sh, hsh⟩ := exists_contour_shift_explicit_formula_all_T
  refine ⟨C_per + C_sh, by positivity, fun {q} _ χ hχ hne x T hx2 hT ↦ ?_⟩
  obtain ⟨T', hT'lo, _, hsh_bd⟩ := hsh χ hχ hne x T hx2 hT
  have hper_bd := hper χ x T' hx2 (hT.trans hT'lo)
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hd_pos : 0 < Real.distOtherPrimePow x := Real.distOtherPrimePow_pos x
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast three_le_level_of_ne_one_dirichlet_bounds hne
  have hqT : (6 : ℝ) ≤ (q : ℝ) * T := by nlinarith
  have hlog_le : Real.log x ≤ Real.log ((q : ℝ) * T * x) :=
    Real.log_le_log hx_pos (by nlinarith)
  have hmin_le : Real.log x * min 1 (x / (T' * Real.distOtherPrimePow x)) ≤
      Real.log x * min 1 (x / (T * Real.distOtherPrimePow x)) :=
    mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (div_le_div_of_nonneg_left hx_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right hT'lo hd_pos.le))) hlogx_nn
  have htail_le : x * (Real.log x) ^ 2 / T' ≤ x / T * (Real.log ((q : ℝ) * T * x)) ^ 2 :=
    (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogx_nn hlog_le 2) hx_pos.le)
      (by linarith) hT'lo).trans_eq (by ring)
  set c : ℝ := 1 + 1 / Real.log x
  set I_per : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    (∫ t in (-T')..T', (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t)
  set Z_main : ℂ := -(∑ ρ ∈ dirichletZeroFinset χ (-T) T,
      (dirichletZeroOrder χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
    (1 / 2 : ℂ) * (Real.log (x - 1) : ℂ) -
    (1 / 2 : ℂ) * χ (-1) * (Real.log (x + 1) : ℂ) + dirichletExplicitConst χ
  have htri : ‖psiZero x χ - Z_main‖ ≤
      ‖I_per - psiZero x χ‖ + ‖I_per - Z_main‖ := by
    rw [norm_sub_rev I_per (psiZero x χ)]
    exact (norm_add_le (psiZero x χ - I_per) (I_per - Z_main)).trans_eq' (congrArg norm (by ring))
  set A : ℝ := Real.log x * min 1 (x / (T * Real.distOtherPrimePow x))
  set B : ℝ := x / T * (Real.log ((q : ℝ) * T * x)) ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg hlogx_nn (le_min zero_le_one (by positivity))
  have hper_AB : ‖I_per - psiZero x χ‖ ≤ C_per * (A + B) :=
    hper_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hmin_le htail_le) hC_per.le)
  have hsh_AB : ‖I_per - Z_main‖ ≤ C_sh * (A + B) :=
    hsh_bd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_nn) hC_sh.le)
  exact htri.trans ((add_le_add hper_AB hsh_AB).trans_eq (by ring))

end DirichletCharacter
