/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SchrodingerJost.CaratheodorySol
public import PaperLib.Analysis.ODE.SchrodingerJost.FaddeevPotential
public import PaperLib.Analysis.ODE.SchrodingerJost.JostSolution
public import PaperLib.Analysis.ODE.SchrodingerJost.LevinKernel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Uniqueness of Jost Solutions and Concrete Witnesses

Wronskian-reduction uniqueness for the right and left Jost solutions `ODE.jostRight` and
`ODE.jostLeft` of `-y'' + Q(x) y = ρ² y` (`Q ∈ L_{1,1}(ℝ)`, `0 ≤ ρ.im`), together with non-trivial
step-potential witnesses and boundary-condition sharpness under standard Lean axioms.

## Main declarations

- `ODE.eq_jostRight_of_isSchrodingerSol`, `ODE.eq_jostLeft_of_isSchrodingerSol`.
- Witnesses & sharpness: `ODE.isFaddeevPotential_indicator_Icc`,
  `ODE.levinKernelRight_indicator_unit_zero`, `ODE.isSchrodingerSol_free_twoWave_not_tendsto`.

## References

* Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and
  inverse scattering problems*, arXiv:2505.02169 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Metric Set Topology

/-- **Uniqueness of the right Jost solution**: if `Q ∈ L_{1,1}(ℝ)`, `0 ≤ ρ.im`, and `y` solves
`-y'' + Q y = ρ² y` with `y(x) e^{-i ρ x} → 1` as `x → ∞`, then `y = ODE.jostRight Q ρ`. -/
theorem eq_jostRight_of_isSchrodingerSol {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y)
    (htend : Tendsto (fun x : ℝ ↦ y x * Complex.exp (-Complex.I * ρ * (x : ℂ))) atTop (𝓝 1)) :
    y = jostRight Q ρ := by
  let f : ℝ → ℂ := jostRight Q ρ
  have hf : IsSchrodingerSol Q ρ f := hQ.isSchrodingerSol_jostRight hρ
  obtain ⟨hy_diff, _, _⟩ := isSchrodingerSol_iff.mp hy
  obtain ⟨hf_diff, _, _⟩ := isSchrodingerSol_iff.mp hf
  have hf_tend := hQ.tendsto_jostRight_mul_exp_atTop hρ
  let W : ℂ := f 0 * deriv y 0 - deriv f 0 * y 0
  have hW : ∀ x : ℝ, f x * deriv y x - deriv f x * y x = W := fun x ↦
    hf.wronskian_eq hQ.integrable.locallyIntegrable hy x 0
  let g : ℝ → ℂ := fun x ↦ f x * Complex.exp (-Complex.I * ρ * (x : ℂ))
  have hg_ev : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) ≤ ‖g x‖ := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hf_tend).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))] with x hx
    have h1 := norm_sub_rev (1 : ℂ) (g x) ▸ norm_sub_norm_le (1 : ℂ) (g x)
    linarith [norm_one (α := ℂ)]
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hg_ev
  let X₀ : ℝ := max X₁ 0
  have hg_ge : ∀ t ≥ X₀, (1 / 2 : ℝ) ≤ ‖g t‖ := fun t ht ↦ hX₁ t ((le_max_left X₁ 0).trans ht)
  have hf_ne : ∀ t ≥ X₀, f t ≠ 0 := fun t ht h0 ↦ by
    have := hg_ge t ht; simp [g, h0] at this; linarith
  let q : ℝ → ℂ := fun t ↦ y t / f t
  have hq_tend : Tendsto q atTop (𝓝 1) := by
    have hdiv := htend.div hf_tend one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop X₀] with t _
    exact mul_div_mul_right (y t) (f t) (Complex.exp_ne_zero (-Complex.I * ρ * (t : ℂ)))
  have hq_deriv : ∀ t ≥ X₀, HasDerivAt q (W / f t ^ 2) t := fun t ht ↦
    ((hy_diff t).hasDerivAt.div (hf_diff t).hasDerivAt (hf_ne t ht)).congr_deriv
      (by rw [← hW t]; ring)
  have hq_diff : ∀ x ≥ X₀, ∀ h ≥ (0 : ℝ), q (x + h) - q x = ∫ u in (0 : ℝ)..h, W / f (x + u) ^ 2 :=
    fun x hx h hh ↦ by
      have hcont_w : ContinuousOn (fun t : ℝ ↦ W / f t ^ 2) (uIcc x (x + h)) := by
        rw [uIcc_of_le (by linarith)]
        exact continuousOn_const.div ((hf_diff.continuous.pow 2).continuousOn)
          fun t ht ↦ pow_ne_zero 2 (hf_ne t (hx.trans ht.1))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := q) (a := x) (b := x + h)
        (fun t ht ↦ hq_deriv t (hx.trans (by rw [uIcc_of_le (by linarith)] at ht; exact ht.1)))
        hcont_w.intervalIntegrable
      have hsh := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (fun t ↦ W / f t ^ 2) x
      rw [add_zero] at hsh; exact hftc.symm.trans hsh.symm
  have hW_int_zero : ∀ h ≥ (0 : ℝ),
      ∫ u in (0 : ℝ)..h, W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ)) = 0 := fun h hh ↦ by
    have ht_lhs : Tendsto
        (fun x : ℝ ↦ (q (x + h) - q x) * Complex.exp (2 * Complex.I * ρ * (x : ℂ)))
        atTop (𝓝 0) := by
      have hqd : Tendsto (fun x : ℝ ↦ q (x + h) - q x) atTop (𝓝 0) := by
        simpa using (hq_tend.comp (tendsto_atTop_add_const_right atTop h tendsto_id)).sub hq_tend
      rw [tendsto_iff_norm_sub_tendsto_zero] at hqd ⊢
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqd
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; rw [sub_zero, sub_zero, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp [Complex.mul_re, Complex.mul_im]; nlinarith)
    let F : ℝ → ℝ → ℂ := fun x u ↦ W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ)) / g (x + u) ^ 2
    have hF_eq :
        (fun x : ℝ ↦ (q (x + h) - q x) * Complex.exp (2 * Complex.I * ρ * (x : ℂ))) =ᶠ[atTop]
          fun x : ℝ ↦ ∫ u in (0 : ℝ)..h, F x u := by
      filter_upwards [eventually_ge_atTop X₀] with x hx
      rw [hq_diff x hx h hh, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hh] at hu
      have hfnz := hf_ne (x + u) (by linarith [hu.1])
      have hexnz := Complex.exp_ne_zero (-Complex.I * ρ * ((x + u : ℝ) : ℂ))
      dsimp [F, g]; rw [mul_pow, ← Complex.exp_natCast_mul, Nat.cast_ofNat]
      have hex_prod : Complex.exp (-2 * Complex.I * ρ * (u : ℂ)) =
          Complex.exp (2 * Complex.I * ρ * (x : ℂ)) *
            Complex.exp (2 * (-Complex.I * ρ * ((x + u : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hex_prod]; field_simp [hfnz, hexnz]
    have ht_rhs : Tendsto (fun x : ℝ ↦ ∫ u in (0 : ℝ)..h, F x u) atTop
        (𝓝 (∫ u in (0 : ℝ)..h, W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ)))) := by
      let B : ℝ := 4 * ‖W‖ * Real.exp (2 * ρ.im * h)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [eventually_ge_atTop X₀] with x hx
        have hc_num : Continuous (fun u : ℝ ↦ W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ))) := by
          fun_prop
        have hc_g : Continuous g := hf_diff.continuous.mul
          (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * ρ * (t : ℂ)))
        have hcont : ContinuousOn (F x) (uIcc 0 h) := by
          rw [uIcc_of_le hh]
          exact hc_num.continuousOn.div
            (((hc_g.comp (continuous_const.add continuous_id)).pow 2).continuousOn)
            fun u hu ↦ pow_ne_zero 2 fun h0 ↦ by
              have := hg_ge (x + u) (by linarith [hu.1]); simp [h0] at this; linarith
        exact (hcont.aestronglyMeasurable (by measurability)).mono_set uIoc_subset_uIcc
      · filter_upwards [eventually_ge_atTop X₀] with x hx
        refine Filter.Eventually.of_forall fun u hu ↦ ?_; rw [uIoc_of_le hh] at hu
        have hg_u : (1 / 2 : ℝ) ≤ ‖g (x + u)‖ := hg_ge (x + u) (by linarith [hu.1])
        have hg_sq : (1 / 4 : ℝ) ≤ ‖g (x + u) ^ 2‖ := by rw [norm_pow]; nlinarith
        have hex_u : ‖Complex.exp (-2 * Complex.I * ρ * (u : ℂ))‖ ≤ Real.exp (2 * ρ.im * h) := by
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
          have hre : (-2 * Complex.I * ρ * (u : ℂ)).re = 2 * ρ.im * u := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]; nlinarith [hu.2]
        dsimp [F]; rw [norm_div, norm_mul]
        calc ‖W‖ * ‖Complex.exp (-2 * Complex.I * ρ * (u : ℂ))‖ / ‖g (x + u) ^ 2‖
            ≤ ‖W‖ * Real.exp (2 * ρ.im * h) / (1 / 4) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hex_u (norm_nonneg _))
                (by positivity) hg_sq
          _ = B := by dsimp [B]; ring
      · refine Filter.Eventually.of_forall fun u _ ↦ ?_
        have hg_lim : Tendsto (fun x : ℝ ↦ g (x + u) ^ 2) atTop (𝓝 1) := by
          have h := (hf_tend.comp (tendsto_atTop_add_const_right atTop u tendsto_id)).pow 2
          rwa [one_pow] at h
        have hdiv : Tendsto (fun x : ℝ ↦
            W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ)) / g (x + u) ^ 2) atTop
            (𝓝 (W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ)) / 1)) :=
          tendsto_const_nhds.div hg_lim one_ne_zero
        simpa only [F, div_one] using hdiv
    exact tendsto_nhds_unique (ht_rhs.congr' hF_eq.symm) ht_lhs
  have hW_zero : W = 0 := by
    let φ : ℝ → ℂ := fun h ↦ ∫ u in (0 : ℝ)..h, W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ))
    have hc : Continuous (fun u : ℝ ↦ W * Complex.exp (-2 * Complex.I * ρ * (u : ℂ))) := by fun_prop
    have hd1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 1)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hd0 : HasDerivAt φ 0 1 := (hasDerivAt_const (1 : ℝ) (0 : ℂ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds one_pos] with h hh; exact hW_int_zero h (mem_Ioi.mp hh).le
    exact (mul_eq_zero.mp (hd1.unique hd0)).resolve_right (Complex.exp_ne_zero _)
  have hqX₀ : q X₀ = 1 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with h hh
      have h0 : q (X₀ + h) - q X₀ = 0 := by rw [hq_diff X₀ le_rfl h hh, hW_zero]; simp
      exact (sub_eq_zero.mp h0).symm)
    (hq_tend.comp (tendsto_atTop_add_const_left atTop X₀ tendsto_id))
  have hyX₀ : y X₀ = f X₀ := (div_eq_one_iff_eq (hf_ne X₀ le_rfl)).mp hqX₀
  have hdyX₀ : deriv y X₀ = deriv f X₀ := by
    have hw0 := hW X₀; rw [hW_zero, hyX₀] at hw0
    exact sub_eq_zero.mp <| (mul_eq_zero.mp
      (show f X₀ * (deriv y X₀ - deriv f X₀) = 0 by linear_combination hw0)).resolve_left
      (hf_ne X₀ le_rfl)
  funext x; refine sub_eq_zero.mp ?_
  have hsub_deriv : deriv (fun t ↦ y t - f t) X₀ = 0 := by
    have hdsub : HasDerivAt (fun t : ℝ ↦ y t - f t) (deriv y X₀ - deriv f X₀) X₀ :=
      (hy_diff X₀).hasDerivAt.sub (hf_diff X₀).hasDerivAt
    rw [hdsub.deriv, hdyX₀, sub_self]
  exact eq_zero_of_isSchrodingerSol_eq_zero hQ.integrable.locallyIntegrable
    (hy.sub hQ.integrable.locallyIntegrable hf) (sub_eq_zero.mpr hyX₀) hsub_deriv x

/-- **Uniqueness of the left Jost solution**: if `Q ∈ L_{1,1}(ℝ)`, `0 ≤ ρ.im`, and `y` solves
`-y'' + Q y = ρ² y` with `y(x) e^{i ρ x} → 1` as `x → -∞`, then `y = ODE.jostLeft Q ρ`. -/
theorem eq_jostLeft_of_isSchrodingerSol {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {ρ : ℂ}
    (hρ : 0 ≤ ρ.im) {y : ℝ → ℂ} (hy : IsSchrodingerSol Q ρ y)
    (htend : Tendsto (fun x : ℝ ↦ y x * Complex.exp (Complex.I * ρ * (x : ℂ))) atBot (𝓝 1)) :
    y = jostLeft Q ρ := by
  have hneg := eq_jostRight_of_isSchrodingerSol hQ.comp_neg hρ hy.comp_neg <|
    (htend.comp Filter.tendsto_neg_atTop_atBot).congr fun x ↦ by simp [mul_neg]
  funext x; simpa [jostLeft_apply] using congrFun hneg (-x)

/-- Any compact-interval step potential `(Set.Icc a b).indicator (fun _ ↦ c)` belongs to
`ODE.IsFaddeevPotential`. -/
theorem isFaddeevPotential_indicator_Icc (a b : ℝ) (c : ℂ) :
    IsFaddeevPotential ((Icc a b).indicator fun _ ↦ c) := by
  rw [isFaddeevPotential_def]
  have hc : Continuous (fun x : ℝ ↦ (1 + |x|) • c) :=
    (continuous_const.add continuous_abs).smul continuous_const
  refine ((integrable_indicator_iff measurableSet_Icc).mpr
    (hc.continuousOn.integrableOn_Icc (a := a) (b := b))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- Non-degenerate evaluation `ODE.levinKernelRight (𝟏_{[0, 1]}) 0 0 = 1 / 2`. -/
theorem levinKernelRight_indicator_unit_zero :
    levinKernelRight ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)) 0 0 = 1 / 2 := by
  have hset : Ioi (0 : ℝ) ∩ Icc 0 1 = Ioc 0 1 :=
    Set.ext fun s ↦ ⟨fun ⟨h0, ⟨_, h1⟩⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, ⟨h0.le, h1⟩⟩⟩
  rw [levinKernelRight_same, setIntegral_indicator measurableSet_Icc, hset,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]; simp

/-- **Sharpness of the `atTop` Jost boundary condition**: for every `ρ : ℂ` with `0 ≤ ρ.im`, the
two-wave free solution `x ↦ e^{i ρ x} + e^{-i ρ x}` solves `-y'' = ρ² y` on `ℝ` (`Q = 0`) and
violates the right Jost condition `y(x) e^{-i ρ x} → 1` as `x → ∞`. -/
theorem isSchrodingerSol_free_twoWave_not_tendsto {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    IsSchrodingerSol 0 ρ (fun x : ℝ ↦
        Complex.exp (Complex.I * ρ * (x : ℂ)) + Complex.exp (-Complex.I * ρ * (x : ℂ))) ∧
    ¬ Tendsto (fun x : ℝ ↦
        (Complex.exp (Complex.I * ρ * (x : ℂ)) + Complex.exp (-Complex.I * ρ * (x : ℂ))) *
          Complex.exp (-Complex.I * ρ * (x : ℂ))) atTop (𝓝 1) := by
  have hsum := (isFaddeevPotential_zero.isSchrodingerSol_jostRight hρ).add
    isFaddeevPotential_zero.integrable.locallyIntegrable
    (isFaddeevPotential_zero.isSchrodingerSol_jostLeft hρ)
  rw [show (fun x : ℝ ↦ jostRight 0 ρ x + jostLeft 0 ρ x) = fun x : ℝ ↦
      Complex.exp (Complex.I * ρ * (x : ℂ)) + Complex.exp (-Complex.I * ρ * (x : ℂ)) from
    funext fun x ↦ by rw [jostRight_zero, jostLeft_zero]] at hsum
  refine ⟨hsum, fun htend ↦ ?_⟩
  have heq := congrFun (eq_jostRight_of_isSchrodingerSol isFaddeevPotential_zero hρ hsum htend) 0
  rw [jostRight_zero] at heq; simp at heq

end ODE
