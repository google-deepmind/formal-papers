module

public import PaperLib.Analysis.Fourier.KontorovichLebedev.MacdonaldComplex
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrderHankel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.HankelRay

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Complex-Order `besselKComplex` ODE, Wronskian, and Weighted `L²` Solution Basis

Imaginary-order complex modified Bessel differential equation, Wronskian of `I_{i τ}` and
`K_{i τ}`, complete `C^2` solution basis on `(0, R)`, weighted `L^2((0, ∞), r dr)` integrability
criterion, and ray non-vanishing witnesses.

## Main declarations

* `Complex.hasDerivAt_besselKComplex_mul`,
  `Complex.sq_mul_deriv_deriv_besselKComplex_sub_of_sin_ne_zero`,
  `Complex.radialBesselOp_besselKComplex_mul_of_sin_ne_zero`,
  `Complex.radialBesselOp_besselKComplex_I_mul`, `Complex.wronskian_besselI_besselKComplex_I_mul`,
  `Complex.radialImagBesselODE_iff_eq_linearComb`,
  `Complex.eq_and_eq_of_eqOn_besselI_add_besselKComplex`: ODE, Wronskian, and `C^2` basis.
* `Complex.integrableOn_mul_norm_besselKComplex_I_mul_sq`,
  `Complex.integrableOn_mul_norm_besselI_add_besselKComplex_sq_iff`,
  `Complex.exists_pos_besselKComplex_I_mul_ne_zero`: weighted `L^2((0, ∞), r dr)` criterion and
  ray non-vanishing witness for imaginary-order modified Bessel functions.

## References

* Edilberto O. Silva, Sérgio C. Ulhoa, Fabiano M. Andrade, Cleverson Filgueiras, R. G. G.
  Amorin, *Quantum motion of a point particle in the presence of the Aharonov--Bohm potential in
  curved space*, arXiv:1502.07151 (2015) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Complex

open PaperLib.Complex

private lemma analyticAt_besselKComplex_right (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (besselKComplex ν) z :=
  (differentiableOn_besselKComplex_right ν).analyticAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hz)

private lemma differentiableAt_besselKComplex_right (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (besselKComplex ν) z :=
  (analyticAt_besselKComplex_right ν hz).differentiableAt

/-- Derivative of the radial slice `r ↦ PaperLib.Complex.besselKComplex ν (β * r)` for `ν : ℂ`,
`0 < β.re`, and `0 < r`. -/
theorem hasDerivAt_besselKComplex_mul (ν : ℂ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ besselKComplex ν (β * (s : ℂ)))
      (β * deriv (besselKComplex ν) (β * (r : ℂ))) r := by
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  exact ((differentiableAt_besselKComplex_right ν hβr).hasDerivAt.comp r hlin).congr_deriv
    (mul_comm _ _)

private lemma hasDerivAt_deriv_besselKComplex_mul (ν : ℂ) {β : ℂ} (hβ : 0 < β.re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (fun s : ℝ ↦ besselKComplex ν (β * (s : ℂ))))
      (β ^ 2 * deriv (deriv (besselKComplex ν)) (β * (r : ℂ))) r := by
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  have hev : deriv (fun s : ℝ ↦ besselKComplex ν (β * (s : ℂ))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ β * deriv (besselKComplex ν) (β * (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using
      (hasDerivAt_besselKComplex_mul ν hβ hs).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  exact (((((analyticAt_besselKComplex_right ν hβr).deriv.differentiableAt.hasDerivAt).comp r
    hlin).const_mul β).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma besselKComplex_eq_of_sin_ne_zero {ν : ℂ} (hsin : sin ((Real.pi : ℂ) * ν) ≠ 0)
    {w : ℂ} (hw : 0 < w.re) :
    besselKComplex ν w =
      ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * ν))) * (besselI (-ν) w - besselI ν w) := by
  have hden : 2 * sin ((Real.pi : ℂ) * ν) ≠ 0 := mul_ne_zero two_ne_zero hsin
  apply mul_left_cancel₀ hden
  rw [two_mul_sin_pi_mul_besselKComplex hw]; field_simp [hden]

private lemma deriv_besselKComplex_eq_of_sin_ne_zero {ν : ℂ} (hsin : sin ((Real.pi : ℂ) * ν) ≠ 0)
    {w : ℂ} (hw : 0 < w.re) :
    deriv (besselKComplex ν) w =
      ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * ν))) *
        (deriv (besselI (-ν)) w - deriv (besselI ν) w) := by
  have hws : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
  have hev : besselKComplex ν =ᶠ[𝓝 w] fun u ↦
      ((Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * ν))) * (besselI (-ν) u - besselI ν u) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with u hu using
      besselKComplex_eq_of_sin_ne_zero hsin hu
  exact ((((differentiableAt_besselI (-ν) hws).hasDerivAt.sub
    (differentiableAt_besselI ν hws).hasDerivAt).const_mul _).congr_of_eventuallyEq hev).deriv

/-- Complex modified Bessel ODE for `PaperLib.Complex.besselKComplex ν` when `sin (π * ν) ≠ 0` and
`0 < z.re`. -/
theorem sq_mul_deriv_deriv_besselKComplex_sub_of_sin_ne_zero {ν : ℂ}
    (hsin : sin ((Real.pi : ℂ) * ν) ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    z ^ 2 * deriv (deriv (besselKComplex ν)) z + z * deriv (besselKComplex ν) z -
      (z ^ 2 + ν ^ 2) * besselKComplex ν z = 0 := by
  set c : ℂ := (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * ν))
  have hzs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
  have hev1 : deriv (besselKComplex ν) =ᶠ[𝓝 z]
      fun w ↦ c * (deriv (besselI (-ν)) w - deriv (besselI ν) w) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw using
      deriv_besselKComplex_eq_of_sin_ne_zero hsin hw
  have hd2 : deriv (deriv (besselKComplex ν)) z =
      c * (deriv (deriv (besselI (-ν))) z - deriv (deriv (besselI ν)) z) :=
    (((((analyticAt_besselI (-ν) hzs).deriv.differentiableAt.hasDerivAt).sub
      ((analyticAt_besselI ν hzs).deriv.differentiableAt.hasDerivAt)).const_mul
      c).congr_of_eventuallyEq hev1).deriv
  rw [besselKComplex_eq_of_sin_ne_zero hsin hz, deriv_besselKComplex_eq_of_sin_ne_zero hsin hz, hd2]
  have hode_m := sq_mul_deriv_deriv_besselI_sub (-ν) hzs
  rw [neg_sq] at hode_m
  linear_combination c * hode_m - c * sq_mul_deriv_deriv_besselI_sub ν hzs

/-- Radial differential operator eigenvalue form for `PaperLib.Complex.besselKComplex ν` when
`sin (π * ν) ≠ 0`, `0 < β.re`, and `0 < r`. -/
theorem radialBesselOp_besselKComplex_mul_of_sin_ne_zero {ν : ℂ}
    (hsin : sin ((Real.pi : ℂ) * ν) ≠ 0) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    -deriv (deriv (fun s : ℝ ↦ besselKComplex ν (β * (s : ℂ)))) r -
      (r : ℂ)⁻¹ * deriv (fun s : ℝ ↦ besselKComplex ν (β * (s : ℂ))) r +
      (ν ^ 2 / (r : ℂ) ^ 2) * besselKComplex ν (β * (r : ℂ)) =
      -(β ^ 2) * besselKComplex ν (β * (r : ℂ)) := by
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  rw [(hasDerivAt_besselKComplex_mul ν hβ hr).deriv,
    (hasDerivAt_deriv_besselKComplex_mul ν hβ hr).deriv]
  field_simp [ofReal_ne_zero.mpr hr.ne']
  linear_combination -(sq_mul_deriv_deriv_besselKComplex_sub_of_sin_ne_zero hsin hβr)

private lemma sin_pi_mul_I_mul_ne_zero {τ : ℝ} (hτ : τ ≠ 0) :
    sin ((Real.pi : ℂ) * (I * (τ : ℂ))) ≠ 0 := by
  rw [show (Real.pi : ℂ) * (I * (τ : ℂ)) = ((Real.pi * τ : ℝ) : ℂ) * I by push_cast; ring,
    sin_mul_I, ← ofReal_sinh]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hτ)))
    I_ne_zero

/-- Radial differential operator eigenvalue form for purely imaginary order
`PaperLib.Complex.besselKComplex (I * τ)` when `τ ≠ 0`, `0 < β.re`, and `0 < r`:
`-f''(r) - r⁻¹ f'(r) - (τ² / r²) f(r) = -β² f(r)`. -/
theorem radialBesselOp_besselKComplex_I_mul {τ : ℝ} (hτ : τ ≠ 0) {β : ℂ} (hβ : 0 < β.re)
    {r : ℝ} (hr : 0 < r) :
    -deriv (deriv (fun s : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ)))) r -
      (r : ℂ)⁻¹ * deriv (fun s : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ))) r -
      ((τ : ℂ) ^ 2 / (r : ℂ) ^ 2) * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) =
      -(β ^ 2) * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) := by
  have h := radialBesselOp_besselKComplex_mul_of_sin_ne_zero (sin_pi_mul_I_mul_ne_zero hτ) hβ hr
  rw [show (I * (τ : ℂ)) ^ 2 = -((τ : ℂ) ^ 2) by rw [mul_pow, I_sq]; ring] at h
  linear_combination h

private lemma sq_mul_deriv_deriv_besselKComplex_I_mul_mul_sub {τ : ℝ} (hτ : τ ≠ 0)
    {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ 2 * deriv (deriv (fun s : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ)))) r +
      (r : ℂ) * deriv (fun s : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ))) r -
      (β ^ 2 * (r : ℂ) ^ 2 - (τ : ℂ) ^ 2) * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) = 0 := by
  have h := radialBesselOp_besselKComplex_I_mul hτ hβ hr
  field_simp [ofReal_ne_zero.mpr hr.ne'] at h; linear_combination -h

/-- **Complex Wronskian of `I_{i τ}` and `K_{i τ}`** on `{z : ℂ | 0 < z.re}` for `τ ≠ 0`:
`I_{i τ}(z) * K_{i τ}'(z) - I_{i τ}'(z) * K_{i τ}(z) = -(1 / z)`. -/
theorem wronskian_besselI_besselKComplex_I_mul {τ : ℝ} (hτ : τ ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    besselI (I * (τ : ℂ)) z * deriv (besselKComplex (I * (τ : ℂ))) z -
      deriv (besselI (I * (τ : ℂ))) z * besselKComplex (I * (τ : ℂ)) z = -(1 / z) := by
  set ν : ℂ := I * (τ : ℂ)
  have hν_ne : ν ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hτ)
  have hsin : sin ((Real.pi : ℂ) * ν) ≠ 0 := sin_pi_mul_I_mul_ne_zero hτ
  let W : ℂ → ℂ := fun w ↦
    besselI ν w * deriv (besselKComplex ν) w - deriv (besselI ν) w * besselKComplex ν w
  let g : ℂ → ℂ := fun w ↦ w * W w
  have hg_deriv : ∀ w ∈ {u : ℂ | 0 < u.re}, HasDerivAt g 0 w := fun w hw ↦ by
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    have hws : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    have hW : HasDerivAt W (besselI ν w * deriv (deriv (besselKComplex ν)) w -
        deriv (deriv (besselI ν)) w * besselKComplex ν w) w :=
      ((((differentiableAt_besselI ν hws).hasDerivAt).mul
        ((analyticAt_besselKComplex_right ν hw).deriv.differentiableAt.hasDerivAt)).sub
        (((analyticAt_besselI ν hws).deriv.differentiableAt.hasDerivAt).mul
          ((differentiableAt_besselKComplex_right ν hw).hasDerivAt))).congr_deriv (by ring)
    refine ((hasDerivAt_id' w).mul hW).congr_deriv ?_
    apply mul_left_cancel₀ hw_ne
    dsimp only [W, id_eq]; rw [mul_zero]
    linear_combination besselI ν w * sq_mul_deriv_deriv_besselKComplex_sub_of_sin_ne_zero hsin hw -
      besselKComplex ν w * sq_mul_deriv_deriv_besselI_sub ν hws
  have hg_const : ∀ x : ℝ, 0 < x → g (x : ℂ) = g z := fun x hx ↦
    (isOpen_lt continuous_const continuous_re).is_const_of_deriv_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected
      (fun w hw ↦ (hg_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hg_deriv w hw).deriv) (by simpa using hx) hz
  set C : ℂ := (Real.pi : ℂ) / (2 * sin ((Real.pi : ℂ) * ν))
  have hg_x : ∀ x : ℝ, 0 < x →
      g (x : ℂ) = C * ((x : ℂ) * (besselI ν (x : ℂ) * besselI (-ν + 1) (x : ℂ) -
          besselI (ν + 1) (x : ℂ) * besselI (-ν) (x : ℂ)) -
        2 * ν * (besselI ν (x : ℂ) * besselI (-ν) (x : ℂ))) := fun x hx ↦ by
    have hx_re : 0 < (x : ℂ).re := by simpa using hx
    have hxs : (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hx_re)
    dsimp only [g, W, C]
    rw [besselKComplex_eq_of_sin_ne_zero hsin hx_re,
      deriv_besselKComplex_eq_of_sin_ne_zero hsin hx_re, deriv_besselI ν hxs,
      deriv_besselI (-ν) hxs]
    field_simp [ofReal_ne_zero.mpr hx.ne', hsin]; ring
  have hH_lim : ∀ b : ℂ, Tendsto (fun x : ℝ ↦ regularizedHGFun 0 {b} (((x : ℂ) / 2) ^ 2))
      (𝓝[>] 0) (𝓝 (Gamma b)⁻¹) := fun b ↦ by
    have hcont : Continuous (regularizedHGFun 0 {b}) := continuous_iff_continuousAt.mpr fun w ↦
      (hasDerivAt_regularizedHGFun_zero_singleton b w).continuousAt
    simpa [regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton, Function.comp_def] using
      ((hcont.comp (by fun_prop : Continuous fun x : ℝ ↦ ((x : ℂ) / 2) ^ 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hI_prod_lim : Tendsto (fun x : ℝ ↦ besselI ν (x : ℂ) * besselI (-ν) (x : ℂ))
      (𝓝[>] 0) (𝓝 ((Gamma (ν + 1))⁻¹ * (Gamma (-ν + 1))⁻¹)) := by
    refine ((hH_lim (ν + 1)).mul (hH_lim (-ν + 1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hpow : ((x : ℂ) / 2) ^ ν * ((x : ℂ) / 2) ^ (-ν) = 1 := by
      rw [← cpow_add _ _ (div_ne_zero (ofReal_ne_zero.mpr hx.ne') two_ne_zero),
        add_neg_cancel, cpow_zero]
    rw [besselI_def, besselI_def]
    linear_combination -(regularizedHGFun 0 {ν + 1} (((x : ℂ) / 2) ^ 2) *
      regularizedHGFun 0 {-ν + 1} (((x : ℂ) / 2) ^ 2)) * hpow
  have hI_bdd : ∀ μ : ℂ, μ.re = 0 →
      (fun x : ℝ ↦ besselI μ (x : ℂ)) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := fun μ hμ_re ↦ by
    have h1 : (fun x : ℝ ↦ ((x : ℂ) / 2) ^ μ) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos (half_pos hx) μ, hμ_re, Real.rpow_zero, norm_one, one_mul]
    have hH_bdd : (fun x : ℝ ↦ regularizedHGFun 0 {μ + 1} (((x : ℂ) / 2) ^ 2)) =O[𝓝[>] 0]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound (‖(Gamma (μ + 1))⁻¹‖ + 1) ?_
      filter_upwards [(hH_lim (μ + 1)).norm.eventually
        (Iio_mem_nhds (by linarith : ‖(Gamma (μ + 1))⁻¹‖ < ‖(Gamma (μ + 1))⁻¹‖ + 1))]
        with x hx
      simpa using hx.le
    simpa [besselI_def] using h1.mul hH_bdd
  have hI_one_zero : ∀ μ : ℂ, μ.re = 0 →
      Tendsto (fun x : ℝ ↦ besselI (μ + 1) (x : ℂ)) (𝓝[>] 0) (𝓝 0) := fun μ hμ_re ↦ by
    have hpow : Tendsto (fun x : ℝ ↦ ((x : ℂ) / 2) ^ (μ + 1)) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      refine hhalf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos (half_pos hx) (μ + 1), add_re, hμ_re, one_re, zero_add,
        Real.rpow_one]
    simpa [besselI_def] using hpow.mul (hH_lim (μ + 1 + 1))
  have hcross_lim : Tendsto (fun x : ℝ ↦ (x : ℂ) *
      (besselI ν (x : ℂ) * besselI (-ν + 1) (x : ℂ) -
        besselI (ν + 1) (x : ℂ) * besselI (-ν) (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    have hmul_zero : ∀ μ₁ μ₂ : ℂ, μ₁.re = 0 → μ₂.re = 0 →
        Tendsto (fun x : ℝ ↦ besselI μ₁ (x : ℂ) * besselI (μ₂ + 1) (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      intro μ₁ μ₂ h1 h2
      obtain ⟨M, hM⟩ := (hI_bdd μ₁ h1).bound
      refine squeeze_zero_norm' ?_ (by simpa using (hI_one_zero μ₂ h2).norm.const_mul M)
      filter_upwards [hM] with x hx
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (by simpa using hx) (norm_nonneg _)
    have hA := hmul_zero ν (-ν) (by simp [ν]) (by simp [ν])
    have hB : Tendsto (fun x : ℝ ↦ besselI (ν + 1) (x : ℂ) * besselI (-ν) (x : ℂ))
        (𝓝[>] 0) (𝓝 0) :=
      (hmul_zero (-ν) ν (by simp [ν]) (by simp [ν])).congr fun _ ↦ mul_comm _ _
    simpa using ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul (hA.sub hB)
  have hg_lim : Tendsto (fun x : ℝ ↦ g (x : ℂ)) (𝓝[>] 0)
      (𝓝 (C * (0 - 2 * ν * ((Gamma (ν + 1))⁻¹ * (Gamma (-ν + 1))⁻¹)))) :=
    ((hcross_lim.sub (hI_prod_lim.const_mul (2 * ν))).const_mul C).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hg_x x hx).symm)
  have hval : C * (0 - 2 * ν * ((Gamma (ν + 1))⁻¹ * (Gamma (-ν + 1))⁻¹)) = -1 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hprod : (Gamma (ν + 1))⁻¹ * (Gamma (-ν + 1))⁻¹ =
        sin ((Real.pi : ℂ) * ν) / ((Real.pi : ℂ) * ν) := by
      rw [show -ν + 1 = 1 - ν by ring, Gamma_add_one ν hν_ne, ← mul_inv,
        show ν * Gamma ν * Gamma (1 - ν) = ν * (Gamma ν * Gamma (1 - ν)) by ring,
        Gamma_mul_Gamma_one_sub ν]
      field_simp [hν_ne, hpi]
    dsimp only [C]; rw [hprod]; field_simp [hν_ne, hsin, hpi]; ring
  rw [hval] at hg_lim
  have hg_const_lim : Tendsto (fun x : ℝ ↦ g (x : ℂ)) (𝓝[>] 0) (𝓝 (g z)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hg_const x hx).symm)
  have hgz : g z = -1 := tendsto_nhds_unique hg_const_lim hg_lim
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  apply mul_left_cancel₀ hz0; change g z = z * -(1 / z); rw [hgz]; field_simp [hz0]

private lemma wronskian_besselI_mul_besselKComplex_I_mul_mul {τ : ℝ} (hτ : τ ≠ 0)
    {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    besselI (I * (τ : ℂ)) (β * (r : ℂ)) *
        deriv (fun s : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ))) r -
      deriv (fun s : ℝ ↦ besselI (I * (τ : ℂ)) (β * (s : ℂ))) r *
        besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) = -(1 / (r : ℂ)) := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  rw [(hasDerivAt_besselKComplex_mul (I * (τ : ℂ)) hβ hr).deriv,
    (hasDerivAt_besselI_mul (I * (τ : ℂ)) hβ hr).deriv]
  calc _ = β * (besselI (I * (τ : ℂ)) (β * (r : ℂ)) *
            deriv (besselKComplex (I * (τ : ℂ))) (β * (r : ℂ)) -
          deriv (besselI (I * (τ : ℂ))) (β * (r : ℂ)) *
            besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))) := by ring
    _ = -(1 / (r : ℂ)) := by
        rw [wronskian_besselI_besselKComplex_I_mul hτ hβr]
        field_simp [hβ0, ofReal_ne_zero.mpr hr.ne']

private lemma hasDerivAt_deriv_besselI_mul_c (ν : ℂ) {β : ℂ} (hβ : 0 < β.re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (fun s : ℝ ↦ besselI ν (β * (s : ℂ))))
      (β ^ 2 * deriv (deriv (besselI ν)) (β * (r : ℂ))) r := by
  have hβr : β * (r : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by simpa [mul_re] using mul_pos hβ hr))
  have hev : deriv (fun s : ℝ ↦ besselI ν (β * (s : ℂ))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ β * deriv (besselI ν) (β * (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using (hasDerivAt_besselI_mul ν hβ hs).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  exact (((((analyticAt_besselI ν hβr).deriv.differentiableAt.hasDerivAt).comp r
    hlin).const_mul β).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_mul_wronskian_imag_zero {q : ℂ} {u v : ℝ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hu1 : HasDerivAt u (deriv u r) r) (hu2 : HasDerivAt (deriv u) (deriv (deriv u) r) r)
    (hv1 : HasDerivAt v (deriv v r) r) (hv2 : HasDerivAt (deriv v) (deriv (deriv v) r) r)
    (hu_ode : (r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r - q * u r = 0)
    (hv_ode : (r : ℂ) ^ 2 * deriv (deriv v) r + (r : ℂ) * deriv v r - q * v r = 0) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (u s * deriv v s - deriv u s * v s)) 0 r := by
  refine ((by simpa using (hasDerivAt_id (r : ℂ)).comp_ofReal :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r).mul ((hu1.mul hv2).sub (hu2.mul hv1))).congr_deriv ?_
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hr)
  simp only [Pi.sub_apply, Pi.mul_apply, mul_zero]
  linear_combination u r * hv_ode - v r * hu_ode

/-- **Complete `C^2` solution basis for the scaled imaginary-order radial modified Bessel ODE on
`(0, R)`**: for `τ ≠ 0`, `0 < β.re`, `0 < R`, and `u : ℝ → ℂ` with `u` and `deriv u`
differentiable on `Set.Ioo 0 R`, `u` satisfies
`r^2 u''(r) + r u'(r) - (β^2 r^2 - τ^2) u(r) = 0` on `Set.Ioo 0 R` if and only if
`u r = c * besselI (I * τ) (β * r) + d * besselKComplex (I * τ) (β * r)` on `Set.Ioo 0 R` for
some `c, d : ℂ`. -/
theorem radialImagBesselODE_iff_eq_linearComb {τ : ℝ} (hτ : τ ≠ 0) {β : ℂ} (hβ : 0 < β.re)
    {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ} (hu1 : DifferentiableOn ℝ u (Ioo 0 R))
    (hu2 : DifferentiableOn ℝ (deriv u) (Ioo 0 R)) :
    (∀ r ∈ Ioo 0 R,
      (r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r -
        (β ^ 2 * (r : ℂ) ^ 2 - (τ : ℂ) ^ 2) * u r = 0) ↔
      ∃ c d : ℂ, ∀ r ∈ Ioo 0 R,
        u r = c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
          d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) := by
  let uI : ℝ → ℂ := fun s ↦ besselI (I * (τ : ℂ)) (β * (s : ℂ))
  let uK : ℝ → ℂ := fun s ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ))
  have huI1 : ∀ s : ℝ, 0 < s → HasDerivAt uI (deriv uI s) s := fun s hs ↦
    (hasDerivAt_besselI_mul (I * (τ : ℂ)) hβ hs).differentiableAt.hasDerivAt
  have huI2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv uI) (deriv (deriv uI) s) s := fun s hs ↦
    (hasDerivAt_deriv_besselI_mul_c (I * (τ : ℂ)) hβ hs).differentiableAt.hasDerivAt
  have huK1 : ∀ s : ℝ, 0 < s → HasDerivAt uK (deriv uK s) s := fun s hs ↦
    (hasDerivAt_besselKComplex_mul (I * (τ : ℂ)) hβ hs).differentiableAt.hasDerivAt
  have huK2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv uK) (deriv (deriv uK) s) s := fun s hs ↦
    (hasDerivAt_deriv_besselKComplex_mul (I * (τ : ℂ)) hβ hs).differentiableAt.hasDerivAt
  have huI_ode : ∀ s : ℝ, 0 < s → (s : ℂ) ^ 2 * deriv (deriv uI) s + (s : ℂ) * deriv uI s -
      (β ^ 2 * (s : ℂ) ^ 2 - (τ : ℂ) ^ 2) * uI s = 0 := fun s hs ↦ by
    have h := sq_mul_deriv_deriv_besselI_mul_sub (I * (τ : ℂ)) hβ hs
    rwa [show (I * (τ : ℂ)) ^ 2 = -((τ : ℂ) ^ 2) by rw [mul_pow, I_sq]; ring,
      ← sub_eq_add_neg] at h
  constructor
  · intro hode
    let C : ℝ → ℂ := fun s ↦ -((s : ℂ) * (u s * deriv uK s - deriv u s * uK s))
    let D : ℝ → ℂ := fun s ↦ (s : ℂ) * (u s * deriv uI s - deriv u s * uI s)
    have hconst : ∀ {f : ℝ → ℂ}, (∀ r ∈ Ioo 0 R, HasDerivAt f 0 r) →
        ∀ r ∈ Ioo 0 R, f r = f (R / 2) := fun hf r hr ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hf s hs).deriv) hr ⟨half_pos hR, half_lt_self hR⟩
    have hC_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt C 0 r := fun r hr ↦
      ((hasDerivAt_mul_wronskian_imag_zero hr.1.ne'
        (hu1.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (hu2.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (huK1 r hr.1) (huK2 r hr.1) (hode r hr)
        (sq_mul_deriv_deriv_besselKComplex_I_mul_mul_sub hτ hβ hr.1)).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv neg_zero
    have hD_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt D 0 r := fun r hr ↦
      hasDerivAt_mul_wronskian_imag_zero hr.1.ne'
        (hu1.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (hu2.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (huI1 r hr.1) (huI2 r hr.1) (hode r hr) (huI_ode r hr.1)
    refine ⟨C (R / 2), D (R / 2), fun r hr ↦ ?_⟩
    rw [← hconst hC_deriv r hr, ← hconst hD_deriv r hr]
    have hW := wronskian_besselI_mul_besselKComplex_I_mul_mul hτ hβ hr.1
    calc u r = -((r : ℂ) * u r * (-(1 / (r : ℂ)))) := by field_simp [ofReal_ne_zero.mpr hr.1.ne']
      _ = -((r : ℂ) * u r * (uI r * deriv uK r - deriv uI r * uK r)) := by rw [← hW]
      _ = C r * uI r + D r * uK r := by dsimp only [C, D]; ring
  · rintro ⟨c, d, hcd⟩ r hr
    have hdu_all : ∀ s ∈ Ioo 0 R, deriv u s = c * deriv uI s + d * deriv uK s := fun s hs ↦
      ((((huI1 s hs.1).const_mul c).add ((huK1 s hs.1).const_mul d)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hs) hcd)).deriv
    have hd2u : deriv (deriv u) r = c * deriv (deriv uI) r + d * deriv (deriv uK) r :=
      ((((huI2 r hr.1).const_mul c).add ((huK2 r hr.1).const_mul d)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hr) hdu_all)).deriv
    rw [hcd r hr, hdu_all r hr, hd2u]
    linear_combination c * huI_ode r hr.1 +
      d * sq_mul_deriv_deriv_besselKComplex_I_mul_mul_sub hτ hβ hr.1

/-- **Uniqueness of imaginary-order radial modified Bessel basis coefficients** on
`Set.Ioo 0 R` for `τ ≠ 0`, `0 < β.re`, and `0 < R`. -/
theorem eq_and_eq_of_eqOn_besselI_add_besselKComplex {τ : ℝ} (hτ : τ ≠ 0) {β : ℂ} (hβ : 0 < β.re)
    {R : ℝ} (hR : 0 < R) {c₁ d₁ c₂ d₂ : ℂ}
    (h : ∀ r ∈ Ioo 0 R,
      c₁ * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
          d₁ * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) =
        c₂ * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
          d₂ * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  let uI : ℝ → ℂ := fun s ↦ besselI (I * (τ : ℂ)) (β * (s : ℂ))
  let uK : ℝ → ℂ := fun s ↦ besselKComplex (I * (τ : ℂ)) (β * (s : ℂ))
  let c : ℂ := c₁ - c₂
  let d : ℂ := d₁ - d₂
  let r₀ : ℝ := R / 2
  have hr₀ : r₀ ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hg_ev : (fun s : ℝ ↦ c * uI s + d * uK s) =ᶠ[𝓝 r₀] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀] with s hs
    dsimp only [c, d, uI, uK]; linear_combination h s hs
  have hg0 : c * uI r₀ + d * uK r₀ = 0 := by
    dsimp only [c, d, uI, uK]; linear_combination h r₀ hr₀
  have hd_zero : c * deriv uI r₀ + d * deriv uK r₀ = 0 :=
    ((((hasDerivAt_besselI_mul (I * (τ : ℂ)) hβ hr₀.1).differentiableAt.hasDerivAt.const_mul
      c).add
      ((hasDerivAt_besselKComplex_mul (I * (τ : ℂ)) hβ hr₀.1).differentiableAt.hasDerivAt.const_mul
        d)).unique
      ((hasDerivAt_const r₀ (0 : ℂ)).congr_of_eventuallyEq hg_ev))
  have hW := wronskian_besselI_mul_besselKComplex_I_mul_mul hτ hβ hr₀.1
  have hw_ne : -(1 / (r₀ : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (ofReal_ne_zero.mpr hr₀.1.ne'))
  refine ⟨sub_eq_zero.mp (mul_right_cancel₀ hw_ne ?_), sub_eq_zero.mp (mul_right_cancel₀ hw_ne ?_)⟩
  · rw [zero_mul, ← hW]; linear_combination deriv uK r₀ * hg0 - uK r₀ * hd_zero
  · rw [zero_mul, ← hW]; linear_combination uI r₀ * hd_zero - deriv uI r₀ * hg0

/-! #### Weighted `L²((0, ∞), r dr)` integrability and non-vanishing witnesses -/

/-- Weighted `L^2((0, ∞), r dr)` integrability of
`r ↦ PaperLib.Complex.besselKComplex (I * τ) (β * r)` for every `τ : ℝ` and `0 < β.re`. -/
theorem integrableOn_mul_norm_besselKComplex_I_mul_sq {τ : ℝ} {β : ℂ} (hβ : 0 < β.re) :
    IntegrableOn (fun r : ℝ ↦ r * ‖besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) (Ioi 0) := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ r * ‖besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) (Ioi 0) :=
    continuousOn_id.mul (ContinuousOn.pow (((differentiableOn_besselKComplex_right
      (I * (τ : ℂ))).continuousOn.comp (continuous_const.mul continuous_ofReal).continuousOn
        fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr).norm) 2)
  have h0 : IntegrableOn (fun r : ℝ ↦ r * ‖besselK 0 ((β.re : ℂ) * (r : ℂ))‖ ^ 2) (Ioi 0) :=
    (integrableOn_mul_norm_besselK_sq_iff (ν := 0) (by simpa using hβ)).mpr (by norm_num)
  refine h0.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hbd : ‖besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ≤ Real.besselK 0 (β.re * r) := by
    have hre : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
    simpa [mul_re] using norm_besselKComplex_le_besselK_re (ν := I * (τ : ℂ)) hre
  have hbd_sq : ‖besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2 ≤
      ‖besselK 0 ((β.re : ℂ) * (r : ℂ))‖ ^ 2 := by
    rw [← ofReal_mul, besselK_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (by linarith [norm_nonneg (besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)))]) hbd
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hbd_sq hr.le

/-- Weighted `L^2((0, ∞), r dr)` criterion for radial combinations
`r ↦ c * I_{i τ}(β * r) + d * K_{i τ}(β * r)` when `0 < β.re`:
integrability on `(0, ∞)` holds if and only if `c = 0`. -/
theorem integrableOn_mul_norm_besselI_add_besselKComplex_sq_iff (τ : ℝ) {β : ℂ} (hβ : 0 < β.re)
    (c d : ℂ) :
    IntegrableOn (fun r : ℝ ↦ r * ‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
      d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) (Ioi 0) ↔ c = 0 := by
  constructor
  · intro hint
    by_contra hc
    have hK_int : IntegrableOn
        (fun r : ℝ ↦ r * ‖d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_mul_norm_besselKComplex_I_mul_sq (τ := τ) hβ).const_mul (‖d‖ ^ 2))
        (fun r _ ↦ by simp only [norm_mul, mul_pow]; ring) measurableSet_Ioi
    have hcI_int : IntegrableOn
        (fun r : ℝ ↦ r * ‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) (Ioi 0) := by
      have hcont : ContinuousOn
          (fun r : ℝ ↦ r * ‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) (Ioi 0) :=
        continuousOn_id.mul (ContinuousOn.pow ((continuousOn_const.mul
          ((analyticOnNhd_besselI (I * (τ : ℂ))).continuousOn.comp
            (continuous_const.mul continuous_ofReal).continuousOn
            fun _ hr ↦ mem_slitPlane_iff.mpr
              (Or.inl (by simpa [mul_re] using mul_pos hβ (mem_Ioi.mp hr))))).norm) 2)
      refine ((hint.add hK_int).const_mul 2).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have htri : ‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ≤
          ‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
            d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ +
          ‖d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ := by
        simpa using norm_sub_le
          (c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
            d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)))
          (d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)))
      have hsq : ‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2 ≤
          2 * (‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
              d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2 +
            ‖d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) := by
        nlinarith [sq_nonneg (‖c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
              d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖ -
            ‖d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))‖),
          norm_nonneg (c * besselI (I * (τ : ℂ)) (β * (r : ℂ)))]
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]; nlinarith
    have hI_int : IntegrableOn (fun r : ℝ ↦ r * ‖besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2)
        (Ioi 0) := by
      have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
      refine IntegrableOn.congr_fun (hcI_int.const_mul (‖c‖ ^ 2)⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
      rw [norm_mul, mul_pow]; field_simp [hc2.ne']
    have hray : Tendsto (fun r : ℝ ↦ ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * β)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * β)) * besselI (I * (τ : ℂ)) ((r : ℂ) * β)‖) atTop (𝓝 1) := by
      simpa using (tendsto_cpow_half_mul_cexp_neg_mul_besselI_complex (I * (τ : ℂ)) hβ).norm
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
      (hray.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    set R : ℝ := max R₁ 1
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hβ
    set m : ℝ := 1 / (8 * Real.pi * ‖β‖)
    have hconst : IntegrableOn (fun _ : ℝ ↦ m) (Ioi R) := by
      refine (hI_int.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R))).mono'
        aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hrR : R < r)
      have hr : 0 < r := lt_of_le_of_lt (by positivity) hrR
      have hgt := hR₁ r ((le_max_left R₁ 1).trans hrR.le)
      have hnorm : ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * β)) ^ ((1 / 2 : ℝ) : ℂ)) *
            exp (-((r : ℂ) * β)) * besselI (I * (τ : ℂ)) ((r : ℂ) * β)‖ =
          Real.sqrt (2 * Real.pi * r * ‖β‖) * Real.exp (-β.re * r) *
            ‖besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ := by
        rw [norm_mul, norm_mul, norm_cpow_real, Complex.norm_exp,
          show (-((r : ℂ) * β)).re = -β.re * r by simp [mul_re]; ring,
          norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hr.le,
          ← Real.sqrt_eq_rpow, mul_comm (r : ℂ) β,
          show 2 * Real.pi * (r * ‖β‖) = 2 * Real.pi * r * ‖β‖ by ring]
      rw [hnorm] at hgt
      have hsq1 : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt (2 * Real.pi * r * ‖β‖) * Real.exp (-β.re * r) *
          ‖besselI (I * (τ : ℂ)) (β * (r : ℂ))‖) ^ 2 := by gcongr
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq1
      have hexp_le : (Real.exp (-β.re * r)) ^ 2 ≤ 1 := by
        rw [sq, ← Real.exp_add, Real.exp_le_one_iff]; nlinarith
      have hle_prod : (1 / 4 : ℝ) ≤
          2 * Real.pi * ‖β‖ * (r * ‖besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2) :=
        (by linarith : (1 / 4 : ℝ) ≤ 2 * Real.pi * r * ‖β‖ * (Real.exp (-β.re * r)) ^ 2 *
          ‖besselI (I * (τ : ℂ)) (β * (r : ℂ))‖ ^ 2).trans (by
          nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * r * ‖β‖)
            (sq_nonneg ‖besselI (I * (τ : ℂ)) (β * (r : ℂ))‖)])
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ m)]
      dsimp only [m]; rw [div_le_iff₀ (by positivity : 0 < 8 * Real.pi * ‖β‖)]; linarith
    have hm_pos : 0 < m :=
      div_pos one_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ_pos)
    have hfin : volume (Ioi R) < ⊤ :=
      (integrableOn_const_iff (C := m)).mp hconst |>.resolve_left (eNorm_ne_zero.mpr hm_pos.ne')
    simp at hfin
  · rintro rfl
    refine IntegrableOn.congr_fun
      ((integrableOn_mul_norm_besselKComplex_I_mul_sq (τ := τ) hβ).const_mul (‖d‖ ^ 2))
      (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [zero_mul, zero_add, norm_mul, mul_pow]; ring

/-- Non-vanishing witness along any right-half-plane ray: for every `τ : ℝ` and `β : ℂ` with
`0 < β.re`, there exists `r > 0` such that `PaperLib.Complex.besselKComplex (I * τ) (β * r) ≠ 0`. -/
theorem exists_pos_besselKComplex_I_mul_ne_zero (τ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    ∃ r : ℝ, 0 < r ∧ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have han : AnalyticOnNhd ℂ (besselKComplex (I * (τ : ℂ))) {z : ℂ | 0 < z.re} :=
    (differentiableOn_besselKComplex_right (I * (τ : ℂ))).analyticOnNhd
      (isOpen_lt continuous_const continuous_re)
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
  let seq : ℕ → ℂ := fun n ↦ β * (((1 + ((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ)
  have htend : Tendsto seq atTop (𝓝[≠] β) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n heq ↦ ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa [one_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq, Function.comp_def] using ((continuous_ofReal.tendsto 1).comp h1).const_mul β
    · have h1 : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ = 1 :=
        ofReal_injective (mul_left_cancel₀ hβ0 (by simpa [seq] using heq :
          β * (((1 + ((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ) = β * 1))
      linarith [(by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  have heq_zero : EqOn (besselKComplex (I * (τ : ℂ))) 0 {z : ℂ | 0 < z.re} :=
    han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_re_gt 0).isPreconnected hβ
      (htend.frequently (Frequently.of_forall fun n ↦ hzero _ (by positivity)))
  obtain ⟨y, hy, hne⟩ := Real.exists_pos_besselKImag_mul_ne_zero τ one_pos
  have hy0 := heq_zero (by simpa using hy : 0 < (y : ℂ).re)
  rw [besselKComplex_I_mul_ofReal τ hy] at hy0
  exact hne (by simpa using ofReal_eq_zero.mp hy0)

end Complex

end
