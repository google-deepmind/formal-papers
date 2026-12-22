module

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Complex Lommel Wronskian, Radial ODE Basis, and Second-Order Hankel Ray Asymptotics

Right-half-plane Wronskian theory, complete `C^2` solution classification for the scaled radial
modified Bessel differential equation, and second-order Hankel ray and ratio asymptotics for
`Complex.besselI` and `Complex.besselK`:

1. **Complex Lommel cross-product and Wronskian** (`0 < z.re`): holomorphic continuation of
   `I_ν(z) * K_{ν + 1}(z) + I_{ν + 1}(z) * K_ν(z) = 1 / z` from `(0, ∞)` to `{z : ℂ | 0 < z.re}`,
   and the complex Wronskian `I_ν(z) * K_ν'(z) - I_ν'(z) * K_ν(z) = -(1 / z)`.
2. **Scaled radial modified Bessel ODE basis on `(0, R)`** (`0 < β.re`, `0 < R`): derivatives and
   radial differential equation for `r ↦ I_ν(β * r)`, complete `C^2` basis
   `u r = c * I_ν(β * r) + d * K_ν(β * r)` via Abel variation of parameters, uniqueness of `(c, d)`,
   and origin boundedness `IsBoundedUnder (· ≤ ·) (𝓝[>] 0) ⋯ ↔ d = 0` for positive integer orders
   `1 ≤ n`.
3. **Second-order Hankel ray asymptotic and modified Bessel ratio limit** (`0 < w.re`, all
   `ν, μ : ℝ`): exact limit
   `r * ((2 * π * (r * w)) ^ (1 / 2) * exp (-(r * w)) * I_ν(r * w) - 1) →`
   `-(4 * ν ^ 2 - 1) / (8 * w)`
   proved via Laplace--Poisson dominated convergence for `3 / 2 < ν` and downward recurrence
   induction to all `ν : ℝ`, together with
   `r * (I_ν(r * w) / I_μ(r * w) - 1) → (μ ^ 2 - ν ^ 2) / (2 * w)` (and `1 / (2 * w)` at
   `ν = 0, μ = 1`).
4. **Order-`3 / 2` closed form and sharpness witnesses**: exact closed forms for `I_{-1/2}(z)`,
   `I_{3/2}(z)`, and `(2 * π * z) ^ (1 / 2) * exp (-z) * I_{3/2}(z)` on `z ≠ 0`, failure of the
   second-order ray limit along `w = -1`, `O(r⁻¹)` bound for all `ν : ℝ`, and sharp `Θ(r⁻¹)` decay
   rate whenever `|ν| ≠ 1 / 2`.

## Main declarations

* `Complex.besselI_mul_besselK_add_one_add`, `Complex.wronskian_besselI_besselK`: complex Lommel
  cross-product and Wronskian on `{z : ℂ | 0 < z.re}`.
* `Complex.hasDerivAt_besselI_mul`, `Complex.sq_mul_deriv_deriv_besselI_mul_sub`,
  `Complex.radialBesselOp_besselI_mul`, `Complex.radialModifiedBesselODE_iff_eq_linearComb`,
  `Complex.eq_and_eq_of_eqOn_besselI_add_besselK`,
  `Complex.isBoundedUnder_nhdsGT_zero_besselI_add_besselK_iff`,
  `Complex.radialModifiedBesselODE_and_isBoundedUnder_iff_eq_mul_besselI`: complete `C^2` solution
  space and `0⁺`-boundedness characterization for the scaled radial modified Bessel ODE.
* `Complex.tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one`,
  `Complex.tendsto_mul_besselI_div_besselI_sub_one`,
  `Complex.tendsto_mul_besselI_zero_div_besselI_one_sub_one`: second-order right-half-plane Hankel
  ray asymptotic and modified Bessel ratio limits.
* `Complex.besselI_neg_one_half`, `Complex.besselI_three_halves`,
  `Complex.cpow_half_mul_cexp_neg_mul_besselI_three_halves`,
  `Complex.not_tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one_neg_one`,
  `Complex.isBigO_cpow_half_mul_cexp_neg_mul_besselI_sub_one_inv`,
  `Complex.isTheta_cpow_half_mul_cexp_neg_mul_besselI_sub_one_inv`: half-integer closed forms and
  domain/rate sharpness witnesses.

## References

* Dima Abou El Nasser El Yafi, Victor Péron, *Efficient asymptotic models for axisymmetric eddy
  current problems in linear ferromagnetic materials*, arXiv:2302.10457 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Topology Real

namespace Complex

/-! ### Complex Lommel cross-product and Wronskian on `{z : ℂ | 0 < z.re}` -/

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre := congrArg Complex.re heq; simp only [ofReal_re, one_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

/-- **Complex Lommel cross-product identity**: for `ν : ℝ` and `z : ℂ` with `0 < z.re`,
`I_ν(z) * K_{ν + 1}(z) + I_{ν + 1}(z) * K_ν(z) = 1 / z`. -/
theorem besselI_mul_besselK_add_one_add (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselI (ν : ℂ) z * besselK (ν + 1) z + besselI ((ν : ℂ) + 1) z * besselK ν z = 1 / z := by
  have hsub : {w : ℂ | 0 < w.re} ⊆ slitPlane := fun _ hw ↦ mem_slitPlane_iff.mpr (Or.inl hw)
  have hmul : z * (besselI (ν : ℂ) z * besselK (ν + 1) z +
      besselI ((ν : ℂ) + 1) z * besselK ν z) = 1 := by
    refine eqOn_rightHalfPlane_of_eqOn_pos
      (analyticOnNhd_id.mul
        ((((analyticOnNhd_besselI (ν : ℂ)).mono hsub).mul (analyticOnNhd_besselK (ν + 1))).add
          (((analyticOnNhd_besselI ((ν : ℂ) + 1)).mono hsub).mul (analyticOnNhd_besselK ν))))
      analyticOnNhd_const (fun x hx ↦ ?_) hz
    have hR := Real.besselI_mul_besselK_add_one_add ν hx
    have hR' : x * (Real.besselI ν x * Real.besselK (ν + 1) x +
        Real.besselI (ν + 1) x * Real.besselK ν x) = 1 := by field_simp [hx.ne'] at hR; linarith
    dsimp only [Pi.mul_apply, Pi.add_apply, id]
    rw [besselK_ofReal, besselK_ofReal, ← Real.ofReal_besselI_of_pos ν hx,
      show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Real.ofReal_besselI_of_pos (ν + 1) hx]
    exact_mod_cast hR'
  field_simp [show z ≠ 0 from fun h0 ↦ by simp [h0] at hz]
  linear_combination hmul

/-- **Complex Wronskian of `I_ν` and `K_ν`**: for `ν : ℝ` and `z : ℂ` with `0 < z.re`,
`I_ν(z) * K_ν'(z) - I_ν'(z) * K_ν(z) = -(1 / z)`. -/
theorem wronskian_besselI_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselI (ν : ℂ) z * deriv (besselK ν) z - deriv (besselI (ν : ℂ)) z * besselK ν z =
      -(1 / z) := by
  rw [deriv_besselK ν hz, deriv_besselI (ν : ℂ) (mem_slitPlane_iff.mpr (Or.inl hz))]
  linear_combination -besselI_mul_besselK_add_one_add ν hz

/-! ### Scaled radial modified Bessel ODE complete `C^2` solution space on `(0, R)` -/

/-- Derivative of the radial slice `r ↦ besselI ν (β * r)` for `ν : ℂ`, `0 < β.re`, and `0 < r`. -/
theorem hasDerivAt_besselI_mul (ν : ℂ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ besselI ν (β * (s : ℂ)))
      (β * deriv (besselI ν) (β * (r : ℂ))) r := by
  have hβr : β * (r : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by simpa [mul_re] using mul_pos hβ hr))
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  exact ((differentiableAt_besselI ν hβr).hasDerivAt.comp r hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_besselI_mul (ν : ℂ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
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

private lemma hasDerivAt_deriv_besselK_mul (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ))))
      (β ^ 2 * deriv (deriv (besselK ν)) (β * (r : ℂ))) r := by
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  have hev : deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ β * deriv (besselK ν) (β * (s : ℂ)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using (hasDerivAt_besselK_mul ν hβ hs).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).const_mul β
  exact (((((analyticAt_besselK ν hβr).deriv.differentiableAt.hasDerivAt).comp r
    hlin).const_mul β).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- **Scaled radial modified Bessel ODE** for `Complex.besselI`: for `ν : ℂ`, `0 < β.re`, and
`0 < r`, `f r := besselI ν (β * r)` satisfies `r^2 f'' + r f' - (β^2 r^2 + ν^2) f = 0`. -/
theorem sq_mul_deriv_deriv_besselI_mul_sub (ν : ℂ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ 2 * deriv (deriv (fun s : ℝ ↦ besselI ν (β * (s : ℂ)))) r +
      (r : ℂ) * deriv (fun s : ℝ ↦ besselI ν (β * (s : ℂ))) r -
      (β ^ 2 * (r : ℂ) ^ 2 + ν ^ 2) * besselI ν (β * (r : ℂ)) = 0 := by
  have hβr : β * (r : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (by simpa [mul_re] using mul_pos hβ hr))
  rw [(hasDerivAt_besselI_mul ν hβ hr).deriv, (hasDerivAt_deriv_besselI_mul ν hβ hr).deriv]
  linear_combination sq_mul_deriv_deriv_besselI_sub ν hβr

/-- Radial differential operator eigenvalue form for `Complex.besselI`: for `ν : ℂ`, `0 < β.re`,
and `0 < r`, `-f''(r) - r⁻¹ f'(r) + (ν² / r²) f(r) = -β² f(r)` for `f r = besselI ν (β * r)`. -/
theorem radialBesselOp_besselI_mul (ν : ℂ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ} (hr : 0 < r) :
    -deriv (deriv (fun s : ℝ ↦ besselI ν (β * (s : ℂ)))) r -
      (r : ℂ)⁻¹ * deriv (fun s : ℝ ↦ besselI ν (β * (s : ℂ))) r +
      (ν ^ 2 / (r : ℂ) ^ 2) * besselI ν (β * (r : ℂ)) =
      -(β ^ 2) * besselI ν (β * (r : ℂ)) := by
  field_simp [ofReal_ne_zero.mpr hr.ne']
  linear_combination -sq_mul_deriv_deriv_besselI_mul_sub ν hβ hr

private lemma wronskian_besselI_mul_besselK_mul (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) {r : ℝ}
    (hr : 0 < r) :
    besselI (ν : ℂ) (β * (r : ℂ)) * deriv (fun s : ℝ ↦ besselK ν (β * (s : ℂ))) r -
      deriv (fun s : ℝ ↦ besselI (ν : ℂ) (β * (s : ℂ))) r * besselK ν (β * (r : ℂ)) =
      -(1 / (r : ℂ)) := by
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hβr : 0 < (β * (r : ℂ)).re := by simpa [mul_re] using mul_pos hβ hr
  rw [(hasDerivAt_besselK_mul ν hβ hr).deriv, (hasDerivAt_besselI_mul (ν : ℂ) hβ hr).deriv]
  calc besselI (ν : ℂ) (β * (r : ℂ)) * (β * deriv (besselK ν) (β * (r : ℂ))) -
        β * deriv (besselI (ν : ℂ)) (β * (r : ℂ)) * besselK ν (β * (r : ℂ))
      = β * (besselI (ν : ℂ) (β * (r : ℂ)) * deriv (besselK ν) (β * (r : ℂ)) -
          deriv (besselI (ν : ℂ)) (β * (r : ℂ)) * besselK ν (β * (r : ℂ))) := by ring
    _ = β * (-(1 / (β * (r : ℂ)))) := by rw [wronskian_besselI_besselK ν hβr]
    _ = -(1 / (r : ℂ)) := by field_simp [hβ0, hr0]

private lemma hasDerivAt_mul_wronskian_radial_zero {q : ℂ} {u v : ℝ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hu1 : HasDerivAt u (deriv u r) r) (hu2 : HasDerivAt (deriv u) (deriv (deriv u) r) r)
    (hv1 : HasDerivAt v (deriv v r) r) (hv2 : HasDerivAt (deriv v) (deriv (deriv v) r) r)
    (hu_ode : (r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r - q * u r = 0)
    (hv_ode : (r : ℂ) ^ 2 * deriv (deriv v) r + (r : ℂ) * deriv v r - q * v r = 0) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (u s * deriv v s - deriv u s * v s)) 0 r := by
  have hr_id : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := by
    simpa using (hasDerivAt_id (r : ℂ)).comp_ofReal
  refine (hr_id.mul ((hu1.mul hv2).sub (hu2.mul hv1))).congr_deriv ?_
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hr)
  simp only [Pi.sub_apply, Pi.mul_apply, mul_zero]
  linear_combination u r * hv_ode - v r * hu_ode

/-- **Complete `C^2` solution basis for the scaled radial modified Bessel ODE on `(0, R)`**:
for `ν : ℝ`, `0 < β.re`, `0 < R`, and `u : ℝ → ℂ` with `u` and `deriv u` differentiable on
`Set.Ioo 0 R`, `u` satisfies `r^2 u''(r) + r u'(r) - (β^2 r^2 + ν^2) u(r) = 0` on `Set.Ioo 0 R`
if and only if `u r = c * besselI ν (β * r) + d * besselK ν (β * r)` on `Set.Ioo 0 R` for some
`c, d : ℂ`. -/
theorem radialModifiedBesselODE_iff_eq_linearComb (ν : ℝ) {β : ℂ} (hβ : 0 < β.re)
    {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ} (hu1 : DifferentiableOn ℝ u (Ioo 0 R))
    (hu2 : DifferentiableOn ℝ (deriv u) (Ioo 0 R)) :
    (∀ r ∈ Ioo 0 R,
      (r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r -
        (β ^ 2 * (r : ℂ) ^ 2 + (ν : ℂ) ^ 2) * u r = 0) ↔
      ∃ c d : ℂ, ∀ r ∈ Ioo 0 R,
        u r = c * besselI (ν : ℂ) (β * (r : ℂ)) + d * besselK ν (β * (r : ℂ)) := by
  let uI : ℝ → ℂ := fun s ↦ besselI (ν : ℂ) (β * (s : ℂ))
  let uK : ℝ → ℂ := fun s ↦ besselK ν (β * (s : ℂ))
  have huI1 : ∀ s : ℝ, 0 < s → HasDerivAt uI (deriv uI s) s := fun s hs ↦
    (hasDerivAt_besselI_mul (ν : ℂ) hβ hs).differentiableAt.hasDerivAt
  have huI2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv uI) (deriv (deriv uI) s) s := fun s hs ↦
    (hasDerivAt_deriv_besselI_mul (ν : ℂ) hβ hs).differentiableAt.hasDerivAt
  have huK1 : ∀ s : ℝ, 0 < s → HasDerivAt uK (deriv uK s) s := fun s hs ↦
    (hasDerivAt_besselK_mul ν hβ hs).differentiableAt.hasDerivAt
  have huK2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv uK) (deriv (deriv uK) s) s := fun s hs ↦
    (hasDerivAt_deriv_besselK_mul ν hβ hs).differentiableAt.hasDerivAt
  constructor
  · intro hode
    let C : ℝ → ℂ := fun s ↦ -((s : ℂ) * (u s * deriv uK s - deriv u s * uK s))
    let D : ℝ → ℂ := fun s ↦ (s : ℂ) * (u s * deriv uI s - deriv u s * uI s)
    have hC_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt C 0 r := fun r hr ↦
      ((hasDerivAt_mul_wronskian_radial_zero hr.1.ne'
        (hu1.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (hu2.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (huK1 r hr.1) (huK2 r hr.1) (hode r hr)
        (sq_mul_deriv_deriv_besselK_mul_sub ν hβ hr.1)).neg.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv neg_zero
    have hD_deriv : ∀ r ∈ Ioo 0 R, HasDerivAt D 0 r := fun r hr ↦
      hasDerivAt_mul_wronskian_radial_zero hr.1.ne'
        (hu1.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (hu2.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
        (huI1 r hr.1) (huI2 r hr.1) (hode r hr)
        (sq_mul_deriv_deriv_besselI_mul_sub (ν : ℂ) hβ hr.1)
    have hr₀ : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
    refine ⟨C (R / 2), D (R / 2), fun r hr ↦ ?_⟩
    have hCr : C r = C (R / 2) := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hC_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hC_deriv s hs).deriv) hr hr₀
    have hDr : D r = D (R / 2) := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hD_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hD_deriv s hs).deriv) hr hr₀
    rw [← hCr, ← hDr]
    have hW := wronskian_besselI_mul_besselK_mul ν hβ hr.1
    calc u r
        = -((r : ℂ) * u r * (-(1 / (r : ℂ)))) := by field_simp [ofReal_ne_zero.mpr hr.1.ne']
      _ = -((r : ℂ) * u r * (uI r * deriv uK r - deriv uI r * uK r)) := by rw [← hW]
      _ = C r * uI r + D r * uK r := by dsimp only [C, D]; ring
  · rintro ⟨c, d, hcd⟩ r hr
    have hdu_all : ∀ s ∈ Ioo 0 R, deriv u s = c * deriv uI s + d * deriv uK s := fun s hs ↦ by
      have hev_s : u =ᶠ[𝓝 s] fun t ↦ c * uI t + d * uK t := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hcd t ht
      exact ((((huI1 s hs.1).const_mul c).add ((huK1 s hs.1).const_mul d)).congr_of_eventuallyEq
        hev_s).deriv
    have hev_du : deriv u =ᶠ[𝓝 r] fun s ↦ c * deriv uI s + d * deriv uK s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hdu_all s hs
    have hd2u : deriv (deriv u) r = c * deriv (deriv uI) r + d * deriv (deriv uK) r :=
      ((((huI2 r hr.1).const_mul c).add ((huK2 r hr.1).const_mul d)).congr_of_eventuallyEq
        hev_du).deriv
    rw [hcd r hr, hdu_all r hr, hd2u]
    linear_combination c * sq_mul_deriv_deriv_besselI_mul_sub (ν : ℂ) hβ hr.1 +
      d * sq_mul_deriv_deriv_besselK_mul_sub ν hβ hr.1

/-- **Uniqueness of radial modified Bessel basis coefficients** on `Set.Ioo 0 R` for `0 < β.re`
and `0 < R`. -/
theorem eq_and_eq_of_eqOn_besselI_add_besselK (ν : ℝ) {β : ℂ} (hβ : 0 < β.re)
    {R : ℝ} (hR : 0 < R) {c₁ d₁ c₂ d₂ : ℂ}
    (h : ∀ r ∈ Ioo 0 R,
      c₁ * besselI (ν : ℂ) (β * (r : ℂ)) + d₁ * besselK ν (β * (r : ℂ)) =
        c₂ * besselI (ν : ℂ) (β * (r : ℂ)) + d₂ * besselK ν (β * (r : ℂ))) :
    c₁ = c₂ ∧ d₁ = d₂ := by
  let uI : ℝ → ℂ := fun s ↦ besselI (ν : ℂ) (β * (s : ℂ))
  let uK : ℝ → ℂ := fun s ↦ besselK ν (β * (s : ℂ))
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
    ((((hasDerivAt_besselI_mul (ν : ℂ) hβ hr₀.1).differentiableAt.hasDerivAt.const_mul c).add
      ((hasDerivAt_besselK_mul ν hβ hr₀.1).differentiableAt.hasDerivAt.const_mul d)).unique
      ((hasDerivAt_const r₀ (0 : ℂ)).congr_of_eventuallyEq hg_ev))
  have hW := wronskian_besselI_mul_besselK_mul ν hβ hr₀.1
  have hw_ne : -(1 / (r₀ : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (ofReal_ne_zero.mpr hr₀.1.ne'))
  refine ⟨sub_eq_zero.mp (mul_right_cancel₀ hw_ne ?_), sub_eq_zero.mp (mul_right_cancel₀ hw_ne ?_)⟩
  · rw [zero_mul, ← hW]; linear_combination deriv uK r₀ * hg0 - uK r₀ * hd_zero
  · rw [zero_mul, ← hW]; linear_combination uI r₀ * hd_zero - deriv uI r₀ * hg0

/-- **Origin boundedness criterion for integer-order radial modified Bessel combinations**:
for `1 ≤ n` and `0 < β.re`, `r ↦ ‖c * I_n(β * r) + d * K_n(β * r)‖` is bounded along `𝓝[>] 0` if
and only if `d = 0`. -/
theorem isBoundedUnder_nhdsGT_zero_besselI_add_besselK_iff {n : ℕ} (hn : 1 ≤ n)
    {β : ℂ} (hβ : 0 < β.re) (c d : ℂ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
      (fun r : ℝ ↦ ‖c * besselI (n : ℂ) (β * (r : ℂ)) + d * besselK (n : ℝ) (β * (r : ℂ))‖) ↔
      d = 0 := by
  have hI_cont : Continuous (fun r : ℝ ↦ c * besselI (n : ℂ) (β * (r : ℂ))) := by
    rw [show besselI (n : ℂ) = besselI ((n : ℤ) : ℂ) by push_cast; rfl]
    exact continuous_const.mul
      ((differentiable_besselI_int (n : ℤ)).continuous.comp (by fun_prop))
  have hI_bdd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ ‖c * besselI (n : ℂ) (β * (r : ℂ))‖) :=
    ((hI_cont.norm.tendsto 0).mono_left nhdsWithin_le_nhds).isBoundedUnder_le
  constructor
  · intro hbdd
    obtain ⟨B₁, hB₁⟩ := hbdd
    obtain ⟨B₂, hB₂⟩ := hI_bdd
    have hpow_zero : Tendsto (fun r : ℝ ↦ (B₁ + B₂) * r ^ n) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (by omega : n ≠ 0)] using
        (((by fun_prop : Continuous fun r : ℝ ↦ (B₁ + B₂) * r ^ n).tendsto 0).mono_left
          nhdsWithin_le_nhds)
    have hK_zero : Tendsto
        (fun r : ℝ ↦ ‖d * ((r : ℂ) ^ n * besselK (n : ℝ) (β * (r : ℂ)))‖) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow_zero
      filter_upwards [self_mem_nhdsWithin, eventually_map.mp hB₁, eventually_map.mp hB₂] with r
        (hr : 0 < r) hr1 hr2
      have htri : ‖d * besselK (n : ℝ) (β * (r : ℂ))‖ ≤ B₁ + B₂ := by
        rw [show d * besselK (n : ℝ) (β * (r : ℂ)) =
          (c * besselI (n : ℂ) (β * (r : ℂ)) + d * besselK (n : ℝ) (β * (r : ℂ))) -
            c * besselI (n : ℂ) (β * (r : ℂ)) by ring]
        exact (norm_sub_le _ _).trans (add_le_add hr1 hr2)
      rw [show d * ((r : ℂ) ^ n * besselK (n : ℝ) (β * (r : ℂ))) =
          (r : ℂ) ^ n * (d * besselK (n : ℝ) (β * (r : ℂ))) by ring,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (mul_comm _ _)
    let L : ℂ := (2 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) / β ^ n
    have hK_lim := ((tendsto_pow_mul_besselK_nat_nhdsGT_zero hn hβ).const_mul d).norm
    have hdL : d * L = 0 := norm_eq_zero.mp (tendsto_nhds_unique hK_lim hK_zero)
    have hL_ne : L ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero))
        (pow_ne_zero _ (fun h0 ↦ by simp [h0] at hβ))
    exact (mul_eq_zero.mp hdL).resolve_right hL_ne
  · rintro rfl; simpa using hI_bdd

/-- **Bounded `C^2` solution characterization for integer order `1 ≤ n` on `(0, R)`**:
a `C^2` function `u` on `Set.Ioo 0 R` (`0 < β.re`, `0 < R`) solves the scaled radial modified
Bessel equation of order `n ≥ 1` and is bounded in norm along `𝓝[>] 0` if and only if
`u r = c * besselI n (β * r)` on `Set.Ioo 0 R` for some `c : ℂ`. -/
theorem radialModifiedBesselODE_and_isBoundedUnder_iff_eq_mul_besselI
    {n : ℕ} (hn : 1 ≤ n) {β : ℂ} (hβ : 0 < β.re) {R : ℝ} (hR : 0 < R) {u : ℝ → ℂ}
    (hu1 : DifferentiableOn ℝ u (Ioo 0 R)) (hu2 : DifferentiableOn ℝ (deriv u) (Ioo 0 R)) :
    ((∀ r ∈ Ioo 0 R,
        (r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r -
          (β ^ 2 * (r : ℂ) ^ 2 + (n : ℂ) ^ 2) * u r = 0) ∧
      IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun r : ℝ ↦ ‖u r‖)) ↔
      ∃ c : ℂ, ∀ r ∈ Ioo 0 R, u r = c * besselI (n : ℂ) (β * (r : ℂ)) := by
  have hode_iff := radialModifiedBesselODE_iff_eq_linearComb (n : ℝ) hβ hR hu1 hu2
  simp only [ofReal_natCast] at hode_iff
  constructor
  · rintro ⟨hode, ⟨B, hB⟩⟩
    obtain ⟨c, d, hcd⟩ := hode_iff.mp hode
    have hbdd' : IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
        (fun r : ℝ ↦ ‖c * besselI (n : ℂ) (β * (r : ℂ)) + d * besselK (n : ℝ) (β * (r : ℂ))‖) := by
      refine ⟨B, eventually_map.mpr ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hR, eventually_map.mp hB] with r hr hBr
      rwa [← hcd r hr]
    have hd0 : d = 0 := (isBoundedUnder_nhdsGT_zero_besselI_add_besselK_iff hn hβ c d).mp hbdd'
    exact ⟨c, fun r hr ↦ by simpa [hd0] using hcd r hr⟩
  · rintro ⟨c, hc⟩
    refine ⟨hode_iff.mpr ⟨c, 0, fun r hr ↦ by simpa using hc r hr⟩, ?_⟩
    obtain ⟨B, hB⟩ := (isBoundedUnder_nhdsGT_zero_besselI_add_besselK_iff hn hβ c 0).mpr rfl
    refine ⟨B, eventually_map.mpr ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR, eventually_map.mp hB] with r hr hBr
    simpa [hc r hr] using hBr

/-! ### Second-order Hankel ray asymptotic and modified Bessel ratio limit (`0 < w.re`) -/

private lemma cpow_two_pi_mul_cpow_div_two {z : ℂ} (hz : z ≠ 0) :
    ((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * ((z / 2) ^ ((1 / 2 : ℝ) : ℂ)) =
      (Real.sqrt Real.pi : ℂ) * z := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  rw [show 2 * (Real.pi : ℂ) * z = ((2 * Real.pi : ℝ) : ℂ) * z by push_cast; ring,
    show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
    ofReal_mul_cpow h2pi.le, ofReal_mul_cpow hhalf.le,
    ← ofReal_cpow h2pi.le, ← ofReal_cpow hhalf.le]
  have hreal : (2 * Real.pi) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi := by
    rw [← Real.mul_rpow h2pi.le hhalf.le, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.sqrt_eq_rpow]
  have hz_half : z ^ ((1 / 2 : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) = z := by
    rw [← cpow_add _ _ hz]; norm_num
  calc (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
        ((((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ))
      = ((((2 * Real.pi) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (z ^ ((1 / 2 : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    _ = (Real.sqrt Real.pi : ℂ) * z := by rw [hreal, hz_half]

private lemma integrableOn_exp_neg_mul_rpow_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1)) (c := 0) hb).mpr
      (by simpa using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1)))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [mem_Ioi] at hu
  rw [Real.mul_rpow hb.le hu.le, neg_mul]
  have hbr : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  linear_combination Real.exp (-(b * u)) * u ^ (a - 1) * hbr

private lemma integrableOn_cexp_neg_mul_rpow_Ioi {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ ↦ exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)) (Ioi 0) := by
  have hr_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-w.re * u) * u ^ α) (Ioi 0) := by
    simpa [show α + 1 - 1 = α by ring] using
      integrableOn_exp_neg_mul_rpow_Ioi (a := α + 1) (b := w.re) (by linarith) hw
  refine hr_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]

private lemma abs_one_sub_rpow_sub_one_le {α t : ℝ} (hα : 1 < α) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 - t) ^ α - 1| ≤ α * t := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ α) (Icc 0 t) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ α) (-α * (1 - s) ^ (α - 1)) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith [hs.2, ht.2]
    exact (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).rpow_const
      (Or.inl h1s.ne')).congr_deriv (by dsimp only [Pi.sub_apply, id]; ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 - x) ^ α)
    (fun s : ℝ ↦ -α * (1 - s) ^ (α - 1)) ht_pos hcont hderiv
  rw [sub_zero, sub_zero, Real.one_rpow, eq_div_iff ht_pos.ne'] at hslope
  have h1c_pos : 0 < 1 - c := by linarith [hc.2, ht.2]
  have h1c_le : (1 - c) ^ (α - 1) ≤ 1 :=
    Real.rpow_le_one h1c_pos.le (by linarith [hc.1]) (by linarith)
  have h1c_nn : 0 ≤ (1 - c) ^ (α - 1) := Real.rpow_nonneg h1c_pos.le _
  rw [← hslope, show -α * (1 - c) ^ (α - 1) * t = -(α * (1 - c) ^ (α - 1) * t) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) h1c_nn) ht_pos.le)]
  calc α * (1 - c) ^ (α - 1) * t ≤ α * 1 * t := by gcongr
    _ = α * t := by ring

private lemma scaled_besselI_eq_laplace_of_gt {ν r : ℝ} (hν : -1 / 2 < ν) (hr : 0 < r)
    {w : ℂ} (hw : 0 < w.re) :
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) =
      w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [besselI_eq_poisson_integral hν ((r : ℂ) * w)]
  have hsym : ∫ s in (-1 : ℝ)..1,
        exp (((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      ∫ s in (-1 : ℝ)..1,
        exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun s : ℝ ↦ exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ))
    simp only [neg_neg, ofReal_neg, neg_sq, mul_neg, neg_mul] at h ⊢; exact h
  rw [hsym]
  have hsub := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ exp ((r : ℂ) * w - w * (u : ℂ)) *
      ((((2 * u / r) * (1 - u / (2 * r))) ^ (ν - 1 / 2) : ℝ) : ℂ)) hr.ne' r
  rw [show r * (-1 : ℝ) + r = 0 by ring, show r * (1 : ℝ) + r = 2 * r by ring, real_smul] at hsub
  have hmatch : ∫ s in (-1 : ℝ)..1,
        exp (-((r : ℂ) * w) * (s : ℂ)) * (((1 - s ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      ((r : ℂ)⁻¹) * ∫ u in (0 : ℝ)..(2 * r), exp ((r : ℂ) * w - w * (u : ℂ)) *
        ((((2 * u / r) * (1 - u / (2 * r))) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    rw [← ofReal_inv, ← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (r : ℂ) * w - w * ((r * s + r : ℝ) : ℂ) = -((r : ℂ) * w) * (s : ℂ) by push_cast; ring,
      show 2 * (r * s + r) / r * (1 - (r * s + r) / (2 * r)) = 1 - s ^ 2 by
        field_simp [hr.ne']; ring]
  have hcongr : ∫ u in (0 : ℝ)..(2 * r), exp ((r : ℂ) * w - w * (u : ℂ)) *
        ((((2 * u / r) * (1 - u / (2 * r))) ^ (ν - 1 / 2) : ℝ) : ℂ) =
      (exp ((r : ℂ) * w) * (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ)) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul, intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * r),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 ≤ 1 - u / (2 * r) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hu.2.le
    rw [exp_sub, div_eq_mul_inv, show exp ((r : ℂ) * w) * (exp (w * (u : ℂ)))⁻¹ =
        exp ((r : ℂ) * w) * exp (-w * (u : ℂ)) by rw [← exp_neg, neg_mul],
      show 2 * u / r = (2 / r) * u by ring,
      Real.mul_rpow (mul_nonneg (by positivity) hu.1.le) h1u,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 / r) hu.1.le]
    push_cast; ring
  rw [hmatch, hcongr]
  have h2pirw : ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) =
      (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * ((r : ℂ) * w) = ((2 * Real.pi * r : ℝ) : ℂ) * w by
      push_cast; ring, ofReal_mul_cpow (by positivity), ofReal_cpow (by positivity)]
  have hrw2 : (((r : ℂ) * w / 2) ^ (ν : ℂ)) = (((r / 2) ^ ν : ℝ) : ℂ) * w ^ (ν : ℂ) := by
    rw [show (r : ℂ) * w / 2 = ((r / 2 : ℝ) : ℂ) * w by push_cast; ring,
      ofReal_mul_cpow (by positivity), ofReal_cpow (by positivity)]
  have hreal_c :
      (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((r / 2) ^ ν : ℝ) : ℂ) * (r : ℂ)⁻¹ *
        (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ) = 1 := by
    have hpow : (r / 2) ^ ν * (2 / r) ^ (ν - 1 / 2) = (r / 2) ^ (1 / 2 : ℝ) := by
      rw [show (2 / r) ^ (ν - 1 / 2) = (r / 2) ^ (-(ν - 1 / 2)) by
        rw [← inv_div, Real.inv_rpow (half_pos hr).le, Real.rpow_neg (half_pos hr).le],
        ← Real.rpow_add (half_pos hr)]; ring_nf
    have hsqrt_prod : (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ (1 / 2 : ℝ) =
        Real.sqrt Real.pi * r := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 2 * Real.pi * r * (r / 2) = Real.pi * r ^ 2 by ring,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hr.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hr_eq : (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ ν * r⁻¹ * (2 / r) ^ (ν - 1 / 2) /
        Real.sqrt Real.pi = 1 := by
      rw [show (2 * Real.pi * r) ^ (1 / 2 : ℝ) * (r / 2) ^ ν * r⁻¹ * (2 / r) ^ (ν - 1 / 2) =
          (2 * Real.pi * r) ^ (1 / 2 : ℝ) * ((r / 2) ^ ν * (2 / r) ^ (ν - 1 / 2)) * r⁻¹ by ring,
        hpow, hsqrt_prod]
      field_simp [hpi, hr.ne']
    exact_mod_cast hr_eq
  have hw_pow : w ^ ((1 / 2 : ℝ) : ℂ) * w ^ (ν : ℂ) = w ^ ((ν + 1 / 2 : ℝ) : ℂ) := by
    rw [← cpow_add _ _ hw0]; congr 1; push_cast; ring
  have hexp_cancel : exp (-((r : ℂ) * w)) * exp ((r : ℂ) * w) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hpi_c : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG_c : Gamma ((ν : ℂ) + 1 / 2) ≠ 0 := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [h2pirw, hrw2]
  calc (((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * w ^ ((1 / 2 : ℝ) : ℂ) *
        exp (-((r : ℂ) * w)) * ((((r / 2) ^ ν : ℝ) : ℂ) * w ^ (ν : ℂ) /
          (Gamma ((ν : ℂ) + 1 / 2) * (Real.sqrt Real.pi : ℂ)) *
          ((r : ℂ)⁻¹ * (exp ((r : ℂ) * w) * (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ) *
            ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
              (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ))))
      = ((((2 * Real.pi * r) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((r / 2) ^ ν : ℝ) : ℂ) * (r : ℂ)⁻¹ *
          (((2 / r) ^ (ν - 1 / 2) : ℝ) : ℂ) / (Real.sqrt Real.pi : ℂ)) *
        (exp (-((r : ℂ) * w)) * exp ((r : ℂ) * w)) *
        (w ^ ((1 / 2 : ℝ) : ℂ) * w ^ (ν : ℂ)) / Gamma ((ν : ℂ) + 1 / 2) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by field_simp [hpi_c, hG_c]
    _ = w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
        ∫ u in Ioc (0 : ℝ) (2 * r), exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          (((1 - u / (2 * r)) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
        rw [hreal_c, hexp_cancel, hw_pow, one_mul, one_mul]

private lemma tendsto_mul_laplace_tail_Ioi {α : ℝ} (hα : -1 < α) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * ∫ u in Ioi (2 * r),
        exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h_half : IntegrableOn (fun u : ℝ ↦ Real.exp (-(w.re / 2) * u) * u ^ α) (Ioi 0) := by
    simpa [show α + 1 - 1 = α by ring] using
      integrableOn_exp_neg_mul_rpow_Ioi (a := α + 1) (b := w.re / 2) (by linarith) (half_pos hw)
  let M : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-(w.re / 2) * u) * u ^ α
  have hM_lim : Tendsto (fun r : ℝ ↦ M * (r ^ (1 : ℝ) * Real.exp (-w.re * r))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 w.re hw).const_mul M
  refine squeeze_zero_norm' ?_ hM_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hsub : Ioi (2 * r) ⊆ Ioi (0 : ℝ) := fun u hu ↦ by rw [mem_Ioi] at hu ⊢; linarith
  have hint_tail := (integrableOn_cexp_neg_mul_rpow_Ioi hα hw).mono_set hsub
  have hhalf_tail := h_half.mono_set hsub
  have hbd : ∀ u ∈ Ioi (2 * r),
      ‖exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)‖ ≤
        Real.exp (-w.re * r) * (Real.exp (-(w.re / 2) * u) * u ^ α) := fun u hu ↦ by
    rw [mem_Ioi] at hu
    have hu0 : 0 < u := by linarith
    rw [norm_mul, Complex.norm_exp, show (-w * (u : ℂ)).re = -w.re * u by simp,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), ← mul_assoc,
      ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_nonneg hu0.le _)
  have hmono_set : ∫ u in Ioi (2 * r), Real.exp (-(w.re / 2) * u) * u ^ α ≤ M := by
    refine setIntegral_mono_set h_half ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc r * ‖∫ u in Ioi (2 * r), exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)‖
      ≤ r * ∫ u in Ioi (2 * r), ‖exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hr.le
    _ ≤ r * ∫ u in Ioi (2 * r), Real.exp (-w.re * r) * (Real.exp (-(w.re / 2) * u) * u ^ α) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint_tail.norm (hhalf_tail.const_mul _) measurableSet_Ioi hbd) hr.le
    _ = r * (Real.exp (-w.re * r) * ∫ u in Ioi (2 * r), Real.exp (-(w.re / 2) * u) * u ^ α) := by
        rw [integral_const_mul]
    _ ≤ r * (Real.exp (-w.re * r) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmono_set (Real.exp_pos _).le) hr.le
    _ = M * (r ^ (1 : ℝ) * Real.exp (-w.re * r)) := by rw [Real.rpow_one]; ring

private lemma tendsto_laplace_besselI_second_order_main {ν : ℝ} (hν : 3 / 2 < ν)
    {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ ∫ u in Ioc (0 : ℝ) (2 * r),
        exp (-w * (u : ℂ)) * ((u ^ (ν - 1 / 2) : ℝ) : ℂ) *
          ((r : ℂ) * ((((1 - u / (2 * r)) ^ (ν - 1 / 2) - 1 : ℝ)) : ℂ))) atTop
      (𝓝 (-(((ν - 1 / 2) / 2 : ℝ) : ℂ) *
        (Gamma ((ν + 3 / 2 : ℝ) : ℂ) / w ^ ((ν + 3 / 2 : ℝ) : ℂ)))) := by
  let α : ℝ := ν - 1 / 2
  have hα1 : 1 < α := by dsimp [α]; linarith
  let f₀ : ℝ → ℂ := fun u ↦ exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)
  let G : ℝ → ℝ → ℂ := fun r u ↦ (Ioc 0 (2 * r)).indicator
    (fun t ↦ f₀ t * ((r : ℂ) * ((((1 - t / (2 * r)) ^ α - 1 : ℝ)) : ℂ))) u
  let g_lim : ℝ → ℂ := fun u ↦
    -((α / 2 : ℝ) : ℂ) * (exp (-w * (u : ℂ)) * ((u ^ (α + 1) : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun u ↦ (α / 2) * (Real.exp (-w.re * u) * u ^ (α + 1))
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_rpow_Ioi (a := α + 2) (b := w.re) (by linarith) hw).const_mul
        (α / 2))
      (fun u _ ↦ by dsimp [bound]; rw [show α + 2 - 1 = α + 1 by ring]) measurableSet_Ioi
  have hG_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (G r) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
    exact (Measurable.indicator (by fun_prop) measurableSet_Ioc).aestronglyMeasurable
  have hG_bound : ∀ᶠ r in atTop, ∀ᵐ u ∂volume.restrict (Ioi 0), ‖G r u‖ ≤ bound u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    by_cases hur : u ∈ Ioc (0 : ℝ) (2 * r)
    · simp only [G, indicator_of_mem hur, f₀]
      have ht_mem : u / (2 * r) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.le (by positivity), (div_le_one (by positivity)).mpr hur.2⟩
      have hdiff_le : r * |(1 - u / (2 * r)) ^ α - 1| ≤ (α / 2) * u :=
        (mul_le_mul_of_nonneg_left (abs_one_sub_rpow_sub_one_le hα1 ht_mem) hr.le).trans_eq
          (by field_simp [hr.ne'])
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
        show (-w * (u : ℂ)).re = -w.re * u by simp,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
        Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_real, Real.norm_eq_abs]
      calc Real.exp (-w.re * u) * u ^ α * (r * |(1 - u / (2 * r)) ^ α - 1|)
          ≤ Real.exp (-w.re * u) * u ^ α * ((α / 2) * u) :=
            mul_le_mul_of_nonneg_left hdiff_le
              (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
        _ = bound u := by
            dsimp [bound]
            linear_combination (α / 2) * Real.exp (-w.re * u) * (Real.rpow_add_one hu.ne' α).symm
    · simp only [G, indicator_of_notMem hur, norm_zero]
      exact mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
  have hG_lim : ∀ᵐ u ∂volume.restrict (Ioi 0), Tendsto (fun r ↦ G r u) atTop (𝓝 (g_lim u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hd0 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ α) (-α) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).rpow_const
        (Or.inl (by norm_num))).congr_deriv
        (by dsimp only [Pi.sub_apply, id]; rw [sub_zero, Real.one_rpow]; ring)
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 - t) ^ α - 1)) (𝓝[≠] 0) (𝓝 (-α)) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hd0
    have ht_nhds : Tendsto (fun r : ℝ ↦ u / (2 * r)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          tendsto_inv_atTop_zero.const_mul (u / 2))
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          exact (div_pos hu (by positivity)).ne')
    have hreal_lim : Tendsto (fun r : ℝ ↦ r * ((1 - u / (2 * r)) ^ α - 1)) atTop
        (𝓝 (-(α / 2) * u)) := by
      have hmul := (hslope.comp ht_nhds).const_mul (u / 2)
      rw [show u / 2 * (-α) = -(α / 2) * u by ring] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      dsimp only [Function.comp_apply]; field_simp [hu.ne', hr.ne']
    have hc_lim : Tendsto
        (fun r : ℝ ↦ f₀ u * ((r : ℂ) * ((((1 - u / (2 * r)) ^ α - 1 : ℝ)) : ℂ)))
        atTop (𝓝 (g_lim u)) := by
      have h1 := ((continuous_ofReal.tendsto (-(α / 2) * u)).comp hreal_lim).const_mul (f₀ u)
      have hval : f₀ u * ((-(α / 2) * u : ℝ) : ℂ) = g_lim u := by
        dsimp only [f₀, g_lim]
        have hpow_c : ((u ^ α : ℝ) : ℂ) * (u : ℂ) = ((u ^ (α + 1) : ℝ) : ℂ) := by
          exact_mod_cast (Real.rpow_add_one hu.ne' α).symm
        push_cast
        linear_combination -((α : ℂ) / 2) * exp (-w * (u : ℂ)) * hpow_c
      rw [hval] at h1
      exact h1.congr fun r ↦ by dsimp only [Function.comp_apply]; push_cast; ring
    refine hc_lim.congr' ?_
    filter_upwards [eventually_ge_atTop u] with r hr
    exact (indicator_of_mem (⟨hu, by linarith⟩ : u ∈ Ioc (0 : ℝ) (2 * r))
      (fun t ↦ f₀ t * ((r : ℂ) * ((((1 - t / (2 * r)) ^ α - 1 : ℝ)) : ℂ)))).symm
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bound
    hbound_int hG_lim
  have hg_int_eq : ∫ u in Ioi (0 : ℝ), g_lim u =
      -((α / 2 : ℝ) : ℂ) * (Gamma ((ν + 3 / 2 : ℝ) : ℂ) / w ^ ((ν + 3 / 2 : ℝ) : ℂ)) := by
    dsimp only [g_lim]
    rw [integral_const_mul, show α + 1 = ν + 3 / 2 - 1 by dsimp [α]; ring,
      integral_cexp_neg_mul_rpow_Ioi (a := ν + 3 / 2) (by linarith) hw]
  rw [hg_int_eq] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (2 * r) ⊆ Ioi 0)]

private lemma tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one_of_gt {ν : ℝ}
    (hν : 3 / 2 < ν) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) *
        (((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
          exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1))
      atTop (𝓝 (-(4 * (ν : ℂ) ^ 2 - 1) / (8 * w))) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let α : ℝ := ν - 1 / 2
  let f₀ : ℝ → ℂ := fun u ↦ exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)
  have hG_ne : Gamma ((ν : ℂ) + 1 / 2) ≠ 0 := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hw_cpow_ne : w ^ ((ν + 1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero hw0]; exact exp_ne_zero _
  have hcomb := ((tendsto_laplace_besselI_second_order_main hν hw).sub
    (tendsto_mul_laplace_tail_Ioi (by dsimp [α]; linarith : -1 < α) hw)).const_mul
      (w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2))
  have hlim_val : w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
      (-(((ν - 1 / 2) / 2 : ℝ) : ℂ) *
        (Gamma ((ν + 3 / 2 : ℝ) : ℂ) / w ^ ((ν + 3 / 2 : ℝ) : ℂ)) - 0) =
      -(4 * (ν : ℂ) ^ 2 - 1) / (8 * w) := by
    have hGam_step : Gamma ((ν + 3 / 2 : ℝ) : ℂ) =
        ((ν : ℂ) + 1 / 2) * Gamma ((ν : ℂ) + 1 / 2) := by
      rw [show ((ν + 3 / 2 : ℝ) : ℂ) = ((ν : ℂ) + 1 / 2) + 1 by push_cast; ring]
      exact Gamma_add_one ((ν : ℂ) + 1 / 2) fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [add_re, ofReal_re, div_ofNat_re, one_re, zero_re] at hre; linarith
    have hw_step : w ^ ((ν + 3 / 2 : ℝ) : ℂ) = w ^ ((ν + 1 / 2 : ℝ) : ℂ) * w := by
      rw [show ((ν + 3 / 2 : ℝ) : ℂ) = ((ν + 1 / 2 : ℝ) : ℂ) + 1 by push_cast; ring,
        cpow_add _ _ hw0, cpow_one]
    have hα_c : (((ν - 1 / 2) / 2 : ℝ) : ℂ) = ((ν : ℂ) - 1 / 2) / 2 := by push_cast; ring
    rw [sub_zero, hGam_step, hw_step, hα_c]
    set gν : ℂ := Gamma ((ν : ℂ) + 1 / 2)
    set wν : ℂ := w ^ ((ν + 1 / 2 : ℝ) : ℂ)
    field_simp [hG_ne, hw_cpow_ne, hw0]; ring
  rw [hlim_val] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hf₀_int : IntegrableOn f₀ (Ioi 0) :=
    integrableOn_cexp_neg_mul_rpow_Ioi (by dsimp [α]; linarith : -1 < α) hw
  have hf₀_ioc : IntegrableOn f₀ (Ioc 0 (2 * r)) := hf₀_int.mono_set Ioc_subset_Ioi_self
  have hf₀_ioi : IntegrableOn f₀ (Ioi (2 * r)) :=
    hf₀_int.mono_set fun u hu ↦ by rw [mem_Ioi] at hu ⊢; linarith
  have hfr_ioc : IntegrableOn (fun u ↦ f₀ u * (((1 - u / (2 * r)) ^ α : ℝ) : ℂ))
      (Ioc 0 (2 * r)) := by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    refine ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn.mul ?_).mul
      ?_
    · exact continuous_ofReal.continuousOn.comp
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by dsimp [α]; linarith)) (mapsTo_univ _ _)
    · exact continuous_ofReal.continuousOn.comp
        (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by dsimp [α]; linarith))
        (mapsTo_univ _ _)
  have hunion : Ioc (0 : ℝ) (2 * r) ∪ Ioi (2 * r) = Ioi 0 := by
    ext u; simp only [mem_union, mem_Ioc, mem_Ioi]
    exact ⟨fun h ↦ h.elim And.left (fun h2 ↦ by linarith),
      fun hu ↦ (le_or_gt u (2 * r)).imp (fun h ↦ ⟨hu, h⟩) id⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) (2 * r)) (Ioi (2 * r)) :=
    disjoint_left.mpr fun _ hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have hone : w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
      ((∫ u in Ioc (0 : ℝ) (2 * r), f₀ u) + ∫ u in Ioi (2 * r), f₀ u) = 1 := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hf₀_ioc hf₀_ioi, hunion]
    have hlap := integral_cexp_neg_mul_rpow_Ioi (a := ν + 1 / 2) (by linarith) hw
    rw [show ν + 1 / 2 - 1 = α by dsimp [α]; ring] at hlap
    have hG_cast : Gamma ((ν : ℂ) + 1 / 2) = Gamma ((ν + 1 / 2 : ℝ) : ℂ) := by
      congr 1; push_cast; ring
    have hG_ne' : Gamma ((ν + 1 / 2 : ℝ) : ℂ) ≠ 0 := hG_cast ▸ hG_ne
    change w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2) *
      (∫ u in Ioi (0 : ℝ), exp (-w * (u : ℂ)) * ((u ^ α : ℝ) : ℂ)) = 1
    rw [hlap, hG_cast, div_mul_div_cancel₀ hG_ne', div_self hw_cpow_ne]
  have hsub_ioc : (∫ u in Ioc (0 : ℝ) (2 * r), f₀ u * (((1 - u / (2 * r)) ^ α : ℝ) : ℂ)) -
      ∫ u in Ioc (0 : ℝ) (2 * r), f₀ u =
      ∫ u in Ioc (0 : ℝ) (2 * r), f₀ u * ((((1 - u / (2 * r)) ^ α - 1 : ℝ)) : ℂ) := by
    rw [← integral_sub hfr_ioc hf₀_ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by push_cast; ring
  have hmul_r : (r : ℂ) * ∫ u in Ioc (0 : ℝ) (2 * r),
        f₀ u * ((((1 - u / (2 * r)) ^ α - 1 : ℝ)) : ℂ) =
      ∫ u in Ioc (0 : ℝ) (2 * r),
        f₀ u * ((r : ℂ) * ((((1 - u / (2 * r)) ^ α - 1 : ℝ)) : ℂ)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [scaled_besselI_eq_laplace_of_gt (by linarith) hr hw]
  set C_w : ℂ := w ^ ((ν + 1 / 2 : ℝ) : ℂ) / Gamma ((ν : ℂ) + 1 / 2)
  dsimp only [f₀, α] at hone hsub_ioc hmul_r ⊢
  linear_combination -C_w * hmul_r - (r : ℂ) * C_w * hsub_ioc - (r : ℂ) * hone

/-- **Second-order right-half-plane Hankel ray asymptotic for `Complex.besselI`**:
for every real order `ν : ℝ` and every `w : ℂ` with `0 < w.re`,
`r * ((2 * π * (r * w)) ^ (1 / 2) * exp (-(r * w)) * I_ν(r * w) - 1) → -(4 * ν ^ 2 - 1) / (8 * w)`
as `r → ∞`. -/
theorem tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one {ν : ℝ} {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) *
        (((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
          exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1))
      atTop (𝓝 (-(4 * (ν : ℂ) ^ 2 - 1) / (8 * w))) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let S : ℝ → ℝ → ℂ := fun μ r ↦
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
      exp (-((r : ℂ) * w)) * besselI (μ : ℂ) ((r : ℂ) * w)
  have step_down : ∀ μ : ℝ,
      Tendsto (fun r : ℝ ↦ (r : ℂ) * (S (μ + 2) r - 1)) atTop
        (𝓝 (-(4 * ((μ + 2 : ℝ) : ℂ) ^ 2 - 1) / (8 * w))) →
      Tendsto (fun r : ℝ ↦ (r : ℂ) * (S μ r - 1)) atTop
        (𝓝 (-(4 * (μ : ℂ) ^ 2 - 1) / (8 * w))) := by
    intro μ h₂
    have h₁ : Tendsto (S (μ + 1)) atTop (𝓝 1) :=
      tendsto_cpow_half_mul_cexp_neg_mul_besselI (ν := μ + 1) hw
    have hcomb := (h₁.const_mul (2 * ((μ : ℂ) + 1) / w)).add h₂
    have hval : 2 * ((μ : ℂ) + 1) / w * 1 + -(4 * ((μ + 2 : ℝ) : ℂ) ^ 2 - 1) / (8 * w) =
        -(4 * (μ : ℂ) ^ 2 - 1) / (8 * w) := by push_cast; field_simp [hw0]; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hrw0 : (r : ℂ) * w ≠ 0 := mul_ne_zero hr0 hw0
    have hrec := two_mul_self_mul_besselI ((μ : ℂ) + 1) ((r : ℂ) * w)
    rw [show (μ : ℂ) + 1 - 1 = (μ : ℂ) by ring,
      show (μ : ℂ) + 1 + 1 = ((μ + 2 : ℝ) : ℂ) by push_cast; ring] at hrec
    have hI : besselI (μ : ℂ) ((r : ℂ) * w) =
        2 * ((μ : ℂ) + 1) / ((r : ℂ) * w) * besselI ((μ + 1 : ℝ) : ℂ) ((r : ℂ) * w) +
          besselI ((μ + 2 : ℝ) : ℂ) ((r : ℂ) * w) := by
      apply mul_left_cancel₀ hrw0
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hrw0,
        show ((μ + 1 : ℝ) : ℂ) = (μ : ℂ) + 1 by push_cast; ring]
      linear_combination -hrec
    dsimp only [S]; rw [hI]; field_simp [hr0, hw0]; ring
  suffices h : ∀ k : ℕ, ∀ μ : ℝ, 3 / 2 - (k : ℝ) < μ →
      Tendsto (fun r : ℝ ↦ (r : ℂ) * (S μ r - 1)) atTop
        (𝓝 (-(4 * (μ : ℂ) ^ 2 - 1) / (8 * w))) by
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / 2 - ν)
    exact h k ν (by linarith)
  intro k
  induction k with
  | zero =>
    intro μ hμ
    exact tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one_of_gt (by simpa using hμ) hw
  | succ k ih =>
    intro μ hμ
    exact step_down μ (ih (μ + 2) (by push_cast at hμ ⊢; linarith))

/-- **Modified Bessel ratio ray asymptotic**: for all real orders `ν, μ : ℝ` and every `w : ℂ`
with `0 < w.re`, `r * (I_ν(r * w) / I_μ(r * w) - 1) → (μ ^ 2 - ν ^ 2) / (2 * w)` as `r → ∞`. -/
theorem tendsto_mul_besselI_div_besselI_sub_one {ν μ : ℝ} {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦
      (r : ℂ) * (besselI (ν : ℂ) ((r : ℂ) * w) / besselI (μ : ℂ) ((r : ℂ) * w) - 1))
      atTop (𝓝 (((μ : ℂ) ^ 2 - (ν : ℂ) ^ 2) / (2 * w))) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  let P : ℝ → ℂ := fun r ↦
    ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) * exp (-((r : ℂ) * w))
  let S : ℝ → ℝ → ℂ := fun α r ↦ P r * besselI (α : ℂ) ((r : ℂ) * w)
  have hSμ : Tendsto (S μ) atTop (𝓝 1) :=
    tendsto_cpow_half_mul_cexp_neg_mul_besselI (ν := μ) hw
  have hnum : Tendsto (fun r : ℝ ↦ (r : ℂ) * (S ν r - 1) - (r : ℂ) * (S μ r - 1)) atTop
      (𝓝 (-(4 * (ν : ℂ) ^ 2 - 1) / (8 * w) - -(4 * (μ : ℂ) ^ 2 - 1) / (8 * w))) :=
    (tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one (ν := ν) hw).sub
      (tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one (ν := μ) hw)
  have hquot := hnum.div hSμ one_ne_zero
  rw [show (-(4 * (ν : ℂ) ^ 2 - 1) / (8 * w) - -(4 * (μ : ℂ) ^ 2 - 1) / (8 * w)) / 1 =
      ((μ : ℂ) ^ 2 - (ν : ℂ) ^ 2) / (2 * w) by field_simp [hw0]; ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hSμ.eventually_ne one_ne_zero] with r hr hS_ne
  have h2pirw : 2 * (Real.pi : ℂ) * ((r : ℂ) * w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'))
      (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw0)
  have hP_ne : P r ≠ 0 := by
    dsimp only [P]
    rw [cpow_def_of_ne_zero h2pirw]
    exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  have hIμ_ne : besselI (μ : ℂ) ((r : ℂ) * w) ≠ 0 :=
    fun h0 ↦ hS_ne (by dsimp only [S]; rw [h0, mul_zero])
  dsimp only [Pi.div_apply, S]; field_simp [hP_ne, hIμ_ne]; ring

/-- **Order-`0` to order-`1` modified Bessel ratio ray asymptotic**: for every `w : ℂ` with
`0 < w.re`, `r * (I_0(r * w) / I_1(r * w) - 1) → 1 / (2 * w)` as `r → ∞`. -/
theorem tendsto_mul_besselI_zero_div_besselI_one_sub_one {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun r : ℝ ↦
      (r : ℂ) * (besselI 0 ((r : ℂ) * w) / besselI 1 ((r : ℂ) * w) - 1))
      atTop (𝓝 (1 / (2 * w))) := by
  simpa using tendsto_mul_besselI_div_besselI_sub_one (ν := 0) (μ := 1) hw

/-! ### Order-`3 / 2` closed form and right-half-plane / decay-rate sharpness witnesses -/

/-- Exact closed form for `Complex.besselI (-1 / 2)` at every nonzero `z : ℂ`:
`I_{-1/2}(z) = (2 * (z / 2) ^ (1 / 2) / (√π * z)) * cosh z`. -/
theorem besselI_neg_one_half {z : ℂ} (hz : z ≠ 0) :
    besselI ((-1 / 2 : ℝ) : ℂ) z =
      2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * z) * cosh z := by
  have hcosh_sum : HasSum (fun j : ℕ ↦ z ^ (2 * j) / ((2 * j).factorial : ℂ)) (cosh z) := by
    have hcos := hasSum_cos (z * I)
    rw [cos_mul_I z] at hcos
    refine hcos.congr_fun fun j ↦ ?_
    have hIpow : (-1 : ℂ) ^ j * (z * I) ^ (2 * j) = z ^ (2 * j) := by
      rw [mul_pow, pow_mul I 2 j, I_sq, ← mul_assoc, mul_comm ((-1 : ℂ) ^ j) (z ^ (2 * j)),
        mul_assoc, ← mul_pow]
      norm_num
    rw [hIpow]
  refine (hasSum_besselI ((-1 / 2 : ℝ) : ℂ) z).unique
    ((hcosh_sum.mul_left (2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * z))).congr_fun fun j ↦ ?_)
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hbase : (z / 2) ^ ((-1 / 2 : ℝ) : ℂ) = 2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / z := by
    have hmul : (z / 2) ^ ((-1 / 2 : ℝ) : ℂ) * (z / 2) = (z / 2) ^ ((1 / 2 : ℝ) : ℂ) := by
      conv_rhs =>
        rw [show ((1 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) + 1 by push_cast; ring,
          cpow_add _ _ hz2, cpow_one]
    have hcast : ((-1 / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast] at hmul ⊢
    field_simp [hz]; linear_combination 2 * hmul
  have hpow : (z / 2) ^ (2 * (j : ℂ) + ((-1 / 2 : ℝ) : ℂ)) =
      (2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / z) * (z ^ (2 * j) / ((4 : ℝ) ^ j : ℂ)) := by
    rw [show 2 * (j : ℂ) + ((-1 / 2 : ℝ) : ℂ) = ((-1 / 2 : ℝ) : ℂ) + ((2 * j : ℕ) : ℂ) by
        push_cast; ring,
      cpow_add _ _ hz2, cpow_natCast, hbase, div_pow, show (2 : ℂ) ^ (2 * j) = ((4 : ℝ) ^ j : ℂ) by
        rw [pow_mul]; push_cast; norm_num]
  have hgam : Gamma ((j : ℂ) + ((-1 / 2 : ℝ) : ℂ) + 1) =
      (((2 * j).factorial : ℂ) / (((4 : ℝ) ^ j : ℂ) * (j.factorial : ℂ))) *
        (Real.sqrt Real.pi : ℂ) := by
    rw [show (j : ℂ) + ((-1 / 2 : ℝ) : ℂ) + 1 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Gamma_ofReal, Real.Gamma_nat_add_half_eq_factorial j]
    push_cast; ring
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h2jf : ((2 * j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
  have h4 : ((4 : ℝ) ^ j : ℂ) ≠ 0 := by norm_num
  rw [hpow, hgam]; field_simp [hz, hpi, hjf, h2jf, h4]

/-- Exact closed form for `Complex.besselI (3 / 2)` at every nonzero `z : ℂ`:
`I_{3/2}(z) = (2 * (z / 2) ^ (1 / 2) / (√π * z)) * (cosh z - sinh z / z)`. -/
theorem besselI_three_halves {z : ℂ} (hz : z ≠ 0) :
    besselI ((3 / 2 : ℝ) : ℂ) z =
      2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * z) *
        (cosh z - sinh z / z) := by
  have hrec := two_mul_self_mul_besselI ((1 / 2 : ℝ) : ℂ) z
  rw [show ((1 / 2 : ℝ) : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show ((1 / 2 : ℝ) : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    show 2 * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, one_mul,
    besselI_one_half hz, besselI_neg_one_half hz] at hrec
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hz, hpi] at hrec ⊢
  linear_combination hrec

/-- Exact normalized order-`3 / 2` witness: for every nonzero `z : ℂ`,
`(2 * π * z) ^ (1 / 2) * exp (-z) * I_{3/2}(z) = 1 - 1 / z + (1 + 1 / z) * exp (-2 * z)`. -/
theorem cpow_half_mul_cexp_neg_mul_besselI_three_halves {z : ℂ} (hz : z ≠ 0) :
    ((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * exp (-z) * besselI ((3 / 2 : ℝ) : ℂ) z =
      1 - 1 / z + (1 + 1 / z) * exp (-2 * z) := by
  rw [besselI_three_halves hz, Complex.cosh, Complex.sinh]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_pos : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hexp_neg : exp (-z) * exp (-z) = exp (-2 * z) := by rw [← exp_add]; congr 1; ring
  calc ((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * exp (-z) *
        (2 * (z / 2) ^ ((1 / 2 : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * z) *
          ((exp z + exp (-z)) / 2 - (exp z - exp (-z)) / 2 / z))
      = (((2 * (Real.pi : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)) * ((z / 2) ^ ((1 / 2 : ℝ) : ℂ))) /
          ((Real.sqrt Real.pi : ℂ) * z) *
          ((exp (-z) * exp z + exp (-z) * exp (-z)) -
            (exp (-z) * exp z - exp (-z) * exp (-z)) / z) := by field_simp [hz, hpi]
    _ = 1 - 1 / z + (1 + 1 / z) * exp (-2 * z) := by
        rw [cpow_two_pi_mul_cpow_div_two hz, div_self (mul_ne_zero hpi hz), one_mul,
          hexp_pos, hexp_neg]
        field_simp [hz]; ring

/-- Domain sharpness witness for `0 < w.re` in
`tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one`: along the negative real ray `w = -1` at
`ν = 3 / 2`, the rescaled remainder does not converge to `-(4 * (3 / 2) ^ 2 - 1) / (8 * (-1))`. -/
theorem not_tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one_neg_one :
    ¬ Tendsto (fun r : ℝ ↦ (r : ℂ) *
        (((2 * (Real.pi : ℂ) * ((r : ℂ) * (-1))) ^ ((1 / 2 : ℝ) : ℂ)) *
          exp (-((r : ℂ) * (-1))) * besselI ((3 / 2 : ℝ) : ℂ) ((r : ℂ) * (-1)) - 1))
      atTop (𝓝 (-(4 * ((3 / 2 : ℝ) : ℂ) ^ 2 - 1) / (8 * (-1)))) := by
  intro hlim
  rw [show -(4 * ((3 / 2 : ℝ) : ℂ) ^ 2 - 1) / (8 * (-1)) = 1 by push_cast; norm_num] at hlim
  have hlim_norm : Tendsto (fun r : ℝ ↦
      ‖(r : ℂ) * (((2 * (Real.pi : ℂ) * ((r : ℂ) * (-1))) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * (-1))) * besselI ((3 / 2 : ℝ) : ℂ) ((r : ℂ) * (-1)) - 1)‖)
      atTop (𝓝 1) := by simpa using hlim.norm
  have hnorm : Tendsto (fun r : ℝ ↦ ‖(1 : ℂ) + ((r : ℂ) - 1) * exp (2 * (r : ℂ))‖)
      atTop (𝓝 1) := by
    refine hlim_norm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_half_mul_cexp_neg_mul_besselI_three_halves (mul_ne_zero hr0 (by norm_num))]
    congr 1; rw [show -2 * ((r : ℂ) * (-1)) = 2 * (r : ℂ) by ring]; field_simp [hr0]; ring
  obtain ⟨R, hR⟩ :=
    eventually_atTop.mp (hnorm.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let r₀ : ℝ := max R 2
  have hlt : ‖(1 : ℂ) + ((r₀ : ℂ) - 1) * exp (2 * (r₀ : ℂ))‖ < 2 := hR r₀ (le_max_left R 2)
  have hr₀_ge : (2 : ℝ) ≤ r₀ := le_max_right R 2
  have hexp_ge : (5 : ℝ) ≤ Real.exp (2 * r₀) := by linarith [Real.add_one_le_exp (2 * r₀)]
  have hge : 6 ≤ ‖(1 : ℂ) + ((r₀ : ℂ) - 1) * exp (2 * (r₀ : ℂ))‖ := by
    rw [show (1 : ℂ) + ((r₀ : ℂ) - 1) * exp (2 * (r₀ : ℂ)) =
        ((1 + (r₀ - 1) * Real.exp (2 * r₀) : ℝ) : ℂ) by push_cast [ofReal_exp]; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  linarith

/-- Uniform `O(r⁻¹)` rate for the normalized Hankel ray remainder of `Complex.besselI` for every
`ν : ℝ` and `0 < w.re`. -/
theorem isBigO_cpow_half_mul_cexp_neg_mul_besselI_sub_one_inv {ν : ℝ} {w : ℂ} (hw : 0 < w.re) :
    (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1) =O[atTop]
      (fun r : ℝ ↦ r⁻¹) := by
  let L : ℂ := -(4 * (ν : ℂ) ^ 2 - 1) / (8 * w)
  have hlim := (tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one (ν := ν) hw).norm
  refine IsBigO.of_bound (‖L‖ + 1) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (Iio_mem_nhds (lt_add_one ‖L‖))] with r hr hlt
  have hlt' : r * ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
      exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1‖ < ‖L‖ + 1 := by
    simpa [L, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] using hlt
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_mul_inv, le_div_iff₀' hr]
  exact hlt'.le

/-- **Exact `Θ(r⁻¹)` decay rate** of the normalized Hankel ray remainder of `Complex.besselI`
whenever `|ν| ≠ 1 / 2` and `0 < w.re`. -/
theorem isTheta_cpow_half_mul_cexp_neg_mul_besselI_sub_one_inv {ν : ℝ} (hν : |ν| ≠ 1 / 2)
    {w : ℂ} (hw : 0 < w.re) :
    (fun r : ℝ ↦ ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1) =Θ[atTop]
      (fun r : ℝ ↦ r⁻¹) := by
  refine ⟨isBigO_cpow_half_mul_cexp_neg_mul_besselI_sub_one_inv hw, ?_⟩
  let L : ℂ := -(4 * (ν : ℂ) ^ 2 - 1) / (8 * w)
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnum_ne : 4 * ν ^ 2 - 1 ≠ 0 := by
    intro h0
    have hfac : (ν - 1 / 2) * (ν + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · rw [show ν = 1 / 2 by linarith] at hν; norm_num at hν
    · rw [show ν = -(1 / 2) by linarith] at hν; norm_num at hν
  have hL_ne : L ≠ 0 := by
    dsimp only [L]
    rw [show -(4 * (ν : ℂ) ^ 2 - 1) = ((-(4 * ν ^ 2 - 1) : ℝ) : ℂ) by push_cast; ring]
    exact div_ne_zero (ofReal_ne_zero.mpr (neg_ne_zero.mpr hnum_ne)) (mul_ne_zero (by norm_num) hw0)
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hlim := (tendsto_mul_cpow_half_mul_cexp_neg_mul_besselI_sub_one (ν := ν) hw).norm
  refine IsBigO.of_bound (2 / ‖L‖) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (Ioi_mem_nhds (half_lt_self hL_pos))] with r hr hgt
  have hgt' : ‖L‖ / 2 <
      r * ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
        exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1‖ := by
    simpa [L, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] using hgt
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_eq_one_div, div_le_iff₀ hr]
  have hle : 1 ≤ 2 / ‖L‖ * (r * ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
      exp (-((r : ℂ) * w)) * besselI (ν : ℂ) ((r : ℂ) * w) - 1‖) := by
    rw [div_mul_eq_mul_div, one_le_div hL_pos]; linarith
  linarith

end Complex

end
