module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Vanishing of the Schwarzian Derivative and Möbius Classification

A holomorphic function `f` on a nonempty open connected set `U ⊆ ℂ` with nonvanishing derivative
satisfies `TauCeti.schwarzian f z = 0` on `U` if and only if `f` agrees on `U` with a Möbius
transformation `z ↦ (a * z + b) / (c * z + d)` (`a * d - b * c ≠ 0`, `c * z + d ≠ 0` on `U`).

## Main declarations

* `Complex.schwarzian_moebius_eq_zero`: every nondegenerate Möbius transformation has vanishing
  Schwarzian derivative away from its pole.
* `Complex.eqOn_moebius_of_schwarzian_eq_zero`: a holomorphic function with nonvanishing
  derivative and vanishing Schwarzian derivative on an open connected set agrees there with a
  nondegenerate Möbius transformation.
* `Complex.eqOn_moebius_iff_schwarzian_eq_zero`: characterization of local Möbius functions on
  open connected sets by the vanishing of the Schwarzian derivative.
* `Complex.schwarzian_exp`, `Complex.not_eqOn_moebius_exp`: concrete non-Möbius witness showing
  `Complex.exp` has constant Schwarzian derivative `-1 / 2` and agrees with no Möbius map on any
  nonempty open connected domain.

## References

* Abhishek Pandey, *A complete classification of isometries of quasihyperbolic domains*,
  arXiv:2611.24282 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric Set Topology

/-- Every nondegenerate Möbius transformation `w ↦ (a * w + b) / (c * w + d)` has vanishing
Schwarzian derivative away from its pole `c * z + d = 0`. -/
theorem schwarzian_moebius_eq_zero {a b c d : ℂ} (hD : a * d - b * c ≠ 0) {z : ℂ}
    (hz : c * z + d ≠ 0) :
    TauCeti.schwarzian (fun w ↦ (a * w + b) / (c * w + d)) z = 0 := by
  have h := TauCeti.schwarzian_moebius (f := fun w : ℂ ↦ w) hD analyticAt_id (by simpa using hz)
  simpa using h.trans (by simpa using TauCeti.schwarzian_affine 1 0 z)

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hre : 1 - w.re ≤ ‖w - 1‖ := by
    calc
      1 - w.re = (1 - w).re := by simp
      _ ≤ |(1 - w).re| := le_abs_self _
      _ ≤ ‖1 - w‖ := Complex.abs_re_le_norm _
      _ = ‖w - 1‖ := norm_sub_rev _ _
  linarith

private lemma exists_sq_mul_deriv_eq_on_ball {U : Set ℂ} {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hfan : AnalyticOnNhd ℂ f U) (hderiv : ∀ z ∈ U, deriv f z ≠ 0)
    (hS : ∀ z ∈ U, TauCeti.schwarzian f z = 0) (hr : 0 < r) (hBU : ball z₀ r ⊆ U)
    (hball : ∀ z ∈ ball z₀ r, ‖deriv f z / deriv f z₀ - 1‖ < 1) :
    ∃ α β : ℂ, ∀ z ∈ ball z₀ r, deriv f z * (α * z + β) ^ 2 = deriv f z₀ := by
  let P : ℂ → ℂ := logDeriv (deriv f)
  let g : ℂ → ℂ := fun z ↦
    Complex.exp (-(1 / 2 : ℂ) * Complex.log (deriv f z / deriv f z₀))
  have hzg : ∀ z ∈ ball z₀ r,
      HasDerivAt g (-(1 / 2 : ℂ) * P z * g z) z := by
    intro z hz
    have hzU : z ∈ U := hBU hz
    have hfan_z : AnalyticAt ℂ f z := hfan z hzU
    have hd_z : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      hfan_z.deriv.differentiableAt.hasDerivAt
    have hratio : HasDerivAt (fun w ↦ deriv f w / deriv f z₀)
        (deriv (deriv f) z / deriv f z₀) z := hd_z.div_const (deriv f z₀)
    have hslit : deriv f z / deriv f z₀ ∈ Complex.slitPlane :=
      mem_slitPlane_of_norm_sub_one_lt (hball z hz)
    have hlog : HasDerivAt (fun w ↦ Complex.log (deriv f w / deriv f z₀)) (P z) z := by
      have hcomp : HasDerivAt (fun w ↦ Complex.log (deriv f w / deriv f z₀))
          ((deriv f z / deriv f z₀)⁻¹ * (deriv (deriv f) z / deriv f z₀)) z := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp z hratio
      have hne : deriv f z ≠ 0 := hderiv z hzU
      have hz₀U : z₀ ∈ U := hBU (mem_ball_self hr)
      have hne₀ : deriv f z₀ ≠ 0 := hderiv z₀ hz₀U
      have hPeq : (deriv f z / deriv f z₀)⁻¹ * (deriv (deriv f) z / deriv f z₀) = P z := by
        change (deriv f z / deriv f z₀)⁻¹ * (deriv (deriv f) z / deriv f z₀) =
          logDeriv (deriv f) z
        rw [logDeriv_apply]
        field_simp
      exact hPeq ▸ hcomp
    have hmul := hlog.const_mul (-(1 / 2 : ℂ))
    have hexp : HasDerivAt g (g z * (-(1 / 2 : ℂ) * P z)) z := hmul.cexp
    convert hexp using 1
    ring
  have hdg_eq : ∀ z ∈ ball z₀ r, deriv g z = -(1 / 2 : ℂ) * P z * g z :=
    fun z hz ↦ (hzg z hz).deriv
  have hd2g : ∀ z ∈ ball z₀ r,
      HasDerivAt (deriv g) (-(1 / 2 : ℂ) * (TauCeti.schwarzian f z) * g z) z := by
    intro z hz
    have hzU : z ∈ U := hBU hz
    have hfan_z : AnalyticAt ℂ f z := hfan z hzU
    have hne : deriv f z ≠ 0 := hderiv z hzU
    have hPdiff : DifferentiableAt ℂ P z :=
      hfan_z.deriv.deriv.differentiableAt.div hfan_z.deriv.differentiableAt hne
    have hmul_deriv : HasDerivAt (fun w ↦ -(1 / 2 : ℂ) * P w * g w)
        (-(1 / 2 : ℂ) * (deriv P z * g z + P z * (-(1 / 2 : ℂ) * P z * g z))) z := by
      have h1 := (hPdiff.hasDerivAt.const_mul (-(1 / 2 : ℂ))).mul (hzg z hz)
      convert h1 using 1
      ring
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ -(1 / 2 : ℂ) * P w * g w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hdg_eq w hw
    have hS_z := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hfan_z hne
    have hgoal := hmul_deriv.congr_of_eventuallyEq hev
    convert hgoal using 1
    rw [hS_z]
    simp only [P]
    ring
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball z₀ r) :=
    fun z hz ↦ (hd2g z hz).differentiableAt.differentiableWithinAt
  have hd2g_zero : (ball z₀ r).EqOn (deriv (deriv g)) 0 := by
    intro z hz
    rw [Pi.zero_apply, (hd2g z hz).deriv, hS z (hBU hz)]
    simp
  obtain ⟨α, hα⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z₀ r).isPreconnected hdg_diff hd2g_zero
  have hg_diff : DifferentiableOn ℂ g (ball z₀ r) :=
    fun z hz ↦ (hzg z hz).differentiableAt.differentiableWithinAt
  have hlin_diff : DifferentiableOn ℂ (fun z : ℂ ↦ α * z) (ball z₀ r) :=
    differentiableOn_id.const_mul α
  obtain ⟨β, hβ⟩ := isOpen_ball.exists_eq_add_of_deriv_eq (convex_ball z₀ r).isPreconnected
    hg_diff hlin_diff (fun z hz ↦ by simp [hα z hz])
  refine ⟨α, β, fun z hz ↦ ?_⟩
  have hgz : g z = α * z + β := hβ hz
  have hslit : deriv f z / deriv f z₀ ∈ Complex.slitPlane :=
    mem_slitPlane_of_norm_sub_one_lt (hball z hz)
  have hne_ratio : deriv f z / deriv f z₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hgsq : g z ^ 2 = (deriv f z / deriv f z₀)⁻¹ := by
    calc
      g z ^ 2 = Complex.exp (2 * (-(1 / 2 : ℂ) * Complex.log (deriv f z / deriv f z₀))) := by
        simp only [g, sq, ← Complex.exp_add]
        ring_nf
      _ = Complex.exp (-Complex.log (deriv f z / deriv f z₀)) := by
        congr 1
        ring
      _ = (Complex.exp (Complex.log (deriv f z / deriv f z₀)))⁻¹ := Complex.exp_neg _
      _ = (deriv f z / deriv f z₀)⁻¹ := by rw [Complex.exp_log hne_ratio]
  rw [← hgz, hgsq]
  have hzU : z ∈ U := hBU hz
  have hne : deriv f z ≠ 0 := hderiv z hzU
  have hz₀U : z₀ ∈ U := hBU (mem_ball_self hr)
  have hne₀ : deriv f z₀ ≠ 0 := hderiv z₀ hz₀U
  field_simp

/-- If a holomorphic function `f` on an open connected set `U ⊆ ℂ` has nonvanishing derivative
and vanishing Schwarzian derivative on `U`, then `f` agrees on `U` with a nondegenerate Möbius
transformation `(a * z + b) / (c * z + d)` whose denominator does not vanish on `U`. -/
theorem eqOn_moebius_of_schwarzian_eq_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hderiv : ∀ z ∈ U, deriv f z ≠ 0)
    (hS : ∀ z ∈ U, TauCeti.schwarzian f z = 0) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ z ∈ U, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d) := by
  have hfan : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  obtain ⟨z₀, hz₀⟩ := hUc.nonempty
  have hdz₀ : deriv f z₀ ≠ 0 := hderiv z₀ hz₀
  have hcont : ContinuousAt (fun z ↦ ‖deriv f z / deriv f z₀ - 1‖) z₀ :=
    (((hfan z₀ hz₀).deriv.continuousAt.div_const (deriv f z₀)).sub continuousAt_const).norm
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ ‖deriv f z / deriv f z₀ - 1‖ < 1 :=
    Filter.Eventually.and (hU.mem_nhds hz₀)
      (hcont.eventually_lt continuousAt_const (by simp [hdz₀]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨α, β, hsq_ball⟩ := exists_sq_mul_deriv_eq_on_ball hfan hderiv hS hr
    (fun z hz ↦ (hball z hz).1) (fun z hz ↦ (hball z hz).2)
  have hAn_lhs : AnalyticOnNhd ℂ (fun z ↦ deriv f z * (α * z + β) ^ 2) U :=
    hfan.deriv.mul (((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).pow 2)
  have hev_eq : (fun z ↦ deriv f z * (α * z + β) ^ 2) =ᶠ[𝓝 z₀]
      fun _ ↦ deriv f z₀ := by
    filter_upwards [ball_mem_nhds z₀ hr] with z hz
    exact hsq_ball z hz
  have hsq_U : ∀ z ∈ U, deriv f z * (α * z + β) ^ 2 = deriv f z₀ :=
    hAn_lhs.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc.isPreconnected hz₀ hev_eq
  by_cases hα : α = 0
  · subst hα
    have hβ0 : β ≠ 0 := by
      intro hβ
      have hz := hsq_U z₀ hz₀
      simp [hβ] at hz
      exact hdz₀ hz.symm
    let A : ℂ := deriv f z₀ / β ^ 2
    have hA : A ≠ 0 := div_ne_zero hdz₀ (pow_ne_zero 2 hβ0)
    have hderiv_const : U.EqOn (deriv f) (deriv (fun z : ℂ ↦ A * z)) := by
      intro z hz
      have hsqz := hsq_U z hz
      simp only [zero_mul, zero_add] at hsqz
      have hdA : deriv (fun z : ℂ ↦ A * z) z = A := by simp
      rw [hdA]
      exact (eq_div_iff (pow_ne_zero 2 hβ0)).mpr hsqz
    obtain ⟨B, hB⟩ := hU.exists_eq_add_of_deriv_eq hUc.isPreconnected hf
      (differentiableOn_id.const_mul A) hderiv_const
    refine ⟨A, B, 0, 1, by simpa using hA, fun z hz ↦ ⟨by simp, ?_⟩⟩
    simpa using hB hz
  · let p : ℂ := -β / α
    let C : ℂ := deriv f z₀ / α ^ 2
    have hC : C ≠ 0 := div_ne_zero hdz₀ (pow_ne_zero 2 hα)
    have hzp : ∀ z ∈ U, z - p ≠ 0 := by
      intro z hz hzp0
      have hlin0 : α * z + β = 0 := by
        have hz_eq : z = p := sub_eq_zero.mp hzp0
        rw [hz_eq]
        simp only [p]
        field_simp
        ring
      have hsqz := hsq_U z hz
      rw [hlin0] at hsqz
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hsqz
      exact hdz₀ hsqz.symm
    let h : ℂ → ℂ := fun z ↦ f z + C / (z - p)
    have hh_diff : DifferentiableOn ℂ h U := by
      refine hf.add (DifferentiableOn.div (differentiableOn_const C)
        (differentiableOn_id.sub (differentiableOn_const p)) hzp)
    have hh_deriv : U.EqOn (deriv h) 0 := by
      intro z hz
      have hdf : HasDerivAt f (deriv f z) z :=
        (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hsub : HasDerivAt (fun w : ℂ ↦ w - p) 1 z := (hasDerivAt_id z).sub_const p
      have hdiv : HasDerivAt (fun w : ℂ ↦ C / (w - p)) (-C / (z - p) ^ 2) z := by
        have hinv := (hasDerivAt_inv (hzp z hz)).comp z hsub
        convert hinv.const_mul C using 1
        · ext w; simp [div_eq_mul_inv]
        · ring
      have hsum : deriv h z = deriv f z + -C / (z - p) ^ 2 := (hdf.add hdiv).deriv
      have hlin_eq : α * z + β = α * (z - p) := by
        simp only [p]
        field_simp
        ring
      have hsqz := hsq_U z hz
      rw [hlin_eq] at hsqz
      have hne_lin : (α * (z - p)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hα (hzp z hz))
      have hdf_eq : deriv f z = C / (z - p) ^ 2 := by
        have hC_eq : C = deriv f z * (z - p) ^ 2 := by
          simp only [C, ← hsqz]
          field_simp
        rw [hC_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hzp z hz))]
      rw [Pi.zero_apply, hsum, hdf_eq]
      ring
    obtain ⟨B, hB⟩ := hU.exists_is_const_of_deriv_eq_zero hUc.isPreconnected hh_diff hh_deriv
    refine ⟨B, -B * p - C, 1, -p, ?_, fun z hz ↦ ?_⟩
    · have : B * -p - (-B * p - C) * 1 = C := by ring
      rw [this]
      exact hC
    · have hzpz : z - p ≠ 0 := hzp z hz
      have hden : 1 * z + -p ≠ 0 := by simpa [sub_eq_add_neg] using hzpz
      refine ⟨hden, ?_⟩
      have hfz : f z = B - C / (z - p) := eq_sub_of_add_eq (hB z hz)
      rw [hfz]
      have hden' : 1 * z + -p = z - p := by ring
      rw [hden']
      field_simp
      ring

/-- On a nonempty open connected set `U ⊆ ℂ`, a holomorphic function `f` with nonvanishing
derivative has vanishing Schwarzian derivative on `U` if and only if `f` agrees on `U` with a
nondegenerate Möbius transformation whose denominator does not vanish on `U`. -/
theorem eqOn_moebius_iff_schwarzian_eq_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hderiv : ∀ z ∈ U, deriv f z ≠ 0) :
    (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ z ∈ U, c * z + d ≠ 0 ∧ f z = (a * z + b) / (c * z + d)) ↔
      ∀ z ∈ U, TauCeti.schwarzian f z = 0 := by
  constructor
  · rintro ⟨a, b, c, d, hD, hfg⟩ z hz
    have hev : f =ᶠ[𝓝 z] fun w ↦ (a * w + b) / (c * w + d) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hfg w hw).2
    rw [hev.schwarzian_eq]
    exact schwarzian_moebius_eq_zero hD (hfg z hz).1
  · exact eqOn_moebius_of_schwarzian_eq_zero hU hUc hf hderiv

/-- Concrete Schwarzian computation for `Complex.exp`: `S(exp)(z) = -1 / 2` everywhere. -/
theorem schwarzian_exp (z : ℂ) : TauCeti.schwarzian Complex.exp z = -1 / 2 := by
  have h1 : deriv Complex.exp = Complex.exp := Complex.deriv_exp
  have h2 : iteratedDeriv 2 Complex.exp z = Complex.exp z := by
    simp [iteratedDeriv_succ', h1]
  have h3 : iteratedDeriv 3 Complex.exp z = Complex.exp z := by
    simp [iteratedDeriv_succ', h1]
  rw [TauCeti.schwarzian_def, h1, h2, h3]
  have hexp : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  field_simp
  ring

/-- Concrete non-Möbius witness: `Complex.exp` does not agree with any nondegenerate Möbius
transformation on any nonempty open connected subset of `ℂ`. -/
theorem not_eqOn_moebius_exp {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) :
    ¬ ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ∀ z ∈ U, c * z + d ≠ 0 ∧ Complex.exp z = (a * z + b) / (c * z + d) := by
  rw [eqOn_moebius_iff_schwarzian_eq_zero hU hUc Complex.differentiable_exp.differentiableOn
    (fun z _ ↦ by simp [Complex.exp_ne_zero])]
  intro hS
  obtain ⟨z, hz⟩ := hUc.nonempty
  have h0 := hS z hz
  rw [schwarzian_exp z] at h0
  norm_num at h0

end Complex
