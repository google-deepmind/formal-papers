module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Colonna's Harmonic Schwarz--Pick Inequality, Cauchy Estimates, and Scaled Disk Automorphisms

This module proves Colonna's sharp harmonic Schwarz--Pick inequality on the open unit disc via the
holomorphic strip Schwarz--Pick inequality (obtained from `TauCeti`'s infinitesimal Schwarz--Pick
lemma composed with the strip-to-disc Cayley--exponential conformal map), derives concentric
subdisc Cauchy second-derivative estimates for holomorphic components of bounded planar harmonic
mappings, and develops the scaled disc automorphism `φ_{r, z₀}(ζ) = r (z₀ + r ζ) / (r + \bar z₀ ζ)`
mapping the unit disc conformally onto `Metric.ball (0 : ℂ) r`.

## Main declarations

- `Complex.one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le`,
  `Complex.norm_deriv_le_four_mul_div_pi_of_abs_re_le`: sharp Schwarz--Pick derivative bounds for
  holomorphic maps from the open unit disc into a vertical strip `|Re Φ| ≤ C`.
- `Complex.one_sub_norm_sq_mul_norm_deriv_add_le_four_mul_div_pi`,
  `Complex.norm_deriv_add_norm_deriv_le_four_mul_div_pi`,
  `Complex.one_sub_norm_sq_mul_norm_wirtinger_add_le_four_mul_div_pi`,
  `Complex.norm_planarWirtingerDeriv_add_norm_bar_le_four_mul_div_pi`: Colonna's sharp harmonic
  Schwarz--Pick inequality on `Metric.ball (0 : ℂ) 1`, both in canonical `h + conj g` form and in
  intrinsic `InnerProductSpace.HarmonicOnNhd` / Wirtinger form.
- `Complex.norm_deriv_deriv_le_of_norm_deriv_le_closedBall`,
  `Complex.norm_deriv_deriv_le_four_mul_of_norm_deriv_le_half`,
  `Complex.norm_deriv_add_norm_deriv_le_sixteen_mul_div_three_pi`,
  `Complex.norm_deriv_deriv_add_le_one_hundred_twenty_eight_mul_div_three_pi`: concentric subdisc
  Cauchy second-derivative estimates and their quantitative `1 / 2` and `1 / 4` specializations.
- `Complex.scaledDiskAut`, `Complex.scaledDiskAut_def`, `Complex.scaledDiskAut_apply`,
  `Complex.scaledDiskAut_zero`, `Complex.add_conj_mul_ne_zero_of_mem_closedBall`,
  `Complex.scaledDiskAut_mem_ball`, `Complex.mapsTo_scaledDiskAut_ball`,
  `Complex.bijOn_scaledDiskAut_ball`, `Complex.hasDerivAt_scaledDiskAut`,
  `Complex.analyticOnNhd_scaledDiskAut_ball`, `Complex.deriv_scaledDiskAut`,
  `Complex.norm_deriv_scaledDiskAut`, `Complex.norm_deriv_scaledDiskAut_zero`,
  `Complex.one_sub_norm_sq_mul_norm_deriv_scaledDiskAut`: scaled disc automorphisms of
  `Metric.ball (0 : ℂ) r` with bijectivity, analyticity, and Poincaré distortion identities.

## References

* Vasudevarao Allu, Rohit Kumar, *Bloch and Landau Type Theorems for Harmonic Mappings with
  Inhomogeneous Analytic Dilatation*, arXiv:2608.07171 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Metric Set
open scoped ComplexConjugate Topology

section StripSchwarzPick

private lemma norm_sq_add_one_sub_norm_sq_sub_one (u : ℂ) :
    ‖u + 1‖ ^ 2 - ‖u - 1‖ ^ 2 = 4 * u.re := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
  ring

private lemma one_sub_norm_sq_mul_norm_deriv_le_strict {Φ : ℂ → ℂ} {C' : ℝ} {z : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1)) (hC' : 0 < C')
    (hre : ∀ w ∈ ball (0 : ℂ) 1, |(Φ w).re| < C') (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv Φ z‖ ≤ 4 * C' / Real.pi := by
  set α : ℝ := Real.pi / (2 * C')
  have hα : 0 < α := div_pos Real.pi_pos (by positivity)
  let E : ℂ → ℂ := fun w ↦ exp (I * (α : ℂ) * Φ w)
  let Ψ : ℂ → ℂ := fun w ↦ (E w - 1) / (E w + 1)
  have hE_re_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (E w).re := by
    intro w hw
    have him : (I * (α : ℂ) * Φ w).im = α * (Φ w).re := by
      simp [mul_re, mul_im]
    have hcos_arg : |α * (Φ w).re| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα]
      calc
        α * |(Φ w).re| < α * C' := mul_lt_mul_of_pos_left (hre w hw) hα
        _ = Real.pi / 2 := by dsimp [α]; field_simp [hC'.ne']
    have hcos : 0 < Real.cos (α * (Φ w).re) :=
      Real.cos_pos_of_mem_Ioo (abs_lt.mp hcos_arg)
    dsimp [E]
    rw [exp_re, him]
    exact mul_pos (Real.exp_pos _) hcos
  have hE_add_ne : ∀ w ∈ ball (0 : ℂ) 1, E w + 1 ≠ 0 := by
    intro w hw hzero
    have hre0 : (E w + 1).re = 0 := by rw [hzero, zero_re]
    have hpos : 0 < (E w).re := hE_re_pos w hw
    simp only [add_re, one_re] at hre0
    linarith
  have hΨ_maps : MapsTo Ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    have hpos_den : 0 < ‖E w + 1‖ := norm_pos_iff.mpr (hE_add_ne w hw)
    have hsq : ‖E w - 1‖ ^ 2 < ‖E w + 1‖ ^ 2 := by
      linarith [norm_sq_add_one_sub_norm_sq_sub_one (E w), hE_re_pos w hw]
    have hlt : ‖E w - 1‖ < ‖E w + 1‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [mem_ball_zero_iff]
    dsimp [Ψ]
    rw [norm_div, div_lt_one hpos_den]
    exact hlt
  have hΨ_hasDeriv : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt Ψ (2 * I * (α : ℂ) * deriv Φ w * E w / (E w + 1) ^ 2) w := by
    intro w hw
    have hΦw : HasDerivAt Φ (deriv Φ w) w :=
      (hΦ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have harg : HasDerivAt (fun u ↦ I * (α : ℂ) * Φ u) (I * (α : ℂ) * deriv Φ w) w := by
      simpa only [mul_assoc] using hΦw.const_mul (I * (α : ℂ))
    have hEw : HasDerivAt E (E w * (I * (α : ℂ) * deriv Φ w)) w := harg.cexp
    have hdiv := (hEw.sub_const 1).div (hEw.add_const 1) (hE_add_ne w hw)
    convert hdiv using 1
    ring
  have hΨ_diff : DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) :=
    fun w hw ↦ (hΨ_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hsp : ‖deriv Ψ z‖ / (1 - ‖Ψ z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) :=
    TauCeti.norm_deriv_div_one_sub_norm_sq_le hΨ_diff hΨ_maps hz
  have hden_ne : ‖E z + 1‖ ≠ 0 := norm_ne_zero_iff.mpr (hE_add_ne z hz)
  have hden_pos : 0 < ‖E z + 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hE_add_ne z hz))
  have hre_pos : 0 < (E z).re := hE_re_pos z hz
  have h1_sub : 1 - ‖Ψ z‖ ^ 2 = 4 * (E z).re / ‖E z + 1‖ ^ 2 := by
    dsimp [Ψ]
    rw [norm_div, div_pow, one_sub_div hden_pos.ne', norm_sq_add_one_sub_norm_sq_sub_one]
  have hderiv_norm :
      ‖deriv Ψ z‖ = 2 * α * ‖deriv Φ z‖ * ‖E z‖ / ‖E z + 1‖ ^ 2 := by
    rw [(hΨ_hasDeriv z hz).deriv, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hα.le]
  have hquot_ge : α * ‖deriv Φ z‖ / 2 ≤ ‖deriv Ψ z‖ / (1 - ‖Ψ z‖ ^ 2) := by
    rw [hderiv_norm, h1_sub]
    have hsimp :
        (2 * α * ‖deriv Φ z‖ * ‖E z‖ / ‖E z + 1‖ ^ 2) / (4 * (E z).re / ‖E z + 1‖ ^ 2) =
          α * ‖deriv Φ z‖ * ‖E z‖ / (2 * (E z).re) := by
      field_simp [hden_ne, hre_pos.ne']
      ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul_le : α * ‖deriv Φ z‖ * (E z).re ≤ α * ‖deriv Φ z‖ * ‖E z‖ :=
      mul_le_mul_of_nonneg_left (re_le_norm (E z)) (mul_nonneg hα.le (norm_nonneg _))
    linarith
  have hcomb : α * ‖deriv Φ z‖ / 2 ≤ 1 / (1 - ‖z‖ ^ 2) := hquot_ge.trans hsp
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  rw [div_le_div_iff₀ (by positivity) hz_pos, one_mul] at hcomb
  have hstep : (1 - ‖z‖ ^ 2) * ‖deriv Φ z‖ ≤ 2 / α := by
    rw [le_div_iff₀ hα]
    linarith
  have h2α : 2 / α = 4 * C' / Real.pi := by
    dsimp [α]
    field_simp [Real.pi_pos.ne', hC'.ne']
    ring
  exact hstep.trans_eq h2α

/-- **Holomorphic strip Schwarz--Pick inequality (multiplicative form)**: if `Φ : ℂ → ℂ` is
holomorphic on the open unit disc `Metric.ball 0 1` and satisfies `|(Φ w).re| ≤ C` on
`Metric.ball 0 1`, then `(1 - ‖z‖ ^ 2) * ‖deriv Φ z‖ ≤ 4 * C / Real.pi` at every
`z ∈ Metric.ball 0 1`. -/
theorem one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le
    {Φ : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, |(Φ w).re| ≤ C)
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv Φ z‖ ≤ 4 * C / Real.pi := by
  have hC_nonneg : 0 ≤ C := (abs_nonneg (Φ 0).re).trans (hre 0 (mem_ball_self zero_lt_one))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε * Real.pi / 4
  have hδ : 0 < δ := by positivity
  have hC' : 0 < C + δ := by linarith
  have hstrict : ∀ w ∈ ball (0 : ℂ) 1, |(Φ w).re| < C + δ :=
    fun w hw ↦ lt_of_le_of_lt (hre w hw) (lt_add_of_pos_right C hδ)
  calc
    (1 - ‖z‖ ^ 2) * ‖deriv Φ z‖ ≤ 4 * (C + δ) / Real.pi :=
      one_sub_norm_sq_mul_norm_deriv_le_strict hΦ hC' hstrict hz
    _ = 4 * C / Real.pi + ε := by
      dsimp [δ]
      field_simp [Real.pi_pos.ne']

/-- **Holomorphic strip Schwarz--Pick inequality (divided form)**: if `Φ : ℂ → ℂ` is holomorphic
on `Metric.ball 0 1` with `|(Φ w).re| ≤ C` throughout `Metric.ball 0 1`, then
`‖deriv Φ z‖ ≤ 4 * C / (Real.pi * (1 - ‖z‖ ^ 2))` for every `z ∈ Metric.ball 0 1`. -/
theorem norm_deriv_le_four_mul_div_pi_of_abs_re_le
    {Φ : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, |(Φ w).re| ≤ C)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv Φ z‖ ≤ 4 * C / (Real.pi * (1 - ‖z‖ ^ 2)) := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hmul := one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le hΦ hre hz
  rw [← div_div, le_div_iff₀ hz_pos, mul_comm]
  exact hmul

end StripSchwarzPick

section ColonnaHarmonicSchwarzPick

private lemma exists_unit_norm_mul_add_conj_mul (a b : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u * a + conj u * b‖ = ‖a‖ + ‖b‖ := by
  set θ : ℝ := (b.arg - a.arg) / 2
  set φ : ℝ := (a.arg + b.arg) / 2
  refine ⟨exp ((θ : ℂ) * I), norm_exp_ofReal_mul_I θ, ?_⟩
  have hconj : conj (exp ((θ : ℂ) * I)) = exp (((-θ : ℝ) : ℂ) * I) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg]
    ring_nf
  have ha : exp ((θ : ℂ) * I) * a = (‖a‖ : ℂ) * exp ((φ : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I a]
    have hsum : (θ : ℂ) * I + (a.arg : ℂ) * I = (φ : ℂ) * I := by
      have hreal : θ + a.arg = φ := by dsimp [θ, φ]; ring
      rw [← add_mul, ← ofReal_add, hreal]
    calc
      exp ((θ : ℂ) * I) * ((‖a‖ : ℂ) * exp ((a.arg : ℂ) * I))
          = (‖a‖ : ℂ) * (exp ((θ : ℂ) * I) * exp ((a.arg : ℂ) * I)) := by ring
      _ = (‖a‖ : ℂ) * exp ((θ : ℂ) * I + (a.arg : ℂ) * I) := by rw [← exp_add]
      _ = (‖a‖ : ℂ) * exp ((φ : ℂ) * I) := by rw [hsum]
  have hb : conj (exp ((θ : ℂ) * I)) * b = (‖b‖ : ℂ) * exp ((φ : ℂ) * I) := by
    rw [hconj]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I b]
    have hsum : ((-θ : ℝ) : ℂ) * I + (b.arg : ℂ) * I = (φ : ℂ) * I := by
      have hreal : -θ + b.arg = φ := by dsimp [θ, φ]; ring
      rw [← add_mul, ← ofReal_add, hreal]
    calc
      exp (((-θ : ℝ) : ℂ) * I) * ((‖b‖ : ℂ) * exp ((b.arg : ℂ) * I))
          = (‖b‖ : ℂ) * (exp (((-θ : ℝ) : ℂ) * I) * exp ((b.arg : ℂ) * I)) := by ring
      _ = (‖b‖ : ℂ) * exp (((-θ : ℝ) : ℂ) * I + (b.arg : ℂ) * I) := by rw [← exp_add]
      _ = (‖b‖ : ℂ) * exp ((φ : ℂ) * I) := by rw [hsum]
  rw [ha, hb, ← add_mul, ← ofReal_add, norm_mul, norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]

/-- **Colonna's harmonic Schwarz--Pick inequality (decomposed multiplicative form)**: if `h` and
`g` are holomorphic on `Metric.ball 0 1` and `‖h w + conj (g w)‖ ≤ C` for all
`w ∈ Metric.ball 0 1`, then `(1 - ‖z‖ ^ 2) * (‖deriv h z‖ + ‖deriv g z‖) ≤ 4 * C / Real.pi` at
every `z ∈ Metric.ball 0 1`. -/
theorem one_sub_norm_sq_mul_norm_deriv_add_le_four_mul_div_pi
    {h g : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w + conj (g w)‖ ≤ C)
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * (‖deriv h z‖ + ‖deriv g z‖) ≤ 4 * C / Real.pi := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_norm_mul_add_conj_mul (deriv h z) (deriv g z)
  let Φ : ℂ → ℂ := fun w ↦ u * h w + conj u * g w
  have hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) :=
    (hh.const_mul u).add (hg.const_mul (conj u))
  have hre : ∀ w ∈ ball (0 : ℂ) 1, |(Φ w).re| ≤ C := by
    intro w hw
    have hre_eq : (Φ w).re = (u * (h w + conj (g w))).re := by
      dsimp [Φ]
      rw [mul_add, add_re]
      congr 1
      have hconj_eq : conj (conj u * g w) = u * conj (g w) := by
        rw [map_mul, conj_conj]
      rw [← conj_re, hconj_eq]
    rw [hre_eq]
    calc
      |(u * (h w + conj (g w))).re| ≤ ‖u * (h w + conj (g w))‖ := abs_re_le_norm _
      _ = ‖u‖ * ‖h w + conj (g w)‖ := norm_mul _ _
      _ = ‖h w + conj (g w)‖ := by rw [hu_norm, one_mul]
      _ ≤ C := hbound w hw
  have hderiv : deriv Φ z = u * deriv h z + conj u * deriv g z := by
    have hhz : HasDerivAt h (deriv h z) z :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact ((hhz.const_mul u).add (hgz.const_mul (conj u))).deriv
  have hsp := one_sub_norm_sq_mul_norm_deriv_le_four_mul_div_pi_of_abs_re_le hΦ hre hz
  rwa [hderiv, hu_eq] at hsp

/-- **Colonna's harmonic Schwarz--Pick inequality (decomposed divided form)**: if `h` and `g` are
holomorphic on `Metric.ball 0 1` and `‖h w + conj (g w)‖ ≤ C` on `Metric.ball 0 1`, then
`‖deriv h z‖ + ‖deriv g z‖ ≤ 4 * C / Real.pi * (1 / (1 - ‖z‖ ^ 2))` for every
`z ∈ Metric.ball 0 1`. -/
theorem norm_deriv_add_norm_deriv_le_four_mul_div_pi
    {h g : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w + conj (g w)‖ ≤ C)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ + ‖deriv g z‖ ≤ 4 * C / Real.pi * (1 / (1 - ‖z‖ ^ 2)) := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hmul := one_sub_norm_sq_mul_norm_deriv_add_le_four_mul_div_pi hh hg hbound hz
  rw [mul_one_div, le_div_iff₀ hz_pos, mul_comm]
  exact hmul

private lemma harmonicOnNhd_ball_exists_holomorphic_add_conj {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1)) :
    ∃ h g : ℂ → ℂ, DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, f w = h w + conj (g w) := by
  obtain ⟨U, hU_an, hU_re⟩ := (hf.comp_CLM reCLM).exists_analyticOnNhd_ball_re_eq
  obtain ⟨V, hV_an, hV_re⟩ := (hf.comp_CLM imCLM).exists_analyticOnNhd_ball_re_eq
  refine ⟨fun w ↦ (U w + I * V w) / 2, fun w ↦ (U w - I * V w) / 2, ?_, ?_, ?_⟩
  · exact (hU_an.differentiableOn.add (hV_an.differentiableOn.const_mul I)).div_const 2
  · exact (hU_an.differentiableOn.sub (hV_an.differentiableOn.const_mul I)).div_const 2
  · intro w hw
    have hre : (U w).re = (f w).re := hU_re hw
    have him : (V w).re = (f w).im := hV_re hw
    apply Complex.ext
    · simp only [add_re, div_ofNat_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
        conj_re, sub_re]
      linarith
    · simp only [add_im, div_ofNat_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add,
        conj_im, sub_im]
      linarith

/-- **Colonna's harmonic Schwarz--Pick inequality (intrinsic Wirtinger multiplicative form)**:
if `f : ℂ → ℂ` is harmonic on `Metric.ball 0 1` and satisfies `‖f w‖ ≤ C` on `Metric.ball 0 1`,
then `(1 - ‖z‖ ^ 2) * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ≤
4 * C / Real.pi` for every `z ∈ Metric.ball 0 1`. -/
theorem one_sub_norm_sq_mul_norm_wirtinger_add_le_four_mul_div_pi
    {f : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ C)
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) ≤
      4 * C / Real.pi := by
  obtain ⟨h, g, hh, hg, hfg⟩ := harmonicOnNhd_ball_exists_holomorphic_add_conj hf
  have h_ev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
  have hhz : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hz)
  have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have hconj_at : DifferentiableAt ℝ (conj : ℂ → ℂ) (g z) := conjCLE.differentiableAt
  have hconj_g : DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
    hconj_at.comp z (hgz.restrictScalars ℝ)
  have hdz : planarWirtingerDeriv f z = deriv h z := by
    rw [h_ev.planarWirtingerDeriv,
      planarWirtingerDeriv_add (hhz.restrictScalars ℝ) hconj_g,
      planarWirtingerDeriv_of_differentiableAt hhz]
    have hbar : planarWirtingerDeriv (fun w ↦ conj (g w)) z = 0 := by
      change planarWirtingerDeriv (conj ∘ g) z = 0
      rw [planarWirtingerDeriv_comp hconj_at (hgz.restrictScalars ℝ),
        planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
        planarWirtingerDerivBar_of_differentiableAt hgz]
      simp
    rw [hbar, add_zero]
  have hdzb : planarWirtingerDerivBar f z = conj (deriv g z) := by
    rw [h_ev.planarWirtingerDerivBar,
      planarWirtingerDerivBar_add (hhz.restrictScalars ℝ) hconj_g,
      planarWirtingerDerivBar_of_differentiableAt hhz]
    have hbar : planarWirtingerDerivBar (fun w ↦ conj (g w)) z = conj (deriv g z) := by
      change planarWirtingerDerivBar (conj ∘ g) z = conj (deriv g z)
      rw [planarWirtingerDerivBar_comp hconj_at (hgz.restrictScalars ℝ),
        planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj,
        planarWirtingerDeriv_of_differentiableAt hgz]
      simp
    rw [hbar, zero_add]
  rw [hdz, hdzb, norm_conj]
  exact one_sub_norm_sq_mul_norm_deriv_add_le_four_mul_div_pi hh hg
    (fun w hw ↦ by rw [← hfg w hw]; exact hbound w hw) hz

/-- **Colonna's harmonic Schwarz--Pick inequality (intrinsic Wirtinger divided form)**:
if `f : ℂ → ℂ` is harmonic on `Metric.ball 0 1` and satisfies `‖f w‖ ≤ C` on `Metric.ball 0 1`,
then `‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ ≤
4 * C / Real.pi * (1 / (1 - ‖z‖ ^ 2))` for every `z ∈ Metric.ball 0 1`. -/
theorem norm_planarWirtingerDeriv_add_norm_bar_le_four_mul_div_pi
    {f : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ C)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ ≤
      4 * C / Real.pi * (1 / (1 - ‖z‖ ^ 2)) := by
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hmul := one_sub_norm_sq_mul_norm_wirtinger_add_le_four_mul_div_pi hf hbound hz
  rw [mul_one_div, le_div_iff₀ hz_pos, mul_comm]
  exact hmul

end ColonnaHarmonicSchwarzPick

section CauchySubdiscEstimates

/-- **Concentric subdisc Cauchy second-derivative estimate**: if `h : ℂ → ℂ` is holomorphic on
`Metric.ball 0 R`, `r₀ < r₁ < R`, and `‖deriv h w‖ ≤ M` on `Metric.closedBall 0 r₁`, then
`‖deriv (deriv h) z‖ ≤ M / (r₁ - r₀)` for every `z ∈ Metric.closedBall 0 r₀`. -/
theorem norm_deriv_deriv_le_of_norm_deriv_le_closedBall
    {h : ℂ → ℂ} {R r₀ r₁ M : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R))
    (hr₀₁ : r₀ < r₁) (hr₁R : r₁ < R)
    (hM : ∀ w ∈ closedBall (0 : ℂ) r₁, ‖deriv h w‖ ≤ M)
    (hz : z ∈ closedBall (0 : ℂ) r₀) :
    ‖deriv (deriv h) z‖ ≤ M / (r₁ - r₀) := by
  have hρ : 0 < r₁ - r₀ := sub_pos.mpr hr₀₁
  have hsub_cb : closedBall z (r₁ - r₀) ⊆ closedBall (0 : ℂ) r₁ := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have hwz : ‖w - z‖ ≤ r₁ - r₀ := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    have hz0 : ‖z‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz
    calc
      ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ (r₁ - r₀) + r₀ := add_le_add hwz hz0
      _ = r₁ := by ring
  have hsub_ball : closedBall z (r₁ - r₀) ⊆ ball (0 : ℂ) R :=
    hsub_cb.trans (closedBall_subset_ball hr₁R)
  have hderiv_diff : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) R) :=
    (hh.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hdiffCont : DiffContOnCl ℂ (deriv h) (ball z (r₁ - r₀)) :=
    ⟨hderiv_diff.mono (ball_subset_closedBall.trans hsub_ball),
      hderiv_diff.continuousOn.mono (closure_ball_subset_closedBall.trans hsub_ball)⟩
  exact norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiffCont fun w hw ↦
    hM w (hsub_cb (sphere_subset_closedBall hw))

/-- **Quarter-disc Cauchy second-derivative estimate**: if `h : ℂ → ℂ` is holomorphic on
`Metric.ball 0 1` and `‖deriv h w‖ ≤ M` on `Metric.closedBall 0 (1 / 2)`, then
`‖deriv (deriv h) z‖ ≤ 4 * M` for every `z ∈ Metric.closedBall 0 (1 / 4)`. -/
theorem norm_deriv_deriv_le_four_mul_of_norm_deriv_le_half
    {h : ℂ → ℂ} {M : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hM : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv h w‖ ≤ M)
    (hz : z ∈ closedBall (0 : ℂ) (1 / 4)) :
    ‖deriv (deriv h) z‖ ≤ 4 * M := by
  have h := norm_deriv_deriv_le_of_norm_deriv_le_closedBall hh (r₀ := 1 / 4) (r₁ := 1 / 2)
    (by norm_num) (by norm_num) hM hz
  have hval : M / ((1 : ℝ) / 2 - 1 / 4) = 4 * M := by ring
  exact h.trans_eq hval

/-- **Half-disc Colonna first-derivative bound**: if `h` and `g` are holomorphic on
`Metric.ball 0 1` with `‖h w + conj (g w)‖ ≤ C` on `Metric.ball 0 1`, then
`‖deriv h z‖ + ‖deriv g z‖ ≤ 16 * C / (3 * Real.pi)` for every `z ∈ Metric.closedBall 0 (1 / 2)`. -/
theorem norm_deriv_add_norm_deriv_le_sixteen_mul_div_three_pi
    {h g : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w + conj (g w)‖ ≤ C)
    (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) :
    ‖deriv h z‖ + ‖deriv g z‖ ≤ 16 * C / (3 * Real.pi) := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) hz
  have hnorm : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
  have hdef : (3 : ℝ) / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hcol := one_sub_norm_sq_mul_norm_deriv_add_le_four_mul_div_pi hh hg hbound hz_ball
  have hsum_nonneg : 0 ≤ ‖deriv h z‖ + ‖deriv g z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h34 : (3 : ℝ) / 4 * (‖deriv h z‖ + ‖deriv g z‖) ≤ 4 * C / Real.pi :=
    (mul_le_mul_of_nonneg_right hdef hsum_nonneg).trans hcol
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  have h34' : (3 : ℝ) / 4 * (‖deriv h z‖ + ‖deriv g z‖) * Real.pi ≤ 4 * C := by
    have := mul_le_mul_of_nonneg_right h34 hpi.le
    rwa [div_mul_cancel₀ _ hpi.ne'] at this
  linarith

/-- **Quarter-disc Colonna second-derivative bound**: if `h` and `g` are holomorphic on
`Metric.ball 0 1` with `‖h w + conj (g w)‖ ≤ C` on `Metric.ball 0 1`, then
`‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖ ≤ 128 * C / (3 * Real.pi)` for every
`z ∈ Metric.closedBall 0 (1 / 4)`. -/
theorem norm_deriv_deriv_add_le_one_hundred_twenty_eight_mul_div_three_pi
    {h g : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖h w + conj (g w)‖ ≤ C)
    (hz : z ∈ closedBall (0 : ℂ) (1 / 4)) :
    ‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖ ≤ 128 * C / (3 * Real.pi) := by
  have h1 : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv h w‖ ≤ 16 * C / (3 * Real.pi) :=
    fun w hw ↦ (le_add_of_nonneg_right (norm_nonneg (deriv g w))).trans
      (norm_deriv_add_norm_deriv_le_sixteen_mul_div_three_pi hh hg hbound hw)
  have h2 : ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ‖deriv g w‖ ≤ 16 * C / (3 * Real.pi) :=
    fun w hw ↦ (le_add_of_nonneg_left (norm_nonneg (deriv h w))).trans
      (norm_deriv_add_norm_deriv_le_sixteen_mul_div_three_pi hh hg hbound hw)
  have hdh := norm_deriv_deriv_le_four_mul_of_norm_deriv_le_half hh h1 hz
  have hdg := norm_deriv_deriv_le_four_mul_of_norm_deriv_le_half hg h2 hz
  calc
    ‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖
        ≤ 4 * (16 * C / (3 * Real.pi)) + 4 * (16 * C / (3 * Real.pi)) := add_le_add hdh hdg
    _ = 128 * C / (3 * Real.pi) := by ring

end CauchySubdiscEstimates

section ScaledDiskAutomorphisms

/-- The scaled disc automorphism `φ_{r, z₀}(ζ) = r * (z₀ + r * ζ) / (r + conj z₀ * ζ)` mapping
the open unit disc onto `Metric.ball (0 : ℂ) r` and sending `0` to `z₀`. -/
noncomputable def scaledDiskAut (r : ℝ) (z₀ ζ : ℂ) : ℂ :=
  (r : ℂ) * (z₀ + (r : ℂ) * ζ) / ((r : ℂ) + conj z₀ * ζ)

/-- Function-level unfolding of `Complex.scaledDiskAut`. -/
lemma scaledDiskAut_def (r : ℝ) (z₀ : ℂ) :
    scaledDiskAut r z₀ = fun ζ ↦ (r : ℂ) * (z₀ + (r : ℂ) * ζ) / ((r : ℂ) + conj z₀ * ζ) :=
  by rfl

/-- Pointwise evaluation of `Complex.scaledDiskAut`. -/
@[simp, grind =]
lemma scaledDiskAut_apply (r : ℝ) (z₀ ζ : ℂ) :
    scaledDiskAut r z₀ ζ = (r : ℂ) * (z₀ + (r : ℂ) * ζ) / ((r : ℂ) + conj z₀ * ζ) :=
  by rfl

/-- For `r ≠ 0`, `scaledDiskAut r z₀` sends the origin `0` to `z₀`. -/
theorem scaledDiskAut_zero {r : ℝ} (hr : r ≠ 0) (z₀ : ℂ) :
    scaledDiskAut r z₀ 0 = z₀ := by
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  rw [scaledDiskAut_apply]
  field_simp [hrc]
  ring

private lemma norm_sq_add_conj_mul_sub_norm_sq_add_mul (r : ℝ) (z₀ ζ : ℂ) :
    ‖(r : ℂ) + conj z₀ * ζ‖ ^ 2 - ‖z₀ + (r : ℂ) * ζ‖ ^ 2 =
      (r ^ 2 - ‖z₀‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
    ofReal_re, ofReal_im]
  ring

private lemma norm_sq_sq_sub_conj_mul_sub_norm_sq_mul_sub (r : ℝ) (z₀ w : ℂ) :
    ‖(r : ℂ) ^ 2 - conj z₀ * w‖ ^ 2 - ‖(r : ℂ) * (w - z₀)‖ ^ 2 =
      (r ^ 2 - ‖z₀‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2) := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, pow_two, conj_re, conj_im, ofReal_re,
    ofReal_im]
  ring

/-- For `z₀ ∈ Metric.ball 0 r` and `ζ ∈ Metric.closedBall 0 1`, the denominator
`r + conj z₀ * ζ` of `scaledDiskAut r z₀ ζ` is nonzero. -/
theorem add_conj_mul_ne_zero_of_mem_closedBall {r : ℝ} {z₀ ζ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    (r : ℂ) + conj z₀ * ζ ≠ 0 := by
  intro hzero
  have hz₀_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hz₀_lt
  have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have heq : (r : ℂ) = -(conj z₀ * ζ) := eq_neg_of_add_eq_zero_left hzero
  have hnorm : r = ‖z₀‖ * ‖ζ‖ := by
    have := congrArg norm heq
    simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_neg, norm_mul, norm_conj]
      using this
  have hle : ‖z₀‖ * ‖ζ‖ ≤ ‖z₀‖ := mul_le_of_le_one_right (norm_nonneg z₀) hζ_le
  linarith

/-- For `z₀ ∈ Metric.ball 0 r` and `ζ ∈ Metric.ball 0 1`, `scaledDiskAut r z₀ ζ` lies in
`Metric.ball 0 r`. -/
theorem scaledDiskAut_mem_ball {r : ℝ} {z₀ ζ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    scaledDiskAut r z₀ ζ ∈ ball (0 : ℂ) r := by
  have hz₀_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hz₀_lt
  have hden_pos : 0 < ‖(r : ℂ) + conj z₀ * ζ‖ :=
    norm_pos_iff.mpr (add_conj_mul_ne_zero_of_mem_closedBall hz₀ (ball_subset_closedBall hζ))
  have hdiff_pos : 0 < (r ^ 2 - ‖z₀‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg z₀]) (by nlinarith [norm_nonneg ζ])
  have hlt_sq : ‖z₀ + (r : ℂ) * ζ‖ ^ 2 < ‖(r : ℂ) + conj z₀ * ζ‖ ^ 2 := by
    linarith [norm_sq_add_conj_mul_sub_norm_sq_add_mul r z₀ ζ]
  have hlt : ‖z₀ + (r : ℂ) * ζ‖ < ‖(r : ℂ) + conj z₀ * ζ‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
  rw [mem_ball_zero_iff, scaledDiskAut_apply, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr_pos.le, div_lt_iff₀ hden_pos]
  exact mul_lt_mul_of_pos_left hlt hr_pos

/-- For `z₀ ∈ Metric.ball 0 r`, `scaledDiskAut r z₀` maps `Metric.ball 0 1` into
`Metric.ball 0 r`. -/
theorem mapsTo_scaledDiskAut_ball {r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) r) :
    MapsTo (scaledDiskAut r z₀) (ball (0 : ℂ) 1) (ball (0 : ℂ) r) :=
  fun _ hζ ↦ scaledDiskAut_mem_ball hz₀ hζ

/-- For `z₀ ∈ Metric.ball 0 r`, `scaledDiskAut r z₀` is a bijection from `Metric.ball 0 1` onto
`Metric.ball 0 r`. -/
theorem bijOn_scaledDiskAut_ball {r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) r) :
    BijOn (scaledDiskAut r z₀) (ball (0 : ℂ) 1) (ball (0 : ℂ) r) := by
  have hz₀_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hz₀_lt
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  let invMap : ℂ → ℂ := fun w ↦ (r : ℂ) * (w - z₀) / ((r : ℂ) ^ 2 - conj z₀ * w)
  have hinv_den : ∀ w ∈ ball (0 : ℂ) r, (r : ℂ) ^ 2 - conj z₀ * w ≠ 0 := by
    intro w hw hzero
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have heq : (r : ℂ) ^ 2 = conj z₀ * w := sub_eq_zero.mp hzero
    have hnorm : r ^ 2 = ‖z₀‖ * ‖w‖ := by
      have := congrArg norm heq
      simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_mul, norm_conj]
        using this
    have hprod : ‖z₀‖ * ‖w‖ < r * r :=
      mul_lt_mul'' hz₀_lt hw_lt (norm_nonneg z₀) (norm_nonneg w)
    nlinarith
  have hinv_maps : MapsTo invMap (ball (0 : ℂ) r) (ball (0 : ℂ) 1) := by
    intro w hw
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have hden_pos : 0 < ‖(r : ℂ) ^ 2 - conj z₀ * w‖ := norm_pos_iff.mpr (hinv_den w hw)
    have hdiff_pos : 0 < (r ^ 2 - ‖z₀‖ ^ 2) * (r ^ 2 - ‖w‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg z₀]) (by nlinarith [norm_nonneg w])
    have hlt_sq : ‖(r : ℂ) * (w - z₀)‖ ^ 2 < ‖(r : ℂ) ^ 2 - conj z₀ * w‖ ^ 2 := by
      linarith [norm_sq_sq_sub_conj_mul_sub_norm_sq_mul_sub r z₀ w]
    have hlt : ‖(r : ℂ) * (w - z₀)‖ < ‖(r : ℂ) ^ 2 - conj z₀ * w‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt_sq
    rw [mem_ball_zero_iff]
    dsimp [invMap]
    rw [norm_div, div_lt_one hden_pos]
    exact hlt
  have hnorm_ne : (r : ℂ) ^ 2 - conj z₀ * z₀ ≠ 0 := hinv_den z₀ hz₀
  have hleft : LeftInvOn invMap (scaledDiskAut r z₀) (ball (0 : ℂ) 1) := by
    intro ζ hζ
    have hden1 : (r : ℂ) + conj z₀ * ζ ≠ 0 :=
      add_conj_mul_ne_zero_of_mem_closedBall hz₀ (ball_subset_closedBall hζ)
    have hnum_eq :
        (r : ℂ) * ((r : ℂ) * (z₀ + (r : ℂ) * ζ) / ((r : ℂ) + conj z₀ * ζ) - z₀) =
          (r : ℂ) * ((r : ℂ) ^ 2 - conj z₀ * z₀) * ζ / ((r : ℂ) + conj z₀ * ζ) := by
      rw [eq_div_iff hden1, mul_assoc, sub_mul, div_mul_cancel₀ _ hden1]
      ring
    have hden2_eq :
        (r : ℂ) ^ 2 - conj z₀ * ((r : ℂ) * (z₀ + (r : ℂ) * ζ) / ((r : ℂ) + conj z₀ * ζ)) =
          (r : ℂ) * ((r : ℂ) ^ 2 - conj z₀ * z₀) / ((r : ℂ) + conj z₀ * ζ) := by
      rw [eq_div_iff hden1, sub_mul, mul_assoc, div_mul_cancel₀ _ hden1]
      ring
    dsimp [invMap]
    rw [scaledDiskAut_apply, hnum_eq, hden2_eq, div_div_div_cancel_right₀ hden1,
      mul_div_cancel_left₀ ζ (mul_ne_zero hrc hnorm_ne)]
  have hright : RightInvOn invMap (scaledDiskAut r z₀) (ball (0 : ℂ) r) := by
    intro w hw
    have hden1 : (r : ℂ) ^ 2 - conj z₀ * w ≠ 0 := hinv_den w hw
    have hnum_eq :
        (r : ℂ) * (z₀ + (r : ℂ) * ((r : ℂ) * (w - z₀) / ((r : ℂ) ^ 2 - conj z₀ * w))) =
          (r : ℂ) * ((r : ℂ) ^ 2 - conj z₀ * z₀) * w / ((r : ℂ) ^ 2 - conj z₀ * w) := by
      rw [eq_div_iff hden1, mul_assoc, add_mul, mul_assoc, div_mul_cancel₀ _ hden1]
      ring
    have hden2_eq :
        (r : ℂ) + conj z₀ * ((r : ℂ) * (w - z₀) / ((r : ℂ) ^ 2 - conj z₀ * w)) =
          (r : ℂ) * ((r : ℂ) ^ 2 - conj z₀ * z₀) / ((r : ℂ) ^ 2 - conj z₀ * w) := by
      rw [eq_div_iff hden1, add_mul, mul_assoc, div_mul_cancel₀ _ hden1]
      ring
    rw [scaledDiskAut_apply]
    dsimp [invMap]
    rw [hnum_eq, hden2_eq, div_div_div_cancel_right₀ hden1,
      mul_div_cancel_left₀ w (mul_ne_zero hrc hnorm_ne)]
  exact ⟨mapsTo_scaledDiskAut_ball hz₀, hleft.injOn, hright.surjOn hinv_maps⟩

/-- Complex derivative of `scaledDiskAut r z₀` at any point `ζ` where `r + conj z₀ * ζ ≠ 0`. -/
theorem hasDerivAt_scaledDiskAut (r : ℝ) (z₀ ζ : ℂ)
    (hden : (r : ℂ) + conj z₀ * ζ ≠ 0) :
    HasDerivAt (scaledDiskAut r z₀)
      (((r * (r ^ 2 - ‖z₀‖ ^ 2) : ℝ) : ℂ) / ((r : ℂ) + conj z₀ * ζ) ^ 2) ζ := by
  have hnum : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * (z₀ + (r : ℂ) * u)) ((r : ℂ) * (r : ℂ)) ζ := by
    have h1 : HasDerivAt (fun u : ℂ ↦ z₀ + (r : ℂ) * u) (r : ℂ) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (r : ℂ)).const_add z₀
    exact h1.const_mul (r : ℂ)
  have hden' : HasDerivAt (fun u : ℂ ↦ (r : ℂ) + conj z₀ * u) (conj z₀) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (conj z₀)).const_add (r : ℂ)
  have hq := hnum.div hden' hden
  rw [scaledDiskAut_def]
  convert hq using 1
  push_cast
  rw [← conj_mul' z₀]
  ring

/-- For `z₀ ∈ Metric.ball 0 r`, `scaledDiskAut r z₀` is complex-analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_scaledDiskAut_ball {r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) r) :
    AnalyticOnNhd ℂ (scaledDiskAut r z₀) (ball (0 : ℂ) 1) := by
  have hdiff : DifferentiableOn ℂ (scaledDiskAut r z₀) (ball (0 : ℂ) 1) := fun ζ hζ ↦
    (hasDerivAt_scaledDiskAut r z₀ ζ
      (add_conj_mul_ne_zero_of_mem_closedBall hz₀ (ball_subset_closedBall hζ))).differentiableAt
      |>.differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_ball

/-- Explicit derivative formula for `scaledDiskAut r z₀` at any point `ζ` with
`r + conj z₀ * ζ ≠ 0`. -/
theorem deriv_scaledDiskAut {r : ℝ} {z₀ ζ : ℂ} (hden : (r : ℂ) + conj z₀ * ζ ≠ 0) :
    deriv (scaledDiskAut r z₀) ζ =
      ((r * (r ^ 2 - ‖z₀‖ ^ 2) : ℝ) : ℂ) / ((r : ℂ) + conj z₀ * ζ) ^ 2 :=
  (hasDerivAt_scaledDiskAut r z₀ ζ hden).deriv

/-- Derivative norm formula for `scaledDiskAut r z₀` at `ζ ∈ Metric.closedBall 0 1`. -/
theorem norm_deriv_scaledDiskAut {r : ℝ} {z₀ ζ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    ‖deriv (scaledDiskAut r z₀) ζ‖ =
      r * (r ^ 2 - ‖z₀‖ ^ 2) / ‖(r : ℂ) + conj z₀ * ζ‖ ^ 2 := by
  have hz₀_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hz₀_lt
  have hnum_nonneg : 0 ≤ r * (r ^ 2 - ‖z₀‖ ^ 2) :=
    mul_nonneg hr_pos.le (by nlinarith [norm_nonneg z₀])
  rw [deriv_scaledDiskAut (add_conj_mul_ne_zero_of_mem_closedBall hz₀ hζ), norm_div, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hnum_nonneg]

/-- Derivative norm of `scaledDiskAut r z₀` at the origin:
`‖deriv (scaledDiskAut r z₀) 0‖ = (r ^ 2 - ‖z₀‖ ^ 2) / r`. -/
theorem norm_deriv_scaledDiskAut_zero {r : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) r) :
    ‖deriv (scaledDiskAut r z₀) 0‖ = (r ^ 2 - ‖z₀‖ ^ 2) / r := by
  have hz₀_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hz₀_lt
  rw [norm_deriv_scaledDiskAut hz₀ (mem_closedBall_self zero_le_one), mul_zero, add_zero,
    Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  field_simp [hr_pos.ne']

/-- Poincaré distortion identity for `scaledDiskAut r z₀` on `Metric.closedBall 0 1`:
`(1 - ‖ζ‖ ^ 2) * ‖deriv (scaledDiskAut r z₀) ζ‖ = (r ^ 2 - ‖scaledDiskAut r z₀ ζ‖ ^ 2) / r`. -/
theorem one_sub_norm_sq_mul_norm_deriv_scaledDiskAut {r : ℝ} {z₀ ζ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) r) (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    (1 - ‖ζ‖ ^ 2) * ‖deriv (scaledDiskAut r z₀) ζ‖ =
      (r ^ 2 - ‖scaledDiskAut r z₀ ζ‖ ^ 2) / r := by
  have hz₀_lt : ‖z₀‖ < r := mem_ball_zero_iff.mp hz₀
  have hr_pos : 0 < r := (norm_nonneg z₀).trans_lt hz₀_lt
  have hden_ne : ‖(r : ℂ) + conj z₀ * ζ‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (add_conj_mul_ne_zero_of_mem_closedBall hz₀ hζ)
  rw [norm_deriv_scaledDiskAut hz₀ hζ, scaledDiskAut_apply, norm_div, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hid := norm_sq_add_conj_mul_sub_norm_sq_add_mul r z₀ ζ
  field_simp [hr_pos.ne', hden_ne]
  nlinarith

end ScaledDiskAutomorphisms

end Complex
