module

public import PaperLib.Analysis.Sobolev.CircleHilbert.CotangentKernel
public import PaperLib.Analysis.Sobolev.CircleHilbert.Profiles
public import Mathlib.Basic.Real.Sign

/-!
# Pointwise Cotangent Cauchy Principal Value Representation of the Periodic Hilbert Transform

For `s > 3 / 2` and `u : TauCeti.CircleSobolev s ℂ`, this module proves the pointwise desingularized
integral representation on `[-π, π]`, the folded integral representation on `[0, π]`, and the
symmetric Cauchy principal-value limit `(1 / (2π)) P.V. ∫_{-π}^π u(x - y) / tan(y / 2) dy =
(𝓗 u)(x)` for the periodic Hilbert transform, together with a logarithmic jump-discontinuity
divergence witness `CircleHilbert.oddSquareWave` (`y ↦ Real.sign (Real.sin y)`).

## Main declarations

* `TauCeti.CircleSobolev.intervalIntegrable_sub_div_tan_half`,
  `TauCeti.CircleSobolev.toContinuousMap_hilbertTransform_eq_desingularized_integral`,
  `TauCeti.CircleSobolev.intervalIntegrable_sub_add_div_tan_half`,
  `TauCeti.CircleSobolev.toContinuousMap_hilbertTransform_eq_folded_integral`,
  `TauCeti.CircleSobolev.tendsto_cotangent_principalValue_hilbertTransform`,
  `TauCeti.CircleSobolev.tendsto_real_cotangent_principalValue_hilbertTransform`:
  pointwise desingularized, folded `(0, π)`, and symmetric Cauchy principal-value representations of
  `hilbertTransform u` (`3 / 2 < s`).
* `CircleHilbert.oddSquareWave`,
  `CircleHilbert.oddSquareWave_cotangent_principalValue_eq`,
  `CircleHilbert.tendsto_oddSquareWave_cotangent_principalValue_atBot`,
  `CircleHilbert.not_tendsto_oddSquareWave_cotangent_principalValue_nhds`:
  logarithmic divergence witness at a jump discontinuity for `y ↦ Real.sign (Real.sin y)`.

## References

* Yong Zhang, Fei Xu, Fengquan Li, *The singularities for a periodic transport equation*,
  arXiv:2108.11741 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped TauCeti.CircleSobolev

namespace TauCeti.CircleSobolev

section PrincipalValue

local instance instFactTwoPiPosPrincipalValue : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private lemma measurable_tan : Measurable Real.tan := by
  have h : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.measurable_sin.div Real.measurable_cos

private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 :=
  ae_iff.2 (by simp)

private lemma summable_abs_mul_norm_coeff {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ) :
    Summable fun n : ℤ ↦ |(n : ℝ)| * ‖u.coeff n‖ := by
  have hs1 : 1 / 2 < s - 1 := by linarith
  have hsum := summable_norm_coeff hs1 (derivative (2 * Real.pi) (by linarith) u)
  refine hsum.congr fun n ↦ ?_
  rw [coeff_derivative, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos, mul_one]
  field_simp [Real.pi_pos.ne']

private lemma toContinuousMap_two_pi_sub_eq_tsum {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) (x y : ℝ) :
    (toContinuousMap (2 * Real.pi) hs u (x - y) - toContinuousMap (2 * Real.pi) hs u x) /
        Real.tan (y / 2) =
      ∑' n : ℤ, u.coeff n * Complex.exp (Complex.I * n * x) *
        ((Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)) := by
  have hsum (z : ℝ) :
      Summable fun n : ℤ ↦ AddCircle.fourier (T := 2 * Real.pi) n (z : AddCircle (2 * Real.pi)) *
        u.coeff n := by
    refine (summable_norm_coeff hs u).of_norm_bounded fun n ↦ ?_
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
  have h1 := (hsum (x - y)).hasSum
  have h2 := (hsum x).hasSum
  rw [toContinuousMap_apply, toContinuousMap_apply, ← AddCircle.coe_sub]
  simp only [smul_eq_mul] at *
  have hsub := (h1.sub h2).tsum_eq
  rw [← hsub, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hexp1 : 2 * ↑Real.pi * Complex.I * (n : ℂ) * ((x - y : ℝ) : ℂ) / ↑(2 * Real.pi) =
      Complex.I * (n : ℂ) * (x : ℂ) + (-Complex.I * (n : ℂ) * (y : ℂ)) := by
    push_cast
    field_simp [h2pi]
    ring
  have hexp2 : 2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / ↑(2 * Real.pi) =
      Complex.I * (n : ℂ) * (x : ℂ) := by
    push_cast
    field_simp [h2pi]
  rw [hexp1, hexp2, Complex.exp_add]
  ring

private lemma norm_exp_I_intCast_mul (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * n * x)‖ = 1 := by
  have harg : Complex.I * (n : ℂ) * (x : ℂ) = (((n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_desingularized_sub_le {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ)
    (x : ℝ) {y : ℝ} (hy0 : 0 < |y|) (hypi : |y| ≤ Real.pi) :
    ‖(toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
        toContinuousMap (2 * Real.pi) (by linarith) u x) / Real.tan (y / 2)‖ ≤
      Real.pi * ∑' n : ℤ, |(n : ℝ)| * ‖u.coeff n‖ := by
  have hsum_coeff := summable_abs_mul_norm_coeff hs u
  let ψ : ℤ → ℂ := fun n ↦ u.coeff n * Complex.exp (Complex.I * n * x) *
    ((Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2))
  have hψ (n : ℤ) : ‖ψ n‖ ≤ Real.pi * (|(n : ℝ)| * ‖u.coeff n‖) := by
    rw [norm_mul, norm_mul, norm_exp_I_intCast_mul, mul_one]
    calc ‖u.coeff n‖ * ‖(Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)‖
        ≤ ‖u.coeff n‖ * (Real.pi * |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left
            (CircleHilbert.norm_exp_neg_mul_sub_one_div_tan_half_le n hy0 hypi)
            (norm_nonneg _)
      _ = Real.pi * (|(n : ℝ)| * ‖u.coeff n‖) := by ring
  have hsum_bd : Summable fun n : ℤ ↦ Real.pi * (|(n : ℝ)| * ‖u.coeff n‖) :=
    hsum_coeff.mul_left Real.pi
  have hsum_ψ : Summable fun n : ℤ ↦ ‖ψ n‖ :=
    hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hψ
  rw [toContinuousMap_two_pi_sub_eq_tsum (by linarith) u x y]
  calc ‖∑' n : ℤ, ψ n‖ ≤ ∑' n : ℤ, ‖ψ n‖ := norm_tsum_le_tsum_norm hsum_ψ
    _ ≤ ∑' n : ℤ, Real.pi * (|(n : ℝ)| * ‖u.coeff n‖) :=
        hsum_ψ.tsum_le_tsum hψ hsum_bd
    _ = Real.pi * ∑' n : ℤ, |(n : ℝ)| * ‖u.coeff n‖ := tsum_mul_left

/-- For `3 / 2 < s` and `u : CircleSobolev s ℂ`, the desingularized kernel
`y ↦ (u(x - y) - u(x)) / tan(y / 2)` is interval-integrable on `[-π, π]`. -/
theorem intervalIntegrable_sub_div_tan_half {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ)
    (x : ℝ) :
    IntervalIntegrable
      (fun y : ℝ ↦
        (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
          toContinuousMap (2 * Real.pi) (by linarith) u x) / Real.tan (y / 2))
      volume (-Real.pi) Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
  refine (integrableOn_const (C := Real.pi * ∑' n : ℤ, |(n : ℝ)| * ‖u.coeff n‖)
    (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · have hcont : Continuous fun y : ℝ ↦
        toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
          toContinuousMap (2 * Real.pi) (by linarith) u x :=
      ((toContinuousMap (2 * Real.pi) (by linarith) u).continuous.comp
        ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_const.sub continuous_id))).sub
        continuous_const
    have hmeas : Measurable fun y : ℝ ↦
        (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
          toContinuousMap (2 * Real.pi) (by linarith) u x) / Real.tan (y / 2) :=
      hcont.measurable.div (Complex.continuous_ofReal.measurable.comp
        (measurable_tan.comp (measurable_id.div_const 2)))
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ae_ne_zero] with y hy hy0
    exact norm_desingularized_sub_le hs u x (abs_pos.2 hy0)
      (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)

/-- Desingularized cotangent integral representation on `AddCircle (2 * π)` for `3 / 2 < s`:
`(1 / (2π)) ∫_{-π}^π (u(x - y) - u(x)) / tan(y / 2) dy = (𝓗 u)(x)`. -/
theorem toContinuousMap_hilbertTransform_eq_desingularized_integral {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s ℂ) (x : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ y in -Real.pi..Real.pi,
          (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
            toContinuousMap (2 * Real.pi) (by linarith) u x) / Real.tan (y / 2)) =
      toContinuousMap (2 * Real.pi) (by linarith) (hilbertTransform u) x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let ψ : ℤ → ℝ → ℂ := fun n y ↦ u.coeff n * Complex.exp (Complex.I * n * x) *
    ((Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2))
  have hψ_int (n : ℤ) : Integrable (ψ n) μ :=
    (CircleHilbert.intervalIntegrable_exp_neg_mul_sub_one_div_tan_half n).1.const_mul _
  have hψ_norm (n : ℤ) : ∫ y, ‖ψ n y‖ ∂μ ≤
      (2 * Real.pi ^ 2) * (|(n : ℝ)| * ‖u.coeff n‖) := by
    have hae : ∀ᵐ y ∂μ, ‖ψ n y‖ ≤ Real.pi * (|(n : ℝ)| * ‖u.coeff n‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ae_ne_zero] with y hy hy0
      rw [norm_mul, norm_mul, norm_exp_I_intCast_mul, mul_one]
      have hbd := CircleHilbert.norm_exp_neg_mul_sub_one_div_tan_half_le n (abs_pos.2 hy0)
        (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
      calc ‖u.coeff n‖ * ‖(Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2)‖
          ≤ ‖u.coeff n‖ * (Real.pi * |(n : ℝ)|) := mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ = Real.pi * (|(n : ℝ)| * ‖u.coeff n‖) := by ring
    have hconst : Integrable (fun _ : ℝ ↦ Real.pi * (|(n : ℝ)| * ‖u.coeff n‖)) μ :=
      integrable_const _
    refine (integral_mono_ae (hψ_int n).norm hconst hae).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    have hvol : μ.real Set.univ = 2 * Real.pi := by
      simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    rw [hvol]
    ring
  have hsum_norm : Summable fun n : ℤ ↦ ∫ y, ‖ψ n y‖ ∂μ := by
    refine ((summable_abs_mul_norm_coeff hs u).mul_left (2 * Real.pi ^ 2)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hψ_norm
  have htsum := (integral_tsum_of_summable_integral_norm hψ_int hsum_norm).symm
  have hterm (n : ℤ) :
      (1 / (2 * Real.pi) : ℂ) * (∫ y, ψ n y ∂μ) =
        AddCircle.fourier (T := 2 * Real.pi) n (x : AddCircle (2 * Real.pi)) •
          (hilbertTransform u).coeff n := by
    have hint : ∫ y, ψ n y ∂μ = u.coeff n * Complex.exp (Complex.I * n * x) *
        ∫ y in -Real.pi..Real.pi,
          (Complex.exp (-Complex.I * n * y) - 1) / Real.tan (y / 2) := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact integral_const_mul _ _
    rw [hint, ← mul_assoc, mul_comm (1 / (2 * Real.pi) : ℂ), mul_assoc,
      CircleHilbert.intervalIntegral_exp_neg_mul_sub_one_div_tan_half n,
      AddCircle.fourier_coe_apply, coeff_hilbertTransform, smul_eq_mul, smul_eq_mul]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hexp : 2 * ↑Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / ↑(2 * Real.pi) =
        Complex.I * (n : ℂ) * (x : ℂ) := by
      push_cast
      field_simp [h2pi]
    rw [hexp]
    ring
  have hsum_int : Summable fun n : ℤ ↦ ∫ y, ψ n y ∂μ :=
    hsum_norm.of_norm_bounded fun n ↦ norm_integral_le_integral_norm _
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp_rw [toContinuousMap_two_pi_sub_eq_tsum (by linarith) u x]
  change (1 / (2 * Real.pi) : ℂ) * (∫ y, (∑' n : ℤ, ψ n y) ∂μ) = _
  rw [htsum, ← hsum_int.tsum_mul_left, toContinuousMap_apply]
  refine tsum_congr fun n ↦ ?_
  exact hterm n

private lemma intervalIntegrable_sub_div_tan_half_split {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s ℂ) (x : ℝ) :
    let g : ℝ → ℂ := fun y ↦
      (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
        toContinuousMap (2 * Real.pi) (by linarith) u x) / Real.tan (y / 2)
    IntervalIntegrable g volume (-Real.pi) 0 ∧
      IntervalIntegrable g volume 0 Real.pi ∧
      IntervalIntegrable (fun y : ℝ ↦ g (-y)) volume 0 Real.pi := by
  intro g
  have hg := intervalIntegrable_sub_div_tan_half hs u x
  have h0mem : (0 : ℝ) ∈ Set.uIcc (-Real.pi) Real.pi :=
    Set.mem_uIcc.2 (Or.inl ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  have hg1 : IntervalIntegrable g volume (-Real.pi) 0 :=
    hg.mono_set (Set.uIcc_subset_uIcc_left h0mem)
  have hg2 : IntervalIntegrable g volume 0 Real.pi :=
    hg.mono_set (Set.uIcc_subset_uIcc_right h0mem)
  have hgneg : IntervalIntegrable (fun y : ℝ ↦ g (-y)) volume 0 Real.pi := by
    simpa [neg_zero] using ((IntervalIntegrable.iff_comp_neg).mp hg1).symm
  exact ⟨hg1, hg2, hgneg⟩

/-- For `3 / 2 < s` and `u : CircleSobolev s ℂ`, the folded kernel
`y ↦ (u(x - y) - u(x + y)) / tan(y / 2)` is interval-integrable on `[0, π]`. -/
theorem intervalIntegrable_sub_add_div_tan_half {s : ℝ} (hs : 3 / 2 < s) (u : CircleSobolev s ℂ)
    (x : ℝ) :
    IntervalIntegrable
      (fun y : ℝ ↦
        (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
          toContinuousMap (2 * Real.pi) (by linarith) u (x + y)) / Real.tan (y / 2))
      volume 0 Real.pi := by
  obtain ⟨_, hg2, hgneg⟩ := intervalIntegrable_sub_div_tan_half_split hs u x
  refine (hgneg.add hg2).congr (fun y _ ↦ ?_)
  simp only [neg_div, Real.tan_neg, Complex.ofReal_neg, AddCircle.coe_neg, sub_neg_eq_add]
  ring

/-- Folded cotangent integral representation on `[0, π]` for `3 / 2 < s`:
`(1 / (2π)) ∫_{0}^π (u(x - y) - u(x + y)) / tan(y / 2) dy = (𝓗 u)(x)`. -/
theorem toContinuousMap_hilbertTransform_eq_folded_integral {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s ℂ) (x : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ y in (0 : ℝ)..Real.pi,
          (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
            toContinuousMap (2 * Real.pi) (by linarith) u (x + y)) / Real.tan (y / 2)) =
      toContinuousMap (2 * Real.pi) (by linarith) (hilbertTransform u) x := by
  let g : ℝ → ℂ := fun y ↦
    (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
      toContinuousMap (2 * Real.pi) (by linarith) u x) / Real.tan (y / 2)
  obtain ⟨hg1, hg2, hgneg⟩ := intervalIntegrable_sub_div_tan_half_split hs u x
  have hsplit : ∫ y in -Real.pi..Real.pi, g y =
      (∫ y in -Real.pi..0, g y) + (∫ y in (0 : ℝ)..Real.pi, g y) :=
    (intervalIntegral.integral_add_adjacent_intervals hg1 hg2).symm
  have hcomp : ∫ y in -Real.pi..0, g y = ∫ y in (0 : ℝ)..Real.pi, g (-y) := by
    rw [intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) g, neg_zero]
  have hfold : (∫ y in (0 : ℝ)..Real.pi, g (-y)) + (∫ y in (0 : ℝ)..Real.pi, g y) =
      ∫ y in (0 : ℝ)..Real.pi,
        (toContinuousMap (2 * Real.pi) (by linarith) u (x - y) -
          toContinuousMap (2 * Real.pi) (by linarith) u (x + y)) / Real.tan (y / 2) := by
    rw [← intervalIntegral.integral_add hgneg hg2]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [neg_div, Real.tan_neg, Complex.ofReal_neg, AddCircle.coe_neg, sub_neg_eq_add]
    ring
  rw [← hfold, ← hcomp, ← hsplit]
  exact toContinuousMap_hilbertTransform_eq_desingularized_integral hs u x

private lemma intervalIntegrable_inv_tan_half_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.pi) :
    IntervalIntegrable (fun y : ℝ ↦ (Real.tan (y / 2) : ℂ)⁻¹) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (C := Real.pi / a) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp
      (measurable_tan.comp (measurable_id.div_const 2))).inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := ha.trans hy.1
    have hyabs : 0 < |y| := abs_pos.2 hy0.ne'
    have hypi : |y| ≤ Real.pi := abs_le.2 ⟨by linarith [Real.pi_pos], hy.2.trans hb⟩
    have hbd := (Real.norm_inv_tan_half_le hyabs hypi).trans
      (div_le_div_of_nonneg_left Real.pi_pos.le ha (hy.1.le.trans_eq (abs_of_pos hy0).symm))
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
    exact hbd

private lemma intervalIntegrable_inv_tan_half_of_neg {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi) :
    IntervalIntegrable (fun y : ℝ ↦ (Real.tan (y / 2) : ℂ)⁻¹) volume (-Real.pi) (-ε) := by
  have hpos : IntervalIntegrable (fun y : ℝ ↦ (Real.tan ((-y) / 2) : ℂ)⁻¹)
      volume (-Real.pi) (-ε) :=
    ((IntervalIntegrable.iff_comp_neg).mp
      (intervalIntegrable_inv_tan_half_of_pos hε0 hεpi le_rfl)).symm
  refine hpos.neg.congr fun y _ ↦ ?_
  rw [Pi.neg_apply, neg_div, Real.tan_neg, Complex.ofReal_neg, inv_neg, neg_neg]

private lemma continuousOn_toContinuousMap_sub {s : ℝ} (hs : 1 / 2 < s) (u : CircleSobolev s ℂ)
    (x a b : ℝ) :
    ContinuousOn
      (fun y : ℝ ↦ toContinuousMap (2 * Real.pi) hs u ((x - y : ℝ) : AddCircle (2 * Real.pi)))
      (Set.uIcc a b) :=
  ((toContinuousMap (2 * Real.pi) hs u).continuous.comp
    ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_const.sub continuous_id)))
    |>.continuousOn

/-- **Pointwise symmetric cotangent Cauchy principal value on `AddCircle (2 * π)`**: for
`3 / 2 < s` and `u : CircleSobolev s ℂ`, the symmetric truncated cotangent integral converges to
`(𝓗 u)(x)` as `ε → 0⁺` for every `x : ℝ`. -/
theorem tendsto_cotangent_principalValue_hilbertTransform {s : ℝ} (hs : 3 / 2 < s)
    (u : CircleSobolev s ℂ) (x : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi) : ℂ) *
        ((∫ y in -Real.pi..-ε,
            toContinuousMap (2 * Real.pi) (by linarith) u
                ((x - y : ℝ) : AddCircle (2 * Real.pi)) /
              (Real.tan (y / 2) : ℂ)) +
         (∫ y in ε..Real.pi,
            toContinuousMap (2 * Real.pi) (by linarith) u
                ((x - y : ℝ) : AddCircle (2 * Real.pi)) /
              (Real.tan (y / 2) : ℂ))))
      (𝓝[>] 0)
      (𝓝 (toContinuousMap (2 * Real.pi) (by linarith) (hilbertTransform u) x)) := by
  let f : ℝ → ℂ := fun z ↦ toContinuousMap (2 * Real.pi) (by linarith) u
    (z : AddCircle (2 * Real.pi))
  let g : ℝ → ℂ := fun y ↦ (f (x - y) - f x) / (Real.tan (y / 2) : ℂ)
  let C : ℝ := Real.pi * ∑' n : ℤ, |(n : ℝ)| * ‖u.coeff n‖
  have hg : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    simpa only [g, f, AddCircle.coe_sub] using intervalIntegrable_sub_div_tan_half hs u x
  have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / (2 * Real.pi) : ℂ) *
          ((∫ y in -Real.pi..-ε, f (x - y) / (Real.tan (y / 2) : ℂ)) +
           (∫ y in ε..Real.pi, f (x - y) / (Real.tan (y / 2) : ℂ))) =
        (1 / (2 * Real.pi) : ℂ) *
          ((∫ y in -Real.pi..Real.pi, g y) - (∫ y in -ε..ε, g y)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε0, hεpi⟩
    have hinv_pos := intervalIntegrable_inv_tan_half_of_pos hε0 hεpi.le le_rfl
    have hinv_neg := intervalIntegrable_inv_tan_half_of_neg hε0 hεpi.le
    have hfx_pos : IntervalIntegrable (fun y : ℝ ↦ f x / (Real.tan (y / 2) : ℂ)) volume ε Real.pi :=
      (hinv_pos.const_mul (f x)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm
    have hfx_neg : IntervalIntegrable (fun y : ℝ ↦ f x / (Real.tan (y / 2) : ℂ))
        volume (-Real.pi) (-ε) :=
      (hinv_neg.const_mul (f x)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm
    have hfx_cancel :
        (∫ y in -Real.pi..-ε, f x / (Real.tan (y / 2) : ℂ)) +
          (∫ y in ε..Real.pi, f x / (Real.tan (y / 2) : ℂ)) = 0 := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := -ε)
        (fun y : ℝ ↦ f x / (Real.tan (y / 2) : ℂ))
      simp only [neg_neg, neg_div, Real.tan_neg, Complex.ofReal_neg, div_neg,
        intervalIntegral.integral_neg] at hcomp
      rw [← hcomp]
      ring
    have hf_pos : IntervalIntegrable (fun y : ℝ ↦ f (x - y) / (Real.tan (y / 2) : ℂ))
        volume ε Real.pi := by
      simpa only [div_eq_mul_inv] using
        hinv_pos.continuousOn_mul (continuousOn_toContinuousMap_sub (by linarith) u x ε Real.pi)
    have hf_neg : IntervalIntegrable (fun y : ℝ ↦ f (x - y) / (Real.tan (y / 2) : ℂ))
        volume (-Real.pi) (-ε) := by
      simpa only [div_eq_mul_inv] using
        hinv_neg.continuousOn_mul
          (continuousOn_toContinuousMap_sub (by linarith) u x (-Real.pi) (-ε))
    have hsub_neg :
        ∫ y in -Real.pi..-ε, g y =
          (∫ y in -Real.pi..-ε, f (x - y) / (Real.tan (y / 2) : ℂ)) -
            (∫ y in -Real.pi..-ε, f x / (Real.tan (y / 2) : ℂ)) := by
      simp_rw [g, sub_div]; exact intervalIntegral.integral_sub hf_neg hfx_neg
    have hsub_pos :
        ∫ y in ε..Real.pi, g y =
          (∫ y in ε..Real.pi, f (x - y) / (Real.tan (y / 2) : ℂ)) -
            (∫ y in ε..Real.pi, f x / (Real.tan (y / 2) : ℂ)) := by
      simp_rw [g, sub_div]; exact intervalIntegral.integral_sub hf_pos hfx_pos
    have hmid_le : (-ε) ∈ Set.uIcc (-Real.pi) Real.pi ∧ ε ∈ Set.uIcc (-Real.pi) Real.pi :=
      ⟨Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩),
        Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)⟩
    have hg_left := hg.mono_set (Set.uIcc_subset_uIcc_left hmid_le.1)
    have hg_mid := hg.mono_set (Set.uIcc_subset_uIcc hmid_le.1 hmid_le.2)
    have hg_right := hg.mono_set (Set.uIcc_subset_uIcc_right hmid_le.2)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hg_left hg_mid
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hg_left.trans hg_mid) hg_right
    have hsum_g :
        (∫ y in -Real.pi..-ε, g y) + (∫ y in ε..Real.pi, g y) =
          (∫ y in -Real.pi..Real.pi, g y) - (∫ y in -ε..ε, g y) := by
      linear_combination hsplit1 + hsplit2
    congr 1
    calc (∫ y in -Real.pi..-ε, f (x - y) / (Real.tan (y / 2) : ℂ)) +
          (∫ y in ε..Real.pi, f (x - y) / (Real.tan (y / 2) : ℂ))
        = ((∫ y in -Real.pi..-ε, g y) + (∫ y in ε..Real.pi, g y)) +
            ((∫ y in -Real.pi..-ε, f x / (Real.tan (y / 2) : ℂ)) +
              (∫ y in ε..Real.pi, f x / (Real.tan (y / 2) : ℂ))) := by
          rw [hsub_neg, hsub_pos]; ring
      _ = (∫ y in -Real.pi..Real.pi, g y) - (∫ y in -ε..ε, g y) := by
          rw [hsum_g, hfx_cancel, add_zero]
  have hmid_zero : Tendsto (fun ε : ℝ ↦ ∫ y in -ε..ε, g y) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun ε : ℝ ↦ C * (2 * ε))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε0, hεpi⟩
      have hae : ∀ᵐ y : ℝ, y ∈ Set.uIoc (-ε) ε → ‖g y‖ ≤ C := by
        filter_upwards [ae_ne_zero] with y hy0 hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        simpa only [g, f, AddCircle.coe_sub] using norm_desingularized_sub_le hs u x
          (abs_pos.2 hy0) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae hae).trans_eq ?_
      rw [abs_of_nonneg (by linarith)]
      ring
    · have hlim : Tendsto (fun ε : ℝ ↦ C * (2 * ε)) (𝓝 0) (𝓝 (C * (2 * 0))) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.tendsto
      rw [mul_zero, mul_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi) : ℂ) *
        ((∫ y in -Real.pi..Real.pi, g y) - (∫ y in -ε..ε, g y)))
      (𝓝[>] 0)
      (𝓝 ((1 / (2 * Real.pi) : ℂ) * ((∫ y in -Real.pi..Real.pi, g y) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hmid_zero)
  have hdesing : (1 / (2 * Real.pi) : ℂ) * (∫ y in -Real.pi..Real.pi, g y) =
      toContinuousMap (2 * Real.pi) (by linarith) (hilbertTransform u) x := by
    simpa only [g, f, AddCircle.coe_sub] using
      toContinuousMap_hilbertTransform_eq_desingularized_integral hs u x
  rw [sub_zero, hdesing] at hlim
  exact hlim.congr' (hEq.mono fun _ h ↦ h.symm)

/-- Real-valued pointwise cotangent Cauchy principal value corollary for `IsRealProfile u`. -/
theorem tendsto_real_cotangent_principalValue_hilbertTransform {s : ℝ} (hs : 3 / 2 < s)
    {u : CircleSobolev s ℂ} (hu : IsRealProfile u) (x : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi)) *
        ((∫ y in -Real.pi..-ε,
            (toContinuousMap (2 * Real.pi) (by linarith) u
              ((x - y : ℝ) : AddCircle (2 * Real.pi))).re / Real.tan (y / 2)) +
         (∫ y in ε..Real.pi,
            (toContinuousMap (2 * Real.pi) (by linarith) u
              ((x - y : ℝ) : AddCircle (2 * Real.pi))).re / Real.tan (y / 2))))
      (𝓝[>] 0)
      (𝓝 (toContinuousMap (2 * Real.pi) (by linarith) (hilbertTransform u) x).re) := by
  have hre (z : AddCircle (2 * Real.pi)) :
      toContinuousMap (2 * Real.pi) (by linarith) u z =
        ((toContinuousMap (2 * Real.pi) (by linarith) u z).re : ℂ) :=
    Complex.ext rfl (by simp [hu.im_toContinuousMap_eq_zero (2 * Real.pi) (by linarith) z])
  have heq (a b : ℝ) :
      (∫ y in a..b,
          toContinuousMap (2 * Real.pi) (by linarith) u
              ((x - y : ℝ) : AddCircle (2 * Real.pi)) /
            (Real.tan (y / 2) : ℂ)) =
        ((∫ y in a..b,
            (toContinuousMap (2 * Real.pi) (by linarith) u
              ((x - y : ℝ) : AddCircle (2 * Real.pi))).re / Real.tan (y / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    conv_lhs => rw [hre]
    rw [Complex.ofReal_div]
  have hC := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_cotangent_principalValue_hilbertTransform hs u x)
  refine hC.congr fun ε ↦ ?_
  simp only [Function.comp_apply]
  rw [heq (-Real.pi) (-ε), heq ε Real.pi]
  norm_cast

end PrincipalValue

end TauCeti.CircleSobolev

namespace CircleHilbert

section DivergenceWitness

private lemma inv_tan_eq_cot (y : ℝ) : (Real.tan y)⁻¹ = Real.cot y := by
  rw [Real.tan_eq_sin_div_cos, inv_div, Real.cot_eq_cos_div_sin]

/-- The `2π`-periodic odd square wave `y ↦ Real.sign (Real.sin y)`, taking values `+1` on
`(0, π)`, `-1` on `(-π, 0)`, and `0` on `πℤ`. -/
def oddSquareWave (y : ℝ) : ℝ :=
  Real.sign (Real.sin y)

theorem oddSquareWave_def (y : ℝ) : oddSquareWave y = Real.sign (Real.sin y) :=
  (rfl)

@[simp, grind =]
theorem oddSquareWave_apply (y : ℝ) : oddSquareWave y = Real.sign (Real.sin y) :=
  (rfl)

/-- `oddSquareWave` is `2π`-periodic. -/
theorem oddSquareWave_periodic : Function.Periodic oddSquareWave (2 * Real.pi) := fun y ↦ by
  simp [Real.sin_add_two_pi]

/-- `oddSquareWave` is an odd function on `ℝ`. -/
theorem oddSquareWave_neg (y : ℝ) : oddSquareWave (-y) = -oddSquareWave y := by
  simp [Real.sin_neg, Real.sign_neg]

/-- On `(0, π)`, `oddSquareWave y = 1`. -/
theorem oddSquareWave_eq_one_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 Real.pi) :
    oddSquareWave y = 1 := by
  rw [oddSquareWave_apply, Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)]

/-- On `(-π, 0)`, `oddSquareWave y = -1`. -/
theorem oddSquareWave_eq_neg_one_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (-Real.pi) 0) :
    oddSquareWave y = -1 := by
  have hneg : -y ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := oddSquareWave_eq_one_of_mem_Ioo hneg
  rw [oddSquareWave_neg] at h
  linarith

/-- At integer multiples of `π`, `oddSquareWave` vanishes. -/
theorem oddSquareWave_int_mul_pi (k : ℤ) : oddSquareWave (k * Real.pi) = 0 := by
  simp [Real.sin_int_mul_pi]

/-- Exact evaluation of the symmetric truncated cotangent integral of `oddSquareWave` at `x = 0`
for `0 < ε < π`: it equals `(2 / π) * log(sin(ε / 2))`. -/
theorem oddSquareWave_cotangent_principalValue_eq {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi) :
    (1 / (2 * Real.pi)) *
        ((∫ y in -Real.pi..-ε, oddSquareWave (0 - y) / Real.tan (y / 2)) +
          (∫ y in ε..Real.pi, oddSquareWave (0 - y) / Real.tan (y / 2))) =
      (2 / Real.pi) * Real.log (Real.sin (ε / 2)) := by
  have hcongr_neg :
      (fun y : ℝ ↦ oddSquareWave (0 - y) / Real.tan (y / 2)) =ᵐ[volume.restrict
        (Set.uIoc (-Real.pi) (-ε))] fun y : ℝ ↦ Real.cot (y / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hyneg : y ∈ Set.Ioo (-Real.pi) 0 := ⟨hy.1, by linarith [hy.2]⟩
    rw [zero_sub, oddSquareWave_neg, oddSquareWave_eq_neg_one_of_mem_Ioo hyneg, neg_neg, one_div,
      inv_tan_eq_cot]
  have hcongr_pos :
      (fun y : ℝ ↦ oddSquareWave (0 - y) / Real.tan (y / 2)) =ᵐ[volume.restrict
        (Set.uIoc ε Real.pi)] fun y : ℝ ↦ -Real.cot (y / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Set.uIoc_of_le hεpi.le] at hy
    rcases lt_or_eq_of_le hy.2 with hypi | rfl
    · have hypos : y ∈ Set.Ioo 0 Real.pi := ⟨hε0.trans hy.1, hypi⟩
      rw [zero_sub, oddSquareWave_neg, oddSquareWave_eq_one_of_mem_Ioo hypos, neg_div, one_div,
        inv_tan_eq_cot]
    · simp [Real.cot_eq_cos_div_sin]
  have hsin_pos : ∀ y ∈ Set.uIcc ε Real.pi, 0 < Real.sin (y / 2) := fun y hy ↦ by
    rw [Set.uIcc_of_le hεpi.le] at hy
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2, Real.pi_pos])
  have hderiv : ∀ y ∈ Set.uIcc ε Real.pi,
      HasDerivAt (fun t : ℝ ↦ 2 * Real.log (Real.sin (t / 2))) (Real.cot (y / 2)) y := fun y hy ↦ by
    have hsne : Real.sin (y / 2) ≠ 0 := (hsin_pos y hy).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) y := by
      simpa using (hasDerivAt_id y).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (y / 2) * (1 / 2)) y :=
      h1.sin
    convert (h2.log hsne).const_mul 2 using 1
    rw [Real.cot_eq_cos_div_sin]
    ring
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.cot (y / 2)) (Set.uIcc ε Real.pi) := by
    simp_rw [Real.cot_eq_cos_div_sin]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ (hsin_pos y hy).ne'
  have hftc : ∫ y in ε..Real.pi, Real.cot (y / 2) = -2 * Real.log (Real.sin (ε / 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp
  have hcomp : ∫ y in -Real.pi..-ε, Real.cot (y / 2) = -∫ y in ε..Real.pi, Real.cot (y / 2) := by
    have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := -ε)
      (fun y : ℝ ↦ Real.cot (y / 2))
    simp only [neg_neg, neg_div, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg,
      div_neg] at h
    rw [intervalIntegral.integral_neg] at h
    simp_rw [Real.cot_eq_cos_div_sin]
    linarith
  rw [intervalIntegral.integral_congr_ae_restrict hcongr_neg,
    intervalIntegral.integral_congr_ae_restrict hcongr_pos,
    intervalIntegral.integral_neg, hcomp, hftc]
  ring

/-- The symmetric truncated cotangent integral of `oddSquareWave` at `x = 0` diverges to `-∞`
(`Filter.atBot`) as `ε → 0⁺`. -/
theorem tendsto_oddSquareWave_cotangent_principalValue_atBot :
    Filter.Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi)) *
        ((∫ y in -Real.pi..-ε, oddSquareWave (0 - y) / Real.tan (y / 2)) +
          (∫ y in ε..Real.pi, oddSquareWave (0 - y) / Real.tan (y / 2))))
      (𝓝[>] 0) Filter.atBot := by
  have hsin : Tendsto (fun ε : ℝ ↦ Real.sin (ε / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun ε : ℝ ↦ Real.sin (ε / 2)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε0, hεpi⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlog : Tendsto (fun ε : ℝ ↦ (2 / Real.pi) * Real.log (Real.sin (ε / 2)))
      (𝓝[>] 0) Filter.atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hsin).const_mul_atBot (by positivity)
  refine hlog.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε0, hεpi⟩
  exact (oddSquareWave_cotangent_principalValue_eq hε0 hεpi).symm

/-- The symmetric truncated cotangent integral of `oddSquareWave` at `x = 0` does not converge to
any finite real limit `L` as `ε → 0⁺`. -/
theorem not_tendsto_oddSquareWave_cotangent_principalValue_nhds (L : ℝ) :
    ¬ Filter.Tendsto
      (fun ε : ℝ ↦ (1 / (2 * Real.pi)) *
        ((∫ y in -Real.pi..-ε, oddSquareWave (0 - y) / Real.tan (y / 2)) +
          (∫ y in ε..Real.pi, oddSquareWave (0 - y) / Real.tan (y / 2))))
      (𝓝[>] 0) (𝓝 L) :=
  not_tendsto_nhds_of_tendsto_atBot tendsto_oddSquareWave_cotangent_principalValue_atBot L

end DivergenceWitness

end CircleHilbert
