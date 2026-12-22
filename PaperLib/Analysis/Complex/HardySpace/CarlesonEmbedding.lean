/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskCarleson
public import Mathlib.MeasureTheory.Measure.Complex
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Carleson Embedding and Bilinear Measure Bounds on Hardy Space

This module lifts the disk Carleson $H^2$ embedding `Complex.lintegral_sq_le_carleson_h2` from
`DiffContOnCl ℂ f (Metric.ball 0 1)` to all functions in `TauCeti.HardySpace`, and deduces
$L^2(\nu)$ membership, Cauchy–Schwarz product $L^1(\nu)$ bounds, bilinear `ComplexMeasure`
set-integral bounds, conjugate-disk variants via the Hardy conjugation involution
`TauCeti.HardySpace.conj`, and a Dirac non-vacuity check.

## Main declarations

* `TauCeti.HardySpace.diffContOnCl_diskFunction_radial`,
  `TauCeti.HardySpace.circleAverage_norm_sq_diskFunction_le`: radial dilations of
  `x.diskFunction` are holomorphic on the closed unit disk with squared circle mean bounded by
  `‖x‖ ^ 2`.
* `TauCeti.HardySpace.lintegral_sq_diskFunction_le_of_isDiskCarlesonWith`: the $H^2$ Carleson
  embedding for every `x : TauCeti.HardySpace` and disk Carleson measure `ν`.
* `TauCeti.HardySpace.memLp_two_diskFunction_of_isDiskCarlesonWith`,
  `TauCeti.HardySpace.eLpNorm_two_diskFunction_le_of_isDiskCarlesonWith`: $L^2(\nu|_{B(0, 1)})$
  membership and norm bound for `x.diskFunction`.
* `TauCeti.HardySpace.lintegral_mul_diskFunction_le_of_isDiskCarlesonWith`,
  `TauCeti.HardySpace.integrableOn_mul_diskFunction_of_isDiskCarlesonWith`,
  `TauCeti.HardySpace.norm_setIntegral_mul_diskFunction_le_of_isDiskCarlesonWith`: Cauchy–Schwarz
  $L^1(\nu)$ product bound, integrability, and bilinear bound against a complex Borel measure
  whose variation is disk Carleson.
* `TauCeti.HardySpace.conj`, `TauCeti.HardySpace.diskFunction_conj`: conjugation involution
  on `TauCeti.HardySpace`, yielding `x.diskFunction z * y.diskFunction (star z)` and
  `x.diskFunction z * star (y.diskFunction z)` Carleson bounds without symmetry hypotheses on `ν`.
* `Complex.isDiskCarlesonWith_dirac_zero`,
  `TauCeti.HardySpace.setIntegral_mul_diskFunction_dirac_zero`: non-vacuity witness at the
  origin.

## References

* A. R. Mirotin, *$\mu$-Hankel Operators on Compact Abelian Groups*, arXiv:2208.06215 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.HardySpace

/-! ### 1. Continuity, Measurability, and Radial Dilations -/

section RadialDilations

/-- The disk function of a Hardy function is continuous on the open unit disk. -/
theorem continuousOn_diskFunction (x : HardySpace) :
    ContinuousOn x.diskFunction (Metric.ball (0 : ℂ) 1) :=
  x.analyticOnNhd_diskFunction.continuousOn

/-- The disk function of a Hardy function is a.e. strongly measurable on the open unit disk for
any Borel measure `ν` on `ℂ`. -/
theorem aestronglyMeasurable_diskFunction_ball (x : HardySpace) (ν : Measure ℂ) :
    AEStronglyMeasurable x.diskFunction (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
  x.continuousOn_diskFunction.aestronglyMeasurable measurableSet_ball

/-- For `|r| < 1`, the radial dilation `z ↦ x.diskFunction (r * z)` is complex-differentiable on
the open unit disk and continuous on its closure. -/
theorem diffContOnCl_diskFunction_radial (x : HardySpace) {r : ℝ} (hr : |r| < 1) :
    DiffContOnCl ℂ (fun z : ℂ ↦ x.diskFunction ((r : ℂ) * z)) (Metric.ball (0 : ℂ) 1) := by
  have hmaps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z)
      (closure (Metric.ball (0 : ℂ) 1)) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |r| * ‖z‖ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hz1 (abs_nonneg r)
      _ < 1 := by simpa only [mul_one] using hr
  have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ (r : ℂ) * z) (closure (Metric.ball (0 : ℂ) 1)) :=
    ((differentiable_const (r : ℂ)).mul differentiable_id).differentiableOn
  exact (x.differentiableOn_diskFunction.comp hlin hmaps).diffContOnCl

/-- For `|r| < 1`, the boundary $L^2(\mathbb{T})$ integral of the radial dilation
`z ↦ x.diskFunction (r * z)` equals `ENNReal.ofReal` of the squared circle average at radius
`r`. -/
theorem lintegral_sq_diskFunction_radial_eq_circleAverage (x : HardySpace) {r : ℝ} (hr : |r| < 1) :
    ∫⁻ s : UnitAddCircle, ‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r) := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have htoC : Continuous (fun s : UnitAddCircle ↦ (r : ℂ) * (AddCircle.toCircle s : ℂ)) :=
    continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
  have hcont : Continuous (fun s : UnitAddCircle ↦
      ‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖ ^ 2) := by
    have hcomp : Continuous (fun s : UnitAddCircle ↦
        x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))) :=
      x.continuousOn_diskFunction.comp_continuous htoC fun s ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe,
          mul_one]
        exact hr
    exact hcomp.norm.pow 2
  have hint : Integrable (fun s : UnitAddCircle ↦
      ‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖ ^ 2) AddCircle.haarAddCircle :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrewrite :
      (fun s : UnitAddCircle ↦
        ‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖ₑ ^ (2 : ℝ)) =
      fun s : UnitAddCircle ↦
        ENNReal.ofReal (‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle s : ℂ))‖ ^ 2) := by
    ext s
    simp only [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hvol, hrewrite,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  congr 1
  simpa only [add_zero] using AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r

/-- For `|r| < 1`, the squared circle mean of `x.diskFunction` at radius `r` is bounded above by
`‖x‖ ^ 2`. -/
theorem circleAverage_norm_sq_diskFunction_le (x : HardySpace) {r : ℝ} (hr : |r| < 1) :
    Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r ≤ ‖x‖ ^ 2 := by
  let c : ℕ → ℂ := fun n ↦
    (r : ℂ) ^ n * AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)
  have hc_norm : ∀ n : ℕ, ‖c n‖ ≤ ‖x‖ * |r| ^ n := fun n ↦ by
    dsimp only [c]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (x.norm_fourierCoeff_le n) (by positivity)
  have hgeom : Summable fun n : ℕ ↦ ‖x‖ * |r| ^ n :=
    (summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left ‖x‖
  let g : ℕ → C(UnitAddCircle, ℂ) := fun n ↦ c n • AddCircle.fourier (T := 1) (n : ℤ)
  have hg : Summable g := by
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
    exact hc_norm n
  have hfb : Summable fun n : ℕ ↦ c n • AddCircle.fourierBasis (T := 1) (n : ℤ) := by
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_smul, (AddCircle.fourierBasis (T := 1)).orthonormal.1 (n : ℤ), mul_one]
    exact hc_norm n
  let f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ∑' n : ℕ, c n • AddCircle.fourierBasis (T := 1) (n : ℤ)
  have hf_coe : f = ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (∑' n, g n) := by
    have hmap := ContinuousLinearMap.map_tsum (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ) hg
    rw [hmap]
    refine tsum_congr fun n ↦ ?_
    simp [g, AddCircle.coe_fourierBasis]
  have hf_ae : f =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
    rw [hf_coe]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
      (∑' n, g n)] with t ht
    rw [ht, tsum_apply hg t, diskFunction_def]
    refine tsum_congr fun n ↦ ?_
    simp only [g, c, smul_apply, smul_eq_mul, AddCircle.fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow]
    ring
  have hsq_ae : (fun t : UnitAddCircle ↦ ‖f t‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ ‖x.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2 :=
    hf_ae.mono fun t ht ↦ by simp [ht]
  have hca_eq : Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r = ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq f, integral_congr_ae hsq_ae]
    simpa only [add_zero] using (AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r).symm
  have hrepr : ∀ k : ℤ,
      ‖(AddCircle.fourierBasis (T := 1)).repr f k‖ ^ 2 ≤
        ‖(AddCircle.fourierBasis (T := 1)).repr (x : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
            1))) k‖ ^ 2 := by
    intro k
    have hinner : (AddCircle.fourierBasis (T := 1)).repr f k =
        ∑' n : ℕ, c n * ⟪AddCircle.fourierBasis (T := 1) k, AddCircle.fourierBasis (T :=
            1) (n : ℤ)⟫_ℂ := by
      rw [HilbertBasis.repr_apply_apply,
        ← innerSL_apply_apply ℂ (AddCircle.fourierBasis (T := 1) k) f,
        ContinuousLinearMap.map_tsum _ hfb]
      refine tsum_congr fun n ↦ ?_
      rw [innerSL_apply_apply, inner_smul_right]
    by_cases hk : 0 ≤ k
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have hfm : (AddCircle.fourierBasis (T := 1)).repr f (m : ℤ) = c m := by
        rw [hinner, tsum_eq_single m]
        · rw [inner_self_eq_one_of_norm_eq_one ((AddCircle.fourierBasis (T :=
            1)).orthonormal.1 (m : ℤ)),
            mul_one]
        · intro n hnm
          have hne : (m : ℤ) ≠ (n : ℤ) := by omega
          rw [orthonormal_iff_ite.mp (AddCircle.fourierBasis (T := 1)).orthonormal (m : ℤ) (n : ℤ),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      rw [hfm, AddCircle.fourierBasis_repr]
      have hpow : |r| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg r) hr.le
      have hnorm_le :
          ‖c m‖ ≤ ‖AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) m‖ := by
        dsimp only [c]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hpow
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    · have hfzero : (AddCircle.fourierBasis (T := 1)).repr f k = 0 := by
        rw [hinner, tsum_congr fun n ↦ ?_, tsum_zero]
        have hne : k ≠ (n : ℤ) := by omega
        rw [orthonormal_iff_ite.mp (AddCircle.fourierBasis (T := 1)).orthonormal k (n : ℤ),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      rw [hfzero, norm_zero, sq, mul_zero]
      positivity
  have hsum_f : Summable fun k : ℤ ↦ ‖(AddCircle.fourierBasis (T := 1)).repr f k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((AddCircle.fourierBasis (T := 1)).repr f)).summable (by norm_num)
  have hsum_x : Summable fun k : ℤ ↦
      ‖(AddCircle.fourierBasis (T := 1)).repr (x : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((AddCircle.fourierBasis (T := 1)).repr
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))).summable (by norm_num)
  have hnorm_f : ‖f‖ ^ 2 = ∑' k : ℤ, ‖(AddCircle.fourierBasis (T := 1)).repr f k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((AddCircle.fourierBasis (T := 1)).repr f)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hnorm_x : ‖x‖ ^ 2 =
      ∑' k : ℤ, ‖(AddCircle.fourierBasis (T := 1)).repr
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      ((AddCircle.fourierBasis (T := 1)).repr (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      Submodule.norm_coe] using h
  rw [hca_eq, hnorm_f, hnorm_x]
  exact hsum_f.tsum_le_tsum hrepr hsum_x

/-- For `|r| < 1` and any disk Carleson measure `ν` with constant `K`, the radial dilation
`z ↦ x.diskFunction (r * z)` satisfies the $H^2$ Carleson bound with `‖x‖ₑ ^ (2 : ℝ)` on the
right-hand side. -/
theorem lintegral_sq_diskFunction_radial_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν)
    (x : HardySpace) {r : ℝ} (hr : |r| < 1) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction ((r : ℂ) * z)‖ₑ ^ (2 : ℝ) ∂ν ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ ^ (2 : ℝ) := by
  have h1 := Complex.lintegral_sq_le_carleson_h2 hν (x.diffContOnCl_diskFunction_radial hr)
  rw [x.lintegral_sq_diskFunction_radial_eq_circleAverage hr] at h1
  have h2 : ENNReal.ofReal (Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r) ≤
      ‖x‖ₑ ^ (2 : ℝ) := by
    rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (x.circleAverage_norm_sq_diskFunction_le hr)
  exact h1.trans (mul_le_mul_right h2 _)

end RadialDilations

/-! ### 2. Carleson $H^2$ Embedding and $L^1$ / Complex-Measure Bilinear Bounds -/

section CarlesonBounds

/-- **Disk Carleson $H^2$ embedding for `TauCeti.HardySpace`**: for every disk Carleson measure
`ν` with constant `K` and every `x : TauCeti.HardySpace`, the $L^2(\nu)$ integral of
`x.diskFunction` over `Metric.ball (0 : ℂ) 1` is bounded by `Complex.diskCarlesonConst * K`
times `‖x‖ₑ ^ (2 : ℝ)`. -/
theorem lintegral_sq_diskFunction_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x : HardySpace) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ ^ (2 : ℝ) ∂ν ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ ^ (2 : ℝ) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_abs : ∀ n : ℕ, |r n| < 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge2
    rw [abs_lt]
    dsimp only [r]
    constructor <;> linarith
  let f : ℕ → ℂ → ℝ≥0∞ := fun n z ↦ ‖x.diskFunction ((r n : ℂ) * z)‖ₑ ^ (2 : ℝ)
  have hf_meas : ∀ n : ℕ, AEMeasurable (f n) (ν.restrict (Metric.ball (0 : ℂ) 1)) := fun n ↦ by
    have hdiff := x.diffContOnCl_diskFunction_radial (hr_abs n)
    have hcont : ContinuousOn (fun z : ℂ ↦ x.diskFunction ((r n : ℂ) * z))
        (Metric.ball (0 : ℂ) 1) :=
      hdiff.continuousOn.mono subset_closure
    exact (hcont.aestronglyMeasurable measurableSet_ball).eNorm.pow_const 2
  have hlim_r : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [r, sub_zero] using tendsto_const_nhds.sub h0
  have hlim_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ f n z) atTop (𝓝 (‖x.diskFunction z‖ₑ ^ (2 : ℝ))) := by
    intro z hz
    have harg : Tendsto (fun n ↦ (r n : ℂ) * z) atTop (𝓝 z) := by
      have h1 : Tendsto (fun n ↦ (r n : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp hlim_r
      simpa only [one_mul] using h1.mul_const z
    have hcont : ContinuousAt x.diskFunction z :=
      x.continuousOn_diskFunction.continuousAt (isOpen_ball.mem_nhds hz)
    have hval : Tendsto (fun n ↦ x.diskFunction ((r n : ℂ) * z)) atTop (𝓝 (x.diskFunction z)) :=
      hcont.tendsto.comp harg
    have hen : Tendsto (fun n ↦ ‖x.diskFunction ((r n : ℂ) * z)‖ₑ) atTop (𝓝 ‖x.diskFunction z‖ₑ) :=
      (continuous_eNorm.tendsto (x.diskFunction z)).comp hval
    have hpow := ENNReal.Tendsto.pow hen (n := 2)
    simpa only [f, ENNReal.rpow_two] using hpow
  have hliminf_ae : ∀ᵐ z ∂(ν.restrict (Metric.ball (0 : ℂ) 1)),
      ‖x.diskFunction z‖ₑ ^ (2 : ℝ) ≤ Filter.liminf (fun n ↦ f n z) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact le_of_eq (hlim_pt z hz).liminf_eq.symm
  have hfatou := MeasureTheory.lintegral_liminf_le' (u := atTop)
    (μ := ν.restrict (Metric.ball (0 : ℂ) 1)) hf_meas
  have hbound : Filter.liminf
      (fun n ↦ ∫⁻ z in Metric.ball (0 : ℂ) 1, f n z ∂ν) atTop ≤
        (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ ^ (2 : ℝ) := by
    refine (Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
      x.lintegral_sq_diskFunction_radial_le_of_isDiskCarlesonWith hν (hr_abs n))
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq ?_
    exact Filter.liminf_const _
  exact (lintegral_mono_ae hliminf_ae).trans (hfatou.trans hbound)

/-- For any disk Carleson measure `ν`, `x.diskFunction` belongs to `L²(ν|_{B(0, 1)})`. -/
theorem memLp_two_diskFunction_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x : HardySpace) :
    MemLp x.diskFunction 2 (ν.restrict (Metric.ball (0 : ℂ) 1)) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (x.aestronglyMeasurable_diskFunction_ball ν)]
  simp only [ENNReal.toReal_ofNat]
  have hle := x.lintegral_sq_diskFunction_le_of_isDiskCarlesonWith hν
  have hfin : (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ ^ (2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      (ENNReal.rpow_lt_top_of_nonneg zero_le_two eNorm_ne_top)
  exact lt_of_le_of_lt hle hfin

/-- Explicit `eLpNorm` bound for `x.diskFunction` in `L²(ν|_{B(0, 1)})`. -/
theorem eLpNorm_two_diskFunction_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x : HardySpace) :
    eLpNorm x.diskFunction 2 (ν.restrict (Metric.ball (0 : ℂ) 1)) ≤
      ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) * ‖x‖ₑ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (x.aestronglyMeasurable_diskFunction_ball ν)]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
      ≤ ((Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (x.lintegral_sq_diskFunction_le_of_isDiskCarlesonWith hν)
          (by norm_num)
    _ = ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) *
          (‖x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) * ‖x‖ₑ := by
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-- **Cauchy–Schwarz Carleson $L^1(\nu)$ bound**: for any disk Carleson measure `ν` with constant
`K` and any `x y : TauCeti.HardySpace`, the integral of `‖x.diskFunction z‖ₑ * ‖y.diskFunction z‖ₑ`
over `Metric.ball (0 : ℂ) 1` is bounded by `Complex.diskCarlesonConst * K * ‖x‖ₑ * ‖y‖ₑ`. -/
theorem lintegral_mul_diskFunction_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x y : HardySpace) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ * ‖y.diskFunction z‖ₑ ∂ν ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ := by
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hx_meas : AEMeasurable (fun z : ℂ ↦ ‖x.diskFunction z‖ₑ)
      (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
    (x.aestronglyMeasurable_diskFunction_ball ν).eNorm
  have hy_meas : AEMeasurable (fun z : ℂ ↦ ‖y.diskFunction z‖ₑ)
      (ν.restrict (Metric.ball (0 : ℂ) 1)) :=
    (y.aestronglyMeasurable_diskFunction_ball ν).eNorm
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict (Metric.ball (0 : ℂ) 1))
    hpq hx_meas hy_meas
  have hx2 : (∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) * ‖x‖ₑ := by
    have h := x.eLpNorm_two_diskFunction_le_of_isDiskCarlesonWith hν
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (x.aestronglyMeasurable_diskFunction_ball ν), ENNReal.toReal_ofNat] at h
  have hy2 : (∫⁻ z in Metric.ball (0 : ℂ) 1, ‖y.diskFunction z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) * ‖y‖ₑ := by
    have h := y.eLpNorm_two_diskFunction_le_of_isDiskCarlesonWith hν
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (y.aestronglyMeasurable_diskFunction_ball ν), ENNReal.toReal_ofNat] at h
  calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ * ‖y.diskFunction z‖ₑ ∂ν
      ≤ (∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ z in Metric.ball (0 : ℂ) 1, ‖y.diskFunction z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        hholder
    _ ≤ (((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) * ‖x‖ₑ) *
          (((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) * ‖y‖ₑ) :=
        mul_le_mul' hx2 hy2
    _ = (((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ) *
          ((Complex.diskCarlesonConst : ℝ≥0∞) * K) ^ (1 / 2 : ℝ)) * ‖x‖ₑ * ‖y‖ₑ := by
        ring
    _ = (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]

/-- For any disk Carleson measure `ν`, the product `z ↦ x.diskFunction z * y.diskFunction z` is
integrable on `Metric.ball (0 : ℂ) 1` with respect to `ν`. -/
theorem integrableOn_mul_diskFunction_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x y : HardySpace) :
    IntegrableOn (fun z : ℂ ↦ x.diskFunction z * y.diskFunction z)
      (Metric.ball (0 : ℂ) 1) ν := by
  refine ⟨(x.aestronglyMeasurable_diskFunction_ball ν).mul
      (y.aestronglyMeasurable_diskFunction_ball ν), ?_⟩
  have hrewrite :
      (fun z : ℂ ↦ ‖x.diskFunction z * y.diskFunction z‖ₑ) =
      fun z : ℂ ↦ ‖x.diskFunction z‖ₑ * ‖y.diskFunction z‖ₑ := by
    ext z
    exact eNorm_mul _ _
  rw [HasFiniteIntegral, hrewrite]
  have hle := lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hν x y
  have hfin : (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) eNorm_lt_top) eNorm_lt_top
  exact lt_of_le_of_lt hle hfin

/-- For a complex Borel measure `σ` whose variation is disk Carleson, the product
`z ↦ x.diskFunction z * y.diskFunction z` is `σ`-integrable on `Metric.ball (0 : ℂ) 1`. -/
theorem vectorMeasure_integrableOn_mul_diskFunction_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    σ.IntegrableOn (fun z : ℂ ↦ x.diskFunction z * y.diskFunction z)
      (Metric.ball (0 : ℂ) 1) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_ball]
  exact integrableOn_mul_diskFunction_of_isDiskCarlesonWith hσ x y

private lemma enorm_setIntegral_ball_le_of_lintegral_enorm_le
    {σ : ComplexMeasure ℂ} {f : ℂ → ℂ} {C : ℝ≥0∞}
    (hf : ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ∂σ.variation ≤ C) :
    ‖∫ᵛ z in Metric.ball (0 : ℂ) 1, f z ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤ C := by
  have h1 := MeasureTheory.VectorMeasure.eNorm_setIntegral_le_lintegral_eNorm
    (μ := σ) (s := Metric.ball (0 : ℂ) 1) (B := ContinuousLinearMap.mul ℝ ℂ) (f := f)
  have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  exact h1.trans ((mul_le_mul' hmul_norm hf).trans_eq (one_mul _))

private lemma norm_setIntegral_ball_le_of_lintegral_enorm_le
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} {f : ℂ → ℂ} (x y : HardySpace)
    (hf : ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖f z‖ₑ ∂σ.variation ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ) :
    ‖∫ᵛ z in Metric.ball (0 : ℂ) 1, f z ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ ≤
      (Complex.diskCarlesonConst : ℝ) * K * ‖x‖ * ‖y‖ := by
  have hen := enorm_setIntegral_ball_le_of_lintegral_enorm_le hf
  have hrhs : (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ =
      ENNReal.ofReal ((Complex.diskCarlesonConst : ℝ) * K * ‖x‖ * ‖y‖) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (norm_nonneg _))]
  rw [← ofReal_norm, hrhs] at hen
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
      (norm_nonneg _)) (norm_nonneg _))).mp hen

/-- `ℝ≥0∞`-valued bilinear Carleson bound for `ComplexMeasure ℂ` set integrals on
`Metric.ball (0 : ℂ) 1`. -/
theorem enorm_setIntegral_mul_diskFunction_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    ‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * y.diskFunction z
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ :=
  enorm_setIntegral_ball_le_of_lintegral_enorm_le <| by
    simpa only [eNorm_mul] using lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hσ x y

/-- **Complex-measure bilinear Carleson bound**: for every `σ : ComplexMeasure ℂ` whose
total variation is disk Carleson with constant `K` and every `x y : TauCeti.HardySpace`,
`‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * y.diskFunction z ∂[mul ℝ ℂ; σ]‖ ≤
Complex.diskCarlesonConst * K * ‖x‖ * ‖y‖`. -/
theorem norm_setIntegral_mul_diskFunction_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    ‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * y.diskFunction z
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ ≤
      (Complex.diskCarlesonConst : ℝ) * K * ‖x‖ * ‖y‖ :=
  norm_setIntegral_ball_le_of_lintegral_enorm_le x y <| by
    simpa only [eNorm_mul] using lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hσ x y

end CarlesonBounds

/-! ### 3. Conjugation Involution and Conjugate-Disk Carleson Bounds -/

section ConjugateDisk

private noncomputable def lpConjFun (c : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ star (c n), memℓp_gen <| by
    simpa only [norm_star] using (lp.memℓp c).summable (by norm_num)⟩

private lemma enorm_star_eq (z : ℂ) : ‖star z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, norm_star, ofReal_norm]

private theorem norm_lpConjFun (c : lp (fun _ : ℕ ↦ ℂ) 2) : ‖lpConjFun c‖ = ‖c‖ := by
  have hsq : ‖lpConjFun c‖ ^ (2 : ℝ≥0∞).toReal = ‖c‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    simp [lpConjFun]
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two] at hsq
  have h2 := congrArg Real.sqrt hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2

/-- Conjugation involution `x ↦ x*` on `TauCeti.HardySpace` acting on Fourier coefficients by
`hardyBasis.repr (conj x) n = star (hardyBasis.repr x n)`, whose disk function satisfies
`(conj x).diskFunction z = star (x.diskFunction (star z))`. -/
def conj : HardySpace ≃ₗᵢ⋆[ℂ] HardySpace where
  toFun x := hardyBasis.repr.symm (lpConjFun (hardyBasis.repr x))
  invFun x := hardyBasis.repr.symm (lpConjFun (hardyBasis.repr x))
  left_inv x := by
    apply hardyBasis.repr.injective
    apply lp.ext
    funext n
    simp [lpConjFun]
  right_inv x := by
    apply hardyBasis.repr.injective
    apply lp.ext
    funext n
    simp [lpConjFun]
  map_add' x y := by
    apply hardyBasis.repr.injective
    apply lp.ext
    funext n
    simp [lpConjFun]
  map_smul' c x := by
    apply hardyBasis.repr.injective
    apply lp.ext
    funext n
    simp [lpConjFun, star_mul, mul_comm]
  norm_map' x := by
    change ‖hardyBasis.repr.symm (lpConjFun (hardyBasis.repr x))‖ = ‖x‖
    rw [hardyBasis.repr.symm.norm_map, norm_lpConjFun, hardyBasis.repr.norm_map]

/-- Definitional coordinate action of `TauCeti.HardySpace.conj` on the Hardy basis. -/
@[simp]
theorem hardyBasis_repr_conj (x : HardySpace) (n : ℕ) :
    hardyBasis.repr (conj x) n = star (hardyBasis.repr x n) := by
  change (hardyBasis.repr (hardyBasis.repr.symm (lpConjFun (hardyBasis.repr x)))) n =
    star (hardyBasis.repr x n)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- `TauCeti.HardySpace.conj` is an involution. -/
@[simp]
theorem conj_conj (x : HardySpace) : conj (conj x) = x :=
  conj.left_inv x

/-- The inverse of `TauCeti.HardySpace.conj` is itself. -/
@[simp]
theorem conj_symm : (conj : HardySpace ≃ₗᵢ⋆[ℂ] HardySpace).symm = conj :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- `TauCeti.HardySpace.conj` preserves extended norms. -/
theorem enorm_conj (x : HardySpace) : ‖conj x‖ₑ = ‖x‖ₑ :=
  conj.eNorm_map x

/-- The disk function of `conj x` satisfies `(conj x).diskFunction z = star (x.diskFunction
(star z))` for every `z : ℂ`. -/
@[simp]
theorem diskFunction_conj (x : HardySpace) (z : ℂ) :
    (conj x).diskFunction z = star (x.diskFunction (star z)) := by
  rw [diskFunction_def, diskFunction_def]
  have hstar : star (∑' n : ℕ,
      AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) (n : ℤ) * (star z) ^ n) =
      ∑' n : ℕ, star (AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
          1))) (n : ℤ) *
        (star z) ^ n) := by
    change Complex.conjCLE (∑' n : ℕ,
        AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
            1))) (n : ℤ) * (star z) ^ n) =
      ∑' n : ℕ, Complex.conjCLE
        (AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T :=
            1))) (n : ℤ) * (star z) ^ n)
    exact Complex.conjCLE.map_tsum
  rw [hstar]
  refine tsum_congr fun n ↦ ?_
  rw [← hardyBasis_repr, hardyBasis_repr_conj, hardyBasis_repr, star_mul, star_pow, star_star,
    mul_comm]

/-- Reflected disk Carleson $H^2$ bound for `z ↦ x.diskFunction (star z)`. -/
theorem lintegral_sq_diskFunction_comp_conj_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x : HardySpace) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction (star z)‖ₑ ^ (2 : ℝ) ∂ν ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ ^ (2 : ℝ) := by
  have h := (conj x).lintegral_sq_diskFunction_le_of_isDiskCarlesonWith hν
  simpa only [diskFunction_conj, enorm_conj, enorm_star_eq] using h

/-- Reflected Cauchy–Schwarz Carleson $L^1(\nu)$ bound for
`‖x.diskFunction z‖ₑ * ‖y.diskFunction (star z)‖ₑ`. -/
theorem lintegral_mul_diskFunction_comp_conj_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x y : HardySpace) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖x.diskFunction z‖ₑ * ‖y.diskFunction (star z)‖ₑ ∂ν ≤
      (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ := by
  have h := lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hν x (conj y)
  simpa only [diskFunction_conj, enorm_conj, enorm_star_eq] using h

/-- Reflected integrability of `z ↦ x.diskFunction z * y.diskFunction (star z)` on the open
unit disk against any disk Carleson measure `ν`. -/
theorem integrableOn_mul_diskFunction_comp_conj_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x y : HardySpace) :
    IntegrableOn (fun z : ℂ ↦ x.diskFunction z * y.diskFunction (star z))
      (Metric.ball (0 : ℂ) 1) ν := by
  have hconj : (fun z : ℂ ↦ x.diskFunction z * y.diskFunction (star z)) =
      fun z : ℂ ↦ x.diskFunction z * star ((conj y).diskFunction z) := by
    ext z
    simp only [diskFunction_conj, star_star]
  rw [hconj]
  refine ⟨(x.aestronglyMeasurable_diskFunction_ball ν).mul
      (continuous_star.comp_aestronglyMeasurable
        ((conj y).aestronglyMeasurable_diskFunction_ball ν)), ?_⟩
  have hrewrite :
      (fun z : ℂ ↦ ‖x.diskFunction z * star ((conj y).diskFunction z)‖ₑ) =
      fun z : ℂ ↦ ‖x.diskFunction z‖ₑ * ‖(conj y).diskFunction z‖ₑ := by
    ext z
    rw [eNorm_mul, enorm_star_eq]
  rw [HasFiniteIntegral, hrewrite]
  have hle := lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hν x (conj y)
  have hfin : (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖conj y‖ₑ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) eNorm_lt_top) eNorm_lt_top
  exact lt_of_le_of_lt hle hfin

/-- Reflected `ComplexMeasure` integrability of `z ↦ x.diskFunction z * y.diskFunction (star z)`
on `Metric.ball (0 : ℂ) 1`. -/
theorem vectorMeasure_integrableOn_mul_diskFunction_comp_conj_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    σ.IntegrableOn (fun z : ℂ ↦ x.diskFunction z * y.diskFunction (star z))
      (Metric.ball (0 : ℂ) 1) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_ball]
  exact integrableOn_mul_diskFunction_comp_conj_of_isDiskCarlesonWith hσ x y

/-- **Reflected complex-measure bilinear Carleson bound**: for every `σ : ComplexMeasure ℂ` whose
variation is disk Carleson with constant `K` and every `x y : TauCeti.HardySpace`,
`‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * y.diskFunction (star z) ∂[mul ℝ ℂ; σ]‖ ≤
Complex.diskCarlesonConst * K * ‖x‖ * ‖y‖`. -/
theorem norm_setIntegral_mul_diskFunction_comp_conj_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    ‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * y.diskFunction (star z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ ≤
      (Complex.diskCarlesonConst : ℝ) * K * ‖x‖ * ‖y‖ :=
  norm_setIntegral_ball_le_of_lintegral_enorm_le x y <| by
    simpa only [eNorm_mul] using
      lintegral_mul_diskFunction_comp_conj_le_of_isDiskCarlesonWith hσ x y

/-- Integrability of the sesquilinear Carleson pairing
`z ↦ x.diskFunction z * star (y.diskFunction z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem integrableOn_mul_conj_diskFunction_of_isDiskCarlesonWith
    {K : ℝ≥0} {ν : Measure ℂ} (hν : Complex.IsDiskCarlesonWith K ν) (x y : HardySpace) :
    IntegrableOn (fun z : ℂ ↦ x.diskFunction z * star (y.diskFunction z))
      (Metric.ball (0 : ℂ) 1) ν := by
  refine ⟨(x.aestronglyMeasurable_diskFunction_ball ν).mul
      (continuous_star.comp_aestronglyMeasurable
        (y.aestronglyMeasurable_diskFunction_ball ν)), ?_⟩
  have hrewrite :
      (fun z : ℂ ↦ ‖x.diskFunction z * star (y.diskFunction z)‖ₑ) =
      fun z : ℂ ↦ ‖x.diskFunction z‖ₑ * ‖y.diskFunction z‖ₑ := by
    ext z
    rw [eNorm_mul, enorm_star_eq]
  rw [HasFiniteIntegral, hrewrite]
  have hle := lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hν x y
  have hfin : (Complex.diskCarlesonConst : ℝ≥0∞) * K * ‖x‖ₑ * ‖y‖ₑ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) eNorm_lt_top) eNorm_lt_top
  exact lt_of_le_of_lt hle hfin

/-- `ComplexMeasure` integrability of `z ↦ x.diskFunction z * star (y.diskFunction z)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem vectorMeasure_integrableOn_mul_conj_diskFunction_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    σ.IntegrableOn (fun z : ℂ ↦ x.diskFunction z * star (y.diskFunction z))
      (Metric.ball (0 : ℂ) 1) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_ball]
  exact integrableOn_mul_conj_diskFunction_of_isDiskCarlesonWith hσ x y

/-- **Sesquilinear complex-measure Carleson bound**: for every `σ : ComplexMeasure ℂ` whose
variation is disk Carleson with constant `K` and every `x y : TauCeti.HardySpace`,
`‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * star (y.diskFunction z) ∂[mul ℝ ℂ; σ]‖ ≤
Complex.diskCarlesonConst * K * ‖x‖ * ‖y‖`. -/
theorem norm_setIntegral_mul_conj_diskFunction_le_of_isDiskCarlesonWith
    {K : ℝ≥0} {σ : ComplexMeasure ℂ} (hσ : Complex.IsDiskCarlesonWith K σ.variation)
    (x y : HardySpace) :
    ‖∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * star (y.diskFunction z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ ≤
      (Complex.diskCarlesonConst : ℝ) * K * ‖x‖ * ‖y‖ :=
  norm_setIntegral_ball_le_of_lintegral_enorm_le x y <| by
    simpa only [eNorm_mul, enorm_star_eq] using
      lintegral_mul_diskFunction_le_of_isDiskCarlesonWith hσ x y

end ConjugateDisk

/-! ### 4. Non-Vacuity Witness: Dirac Measure at the Origin -/

section NonVacuity

/-- Exact evaluation of the bilinear integral against `VectorMeasure.dirac (0 : ℂ) c` on the open
unit disk. -/
theorem setIntegral_mul_diskFunction_dirac_zero (x y : HardySpace) (c : ℂ) :
    ∫ᵛ z in Metric.ball (0 : ℂ) 1, x.diskFunction z * y.diskFunction z
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac (0 : ℂ) c] =
      x.diskFunction 0 * y.diskFunction 0 * c := by
  classical
  rw [MeasureTheory.VectorMeasure.setIntegral_dirac measurableSet_ball]
  simp only [mem_ball_self zero_lt_one, ↓reduceIte, ContinuousLinearMap.mul_apply']

/-- Concrete non-vacuity check on `x = y = hardyBasis 0` and `VectorMeasure.dirac (0 : ℂ) 1`. -/
theorem setIntegral_mul_diskFunction_dirac_zero_hardyBasis_zero :
    ∫ᵛ z in Metric.ball (0 : ℂ) 1,
        (hardyBasis 0).diskFunction z * (hardyBasis 0).diskFunction z
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac (0 : ℂ) (1 : ℂ)] = 1 := by
  rw [setIntegral_mul_diskFunction_dirac_zero, diskFunction_hardyBasis, pow_zero]
  ring

end NonVacuity

end TauCeti.HardySpace

namespace Complex

/-- Non-vacuity witness: the Dirac measure `Measure.dirac (0 : ℂ)` at the origin is a disk
Carleson measure with constant `1`. -/
theorem isDiskCarlesonWith_dirac_zero : IsDiskCarlesonWith 1 (Measure.dirac (0 : ℂ)) := by
  intro t h hh
  by_cases hbig : 1 / 2 < h
  · have huniv : ball t h = univ := ball_unitAddCircle_eq_univ t hbig
    have hvol : (volume : Measure UnitAddCircle) (ball t h) = 1 := by
      rw [huniv, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      exact measure_univ
    rw [hvol, ENNReal.coe_one, one_mul]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · have hnot : (0 : ℂ) ∉ diskCarlesonBox t h := by
      intro hz
      have h2 := hz.2.2
      simp only [norm_zero, sub_zero] at h2
      exact hbig (by linarith)
    have hsub : diskCarlesonBox t h ⊆ ({(0 : ℂ)} : Set ℂ)ᶜ := by
      intro z hz hmem
      rw [mem_singleton_iff] at hmem
      exact hnot (hmem ▸ hz)
    have hzero : Measure.dirac (0 : ℂ) (diskCarlesonBox t h) = 0 := by
      refine le_antisymm ?_ bot_le
      calc Measure.dirac (0 : ℂ) (diskCarlesonBox t h)
          ≤ Measure.dirac (0 : ℂ) ({(0 : ℂ)} : Set ℂ)ᶜ := measure_mono hsub
        _ = 0 := by simp [Measure.dirac_apply' _ (MeasurableSet.singleton _).compl]
    rw [hzero]
    exact bot_le

/-- Non-vacuity witness: for any `c : ℂ`, the variation of `VectorMeasure.dirac (0 : ℂ) c` is a
disk Carleson measure with constant `‖c‖₊`. -/
theorem isDiskCarlesonWith_variation_vectorMeasure_dirac_zero (c : ℂ) :
    IsDiskCarlesonWith ‖c‖₊ (VectorMeasure.dirac (0 : ℂ) c).variation := by
  intro t h hh
  rw [MeasureTheory.VectorMeasure.variation_dirac, smul_apply, smul_eq_mul, eNorm_eq_nnNorm]
  have h1 := isDiskCarlesonWith_dirac_zero t hh
  rw [ENNReal.coe_one, one_mul] at h1
  exact mul_le_mul_right h1 _

end Complex
