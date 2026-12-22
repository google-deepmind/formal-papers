/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import PaperLib.NumberTheory.LSeries.SelbergZeta.GreenKernel

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Fourier.Inversion

/-!
# Hyperbolic Radial Integration and Horocyclic–Abel Uniqueness

This module establishes the hyperbolic radial `lintegral` formula on `ℍ`,
$$
\int_{\mathbb{H}} f(d(i, w))\,d\mu(w) = 2\pi \int_1^\infty f(\mathrm{arccosh}\, u)\,du,
$$
and the resulting uniqueness theorem for the horocyclic (Selberg–Harish-Chandra) transform on
radial functions: any `h : ℝ → ℝ` continuous on `[0, ∞)` with `h(d(i, ·)) ∈ L¹(ℍ)`,
`h(d(i, ·)) (Im ·)^{1/2} ∈ L¹(ℍ)`, and vanishing horocyclic transform for all `t ∈ ℝ` vanishes
identically on `[0, ∞)`.

## Main Declarations

* `PaperLib.NumberTheory.SelbergZeta.lintegral_radial_upperHalfPlane`
* `PaperLib.NumberTheory.SelbergZeta.eq_zero_of_horocyclicTransform_eq_zero`

## References

* A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. **20** (1956), 47–87.
* D. A. Hejhal, *The Selberg Trace Formula for `PSL(2, ℝ)`*, Vol. 1, LNM **548**, Springer (1976),
  Ch. 1–2.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., GSM **53**, AMS (2002), §1.8–1.9.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Real Set UpperHalfPlane
open scoped ENNReal FourierTransform Convolution

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 3. Hyperbolic Radial `lintegral` Formula -/

private theorem measurable_arcosh : Measurable Real.arcosh :=
  Real.measurable_log.comp (by fun_prop)

private theorem integral_comp_add_right_Ioo (f : ℝ → ℝ) (a b c : ℝ) :
    ∫ x in Ioo a b, f (x + c) = ∫ x in Ioo (a + c) (b + c), f x := by
  have hmp := measurePreserving_add_right (volume : Measure ℝ) c
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Ioo (a + c) (b + c) = Ioo a b := by
    ext x; simp
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb (measurableEmbedding_addRight c) f (Ioo (a + c) (b + c))

private theorem dist_I_upperHalfPlaneOfProd {x y : ℝ} (hy : 0 < y) :
    dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y)) =
      Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y)) := by
  have h1 := UpperHalfPlane.cosh_dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))
  have hcosh : Real.cosh (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) =
      Real.cosh (Real.log y) + x ^ 2 / (2 * y) := by
    rw [h1, UpperHalfPlane.coe_I]
    have hre : (upperHalfPlaneOfProd (x, y)).re = x := upperHalfPlaneOfProd_re hy
    have him : (upperHalfPlaneOfProd (x, y)).im = y := upperHalfPlaneOfProd_im hy
    have hsq : dist Complex.I (upperHalfPlaneOfProd (x, y) : ℂ) ^ 2 = x ^ 2 + (y - 1) ^ 2 := by
      rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.I_re, UpperHalfPlane.coe_re, hre, zero_sub,
        Complex.sub_im, Complex.I_im, UpperHalfPlane.coe_im, him]
      ring
    rw [hsq, UpperHalfPlane.I_im, him, Real.cosh_eq, Real.exp_log hy, Real.exp_neg, Real.exp_log hy]
    field_simp [hy.ne']
    ring
  rw [← hcosh, Real.arcosh_cosh dist_nonneg]

private theorem integral_Ioo_inv_mul_sqrt_quadratic {u : ℝ} (hu : 1 < u) :
    ∫ y in Ioo (u - Real.sqrt (u ^ 2 - 1)) (u + Real.sqrt (u ^ 2 - 1)),
      (y * Real.sqrt (2 * u * y - y ^ 2 - 1))⁻¹ = Real.pi := by
  set A : ℝ := Real.sqrt (u ^ 2 - 1)
  have hA2 : A ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hA_pos : 0 < A := Real.sqrt_pos.2 (by nlinarith)
  have hlo_pos : 0 < u - A := by
    have : A < u := by nlinarith
    linarith
  have hprod : (u - A) * (u + A) = 1 := by nlinarith
  -- Change of variable `y = t⁻¹` on `Ioo (u - A) (u + A)`.
  have hinj : Set.InjOn (fun t : ℝ ↦ t⁻¹) (Ioo (u - A) (u + A)) := fun _ _ _ _ h ↦ inv_injective h
  have himg : (fun t : ℝ ↦ t⁻¹) '' Ioo (u - A) (u + A) = Ioo (u - A) (u + A) := by
    ext y
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht_pos : 0 < t := lt_trans hlo_pos ht1
      have h1 : (u + A)⁻¹ = u - A := inv_eq_of_mul_eq_one_right (by linarith)
      have h2 : (u - A)⁻¹ = u + A := inv_eq_of_mul_eq_one_right hprod
      exact ⟨by rw [← h1]; exact inv_strictAnti₀ (by linarith) ht2,
        by rw [← h2]; exact inv_strictAnti₀ hlo_pos ht1⟩
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y := lt_trans hlo_pos hy1
      refine ⟨y⁻¹, ?_, inv_inv y⟩
      have h1 : (u + A)⁻¹ = u - A := inv_eq_of_mul_eq_one_right (by linarith)
      have h2 : (u - A)⁻¹ = u + A := inv_eq_of_mul_eq_one_right hprod
      exact ⟨by rw [← h1]; exact inv_strictAnti₀ (by linarith) hy2,
        by rw [← h2]; exact inv_strictAnti₀ hlo_pos hy1⟩
  have hderiv : ∀ t ∈ Ioo (u - A) (u + A),
      HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(t ^ 2)⁻¹) (Ioo (u - A) (u + A)) t := fun t ht ↦
    (hasDerivAt_inv (lt_trans hlo_pos ht.1).ne').hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun y : ℝ ↦ (y * Real.sqrt (2 * u * y - y ^ 2 - 1))⁻¹)
  rw [himg] at hchg
  rw [hchg]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ |-(t ^ 2)⁻¹| • (t⁻¹ * Real.sqrt (2 * u * t⁻¹ - (t⁻¹) ^ 2 - 1))⁻¹)
      (fun t : ℝ ↦ (Real.sqrt (A ^ 2 - (t - u) ^ 2))⁻¹) (Ioo (u - A) (u + A)) := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hlo_pos ht.1
    dsimp only
    rw [smul_eq_mul, abs_neg, abs_of_pos (show 0 < (t ^ 2)⁻¹ from inv_pos.2 (sq_pos_of_pos ht_pos))]
    have hq_nonneg : 0 ≤ 2 * u * t - t ^ 2 - 1 := by nlinarith [ht.1, ht.2]
    have hq_eq : 2 * u * t⁻¹ - (t⁻¹) ^ 2 - 1 = (2 * u * t - t ^ 2 - 1) / t ^ 2 := by
      field_simp [ht_pos.ne']
      ring
    rw [hq_eq, Real.sqrt_div hq_nonneg, Real.sqrt_sq ht_pos.le]
    have hquad : 2 * u * t - t ^ 2 - 1 = A ^ 2 - (t - u) ^ 2 := by linarith
    rw [hquad]
    field_simp [ht_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hshift := integral_comp_add_right_Ioo
    (fun s : ℝ ↦ (Real.sqrt (A ^ 2 - (s - u) ^ 2))⁻¹) (-A) A u
  simp only [add_sub_cancel_right] at hshift
  have hlo : -A + u = u - A := by ring
  have hhi : A + u = u + A := by ring
  rw [hlo, hhi] at hshift
  rw [← hshift, integral_Ioo_inv_sqrt_sq_sub_sq hA_pos]

/-- **Hyperbolic radial `lintegral` formula**: for every measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ w : ℍ, f (dist I w) = ENNReal.ofReal (2 * π) * ∫⁻ u in Ioi 1, f (arccosh u)`. -/
theorem lintegral_radial_upperHalfPlane {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : ℍ, f (dist UpperHalfPlane.I w) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioi (1 : ℝ), f (Real.arcosh u) := by
  have hmeas_w : Measurable (fun w : ℍ ↦ f (dist UpperHalfPlane.I w)) :=
    hf.comp (continuous_const.dist continuous_id).measurable
  rw [lintegral_upperHalfPlane hmeas_w]
  -- Step 1: for each `y > 0`, rewrite the `x`-integral over `u ∈ Ioi (cosh (log y))`.
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      ∫⁻ x : ℝ, f (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) *
          ENNReal.ofReal (y ^ 2)⁻¹ =
        ∫⁻ u in Ioi (Real.cosh (Real.log y)),
          f (Real.arcosh u) *
            ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1))) := by
    intro y (hy : 0 < y)
    have heven :
        ∫⁻ x : ℝ, f (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) =
          2 * ∫⁻ x in Ioi (0 : ℝ), f (Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y))) := by
      have hcongr : ∀ x : ℝ, f (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) =
          f (Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y))) := fun x ↦ by
        rw [dist_I_upperHalfPlaneOfProd hy]
      simp_rw [hcongr]
      have hsplit := lintegral_add_compl (μ := (volume : Measure ℝ)) (fun x : ℝ ↦
        f (Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y))))
        (measurableSet_Ioi (a := (0 : ℝ)))
      rw [← hsplit]
      have hneg :
          ∫⁻ x in (Ioi (0 : ℝ))ᶜ, f (Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y))) =
            ∫⁻ x in Ioi (0 : ℝ), f (Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y))) := by
        have hIic : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
        rw [hIic, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hset : ((fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by
          ext x; simp
        have hmeas_g : Measurable (fun x : ℝ ↦
            (Iio (0 : ℝ)).indicator
              (fun x ↦ f (Real.arcosh (Real.cosh (Real.log y) + x ^ 2 / (2 * y)))) x) :=
          (hf.comp (measurable_arcosh.comp (by fun_prop))).indicator
            measurableSet_Iio
        rw [← lintegral_indicator measurableSet_Iio, ← hmp.lintegral_comp hmeas_g,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : 0 < x
        · have hx' : -x < 0 := neg_lt_zero.2 hx
          simp [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
            Set.indicator_of_mem (show -x ∈ Iio (0 : ℝ) from hx')]
        · have hx' : ¬(-x < 0) := by linarith
          simp [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
            Set.indicator_of_notMem (show -x ∉ Iio (0 : ℝ) from hx')]
      rw [hneg]; exact (two_mul _).symm
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, heven]
    -- Change of variable `φ(x) = cosh (log y) + x^2 / (2 * y)` on `Ioi 0`.
    set φ : ℝ → ℝ := fun x ↦ Real.cosh (Real.log y) + x ^ 2 / (2 * y)
    have hφ_inj : Set.InjOn φ (Ioi (0 : ℝ)) := by
      intro x1 (hx1 : 0 < x1) x2 (hx2 : 0 < x2) h
      have hsq : x1 ^ 2 = x2 ^ 2 := by
        have : x1 ^ 2 / (2 * y) = x2 ^ 2 / (2 * y) := by linarith
        exact (div_left_inj₀ (by positivity)).1 this
      nlinarith
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (Real.cosh (Real.log y)) := by
      ext u
      constructor
      · rintro ⟨x, (hx : 0 < x), rfl⟩
        change Real.cosh (Real.log y) < Real.cosh (Real.log y) + x ^ 2 / (2 * y)
        have : 0 < x ^ 2 / (2 * y) := by positivity
        linarith
      · intro (hu : Real.cosh (Real.log y) < u)
        refine ⟨Real.sqrt (2 * y * (u - Real.cosh (Real.log y))),
          Real.sqrt_pos.2 (by nlinarith), ?_⟩
        dsimp only [φ]
        rw [Real.sq_sqrt (by nlinarith)]
        field_simp [hy.ne']
        ring
    have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (x / y) (Ioi (0 : ℝ)) x := by
      intro x _
      have hd : HasDerivAt φ (0 + (2 * x) / (2 * y)) x :=
        (hasDerivAt_const x _).add (((hasDerivAt_pow 2 x).div_const (2 * y)).congr_deriv (by
          simp [pow_one]))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      field_simp [hy.ne']
      ring
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj
      (fun u : ℝ ↦ f (Real.arcosh u) *
        ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1))))
    rw [hφ_img] at hchg
    rw [hchg, mul_comm (2 : ℝ≥0∞), mul_assoc,
      ← lintegral_mul_const' _ _
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have h1 : 2 * φ x * y - y ^ 2 - 1 = x ^ 2 := by
      dsimp only [φ]
      rw [Real.cosh_eq, Real.exp_log hy, Real.exp_neg, Real.exp_log hy]
      field_simp [hy.ne']
      ring
    rw [h1, Real.sqrt_sq hx.le, abs_of_pos (div_pos hx hy)]
    rw [mul_comm (ENNReal.ofReal (x / y)), mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (y ^ 2)⁻¹ = ENNReal.ofReal (2 * (y ^ 2)⁻¹) := by
      rw [ENNReal.ofReal_mul (by positivity)]; simp
    rw [h2]
    congr 2
    field_simp [hy.ne', hx.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  -- Step 2: swap `(y, u)` via Tonelli on `Ioi 0 × Ioi 1`.
  have hrew2 : ∀ y ∈ Ioi (0 : ℝ),
      ∫⁻ u in Ioi (Real.cosh (Real.log y)),
          f (Real.arcosh u) *
            ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1))) =
        ∫⁻ u in Ioi (1 : ℝ),
          (Ioi (Real.cosh (Real.log y))).indicator
            (fun u ↦ f (Real.arcosh u) *
              ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))) u := by
    intro y _
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_eq_right.2 (Ioi_subset_Ioi (Real.one_le_cosh _))]
  rw [setLIntegral_congr_fun measurableSet_Ioi hrew2]
  have hmeas_swap : Measurable (fun p : ℝ × ℝ ↦
      if Real.cosh (Real.log p.1) < p.2 then
        f (Real.arcosh p.2) *
          ENNReal.ofReal (2 / (p.1 * Real.sqrt (2 * p.2 * p.1 - p.1 ^ 2 - 1)))
      else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (Real.continuous_cosh.measurable.comp
        (Real.measurable_log.comp measurable_fst)) measurable_snd
    · exact (hf.comp (measurable_arcosh.comp measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hite_eq : ∀ y u : ℝ,
      (Ioi (Real.cosh (Real.log y))).indicator
        (fun u ↦ f (Real.arcosh u) *
          ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))) u =
      if Real.cosh (Real.log y) < u then
        f (Real.arcosh u) *
          ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))
      else 0 := fun y u ↦ rfl
  simp_rw [hite_eq]
  rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
  -- Step 3: for each `u > 1`, the inner `y`-integral is `ENNReal.ofReal (2 * π) * f (arccosh u)`.
  have houter : ∀ u ∈ Ioi (1 : ℝ),
      ∫⁻ y in Ioi (0 : ℝ),
          (if Real.cosh (Real.log y) < u then
            f (Real.arcosh u) *
              ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))
          else 0) =
        ENNReal.ofReal (2 * Real.pi) * f (Real.arcosh u) := by
    intro u (hu : 1 < u)
    set A : ℝ := Real.sqrt (u ^ 2 - 1)
    have hA2 : A ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hA_pos : 0 < A := Real.sqrt_pos.2 (by nlinarith)
    have hlo_pos : 0 < u - A := by nlinarith
    have hcond : ∀ y ∈ Ioi (0 : ℝ),
        (Real.cosh (Real.log y) < u ↔ y ∈ Ioo (u - A) (u + A)) := by
      intro y (hy : 0 < y)
      rw [Real.cosh_eq, Real.exp_log hy, Real.exp_neg, Real.exp_log hy, Set.mem_Ioo]
      constructor
      · intro h
        have hq : (y - u) ^ 2 < A ^ 2 := by
          have : y + y⁻¹ < 2 * u := by linarith
          have hmul : y * (y + y⁻¹) < y * (2 * u) := mul_lt_mul_of_pos_left this hy
          rw [mul_add, mul_inv_cancel₀ hy.ne'] at hmul
          nlinarith
        have habs : |y - u| < A := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hA_pos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hq
        rw [abs_lt] at habs
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have hq : y ^ 2 + 1 < 2 * u * y := by nlinarith
        have hdiv : (y ^ 2 + 1) / (2 * y) < u := (div_lt_iff₀ (by positivity)).2 (by linarith)
        have heq : (y + y⁻¹) / 2 = (y ^ 2 + 1) / (2 * y) := by field_simp [hy.ne']
        linarith
    have hcongr_y : ∀ y ∈ Ioi (0 : ℝ),
        (if Real.cosh (Real.log y) < u then
          f (Real.arcosh u) *
            ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))
        else 0) =
        f (Real.arcosh u) *
          (Ioo (u - A) (u + A)).indicator
            (fun y ↦ ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))) y := by
      intro y hy
      by_cases h : Real.cosh (Real.log y) < u
      · simp [h, Set.indicator_of_mem ((hcond y hy).1 h)]
      · simp [h, Set.indicator_of_notMem (mt (hcond y hy).2 h)]
    have hmeas_ind : Measurable (fun y : ℝ ↦
        (Ioo (u - A) (u + A)).indicator
          (fun y ↦ ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)))) y) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioo
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_y,
      lintegral_const_mul _ hmeas_ind]
    have hsub : Ioo (u - A) (u + A) ⊆ Ioi (0 : ℝ) := fun y hy ↦ lt_trans hlo_pos hy.1
    rw [← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
      Set.inter_eq_right.2 hsub, lintegral_indicator measurableSet_Ioo]
    have hval :
        ∫⁻ y in Ioo (u - A) (u + A),
            ENNReal.ofReal (2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1))) =
          ENNReal.ofReal (2 * Real.pi) := by
      have hint_y : IntegrableOn (fun y : ℝ ↦ (y * Real.sqrt (2 * u * y - y ^ 2 - 1))⁻¹)
          (Ioo (u - A) (u + A)) := by
        -- Compare with `(u - A)⁻¹ * (Real.sqrt (A^2 - (y - u)^2))⁻¹`, which is integrable!
        have hint0 : IntegrableOn (fun s : ℝ ↦ (Real.sqrt (A ^ 2 - s ^ 2))⁻¹) (Ioo (-A) A) := by
          have hpos : ∀ s ∈ Ioo (-A) A, 0 ≤ (Real.sqrt (A ^ 2 - s ^ 2))⁻¹ :=
            fun _ _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)
          have hpi : ∫ s in Ioo (-A) A, (Real.sqrt (A ^ 2 - s ^ 2))⁻¹ = Real.pi :=
            integral_Ioo_inv_sqrt_sq_sub_sq hA_pos
          have h1 : IntegrableOn
              (fun s : ℝ ↦ Real.pi⁻¹ * (Real.sqrt (A ^ 2 - s ^ 2))⁻¹) (Ioo (-A) A) :=
            integrable_of_integral_eq_one
              (by rw [integral_const_mul, hpi, inv_mul_cancel₀ Real.pi_ne_zero])
          change Integrable _ _
          simpa only [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] using
            h1.const_mul Real.pi
        have hint_shift : IntegrableOn (fun y : ℝ ↦ (Real.sqrt (A ^ 2 - (y - u) ^ 2))⁻¹)
            (Ioo (u - A) (u + A)) := by
          have hmp := measurePreserving_add_right (volume : Measure ℝ) u
          have hpre : (fun x : ℝ ↦ x + u) ⁻¹' Ioo (u - A) (u + A) = Ioo (-A) A := by
            ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
          have hcomp := (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight u)
            (s := Ioo (u - A) (u + A))
            (f := fun y : ℝ ↦ (Real.sqrt (A ^ 2 - (y - u) ^ 2))⁻¹)).1
          rw [hpre] at hcomp
          exact hcomp (hint0.congr_fun (fun s _ ↦ by simp [Function.comp_apply]) measurableSet_Ioo)
        refine (hint_shift.const_mul (u - A)⁻¹).mono'
          ((by fun_prop : Measurable (fun y : ℝ ↦
            (y * Real.sqrt (2 * u * y - y ^ 2 - 1))⁻¹)).aestronglyMeasurable) ?_
        refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
        have hy_pos : 0 < y := lt_trans hlo_pos hy.1
        have hq : 2 * u * y - y ^ 2 - 1 = A ^ 2 - (y - u) ^ 2 := by linarith
        rw [Real.norm_of_nonneg (inv_nonneg.2 (mul_nonneg hy_pos.le (Real.sqrt_nonneg _))),
          hq, mul_inv]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hlo_pos hy.1.le)
          (inv_nonneg.2 (Real.sqrt_nonneg _))
      have h2eq : ∀ y : ℝ, 2 / (y * Real.sqrt (2 * u * y - y ^ 2 - 1)) =
          2 * (y * Real.sqrt (2 * u * y - y ^ 2 - 1))⁻¹ := fun y ↦ div_eq_mul_inv _ _
      simp_rw [h2eq]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_y.const_mul 2)
        ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦
          mul_nonneg zero_le_two (inv_nonneg.2 (mul_nonneg (lt_trans hlo_pos hy.1).le
            (Real.sqrt_nonneg _)))),
        integral_const_mul, integral_Ioo_inv_mul_sqrt_quadratic hu]
    rw [hval, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi houter,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### 4. 1D Fourier Uniqueness and Abel Inversion -/

/-- If `g : ℝ → ℂ` is integrable and its Fourier transform vanishes everywhere, then `g =ᵐ 0`. -/
private theorem ae_eq_zero_of_fourier_eq_zero {g : ℝ → ℂ} (hg : Integrable g)
    (hFg : ∀ ξ : ℝ, 𝓕 g ξ = 0) : ∀ᵐ r : ℝ, g r = 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
    fun φ hφ_diff hφ_supp ↦ ?_
  set ψ : ℝ → ℂ := fun x ↦ (φ (-x) : ℂ)
  have hψ_cont : Continuous ψ :=
    Complex.continuous_ofReal.comp (hφ_diff.continuous.comp continuous_neg)
  have hψ_supp : HasCompactSupport ψ := by
    have h1 : HasCompactSupport (fun x : ℝ ↦ φ (-x)) :=
      hφ_supp.comp_homeomorph (Homeomorph.neg ℝ)
    exact h1.comp_left Complex.ofReal_zero
  have hψ_int : Integrable ψ := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  set F : ℝ → ℂ := g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψ
  have hF_cont : Continuous F :=
    hψ_supp.continuous_convolution_right (L := ContinuousLinearMap.mul ℂ ℂ)
      hg.locallyIntegrable hψ_cont
  have hF_int : Integrable F := hg.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hψ_int
  have hFF : 𝓕 F = 0 := by
    ext ξ
    rw [Pi.zero_apply, Real.fourier_mul_convolution_eq hg hψ_int ξ, hFg ξ, zero_mul]
  have hF0 : F 0 = 0 := congrFun (hF_cont.eq_zero_of_fourier_eq_zero hF_int hFF) 0
  have heq : ∫ x : ℝ, φ x • g x = F 0 := by
    dsimp only [F, MeasureTheory.convolution_def, ψ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Complex.real_smul, mul_comm]
  rw [heq, hF0]

private theorem integral_Ioo_inv_sqrt_mul_sqrt {b u : ℝ} (hbu : b < u) :
    ∫ c in Ioo b u, (Real.sqrt (c - b) * Real.sqrt (u - c))⁻¹ = Real.pi := by
  set A : ℝ := (u - b) / 2
  set m : ℝ := (b + u) / 2
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hshift := integral_comp_add_right_Ioo
    (fun c : ℝ ↦ (Real.sqrt (c - b) * Real.sqrt (u - c))⁻¹) (-A) A m
  have hlo : -A + m = b := by ring
  have hhi : A + m = u := by ring
  rw [hlo, hhi] at hshift
  rw [← hshift, ← integral_Ioo_inv_sqrt_sq_sub_sq hA_pos]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 ≤ t + m - b := by linarith [ht.1]
  have h2 : 0 ≤ u - (t + m) := by linarith [ht.2]
  rw [← Real.sqrt_mul h1]
  congr 2
  dsimp only [A, m]
  ring

/-- **1D Abel inversion on `(1, ∞)`**: if `H : ℝ → ℝ` is continuous and integrable on `Ioi 1` and
`∫ u in Ioi c, H u / √(u - c) = 0` for a.e. `c ∈ Ioi 1`, then `H u = 0` for all `u > 1`. -/
private theorem eq_zero_of_abel_ae_eq_zero {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Ioi (1 : ℝ)))
    (hH_int : IntegrableOn H (Ioi (1 : ℝ)))
    (hAbel : ∀ᵐ c ∂(volume.restrict (Ioi (1 : ℝ))),
      ∫ u in Ioi c, H u / Real.sqrt (u - c) = 0) :
    ∀ u : ℝ, 1 < u → H u = 0 := by
  -- Step 1: for every `b > 1`, `∫ u in Ioi b, H u = 0` by Fubini with `(c - b)^{-1/2}`.
  have htail : ∀ b : ℝ, 1 < b → ∫ u in Ioi b, H u = 0 := by
    intro b hb
    set K : ℝ × ℝ → ℝ := fun p ↦
      if p.1 < p.2 then H p.2 / (Real.sqrt (p.1 - b) * Real.sqrt (p.2 - p.1)) else 0
    have hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi b)) :=
      (hH_int.mono_set (Ioi_subset_Ioi hb.le)).aestronglyMeasurable
    -- Check `K` is integrable on `Ioi b × Ioi b` via Tonelli.
    have hK_meas : AEStronglyMeasurable K
        ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi b))) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H p.2)
          ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi b))) :=
        hH_meas.comp_snd
      have h2 : Measurable (fun p : ℝ × ℝ ↦
          (Real.sqrt (p.1 - b) * Real.sqrt (p.2 - p.1))⁻¹) := by fun_prop
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          H p.2 / (Real.sqrt (p.1 - b) * Real.sqrt (p.2 - p.1)))
          ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi b))) :=
        (h1.mul h2.aestronglyMeasurable).congr (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
      exact (h3.indicator (measurableSet_lt measurable_fst measurable_snd)).congr
        (.of_forall fun p ↦ by simp [K, Set.indicator])
    have hK_int : Integrable K ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi b))) := by
      refine ⟨hK_meas, ?_⟩
      rw [hasFiniteIntegral_iff_norm,
        lintegral_prod_symm _
          (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hK_meas.norm).aemeasurable]
      have hinner : ∀ u ∈ Ioi b,
          ∫⁻ c in Ioi b, ENNReal.ofReal ‖K (c, u)‖ =
            ENNReal.ofReal (Real.pi * |H u|) := by
        intro u (hu : b < u)
        have hcongr_c : ∀ c ∈ Ioi b,
            ENNReal.ofReal ‖K (c, u)‖ =
              ENNReal.ofReal |H u| *
                (Ioo b u).indicator
                  (fun c ↦ ENNReal.ofReal (Real.sqrt (c - b) * Real.sqrt (u - c))⁻¹) c := by
          intro c (hc : b < c)
          by_cases hcu : c < u
          · have hmem : c ∈ Ioo b u := ⟨hc, hcu⟩
            simp only [K, hcu, ite_true, Set.indicator_of_mem hmem, Real.norm_eq_abs,
              div_eq_mul_inv, abs_mul, abs_inv,
              abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
              ENNReal.ofReal_mul (abs_nonneg _)]
          · simp [K, hcu]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_c,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
          Set.inter_eq_right.2 (fun c (hc : c ∈ Ioo b u) ↦ hc.1),
          lintegral_indicator measurableSet_Ioo]
        have hint_c : IntegrableOn (fun c : ℝ ↦ (Real.sqrt (c - b) * Real.sqrt (u - c))⁻¹)
            (Ioo b u) := by
          have hpi := integral_Ioo_inv_sqrt_mul_sqrt hu
          have h1 : IntegrableOn
              (fun c : ℝ ↦ Real.pi⁻¹ * (Real.sqrt (c - b) * Real.sqrt (u - c))⁻¹) (Ioo b u) :=
            integrable_of_integral_eq_one
              (by rw [integral_const_mul, hpi, inv_mul_cancel₀ Real.pi_ne_zero])
          change Integrable _ _
          simpa only [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] using
            h1.const_mul Real.pi
        rw [← ofReal_integral_eq_lintegral_ofReal hint_c
            (.of_forall fun _ ↦
              inv_nonneg.2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))),
          integral_Ioo_inv_sqrt_mul_sqrt hu, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      have hpi_mul : ∀ u : ℝ, ENNReal.ofReal (Real.pi * |H u|) =
          ENNReal.ofReal Real.pi * ENNReal.ofReal ‖H u‖ := fun u ↦ by
        rw [ENNReal.ofReal_mul Real.pi_pos.le, Real.norm_eq_abs]
      simp_rw [hpi_mul]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hasFiniteIntegral_iff_norm _).1
          (hH_int.mono_set (Ioi_subset_Ioi hb.le)).hasFiniteIntegral)
    -- Compute `∫ c in Ioi b, ∫ u in Ioi b, K (c, u) = 0` from `hAbel`.
    have hlhs : ∫ c in Ioi b, ∫ u in Ioi b, K (c, u) = 0 := by
      have hAbel_b : ∀ᵐ c ∂(volume.restrict (Ioi b)),
          ∫ u in Ioi c, H u / Real.sqrt (u - c) = 0 :=
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hb.le) hAbel
      have hzero : ∀ᵐ c ∂(volume.restrict (Ioi b)), ∫ u in Ioi b, K (c, u) = 0 := by
        filter_upwards [hAbel_b, ae_restrict_mem measurableSet_Ioi] with c hc (hcb : b < c)
        have hrew : ∀ u ∈ Ioi b, K (c, u) =
            (Real.sqrt (c - b))⁻¹ *
              (Ioi c).indicator (fun u ↦ H u / Real.sqrt (u - c)) u := by
          intro u _
          by_cases hcu : c < u
          · simp only [K, hcu, ite_true, Set.indicator_of_mem (show u ∈ Ioi c from hcu)]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
          · simp [K, hcu]
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
          ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
          Set.inter_eq_right.2 (Ioi_subset_Ioi hcb.le),
          integral_indicator measurableSet_Ioi, hc, mul_zero]
      rw [integral_congr_ae hzero, integral_zero]
    -- Compute `∫ u in Ioi b, ∫ c in Ioi b, K (c, u) = π * ∫ u in Ioi b, H u`.
    have hrhs : ∫ u in Ioi b, ∫ c in Ioi b, K (c, u) = Real.pi * ∫ u in Ioi b, H u := by
      have hinner : ∀ u ∈ Ioi b, ∫ c in Ioi b, K (c, u) = Real.pi * H u := by
        intro u (hu : b < u)
        have hrew : ∀ c ∈ Ioi b, K (c, u) =
            H u * (Ioo b u).indicator
              (fun c ↦ (Real.sqrt (c - b) * Real.sqrt (u - c))⁻¹) c := by
          intro c (hc : b < c)
          by_cases hcu : c < u
          · simp only [K, hcu, ite_true, Set.indicator_of_mem (show c ∈ Ioo b u from ⟨hc, hcu⟩),
              div_eq_mul_inv]
          · simp [K, hcu]
        rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul,
          ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
          Set.inter_eq_right.2 (fun c (hc : c ∈ Ioo b u) ↦ hc.1),
          integral_indicator measurableSet_Ioo, integral_Ioo_inv_sqrt_mul_sqrt hu, mul_comm]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    have hswap := MeasureTheory.integral_integral_swap (f := Function.curry K) hK_int
    dsimp only [Function.curry] at hswap
    rw [hlhs, hrhs] at hswap
    exact (mul_eq_zero.1 hswap.symm).resolve_left Real.pi_ne_zero
  -- Step 2: deduce `H u = 0` for all `u > 1` by continuity on `Ioi 1`.
  intro u₀ hu₀
  by_contra hne
  have hpos_or_neg : 0 < H u₀ ∨ H u₀ < 0 := lt_or_gt_of_ne (Ne.symm hne)
  have hinterval_zero : ∀ b₁ b₂ : ℝ, 1 < b₁ → b₁ < b₂ → ∫ u in Ioc b₁ b₂, H u = 0 := by
    intro b₁ b₂ hb₁ hb₁₂
    have hunion : Ioi b₁ = Ioc b₁ b₂ ∪ Ioi b₂ := (Ioc_union_Ioi_eq_Ioi hb₁₂.le).symm
    have hdisj : Disjoint (Ioc b₁ b₂) (Ioi b₂) := Set.Ioc_disjoint_Ioi_same
    have h1 := htail b₁ hb₁
    have h2 := htail b₂ (lt_trans hb₁ hb₁₂)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hH_int.mono_set (fun x hx ↦ lt_trans hb₁ hx.1))
      (hH_int.mono_set (Ioi_subset_Ioi (lt_trans hb₁ hb₁₂).le)), h2, add_zero] at h1
    exact h1
  rcases hpos_or_neg with hpos | hneg
  · have hcont := hH_cont.continuousAt (Ioi_mem_nhds hu₀)
    have hev := (hcont.eventually (Ioi_mem_nhds (half_lt_self hpos))).and (Ioi_mem_nhds hu₀)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set b₁ : ℝ := u₀ - δ / 2
    set b₂ : ℝ := u₀ + δ / 2
    have hb₁ : 1 < b₁ := (hδ (by
      rw [Real.dist_eq]; dsimp only [b₁]
      simp [abs_of_pos (half_pos hδ_pos)]; linarith)).2
    have hb₁₂ : b₁ < b₂ := by dsimp [b₁, b₂]; linarith
    have hge : ∀ u ∈ Ioc b₁ b₂, H u₀ / 2 ≤ H u := fun u hu ↦
      le_of_lt (hδ (by
        rw [Real.dist_eq, abs_lt]
        dsimp only [b₁, b₂] at hu; constructor <;> linarith [hu.1, hu.2])).1
    have hpos_int : 0 < ∫ u in Ioc b₁ b₂, H u := by
      have h1 : (H u₀ / 2) * (b₂ - b₁) ≤ ∫ u in Ioc b₁ b₂, H u := by
        have hconst : ∫ _ in Ioc b₁ b₂, (H u₀ / 2 : ℝ) = (H u₀ / 2) * (b₂ - b₁) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith),
            smul_eq_mul, mul_comm]
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (by simp))
          (hH_int.mono_set (fun x hx ↦ lt_trans hb₁ hx.1)) measurableSet_Ioc hge
      have hpos_prod : 0 < (H u₀ / 2) * (b₂ - b₁) := by nlinarith
      linarith
    linarith [hinterval_zero b₁ b₂ hb₁ hb₁₂]
  · have hcont := hH_cont.continuousAt (Ioi_mem_nhds hu₀)
    have hev := (hcont.eventually (Iio_mem_nhds (by linarith : H u₀ < H u₀ / 2))).and
      (Ioi_mem_nhds hu₀)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set b₁ : ℝ := u₀ - δ / 2
    set b₂ : ℝ := u₀ + δ / 2
    have hb₁ : 1 < b₁ := (hδ (by
      rw [Real.dist_eq]; dsimp only [b₁]
      simp [abs_of_pos (half_pos hδ_pos)]; linarith)).2
    have hb₁₂ : b₁ < b₂ := by dsimp [b₁, b₂]; linarith
    have hle : ∀ u ∈ Ioc b₁ b₂, H u ≤ H u₀ / 2 := fun u hu ↦
      le_of_lt (hδ (by
        rw [Real.dist_eq, abs_lt]
        dsimp only [b₁, b₂] at hu; constructor <;> linarith [hu.1, hu.2])).1
    have hneg_int : ∫ u in Ioc b₁ b₂, H u < 0 := by
      have h1 : ∫ u in Ioc b₁ b₂, H u ≤ (H u₀ / 2) * (b₂ - b₁) := by
        have hconst : ∫ _ in Ioc b₁ b₂, (H u₀ / 2 : ℝ) = (H u₀ / 2) * (b₂ - b₁) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith),
            smul_eq_mul, mul_comm]
        rw [← hconst]
        exact setIntegral_mono_on (hH_int.mono_set (fun x hx ↦ lt_trans hb₁ hx.1))
          (integrableOn_const (by simp)) measurableSet_Ioc hle
      have hneg_prod : (H u₀ / 2) * (b₂ - b₁) < 0 := by nlinarith
      linarith
    linarith [hinterval_zero b₁ b₂ hb₁ hb₁₂]

/-- **Radial uniqueness for the horocyclic transform**: if `h : ℝ → ℝ` is continuous on `[0, ∞)`,
integrable against `dμ` and against `im^(1/2) dμ`, and has vanishing horocyclic transform for all
`t : ℝ`, then `h ρ = 0` for all `ρ ≥ 0`. -/
theorem eq_zero_of_horocyclicTransform_eq_zero {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici (0 : ℝ)))
    (hh_int : Integrable (fun w : ℍ ↦ h (dist UpperHalfPlane.I w)))
    (hh_im_int : Integrable (fun w : ℍ ↦ h (dist UpperHalfPlane.I w) * w.im ^ (1 / 2 : ℝ)))
    (hHT : ∀ t : ℝ,
      ∫ w : ℍ, (h (dist UpperHalfPlane.I w) : ℂ) *
        (w.im : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) = 0) :
    ∀ ρ : ℝ, 0 ≤ ρ → h ρ = 0 := by
  have hh_meas : Measurable (fun ρ : ℝ ↦ if 0 ≤ ρ then h ρ else 0) :=
    hh_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici
  have hh_meas_w : Measurable (fun w : ℍ ↦ h (dist UpperHalfPlane.I w)) := by
    have heq : (fun w : ℍ ↦ h (dist UpperHalfPlane.I w)) =
        fun w : ℍ ↦ (fun ρ : ℝ ↦ if 0 ≤ ρ then h ρ else 0) (dist UpperHalfPlane.I w) := by
      ext w; simp [dist_nonneg]
    rw [heq]
    exact hh_meas.comp (continuous_const.dist continuous_id).measurable
  -- Step 1: `H u := h (arccosh u)` is continuous and integrable on `Ioi 1`.
  set H : ℝ → ℝ := fun u ↦ h (Real.arcosh u)
  have hH_cont : ContinuousOn H (Ioi (1 : ℝ)) :=
    hh_cont.comp (Real.continuousOn_arcosh.mono Ioi_subset_Ici_self)
      fun _ (hu : 1 < _) ↦ Real.arcosh_nonneg hu.le
  have hH_int : IntegrableOn H (Ioi (1 : ℝ)) := by
    refine ⟨(hH_cont.aestronglyMeasurable measurableSet_Ioi), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hrad := lintegral_radial_upperHalfPlane
      (f := fun ρ ↦ ENNReal.ofReal ‖if 0 ≤ ρ then h ρ else 0‖)
      (ENNReal.measurable_ofReal.comp hh_meas.norm)
    have hrad_lhs :
        ∫⁻ w : ℍ, ENNReal.ofReal
          ‖if 0 ≤ dist UpperHalfPlane.I w then h (dist UpperHalfPlane.I w) else 0‖ =
          ∫⁻ w : ℍ, ENNReal.ofReal ‖h (dist UpperHalfPlane.I w)‖ :=
      lintegral_congr fun w ↦ by simp [dist_nonneg]
    have hrad_rhs :
        ∫⁻ u in Ioi (1 : ℝ),
            ENNReal.ofReal ‖if 0 ≤ Real.arcosh u then h (Real.arcosh u) else 0‖ =
          ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal ‖H u‖ :=
      setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp [H, Real.arcosh_nonneg (le_of_lt ‹1 < u›)]
    rw [hrad_lhs, hrad_rhs] at hrad
    have hfin := (hasFiniteIntegral_iff_norm _).1 hh_int.hasFiniteIntegral
    rw [hrad] at hfin
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hfin
    exact lt_irrefl ⊤ hfin
  -- Step 2: form the horocyclic projection `g(r) = e^{-r/2} ∫ x, h(d(I, x + i e^r))`.
  have hF_real_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ *
        (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd p)) *
          (upperHalfPlaneOfProd p).im ^ (1 / 2 : ℝ)))
      (univ ×ˢ Ioi (0 : ℝ)) := by
    have h := integrable_upperHalfPlane_iff.1 hh_im_int
    simpa only [smul_eq_mul] using h
  set g : ℝ → ℂ := fun r ↦
    ((Real.exp (-r / 2) *
      ∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) : ℝ) : ℂ)
  have hmeas_xr : Measurable (fun p : ℝ × ℝ ↦
      h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (p.1, Real.exp p.2)))) :=
    hh_meas_w.comp (measurable_upperHalfPlaneOfProd.comp
      (measurable_fst.prodMk (Real.continuous_exp.measurable.comp measurable_snd)))
  have hg_meas : StronglyMeasurable g :=
    Complex.continuous_ofReal.comp_stronglyMeasurable
      ((Real.continuous_exp.comp (continuous_neg.div_const 2)).stronglyMeasurable.mul
        hmeas_xr.stronglyMeasurable.integral_prod_left)
  -- `g ∈ L¹(ℝ)` by changing variable `y = exp r` in `lintegral`.
  have hg_int : Integrable g := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle : ∀ r : ℝ,
        ENNReal.ofReal ‖g r‖ ≤
          (∫⁻ x : ℝ, ENNReal.ofReal
            ‖(Real.exp r ^ 2)⁻¹ *
              (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) *
              (upperHalfPlaneOfProd (x, Real.exp r)).im ^ (1 / 2 : ℝ))‖) *
            ENNReal.ofReal (Real.exp r) := by
      intro r
      have hrpos : 0 < Real.exp r := Real.exp_pos r
      calc ENNReal.ofReal ‖g r‖
          = ENNReal.ofReal (Real.exp (-r / 2) *
              |∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r)))|) := by
            simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)]
        _ ≤ ENNReal.ofReal (Real.exp (-r / 2)) *
              ∫⁻ x : ℝ, ENNReal.ofReal
                ‖h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r)))‖ := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            gcongr
            rw [← Real.norm_eq_abs, ofReal_norm]
            exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun _ ↦ (ofReal_norm _).symm)
        _ = (∫⁻ x : ℝ, ENNReal.ofReal
              ‖(Real.exp r ^ 2)⁻¹ *
                (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) *
                  (upperHalfPlaneOfProd (x, Real.exp r)).im ^ (1 / 2 : ℝ))‖) *
              ENNReal.ofReal (Real.exp r) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun x ↦ ?_
            rw [upperHalfPlaneOfProd_im hrpos, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (norm_nonneg _)]
            congr 1
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_pos (inv_pos.2 (sq_pos_of_pos hrpos)),
              abs_of_pos (rpow_pos_of_pos hrpos _), ← Real.exp_mul]
            rw [show r * (1 / 2 : ℝ) = r / 2 by ring]
            have hmul : Real.exp (-r / 2) = (Real.exp r ^ 2)⁻¹ * Real.exp (r / 2) * Real.exp r := by
              rw [sq, mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            rw [hmul]; ring
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun r _ ↦ (Real.hasDerivAt_exp r).hasDerivWithinAt) Real.exp_injective.injOn
      (fun y : ℝ ↦ ∫⁻ x : ℝ, ENNReal.ofReal
        ‖(y ^ 2)⁻¹ * (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) *
          (upperHalfPlaneOfProd (x, y)).im ^ (1 / 2 : ℝ))‖)
    rw [Set.image_univ, Real.range_exp, Measure.restrict_univ] at hchg
    have hchg' :
        ∫⁻ r : ℝ,
            (∫⁻ x : ℝ, ENNReal.ofReal
              ‖(Real.exp r ^ 2)⁻¹ *
                (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) *
                  (upperHalfPlaneOfProd (x, Real.exp r)).im ^ (1 / 2 : ℝ))‖) *
              ENNReal.ofReal (Real.exp r) =
          ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal
            ‖(y ^ 2)⁻¹ * (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) *
              (upperHalfPlaneOfProd (x, y)).im ^ (1 / 2 : ℝ))‖ := by
      rw [hchg]
      refine lintegral_congr fun r ↦ ?_
      rw [abs_of_pos (Real.exp_pos r), mul_comm]
    calc ∫⁻ r : ℝ, ENNReal.ofReal ‖g r‖
        ≤ ∫⁻ r : ℝ,
            (∫⁻ x : ℝ, ENNReal.ofReal
              ‖(Real.exp r ^ 2)⁻¹ *
                (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) *
                  (upperHalfPlaneOfProd (x, Real.exp r)).im ^ (1 / 2 : ℝ))‖) *
              ENNReal.ofReal (Real.exp r) := lintegral_mono hle
      _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal
            ‖(y ^ 2)⁻¹ * (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) *
              (upperHalfPlaneOfProd (x, y)).im ^ (1 / 2 : ℝ))‖ := hchg'
      _ < ⊤ := by
        have hfin := (hasFiniteIntegral_iff_norm _).1 hF_real_int.hasFiniteIntegral
        rw [show (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) =
            volume.prod (volume.restrict (Ioi (0 : ℝ))) by
              rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]] at hfin
        have hmeas_n : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
            ‖(p.2 ^ 2)⁻¹ * (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd p)) *
              (upperHalfPlaneOfProd p).im ^ (1 / 2 : ℝ))‖) :=
          ENNReal.measurable_ofReal.comp
            (((measurable_snd.pow_const 2).inv.mul
              ((hh_meas_w.comp measurable_upperHalfPlaneOfProd).mul
                ((UpperHalfPlane.continuous_im.measurable.comp
                  measurable_upperHalfPlaneOfProd).pow_const
                  (1 / 2 : ℝ)))).norm)
        rwa [lintegral_prod_symm _ hmeas_n.aemeasurable] at hfin
  -- Step 3: `𝓕 g ξ = 0` for all `ξ : ℝ` (matching `hHT (-2 * π * ξ)`).
  have hFg : ∀ ξ : ℝ, 𝓕 g ξ = 0 := by
    intro ξ
    set t : ℝ := -(2 * Real.pi * ξ)
    set c : ℂ := (1 / 2 : ℂ) + t * Complex.I
    have hcre : c.re = 1 / 2 := by simp [c]
    have hmeas_c : Measurable (fun w : ℍ ↦ (h (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c) :=
      (Complex.continuous_ofReal.measurable.comp hh_meas_w).mul
        ((Complex.continuous_ofReal.measurable.comp
          UpperHalfPlane.continuous_im.measurable).pow_const
          c)
    have hint_c : Integrable (fun w : ℍ ↦ (h (dist UpperHalfPlane.I w) : ℂ) * (w.im : ℂ) ^ c) := by
      refine hh_im_int.norm.mono' hmeas_c.aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos, hcre,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos w.im_pos _)]
    have hF_c_int : IntegrableOn
        (fun p : ℝ × ℝ ↦ ((p.2 ^ 2)⁻¹ : ℝ) •
          ((h (dist UpperHalfPlane.I (upperHalfPlaneOfProd p)) : ℂ) *
            ((upperHalfPlaneOfProd p).im : ℂ) ^ c))
        (univ ×ˢ Ioi (0 : ℝ)) := integrable_upperHalfPlane_iff.1 hint_c
    have h0 := hHT t
    rw [integral_upperHalfPlane hint_c] at h0
    have hF_y : ∀ y ∈ Ioi (0 : ℝ),
        ((y ^ 2)⁻¹ : ℝ) • ∫ x : ℝ,
            ((h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ) *
              ((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ c) =
          (((y : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) *
            ((∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℝ) : ℂ)) /
            (y : ℂ) := by
      intro y (hy : 0 < y)
      have hrew : (fun x : ℝ ↦
          ((h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ) *
            ((upperHalfPlaneOfProd (x, y)).im : ℂ) ^ c)) =
          fun x : ℝ ↦ (y : ℂ) ^ c *
            (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ) := by
        ext x
        rw [upperHalfPlaneOfProd_im hy]
        ring
      rw [hrew, integral_const_mul]
      have hof : ∫ x : ℝ, (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ) =
          ((∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℝ) : ℂ) := by
        by_cases hxint : Integrable (fun x : ℝ ↦
            h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))))
        · exact Complex.ofRealCLM.integral_comp_comm hxint
        · have hxintC : ¬Integrable (fun x : ℝ ↦
              (h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℂ)) := by
            intro hC
            exact hxint (hC.re.congr (.of_forall fun _ ↦ Complex.ofReal_re _))
          rw [integral_undef hxint, integral_undef hxintC, Complex.ofReal_zero]
      rw [hof]
      have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
      have hcpow : (y : ℂ) ^ c = (y : ℂ) * (y : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I) := by
        conv_lhs =>
          rw [show c = (1 : ℂ) + ((-1 / 2 : ℂ) + t * Complex.I) by dsimp only [c]; ring]
        rw [Complex.cpow_add _ _ hyne, Complex.cpow_one]
      rw [hcpow, Complex.real_smul]
      push_cast
      field_simp [hyne]
    rw [setIntegral_congr_fun measurableSet_Ioi hF_y] at h0
    have hsub := integral_Ioi_div_eq_integral_exp
      (f := fun y : ℝ ↦ ((y : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) *
        ((∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℝ) : ℂ))
    have hsub_eq :
        ∫ y in Ioi (0 : ℝ),
            (((y : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) *
              ((∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℝ) : ℂ)) /
              (y : ℂ) =
          ∫ r : ℝ, ((Real.exp r : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) *
            ((∫ x : ℝ,
              h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) : ℝ) : ℂ) := by
      have hcast : ∀ y : ℝ,
          (((y : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) *
            ((∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℝ) : ℂ)) /
            (y : ℂ) =
          y⁻¹ • (((y : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) *
            ((∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, y))) : ℝ) : ℂ)) := by
        intro y
        simp only [Complex.real_smul, Complex.ofReal_inv]
        ring
      simp_rw [hcast]
      exact hsub
    rw [hsub_eq] at h0
    rw [Real.fourier_real_eq]
    rw [← h0]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    dsimp only [g]
    have hexp : (Real.exp r : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I) =
        Complex.exp (↑(2 * Real.pi * -(r * ξ)) * Complex.I) * (Real.exp (-r / 2) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]),
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [t]
      push_cast
      ring
    rw [hexp]
    push_cast
    ring
  -- Step 4: by Fourier uniqueness, `g =ᵐ 0`, so the Abel transform of `H` vanishes a.e.
  have hg_ae : ∀ᵐ r : ℝ, g r = 0 := ae_eq_zero_of_fourier_eq_zero hg_int hFg
  have hAbel_r : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∫ u in Ioi (Real.cosh r), H u / Real.sqrt (u - Real.cosh r) = 0 := by
    have hg_pos : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), g r = 0 :=
      ae_restrict_of_ae hg_ae
    filter_upwards [hg_pos, ae_restrict_mem measurableSet_Ioi] with r hr (hr_pos : 0 < r)
    have hint_x_zero :
        ∫ x : ℝ, h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) = 0 := by
      have hre := congrArg Complex.re hr
      simp only [g, Complex.ofReal_re, Complex.zero_re] at hre
      exact (mul_eq_zero.1 hre).resolve_left (Real.exp_pos _).ne'
    -- Rewrite `∫ x : ℝ, h(dist I (x + i e^r))` as `√(2 e^r) * ∫ u > cosh r, H u / √(u - cosh r)`.
    have hcongr_x : ∀ x : ℝ,
        h (dist UpperHalfPlane.I (upperHalfPlaneOfProd (x, Real.exp r))) =
          H (Real.cosh r + x ^ 2 / (2 * Real.exp r)) := fun x ↦ by
      rw [dist_I_upperHalfPlaneOfProd (Real.exp_pos r), Real.log_exp]
    simp_rw [hcongr_x] at hint_x_zero
    -- Change variable `φ(x) = cosh r + x^2 / (2 exp r)` on `Ioi 0`.
    set y : ℝ := Real.exp r
    have hy : 0 < y := Real.exp_pos r
    set φ : ℝ → ℝ := fun x ↦ Real.cosh r + x ^ 2 / (2 * y)
    have hφ_inj : Set.InjOn φ (Ioi (0 : ℝ)) := by
      intro x1 (hx1 : 0 < x1) x2 (hx2 : 0 < x2) h12
      have hsq : x1 ^ 2 = x2 ^ 2 := by
        have : x1 ^ 2 / (2 * y) = x2 ^ 2 / (2 * y) := by linarith
        exact (div_left_inj₀ (by positivity)).1 this
      nlinarith
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (Real.cosh r) := by
      ext u
      constructor
      · rintro ⟨x, (hx : 0 < x), rfl⟩
        change Real.cosh r < Real.cosh r + x ^ 2 / (2 * y)
        have : 0 < x ^ 2 / (2 * y) := by positivity
        linarith
      · intro (hu : Real.cosh r < u)
        refine ⟨Real.sqrt (2 * y * (u - Real.cosh r)), Real.sqrt_pos.2 (by nlinarith), ?_⟩
        dsimp only [φ]
        rw [Real.sq_sqrt (by nlinarith)]
        field_simp [hy.ne']
        ring
    have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (x / y) (Ioi (0 : ℝ)) x := by
      intro x _
      have hd : HasDerivAt φ (0 + (2 * x) / (2 * y)) x :=
        (hasDerivAt_const x _).add (((hasDerivAt_pow 2 x).div_const (2 * y)).congr_deriv (by
          simp [pow_one]))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      field_simp [hy.ne']
      ring
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun u : ℝ ↦ H u / Real.sqrt (u - Real.cosh r))
    rw [hφ_img] at hchg
    have hrew_pos : ∀ x ∈ Ioi (0 : ℝ),
        |x / y| • (H (φ x) / Real.sqrt (φ x - Real.cosh r)) =
          Real.sqrt (2 / y) * H (φ x) := by
      intro x (hx : 0 < x)
      rw [smul_eq_mul, abs_of_pos (div_pos hx hy)]
      have hsub : φ x - Real.cosh r = x ^ 2 / (2 * y) := by dsimp only [φ]; ring
      rw [hsub, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx.le, Real.sqrt_div zero_le_two]
      have hsqy : Real.sqrt (2 * y) = Real.sqrt 2 * Real.sqrt y := Real.sqrt_mul zero_le_two y
      have hsy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
      rw [hsqy]
      have hy_eq : y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy.le).symm
      conv_lhs => rw [hy_eq]
      field_simp [hx.ne', hsy_ne, hsq2_ne]
      rw [Real.sqrt_sq (Real.sqrt_nonneg y)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrew_pos, integral_const_mul] at hchg
    -- Split `∫ x : ℝ, H (φ x)` into `Ioi 0` and `(Ioi 0)ᶜ` by evenness.
    have heven_int : ∫ x : ℝ, H (φ x) = 2 * ∫ x in Ioi (0 : ℝ), H (φ x) := by
      by_cases hint_pos : IntegrableOn (fun x : ℝ ↦ H (φ x)) (Ioi (0 : ℝ))
      · have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
        have hneg_int : IntegrableOn (fun x : ℝ ↦ H (φ x)) (Ioi (0 : ℝ))ᶜ := by
          rw [Set.compl_Ioi, integrableOn_Iic_iff_integrableOn_Iio]
          have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
            (s := Iio (0 : ℝ)) (f := fun x : ℝ ↦ H (φ x))).1
          rw [hpre] at hcomp
          exact hcomp (hint_pos.congr_fun (fun x _ ↦ by simp [Function.comp_apply, φ])
            measurableSet_Ioi)
        have hfull : Integrable (fun x : ℝ ↦ H (φ x)) :=
          (integrableOn_union.2 ⟨hint_pos, hneg_int⟩).congr_set_ae
            (by rw [Set.union_compl_self]) |> fun h ↦ by simpa [integrableOn_univ] using h
        rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hfull]
        have hneg_eq : ∫ x in (Ioi (0 : ℝ))ᶜ, H (φ x) = ∫ x in Ioi (0 : ℝ), H (φ x) := by
          rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio]
          have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun x : ℝ ↦ H (φ x)) (Iio (0 : ℝ))
          rw [hpre] at h1
          rw [← h1]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [φ]
        rw [hneg_eq, two_mul]
      · have hnot_full : ¬Integrable (fun x : ℝ ↦ H (φ x)) := fun h ↦ hint_pos h.integrableOn
        rw [integral_undef hnot_full, integral_undef hint_pos, mul_zero]
    rw [heven_int] at hint_x_zero
    have hpos_zero : ∫ x in Ioi (0 : ℝ), H (φ x) = 0 :=
      (mul_eq_zero.1 hint_x_zero).resolve_left two_ne_zero
    rw [hchg, hpos_zero, mul_zero]
  -- Push forward `hAbel_r` along `cosh : Ioi 0 → Ioi 1`.
  have hAbel : ∀ᵐ c ∂(volume.restrict (Ioi (1 : ℝ))),
      ∫ u in Ioi c, H u / Real.sqrt (u - c) = 0 := by
    have hH_m : Measurable (fun u : ℝ ↦ if 1 < u then H u else 0) :=
      hH_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioi
    have hmeas_cu : Measurable (fun p : ℝ × ℝ ↦
        (Ioi p.1).indicator (fun u ↦ (if 1 < u then H u else 0) / Real.sqrt (u - p.1)) p.2) := by
      refine Measurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
      exact (hH_m.comp measurable_snd).div
        (Real.continuous_sqrt.measurable.comp (measurable_snd.sub measurable_fst))
    set F : ℝ → ℝ := fun c ↦
      ∫ u : ℝ, (Ioi c).indicator (fun u ↦ (if 1 < u then H u else 0) / Real.sqrt (u - c)) u
    have hF_meas : Measurable F := hmeas_cu.stronglyMeasurable.integral_prod_right.measurable
    have hF_eq : ∀ c : ℝ, 1 < c → F c = ∫ u in Ioi c, H u / Real.sqrt (u - c) := by
      intro c hc
      dsimp only [F]
      rw [integral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : c < u) ↦ ?_
      simp [lt_trans hc hu]
    set S₁ : Set ℝ := Ioi (1 : ℝ) ∩ {c : ℝ | F c ≠ 0}
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_Ioi.inter ((measurableSet_singleton (0 : ℝ)).compl.preimage hF_meas)
    have hcosh_img : Real.cosh '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
      ext c
      constructor
      · rintro ⟨r, (hr : 0 < r), rfl⟩
        exact Real.one_lt_cosh.2 hr.ne'
      · intro (hc : 1 < c)
        exact ⟨Real.arcosh c, Real.arcosh_pos hc, Real.cosh_arcosh hc.le⟩
    have hcosh_inj : Set.InjOn Real.cosh (Ioi (0 : ℝ)) := by
      intro r1 (hr1 : 0 < r1) r2 (hr2 : 0 < r2) h12
      have h1 := Real.arcosh_cosh hr1.le
      have h2 := Real.arcosh_cosh hr2.le
      rw [← h1, ← h2, h12]
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun r _ ↦ (Real.hasDerivAt_cosh r).hasDerivWithinAt) hcosh_inj
      (Set.indicator S₁ 1)
    rw [hcosh_img, lintegral_indicator_one hS₁_meas] at hchg
    have hS₁_zero : (volume.restrict (Ioi (1 : ℝ))) S₁ = 0 := by
      rw [hchg]
      have hae0 :
          (fun r : ℝ ↦ ENNReal.ofReal |Real.sinh r| *
            Set.indicator S₁ 1 (Real.cosh r)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
            0 := by
        filter_upwards [hAbel_r, ae_restrict_mem measurableSet_Ioi] with r hr (hr_pos : 0 < r)
        have hnot : Real.cosh r ∉ S₁ := by
          rintro ⟨hc, hne⟩
          exact hne (by rw [hF_eq _ hc]; exact hr)
        simp [Set.indicator_of_notMem hnot]
      rw [lintegral_congr_ae hae0]; simp
    rw [ae_iff]
    have hsub : {c : ℝ | ¬∫ u in Ioi c, H u / Real.sqrt (u - c) = 0} ∩ Ioi (1 : ℝ) ⊆ S₁ := by
      rintro c ⟨hne, hc⟩
      exact ⟨hc, by simp only [Set.mem_ofPred_eq]; rwa [hF_eq c hc]⟩
    have hmeas_eq :
        (volume.restrict (Ioi (1 : ℝ))) {c : ℝ | ¬∫ u in Ioi c, H u / Real.sqrt (u - c) = 0} =
          (volume.restrict (Ioi (1 : ℝ)))
            ({c : ℝ | ¬∫ u in Ioi c, H u / Real.sqrt (u - c) = 0} ∩ Ioi (1 : ℝ)) := by
      rw [Measure.restrict_apply' measurableSet_Ioi,
        Measure.restrict_apply' measurableSet_Ioi, Set.inter_assoc, Set.inter_self]
    rw [hmeas_eq]
    exact measure_mono_null hsub hS₁_zero
  -- Step 5: apply 1D Abel inversion on `(1, ∞)`, then extend to `ρ = 0` by continuity.
  have hH_zero := eq_zero_of_abel_ae_eq_zero hH_cont hH_int hAbel
  intro ρ hρ
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hlim : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) :=
      (hh_cont.continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)).mono Ioi_subset_Ici_self
    have hlim0 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
        have hc := hH_zero (Real.cosh r) (Real.one_lt_cosh.2 hr.ne')
        simpa [H, Real.arcosh_cosh hr.le] using hc.symm)
    exact tendsto_nhds_unique hlim hlim0
  · have hc := hH_zero (Real.cosh ρ) (Real.one_lt_cosh.2 hρ_pos.ne')
    simpa [H, Real.arcosh_cosh hρ_pos.le] using hc


end PaperLib.NumberTheory.SelbergZeta
