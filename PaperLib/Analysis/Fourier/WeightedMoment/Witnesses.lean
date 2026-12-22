/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedMoment.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Non-Vacuity and Sharpness Witnesses for Weighted $L^1$ Spaces

This module provides concrete intended-domain positive and negative witnesses for weighted $L^1$
moment spaces and $H^2 \cap L^2$ integrability:

1. **Positive Gaussian witness**: on any finite-dimensional real inner product space $E$ (and in
   particular on $\mathbb{R}$ and `EuclideanSpace ℝ (Fin n)`), the Gaussian
   `x ↦ Real.exp (-‖x‖ ^ 2)` belongs to `MemWeightedL1 γ` for every `γ ≥ 0`, with strictly
   positive weighted norm `0 < weightedL1Norm γ`.
2. **Negative Ikehata Remark 2.2 witness**: for `4 ≤ n`,
   `ikehataCriticalFun n x := (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + ‖x‖ ^ 2))⁻¹`
   on `EuclideanSpace ℝ (Fin n)` satisfies `MemLp (ikehataCriticalFun n) 2 volume` and
   `Integrable (fun x ↦ ‖x‖ ^ 4 * (ikehataCriticalFun n x) ^ 2) volume`, yet
   `¬ Integrable (ikehataCriticalFun n) volume` (and indeed non-integrability holds for all
   `1 ≤ n`).

## Main declarations

* `MeasureTheory.memWeightedL1_gaussian`, `MeasureTheory.weightedL1Norm_gaussian_pos`,
  `MeasureTheory.memWeightedL1_gaussian_real`, `MeasureTheory.weightedL1Norm_gaussian_real_pos`,
  `MeasureTheory.memWeightedL1_gaussian_euclideanSpace`,
  `MeasureTheory.weightedL1Norm_gaussian_euclideanSpace_pos`.
* `MeasureTheory.ikehataCriticalFun`, `MeasureTheory.ikehataCriticalFun_def`,
  `MeasureTheory.ikehataCriticalFun_pos`, `MeasureTheory.continuous_ikehataCriticalFun`,
  `MeasureTheory.integrable_norm_pow_four_mul_ikehataCriticalFun_sq`,
  `MeasureTheory.memLp_two_ikehataCriticalFun`,
  `MeasureTheory.not_integrable_ikehataCriticalFun`.

## References

* Ryo Ikehata, *L^{2}-blowup estimates of the plate equation*, arXiv:2112.07142 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set Filter
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Section 5A: Positive Gaussian Witness -/

section GaussianWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Positive Gaussian witness**: on any finite-dimensional real inner product space `E`,
the Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` belongs to `MemWeightedL1 γ` for every `γ ≥ 0`. -/
theorem memWeightedL1_gaussian {γ : ℝ} (hγ : 0 ≤ γ) :
    MemWeightedL1 γ (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) volume := by
  have hgauss_c : Integrable (fun x : E ↦
      Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : E), x⟫_ℝ : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
      (by norm_num) 0 0
  have hgauss_r : Integrable (fun x : E ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) volume := by
    refine hgauss_c.norm.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [zero_mul, add_zero,
      show -(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-(1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_ofReal]
  let k : ℕ := Nat.ceil (γ / 2)
  have hk_ge : γ ≤ 2 * (k : ℝ) := by
    have hceil : γ / 2 ≤ (k : ℝ) := Nat.le_ceil (γ / 2)
    linarith
  let C : ℝ := 1 + max 1 ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))
  have hcont : Continuous (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_norm.pow 2).neg
  have hmeas_w : AEStronglyMeasurable
      (fun x : E ↦ (1 + ‖x‖ ^ γ) * ‖Real.exp (-‖x‖ ^ 2)‖) volume :=
    ((continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr hγ)).mul
      hcont.norm).aestronglyMeasurable
  refine ⟨(hgauss_r.const_mul C).mono' hmeas_w (ae_of_all _ fun x ↦ ?_),
    hcont.aestronglyMeasurable⟩
  have hnn : 0 ≤ (1 + ‖x‖ ^ γ) * ‖Real.exp (-‖x‖ ^ 2)‖ := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_half : 1 ≤ Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    Real.one_le_exp (by positivity)
  have hpow_le :
      ‖x‖ ^ γ ≤ max 1 ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
        Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · calc ‖x‖ ^ γ ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx hγ
        _ ≤ max 1 ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * 1 := by
            rw [mul_one]; exact le_max_left _ _
        _ ≤ max 1 ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
              Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by gcongr
    · have hfac := Real.pow_div_factorial_le_exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) (by positivity) k
      have h2k : ‖x‖ ^ (2 * k) =
          ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
            (((1 / 2 : ℝ) * ‖x‖ ^ 2) ^ k / (Nat.factorial k : ℝ)) := by
        rw [mul_pow, pow_mul, div_pow, one_pow]
        have hk_ne : (Nat.factorial k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk_ne]
      have h1 : ‖x‖ ^ γ ≤ ‖x‖ ^ (2 * k) := by
        rw [← Real.rpow_natCast ‖x‖ (2 * k), Nat.cast_mul, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hx hk_ge
      calc ‖x‖ ^ γ ≤ ‖x‖ ^ (2 * k) := h1
        _ ≤ ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
              Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
            rw [h2k]
            gcongr
        _ ≤ max 1 ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) *
              Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
            gcongr
            exact le_max_right _ _
  have h1_le : 1 + ‖x‖ ^ γ ≤ C * Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    dsimp [C]
    linarith
  calc (1 + ‖x‖ ^ γ) * Real.exp (-‖x‖ ^ 2)
      ≤ (C * Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2)) * Real.exp (-‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le
    _ = C * (Real.exp ((1 / 2 : ℝ) * ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2)) := by ring
    _ = C * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Positivity of `weightedL1Norm γ` on the Gaussian `x ↦ Real.exp (-‖x‖ ^ 2)` for `γ ≥ 0`. -/
theorem weightedL1Norm_gaussian_pos {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < weightedL1Norm γ (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) volume := by
  rw [weightedL1Norm_def, integral_pos_iff_support_of_nonneg (fun x ↦ by positivity)
    (memWeightedL1_gaussian (E := E) hγ).1]
  have hsupp : Function.support (fun x : E ↦ (1 + ‖x‖ ^ γ) * ‖Real.exp (-‖x‖ ^ 2)‖) = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    have hpos : 0 < (1 + ‖x‖ ^ γ) * ‖Real.exp (-‖x‖ ^ 2)‖ := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_pos (by positivity) (Real.exp_pos _)
    exact hpos.ne'
  rw [hsupp]
  exact (isOpen_univ.measure_ne_zero (volume : Measure E) Set.univ_nonempty).bot_lt

/-- 1D specialization: `x ↦ Real.exp (-x ^ 2)` lies in `MemWeightedL1 γ` on `ℝ` for `γ ≥ 0`. -/
theorem memWeightedL1_gaussian_real {γ : ℝ} (hγ : 0 ≤ γ) :
    MemWeightedL1 γ (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
  simpa only [Real.norm_eq_abs, sq_abs] using memWeightedL1_gaussian (E := ℝ) hγ

/-- 1D specialization: `0 < weightedL1Norm γ (fun x : ℝ ↦ Real.exp (-x ^ 2))`. -/
theorem weightedL1Norm_gaussian_real_pos {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < weightedL1Norm γ (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
  simpa only [Real.norm_eq_abs, sq_abs] using weightedL1Norm_gaussian_pos (E := ℝ) hγ

/-- `n`-dimensional specialization on `EuclideanSpace ℝ (Fin n)`. -/
theorem memWeightedL1_gaussian_euclideanSpace (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    MemWeightedL1 γ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2)) volume :=
  memWeightedL1_gaussian hγ

/-- `n`-dimensional positivity on `EuclideanSpace ℝ (Fin n)`. -/
theorem weightedL1Norm_gaussian_euclideanSpace_pos (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < weightedL1Norm γ (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2)) volume :=
  weightedL1Norm_gaussian_pos hγ

end GaussianWitness

/-! ### Section 5B: Negative Ikehata Remark 2.2 Witness -/

section IkehataWitness

private lemma nontrivial_euclideanSpace_of_one_le_witness {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by simp⟩⟩

/-- The critical logarithmic-decay radial function on `EuclideanSpace ℝ (Fin n)`:
`ikehataCriticalFun n x = (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + ‖x‖ ^ 2))⁻¹`. -/
def ikehataCriticalFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + ‖x‖ ^ 2))⁻¹

/-- Definitional unfolding of `ikehataCriticalFun`. -/
theorem ikehataCriticalFun_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ikehataCriticalFun n x =
      (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + ‖x‖ ^ 2))⁻¹ :=
  rfl

/-- `ikehataCriticalFun n x` is strictly positive everywhere. -/
theorem ikehataCriticalFun_pos (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 < ikehataCriticalFun n x := by
  rw [ikehataCriticalFun_def]
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h2 : 1 < 2 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (inv_pos.mpr (Real.log_pos h2))

/-- `ikehataCriticalFun n` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_ikehataCriticalFun (n : ℕ) : Continuous (ikehataCriticalFun n) := by
  have hfun : ikehataCriticalFun n = fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + ‖x‖ ^ 2))⁻¹ :=
    funext (ikehataCriticalFun_def n)
  rw [hfun]
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖x‖)).ne'
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.log (2 + ‖x‖ ^ 2))⁻¹) := by
    refine (Real.continuousOn_log.comp_continuous
      (continuous_const.add (continuous_norm.pow 2) :
        Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖ ^ 2)
      fun x ↦ (add_pos_of_pos_of_nonneg zero_lt_two (sq_nonneg ‖x‖)).ne').inv₀ fun x ↦ ?_
    change Real.log (2 + ‖x‖ ^ 2) ≠ 0
    exact (Real.log_pos (by linarith [sq_nonneg ‖x‖])).ne'
  exact h1.mul h2

private lemma continuous_ikehata_radial (n : ℕ) :
    Continuous (fun r : ℝ ↦
      r ^ (n - 1) * ((1 + r ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + r ^ 2))⁻¹)) := by
  have h1 : Continuous (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(n : ℝ) / 2)) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun r ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r)).ne'
  have h2 : Continuous (fun r : ℝ ↦ (Real.log (2 + r ^ 2))⁻¹) := by
    refine (Real.continuousOn_log.comp_continuous
      (continuous_const.add (continuous_id.pow 2) : Continuous fun r : ℝ ↦ 2 + r ^ 2)
      fun r ↦ (add_pos_of_pos_of_nonneg zero_lt_two (sq_nonneg r)).ne').inv₀ fun r ↦ ?_
    change Real.log (2 + r ^ 2) ≠ 0
    exact (Real.log_pos (by linarith [sq_nonneg r])).ne'
  exact (continuous_id.pow (n - 1)).mul (h1.mul h2)

private lemma integrableOn_Ioi_inv_mul_log_sq :
    IntegrableOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹) (Ioi (Real.exp 1)) volume := by
  have hcont_Icc : ∀ k : ℕ, ContinuousOn (fun r : ℝ ↦ (r * (Real.log r) ^ 2)⁻¹)
      (Icc (Real.exp 1) (Real.exp 1 + k)) := fun k ↦ by
    have hlog : ContinuousOn Real.log (Icc (Real.exp 1) (Real.exp 1 + k)) :=
      Real.continuousOn_log.mono fun r hr ↦ ((Real.exp_pos 1).trans_le hr.1).ne'
    refine ContinuousOn.inv₀ (continuousOn_id.mul (hlog.pow 2)) fun r hr ↦ ?_
    have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hr.1
    exact mul_ne_zero ((Real.exp_pos 1).trans_le hr.1).ne'
      (pow_ne_zero 2 (Real.log_pos hr1).ne')
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := 1) (a := Real.exp 1)
    (b := fun k : ℕ ↦ Real.exp 1 + k) (l := atTop)
    (fun k ↦ ((hcont_Icc k).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (tendsto_atTop_mono (fun k : ℕ ↦ le_add_of_nonneg_left (Real.exp_pos 1).le)
      tendsto_natCast_atTop_atTop) ?_
  filter_upwards with k
  have hk : Real.exp 1 ≤ Real.exp 1 + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg k)
  have hderiv : ∀ r ∈ uIcc (Real.exp 1) (Real.exp 1 + k),
      HasDerivAt (fun s : ℝ ↦ -(Real.log s)⁻¹) (r * (Real.log r) ^ 2)⁻¹ r := fun r hr ↦ by
    rw [uIcc_of_le hk] at hr
    have hr_pos : 0 < r := (Real.exp_pos 1).trans_le hr.1
    have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hr.1
    have hlog_ne : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
    have hd := ((Real.hasDerivAt_log hr_pos.ne').inv hlog_ne).neg
    refine hd.congr_deriv ?_
    field_simp [hr_pos.ne', hlog_ne]
  have hcongr : ∫ r in (Real.exp 1)..(Real.exp 1 + k), ‖(r * (Real.log r) ^ 2)⁻¹‖ =
      ∫ r in (Real.exp 1)..(Real.exp 1 + k), (r * (Real.log r) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hk] at hr
    exact Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg ((Real.exp_pos 1).trans_le hr.1).le
      (sq_nonneg _)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_Icc k).intervalIntegrable_of_Icc hk)
  rw [hcongr, hftc, Real.log_exp, inv_one]
  have hlog_pos : 0 ≤ (Real.log (Real.exp 1 + k))⁻¹ := by
    refine inv_nonneg.mpr (Real.log_nonneg ?_)
    linarith [Real.one_le_exp zero_le_one, hk]
  linarith

/-- **Critical second-moment integrability**: for `4 ≤ n`,
`Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4 * (ikehataCriticalFun n x) ^ 2) volume`. -/
theorem integrable_norm_pow_four_mul_ikehataCriticalFun_sq {n : ℕ} (hn : 4 ≤ n) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 4 * (ikehataCriticalFun n x) ^ 2) volume := by
  have hnt := nontrivial_euclideanSpace_of_one_le_witness (by omega : 1 ≤ n)
  let g : ℝ → ℝ := fun r ↦
    r ^ 4 * ((1 + r ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + r ^ 2))⁻¹) ^ 2
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ g ‖x‖) :=
    (continuous_norm.pow 4).mul ((continuous_ikehataCriticalFun n).pow 2)
  have hnn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ g ‖x‖ := fun x ↦ by dsimp [g]; positivity
  have hlin : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g ‖x‖) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * g r) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g ‖x‖))
      (ENNReal.continuous_ofReal.comp hcont).measurable]
    have hinner : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
              ENNReal.ofReal (g ‖r • (u : EuclideanSpace ℝ (Fin n))‖)) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * g r) := fun u ↦ by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [finrank_euclideanSpace_fin, norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    simp_rw [hinner, lintegral_const, mul_comm]
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioi 0) volume := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 (Real.exp 1) ∪ Ici (Real.exp 1) := by
      ext r
      simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hr ↦ lt_or_ge r (Real.exp 1) |>.imp (fun h ↦ ⟨hr, h⟩) id,
        fun h ↦ h.elim And.left (lt_of_lt_of_le (Real.exp_pos 1))⟩
    rw [hsplit]
    have hg_cont : Continuous (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
      have h1 : Continuous (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(n : ℝ) / 2)) :=
        (continuous_const.add (continuous_id.pow 2)).rpow_const fun r ↦
          Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r)).ne'
      have h2 : Continuous (fun r : ℝ ↦ (Real.log (2 + r ^ 2))⁻¹) := by
        refine (Real.continuousOn_log.comp_continuous
          (continuous_const.add (continuous_id.pow 2) : Continuous fun r : ℝ ↦ 2 + r ^ 2)
          fun r ↦ (add_pos_of_pos_of_nonneg zero_lt_two (sq_nonneg r)).ne').inv₀ fun r ↦ ?_
        change Real.log (2 + r ^ 2) ≠ 0
        exact (Real.log_pos (by linarith [sq_nonneg r])).ne'
      exact (continuous_id.pow (n - 1)).mul ((continuous_id.pow 4).mul ((h1.mul h2).pow 2))
    refine IntegrableOn.union ?_ ?_
    · exact (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine (integrableOn_Ioi_inv_mul_log_sq.const_mul (1 / 4 : ℝ)).mono'
        hg_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : Real.exp 1 < r)
      have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hr
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hr_nn : 0 ≤ r ^ (n - 1) * g r := by dsimp [g]; positivity
      rw [Real.norm_of_nonneg hr_nn]
      have h1_le : r ^ 2 ≤ 1 + r ^ 2 := by linarith
      have hrpow_le : ((1 + r ^ 2) ^ (-(n : ℝ) / 2)) ^ 2 ≤ r ^ (-2 * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((1 + r ^ 2) ^ _),
          ← Real.rpow_mul (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r)).le,
          Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
        calc (1 + r ^ 2) ^ (-(n : ℝ))
            ≤ (r ^ 2) ^ (-(n : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) h1_le
                (neg_nonpos.mpr (Nat.cast_nonneg n))
          _ = r ^ (-2 * (n : ℝ)) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
              congr 1; push_cast; ring
      have hlog_ge : 2 * Real.log r ≤ Real.log (2 + r ^ 2) := by
        have h2 : r ^ 2 ≤ 2 + r ^ 2 := by linarith
        have hle := Real.log_le_log (sq_pos_of_pos hr0) h2
        rwa [Real.log_pow, Nat.cast_ofNat] at hle
      have hlog_sq_le : ((Real.log (2 + r ^ 2))⁻¹) ^ 2 ≤ (1 / 4 : ℝ) * ((Real.log r) ^ 2)⁻¹ := by
        have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
        have hinv : (Real.log (2 + r ^ 2))⁻¹ ≤ (2 * Real.log r)⁻¹ :=
          inv_anti₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hlogr_pos) hlog_ge
        calc ((Real.log (2 + r ^ 2))⁻¹) ^ 2
            ≤ ((2 * Real.log r)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (Real.log_nonneg (by linarith [sq_nonneg r]))) hinv 2
          _ = (1 / 4 : ℝ) * ((Real.log r) ^ 2)⁻¹ := by ring
      have hrad_pow : r ^ (n - 1) * r ^ 4 * r ^ (-2 * (n : ℝ)) ≤ r⁻¹ := by
        rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_natCast r 4, Nat.cast_sub (by omega),
          Nat.cast_one, Nat.cast_ofNat, ← Real.rpow_add hr0, ← Real.rpow_add hr0,
          ← Real.rpow_neg_one r]
        exact Real.rpow_le_rpow_of_exponent_le hr1.le (by
          have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      calc r ^ (n - 1) * g r
          = (r ^ (n - 1) * r ^ 4 * ((1 + r ^ 2) ^ (-(n : ℝ) / 2)) ^ 2) *
              ((Real.log (2 + r ^ 2))⁻¹) ^ 2 := by dsimp [g]; ring
        _ ≤ (r ^ (n - 1) * r ^ 4 * r ^ (-2 * (n : ℝ))) * ((1 / 4 : ℝ) * ((Real.log r) ^ 2)⁻¹) := by
            gcongr
        _ ≤ r⁻¹ * ((1 / 4 : ℝ) * ((Real.log r) ^ 2)⁻¹) := by gcongr
        _ = (1 / 4 : ℝ) * (r * (Real.log r) ^ 2)⁻¹ := by rw [mul_inv]; ring
  have hrad_lt_top : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * g r) ≠ ⊤ := by
    have hnn_r : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ r ^ (n - 1) * g r :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by dsimp [g]; positivity
    exact (lintegral_ofReal_ne_top_iff_integrable hrad_int.aestronglyMeasurable hnn_r).mpr hrad_int
  have hsph_ne_top : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ ⊤ := by
    rw [TauCeti.toSphere_volume_apply_univ]
    exact ENNReal.ofReal_ne_top
  have hfin : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g ‖x‖) ≠ ⊤ := by
    rw [hlin]
    exact ENNReal.mul_ne_top hsph_ne_top hrad_lt_top
  exact (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
    (ae_of_all _ hnn)).mp hfin

/-- **Critical $L^2$ membership**: for `4 ≤ n`,
`MemLp (ikehataCriticalFun n) 2 volume`. -/
theorem memLp_two_ikehataCriticalFun {n : ℕ} (hn : 4 ≤ n) :
    MemLp (ikehataCriticalFun n) 2 volume := by
  have hcont := continuous_ikehataCriticalFun n
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1
  have hB_int : Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦ (Real.log 2)⁻¹ ^ 2)
      volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have h4 := integrable_norm_pow_four_mul_ikehataCriticalFun_sq hn
  refine (hB_int.add h4).mono' (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hsq_nn : 0 ≤ (ikehataCriticalFun n x) ^ 2 := sq_nonneg _
  rw [Real.norm_of_nonneg hsq_nn, Pi.add_apply]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    have h1 : (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
    have hlog : Real.log 2 ≤ Real.log (2 + ‖x‖ ^ 2) :=
      Real.log_le_log (by norm_num) (by linarith [sq_nonneg ‖x‖])
    have hlog_inv : (Real.log (2 + ‖x‖ ^ 2))⁻¹ ≤ (Real.log 2)⁻¹ :=
      inv_anti₀ (Real.log_pos one_lt_two) hlog
    have hle : ikehataCriticalFun n x ≤ (Real.log 2)⁻¹ := by
      rw [ikehataCriticalFun_def]
      calc (1 + ‖x‖ ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + ‖x‖ ^ 2))⁻¹
          ≤ 1 * (Real.log 2)⁻¹ := by
            gcongr
            exact inv_nonneg.mpr (Real.log_nonneg (by linarith [sq_nonneg ‖x‖]))
        _ = (Real.log 2)⁻¹ := one_mul _
    have hsq_le : (ikehataCriticalFun n x) ^ 2 ≤ (Real.log 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (ikehataCriticalFun_pos n x).le hle 2
    linarith [show 0 ≤ ‖x‖ ^ 4 * (ikehataCriticalFun n x) ^ 2 by positivity]
  · rw [indicator_of_notMem hx]
    have hx1 : 1 < ‖x‖ := by
      simpa [B, mem_closedBall_zero_iff] using hx
    have hx4 : 1 ≤ ‖x‖ ^ 4 := one_le_pow₀ hx1.le
    calc (ikehataCriticalFun n x) ^ 2 = 1 * (ikehataCriticalFun n x) ^ 2 := (one_mul _).symm
      _ ≤ ‖x‖ ^ 4 * (ikehataCriticalFun n x) ^ 2 := by gcongr
      _ = 0 + ‖x‖ ^ 4 * (ikehataCriticalFun n x) ^ 2 := (zero_add _).symm

/-- **Critical non-integrability in $L^1$**: for `1 ≤ n` (in particular for `4 ≤ n`),
`¬ Integrable (ikehataCriticalFun n) volume`. -/
theorem not_integrable_ikehataCriticalFun {n : ℕ} (hn : 1 ≤ n) :
    ¬ Integrable (ikehataCriticalFun n) volume := by
  intro hint
  have hnt := nontrivial_euclideanSpace_of_one_le_witness hn
  let g : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(n : ℝ) / 2) * (Real.log (2 + r ^ 2))⁻¹
  have hlin : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (ikehataCriticalFun n x) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * g r) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (ikehataCriticalFun n x))
      (ENNReal.continuous_ofReal.comp (continuous_ikehataCriticalFun n)).measurable]
    have hinner : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
              ENNReal.ofReal (ikehataCriticalFun n (r • (u : EuclideanSpace ℝ (Fin n))))) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * g r) := fun u ↦ by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [finrank_euclideanSpace_fin, ikehataCriticalFun_def, norm_smul, norm_eq_of_mem_sphere u,
        mul_one, Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    simp_rw [hinner, lintegral_const, mul_comm]
  have hfin_lhs : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (ikehataCriticalFun n x) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (continuous_ikehataCriticalFun n).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (ikehataCriticalFun_pos n x).le)).mpr hint
  have hsph_pos : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hrad_ne_top : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * g r) ≠ ⊤ := by
    intro htop
    rw [hlin, htop, ENNReal.mul_top hsph_pos] at hfin_lhs
    exact hfin_lhs rfl
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioi 0) volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      (continuous_ikehata_radial n).aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        dsimp [g]
        exact mul_nonneg (pow_nonneg hr.le _)
          (mul_nonneg (Real.rpow_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r)).le _)
            (inv_nonneg.mpr (Real.log_nonneg (by linarith [sq_nonneg r])))))).mp hrad_ne_top
  let c : ℝ := 2 ^ (-(n : ℝ) / 2) / 3
  have hc_pos : 0 < c := by positivity
  have hinv_int : IntegrableOn (fun r : ℝ ↦ (r * Real.log r)⁻¹) (Ioi (Real.exp 1)) volume := by
    have hrad_exp : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Ioi (Real.exp 1)) volume :=
      hrad_int.mono_set (Ioi_subset_Ioi (Real.exp_pos 1).le)
    refine (hrad_exp.const_mul c⁻¹).mono'
      ((measurable_id.mul Real.measurable_log).inv.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : Real.exp 1 < r)
    have hr2 : 2 < r := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1).trans hr
    have hr0 : 0 < r := by linarith
    have hr1 : 1 < r := by linarith
    have hlog_pos : 0 < Real.log r := Real.log_pos hr1
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hr0.le hlog_pos.le))]
    have h1_le : 1 + r ^ 2 ≤ 2 * r ^ 2 := by nlinarith
    have hpow_ge : 2 ^ (-(n : ℝ) / 2) * r ^ (-(n : ℝ)) ≤ (1 + r ^ 2) ^ (-(n : ℝ) / 2) := by
      have hrp := Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg r))
        h1_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
      have hsq_pow : (r ^ 2) ^ (-(n : ℝ) / 2) = r ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
        push_cast
        rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring]
      rw [Real.mul_rpow (by norm_num) (sq_nonneg r), hsq_pow] at hrp
      exact hrp
    have hlog_le : Real.log (2 + r ^ 2) ≤ 3 * Real.log r := by
      have h23 : 2 + r ^ 2 ≤ r ^ 3 := by nlinarith
      have hle := Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_two (sq_nonneg r)) h23
      rwa [Real.log_pow, Nat.cast_ofNat] at hle
    have hlog_inv : (3 * Real.log r)⁻¹ ≤ (Real.log (2 + r ^ 2))⁻¹ :=
      inv_anti₀ (Real.log_pos (by linarith [sq_nonneg r])) hlog_le
    have hpow_eq : r ^ (n - 1) * r ^ (-(n : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_add hr0,
        show (n : ℝ) - 1 + -(n : ℝ) = -1 by ring, Real.rpow_neg_one]
    have hlow : c * (r * Real.log r)⁻¹ ≤ r ^ (n - 1) * g r := by
      calc c * (r * Real.log r)⁻¹
          = (r⁻¹ * (2 ^ (-(n : ℝ) / 2))) * (3 * Real.log r)⁻¹ := by
            dsimp [c]; rw [mul_inv]; ring
        _ = (r ^ (n - 1) * (2 ^ (-(n : ℝ) / 2) * r ^ (-(n : ℝ)))) * (3 * Real.log r)⁻¹ := by
            rw [← hpow_eq]; ring
        _ ≤ (r ^ (n - 1) * (1 + r ^ 2) ^ (-(n : ℝ) / 2)) * (Real.log (2 + r ^ 2))⁻¹ := by
            gcongr
        _ = r ^ (n - 1) * g r := by dsimp [g]; ring
    exact (le_inv_mul_iff₀ hc_pos).mpr hlow
  let M : ℝ := ∫ r in Ioi (Real.exp 1), (r * Real.log r)⁻¹
  let b : ℝ := Real.exp (Real.exp (max M 0 + 1))
  have hb_gt : Real.exp 1 < b := by
    rw [Real.exp_lt_exp, Real.one_lt_exp_iff]
    linarith [le_max_right M 0]
  have hlog_eval : ∫ r in (Real.exp 1)..b, (r * Real.log r)⁻¹ = max M 0 + 1 := by
    have hderiv : ∀ r ∈ uIcc (Real.exp 1) b,
        HasDerivAt (fun s : ℝ ↦ Real.log (Real.log s)) (r * Real.log r)⁻¹ r := fun r hr ↦ by
      rw [uIcc_of_le hb_gt.le] at hr
      have hr0 : 0 < r := (Real.exp_pos 1).trans_le hr.1
      have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hr.1
      have hlog_pos : 0 < Real.log r := Real.log_pos hr1
      have hd := (Real.hasDerivAt_log hlog_pos.ne').comp r (Real.hasDerivAt_log hr0.ne')
      refine hd.congr_deriv ?_
      rw [mul_inv, mul_comm]
    have hcont_b : ContinuousOn (fun r : ℝ ↦ (r * Real.log r)⁻¹) (Icc (Real.exp 1) b) := by
      refine ContinuousOn.inv₀ (continuousOn_id.mul (Real.continuousOn_log.mono fun r hr ↦
        ((Real.exp_pos 1).trans_le hr.1).ne')) fun r hr ↦ ?_
      have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hr.1
      exact mul_ne_zero ((Real.exp_pos 1).trans_le hr.1).ne' (Real.log_pos hr1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_b.intervalIntegrable_of_Icc hb_gt.le)]
    simp only [b, Real.log_exp, Real.log_one, sub_zero]
  have hle_M : ∫ r in (Real.exp 1)..b, (r * Real.log r)⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le hb_gt.le]
    refine setIntegral_mono_set hinv_int ?_ (ae_of_all _ fun r hr ↦ hr.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : Real.exp 1 < r)
    have hr1 : 1 < r := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hr
    exact inv_nonneg.mpr (mul_nonneg ((Real.exp_pos 1).trans hr).le (Real.log_pos hr1).le)
  linarith [le_max_left M 0]

end IkehataWitness

end MeasureTheory
