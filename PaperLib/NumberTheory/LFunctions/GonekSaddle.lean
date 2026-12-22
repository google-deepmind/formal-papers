module

public import PaperLib.NumberTheory.LFunctions.GonekKernel

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper

/-!
# Near-Saddle Amplitude Replacement and Fresnel Stationary-Phase Bounds

This module proves the two near-saddle estimates needed for Gonek's oscillatory functional-factor
integral (`PaperLib.NumberTheory.LFunctions.GonekIntegral`):

1. **Amplitude replacement (`RiemannZeta.norm_integral_amp_sub_exp_phase_le`)**:
   using `(t / (2 * π)) ^ (c - 1 / 2) - (t₀ / (2 * π)) ^ (c - 1 / 2) =
   (c - 1 / 2) * log (t / t₀) * (t₀ / (2 * π)) ^ (c - 1 / 2) *
   ∫ θ in 0..1, (t / t₀) ^ ((c - 1 / 2) * θ)`,
   integrating by parts replaces the variable amplitude `gonekAmp c t` by `gonekAmp c t₀` on
   `[t₀ / 2, β]` (`β ≤ 3 * t₀ / 2`) with error `O(t₀ ^ (c - 1 / 2))`.
2. **Fresnel stationary-phase evaluation (`RiemannZeta.norm_saddle_piece_le`)**:
   introducing the smooth symmetric saddle coordinate `saddlePsi` satisfying
   `Φ(t₀ + u) = -t₀ + t₀ * saddlePsi (u / t₀) ^ 2` and integrating
   `(1 - √2 * deriv saddlePsi) / log (1 + x)` smoothly by parts reduces the full saddle
   integral to `∫ y in (-a)..b, exp (I * y ^ 2)`, evaluated via `Complex.upperIncompleteGamma`
   with uniform `O(T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - t₀| + √T) + 1)` error.

## Main declarations

* `RiemannZeta.norm_integral_amp_sub_exp_phase_le`:
  uniform near-saddle amplitude-replacement error bound.
* `RiemannZeta.norm_saddle_piece_le`:
  uniform constant-amplitude stationary-phase estimate on `[t₀ / 2, min T (3 * t₀ / 2)]`.

## References

* William Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*,
  arXiv:2303.09510 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Topology MeasureTheory
open scoped ContDiff Interval

namespace RiemannZeta

private lemma rpow_sub_half_le_add_one_saddle {c t T : ℝ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    t ^ (c - 1 / 2) ≤ T ^ (c - 1 / 2) + 1 := by
  rcases le_or_gt (1 / 2) c with hc_ge | hc_lt
  · have h1 : t ^ (c - 1 / 2) ≤ T ^ (c - 1 / 2) :=
      Real.rpow_le_rpow (by linarith) htT (by linarith)
    linarith
  · have h1 : t ^ (c - 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have h2 : 0 ≤ T ^ (c - 1 / 2) := Real.rpow_nonneg (by linarith) _
    linarith

private noncomputable def ampRatioInt (c x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, x ^ ((c - 1 / 2) * θ)

private noncomputable def ampRatioIntDeriv (c x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, (c - 1 / 2) * θ * x ^ ((c - 1 / 2) * θ - 1)

private lemma gonekAmp_sub_eq {c t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) :
    gonekAmp c t - gonekAmp c t₀ =
      gonekAmp c t₀ * (c - 1 / 2) * Real.log (t / t₀) * ampRatioInt c (t / t₀) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmul_amp : gonekAmp c t = gonekAmp c t₀ * (t / t₀) ^ (c - 1 / 2) := by
    rw [gonekAmp_def, gonekAmp_def, mul_assoc,
      ← Real.mul_rpow (div_pos ht₀ h2pi_pos).le (div_pos ht ht₀).le]
    congr 2
    field_simp [ht₀.ne', h2pi_pos.ne']
  set x : ℝ := t / t₀
  have hx : 0 < x := div_pos ht ht₀
  have hftc : (c - 1 / 2) * Real.log x * ampRatioInt c x = x ^ (c - 1 / 2) - 1 := by
    dsimp [ampRatioInt]
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ θ ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun τ : ℝ ↦ Real.exp ((c - 1 / 2) * Real.log x * τ))
          ((c - 1 / 2) * Real.log x * x ^ ((c - 1 / 2) * θ)) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ (c - 1 / 2) * Real.log x * τ)
          ((c - 1 / 2) * Real.log x) θ := by
        simpa using (hasDerivAt_id' θ).const_mul ((c - 1 / 2) * Real.log x)
      refine hlin.exp.congr_deriv ?_
      rw [Real.rpow_def_of_pos hx,
        show (c - 1 / 2) * Real.log x * θ = Real.log x * ((c - 1 / 2) * θ) by ring]
      ring
    have hcont : Continuous (fun θ : ℝ ↦ (c - 1 / 2) * Real.log x * x ^ ((c - 1 / 2) * θ)) :=
      continuous_const.mul (Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl hx.ne'))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1),
      mul_one, mul_zero, Real.exp_zero, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
  calc gonekAmp c t - gonekAmp c t₀ = gonekAmp c t₀ * (x ^ (c - 1 / 2) - 1) := by
        rw [hmul_amp]; ring
    _ = gonekAmp c t₀ * ((c - 1 / 2) * Real.log x * ampRatioInt c x) := by rw [hftc]
    _ = _ := by ring

private lemma hasDerivAt_ampRatioInt {c x : ℝ} (hc : c ∈ Set.Icc (1 / 100 : ℝ) 2)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    HasDerivAt (ampRatioInt c) (ampRatioIntDeriv c x) x ∧
      |ampRatioInt c x| ≤ 4 ∧ |ampRatioIntDeriv c x| ≤ 12 := by
  have hx_mem : x ∈ Set.Ioo (1 / 4 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hF_bd : ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 2, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |y ^ ((c - 1 / 2) * θ)| ≤ 4 := fun y hy θ hθ ↦ by
    have hy_pos : 0 < y := by linarith [hy.1]
    rw [abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
    have hexp_lo : -1 / 2 ≤ (c - 1 / 2) * θ := by nlinarith [hc.1, hθ.1, hθ.2]
    have hexp_hi : (c - 1 / 2) * θ ≤ 3 / 2 := by nlinarith [hc.2, hθ.1, hθ.2]
    rcases le_total 1 y with hy1 | hy1
    · calc y ^ ((c - 1 / 2) * θ) ≤ y ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy1 hexp_hi
        _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hy_pos.le hy.2.le (by norm_num)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    · calc y ^ ((c - 1 / 2) * θ) ≤ y ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hexp_lo
        _ ≤ (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1.le (by norm_num)
        _ = 2 := by norm_num
        _ ≤ 4 := by norm_num
  have hF'_bd : ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 2, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      |(c - 1 / 2) * θ * y ^ ((c - 1 / 2) * θ - 1)| ≤ 12 := fun y hy θ hθ ↦ by
    have hy_pos : 0 < y := by linarith [hy.1]
    have hp : y ^ ((c - 1 / 2) * θ - 1) = y ^ ((c - 1 / 2) * θ) * y⁻¹ := by
      rw [Real.rpow_sub hy_pos, Real.rpow_one, div_eq_mul_inv]
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, hp, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg hy_pos.le _) (inv_nonneg.mpr hy_pos.le))]
    have hc_abs : |c - 1 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hprod8 : y ^ ((c - 1 / 2) * θ) * y⁻¹ ≤ 8 := by
      rcases le_total 1 y with hy1 | hy1
      · have h1 := hF_bd y hy θ hθ
        rw [abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)] at h1
        have hinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy1
        calc y ^ ((c - 1 / 2) * θ) * y⁻¹ ≤ 4 * 1 :=
              mul_le_mul h1 hinv (inv_nonneg.mpr hy_pos.le) (by norm_num)
          _ ≤ 8 := by norm_num
      · have hexp_lo : -1 / 2 ≤ (c - 1 / 2) * θ := by nlinarith [hc.1, hθ.1, hθ.2]
        have h1 : y ^ ((c - 1 / 2) * θ) ≤ 2 := by
          calc y ^ ((c - 1 / 2) * θ) ≤ y ^ (-1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hexp_lo
            _ ≤ (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hy.1.le (by norm_num)
            _ = 2 := by norm_num
        have hinv : y⁻¹ ≤ 4 := by
          calc y⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hy.1.le
            _ = 4 := by norm_num
        calc y ^ ((c - 1 / 2) * θ) * y⁻¹ ≤ 2 * 4 :=
              mul_le_mul h1 hinv (inv_nonneg.mpr hy_pos.le) (by norm_num)
          _ = 8 := by norm_num
    calc |c - 1 / 2| * θ * (y ^ ((c - 1 / 2) * θ) * y⁻¹) ≤ (3 / 2) * 1 * 8 :=
          mul_le_mul (mul_le_mul hc_abs hθ.2 hθ.1 (by norm_num)) hprod8
            (mul_nonneg (Real.rpow_nonneg hy_pos.le _) (inv_nonneg.mpr hy_pos.le)) (by norm_num)
      _ = 12 := by norm_num
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun θ : ℝ ↦ y ^ ((c - 1 / 2) * θ)) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    have hcont : Continuous (fun θ : ℝ ↦ y ^ ((c - 1 / 2) * θ)) :=
      Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl (by linarith [hy.1]))
    exact hcont.aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun θ : ℝ ↦ x ^ ((c - 1 / 2) * θ)) volume 0 1 :=
    (Continuous.rpow continuous_const (by fun_prop)
      (fun _ ↦ Or.inl (by linarith [hx_mem.1]))).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable
      (fun θ : ℝ ↦ (c - 1 / 2) * θ * x ^ ((c - 1 / 2) * θ - 1))
      (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hcont : Continuous (fun θ : ℝ ↦ (c - 1 / 2) * θ * x ^ ((c - 1 / 2) * θ - 1)) :=
      (continuous_const.mul continuous_id').mul (Continuous.rpow continuous_const (by fun_prop)
        (fun _ ↦ Or.inl (by linarith [hx_mem.1])))
    exact hcont.aestronglyMeasurable
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 2,
      HasDerivAt (fun z : ℝ ↦ z ^ ((c - 1 / 2) * θ))
        ((c - 1 / 2) * θ * y ^ ((c - 1 / 2) * θ - 1)) y :=
    Eventually.of_forall fun θ _ y hy ↦
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1]))
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (1 / 4 : ℝ) 2,
      ‖(c - 1 / 2) * θ * y ^ ((c - 1 / 2) * θ - 1)‖ ≤ (12 : ℝ) :=
    Eventually.of_forall fun θ hθ y hy ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      exact hF'_bd y hy θ ⟨hθ.1.le, hθ.2⟩
  have hder := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hx_mem) hF_meas hF_int hF'_meas hbound (intervalIntegrable_const)
    hdiff).2
  have hamp_bd : |ampRatioInt c x| ≤ 4 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 4)
      fun θ hθ ↦ ?_).trans (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at hθ
    rw [Real.norm_eq_abs]
    exact hF_bd x hx_mem θ ⟨hθ.1.le, hθ.2⟩
  have hampd_bd : |ampRatioIntDeriv c x| ≤ 12 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 12)
      fun θ hθ ↦ ?_).trans (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at hθ
    rw [Real.norm_eq_abs]
    exact hF'_bd x hx_mem θ ⟨hθ.1.le, hθ.2⟩
  exact ⟨hder, hamp_bd, hampd_bd⟩

/-- Uniform near-saddle amplitude-replacement bound on `[t₀ / 2, β]` for `16 < t₀` and
`t₀ / 2 ≤ β ≤ 3 * t₀ / 2`. -/
theorem norm_integral_amp_sub_exp_phase_le {c t₀ β : ℝ}
    (hc : c ∈ Set.Icc (1 / 100 : ℝ) 2) (ht₀ : 16 < t₀)
    (hβ1 : t₀ / 2 ≤ β) (hβ2 : β ≤ 3 * t₀ / 2) :
    ‖∫ t in (t₀ / 2)..β,
        ((gonekAmp c t - gonekAmp c t₀ : ℝ) : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤
      30 * t₀ ^ (c - 1 / 2) := by
  have ht₀_pos : 0 < t₀ := by linarith
  set u : ℝ → ℂ := fun t ↦
    -I * (((gonekAmp c t₀ * (c - 1 / 2) : ℝ) * ampRatioInt c (t / t₀) : ℝ) : ℂ)
  set u' : ℝ → ℂ := fun t ↦
    -I * (((gonekAmp c t₀ * (c - 1 / 2) : ℝ) * (ampRatioIntDeriv c (t / t₀) / t₀) : ℝ) : ℂ)
  have hmem : ∀ t ∈ Set.Icc (t₀ / 2) β, t / t₀ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := fun t ht ↦
    ⟨by rw [le_div_iff₀ ht₀_pos]; linarith [ht.1],
     by rw [div_le_iff₀ ht₀_pos]; linarith [ht.2]⟩
  have hu : ∀ t ∈ Set.Icc (t₀ / 2) β, HasDerivAt u (u' t) t := fun t ht ↦ by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / t₀) t₀⁻¹ t := by
      simpa using (hasDerivAt_id' t).div_const t₀
    have hcomp := (hasDerivAt_ampRatioInt hc (hmem t ht)).1.comp t hdiv
    refine ((hcomp.const_mul (gonekAmp c t₀ * (c - 1 / 2))).ofReal_comp.const_mul (-I)).congr_deriv
      ?_
    dsimp [u']
    congr 2
  have hu'_cont : ContinuousOn u' (Set.Icc (t₀ / 2) β) := by
    let g : ℝ → ℝ → ℝ := fun y θ ↦ (c - 1 / 2) * θ * (max (1 / 4) y) ^ ((c - 1 / 2) * θ - 1)
    have hg_cont : Continuous g.uncurry := by
      refine (continuous_const.mul continuous_snd).mul
        (Continuous.rpow (by fun_prop) (by fun_prop) fun p ↦ ?_)
      exact Or.inl (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
    have hcont_d : Continuous (fun y : ℝ ↦ ∫ θ in (0 : ℝ)..1, g y θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 1
    have hcongr_d : Set.EqOn (ampRatioIntDeriv c) (fun y : ℝ ↦ ∫ θ in (0 : ℝ)..1, g y θ)
        (Set.Icc (1 / 2) (3 / 2)) := fun y hy ↦ by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [g]
      rw [max_eq_right (by linarith [hy.1])]
    have hcont_on : ContinuousOn (ampRatioIntDeriv c) (Set.Icc (1 / 2) (3 / 2)) :=
      hcont_d.continuousOn.congr hcongr_d
    have hdiv_c : ContinuousOn (fun t : ℝ ↦ ampRatioIntDeriv c (t / t₀)) (Set.Icc (t₀ / 2) β) :=
      hcont_on.comp ((continuousOn_id : ContinuousOn (fun t : ℝ ↦ t) _).div_const _)
        fun t ht ↦ hmem t ht
    refine continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_const.mul (hdiv_c.div_const _)) (mapsTo_univ _ _))
  have heq : ∫ t in (t₀ / 2)..β,
      ((gonekAmp c t - gonekAmp c t₀ : ℝ) : ℂ) * Complex.exp (I * (gonekPhase t₀ t : ℂ)) =
      ∫ t in (t₀ / 2)..β, u t * (I * (Real.log (t / t₀) : ℂ) *
        Complex.exp (I * (gonekPhase t₀ t : ℂ))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hβ1] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    dsimp [u]
    rw [gonekAmp_sub_eq ht₀_pos ht_pos]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [heq]
  refine (norm_integral_mul_exp_phase_ibp ht₀_pos (by linarith) hβ1 hu hu'_cont).trans ?_
  have hc_abs : |c - 1 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hamp_bd : gonekAmp c t₀ ≤ t₀ ^ (c - 1 / 2) := gonekAmp_le_rpow hc.1 ht₀_pos
  have hamp_nn : 0 ≤ gonekAmp c t₀ := gonekAmp_nonneg ht₀_pos.le
  have hu_bd : ∀ t ∈ Set.Icc (t₀ / 2) β, ‖u t‖ ≤ 6 * t₀ ^ (c - 1 / 2) := fun t ht ↦ by
    dsimp [u]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_of_nonneg hamp_nn]
    have h4 := (hasDerivAt_ampRatioInt hc (hmem t ht)).2.1
    calc gonekAmp c t₀ * |c - 1 / 2| * |ampRatioInt c (t / t₀)|
        ≤ t₀ ^ (c - 1 / 2) * (3 / 2) * 4 := by gcongr
      _ = 6 * t₀ ^ (c - 1 / 2) := by ring
  have hu'_bd : ∀ t ∈ Set.Icc (t₀ / 2) β, ‖u' t‖ ≤ 18 * t₀ ^ (c - 1 / 2) / t₀ := fun t ht ↦ by
    dsimp [u']
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_div, abs_of_nonneg hamp_nn, abs_of_pos ht₀_pos]
    have h12 := (hasDerivAt_ampRatioInt hc (hmem t ht)).2.2
    calc gonekAmp c t₀ * |c - 1 / 2| * (|ampRatioIntDeriv c (t / t₀)| / t₀)
        ≤ t₀ ^ (c - 1 / 2) * (3 / 2) * (12 / t₀) := by gcongr
      _ = 18 * t₀ ^ (c - 1 / 2) / t₀ := by ring
  have hint_bd : ∫ t in (t₀ / 2)..β, ‖u' t‖ ≤ 18 * t₀ ^ (c - 1 / 2) := by
    rw [← Real.norm_of_nonneg (intervalIntegral.integral_nonneg hβ1 fun _ _ ↦ norm_nonneg _)]
    calc ‖∫ t in (t₀ / 2)..β, ‖u' t‖‖
        ≤ (18 * t₀ ^ (c - 1 / 2) / t₀) * |β - t₀ / 2| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
            rw [Set.uIoc_of_le hβ1] at ht
            simpa only [Real.norm_eq_abs, abs_norm] using hu'_bd t ⟨ht.1.le, ht.2⟩
      _ ≤ (18 * t₀ ^ (c - 1 / 2) / t₀) * t₀ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hβ1)]
          have hlen : β - t₀ / 2 ≤ t₀ := by linarith
          gcongr
      _ = 18 * t₀ ^ (c - 1 / 2) := by field_simp [ht₀_pos.ne']
  linarith [hu_bd β ⟨hβ1, le_rfl⟩, hu_bd (t₀ / 2) ⟨le_rfl, hβ1⟩]

private noncomputable def saddleH (x : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, (1 - τ) / (1 + τ * x)

private noncomputable def saddlePsi (x : ℝ) : ℝ :=
  x * Real.sqrt (saddleH x)

private noncomputable def saddleQ (x : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..1, -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x)) /
    (∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹)

private lemma one_add_mul_bounds {x τ : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 1 / 4 < 1 + τ * x ∧ 1 + τ * x < 7 / 4 := by
  constructor <;> nlinarith [hx.1, hx.2, hτ.1, hτ.2]

private lemma mul_mem_Ioo_three_quarters {x θ : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4))
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : θ * x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) := by
  constructor <;> nlinarith [hx.1, hx.2, hθ.1, hθ.2]

private lemma one_add_mul_pos {x τ : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4))
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 + τ * x :=
  lt_trans (by norm_num) (one_add_mul_bounds hx hτ).1

private lemma quarter_le_saddleH {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :
    1 / 4 ≤ saddleH x := by
  have h1 : ContinuousOn (fun τ : ℝ ↦ (1 - τ) / 2) (Set.Icc 0 1) := by fun_prop
  have h2 : ContinuousOn (fun τ : ℝ ↦ (1 - τ) / (1 + τ * x)) (Set.Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop)
      fun τ hτ ↦ (one_add_mul_pos hx hτ).ne'
  have hle : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) / 2 ≤ (1 - τ) / (1 + τ * x) := fun τ hτ ↦ by
    have hb := one_add_mul_bounds hx hτ
    exact div_le_div_of_nonneg_left (by linarith [hτ.2])
      (one_add_mul_pos hx hτ) (by linarith [hb.2])
  have heval : ∫ τ in (0 : ℝ)..1, (1 - τ) / 2 = 1 / 4 := by
    have hd : ∀ τ ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 4) ((1 - τ) / 2) τ :=
      fun τ _ ↦ by
        refine (((((hasDerivAt_id' τ).const_sub 1).pow 2).neg).div_const 4).congr_deriv ?_
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (h1.intervalIntegrable_of_Icc zero_le_one)]
    norm_num
  rw [← heval]
  exact intervalIntegral.integral_mono_on zero_le_one (h1.intervalIntegrable_of_Icc zero_le_one)
    (h2.intervalIntegrable_of_Icc zero_le_one) hle

private lemma saddleH_zero : saddleH 0 = 1 / 2 := by
  dsimp [saddleH]
  simp only [mul_zero, add_zero, div_one]
  have hd : ∀ τ ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ 2 / 2) (1 - τ) τ :=
    fun τ _ ↦ by
      refine (((((hasDerivAt_id' τ).const_sub 1).pow 2).neg).div_const 2).congr_deriv ?_
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ : ℝ ↦ 1 - τ).intervalIntegrable 0 1)]
  norm_num

private lemma saddleH_eq {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :
    x ^ 2 * saddleH x = (1 + x) * Real.log (1 + x) - x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hcongr : ∫ τ in (0 : ℝ)..1, x ^ 2 * ((1 - τ) / (1 + τ * x)) =
        x * ∫ τ in (0 : ℝ)..1, ((1 + x) / (1 + τ * x) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have hden : 1 + x * τ ≠ 0 := by
        rw [mul_comm]; exact (one_add_mul_pos hx hτ).ne'
      field_simp [hden]
      ring
    have hd : ∀ τ ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun t : ℝ ↦ ((1 + x) / x) * Real.log (1 + t * x) - t)
          ((1 + x) / (1 + τ * x) - 1) τ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hτ
      have hden := one_add_mul_pos hx hτ
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * x) x τ := by
        simpa using ((hasDerivAt_id' τ).mul_const x).const_add 1
      refine (((h1.log hden.ne').const_mul ((1 + x) / x)).sub (hasDerivAt_id' τ)).congr_deriv ?_
      field_simp [hx0, hden.ne']
    have hcont : ContinuousOn (fun τ : ℝ ↦ (1 + x) / (1 + τ * x) - 1) (Set.Icc 0 1) :=
      (ContinuousOn.div continuousOn_const (by fun_prop)
        fun τ hτ ↦ (one_add_mul_pos hx hτ).ne').sub continuousOn_const
    dsimp [saddleH]
    rw [← intervalIntegral.integral_const_mul, hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc zero_le_one)]
    simp only [one_mul, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero]
    field_simp [hx0]

private lemma saddlePsi_sq {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :
    saddlePsi x ^ 2 = (1 + x) * Real.log (1 + x) - x := by
  dsimp [saddlePsi]
  rw [mul_pow, Real.sq_sqrt (by linarith [quarter_le_saddleH hx]), saddleH_eq hx]

private lemma gonekPhase_add_eq {t₀ u : ℝ} (ht₀ : 0 < t₀) (hu : u ∈ Set.Icc (-t₀ / 2) (t₀ / 2)) :
    gonekPhase t₀ (t₀ + u) = -t₀ + t₀ * saddlePsi (u / t₀) ^ 2 := by
  have hx : u / t₀ ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) :=
    ⟨by rw [lt_div_iff₀ ht₀]; linarith [hu.1], by rw [div_lt_iff₀ ht₀]; linarith [hu.2]⟩
  rw [gonekPhase_def, show (t₀ + u) / t₀ = 1 + u / t₀ by field_simp [ht₀.ne'], saddlePsi_sq hx]
  field_simp [ht₀.ne']
  ring

private lemma contDiffOn_saddleH :
    ContDiffOn ℝ ∞ saddleH (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 1 - p.2)
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ [[(0 : ℝ), 1]]) :=
    (contDiff_const.sub contDiff_snd).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ 1 + p.2 * p.1)
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ [[(0 : ℝ), 1]]) :=
    (contDiff_const.add (contDiff_snd.mul contDiff_fst)).contDiffOn
  have hdiv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (1 - p.2) / (1 + p.2 * p.1))
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ [[(0 : ℝ), 1]]) :=
    h1.fun_div h2 fun p hp ↦
      (one_add_mul_pos hp.1 (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp.2)).ne'
  exact ContDiffOn.parametric_intervalIntegral (μ := volume)
    (f := fun x τ ↦ (1 - τ) / (1 + τ * x)) (a := (0 : ℝ)) (b := 1) (n := ⊤) isOpen_Ioo hdiv

private lemma contDiffOn_saddlePsi :
    ContDiffOn ℝ ∞ saddlePsi (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :=
  contDiff_id.contDiffOn.mul
    (contDiffOn_saddleH.sqrt fun x hx ↦ (by linarith [quarter_le_saddleH hx]))

private lemma contDiffOn_deriv_saddlePsi :
    ContDiffOn ℝ ∞ (deriv saddlePsi) (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :=
  contDiffOn_saddlePsi.deriv_of_isOpen isOpen_Ioo le_rfl

private lemma contDiffOn_deriv2_saddlePsi :
    ContDiffOn ℝ ∞ (deriv (deriv saddlePsi)) (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :=
  contDiffOn_deriv_saddlePsi.deriv_of_isOpen isOpen_Ioo le_rfl

private lemma quarter_le_saddleDen {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :
    4 / 7 ≤ ∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹ := by
  have h1 : ContinuousOn (fun _ : ℝ ↦ (4 / 7 : ℝ)) (Set.Icc 0 1) := continuousOn_const
  have h2 : ContinuousOn (fun θ : ℝ ↦ (1 + θ * x)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun θ hθ ↦ (one_add_mul_pos hx hθ).ne'
  have heval : ∫ _ in (0 : ℝ)..1, (4 / 7 : ℝ) = 4 / 7 := by simp
  rw [← heval]
  refine intervalIntegral.integral_mono_on zero_le_one (h1.intervalIntegrable_of_Icc zero_le_one)
    (h2.intervalIntegrable_of_Icc zero_le_one) fun θ hθ ↦ ?_
  have hb := one_add_mul_bounds hx hθ
  rw [show (4 / 7 : ℝ) = (7 / 4 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (one_add_mul_pos hx hθ) hb.2.le

private lemma contDiffOn_saddleQ :
    ContDiffOn ℝ ∞ saddleQ (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) := by
  have hnum_in : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ -Real.sqrt 2 * deriv (deriv saddlePsi) (p.2 * p.1))
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ [[(0 : ℝ), 1]]) :=
    contDiffOn_const.mul (contDiffOn_deriv2_saddlePsi.comp
      (contDiff_snd.mul contDiff_fst).contDiffOn
      fun p hp ↦ mul_mem_Ioo_three_quarters hp.1
        (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp.2))
  have hnum : ContDiffOn ℝ ∞
      (fun x : ℝ ↦ ∫ θ in (0 : ℝ)..1, -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x))
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :=
    ContDiffOn.parametric_intervalIntegral (μ := volume)
      (f := fun x θ ↦ -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x))
      (a := (0 : ℝ)) (b := 1) (n := ⊤) isOpen_Ioo hnum_in
  have hden_in : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (1 + p.2 * p.1)⁻¹)
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4) ×ˢ [[(0 : ℝ), 1]]) :=
    (contDiff_const.add (contDiff_snd.mul contDiff_fst)).contDiffOn.fun_inv
      fun p hp ↦ (one_add_mul_pos hp.1 (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hp.2)).ne'
  have hden : ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹)
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :=
    ContDiffOn.parametric_intervalIntegral (μ := volume) (f := fun x θ ↦ (1 + θ * x)⁻¹)
      (a := (0 : ℝ)) (b := 1) (n := ⊤) isOpen_Ioo hden_in
  exact hnum.fun_div hden fun x hx ↦ (by linarith [quarter_le_saddleDen hx])

private lemma deriv_saddlePsi_zero : deriv saddlePsi 0 = 1 / Real.sqrt 2 := by
  have hsqrt : ContDiffOn ℝ ∞ (fun x : ℝ ↦ Real.sqrt (saddleH x))
      (Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :=
    contDiffOn_saddleH.sqrt fun x hx ↦ (by linarith [quarter_le_saddleH hx])
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) := by norm_num
  have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ Real.sqrt (saddleH x)) 0 :=
    (hsqrt.differentiableOn (by simp) 0 h0_mem).differentiableAt (isOpen_Ioo.mem_nhds h0_mem)
  have hd : HasDerivAt saddlePsi
      (1 * Real.sqrt (saddleH 0) + 0 * deriv (fun x ↦ Real.sqrt (saddleH x)) 0) 0 :=
    (hasDerivAt_id' 0).mul hdiff.hasDerivAt
  rw [hd.deriv, one_mul, zero_mul, add_zero, saddleH_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma saddleQ_mul_log {x : ℝ} (hx : x ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4)) :
    saddleQ x * Real.log (1 + x) = 1 - Real.sqrt 2 * deriv saddlePsi x := by
  have hnum_eq : 1 - Real.sqrt 2 * deriv saddlePsi x =
      x * ∫ θ in (0 : ℝ)..1, -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x) := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ θ ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun τ : ℝ ↦ 1 - Real.sqrt 2 * deriv saddlePsi (τ * x))
          (x * (-Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x))) θ := fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ
      have hmem := mul_mem_Ioo_three_quarters hx hθ
      have hd2 : HasDerivAt (deriv saddlePsi) (deriv (deriv saddlePsi) (θ * x)) (θ * x) :=
        ((contDiffOn_deriv_saddlePsi.differentiableOn (by simp) (θ * x) hmem).differentiableAt
          (isOpen_Ioo.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ * x) x θ := by
        simpa using (hasDerivAt_id' θ).mul_const x
      refine (((hd2.comp θ hlin).const_mul (Real.sqrt 2)).const_sub 1).congr_deriv ?_
      ring
    have hcont : ContinuousOn
        (fun θ : ℝ ↦ x * (-Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x))) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_const.mul
        (contDiffOn_deriv2_saddlePsi.continuousOn.comp
          ((continuousOn_id : ContinuousOn (fun θ : ℝ ↦ θ) _).mul continuousOn_const)
          fun θ hθ ↦ mul_mem_Ioo_three_quarters hx hθ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc zero_le_one), one_mul, zero_mul, deriv_saddlePsi_zero]
    have hsq2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by
      rw [mul_one_div, div_self (Real.sqrt_pos.mpr two_pos).ne']
    linarith
  have hlog_eq : Real.log (1 + x) = x * ∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ θ ∈ [[(0 : ℝ), 1]],
        HasDerivAt (fun τ : ℝ ↦ Real.log (1 + τ * x)) (x * (1 + θ * x)⁻¹) θ := fun θ hθ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hθ
      have hden := one_add_mul_pos hx hθ
      have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ * x) x θ := by
        simpa using ((hasDerivAt_id' θ).mul_const x).const_add 1
      refine (hlin.log hden.ne').congr_deriv ?_
      ring
    have hcont : ContinuousOn (fun θ : ℝ ↦ x * (1 + θ * x)⁻¹) (Set.Icc 0 1) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
        fun θ hθ ↦ (one_add_mul_pos hx hθ).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc zero_le_one), one_mul, zero_mul, add_zero, Real.log_one,
      sub_zero]
  have hden_ne : (∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹) ≠ 0 :=
    (by linarith [quarter_le_saddleDen hx] : 0 < ∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹).ne'
  calc saddleQ x * Real.log (1 + x)
      = ((∫ θ in (0 : ℝ)..1, -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x)) /
          (∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹)) * (x * ∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹) := by
        dsimp [saddleQ]; rw [hlog_eq]
    _ = (x * ∫ θ in (0 : ℝ)..1, -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x)) *
          ((∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹) / ∫ θ in (0 : ℝ)..1, (1 + θ * x)⁻¹) := by ring
    _ = x * ∫ θ in (0 : ℝ)..1, -Real.sqrt 2 * deriv (deriv saddlePsi) (θ * x) := by
        rw [div_self hden_ne, mul_one]
    _ = 1 - Real.sqrt 2 * deriv saddlePsi x := hnum_eq.symm

private lemma norm_integral_saddle_Q_error_le :
    ∃ C_q > 0, ∀ t₀ : ℝ, 0 < t₀ →
      ‖∫ u in (-t₀ / 2)..(t₀ / 2),
          ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
            Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))‖ ≤ C_q := by
  have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ Set.Ioo (-3 / 4 : ℝ) (3 / 4) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hq_cont : ContinuousOn saddleQ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    contDiffOn_saddleQ.continuousOn.mono hsub
  have hqd_cont : ContinuousOn (deriv saddleQ) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (contDiffOn_saddleQ.deriv_of_isOpen (m := ∞) isOpen_Ioo le_rfl).continuousOn.mono hsub
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hqd_cont
  set M_q : ℝ := max M₀ 0
  set M_qd : ℝ := max M₁ 0
  refine ⟨2 * M_q + M_qd + 1, by positivity, fun t₀ ht₀ ↦ ?_⟩
  have hmem : ∀ u ∈ Set.Icc (-t₀ / 2) (t₀ / 2), u / t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    fun u hu ↦ ⟨by rw [le_div_iff₀ ht₀]; linarith [hu.1],
      by rw [div_le_iff₀ ht₀]; linarith [hu.2]⟩
  set u_ibp : ℝ → ℂ := fun u ↦ -I * ((saddleQ (u / t₀) : ℝ) : ℂ)
  set u'_ibp : ℝ → ℂ := fun u ↦ -I * ((deriv saddleQ (u / t₀) / t₀ : ℝ) : ℂ)
  set v_ibp : ℝ → ℂ := fun u ↦
    Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))
  set v'_ibp : ℝ → ℂ := fun u ↦ I * (Real.log (1 + u / t₀) : ℂ) * v_ibp u
  have hab : -t₀ / 2 ≤ t₀ / 2 := by linarith
  have hu : ∀ u ∈ [[-t₀ / 2, t₀ / 2]], HasDerivAt u_ibp (u'_ibp u) u := fun u hu' ↦ by
    rw [Set.uIcc_of_le hab] at hu'
    have hux := hsub (hmem u hu')
    have hq_d : HasDerivAt saddleQ (deriv saddleQ (u / t₀)) (u / t₀) :=
      ((contDiffOn_saddleQ.differentiableOn (by simp) (u / t₀) hux).differentiableAt
        (isOpen_Ioo.mem_nhds hux)).hasDerivAt
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / t₀) t₀⁻¹ u := by
      simpa using (hasDerivAt_id' u).div_const t₀
    refine ((hq_d.comp u hdiv).ofReal_comp.const_mul (-I)).congr_deriv ?_
    dsimp [u'_ibp]; congr 2
  have hv : ∀ u ∈ [[-t₀ / 2, t₀ / 2]], HasDerivAt v_ibp (v'_ibp u) u := fun u hu' ↦ by
    rw [Set.uIcc_of_le hab] at hu'
    have hev : v_ibp =ᶠ[𝓝 u] (fun y : ℝ ↦ Complex.exp (I * (gonekPhase t₀ (t₀ + y) : ℂ))) := by
      have hmem_nhds : Set.Ioo (-3 / 4 * t₀) (3 / 4 * t₀) ∈ 𝓝 u :=
        isOpen_Ioo.mem_nhds ⟨by nlinarith [hu'.1], by nlinarith [hu'.2]⟩
      filter_upwards [hmem_nhds] with y hy
      have hyx : y / t₀ ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) :=
        ⟨by rw [lt_div_iff₀ ht₀]; linarith [hy.1], by rw [div_lt_iff₀ ht₀]; linarith [hy.2]⟩
      dsimp [v_ibp]
      rw [gonekPhase_def, (show (t₀ + y) / t₀ = 1 + y / t₀ by field_simp [ht₀.ne']),
        saddlePsi_sq hyx]
      congr 2; push_cast; field_simp [ht₀.ne']; ring
    have hphase := hasDerivAt_gonekPhase ht₀ (by linarith [hu'.1] : 0 < t₀ + u)
    have hcomp := hphase.comp u ((hasDerivAt_id' u).const_add t₀)
    have hv' := ((hcomp.ofReal_comp.const_mul I).cexp).congr_deriv (by
      rw [(show (t₀ + u) / t₀ = 1 + u / t₀ by field_simp [ht₀.ne'])])
    refine (hv'.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [v'_ibp, v_ibp]
    rw [gonekPhase_add_eq ht₀ hu']
    push_cast
    ring
  have hu'_int : IntervalIntegrable u'_ibp volume (-t₀ / 2) (t₀ / 2) := by
    have hcont : ContinuousOn u'_ibp (Set.Icc (-t₀ / 2) (t₀ / 2)) :=
      continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        ((hqd_cont.comp ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) _).div_const _)
          fun u hu' ↦ hmem u hu').div_const _)
        (mapsTo_univ _ _))
    exact hcont.intervalIntegrable_of_Icc hab
  have hv'_int : IntervalIntegrable v'_ibp volume (-t₀ / 2) (t₀ / 2) := by
    have hcont : ContinuousOn v'_ibp (Set.Icc (-t₀ / 2) (t₀ / 2)) := by
      refine (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.log (continuousOn_const.add
          ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) _).div_const _))
          fun u hu' ↦ (by linarith [(hmem u hu').1] : 0 < 1 + u / t₀).ne')
        (mapsTo_univ _ _))).mul ?_
      exact Complex.continuous_exp.continuousOn.comp (continuousOn_const.mul
        (Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.add
          (continuousOn_const.mul ((contDiffOn_saddlePsi.continuousOn.comp
            ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) _).div_const _)
            fun u hu' ↦ hsub (hmem u hu')).pow 2)))
          (mapsTo_univ _ _))) (mapsTo_univ _ _)
    exact hcont.intervalIntegrable_of_Icc hab
  have heq : ∫ u in (-t₀ / 2)..(t₀ / 2),
      ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) * v_ibp u =
      ∫ u in (-t₀ / 2)..(t₀ / 2), u_ibp u * v'_ibp u := by
    refine intervalIntegral.integral_congr fun u hu' ↦ ?_
    rw [Set.uIcc_of_le hab] at hu'
    dsimp [u_ibp, v'_ibp]
    rw [← saddleQ_mul_log (hsub (hmem u hu'))]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int]
  have hnorm_v : ∀ u : ℝ, ‖v_ibp u‖ = 1 := fun u ↦ by
    dsimp [v_ibp]
    rw [show I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ) =
        ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hu_bd : ∀ u ∈ Set.Icc (-t₀ / 2) (t₀ / 2), ‖u_ibp u‖ ≤ M_q := fun u hu' ↦ by
    dsimp [u_ibp]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    exact (hM₀ (u / t₀) (hmem u hu')).trans (le_max_left _ _)
  have hu'_bd : ∀ u ∈ Set.Icc (-t₀ / 2) (t₀ / 2), ‖u'_ibp u‖ ≤ M_qd / t₀ := fun u hu' ↦ by
    dsimp [u'_ibp]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos ht₀]
    have h1 : |deriv saddleQ (u / t₀)| ≤ M_qd :=
      (hM₁ (u / t₀) (hmem u hu')).trans (le_max_left _ _)
    exact div_le_div_of_nonneg_right h1 ht₀.le
  have hint_bd : ‖∫ u in (-t₀ / 2)..(t₀ / 2), u'_ibp u * v_ibp u‖ ≤ M_qd := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_qd / t₀)
      fun u hu' ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hab] at hu'
      rw [norm_mul, hnorm_v, mul_one]
      exact hu'_bd u ⟨hu'.1.le, hu'.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hab), show t₀ / 2 - -t₀ / 2 = t₀ by ring]
      exact (div_mul_cancel₀ M_qd ht₀.ne').le
  calc ‖u_ibp (t₀ / 2) * v_ibp (t₀ / 2) - u_ibp (-t₀ / 2) * v_ibp (-t₀ / 2) -
          ∫ u in (-t₀ / 2)..(t₀ / 2), u'_ibp u * v_ibp u‖
      ≤ ‖u_ibp (t₀ / 2) * v_ibp (t₀ / 2)‖ + ‖u_ibp (-t₀ / 2) * v_ibp (-t₀ / 2)‖ +
          ‖∫ u in (-t₀ / 2)..(t₀ / 2), u'_ibp u * v_ibp u‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖u_ibp (t₀ / 2)‖ + ‖u_ibp (-t₀ / 2)‖ +
          ‖∫ u in (-t₀ / 2)..(t₀ / 2), u'_ibp u * v_ibp u‖ := by
        simp_rw [norm_mul, hnorm_v, mul_one]
    _ ≤ M_q + M_q + M_qd := by
        gcongr
        · exact hu_bd (t₀ / 2) ⟨hab, le_rfl⟩
        · exact hu_bd (-t₀ / 2) ⟨le_rfl, hab⟩
    _ ≤ 2 * M_q + M_qd + 1 := by linarith

private noncomputable def gonekFresnelTail (x : ℝ) : ℂ :=
  (Complex.exp (I * (Real.pi : ℂ) / 4) / 2) *
    Complex.upperIncompleteGamma (1 / 2) (-I * (x : ℂ) ^ 2)

private lemma gonekFresnelTail_zero :
    gonekFresnelTail 0 =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * (Complex.exp (I * (Real.pi : ℂ) / 4) / 2) := by
  dsimp [gonekFresnelTail]
  rw [sq, mul_zero, mul_zero,
    Complex.upperIncompleteGamma_zero_right (by norm_num),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  ring

private lemma hasDerivAt_neg_gonekFresnelTail {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ -gonekFresnelTail x) (Complex.exp (I * (y : ℂ) ^ 2)) y := by
  set z : ℂ := -I * (y : ℂ) ^ 2
  have hz_im : z.im = -(y ^ 2) := by simp [z, sq, Complex.mul_im, Complex.mul_re]
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr (by rw [hz_im]; exact (neg_lt_zero.mpr (sq_pos_of_pos hy)).ne))
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hsq : HasDerivAt (fun x : ℝ ↦ -I * (x : ℂ) ^ 2) (-2 * I * (y : ℂ)) y := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := y)).pow 2).const_mul (-I)
    refine h1.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring
  have hgam := (Complex.hasDerivAt_upperIncompleteGamma hz_slit (1 / 2)).comp y hsq
  have hneg : HasDerivAt (fun x : ℝ ↦ -gonekFresnelTail x)
      (-(Complex.exp (I * (Real.pi : ℂ) / 4) / 2) *
        (-(z ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-z)) * (-2 * I * (y : ℂ)))) y := by
    have hfun : (fun x : ℝ ↦ -gonekFresnelTail x) = fun x : ℝ ↦
        -(Complex.exp (I * (Real.pi : ℂ) / 4) / 2) *
          Complex.upperIncompleteGamma (1 / 2) (-I * (x : ℂ) ^ 2) := by
      funext x; dsimp [gonekFresnelTail]; ring
    rw [hfun]
    exact hgam.const_mul (-(Complex.exp (I * (Real.pi : ℂ) / 4) / 2))
  refine hneg.congr_deriv ?_
  have hlog_z : Complex.log z = (Real.log (y ^ 2) : ℂ) - (Real.pi / 2 : ℂ) * I := by
    have hexp : Complex.exp ((Real.log (y ^ 2) : ℂ) - (Real.pi / 2 : ℂ) * I) = z := by
      rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (sq_pos_of_pos hy),
        show -((Real.pi / 2 : ℂ) * I) = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
      simp only [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two,
        Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_add]
      dsimp [z]; push_cast; ring
    have him_lo : -Real.pi < ((Real.log (y ^ 2) : ℂ) - (Real.pi / 2 : ℂ) * I).im := by
      simp; linarith [Real.pi_pos]
    have him_hi : ((Real.log (y ^ 2) : ℂ) - (Real.pi / 2 : ℂ) * I).im ≤ Real.pi := by
      simp; linarith [Real.pi_pos]
    rw [← hexp, Complex.log_exp him_lo him_hi]
  have hcpow : z ^ ((1 / 2 : ℂ) - 1) = (y : ℂ)⁻¹ * Complex.exp (I * (Real.pi : ℂ) / 4) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, hlog_z, Real.log_pow, Nat.cast_ofNat]
    have hsplit : (((2 * Real.log y : ℝ) : ℂ) - (Real.pi / 2 : ℂ) * I) * ((1 / 2 : ℂ) - 1) =
        (-(Real.log y : ℂ)) + I * (Real.pi : ℂ) / 4 := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hy]
  have hexp_sq :
      Complex.exp (I * (Real.pi : ℂ) / 4) * Complex.exp (I * (Real.pi : ℂ) / 4) = I := by
    rw [← Complex.exp_add,
      show I * (Real.pi : ℂ) / 4 + I * (Real.pi : ℂ) / 4 = ((Real.pi / 2 : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hneg_z : -z = I * (y : ℂ) ^ 2 := by dsimp [z]; ring
  rw [hcpow, hneg_z]
  calc -(Complex.exp (I * (Real.pi : ℂ) / 4) / 2) *
          (-((y : ℂ)⁻¹ * Complex.exp (I * (Real.pi : ℂ) / 4) * Complex.exp (I * (y : ℂ) ^ 2)) *
            (-2 * I * (y : ℂ)))
      = -(I * ((y : ℂ) * (y : ℂ)⁻¹) *
          (Complex.exp (I * (Real.pi : ℂ) / 4) * Complex.exp (I * (Real.pi : ℂ) / 4)) *
          Complex.exp (I * (y : ℂ) ^ 2)) := by ring
    _ = -(I * 1 * I * Complex.exp (I * (y : ℂ) ^ 2)) := by
          rw [mul_inv_cancel₀ hy_ne, hexp_sq]
    _ = -(I * I) * Complex.exp (I * (y : ℂ) ^ 2) := by ring
    _ = Complex.exp (I * (y : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring

private lemma intervalIntegral_exp_I_sq_zero_to {b : ℝ} (hb : 0 < b) :
    ∫ y in (0 : ℝ)..b, Complex.exp (I * (y : ℂ) ^ 2) =
      gonekFresnelTail 0 - gonekFresnelTail b := by
  set ε : ℕ → ℝ := fun n ↦ b / ((n : ℝ) + 2)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ div_pos hb (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ b := fun n ↦
    div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hftc : ∀ n : ℕ,
      ∫ y in (ε n)..b, Complex.exp (I * (y : ℂ) ^ 2) =
        gonekFresnelTail (ε n) - gonekFresnelTail b := fun n ↦ by
    have hd : ∀ y ∈ [[ε n, b]],
        HasDerivAt (fun x : ℝ ↦ -gonekFresnelTail x) (Complex.exp (I * (y : ℂ) ^ 2)) y :=
      fun y hy ↦ by
        rw [Set.uIcc_of_le (hε_le n)] at hy
        exact hasDerivAt_neg_gonekFresnelTail (lt_of_lt_of_le (hε_pos n) hy.1)
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    ring
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ y in (ε n)..b, Complex.exp (I * (y : ℂ) ^ 2))
      atTop (𝓝 (∫ y in (0 : ℝ)..b, Complex.exp (I * (y : ℂ) ^ 2))) := by
    have hcont : Continuous (fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) := by fun_prop
    have hdiff : ∀ n : ℕ,
        (∫ y in (ε n)..b, Complex.exp (I * (y : ℂ) ^ 2)) =
          (∫ y in (0 : ℝ)..b, Complex.exp (I * (y : ℂ) ^ 2)) -
            (∫ y in (0 : ℝ)..(ε n), Complex.exp (I * (y : ℂ) ^ 2)) := fun n ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _))
    simp_rw [hdiff]
    have h0 : Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..(ε n), Complex.exp (I * (y : ℂ) ^ 2))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hε_lim
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun y _ ↦ ?_).trans ?_
      · rw [show I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · rw [one_mul, sub_zero, abs_of_pos (hε_pos n)]
    simpa using tendsto_const_nhds.sub h0
  have htail_lim : Tendsto (fun n : ℕ ↦ gonekFresnelTail (ε n)) atTop (𝓝 (gonekFresnelTail 0)) := by
    set F : ℕ → ℝ → ℂ := fun n t ↦
      (-I * (ε n : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(t : ℂ))
    set fLim : ℝ → ℂ := fun t ↦
      ((0 : ℂ) + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(t : ℂ))
    set bound : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)
    have hε_c : Tendsto (fun n : ℕ ↦ (ε n : ℂ)) atTop (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp hε_lim
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
      have hcont : Continuous (F n) := by
        refine (continuous_iff_continuousAt.mpr fun t ↦ ?_).mul (by fun_prop)
        have hslit : -I * (ε n : ℂ) ^ 2 + (t : ℂ) ∈ Complex.slitPlane := by
          refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
          have him : (-I * (ε n : ℂ) ^ 2 + (t : ℂ)).im = -((ε n) ^ 2) := by
            simp [sq, Complex.mul_im, Complex.mul_re]
          rw [him]
          exact (neg_lt_zero.mpr (sq_pos_of_pos (hε_pos n))).ne
        exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ ((1 / 2 : ℂ) - 1))
          (f := fun t : ℝ ↦ -I * (ε n : ℂ) ^ 2 + (t : ℂ))
          (continuousAt_cpow_const hslit)
          (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
      exact hcont.aestronglyMeasurable
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
      Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
    have hF_bd : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ‖F n t‖ ≤ bound t := fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hre : (-I * (ε n : ℂ) ^ 2 + (t : ℂ)).re = t := by
        simp [sq, Complex.mul_im, Complex.mul_re]
      have hnorm_ge : t ≤ ‖-I * (ε n : ℂ) ^ 2 + (t : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (-I * (ε n : ℂ) ^ 2 + (t : ℂ))
        rw [hre, abs_of_pos ht_pos] at h1
        exact h1
      have hcpow : ‖(-I * (ε n : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ =
          ‖-I * (ε n : ℂ) ^ 2 + (t : ℂ)‖ ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (1 / 2 : ℂ) - 1 = (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_real]
      have hexp : ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) := by
        rw [Complex.norm_exp]; simp
      dsimp [F, bound]
      rw [norm_mul, hcpow, hexp, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht_pos hnorm_ge (by norm_num)) (Real.exp_pos _).le
    have hF_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        Tendsto (fun n : ℕ ↦ F n t) atTop (𝓝 (fLim t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_slit : (0 : ℂ) + (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht))
      have harg : Tendsto (fun n : ℕ ↦ -I * (ε n : ℂ) ^ 2 + (t : ℂ))
          atTop (𝓝 ((0 : ℂ) + (t : ℂ))) := by
        have h0 : Tendsto (fun n : ℕ ↦ -I * (ε n : ℂ) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (-I : ℂ))).mul (hε_c.pow 2)
        exact h0.add tendsto_const_nhds
      exact ((continuousAt_cpow_const ht_slit).tendsto.comp harg).mul tendsto_const_nhds
    have h_dct := MeasureTheory.tendsto_integral_of_dominated_convergence bound
      hF_meas hbound_int hF_bd hF_lim
    have hexp_lim : Tendsto (fun n : ℕ ↦ Complex.exp (-(-I * (ε n : ℂ) ^ 2)))
        atTop (𝓝 (Complex.exp (-(0 : ℂ)))) := by
      have h2 : Tendsto (fun n : ℕ ↦ -(-I * (ε n : ℂ) ^ 2)) atTop (𝓝 (-(0 : ℂ))) := by
        simpa using ((tendsto_const_nhds (x := (-I : ℂ))).mul (hε_c.pow 2)).neg
      exact Complex.continuous_exp.continuousAt.tendsto.comp h2
    have hprod := tendsto_const_nhds (x := Complex.exp (I * (Real.pi : ℂ) / 4) / 2)
      |>.mul (hexp_lim.mul h_dct)
    have hlim_eq : Complex.exp (I * (Real.pi : ℂ) / 4) / 2 *
        (Complex.exp (-(0 : ℂ)) * ∫ t in Set.Ioi (0 : ℝ), fLim t) = gonekFresnelTail 0 := by
      simp [gonekFresnelTail, Complex.upperIncompleteGamma_def, fLim]
    rw [← hlim_eq]
    refine hprod.congr fun n ↦ ?_
    dsimp [gonekFresnelTail, F]
    rw [Complex.upperIncompleteGamma_def]
  exact tendsto_nhds_unique hlhs_lim
    ((htail_lim.sub tendsto_const_nhds).congr fun n ↦ (hftc n).symm)

private lemma norm_gonekFresnelTail_le {x : ℝ} (hx : 0 < x) :
    ‖gonekFresnelTail x‖ ≤ 1 / (2 * x) := by
  dsimp [gonekFresnelTail]
  rw [Complex.upperIncompleteGamma_def, norm_mul, norm_mul, norm_div,
    show I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat,
    show -(-I * (x : ℂ) ^ 2) = ((x ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_bd :
      ‖∫ t in Set.Ioi (0 : ℝ),
          (-I * (x : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(t : ℂ))‖ ≤
        1 / x := by
    have hmaj_int : IntegrableOn (fun t : ℝ ↦ x⁻¹ * Real.exp (-t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).const_mul x⁻¹
    have hpt : ∀ t : ℝ,
        ‖(-I * (x : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(t : ℂ))‖ ≤
          x⁻¹ * Real.exp (-t) := fun t ↦ by
      have him : (-I * (x : ℂ) ^ 2 + (t : ℂ)).im = -(x ^ 2) := by
        simp [sq, Complex.mul_im, Complex.mul_re]
      have hnorm_ge : x ^ 2 ≤ ‖-I * (x : ℂ) ^ 2 + (t : ℂ)‖ := by
        have h1 := Complex.abs_im_le_norm (-I * (x : ℂ) ^ 2 + (t : ℂ))
        rw [him, abs_neg, abs_of_pos (sq_pos_of_pos hx)] at h1
        exact h1
      have hcpow : ‖(-I * (x : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ =
          ‖-I * (x : ℂ) ^ 2 + (t : ℂ)‖ ^ (-1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℂ) - 1 = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
      have hrpow_le : ‖-I * (x : ℂ) ^ 2 + (t : ℂ)‖ ^ (-1 / 2 : ℝ) ≤ x⁻¹ := by
        calc ‖-I * (x : ℂ) ^ 2 + (t : ℂ)‖ ^ (-1 / 2 : ℝ)
            ≤ (x ^ 2) ^ (-1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx) hnorm_ge (by norm_num)
          _ = (x ^ (2 : ℝ)) ^ (-1 / 2 : ℝ) := by rw [Real.rpow_two]
          _ = x ^ ((2 : ℝ) * (-1 / 2 : ℝ)) := (Real.rpow_mul hx.le 2 (-1 / 2)).symm
          _ = x⁻¹ := by norm_num [Real.rpow_neg_one]
      have hexp_norm : ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, hcpow, hexp_norm]
      exact mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
    calc ‖∫ t in Set.Ioi (0 : ℝ),
            (-I * (x : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(t : ℂ))‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), x⁻¹ * Real.exp (-t) :=
          MeasureTheory.norm_integral_le_of_norm_le hmaj_int (Eventually.of_forall hpt)
      _ = x⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) :=
          MeasureTheory.integral_const_mul _ _
      _ = 1 / x := by rw [integral_exp_neg_Ioi_zero, mul_one, one_div]
  calc (1 / 2 : ℝ) *
        ‖∫ t in Set.Ioi (0 : ℝ),
            (-I * (x : ℂ) ^ 2 + (t : ℂ)) ^ ((1 / 2 : ℂ) - 1) * Complex.exp (-(t : ℂ))‖
      ≤ (1 / 2 : ℝ) * (1 / x) := mul_le_mul_of_nonneg_left hint_bd (by norm_num)
    _ = 1 / (2 * x) := by ring

private lemma div_mem_Ioo_three_quarters {t₀ u : ℝ} (ht₀ : 0 < t₀)
    (hu : u ∈ Set.Icc (-t₀ / 2) (t₀ / 2)) :
    u / t₀ ∈ Set.Ioo (-3 / 4 : ℝ) (3 / 4) :=
  ⟨by rw [lt_div_iff₀ ht₀]; linarith [hu.1], by rw [div_lt_iff₀ ht₀]; linarith [hu.2]⟩

private lemma exists_integral_deriv_saddlePsi_exp_fresnel {t₀ : ℝ} (ht₀_pos : 0 < t₀) :
    ∃ a b : ℝ, Real.sqrt t₀ / 4 ≤ a ∧ Real.sqrt t₀ / 4 ≤ b ∧
      ∫ u in (-t₀ / 2)..(t₀ / 2),
        ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
          Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)) =
      Complex.exp (-I * (t₀ : ℂ)) * ((Real.sqrt (2 * t₀) : ℝ) : ℂ) *
        (2 * gonekFresnelTail 0 - (gonekFresnelTail a + gonekFresnelTail b)) := by
  have hab : -t₀ / 2 ≤ t₀ / 2 := by linarith
  set f : ℝ → ℝ := fun u ↦ Real.sqrt t₀ * saddlePsi (u / t₀)
  set f' : ℝ → ℝ := fun u ↦ (Real.sqrt t₀)⁻¹ * deriv saddlePsi (u / t₀)
  have hf : ∀ u ∈ [[-t₀ / 2, t₀ / 2]], HasDerivAt f (f' u) u := fun u hu' ↦ by
    rw [Set.uIcc_of_le hab] at hu'
    have hux := div_mem_Ioo_three_quarters ht₀_pos hu'
    have hpsi_d : HasDerivAt saddlePsi (deriv saddlePsi (u / t₀)) (u / t₀) :=
      ((contDiffOn_saddlePsi.differentiableOn (by simp) (u / t₀) hux).differentiableAt
        (isOpen_Ioo.mem_nhds hux)).hasDerivAt
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / t₀) t₀⁻¹ u := by
      simpa using (hasDerivAt_id' u).div_const t₀
    refine ((hpsi_d.comp u hdiv).const_mul (Real.sqrt t₀)).congr_deriv ?_
    dsimp [f']
    have hsq : Real.sqrt t₀ * t₀⁻¹ = (Real.sqrt t₀)⁻¹ := by
      calc Real.sqrt t₀ * t₀⁻¹ = Real.sqrt t₀ * (Real.sqrt t₀ ^ 2)⁻¹ := by
            rw [Real.sq_sqrt ht₀_pos.le]
        _ = (Real.sqrt t₀)⁻¹ := by field_simp [(Real.sqrt_pos.mpr ht₀_pos).ne']
    rw [mul_comm (deriv saddlePsi (u / t₀)) t₀⁻¹, ← mul_assoc, hsq]
  have hf'_cont : ContinuousOn f' [[-t₀ / 2, t₀ / 2]] := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (contDiffOn_deriv_saddlePsi.continuousOn.comp
      ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) _).div_const _)
      fun u hu' ↦ div_mem_Ioo_three_quarters ht₀_pos hu')
  have hcov : ∫ u in (-t₀ / 2)..(t₀ / 2),
      ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
        Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)) =
      Complex.exp (-I * (t₀ : ℂ)) * ((Real.sqrt (2 * t₀) : ℝ) : ℂ) *
        ∫ y in (f (-t₀ / 2))..(f (t₀ / 2)), Complex.exp (I * (y : ℂ) ^ 2) := by
    have h1 : ∀ u : ℝ, Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)) =
        Complex.exp (-I * (t₀ : ℂ)) * Complex.exp (I * (f u : ℂ) ^ 2) := fun u ↦ by
      have hfu : (f u : ℂ) ^ 2 = ((t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ) := by
        dsimp [f]
        rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt ht₀_pos.le]
      rw [← Complex.exp_add, hfu]
      congr 1; push_cast; ring
    have h2 : ∀ u : ℝ, ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) =
        ((Real.sqrt (2 * t₀) : ℝ) : ℂ) * (f' u : ℂ) := fun u ↦ by
      dsimp [f']
      rw [← Complex.ofReal_mul]
      congr 1
      rw [Real.sqrt_mul zero_le_two]
      calc Real.sqrt 2 * deriv saddlePsi (u / t₀)
          = Real.sqrt 2 * ((Real.sqrt t₀ * (Real.sqrt t₀)⁻¹) * deriv saddlePsi (u / t₀)) := by
            rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr ht₀_pos).ne', one_mul]
        _ = Real.sqrt 2 * Real.sqrt t₀ * ((Real.sqrt t₀)⁻¹ * deriv saddlePsi (u / t₀)) := by ring
    have hpull : (∫ u in (-t₀ / 2)..(t₀ / 2),
        ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
          Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))) =
        Complex.exp (-I * (t₀ : ℂ)) * ((Real.sqrt (2 * t₀) : ℝ) : ℂ) *
          ∫ u in (-t₀ / 2)..(t₀ / 2), f' u • Complex.exp (I * (f u : ℂ) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [h1 u, h2 u, Complex.real_smul]
      ring
    have hcomp_int := intervalIntegral.integral_deriv_smul_comp
      (g := fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) hf hf'_cont (by fun_prop)
    dsimp only [Function.comp_def] at hcomp_int
    rw [hpull, hcomp_int]
  set a : ℝ := -f (-t₀ / 2)
  set b : ℝ := f (t₀ / 2)
  have hfa : f (-t₀ / 2) = -a := by ring
  have hsq_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_ge : Real.sqrt t₀ / 4 ≤ a := by
    have ha_eq : a = (Real.sqrt t₀ / 2) * Real.sqrt (saddleH (-1 / 2)) := by
      dsimp [a, f, saddlePsi]
      rw [(show (-t₀ / 2) / t₀ = -1 / 2 by field_simp [ht₀_pos.ne'])]
      ring
    rw [ha_eq]
    have hsq : 1 / 2 ≤ Real.sqrt (saddleH (-1 / 2)) :=
      hsq_quarter.symm.trans_le (Real.sqrt_le_sqrt (quarter_le_saddleH (by norm_num)))
    nlinarith [Real.sqrt_nonneg t₀]
  have hb_ge : Real.sqrt t₀ / 4 ≤ b := by
    dsimp [b, f, saddlePsi]
    rw [(show (t₀ / 2) / t₀ = 1 / 2 by field_simp [ht₀_pos.ne'])]
    have hsq : 1 / 2 ≤ Real.sqrt (saddleH (1 / 2)) :=
      hsq_quarter.symm.trans_le (Real.sqrt_le_sqrt (quarter_le_saddleH (by norm_num)))
    nlinarith [Real.sqrt_nonneg t₀]
  have hsplit_int : ∫ y in (-a)..b, Complex.exp (I * (y : ℂ) ^ 2) =
      (∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2)) +
        (∫ y in (0 : ℝ)..b, Complex.exp (I * (y : ℂ) ^ 2)) := by
    have hint_neg : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) volume (-a) 0 :=
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)).intervalIntegrable _ _
    have hint_pos : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) volume 0 b :=
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    congr 1
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun y _ ↦ by simp
  refine ⟨a, b, ha_ge, hb_ge, ?_⟩
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_ge
  rw [hcov, hfa, hsplit_int, intervalIntegral_exp_I_sq_zero_to ha_pos,
    intervalIntegral_exp_I_sq_zero_to hb_pos]
  ring

private lemma norm_integral_saddle_fresnel_le {c r : ℝ} (hc : c ∈ Set.Icc (1 / 100 : ℝ) 2)
    (ht₀ : 16 < 2 * Real.pi * r) :
    let t₀ : ℝ := 2 * Real.pi * r
    ‖(gonekAmp c t₀ : ℂ) *
        (∫ u in (-t₀ / 2)..(t₀ / 2),
          ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
            Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))) -
        Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
          Complex.exp (-I * (t₀ : ℂ))‖ ≤
      12 * t₀ ^ (c - 1 / 2) := by
  intro t₀
  have ht₀_pos : 0 < t₀ := by linarith
  obtain ⟨a, b, ha_ge, hb_ge, hcov⟩ := exists_integral_deriv_saddlePsi_exp_fresnel ht₀_pos
  have hmain_id : (gonekAmp c t₀ : ℂ) * (Complex.exp (-I * (t₀ : ℂ)) *
      ((Real.sqrt (2 * t₀) : ℝ) : ℂ) * (2 * gonekFresnelTail 0)) =
      Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
        Complex.exp (-I * (t₀ : ℂ)) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h0_eq : 2 * gonekFresnelTail 0 =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp (I * (Real.pi : ℂ) / 4) := by
      rw [gonekFresnelTail_zero]; ring
    have hreal_eq : gonekAmp c t₀ * (Real.sqrt (2 * t₀) * Real.sqrt Real.pi) = r ^ c := by
      rw [gonekAmp_def]
      have hrt : (2 * Real.pi)⁻¹ * (Real.sqrt (2 * t₀) * Real.sqrt Real.pi) =
          (t₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow]
        calc (2 * Real.pi)⁻¹ * Real.sqrt (2 * t₀ * Real.pi)
            = Real.sqrt ((2 * Real.pi)⁻¹ ^ 2) * Real.sqrt (2 * t₀ * Real.pi) := by
              rw [Real.sqrt_sq (inv_nonneg.mpr h2pi_pos.le)]
          _ = Real.sqrt ((2 * Real.pi)⁻¹ ^ 2 * (2 * t₀ * Real.pi)) := by
              rw [← Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (t₀ / (2 * Real.pi)) := by
              congr 1; field_simp [h2pi_pos.ne']
      calc (2 * Real.pi)⁻¹ * (t₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
            (Real.sqrt (2 * t₀) * Real.sqrt Real.pi)
          = (t₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
              ((2 * Real.pi)⁻¹ * (Real.sqrt (2 * t₀) * Real.sqrt Real.pi)) := by ring
        _ = (t₀ / (2 * Real.pi)) ^ (c - 1 / 2) * (t₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
            rw [hrt]
        _ = (t₀ / (2 * Real.pi)) ^ c := by
            rw [← Real.rpow_add (div_pos ht₀_pos h2pi_pos), show c - 1 / 2 + 1 / 2 = c by ring]
        _ = r ^ c := by
            rw [(show t₀ / (2 * Real.pi) = r by dsimp [t₀]; field_simp [h2pi_pos.ne'])]
    calc (gonekAmp c t₀ : ℂ) * (Complex.exp (-I * (t₀ : ℂ)) * ((Real.sqrt (2 * t₀) : ℝ) : ℂ) *
          (2 * gonekFresnelTail 0))
        = ((gonekAmp c t₀ * (Real.sqrt (2 * t₀) * Real.sqrt Real.pi) : ℝ) : ℂ) *
            Complex.exp (I * (Real.pi : ℂ) / 4) * Complex.exp (-I * (t₀ : ℂ)) := by
          rw [h0_eq]; push_cast; ring
      _ = _ := by rw [hreal_eq]; ring
  have htail_bd : ∀ x : ℝ, Real.sqrt t₀ / 4 ≤ x →
      ‖gonekFresnelTail x‖ ≤ 4 / Real.sqrt t₀ := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
    refine (norm_gonekFresnelTail_le hx_pos).trans ?_
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr ht₀_pos)]
    linarith
  rw [hcov]
  set err_f : ℂ := gonekFresnelTail a + gonekFresnelTail b
  rw [mul_sub, mul_sub, ← hmain_id]
  simp only [sub_sub_cancel_left, norm_neg]
  have herr_bd : ‖err_f‖ ≤ 8 / Real.sqrt t₀ :=
    ((norm_add_le _ _).trans (add_le_add (htail_bd a ha_ge) (htail_bd b hb_ge))).trans_eq
      (by ring)
  have hexp_norm : ‖Complex.exp (-I * (t₀ : ℂ))‖ = 1 := by
    rw [show -I * (t₀ : ℂ) = ((-t₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, norm_mul, hexp_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (gonekAmp_nonneg ht₀_pos.le), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hrt_prod : Real.sqrt (2 * t₀) * (8 / Real.sqrt t₀) = 8 * Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr ht₀_pos).ne']
  have hsq2_le : 8 * Real.sqrt 2 ≤ 12 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  calc gonekAmp c t₀ * (Real.sqrt (2 * t₀) * ‖err_f‖)
      ≤ t₀ ^ (c - 1 / 2) * (Real.sqrt (2 * t₀) * (8 / Real.sqrt t₀)) := by
        gcongr
        exact gonekAmp_le_rpow hc.1 ht₀_pos
    _ = t₀ ^ (c - 1 / 2) * (8 * Real.sqrt 2) := by rw [hrt_prod]
    _ ≤ t₀ ^ (c - 1 / 2) * 12 := by gcongr
    _ = 12 * t₀ ^ (c - 1 / 2) := by ring

private lemma norm_saddle_piece_near_le {c T r : ℝ} (hc : c ∈ Set.Icc (1 / 100 : ℝ) 2)
    (hr : 0 < r) (ht₀ : 16 < 2 * Real.pi * r)
    (hnear : |T - 2 * Real.pi * r| ≤ 2 * Real.sqrt (2 * Real.pi * r)) :
    let t₀ : ℝ := 2 * Real.pi * r
    let β : ℝ := min T (3 * t₀ / 2)
    ‖(gonekAmp c t₀ : ℂ) * (∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ))) -
        (if t₀ ≤ T then
          Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
        else 0)‖ ≤
      100 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by
  intro t₀ β
  have ht₀_pos : 0 < t₀ := by linarith
  have h2rt_lt : 2 * Real.sqrt t₀ < t₀ / 2 := by
    have h4 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrt4 : (4 : ℝ) < Real.sqrt t₀ := h4.trans_lt (Real.sqrt_lt_sqrt (by norm_num) ht₀)
    nlinarith [Real.sq_sqrt ht₀_pos.le]
  have hleft_le : t₀ / 2 ≤ t₀ - 2 * Real.sqrt t₀ := by linarith
  have hright_le : t₀ - 2 * Real.sqrt t₀ ≤ T := by linarith [(abs_le.mp hnear).1]
  have hT_pos : 0 < T := by linarith
  have hc_pos : 0 < c := by linarith [hc.1]
  have hden_pos : 0 < |T - t₀| + Real.sqrt T := by positivity
  have hamp_bd : gonekAmp c t₀ ≤ t₀ ^ (c - 1 / 2) := gonekAmp_le_rpow hc.1 ht₀_pos
  have hamp_nn : 0 ≤ gonekAmp c t₀ := gonekAmp_nonneg ht₀_pos.le
  have hT_hi : T < 3 * t₀ / 2 := by linarith [(abs_le.mp hnear).2]
  have hβ_eq : β = T := min_eq_left hT_hi.le
  have ht₀_le_2T : t₀ ≤ 2 * T := by linarith
  have hlog_bd : ∀ t ∈ Set.Icc (t₀ / 2) (t₀ - 2 * Real.sqrt t₀),
      2 / Real.sqrt t₀ ≤ |Real.log (t / t₀)| := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt1 : t / t₀ < 1 := by
      rw [div_lt_one ht₀_pos]; linarith [ht.2, Real.sqrt_pos.mpr ht₀_pos]
    have hlog_neg : Real.log (t / t₀) < 0 := Real.log_neg (div_pos ht_pos ht₀_pos) hlt1
    have h1 := Real.log_le_sub_one_of_pos (div_pos ht_pos ht₀_pos)
    rw [abs_of_neg hlog_neg]
    calc 2 / Real.sqrt t₀ = (2 * Real.sqrt t₀) / Real.sqrt t₀ ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr ht₀_pos).ne']
      _ = (2 * Real.sqrt t₀) / t₀ := by rw [Real.sq_sqrt ht₀_pos.le]
      _ ≤ (t₀ - t) / t₀ := div_le_div_of_nonneg_right (by linarith [ht.2]) ht₀_pos.le
      _ = 1 - t / t₀ := by field_simp [ht₀_pos.ne']
      _ ≤ -Real.log (t / t₀) := by linarith
  have hne : ∀ t ∈ Set.Icc (t₀ / 2) (t₀ - 2 * Real.sqrt t₀), t ≠ t₀ := fun t ht h0 ↦ by
    have h := hlog_bd t ht; rw [h0, div_self ht₀_pos.ne', Real.log_one, abs_zero] at h
    linarith [div_pos two_pos (Real.sqrt_pos.mpr ht₀_pos)]
  have hleft_norm : ‖∫ t in (t₀ / 2)..(t₀ - 2 * Real.sqrt t₀),
      Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤ 2 * Real.sqrt t₀ := by
    refine (norm_integral_exp_phase_ibp_le ht₀_pos (by linarith) hleft_le
      (div_pos two_pos (Real.sqrt_pos.mpr ht₀_pos)) hne hlog_bd).trans_eq ?_
    field_simp; norm_num
  have hright_norm : ‖∫ t in (t₀ - 2 * Real.sqrt t₀)..T,
      Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤ 4 * Real.sqrt t₀ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ by
      rw [show I * (gonekPhase t₀ t : ℂ) = ((gonekPhase t₀ t : ℝ) : ℂ) * I by ring,
        Complex.norm_exp_ofReal_mul_I]).trans ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hright_le)]
    linarith [(abs_le.mp hnear).2]
  have hint_all : ‖∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤
      6 * Real.sqrt t₀ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_I_gonekPhase ht₀_pos (by linarith) hleft_le)
      (intervalIntegrable_exp_I_gonekPhase ht₀_pos (by linarith) hright_le)]
    exact (norm_add_le _ _).trans (by linarith)
  have ht₀_pow : t₀ ^ c ≤ 4 * T ^ c := by
    calc t₀ ^ c ≤ (2 * T) ^ c := Real.rpow_le_rpow ht₀_pos.le ht₀_le_2T hc_pos.le
      _ = 2 ^ c * T ^ c := Real.mul_rpow zero_le_two hT_pos.le
      _ ≤ 2 ^ (2 : ℝ) * T ^ c :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.2) (Real.rpow_nonneg hT_pos.le _)
      _ = 4 * T ^ c := by norm_num
  have h_int_bd : gonekAmp c t₀ * ‖∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤
      24 * T ^ c := by
    calc gonekAmp c t₀ * ‖∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ))‖
        ≤ t₀ ^ (c - 1 / 2) * (6 * Real.sqrt t₀) :=
          mul_le_mul hamp_bd hint_all (norm_nonneg _) (Real.rpow_nonneg ht₀_pos.le _)
      _ = 6 * (t₀ ^ (c - 1 / 2) * t₀ ^ (1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
      _ = 6 * t₀ ^ c := by rw [← Real.rpow_add ht₀_pos, show c - 1 / 2 + 1 / 2 = c by ring]
      _ ≤ 6 * (4 * T ^ c) := by gcongr
      _ = 24 * T ^ c := by ring
  have hind_bd : ‖if t₀ ≤ T then
      Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
      else 0‖ ≤ T ^ c := by
    split_ifs
    · rw [norm_mul, norm_mul,
        show I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show -I * (t₀ : ℂ) = ((-t₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
      exact Real.rpow_le_rpow hr.le (by nlinarith [Real.two_le_pi]) hc_pos.le
    · rw [norm_zero]; exact Real.rpow_nonneg hT_pos.le _
  have hden_le : |T - t₀| + Real.sqrt T ≤ 4 * Real.sqrt T := by
    have hrt : Real.sqrt t₀ ≤ Real.sqrt 2 * Real.sqrt T := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt ht₀_le_2T
    have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    nlinarith [Real.sqrt_nonneg T]
  have hTc_bd : T ^ c ≤ 4 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by
    have h1 : T ^ c * (|T - t₀| + Real.sqrt T) ≤ T ^ c * (4 * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hT_pos.le _)
    have h2 : T ^ c * Real.sqrt T = T ^ (c + 1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]
    rw [← mul_div_assoc, le_div_iff₀ hden_pos]
    linarith
  rw [hβ_eq]
  calc ‖(gonekAmp c t₀ : ℂ) * (∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ))) -
          (if t₀ ≤ T then
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
              Complex.exp (-I * (t₀ : ℂ))
          else 0)‖
      ≤ ‖(gonekAmp c t₀ : ℂ) *
            (∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ)))‖ +
          ‖if t₀ ≤ T then
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
              Complex.exp (-I * (t₀ : ℂ))
          else 0‖ := norm_sub_le _ _
    _ ≤ 24 * T ^ c + T ^ c := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp_nn]
        exact h_int_bd
    _ ≤ 100 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by linarith

private lemma norm_saddle_piece_below_le {c T t₀ : ℝ} (hc : c ∈ Set.Icc (1 / 100 : ℝ) 2)
    (ht₀_pos : 0 < t₀) (hT : t₀ / 2 < T) (hT_lt : T < t₀ - 2 * Real.sqrt t₀) :
    let β : ℝ := min T (3 * t₀ / 2)
    ‖(gonekAmp c t₀ : ℂ) * (∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ)))‖ ≤
      36 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by
  intro β
  have hT_pos : 0 < T := by linarith
  have hT_lt_t₀ : T < t₀ := by linarith [Real.sqrt_nonneg t₀]
  have hden_pos : 0 < |T - t₀| + Real.sqrt T := by positivity
  have hamp_bd : gonekAmp c t₀ ≤ t₀ ^ (c - 1 / 2) := gonekAmp_le_rpow hc.1 ht₀_pos
  have hamp_nn : 0 ≤ gonekAmp c t₀ := gonekAmp_nonneg ht₀_pos.le
  have hβ_eq : β = T := min_eq_left (by linarith)
  have hdiff_pos : 0 < |T - t₀| := abs_pos.mpr (sub_ne_zero.mpr hT_lt_t₀.ne)
  have hlog_bd : ∀ t ∈ Set.Icc (t₀ / 2) T, |T - t₀| / t₀ ≤ |Real.log (t / t₀)| := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt1 : t / t₀ < 1 := by rw [div_lt_one ht₀_pos]; linarith [ht.2]
    have hlog_neg : Real.log (t / t₀) < 0 := Real.log_neg (div_pos ht_pos ht₀_pos) hlt1
    have h1 := Real.log_le_sub_one_of_pos (div_pos ht_pos ht₀_pos)
    rw [abs_of_neg hlog_neg, abs_of_neg (sub_neg.mpr hT_lt_t₀)]
    calc -(T - t₀) / t₀ = (t₀ - T) / t₀ := by ring
      _ ≤ (t₀ - t) / t₀ := div_le_div_of_nonneg_right (by linarith [ht.2]) ht₀_pos.le
      _ = 1 - t / t₀ := by field_simp [ht₀_pos.ne']
      _ ≤ -Real.log (t / t₀) := by linarith
  have hne : ∀ t ∈ Set.Icc (t₀ / 2) T, t ≠ t₀ := fun t ht ↦ (lt_of_le_of_lt ht.2 hT_lt_t₀).ne
  have hint_bd : ‖∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤
      4 * t₀ / |T - t₀| := by
    refine (norm_integral_exp_phase_ibp_le ht₀_pos (by linarith) hT.le
      (div_pos hdiff_pos ht₀_pos) hne hlog_bd).trans_eq ?_
    field_simp [hdiff_pos.ne', ht₀_pos.ne']
  have ht₀_pow : t₀ ^ (c + 1 / 2) ≤ 6 * T ^ (c + 1 / 2) := by
    have ht₀_le : t₀ ≤ 2 * T := by linarith
    calc t₀ ^ (c + 1 / 2) ≤ (2 * T) ^ (c + 1 / 2) :=
          Real.rpow_le_rpow ht₀_pos.le ht₀_le (by linarith [hc.1])
      _ = 2 ^ (c + 1 / 2) * T ^ (c + 1 / 2) := Real.mul_rpow zero_le_two hT_pos.le
      _ ≤ 2 ^ (5 / 2 : ℝ) * T ^ (c + 1 / 2) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hc.2]))
            (Real.rpow_nonneg hT_pos.le _)
      _ ≤ 6 * T ^ (c + 1 / 2) := by
          gcongr
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos,
            ← Real.sqrt_eq_rpow]
          nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hden_cmp : |T - t₀| + Real.sqrt T ≤ (3 / 2) * |T - t₀| := by
    have h1 : Real.sqrt T ≤ Real.sqrt t₀ := Real.sqrt_le_sqrt hT_lt_t₀.le
    have h2 : 2 * Real.sqrt t₀ < |T - t₀| := by rw [abs_of_neg (sub_neg.mpr hT_lt_t₀)]; linarith
    linarith
  rw [hβ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hamp_nn]
  calc gonekAmp c t₀ * ‖∫ t in (t₀ / 2)..T, Complex.exp (I * (gonekPhase t₀ t : ℂ))‖
      ≤ t₀ ^ (c - 1 / 2) * (4 * t₀ / |T - t₀|) :=
        mul_le_mul hamp_bd hint_bd (norm_nonneg _) (Real.rpow_nonneg ht₀_pos.le _)
    _ = 4 * (t₀ ^ (c - 1 / 2) * t₀ ^ (1 : ℝ)) / |T - t₀| := by rw [Real.rpow_one]; ring
    _ = 4 * t₀ ^ (c + 1 / 2) / |T - t₀| := by
        rw [← Real.rpow_add ht₀_pos, show c - 1 / 2 + 1 = c + 1 / 2 by ring]
    _ ≤ 4 * (6 * T ^ (c + 1 / 2)) / |T - t₀| := by gcongr
    _ = 24 * (T ^ (c + 1 / 2) / |T - t₀|) := by ring
    _ ≤ 36 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hdiff_pos hden_pos]
        nlinarith [Real.rpow_nonneg hT_pos.le (c + 1 / 2)]

private lemma exists_norm_saddle_full_interval_le :
    ∃ C_full > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ r : ℝ, 16 < 2 * Real.pi * r →
      let t₀ : ℝ := 2 * Real.pi * r
      ‖(gonekAmp c t₀ : ℂ) *
          (∫ t in (t₀ / 2)..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))) -
          Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
            Complex.exp (-I * (t₀ : ℂ))‖ ≤
        C_full * t₀ ^ (c - 1 / 2) := by
  obtain ⟨C_q, hC_q, hQ_err⟩ := norm_integral_saddle_Q_error_le
  refine ⟨C_q + 12, by positivity, fun c hc r ht₀ ↦ ?_⟩
  intro t₀
  have ht₀_pos : 0 < t₀ := by linarith
  have hab : -t₀ / 2 ≤ t₀ / 2 := by linarith
  have hshift : ∫ t in (t₀ / 2)..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ)) =
      ∫ u in (-t₀ / 2)..(t₀ / 2),
        Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)) := by
    have hc1 := intervalIntegral.integral_comp_add_left
      (fun t : ℝ ↦ Complex.exp (I * (gonekPhase t₀ t : ℂ))) t₀ (a := -t₀ / 2) (b := t₀ / 2)
    rw [show t₀ + -t₀ / 2 = t₀ / 2 by ring, show t₀ + t₀ / 2 = 3 * t₀ / 2 by ring] at hc1
    rw [← hc1]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    rw [gonekPhase_add_eq ht₀_pos hu]
  have hsplit_u : ∫ u in (-t₀ / 2)..(t₀ / 2),
        Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)) =
      (∫ u in (-t₀ / 2)..(t₀ / 2),
        ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
          Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))) +
        (∫ u in (-t₀ / 2)..(t₀ / 2),
          ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
            Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))) := by
    have hcexp : ContinuousOn (fun u : ℝ ↦
        Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)))
        (Set.Icc (-t₀ / 2) (t₀ / 2)) :=
      Complex.continuous_exp.continuousOn.comp (continuousOn_const.mul
        (Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.add
          (continuousOn_const.mul ((contDiffOn_saddlePsi.continuousOn.comp
            ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) _).div_const _)
            fun u hu ↦ div_mem_Ioo_three_quarters ht₀_pos hu).pow 2)))
          (mapsTo_univ _ _))) (mapsTo_univ _ _)
    have hcd : ContinuousOn (fun u : ℝ ↦
        ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ))
        (Set.Icc (-t₀ / 2) (t₀ / 2)) :=
      Complex.continuous_ofReal.continuousOn.comp (continuousOn_const.mul
        (contDiffOn_deriv_saddlePsi.continuousOn.comp
          ((continuousOn_id : ContinuousOn (fun u : ℝ ↦ u) _).div_const _)
          fun u hu ↦ div_mem_Ioo_three_quarters ht₀_pos hu)) (mapsTo_univ _ _)
    have h1m : ContinuousOn (fun u : ℝ ↦
        ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ))
        (Set.Icc (-t₀ / 2) (t₀ / 2)) := by
      have heq : (fun u : ℝ ↦ ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ)) =
          fun u : ℝ ↦ 1 - ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) := by
        funext u; push_cast; rfl
      rw [heq]
      exact continuousOn_const.sub hcd
    have hi1 : IntervalIntegrable (fun u : ℝ ↦
        ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
          Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)))
        volume (-t₀ / 2) (t₀ / 2) :=
      (h1m.mul hcexp).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun u : ℝ ↦
        ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
          Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ)))
        volume (-t₀ / 2) (t₀ / 2) :=
      (hcd.mul hcexp).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ ↦ by push_cast; ring
  have hQ := hQ_err t₀ ht₀_pos
  have hF := norm_integral_saddle_fresnel_le hc ht₀
  change ‖(gonekAmp c t₀ : ℂ) *
        (∫ u in (-t₀ / 2)..(t₀ / 2),
          ((Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
            Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))) -
        Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
          Complex.exp (-I * (t₀ : ℂ))‖ ≤
      12 * t₀ ^ (c - 1 / 2) at hF
  rw [hshift, hsplit_u, mul_add]
  have h1 : ‖(gonekAmp c t₀ : ℂ) *
      ∫ u in (-t₀ / 2)..(t₀ / 2),
        ((1 - Real.sqrt 2 * deriv saddlePsi (u / t₀) : ℝ) : ℂ) *
          Complex.exp (I * ((-t₀ + t₀ * saddlePsi (u / t₀) ^ 2 : ℝ) : ℂ))‖ ≤
      C_q * t₀ ^ (c - 1 / 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gonekAmp_nonneg ht₀_pos.le),
      mul_comm C_q]
    exact mul_le_mul (gonekAmp_le_rpow hc.1 ht₀_pos) hQ (norm_nonneg _)
      (Real.rpow_nonneg ht₀_pos.le _)
  rw [show ∀ A B M : ℂ, (A + B) - M = (B - M) + A from fun A B M ↦ by ring]
  calc ‖(_ - _) + (gonekAmp c t₀ : ℂ) * _‖
      ≤ ‖_ - _‖ + ‖(gonekAmp c t₀ : ℂ) * _‖ := norm_add_le _ _
    _ ≤ 12 * t₀ ^ (c - 1 / 2) + C_q * t₀ ^ (c - 1 / 2) := add_le_add hF h1
    _ = (C_q + 12) * t₀ ^ (c - 1 / 2) := by ring

private lemma norm_saddle_tail_above_le {c T t₀ : ℝ} (hc1 : (1 / 100 : ℝ) ≤ c)
    (ht₀_pos : 0 < t₀) (hT_gt : t₀ + 2 * Real.sqrt t₀ < T) :
    let β : ℝ := min T (3 * t₀ / 2)
    ‖(gonekAmp c t₀ : ℂ) *
        ∫ t in β..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤
      12 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by
  intro β
  have ht₀_lt_T : t₀ < T := by linarith [Real.sqrt_nonneg t₀]
  have hT_pos : 0 < T := by linarith
  have hden_pos : 0 < |T - t₀| + Real.sqrt T := by positivity
  rcases le_or_gt (3 * t₀ / 2) T with h32 | h32
  · have hβ_eq : β = 3 * t₀ / 2 := min_eq_right h32
    rw [hβ_eq, intervalIntegral.integral_same, mul_zero, norm_zero]
    positivity
  · have hβ_eq : β = T := min_eq_left h32.le
    have hdiff_pos : 0 < |T - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht₀_lt_T.ne')
    have hlog_bd : ∀ t ∈ Set.Icc T (3 * t₀ / 2),
        (2 / 3) * |T - t₀| / t₀ ≤ |Real.log (t / t₀)| := fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hgt1 : 1 < t / t₀ := by rw [one_lt_div ht₀_pos]; linarith [ht.1]
      have hlog_pos : 0 < Real.log (t / t₀) := Real.log_pos hgt1
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht_pos ht₀_pos)
      rw [abs_of_pos hlog_pos, abs_of_pos (sub_pos.mpr ht₀_lt_T)]
      have hsub : 1 - (t / t₀)⁻¹ = (t - t₀) / t := by field_simp [ht₀_pos.ne', ht_pos.ne']
      have hinv_t : 2 / (3 * t₀) ≤ t⁻¹ := by
        rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ ht_pos]
        linarith [ht.2]
      calc (2 / 3) * (T - t₀) / t₀ = (T - t₀) * (2 / (3 * t₀)) := by ring
        _ ≤ (t - t₀) * t⁻¹ :=
            mul_le_mul (by linarith [ht.1]) hinv_t (by positivity) (by linarith [ht.1])
        _ = (t - t₀) / t := by ring
        _ ≤ Real.log (t / t₀) := by linarith
    have hne : ∀ t ∈ Set.Icc T (3 * t₀ / 2), t ≠ t₀ :=
      fun t ht ↦ (by linarith [ht.1] : t₀ < t).ne'
    have hint_bd : ‖∫ t in T..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))‖ ≤
        6 * t₀ / |T - t₀| := by
      refine (norm_integral_exp_phase_ibp_le ht₀_pos hT_pos h32.le
        (div_pos (mul_pos (by norm_num) hdiff_pos) ht₀_pos) hne hlog_bd).trans_eq ?_
      field_simp [hdiff_pos.ne', ht₀_pos.ne']
      ring
    have hden_cmp : |T - t₀| + Real.sqrt T ≤ 2 * |T - t₀| := by
      have h1 : Real.sqrt T ≤ Real.sqrt (3 / 2 * t₀) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (3 / 2 * t₀) ≤ 2 * Real.sqrt t₀ := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt (3 / 2) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        nlinarith [Real.sqrt_nonneg t₀]
      rw [abs_of_pos (sub_pos.mpr ht₀_lt_T)]
      linarith
    have ht₀_pow : t₀ ^ (c + 1 / 2) ≤ T ^ (c + 1 / 2) :=
      Real.rpow_le_rpow ht₀_pos.le ht₀_lt_T.le (by linarith)
    rw [hβ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gonekAmp_nonneg ht₀_pos.le)]
    calc gonekAmp c t₀ * ‖∫ t in T..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))‖
        ≤ t₀ ^ (c - 1 / 2) * (6 * t₀ / |T - t₀|) :=
          mul_le_mul (gonekAmp_le_rpow hc1 ht₀_pos) hint_bd (norm_nonneg _)
            (Real.rpow_nonneg ht₀_pos.le _)
      _ = 6 * (t₀ ^ (c - 1 / 2) * t₀ ^ (1 : ℝ)) / |T - t₀| := by rw [Real.rpow_one]; ring
      _ = 6 * t₀ ^ (c + 1 / 2) / |T - t₀| := by
          rw [← Real.rpow_add ht₀_pos, show c - 1 / 2 + 1 = c + 1 / 2 by ring]
      _ ≤ 6 * T ^ (c + 1 / 2) / |T - t₀| := by gcongr
      _ ≤ 12 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hdiff_pos hden_pos]
          nlinarith [Real.rpow_nonneg hT_pos.le (c + 1 / 2)]

/-- Uniform constant-amplitude stationary-phase estimate on `[t₀ / 2, min T (3 * t₀ / 2)]` for
`16 < t₀ := 2 * π * r` and `t₀ / 2 < T`. -/
theorem norm_saddle_piece_le :
    ∃ C_sad > 0, ∀ c ∈ Set.Icc (1 / 100 : ℝ) 2, ∀ T r : ℝ,
      0 < r → 16 < 2 * Real.pi * r → (2 * Real.pi * r) / 2 < T →
      let t₀ : ℝ := 2 * Real.pi * r
      let β : ℝ := min T (3 * t₀ / 2)
      ‖(gonekAmp c t₀ : ℂ) * (∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ))) -
          (if t₀ ≤ T then
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) * Complex.exp (-I * (t₀ : ℂ))
          else 0)‖ ≤
        C_sad * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) + 1) := by
  obtain ⟨C_full, hC_full, hfull⟩ := exists_norm_saddle_full_interval_le
  set C_sad : ℝ := max C_full 100
  refine ⟨C_sad, by positivity, fun c hc T r hr ht₀ hT ↦ ?_⟩
  intro t₀ β
  have ht₀_pos : 0 < t₀ := by linarith
  have hT_pos : 0 < T := by linarith
  rcases le_or_gt |T - t₀| (2 * Real.sqrt t₀) with hnear | hfar
  · refine (norm_saddle_piece_near_le hc hr ht₀ hnear).trans ?_
    have hC100 : (100 : ℝ) ≤ C_sad := le_max_right _ _
    exact (mul_le_mul_of_nonneg_right hC100 (by positivity)).trans
      (mul_le_mul_of_nonneg_left
        (by linarith [Real.rpow_nonneg hT_pos.le (c - 1 / 2)]) (by positivity))
  · rcases lt_trichotomy T t₀ with hlt | heq | hgt
    · have hT_lt : T < t₀ - 2 * Real.sqrt t₀ := by
        rw [abs_of_neg (sub_neg.mpr hlt)] at hfar; linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)), sub_zero]
      refine (norm_saddle_piece_below_le hc ht₀_pos hT hT_lt).trans ?_
      have hC36 : (36 : ℝ) ≤ C_sad := le_trans (by norm_num) (le_max_right _ _)
      exact (mul_le_mul_of_nonneg_right hC36 (by positivity)).trans
        (mul_le_mul_of_nonneg_left
          (by linarith [Real.rpow_nonneg hT_pos.le (c - 1 / 2)]) (by positivity))
    · exfalso; rw [heq, sub_self, abs_zero] at hfar; linarith [Real.sqrt_pos.mpr ht₀_pos]
    · have hT_gt : t₀ + 2 * Real.sqrt t₀ < T := by
        rw [abs_of_pos (sub_pos.mpr hgt)] at hfar; linarith
      have hβ_lo : t₀ / 2 ≤ β := le_min hT.le (by linarith)
      have hβ_hi : β ≤ 3 * t₀ / 2 := min_le_right _ _
      have hmain_sad : ‖(gonekAmp c t₀ : ℂ) *
            (∫ t in (t₀ / 2)..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))) -
            Complex.exp (I * (Real.pi : ℂ) / 4) * ((r ^ c : ℝ) : ℂ) *
              Complex.exp (-I * (t₀ : ℂ))‖ ≤
          C_full * (T ^ (c - 1 / 2) + 1) := by
        have h1 := hfull c hc r ht₀
        dsimp only at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (rpow_sub_half_le_add_one_saddle (by linarith) hgt.le) hC_full.le)
      have htail_sad := norm_saddle_tail_above_le hc.1 ht₀_pos hT_gt
      have hsplit_int : ∫ t in (t₀ / 2)..β, Complex.exp (I * (gonekPhase t₀ t : ℂ)) =
          (∫ t in (t₀ / 2)..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))) -
            (∫ t in β..(3 * t₀ / 2), Complex.exp (I * (gonekPhase t₀ t : ℂ))) :=
        eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_exp_I_gonekPhase ht₀_pos (by linarith) hβ_lo)
          (intervalIntegrable_exp_I_gonekPhase ht₀_pos (by linarith) hβ_hi))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h), hsplit_int, mul_sub,
        show ∀ A B M : ℂ, (A - B) - M = (A - M) - B from fun A B M ↦ by ring]
      calc ‖(_ - _) - (gonekAmp c t₀ : ℂ) * _‖
          ≤ ‖_ - _‖ + ‖(gonekAmp c t₀ : ℂ) * _‖ := norm_sub_le _ _
        _ ≤ C_full * (T ^ (c - 1 / 2) + 1) +
              12 * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) :=
            add_le_add hmain_sad htail_sad
        _ ≤ C_sad * (T ^ (c - 1 / 2) + 1) +
              C_sad * (T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T)) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (mul_le_mul_of_nonneg_right
                (le_trans (by norm_num) (le_max_right _ _)) (by positivity))
        _ = C_sad * (T ^ (c - 1 / 2) + T ^ (c + 1 / 2) / (|T - t₀| + Real.sqrt T) + 1) := by ring

end RiemannZeta
