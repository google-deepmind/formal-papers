module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
public import Mathlib.Analysis.Complex.Poisson

import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Two-Sided $L^p$ Poisson Kernel Moments and Möbius Derivative Estimates

This module establishes global and local two-sided $L^p$ bounds ($1 \le p$) for the planar
Poisson kernel centered at `0` along `PolydiscHardyCore.circleChar`, together with their exact
transfer to unit-disc Möbius derivatives via the boundary derivative identity:

1. **Circle kernel and Haar bridge**: identification of `AddCircle.toCircle` with
   `PolydiscHardyCore.circleChar`, coincidence of `poissonKernel 0 (r : ℂ) (circleChar θ)` with
   `PolydiscHardyCore.poissonKernel r θ`, closed-ball Haar measure and atomlessness
   (`NullSingletonClass`) of `PolydiscHardyCore.unitCircleMeasure`, unit-mass normalization of
   `poissonKernel 0 w` for `‖w‖ < 1`, and the Lipschitz bound
   `‖circleChar θ - circleChar φ‖ ≤ 2 * Real.pi * dist θ φ`.
2. **Global and local two-sided $L^p$ bounds for the Poisson kernel**: pointwise bounds
   `0 ≤ poissonKernel 0 w (circleChar θ) ≤ 4 / (1 - ‖w‖ ^ 2)`, the global $L^p$ upper bound
   `4 ^ (p - 1) * (1 - ‖w‖ ^ 2) ^ (1 - p)`, the local neighborhood $L^p$ lower bound
   `((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖w‖ ^ 2) ^ (1 - p)` on any neighborhood `V ∈ 𝓝 θ₀`
   when `w` is sufficiently close to `circleChar θ₀`, and the corresponding global $L^p$ lower
   bound.
3. **Möbius derivative identity and $L^p$ moments**: complex differentiability of
   `w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))`, the unit-circle derivative modulus identity
   `‖deriv ... ζ‖ = poissonKernel 0 a ζ` for `‖u‖ = 1`, `‖a‖ < 1`, `‖ζ‖ = 1`, and the resulting
   global and local two-sided $L^p$ derivative moment estimates.
4. **Non-vacuity and sharpness witnesses**: unit mass at `p = 1`, radial blow-up as `r ↗ 1` for
   `p > 1`, and explicit finite positive bounds at `(u, a, p) = (1, 1 / 2, 2)`.

## Main declarations

* Circle kernel & Haar bridge: `Complex.toCircle_eq_circleChar`,
  `Complex.poissonKernel_zero_ofReal_circleChar`, `Complex.unitCircleMeasure_closedBall`,
  `Complex.noAtoms_unitCircleMeasure`, `Complex.integral_poissonKernel_zero_circleChar`,
  `Complex.norm_circleChar_sub_le`.
* Global & local $L^p$ Poisson bounds: `Complex.poissonKernel_zero_circleChar_nonneg`,
  `Complex.poissonKernel_zero_circleChar_le`, `Complex.lintegral_poissonKernel_rpow_le`,
  `Complex.exists_pos_nhds_lintegral_poissonKernel_rpow_ge`,
  `Complex.lintegral_poissonKernel_rpow_ge`.
* Möbius derivative identity & moments: `Complex.hasDerivAt_moebius_mul`,
  `Complex.norm_deriv_moebius_mul_eq_poissonKernel`,
  `Complex.lintegral_enorm_deriv_moebius_rpow_le`,
  `Complex.exists_pos_nhds_lintegral_enorm_deriv_moebius_rpow_ge`,
  `Complex.lintegral_enorm_deriv_moebius_rpow_ge`.
* Sharpness & non-vacuity witnesses: `Complex.lintegral_poissonKernel_rpow_one`,
  `Complex.tendsto_lintegral_poissonKernel_rpow_nhds_top`,
  `Complex.tendsto_lintegral_poissonKernel_rpow_atTop`,
  `Complex.lintegral_enorm_deriv_moebius_rpow_half_two`.

## References

* Alan Sola, *A note on polydegree $(n,1)$ rational inner functions, slice matrices, and
  singularities*, arXiv:2207.08961 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Section 1: Circle Kernel and Haar Bridge -/

section CircleBridge

/-- `AddCircle.toCircle` agrees with `PolydiscHardyCore.circleChar` on `AddCircle (1 : ℝ)`. -/
theorem toCircle_eq_circleChar (θ : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle θ : ℂ) = PolydiscHardyCore.circleChar θ := by
  rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_one]

/-- The planar Poisson kernel `poissonKernel 0 (r : ℂ) (circleChar θ)` agrees with
`PolydiscHardyCore.poissonKernel r θ` for all real `r` and `θ : AddCircle (1 : ℝ)`. -/
theorem poissonKernel_zero_ofReal_circleChar (r : ℝ) (θ : AddCircle (1 : ℝ)) :
    poissonKernel 0 (r : ℂ) (PolydiscHardyCore.circleChar θ) =
      PolydiscHardyCore.poissonKernel r θ := by
  rw [poissonKernel_def, PolydiscHardyCore.poissonKernel_def, sub_zero, sub_zero,
    PolydiscHardyCore.norm_circleChar, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  have hnorm : ‖(1 : ℂ) - (r : ℂ) * PolydiscHardyCore.circleChar θ‖ =
      ‖PolydiscHardyCore.circleChar θ - (r : ℂ)‖ := by
    have hconj : ‖(1 : ℂ) - (r : ℂ) * PolydiscHardyCore.circleChar θ‖ =
        ‖(1 : ℂ) - (r : ℂ) * star (PolydiscHardyCore.circleChar θ)‖ := by
      have hst : star ((1 : ℂ) - (r : ℂ) * PolydiscHardyCore.circleChar θ) =
          (1 : ℂ) - (r : ℂ) * star (PolydiscHardyCore.circleChar θ) := by
        simp
      rw [← hst, norm_star]
    have hmul : PolydiscHardyCore.circleChar θ *
        ((1 : ℂ) - (r : ℂ) * star (PolydiscHardyCore.circleChar θ)) =
        PolydiscHardyCore.circleChar θ - (r : ℂ) := by
      have hcs : PolydiscHardyCore.circleChar θ * star (PolydiscHardyCore.circleChar θ) = 1 := by
        have hm := Complex.mul_conj (PolydiscHardyCore.circleChar θ)
        have hns : Complex.normSq (PolydiscHardyCore.circleChar θ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, PolydiscHardyCore.norm_circleChar, one_pow]
        rw [hns, Complex.ofReal_one] at hm
        simp [RCLike.star_def]
      calc
        PolydiscHardyCore.circleChar θ *
            ((1 : ℂ) - (r : ℂ) * star (PolydiscHardyCore.circleChar θ))
            = PolydiscHardyCore.circleChar θ - (r : ℂ) *
              (PolydiscHardyCore.circleChar θ * star (PolydiscHardyCore.circleChar θ)) := by ring
        _ = PolydiscHardyCore.circleChar θ - (r : ℂ) := by rw [hcs, mul_one]
    rw [hconj, ← hmul, norm_mul, PolydiscHardyCore.norm_circleChar, one_mul]
  rw [hnorm]

/-- Measure of a closed ball on `AddCircle (1 : ℝ)` under `PolydiscHardyCore.unitCircleMeasure`. -/
theorem unitCircleMeasure_closedBall (θ : AddCircle (1 : ℝ)) (ε : ℝ) :
    PolydiscHardyCore.unitCircleMeasure (Metric.closedBall θ ε) =
      ENNReal.ofReal (min 1 (2 * ε)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = PolydiscHardyCore.unitCircleMeasure := by
    rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul]
  rw [← hvol, AddCircle.volume_closedBall]

/-- `PolydiscHardyCore.unitCircleMeasure` has no atoms (`NullSingletonClass`). -/
theorem noAtoms_unitCircleMeasure :
    MeasureTheory.NullSingletonClass PolydiscHardyCore.unitCircleMeasure :=
  ⟨fun θ ↦ by simpa using unitCircleMeasure_closedBall θ 0⟩

/-- Normalization of the planar Poisson kernel over `AddCircle (1 : ℝ)` for `‖w‖ < 1`. -/
theorem integral_poissonKernel_zero_circleChar {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ, poissonKernel 0 w (PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure = 1 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def]
  have hcomp :
      ∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 w (1 * (AddCircle.toCircle θ : ℂ) + 0) ∂AddCircle.haarAddCircle =
        Real.circleAverage (poissonKernel 0 w) 0 1 :=
    AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) (poissonKernel 0 w) 0 1
  simp only [one_mul, add_zero, toCircle_eq_circleChar] at hcomp
  rw [hcomp]
  have hwball : w ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  exact TauCeti.circleAverage_poissonKernel hwball

private lemma norm_circleChar_sub_one_le (ψ : AddCircle (1 : ℝ)) :
    ‖PolydiscHardyCore.circleChar ψ - 1‖ ≤ 2 * Real.pi * ‖ψ‖ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε : 0 < δ / (2 * Real.pi) := div_pos hδ hpi
  obtain ⟨t, ht_eq, ht_norm⟩ := QuotientAddGroup.exists_norm_mk_lt ψ hε
  let f : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f x * (2 * Real.pi * Complex.I)) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * Complex.I * (y : ℂ))
        (2 * Real.pi * Complex.I) x := by
      have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa [mul_one] using hx.const_mul (2 * Real.pi * Complex.I)
    exact hlin.cexp
  have hderiv_norm : ∀ x : ℝ, ‖deriv f x‖ ≤ 2 * Real.pi := fun x ↦ by
    rw [(hf_deriv x).deriv, norm_mul]
    have hfn : ‖f x‖ = 1 := by
      have harg : (2 * Real.pi * Complex.I * (x : ℂ)) =
          ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show f x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) from rfl, harg,
        Complex.norm_exp_ofReal_mul_I]
    have hcn : ‖(2 : ℂ) * ↑Real.pi * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one]
      have : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    rw [hfn, one_mul, hcn]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hf_deriv x).differentiableAt) (fun x _ ↦ hderiv_norm x)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  have hf0 : f 0 = 1 := by simp [f]
  have hft : f t = PolydiscHardyCore.circleChar ψ := by
    rw [← ht_eq, PolydiscHardyCore.circleChar_coe_real]
  rw [hf0, hft, sub_zero] at hmvt
  have hmul : 2 * Real.pi * ‖t‖ ≤ 2 * Real.pi * ‖ψ‖ + δ := by
    have h1 := mul_le_mul_of_nonneg_left ht_norm.le hpi.le
    calc
      2 * Real.pi * ‖t‖ ≤ 2 * Real.pi * (‖ψ‖ + δ / (2 * Real.pi)) := h1
      _ = 2 * Real.pi * ‖ψ‖ + δ := by
        rw [mul_add, mul_div_cancel₀ _ hpi.ne']
  exact hmvt.trans hmul

/-- Lipschitz bound for `PolydiscHardyCore.circleChar` on `AddCircle (1 : ℝ)`. -/
theorem norm_circleChar_sub_le (θ φ : AddCircle (1 : ℝ)) :
    ‖PolydiscHardyCore.circleChar θ - PolydiscHardyCore.circleChar φ‖ ≤
      2 * Real.pi * dist θ φ := by
  have hadd : PolydiscHardyCore.circleChar θ =
      PolydiscHardyCore.circleChar (θ - φ) * PolydiscHardyCore.circleChar φ := by
    rw [← PolydiscHardyCore.circleChar_add, sub_add_cancel]
  have hrew : PolydiscHardyCore.circleChar θ - PolydiscHardyCore.circleChar φ =
      (PolydiscHardyCore.circleChar (θ - φ) - 1) * PolydiscHardyCore.circleChar φ := by
    rw [hadd]; ring
  rw [hrew, norm_mul, PolydiscHardyCore.norm_circleChar, mul_one, dist_eq_norm]
  exact norm_circleChar_sub_one_le (θ - φ)

end CircleBridge

/-! ### Section 2: Global and Local Two-Sided $L^p$ Bounds for the Poisson Kernel -/

section PoissonMoments

private lemma poissonKernel_zero_circleChar_pos {w : ℂ} (hw : ‖w‖ < 1)
    (θ : AddCircle (1 : ℝ)) :
    0 < poissonKernel 0 w (PolydiscHardyCore.circleChar θ) := by
  rw [poissonKernel_def, sub_zero, sub_zero, PolydiscHardyCore.norm_circleChar, one_pow]
  have hnum : 0 < 1 - ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg w]
  have hden : 0 < ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 := by
    have hge : 1 - ‖w‖ ≤ ‖PolydiscHardyCore.circleChar θ - w‖ := by
      have htri := norm_sub_norm_le (PolydiscHardyCore.circleChar θ) w
      rwa [PolydiscHardyCore.norm_circleChar] at htri
    exact sq_pos_of_pos (lt_of_lt_of_le (sub_pos.mpr hw) hge)
  exact div_pos hnum hden

/-- Nonnegativity of `poissonKernel 0 w (PolydiscHardyCore.circleChar θ)` for `‖w‖ < 1`. -/
theorem poissonKernel_zero_circleChar_nonneg {w : ℂ} (hw : ‖w‖ < 1) (θ : AddCircle (1 : ℝ)) :
    0 ≤ poissonKernel 0 w (PolydiscHardyCore.circleChar θ) :=
  (poissonKernel_zero_circleChar_pos hw θ).le

/-- Pointwise upper bound `poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ≤ 4 / (1 - ‖w‖ ^ 2)`
for `‖w‖ < 1`. -/
theorem poissonKernel_zero_circleChar_le {w : ℂ} (hw : ‖w‖ < 1) (θ : AddCircle (1 : ℝ)) :
    poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ≤ 4 / (1 - ‖w‖ ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, PolydiscHardyCore.norm_circleChar, one_pow]
  have hge : 1 - ‖w‖ ≤ ‖PolydiscHardyCore.circleChar θ - w‖ := by
    have htri := norm_sub_norm_le (PolydiscHardyCore.circleChar θ) w
    rwa [PolydiscHardyCore.norm_circleChar] at htri
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have hden_pos : 0 < ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 :=
    sq_pos_of_pos (h1w_pos.trans_le hge)
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [div_le_div_iff₀ hden_pos h1w2_pos]
  have hsq1 : (1 - ‖w‖) ^ 2 ≤ ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (PolydiscHardyCore.circleChar θ - w)]) hge
  have hsq2 : (1 + ‖w‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
  calc
    (1 - ‖w‖ ^ 2) * (1 - ‖w‖ ^ 2)
        = (1 - ‖w‖) ^ 2 * (1 + ‖w‖) ^ 2 := by ring
    _ ≤ ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 * 4 :=
        mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    _ = 4 * ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 := by ring

private lemma continuous_poissonKernel_zero_circleChar {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous
      (fun θ : AddCircle (1 : ℝ) ↦ poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) := by
  have hw_not : w ∉ Metric.sphere (0 : ℂ) 1 := by
    intro hw'
    rw [Metric.mem_sphere, dist_zero_right] at hw'
    linarith
  have hcont := TauCeti.continuousOn_poissonKernel (c := (0 : ℂ)) hw_not
  exact hcont.comp_continuous PolydiscHardyCore.continuous_circleChar fun θ ↦ by
    rw [Metric.mem_sphere, dist_zero_right, PolydiscHardyCore.norm_circleChar]

/-- Unit-mass normalization of `ENNReal.ofReal (poissonKernel 0 w (circleChar θ)) ^ (1 : ℝ)`. -/
theorem lintegral_poissonKernel_rpow_one {w : ℂ} (hw : ‖w‖ < 1) :
    ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ (1 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure = 1 := by
  simp_rw [ENNReal.rpow_one]
  have hint : Integrable
      (fun θ : AddCircle (1 : ℝ) ↦ poissonKernel 0 w (PolydiscHardyCore.circleChar θ))
      PolydiscHardyCore.unitCircleMeasure :=
    (continuous_poissonKernel_zero_circleChar hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (poissonKernel_zero_circleChar_nonneg hw))
  rw [← hof, integral_poissonKernel_zero_circleChar hw, ENNReal.ofReal_one]

/-- Global $L^p$ upper bound for the Poisson kernel (`1 ≤ p`, `‖w‖ < 1`). -/
theorem lintegral_poissonKernel_rpow_le {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p
        ∂PolydiscHardyCore.unitCircleMeasure ≤
      ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * (1 - ‖w‖ ^ 2) ^ (1 - p)) := by
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set M : ℝ := (4 : ℝ) ^ (p - 1) * (1 - ‖w‖ ^ 2) ^ (1 - p)
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg h1w2_pos.le _)
  have hM_eq : (4 / (1 - ‖w‖ ^ 2)) ^ (p - 1) = M := by
    rw [Real.div_rpow (by norm_num) h1w2_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg h1w2_pos.le, neg_sub]
  have hmono :
      ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p
          ∂PolydiscHardyCore.unitCircleMeasure ≤
        ∫⁻ θ, ENNReal.ofReal M *
          ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ))
          ∂PolydiscHardyCore.unitCircleMeasure := by
    refine lintegral_mono fun θ ↦ ?_
    have hK_nn : 0 ≤ poissonKernel 0 w (PolydiscHardyCore.circleChar θ) :=
      poissonKernel_zero_circleChar_nonneg hw θ
    have hp_nn : 0 ≤ p := by linarith
    rw [ENNReal.ofReal_rpow_of_nonneg hK_nn hp_nn, ← ENNReal.ofReal_mul hM_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ p =
        poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ (p - 1) *
          poissonKernel 0 w (PolydiscHardyCore.circleChar θ) := by
      have hp_ne : p - 1 + 1 ≠ 0 := by linarith
      calc
        poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ p
            = poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ ((p - 1) + 1) := by ring_nf
        _ = poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ (p - 1) *
              poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ (1 : ℝ) :=
            Real.rpow_add' hK_nn hp_ne
        _ = poissonKernel 0 w (PolydiscHardyCore.circleChar θ) ^ (p - 1) *
              poissonKernel 0 w (PolydiscHardyCore.circleChar θ) := by
            rw [Real.rpow_one]
    rw [hpow]
    refine mul_le_mul_of_nonneg_right ?_ hK_nn
    rw [← hM_eq]
    exact Real.rpow_le_rpow hK_nn (poissonKernel_zero_circleChar_le hw θ) (by linarith)
  refine hmono.trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmass : ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ))
      ∂PolydiscHardyCore.unitCircleMeasure = 1 := by
    simpa only [ENNReal.rpow_one] using lintegral_poissonKernel_rpow_one hw
  rw [hmass, mul_one]

private lemma norm_div_norm_sub_le {w ζ : ℂ} (hw : w ≠ 0) (hζ : ‖ζ‖ = 1) :
    ‖w / (‖w‖ : ℂ) - ζ‖ ≤ 2 * ‖w - ζ‖ := by
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 : ‖w / (‖w‖ : ℂ) - w‖ = |1 - ‖w‖| := by
    have heq : w / (‖w‖ : ℂ) - w = w * (((1 - ‖w‖ : ℝ) : ℂ) / (‖w‖ : ℂ)) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hwn]
    rw [heq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs, mul_div_assoc',
      mul_div_cancel_left₀ _ hwn]
  have h2 : |1 - ‖w‖| ≤ ‖w - ζ‖ := by
    rw [← hζ, abs_sub_comm]
    simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le w ζ
  calc
    ‖w / (‖w‖ : ℂ) - ζ‖ = ‖(w / (‖w‖ : ℂ) - w) + (w - ζ)‖ := by ring_nf
    _ ≤ ‖w / (‖w‖ : ℂ) - w‖ + ‖w - ζ‖ := norm_add_le _ _
    _ ≤ ‖w - ζ‖ + ‖w - ζ‖ := add_le_add (h1 ▸ h2) le_rfl
    _ = 2 * ‖w - ζ‖ := by ring

private lemma closedBall_lintegral_poissonKernel_rpow_ge {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1)
    (φ : AddCircle (1 : ℝ)) (hφ : PolydiscHardyCore.circleChar φ = w / (‖w‖ : ℂ))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖w‖ ^ 2) ^ (1 - p)) ≤
      ∫⁻ θ in Metric.closedBall φ ((1 - ‖w‖) / (2 * Real.pi)),
        ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := by
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set ε : ℝ := (1 - ‖w‖) / (2 * Real.pi)
  have hpt : ∀ θ ∈ Metric.closedBall φ ε,
      ENNReal.ofReal ((4 : ℝ) ^ (-p) * (1 - ‖w‖ ^ 2) ^ (-p)) ≤
        ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p := by
    intro θ hθ
    have hdist : dist θ φ ≤ ε := Metric.mem_closedBall.mp hθ
    have hw_eq : w = (‖w‖ : ℂ) * PolydiscHardyCore.circleChar φ := by
      rw [hφ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hwn_pos.ne')]
    have hsub_w : ‖PolydiscHardyCore.circleChar φ - w‖ = 1 - ‖w‖ := by
      have hrew : PolydiscHardyCore.circleChar φ - w =
          ((1 - ‖w‖ : ℝ) : ℂ) * PolydiscHardyCore.circleChar φ := by
        nth_rw 1 [hw_eq]
        push_cast; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1w_pos.le,
        PolydiscHardyCore.norm_circleChar, mul_one]
    have hθw : ‖PolydiscHardyCore.circleChar θ - w‖ ≤ 2 * (1 - ‖w‖) := by
      have h1 : ‖PolydiscHardyCore.circleChar θ - PolydiscHardyCore.circleChar φ‖ ≤
          2 * Real.pi * ε :=
        (norm_circleChar_sub_le θ φ).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      have h2 : 2 * Real.pi * ε = 1 - ‖w‖ := by
        dsimp [ε]; field_simp [Real.pi_pos.ne']
      calc
        ‖PolydiscHardyCore.circleChar θ - w‖
            = ‖(PolydiscHardyCore.circleChar θ - PolydiscHardyCore.circleChar φ) +
                (PolydiscHardyCore.circleChar φ - w)‖ := by ring_nf
        _ ≤ ‖PolydiscHardyCore.circleChar θ - PolydiscHardyCore.circleChar φ‖ +
              ‖PolydiscHardyCore.circleChar φ - w‖ := norm_add_le _ _
        _ ≤ (1 - ‖w‖) + (1 - ‖w‖) := add_le_add (h2 ▸ h1) hsub_w.le
        _ = 2 * (1 - ‖w‖) := by ring
    have hθw_pos : 0 < ‖PolydiscHardyCore.circleChar θ - w‖ := by
      have hge : 1 - ‖w‖ ≤ ‖PolydiscHardyCore.circleChar θ - w‖ := by
        have htri := norm_sub_norm_le (PolydiscHardyCore.circleChar θ) w
        rwa [PolydiscHardyCore.norm_circleChar] at htri
      exact h1w_pos.trans_le hge
    have hK_ge : (4 : ℝ)⁻¹ * (1 - ‖w‖ ^ 2)⁻¹ ≤
        poissonKernel 0 w (PolydiscHardyCore.circleChar θ) := by
      rw [poissonKernel_def, sub_zero, sub_zero, PolydiscHardyCore.norm_circleChar, one_pow]
      have hden_le : ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 ≤ 4 * (1 - ‖w‖ ^ 2) ^ 2 := by
        have hsq : ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 ≤ (2 * (1 - ‖w‖)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (PolydiscHardyCore.circleChar θ - w)]) hθw
        have h1p : 1 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
        calc
          ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2
              ≤ 4 * (1 - ‖w‖) ^ 2 * 1 := by linarith
          _ ≤ 4 * (1 - ‖w‖) ^ 2 * (1 + ‖w‖) ^ 2 :=
              mul_le_mul_of_nonneg_left h1p (by positivity)
          _ = 4 * (1 - ‖w‖ ^ 2) ^ 2 := by ring
      have hdiv : (1 - ‖w‖ ^ 2) / (4 * (1 - ‖w‖ ^ 2) ^ 2) ≤
          (1 - ‖w‖ ^ 2) / ‖PolydiscHardyCore.circleChar θ - w‖ ^ 2 :=
        div_le_div_of_nonneg_left h1w2_pos.le (sq_pos_of_pos hθw_pos) hden_le
      refine le_trans ?_ hdiv
      have heq : (1 - ‖w‖ ^ 2) / (4 * (1 - ‖w‖ ^ 2) ^ 2) = (4 : ℝ)⁻¹ * (1 - ‖w‖ ^ 2)⁻¹ := by
        field_simp [h1w2_pos.ne']
      rw [heq]
    have hp_nn : 0 ≤ p := by linarith
    rw [ENNReal.ofReal_rpow_of_nonneg (poissonKernel_zero_circleChar_nonneg hw1 θ) hp_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : (4 : ℝ) ^ (-p) * (1 - ‖w‖ ^ 2) ^ (-p) =
        ((4 : ℝ)⁻¹ * (1 - ‖w‖ ^ 2)⁻¹) ^ p := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), Real.inv_rpow h1w2_pos.le,
        Real.rpow_neg (by norm_num), Real.rpow_neg h1w2_pos.le]
    rw [hrpow]
    exact Real.rpow_le_rpow (by positivity) hK_ge hp_nn
  have hconst_le :
      ENNReal.ofReal ((4 : ℝ) ^ (-p) * (1 - ‖w‖ ^ 2) ^ (-p)) *
          PolydiscHardyCore.unitCircleMeasure (Metric.closedBall φ ε) ≤
        ∫⁻ θ in Metric.closedBall φ ε,
          ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' measurableSet_closedBall (Eventually.of_forall hpt)
  have hmeas_ge :
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) / (2 * Real.pi)) ≤
        PolydiscHardyCore.unitCircleMeasure (Metric.closedBall φ ε) := by
    rw [unitCircleMeasure_closedBall]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2ε : 2 * ε = (1 - ‖w‖) / Real.pi := by
      dsimp [ε]; field_simp [Real.pi_pos.ne']
    have h2ε_le_one : 2 * ε ≤ 1 := by
      rw [h2ε, div_le_one Real.pi_pos]
      linarith [Real.two_le_pi, norm_nonneg w]
    rw [min_eq_right h2ε_le_one, h2ε]
    have hnum : (1 - ‖w‖ ^ 2) ≤ 2 * (1 - ‖w‖) := by
      have : 1 - ‖w‖ ^ 2 = (1 - ‖w‖) * (1 + ‖w‖) := by ring
      nlinarith [norm_nonneg w]
    calc
      (1 - ‖w‖ ^ 2) / (2 * Real.pi)
          ≤ (2 * (1 - ‖w‖)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (1 - ‖w‖) / Real.pi := by
          field_simp [Real.pi_pos.ne']
  have hprod_le :
      ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖w‖ ^ 2) ^ (1 - p)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (-p) * (1 - ‖w‖ ^ 2) ^ (-p)) *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) / (2 * Real.pi)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp : (1 - ‖w‖ ^ 2) ^ (-p) * (1 - ‖w‖ ^ 2) = (1 - ‖w‖ ^ 2) ^ (1 - p) := by
      calc
        (1 - ‖w‖ ^ 2) ^ (-p) * (1 - ‖w‖ ^ 2)
            = (1 - ‖w‖ ^ 2) ^ (-p) * (1 - ‖w‖ ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (1 - ‖w‖ ^ 2) ^ (-p + 1) := (Real.rpow_add h1w2_pos _ _).symm
        _ = (1 - ‖w‖ ^ 2) ^ (1 - p) := by ring_nf
    calc
      ((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖w‖ ^ 2) ^ (1 - p)
          = ((4 : ℝ) ^ (-p) / (2 * Real.pi)) * ((1 - ‖w‖ ^ 2) ^ (-p) * (1 - ‖w‖ ^ 2)) := by
          rw [hexp]
      _ = (4 : ℝ) ^ (-p) * (1 - ‖w‖ ^ 2) ^ (-p) * ((1 - ‖w‖ ^ 2) / (2 * Real.pi)) := by ring
  exact hprod_le.trans ((mul_le_mul_right hmeas_ge _).trans hconst_le)

/-- Local neighborhood $L^p$ lower bound for the Poisson kernel on any neighborhood `V ∈ 𝓝 θ₀`
(`1 ≤ p`). -/
theorem exists_pos_nhds_lintegral_poissonKernel_rpow_ge (θ₀ : AddCircle (1 : ℝ))
    {V : Set (AddCircle (1 : ℝ))} (hV : V ∈ 𝓝 θ₀) {p : ℝ} (hp : 1 ≤ p) :
    ∃ δ > 0, ∀ w : ℂ, ‖w‖ < 1 → w ∈ Metric.ball (PolydiscHardyCore.circleChar θ₀) δ →
      ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖w‖ ^ 2) ^ (1 - p)) ≤
        ∫⁻ θ in V, ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV
  set r₀ : ℝ := min (1 / 8) (r₁ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hr₁_pos)
  have hr₀_sub : Metric.closedBall θ₀ r₀ ⊆ V :=
    (Metric.closedBall_subset_ball (by
      exact (min_le_right _ _).trans_lt (half_lt_self hr₁_pos))).trans hr₁_sub
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_coe : ∀ θ : AddCircle (1 : ℝ), (e θ : ℂ) = PolydiscHardyCore.circleChar θ := fun θ ↦ by
    dsimp [e]
    rw [AddCircle.homeomorphCircle_apply, toCircle_eq_circleChar]
  have hcont_symm : ContinuousAt e.symm (e θ₀) := e.symm.continuous.continuousAt
  have hmem_nhds : Metric.ball θ₀ (r₀ / 2) ∈ 𝓝 (e.symm (e θ₀)) := by
    rw [e.symm_apply_apply]
    exact Metric.ball_mem_nhds θ₀ (half_pos hr₀_pos)
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    Metric.mem_nhds_iff.mp (hcont_symm.preimage_mem_nhds hmem_nhds)
  refine ⟨min (1 / 2) (min (η / 2) (r₀ / 2)),
    lt_min (by norm_num) (lt_min (half_pos hη_pos) (half_pos hr₀_pos)), ?_⟩
  intro w hw1 hwball
  have hw_dist : ‖w - PolydiscHardyCore.circleChar θ₀‖ < min (1 / 2) (min (η / 2) (r₀ / 2)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hwball
  have h1w_lt : 1 - ‖w‖ < min (1 / 2) (min (η / 2) (r₀ / 2)) := by
    have hle : 1 - ‖w‖ ≤ ‖w - PolydiscHardyCore.circleChar θ₀‖ := by
      have htri := norm_sub_norm_le (PolydiscHardyCore.circleChar θ₀) w
      rw [PolydiscHardyCore.norm_circleChar, norm_sub_rev] at htri
      exact htri
    exact hle.trans_lt hw_dist
  have hw0 : w ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero, sub_zero] at h1w_lt
    linarith [min_le_left (1 / 2 : ℝ) (min (η / 2) (r₀ / 2))]
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let z : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hwn_pos.le, div_self hwn_pos.ne'])⟩
  set φ : AddCircle (1 : ℝ) := e.symm z
  have hz_ball : z ∈ Metric.ball (e θ₀) η := by
    rw [Metric.mem_ball]
    change dist (z : ℂ) (e θ₀ : ℂ) < η
    rw [dist_eq_norm, he_coe]
    have hle := norm_div_norm_sub_le hw0 (PolydiscHardyCore.norm_circleChar θ₀)
    have hz_val : (z : ℂ) = w / (‖w‖ : ℂ) := rfl
    rw [hz_val]
    have hlt2 : 2 * ‖w - PolydiscHardyCore.circleChar θ₀‖ < η := by
      have hmin : min (1 / 2) (min (η / 2) (r₀ / 2)) ≤ η / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [hw_dist.trans_le hmin]
    exact hle.trans_lt hlt2
  have hφ_dist : dist φ θ₀ < r₀ / 2 := by
    simpa [Metric.mem_ball] using hη_ball hz_ball
  have hφ_char : PolydiscHardyCore.circleChar φ = w / (‖w‖ : ℂ) := by
    rw [← he_coe φ]
    dsimp [φ]
    rw [e.apply_symm_apply]
  have hsub_V : Metric.closedBall φ ((1 - ‖w‖) / (2 * Real.pi)) ⊆ V := by
    intro θ hθ
    refine hr₀_sub (Metric.mem_closedBall.mpr ?_)
    have hθφ : dist θ φ ≤ (1 - ‖w‖) / (2 * Real.pi) := Metric.mem_closedBall.mp hθ
    have hε_le : (1 - ‖w‖) / (2 * Real.pi) ≤ r₀ / 2 := by
      have h1 : 1 - ‖w‖ ≤ r₀ / 2 :=
        h1w_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      calc
        (1 - ‖w‖) / (2 * Real.pi) ≤ (1 - ‖w‖) / 1 :=
          div_le_div_of_nonneg_left (sub_pos.mpr hw1).le zero_lt_one h2pi
        _ = 1 - ‖w‖ := div_one _
        _ ≤ r₀ / 2 := h1
    exact (dist_triangle θ φ θ₀).trans (by linarith)
  exact (closedBall_lintegral_poissonKernel_rpow_ge hw0 hw1 φ hφ_char hp).trans
    (lintegral_mono_set hsub_V)

/-- Global $L^p$ lower bound for the Poisson kernel (`1 ≤ p`, `‖w‖ < 1`). -/
theorem lintegral_poissonKernel_rpow_ge {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖w‖ ^ 2) ^ (1 - p)) ≤
      ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 w (PolydiscHardyCore.circleChar θ)) ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := by
  by_cases hw0 : w = 0
  · subst hw0
    have hK1 : ∀ θ : AddCircle (1 : ℝ),
        poissonKernel 0 0 (PolydiscHardyCore.circleChar θ) = 1 := fun θ ↦ by
      simp [poissonKernel_def, PolydiscHardyCore.norm_circleChar]
    simp_rw [hK1, ENNReal.ofReal_one, ENNReal.one_rpow, lintegral_one, measure_univ]
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.one_rpow, mul_one]
    refine ENNReal.ofReal_le_one.mpr ?_
    have h4p : (4 : ℝ) ^ (-p) ≤ 1 := by
      have hp0 : -p ≤ 0 := by linarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hp0
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc
      (4 : ℝ) ^ (-p) / (2 * Real.pi) ≤ 1 / 1 :=
        div_le_div₀ zero_le_one h4p zero_lt_one h2pi
      _ = 1 := div_one 1
  · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
    let z : Circle := ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hwn_pos.le, div_self hwn_pos.ne'])⟩
    set φ : AddCircle (1 : ℝ) := e.symm z
    have hφ_char : PolydiscHardyCore.circleChar φ = w / (‖w‖ : ℂ) := by
      rw [← toCircle_eq_circleChar, ← AddCircle.homeomorphCircle_apply one_ne_zero φ]
      change ((e (e.symm z) : Circle) : ℂ) = w / (‖w‖ : ℂ)
      rw [e.apply_symm_apply]
    exact (closedBall_lintegral_poissonKernel_rpow_ge hw0 hw φ hφ_char hp).trans
      (setLIntegral_le_lintegral _ _)

end PoissonMoments

/-! ### Section 3: Möbius Derivative Identity and $L^p$ Derivative Moments -/

section MoebiusMoments

/-- Complex derivative of the scaled unit-disc Möbius map
`w ↦ u * ((w - a) / (1 - starRingEnd ℂ a * w))` away from its pole. -/
theorem hasDerivAt_moebius_mul (u a z : ℂ) (hd : 1 - (starRingEnd ℂ) a * z ≠ 0) :
    HasDerivAt (fun w ↦ u * ((w - a) / (1 - (starRingEnd ℂ) a * w)))
      (u * ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2)) z :=
  (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hd).const_mul u

/-- On the unit circle (`‖ζ‖ = 1`), the derivative modulus of a rotated unit-disc Möbius map
(`‖u‖ = 1`, `‖a‖ < 1`) equals `poissonKernel 0 a ζ`. -/
theorem norm_deriv_moebius_mul_eq_poissonKernel {u a ζ : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (hζ : ‖ζ‖ = 1) :
    ‖deriv (fun w ↦ u * ((w - a) / (1 - (starRingEnd ℂ) a * w))) ζ‖ =
      poissonKernel 0 a ζ := by
  have hd : 1 - (starRingEnd ℂ) a * ζ ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ.le ha
  rw [(hasDerivAt_moebius_mul u a ζ hd).deriv, norm_mul, hu, one_mul, norm_div, norm_pow]
  have hnum : ‖1 - (starRingEnd ℂ) a * a‖ = 1 - ‖a‖ ^ 2 := by
    rw [Complex.conj_mul']
    exact_mod_cast Complex.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha.le))
  have hden : ‖1 - (starRingEnd ℂ) a * ζ‖ = ‖ζ - a‖ := by
    have hzz : (starRingEnd ℂ) ζ * ζ = 1 := by
      simp [Complex.conj_mul', hζ]
    have hrew : (1 - (starRingEnd ℂ) a * ζ) = (starRingEnd ℂ (ζ - a)) * ζ := by
      rw [map_sub, sub_mul, hzz]
    rw [hrew, norm_mul, RCLike.norm_conj, hζ, mul_one]
  rw [hnum, hden, poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]

private lemma enorm_deriv_moebius_mul_rpow_eq {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    (p : ℝ) (θ : AddCircle (1 : ℝ)) :
    ‖deriv (fun w ↦ u * ((w - a) / (1 - (starRingEnd ℂ) a * w)))
        (PolydiscHardyCore.circleChar θ)‖ₑ ^ p =
      ENNReal.ofReal (poissonKernel 0 a (PolydiscHardyCore.circleChar θ)) ^ p := by
  rw [← ofReal_norm,
    norm_deriv_moebius_mul_eq_poissonKernel hu ha (PolydiscHardyCore.norm_circleChar θ)]

/-- Global $L^p$ upper bound for the unit-circle derivative of a rotated unit-disc Möbius map
(`‖u‖ = 1`, `‖a‖ < 1`, `1 ≤ p`). -/
theorem lintegral_enorm_deriv_moebius_rpow_le {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ θ, ‖deriv (fun w ↦ u * ((w - a) / (1 - (starRingEnd ℂ) a * w)))
          (PolydiscHardyCore.circleChar θ)‖ₑ ^ p ∂PolydiscHardyCore.unitCircleMeasure ≤
      ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * (1 - ‖a‖ ^ 2) ^ (1 - p)) := by
  simp_rw [enorm_deriv_moebius_mul_rpow_eq hu ha p]
  exact lintegral_poissonKernel_rpow_le ha hp

/-- Local neighborhood $L^p$ lower bound for the unit-circle derivative of a rotated unit-disc
Möbius map on `V ∈ 𝓝 θ₀` (`‖u‖ = 1`, `1 ≤ p`). -/
theorem exists_pos_nhds_lintegral_enorm_deriv_moebius_rpow_ge (θ₀ : AddCircle (1 : ℝ))
    {V : Set (AddCircle (1 : ℝ))} (hV : V ∈ 𝓝 θ₀) {u : ℂ} (hu : ‖u‖ = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ δ > 0, ∀ a : ℂ, ‖a‖ < 1 → a ∈ Metric.ball (PolydiscHardyCore.circleChar θ₀) δ →
      ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖a‖ ^ 2) ^ (1 - p)) ≤
        ∫⁻ θ in V, ‖deriv (fun w ↦ u * ((w - a) / (1 - (starRingEnd ℂ) a * w)))
            (PolydiscHardyCore.circleChar θ)‖ₑ ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
  obtain ⟨δ, hδ, hbound⟩ := exists_pos_nhds_lintegral_poissonKernel_rpow_ge θ₀ hV hp
  refine ⟨δ, hδ, fun a ha haball ↦ ?_⟩
  simp_rw [enorm_deriv_moebius_mul_rpow_eq hu ha p]
  exact hbound a ha haball

/-- Global $L^p$ lower bound for the unit-circle derivative of a rotated unit-disc Möbius map
(`‖u‖ = 1`, `‖a‖ < 1`, `1 ≤ p`). -/
theorem lintegral_enorm_deriv_moebius_rpow_ge {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ < 1)
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - ‖a‖ ^ 2) ^ (1 - p)) ≤
      ∫⁻ θ, ‖deriv (fun w ↦ u * ((w - a) / (1 - (starRingEnd ℂ) a * w)))
          (PolydiscHardyCore.circleChar θ)‖ₑ ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
  simp_rw [enorm_deriv_moebius_mul_rpow_eq hu ha p]
  exact lintegral_poissonKernel_rpow_ge ha hp

end MoebiusMoments

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_rpow_one_sub_sq_atTop {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto (fun r : ℝ ↦ ((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - r ^ 2) ^ (1 - p))
      (𝓝[<] 1) Filter.atTop := by
  have h1r2 : Filter.Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun r : ℝ ↦ 1 - r ^ 2) :=
        continuous_const.sub (continuous_id.pow 2)
      have h0 : (1 : ℝ) - (1 : ℝ) ^ 2 = 0 := by norm_num
      simpa [h0] using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [Set.mem_Ioi]
      nlinarith [hr.1, hr.2]
  have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (p - 1)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦ x ^ (p - 1)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le
      have h0 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (sub_pos.mpr hp).ne'
      simpa [h0] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.rpow_pos_of_pos hx _
  have hinv : Filter.Tendsto (fun r : ℝ ↦ (1 - r ^ 2) ^ (1 - p)) (𝓝[<] (1 : ℝ)) Filter.atTop := by
    have hcomp : Filter.Tendsto (fun r : ℝ ↦ ((1 - r ^ 2) ^ (p - 1))⁻¹)
        (𝓝[<] (1 : ℝ)) Filter.atTop :=
      tendsto_inv_nhdsGT_zero.comp (hpow.comp h1r2)
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hrpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [← Real.rpow_neg hrpos.le, neg_sub]
  have hc : 0 < (4 : ℝ) ^ (-p) / (2 * Real.pi) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  exact hinv.const_mul_atTop hc

/-- Radial boundary blow-up in `𝓝 ⊤` for the `ℝ≥0∞`-valued $L^p$ Poisson moment (`p > 1`),
contrasting with finiteness at `p = 1` (`lintegral_poissonKernel_rpow_one`). -/
theorem tendsto_lintegral_poissonKernel_rpow_nhds_top {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 (r : ℂ)
        (PolydiscHardyCore.circleChar θ)) ^ p ∂PolydiscHardyCore.unitCircleMeasure)
      (𝓝[<] 1) (𝓝 ⊤) := by
  have htop : Filter.Tendsto
      (fun r : ℝ ↦ ENNReal.ofReal (((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - r ^ 2) ^ (1 - p)))
      (𝓝[<] (1 : ℝ)) (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_one_sub_sq_atTop hp)
  rw [ENNReal.tendsto_nhds_top_iff_nnreal] at htop ⊢
  intro M
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, htop M] with r hr hM
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  have hge := lintegral_poissonKernel_rpow_ge hr_norm hp.le
  rw [Complex.norm_of_nonneg hr.1.le] at hge
  exact hM.trans_le hge

/-- Real-valued (`toReal`) radial boundary blow-up for the $L^p$ Poisson moment (`p > 1`). -/
theorem tendsto_lintegral_poissonKernel_rpow_atTop {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto
      (fun r : ℝ ↦ (∫⁻ θ, ENNReal.ofReal (poissonKernel 0 (r : ℂ)
        (PolydiscHardyCore.circleChar θ)) ^ p ∂PolydiscHardyCore.unitCircleMeasure).toReal)
      (𝓝[<] 1) Filter.atTop := by
  refine tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) ?_ (tendsto_rpow_one_sub_sq_atTop hp)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hr.1.le]
    exact hr.2
  have hge := lintegral_poissonKernel_rpow_ge hr_norm hp.le
  have hle := lintegral_poissonKernel_rpow_le hr_norm hp.le
  have hne : ∫⁻ θ, ENNReal.ofReal (poissonKernel 0 (r : ℂ)
      (PolydiscHardyCore.circleChar θ)) ^ p ∂PolydiscHardyCore.unitCircleMeasure ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hc_nn : 0 ≤ ((4 : ℝ) ^ (-p) / (2 * Real.pi)) * (1 - r ^ 2) ^ (1 - p) := by
    have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
      (Real.rpow_nonneg hr2 _)
  have hmono := ENNReal.toReal_mono hne hge
  rw [Complex.norm_of_nonneg hr.1.le, ENNReal.toReal_ofReal hc_nn] at hmono
  exact hmono

/-- Explicit non-vacuous two-sided $L^2$ Möbius derivative moment bounds at `u = 1`, `a = 1 / 2`. -/
theorem lintegral_enorm_deriv_moebius_rpow_half_two :
    ENNReal.ofReal (1 / (24 * Real.pi)) ≤
      ∫⁻ θ, ‖deriv (fun w ↦ (1 : ℂ) * ((w - (1 / 2 : ℂ)) /
          (1 - (starRingEnd ℂ) (1 / 2 : ℂ) * w)))
          (PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure ∧
    ∫⁻ θ, ‖deriv (fun w ↦ (1 : ℂ) * ((w - (1 / 2 : ℂ)) /
        (1 - (starRingEnd ℂ) (1 / 2 : ℂ) * w)))
        (PolydiscHardyCore.circleChar θ)‖ₑ ^ (2 : ℝ) ∂PolydiscHardyCore.unitCircleMeasure ≤
      ENNReal.ofReal (16 / 3) := by
  have hu : ‖(1 : ℂ)‖ = 1 := norm_one
  have ha_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by rw [ha_norm]; norm_num
  have hge := lintegral_enorm_deriv_moebius_rpow_ge hu ha (by norm_num : (1 : ℝ) ≤ 2)
  have hle := lintegral_enorm_deriv_moebius_rpow_le hu ha (by norm_num : (1 : ℝ) ≤ 2)
  have h34 : (1 - (1 / 2 : ℝ) ^ 2) ^ (1 - (2 : ℝ)) = 4 / 3 := by
    have h12 : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    have hm1 : (1 - (2 : ℝ)) = -1 := by norm_num
    rw [h12, hm1, Real.rpow_neg_one]
    norm_num
  have hlower_eq :
      ((4 : ℝ) ^ (-(2 : ℝ)) / (2 * Real.pi)) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ (1 - (2 : ℝ)) =
        1 / (24 * Real.pi) := by
    rw [ha_norm, h34]
    have h4 : (4 : ℝ) ^ (-(2 : ℝ)) = 1 / 16 := by
      have : -(2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
      norm_num
    rw [h4]
    ring
  have hupper_eq : (4 : ℝ) ^ ((2 : ℝ) - 1) * (1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ (1 - (2 : ℝ)) = 16 / 3 := by
    rw [ha_norm, h34]
    have h4 : (4 : ℝ) ^ ((2 : ℝ) - 1) = 4 := by norm_num
    rw [h4]
    norm_num
  rw [hlower_eq] at hge
  rw [hupper_eq] at hle
  exact ⟨hge, hle⟩

end Witnesses

end Complex
