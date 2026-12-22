module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Littlewood's Integral-Mean Subordination Theorem

This module proves Littlewood's circular integral-mean subordination inequalities on the unit disc
`Metric.ball (0 : ℂ) 1` and its boundary circle `Metric.sphere (0 : ℂ) 1`:

1. **Poisson–Herglotz squared-modulus majorization and $L^2$ subordination**: for any function `g`
   continuous on `Metric.closedBall (0 : ℂ) 1` and complex differentiable on
   `Metric.ball (0 : ℂ) 1`, `‖g ζ‖ ^ 2` is bounded at every interior point `ζ ∈ Metric.ball 0 1`
   by the Poisson circle average of `‖g‖ ^ 2` on `Metric.sphere 0 1`. Realizing this Poisson
   average as the real part of a holomorphic Herglotz–Riesz kernel integral yields Littlewood's
   closed-disc $L^2$ subordination bound for origin-fixing self-maps `ω` of `Metric.closedBall 0 1`
   and open-disc radial $L^2$ subordination for `Complex.IsSubordinate f g`.
2. **Nowhere-vanishing $L^r$ ($0 < r$) subordination and affine binomial bounds**: when `g` is
   complex differentiable and nowhere vanishing on `Metric.ball (0 : ℂ) 1`, constructing a
   holomorphic $(r / 2)$-th power on the convex disc extends both the interior radial and boundary
   unit-circle subordination bounds to all positive exponents `0 < r` (even when `g` vanishes on
   `Metric.sphere 0 1`), yielding the affine binomial inequality for `z ↦ 1 + c * z` (`‖c‖ ≤ 1`,
   `0 < r`), rotational invariance at `r = 2`, and sharpness of the origin-fixing hypothesis
   `ω 0 = 0`.

## Main declarations

- `Complex.norm_sq_le_circleAverage_poissonKernel`: Poisson–Herglotz squared-modulus majorization
  on `Metric.ball (0 : ℂ) 1`.
- `Complex.circleAverage_norm_sq_comp_le`, `Complex.IsSubordinate.circleAverage_norm_sq_le`:
  closed-disc unit-circle and open-disc radial $L^2$ Littlewood subordination inequalities.
- `Complex.IsSubordinate.circleAverage_norm_rpow_le_of_ne_zero`,
  `Complex.circleAverage_norm_rpow_comp_le_of_ne_zero`: open-disc radial and boundary unit-circle
  $L^r$ (`0 < r`) subordination for nowhere-vanishing analytic majorants on `Metric.ball (0 : ℂ) 1`.
- `Complex.circleAverage_norm_one_add_mul_rpow_le`, `Complex.integral_norm_one_add_mul_rpow_le`:
  Littlewood subordination for `‖1 + c * ω z‖ ^ r` (`‖c‖ ≤ 1`, `0 < r`) in circle-average and
  interval-integral forms.
- `Complex.circleAverage_norm_sq_one_add_comp_rotation`,
  `Complex.not_forall_circleAverage_norm_sq_comp_le_without_map_zero`: rotational equality on
  `1 + z` at `r = 2` and sharpness counterexample `ω = fun _ ↦ 1` when `ω 0 = 0` is omitted.

## References

* N. A. Rather, Suhail Gulzar, *Integral mean estimates for the polar derivative of a
  polynomial*, arXiv:1302.7066 (2013) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

/-! ### Private analytic and parametric-continuity helpers -/

private lemma continuousOn_closedBall_of_diffContOnCl {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    ContinuousOn f (Metric.closedBall 0 1) := by
  simpa [closure_ball (0 : ℂ) one_ne_zero] using hf.continuousOn

private lemma continuousOn_circleAverage_comp_scaled {φ : ℂ → ℝ} (hφ : Continuous φ)
    {g ω : ℂ → ℂ} (hg : ContinuousOn g (Metric.closedBall 0 1))
    (hω : ContinuousOn ω (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo ω (Metric.closedBall 0 1) (Metric.closedBall 0 1)) :
    ContinuousOn (fun ρ : ℝ ↦ Real.circleAverage (fun z ↦ φ (g ((ρ : ℂ) * ω z))) 0 1)
      (Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem_ω : ∀ p : Icc (0 : ℝ) 1 × ℝ, circleMap 0 1 p.2 ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun p ↦ sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one p.2)
  have hω_sub : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ ↦ ω (circleMap 0 1 p.2)) :=
    hω.comp_continuous ((continuous_circleMap 0 1).comp continuous_snd) hmem_ω
  have hprod_cont : Continuous
      (fun p : Icc (0 : ℝ) 1 × ℝ ↦ (((p.1 : ℝ) : ℂ) * ω (circleMap 0 1 p.2))) :=
    (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul hω_sub
  have hprod_mem : ∀ p : Icc (0 : ℝ) 1 × ℝ,
      ((p.1 : ℝ) : ℂ) * ω (circleMap 0 1 p.2) ∈ Metric.closedBall (0 : ℂ) 1 := fun p ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans
      (mem_closedBall_zero_iff.mp (hmaps (hmem_ω p)))
  have hint_cont : Continuous
      (fun p : Icc (0 : ℝ) 1 × ℝ ↦ φ (g (((p.1 : ℝ) : ℂ) * ω (circleMap 0 1 p.2)))) :=
    hφ.comp (hg.comp_continuous hprod_cont hprod_mem)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hint_cont 0 (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹

private lemma le_at_one_of_le_on_Ioo {Φ Ψ : ℝ → ℝ} (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1))
    (hΨ : ContinuousOn Ψ (Icc (0 : ℝ) 1)) (h : ∀ ρ ∈ Ioo (0 : ℝ) 1, Φ ρ ≤ Ψ ρ) :
    Φ 1 ≤ Ψ 1 := by
  have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one)
  have hmono : 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) :=
    nhdsWithin_mono _ Ioo_subset_Icc_self
  exact le_of_tendsto_of_tendsto
    ((hΦ 1 (right_mem_Icc.mpr zero_le_one)).mono_left hmono)
    ((hΨ 1 (right_mem_Icc.mpr zero_le_one)).mono_left hmono)
    (eventually_nhdsWithin_of_forall h)

private lemma mul_mem_ball_of_mem_closedBall {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : (ρ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hρ1

private lemma diffContOnCl_comp_mul_of_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DiffContOnCl ℂ (fun z ↦ f ((ρ : ℂ) * z)) (Metric.ball 0 1) := by
  refine ⟨hf.comp ((differentiableOn_const (ρ : ℂ)).mul differentiableOn_id)
    (fun z hz ↦ mul_mem_ball_of_mem_closedBall hρ0 hρ1 (ball_subset_closedBall hz)), ?_⟩
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hf.continuousOn.comp (continuousOn_const.mul continuousOn_id)
    (fun z hz ↦ mul_mem_ball_of_mem_closedBall hρ0 hρ1 hz)

private lemma scaled_schwarz_props {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    DiffContOnCl ℂ (fun z ↦ (ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z)) (Metric.ball 0 1) ∧
      Set.MapsTo (fun z ↦ (ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z))
        (Metric.closedBall 0 1) (Metric.closedBall 0 1) ∧
      (ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * 0) = 0 := by
  have hωρ : DiffContOnCl ℂ (fun z ↦ ω ((ρ : ℂ) * z)) (Metric.ball 0 1) :=
    diffContOnCl_comp_mul_of_differentiableOn hω.differentiableOn hρ0 hρ1
  refine ⟨⟨(differentiableOn_const (ρ : ℂ)⁻¹).mul hωρ.differentiableOn,
    continuousOn_const.mul hωρ.continuousOn⟩, fun z hz ↦ ?_,
    by rw [mul_zero, hω.map_zero, mul_zero]⟩
  have hmem : (ρ : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := mul_mem_ball_of_mem_closedBall hρ0 hρ1 hz
  have hle : ‖ω ((ρ : ℂ) * z)‖ ≤ ρ := by
    refine (hω.norm_le_norm hmem).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp hz)
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  exact inv_mul_le_one_of_le₀ hle hρ0.le

private lemma exists_holomorphic_half_rpow_on_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) (r : ℝ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖H z‖ ^ 2 = ‖g z‖ ^ r := by
  obtain ⟨L₀, hL₀⟩ := ((hg.deriv isOpen_ball).div hg hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ 0 + Complex.log (g 0)
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv g z / g z) z :=
    fun z hz ↦ ((hL₀ z hz).sub_const (L₀ 0)).add_const (Complex.log (g 0))
  have hL0 : L 0 = Complex.log (g 0) := by simp [L]
  let k : ℂ → ℂ := fun z ↦ g z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k 0 z := fun z hz ↦
    (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by
    have hg0 := hne 0 (mem_ball_self one_pos)
    simp only [k, hL0, Complex.exp_neg, Complex.exp_log hg0, mul_inv_cancel₀ hg0]
  have hexp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = g z := fun z hz ↦ by
    have hkz : g z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self one_pos)).trans hk0
    rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  let H : ℂ → ℂ := fun z ↦ Complex.exp (((r / 2 : ℝ) : ℂ) * L z)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt
  refine ⟨H, ((differentiableOn_const (((r / 2 : ℝ) : ℂ))).mul hL_diff).cexp, fun z hz ↦ ?_⟩
  have hre : ((((r / 2 : ℝ) : ℂ) * L z)).re = (r / 2) * (L z).re := by simp
  rw [← hexp z hz, Complex.norm_exp, Complex.norm_exp, hre, sq, ← Real.exp_add,
    ← Real.exp_mul]
  congr 1
  ring

/-! ### Poisson squared-modulus majorization and $L^2$ subordination -/

/-- **Poisson–Herglotz squared-modulus majorization.** If `g : ℂ → ℂ` is continuous on
`Metric.closedBall (0 : ℂ) 1` and complex differentiable on `Metric.ball (0 : ℂ) 1`, then for every
`ζ ∈ Metric.ball (0 : ℂ) 1`, `‖g ζ‖ ^ 2` is at most the Poisson-kernel circle average of `‖g‖ ^ 2`
around the unit circle. -/
theorem norm_sq_le_circleAverage_poissonKernel {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ‖g ζ‖ ^ 2 ≤ Real.circleAverage (fun z ↦ poissonKernel 0 ζ z * ‖g z‖ ^ 2) 0 1 := by
  set A : ℝ := ‖g ζ‖
  have hζ_abs : ζ ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by simpa using hζ
  have hζ_not_sph : ζ ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| :=
    Set.disjoint_right.mp sphere_disjoint_ball hζ_abs
  have hK_cont : ContinuousOn (poissonKernel 0 ζ) (Metric.sphere 0 |(1 : ℝ)|) :=
    TauCeti.continuousOn_poissonKernel hζ_not_sph
  have hK_nn : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|, 0 ≤ poissonKernel 0 ζ z := fun z hz ↦
    TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hz, abs_one]
      exact (mem_ball_zero_iff.mp hζ).le)
  have hg_sph : ContinuousOn g (Metric.sphere 0 |(1 : ℝ)|) :=
    (continuousOn_closedBall_of_diffContOnCl hg).mono
      (by rw [abs_one]; exact sphere_subset_closedBall)
  have hA_le : A ≤ Real.circleAverage (fun z ↦ poissonKernel 0 ζ z * ‖g z‖) 0 1 := by
    calc A = ‖Real.circleAverage (poissonKernel 0 ζ • g) 0 1‖ := by
          rw [hg.circleAverage_poissonKernel_smul hζ]
      _ ≤ Real.circleAverage (fun z ↦ ‖poissonKernel 0 ζ z • g z‖) 0 1 :=
          Real.norm_circleAverage_le_circleAverage_norm
      _ = Real.circleAverage (fun z ↦ poissonKernel 0 ζ z * ‖g z‖) 0 1 :=
          Real.circleAverage_congr_sphere fun z hz ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hK_nn z hz)]
  have hci_2AKg : CircleIntegrable (fun z ↦ (2 * A) * (poissonKernel 0 ζ z * ‖g z‖)) 0 1 :=
    (continuousOn_const.mul (hK_cont.mul hg_sph.norm)).circleIntegrable'
  have hci_A2K : CircleIntegrable (fun z ↦ A ^ 2 * poissonKernel 0 ζ z) 0 1 :=
    (continuousOn_const.mul hK_cont).circleIntegrable'
  have hci_Kg2 : CircleIntegrable (fun z ↦ poissonKernel 0 ζ z * ‖g z‖ ^ 2) 0 1 :=
    (hK_cont.mul (hg_sph.norm.pow 2)).circleIntegrable'
  have hmono : Real.circleAverage
      (fun z ↦ (2 * A) * (poissonKernel 0 ζ z * ‖g z‖) - A ^ 2 * poissonKernel 0 ζ z) 0 1 ≤
      Real.circleAverage (fun z ↦ poissonKernel 0 ζ z * ‖g z‖ ^ 2) 0 1 := by
    refine Real.circleAverage_mono (hci_2AKg.sub hci_A2K) hci_Kg2 fun z hz ↦ ?_
    have hsq : 2 * A * ‖g z‖ - A ^ 2 ≤ ‖g z‖ ^ 2 := by nlinarith [sq_nonneg (‖g z‖ - A)]
    calc (2 * A) * (poissonKernel 0 ζ z * ‖g z‖) - A ^ 2 * poissonKernel 0 ζ z
        = poissonKernel 0 ζ z * (2 * A * ‖g z‖ - A ^ 2) := by ring
      _ ≤ poissonKernel 0 ζ z * ‖g z‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (hK_nn z hz)
  have hsmul1 : Real.circleAverage (fun z ↦ (2 * A) * (poissonKernel 0 ζ z * ‖g z‖)) 0 1 =
      (2 * A) * Real.circleAverage (fun z ↦ poissonKernel 0 ζ z * ‖g z‖) 0 1 := by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := 2 * A)
      (f := fun z ↦ poissonKernel 0 ζ z * ‖g z‖) (c := 0) (R := 1)
  have hsmul2 : Real.circleAverage (fun z ↦ A ^ 2 * poissonKernel 0 ζ z) 0 1 =
      A ^ 2 * Real.circleAverage (poissonKernel 0 ζ) 0 1 := by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := A ^ 2)
      (f := poissonKernel 0 ζ) (c := 0) (R := 1)
  rw [Real.circleAverage_fun_sub hci_2AKg hci_A2K,
    hsmul1, hsmul2, TauCeti.circleAverage_poissonKernel hζ_abs, mul_one] at hmono
  have hA_nn : 0 ≤ A := norm_nonneg _
  nlinarith

/-- **Closed-disc Littlewood $L^2$ subordination.** If `g` and `ω` are continuous on
`Metric.closedBall (0 : ℂ) 1` and complex differentiable on `Metric.ball (0 : ℂ) 1`, and `ω` maps
`Metric.closedBall (0 : ℂ) 1` into itself with `ω 0 = 0`, then the unit-circle average of
`‖g ∘ ω‖ ^ 2` is at most that of `‖g‖ ^ 2`. -/
theorem circleAverage_norm_sq_comp_le {g ω : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) (hω : DiffContOnCl ℂ ω (Metric.ball 0 1))
    (hmaps : Set.MapsTo ω (Metric.closedBall 0 1) (Metric.closedBall 0 1)) (hω0 : ω 0 = 0) :
    Real.circleAverage (fun z ↦ ‖g (ω z)‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 1 := by
  let h : ℂ → ℝ := fun z ↦ ‖g z‖ ^ 2
  have hg_cl : ContinuousOn g (Metric.closedBall 0 1) :=
    continuousOn_closedBall_of_diffContOnCl hg
  have hω_cl : ContinuousOn ω (Metric.closedBall 0 1) :=
    continuousOn_closedBall_of_diffContOnCl hω
  have hh_sph : ContinuousOn h (Metric.sphere 0 |(1 : ℝ)|) :=
    (hg_cl.norm.pow 2).mono (by rw [abs_one]; exact sphere_subset_closedBall)
  have hh_ci : CircleIntegrable h 0 1 := hh_sph.circleIntegrable'
  have hhc_ci : CircleIntegrable (fun z ↦ (h z : ℂ)) 0 1 :=
    (Complex.continuous_ofReal.comp_continuousOn hh_sph).circleIntegrable'
  let F : ℂ → ℂ := fun w ↦ Real.circleAverage (fun z ↦ herglotzRieszKernel 0 w z • (h z : ℂ)) 0 1
  have hball_sub_compl : Metric.ball (0 : ℂ) 1 ⊆ (Metric.sphere (0 : ℂ) |(1 : ℝ)|)ᶜ :=
    fun w hw hws ↦ (mem_ball_zero_iff.mp hw).ne (by simpa using mem_sphere_zero_iff_norm.mp hws)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul hhc_ci).mono hball_sub_compl
  have hF_re : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (F w).re = Real.circleAverage (fun z ↦ poissonKernel 0 w z * h z) 0 1 := fun w hw ↦ by
    rw [re_circleAverage_herglotzRieszKernel_smul hh_ci (hball_sub_compl hw),
      ← poissonKernel_eq_re_herglotzRieszKernel]
    rfl
  have hF0_re : (F 0).re = Real.circleAverage h 0 1 := by
    rw [hF_re 0 (mem_ball_self one_pos)]
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
    simp [poissonKernel_def, hz1]
  have hρ_bound : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * ω z)‖ ^ 2) 0 1 ≤
        Real.circleAverage h 0 1 := fun ρ ⟨hρ0, hρ1⟩ ↦ by
    let ψ : ℂ → ℂ := fun z ↦ (ρ : ℂ) * ω z
    have hψ_mem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ψ z ∈ Metric.ball (0 : ℂ) 1 :=
      fun z hz ↦ mul_mem_ball_of_mem_closedBall hρ0 hρ1 (hmaps hz)
    have hFψ_dc : DiffContOnCl ℂ (F ∘ ψ) (Metric.ball 0 |(1 : ℝ)|) := by
      rw [abs_one]
      refine ⟨hF_diff.comp ((differentiableOn_const (ρ : ℂ)).mul hω.differentiableOn)
        (fun z hz ↦ hψ_mem z (ball_subset_closedBall hz)), ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hF_diff.continuousOn.comp (continuousOn_const.mul hω_cl) hψ_mem
    have hmv : Real.circleAverage (F ∘ ψ) 0 1 = F 0 := by
      simpa [Function.comp_apply, ψ, hω0] using hFψ_dc.circleAverage
    have hFψ_ci : CircleIntegrable (F ∘ ψ) 0 1 :=
      ((by simpa [abs_one, closure_ball (0 : ℂ) one_ne_zero] using hFψ_dc.continuousOn :
        ContinuousOn (F ∘ ψ) (Metric.closedBall 0 1)).mono
        (by rw [abs_one]; exact sphere_subset_closedBall)).circleIntegrable'
    have hre_mv : Real.circleAverage (fun z ↦ (F (ψ z)).re) 0 1 = Real.circleAverage h 0 1 := by
      have hcomm := Complex.reCLM.circleAverage_comp_comm hFψ_ci
      change Real.circleAverage (fun z ↦ (F (ψ z)).re) 0 1 =
        (Real.circleAverage (F ∘ ψ) 0 1).re at hcomm
      rw [hcomm, hmv, hF0_re]
    have hci_lhs : CircleIntegrable (fun z ↦ ‖g (ψ z)‖ ^ 2) 0 1 :=
      (((hg_cl.comp (continuousOn_const.mul hω_cl)
        (fun z hz ↦ ball_subset_closedBall (hψ_mem z hz))).norm.pow 2).mono
        (by rw [abs_one]; exact sphere_subset_closedBall)).circleIntegrable'
    have hci_rhs : CircleIntegrable (fun z ↦ (F (ψ z)).re) 0 1 :=
      (Complex.continuous_re.comp_continuousOn
        ((by simpa [abs_one, closure_ball (0 : ℂ) one_ne_zero] using hFψ_dc.continuousOn :
          ContinuousOn (F ∘ ψ) (Metric.closedBall 0 1)).mono
          (by rw [abs_one]; exact sphere_subset_closedBall))).circleIntegrable'
    refine (Real.circleAverage_mono hci_lhs hci_rhs fun z hz ↦ ?_).trans_eq hre_mv
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (by simpa using hz)
    rw [hF_re (ψ z) (hψ_mem z hz_cl)]
    exact norm_sq_le_circleAverage_poissonKernel hg (hψ_mem z hz_cl)
  have hcont_lhs := continuousOn_circleAverage_comp_scaled (continuous_norm.pow 2) hg_cl hω_cl hmaps
  have hle1 := le_at_one_of_le_on_Ioo hcont_lhs continuousOn_const hρ_bound
  simpa [h] using hle1

/-- **Open-disc radial Littlewood $L^2$ subordination.** If `g` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and `IsSubordinate f g`, then for every radius `0 < ρ < 1`, the circle
average of `‖f‖ ^ 2` on `Metric.sphere 0 ρ` is at most that of `‖g‖ ^ 2`. -/
theorem IsSubordinate.circleAverage_norm_sq_le {f g : ℂ → ℂ} (hsub : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ ≤
      Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 ρ := by
  rw [isSubordinate_iff] at hsub
  obtain ⟨ω, hω, heq⟩ := hsub
  obtain ⟨hωρ_dc, hωρ_maps, hωρ_0⟩ := scaled_schwarz_props hω hρ0 hρ1
  have hgρ_dc := diffContOnCl_comp_mul_of_differentiableOn hg hρ0 hρ1
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hmain := circleAverage_norm_sq_comp_le hgρ_dc hωρ_dc hωρ_maps hωρ_0
  have hlhs : Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ =
      Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * ((ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z)))‖ ^ 2) 0 1 := by
    calc Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 ρ
        = Real.circleAverage (fun z ↦ ‖g (ω z)‖ ^ 2) 0 ρ :=
          Real.circleAverage_congr_sphere fun z hz ↦ by
            have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff]
              simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using
                (mem_sphere_zero_iff_norm.mp hz).trans_lt (by simpa [abs_of_pos hρ0] using hρ1)
            rw [heq hz_ball, Function.comp_apply]
      _ = Real.circleAverage (fun z ↦ ‖g (ω ((ρ : ℂ) * z + 0))‖ ^ 2) 0 1 :=
          Real.circleAverage_eq_circleAverage_zero_one
      _ = Real.circleAverage
            (fun z ↦ ‖g ((ρ : ℂ) * ((ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z)))‖ ^ 2) 0 1 := by
          congr 1; ext z; rw [add_zero, mul_inv_cancel_left₀ hρ_ne]
  have hrhs : Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 ρ =
      Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * z)‖ ^ 2) 0 1 := by
    simpa using (Real.circleAverage_eq_circleAverage_zero_one (f := fun z ↦ ‖g z‖ ^ 2)
      (c := 0) (R := ρ))
  rw [hlhs, hrhs]
  exact hmain

/-! ### Nowhere-vanishing $L^r$ (`0 < r`) subordination and affine binomial specialization -/

/-- **Boundary unit-circle $L^r$ subordination for nowhere-vanishing analytic majorants.** If `g`
and `ω` are continuous on `Metric.closedBall (0 : ℂ) 1` and complex differentiable on
`Metric.ball (0 : ℂ) 1`, `g` is nowhere zero on `Metric.ball (0 : ℂ) 1`, and `ω` maps
`Metric.closedBall (0 : ℂ) 1` into itself with `ω 0 = 0`, then for every `0 < r`,
`Real.circleAverage (fun z ↦ ‖g (ω z)‖ ^ r) 0 1 ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ r) 0 1`. -/
theorem circleAverage_norm_rpow_comp_le_of_ne_zero {g ω : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0)
    (hω : DiffContOnCl ℂ ω (Metric.ball 0 1))
    (hmaps : Set.MapsTo ω (Metric.closedBall 0 1) (Metric.closedBall 0 1)) (hω0 : ω 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z ↦ ‖g (ω z)‖ ^ r) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖g z‖ ^ r) 0 1 := by
  obtain ⟨H, hH_diff, hH_norm⟩ :=
    exists_holomorphic_half_rpow_on_ball hg.differentiableOn hne r
  have hg_cl : ContinuousOn g (Metric.closedBall 0 1) :=
    continuousOn_closedBall_of_diffContOnCl hg
  have hω_cl : ContinuousOn ω (Metric.closedBall 0 1) :=
    continuousOn_closedBall_of_diffContOnCl hω
  have hφ_cont : Continuous (fun w : ℂ ↦ ‖w‖ ^ r) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hr.le
  have hcont_lhs := continuousOn_circleAverage_comp_scaled hφ_cont hg_cl hω_cl hmaps
  have hcont_rhs := continuousOn_circleAverage_comp_scaled hφ_cont hg_cl continuousOn_id
    (mapsTo_id _)
  have hρ_bound : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * ω z)‖ ^ r) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * id z)‖ ^ r) 0 1 := fun ρ ⟨hρ0, hρ1⟩ ↦ by
    have hHρ_dc := diffContOnCl_comp_mul_of_differentiableOn hH_diff hρ0 hρ1
    have hmain := circleAverage_norm_sq_comp_le hHρ_dc hω hmaps hω0
    have hlhs : Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * ω z)‖ ^ r) 0 1 =
        Real.circleAverage (fun z ↦ ‖H ((ρ : ℂ) * ω z)‖ ^ 2) 0 1 :=
      Real.circleAverage_congr_sphere fun z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          sphere_subset_closedBall (by simpa using hz)
        exact (hH_norm _ (mul_mem_ball_of_mem_closedBall hρ0 hρ1 (hmaps hz_cl))).symm
    have hrhs : Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * id z)‖ ^ r) 0 1 =
        Real.circleAverage (fun z ↦ ‖H ((ρ : ℂ) * z)‖ ^ 2) 0 1 :=
      Real.circleAverage_congr_sphere fun z hz ↦ by
        have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          sphere_subset_closedBall (by simpa using hz)
        simpa using (hH_norm _ (mul_mem_ball_of_mem_closedBall hρ0 hρ1 hz_cl)).symm
    rw [hlhs, hrhs]
    exact hmain
  have hle1 := le_at_one_of_le_on_Ioo hcont_lhs hcont_rhs hρ_bound
  simpa using hle1

/-- **Open-disc radial $L^r$ subordination for nowhere-vanishing analytic majorants.** If `g` is
complex differentiable and nowhere zero on `Metric.ball (0 : ℂ) 1` and `IsSubordinate f g`, then
for every `0 < ρ < 1` and `0 < r`,
`Real.circleAverage (fun z ↦ ‖f z‖ ^ r) 0 ρ ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ r) 0 ρ`. -/
theorem IsSubordinate.circleAverage_norm_rpow_le_of_ne_zero {f g : ℂ → ℂ}
    (hsub : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ r) 0 ρ ≤
      Real.circleAverage (fun z ↦ ‖g z‖ ^ r) 0 ρ := by
  rw [isSubordinate_iff] at hsub
  obtain ⟨ω, hω, heq⟩ := hsub
  obtain ⟨hωρ_dc, hωρ_maps, hωρ_0⟩ := scaled_schwarz_props hω hρ0 hρ1
  have hgρ_dc := diffContOnCl_comp_mul_of_differentiableOn hg hρ0 hρ1
  have hgρ_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, g ((ρ : ℂ) * z) ≠ 0 := fun z hz ↦
    hne _ (mul_mem_ball_of_mem_closedBall hρ0 hρ1 (ball_subset_closedBall hz))
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hmain := circleAverage_norm_rpow_comp_le_of_ne_zero hgρ_dc hgρ_ne hωρ_dc hωρ_maps hωρ_0 hr
  have hlhs : Real.circleAverage (fun z ↦ ‖f z‖ ^ r) 0 ρ =
      Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * ((ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z)))‖ ^ r) 0 1 := by
    calc Real.circleAverage (fun z ↦ ‖f z‖ ^ r) 0 ρ
        = Real.circleAverage (fun z ↦ ‖g (ω z)‖ ^ r) 0 ρ :=
          Real.circleAverage_congr_sphere fun z hz ↦ by
            have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff]
              simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using
                (mem_sphere_zero_iff_norm.mp hz).trans_lt (by simpa [abs_of_pos hρ0] using hρ1)
            rw [heq hz_ball, Function.comp_apply]
      _ = Real.circleAverage (fun z ↦ ‖g (ω ((ρ : ℂ) * z + 0))‖ ^ r) 0 1 :=
          Real.circleAverage_eq_circleAverage_zero_one
      _ = Real.circleAverage
            (fun z ↦ ‖g ((ρ : ℂ) * ((ρ : ℂ)⁻¹ * ω ((ρ : ℂ) * z)))‖ ^ r) 0 1 := by
          congr 1; ext z; rw [add_zero, mul_inv_cancel_left₀ hρ_ne]
  have hrhs : Real.circleAverage (fun z ↦ ‖g z‖ ^ r) 0 ρ =
      Real.circleAverage (fun z ↦ ‖g ((ρ : ℂ) * z)‖ ^ r) 0 1 := by
    simpa using (Real.circleAverage_eq_circleAverage_zero_one (f := fun z ↦ ‖g z‖ ^ r)
      (c := 0) (R := ρ))
  rw [hlhs, hrhs]
  exact hmain

/-- **Affine binomial $L^r$ subordination (circle-average form).** For any `ω` continuous on
`Metric.closedBall (0 : ℂ) 1` and complex differentiable on `Metric.ball (0 : ℂ) 1` mapping
`Metric.closedBall (0 : ℂ) 1` into itself with `ω 0 = 0`, any `c : ℂ` with `‖c‖ ≤ 1`, and any
`0 < r`, `Real.circleAverage (fun z ↦ ‖1 + c * ω z‖ ^ r) 0 1 ≤
Real.circleAverage (fun z ↦ ‖1 + c * z‖ ^ r) 0 1`. -/
theorem circleAverage_norm_one_add_mul_rpow_le {ω : ℂ → ℂ}
    (hω : DiffContOnCl ℂ ω (Metric.ball 0 1))
    (hmaps : Set.MapsTo ω (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hω0 : ω 0 = 0) {c : ℂ} (hc : ‖c‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z ↦ ‖1 + c * ω z‖ ^ r) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖1 + c * z‖ ^ r) 0 1 := by
  have hg : DiffContOnCl ℂ (fun z : ℂ ↦ 1 + c * z) (Metric.ball 0 1) :=
    ((differentiable_const (1 : ℂ)).add
      ((differentiable_const c).mul differentiable_id)).diffContOnCl
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) + c * z ≠ 0 := fun z hz h0 ↦ by
    have hlt : ‖c * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hc).trans_lt (mem_ball_zero_iff.mp hz)
    have heq1 : c * z = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq1, norm_neg, norm_one] at hlt
    exact lt_irrefl _ hlt
  exact circleAverage_norm_rpow_comp_le_of_ne_zero hg hne hω hmaps hω0 hr

/-- **Affine binomial $L^r$ subordination (interval-integral form).** For any `ω` continuous on
`Metric.closedBall (0 : ℂ) 1` and complex differentiable on `Metric.ball (0 : ℂ) 1` mapping
`Metric.closedBall (0 : ℂ) 1` into itself with `ω 0 = 0`, any `c : ℂ` with `‖c‖ ≤ 1`, and any
`0 < r`,
`∫ θ in 0..(2 * π), ‖1 + c * ω (exp (θ * I))‖ ^ r ≤ ∫ θ in 0..(2 * π), ‖1 + c * exp (θ * I)‖ ^ r`.
-/
theorem integral_norm_one_add_mul_rpow_le {ω : ℂ → ℂ}
    (hω : DiffContOnCl ℂ ω (Metric.ball 0 1))
    (hmaps : Set.MapsTo ω (Metric.closedBall 0 1) (Metric.closedBall 0 1))
    (hω0 : ω 0 = 0) {c : ℂ} (hc : ‖c‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 + c * ω (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ r) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 + c * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ r := by
  have h := circleAverage_norm_one_add_mul_rpow_le hω hmaps hω0 hc hr
  simp only [Real.circleAverage_def, circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul] at h
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr Real.two_pi_pos)).mp h

/-! ### Rotational benchmark and sharpness of `ω 0 = 0` -/

private lemma circleAverage_norm_sq_one_add :
    Real.circleAverage (fun z : ℂ ↦ ‖(1 : ℂ) + z‖ ^ 2) 0 1 = 2 := by
  let k : ℂ → ℂ := fun z ↦ 2 + 2 * z
  have hk_dc : DiffContOnCl ℂ k (Metric.ball 0 |(1 : ℝ)|) :=
    ((differentiable_const (2 : ℂ)).add
      ((differentiable_const (2 : ℂ)).mul differentiable_id)).diffContOnCl
  have hk_ci : CircleIntegrable k 0 1 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).continuousOn :
      ContinuousOn k (Metric.sphere 0 |(1 : ℝ)|))).circleIntegrable'
  have hcongr : Real.circleAverage (fun z : ℂ ↦ ‖(1 : ℂ) + z‖ ^ 2) 0 1 =
      Real.circleAverage (fun z : ℂ ↦ (k z).re) 0 1 :=
    Real.circleAverage_congr_sphere fun z hz ↦ by
      have hz1 : z.re * z.re + z.im * z.im = 1 := by
        have h1 : ‖z‖ ^ 2 = 1 := by
          rw [show ‖z‖ = 1 by simpa using mem_sphere_zero_iff_norm.mp hz, one_pow]
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, add_re, one_re, add_im, one_im, zero_add, k, mul_re,
        re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith
  rw [hcongr]
  have hcomm := Complex.reCLM.circleAverage_comp_comm hk_ci
  have hmv : Real.circleAverage k 0 1 = 2 := by simpa [k] using hk_dc.circleAverage
  simpa [Function.comp_def, hmv] using hcomm

/-- **Rotational equality for `1 + z` at `r = 2`.** For every `u : ℂ` on the unit circle
(`‖u‖ = 1`), precomposing `z ↦ 1 + z` with the rotation `z ↦ u * z` preserves the $L^2$ unit-circle
average: `Real.circleAverage (fun z ↦ ‖1 + u * z‖ ^ 2) 0 1 =
Real.circleAverage (fun z ↦ ‖1 + z‖ ^ 2) 0 1`. -/
theorem circleAverage_norm_sq_one_add_comp_rotation {u : ℂ} (hu : ‖u‖ = 1) :
    Real.circleAverage (fun z ↦ ‖1 + u * z‖ ^ 2) 0 1 =
      Real.circleAverage (fun z ↦ ‖1 + z‖ ^ 2) 0 1 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hle1 : Real.circleAverage (fun z ↦ ‖1 + u * z‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖1 + z‖ ^ 2) 0 1 :=
    circleAverage_norm_sq_comp_le
      ((differentiable_const (1 : ℂ)).add differentiable_id).diffContOnCl
      ((differentiable_const u).mul differentiable_id).diffContOnCl
      (fun z hz ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, hu, one_mul]
        exact mem_closedBall_zero_iff.mp hz)
      (mul_zero u)
  have hle2 : Real.circleAverage (fun z ↦ ‖1 + z‖ ^ 2) 0 1 ≤
      Real.circleAverage (fun z ↦ ‖1 + u * z‖ ^ 2) 0 1 := by
    have h := circleAverage_norm_sq_comp_le (g := fun z ↦ 1 + u * z) (ω := fun z ↦ u⁻¹ * z)
      ((differentiable_const (1 : ℂ)).add (differentiable_id.const_mul u)).diffContOnCl
      (differentiable_id.const_mul u⁻¹).diffContOnCl
      (fun z hz ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, norm_inv, hu, inv_one, one_mul]
        exact mem_closedBall_zero_iff.mp hz)
      (mul_zero u⁻¹)
    simpa [mul_inv_cancel_left₀ hu_ne] using h
  exact le_antisymm hle1 hle2

/-- **Sharpness of `ω 0 = 0` in Littlewood subordination.** Without the origin-fixing condition
`ω 0 = 0`, closed-disc $L^2$ subordination fails on `g z = 1 + z`: the constant self-map
`ω = fun _ ↦ 1` satisfies `DiffContOnCl ℂ ω (Metric.ball 0 1)` and maps
`Metric.closedBall (0 : ℂ) 1` into itself, yet its $L^2$ circle average is `4 > 2`. -/
theorem not_forall_circleAverage_norm_sq_comp_le_without_map_zero :
    ¬ ∀ ω : ℂ → ℂ, DiffContOnCl ℂ ω (Metric.ball 0 1) →
      Set.MapsTo ω (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
      Real.circleAverage (fun z ↦ ‖(1 : ℂ) + ω z‖ ^ 2) 0 1 ≤
        Real.circleAverage (fun z ↦ ‖(1 : ℂ) + z‖ ^ 2) 0 1 := by
  intro h
  have h1 := h (fun _ ↦ 1) (differentiable_const (1 : ℂ)).diffContOnCl
    (fun _ _ ↦ by simp)
  have hlhs : Real.circleAverage (fun _ : ℂ ↦ ‖(1 : ℂ) + 1‖ ^ 2) 0 1 = 4 := by
    rw [Real.circleAverage_const]
    norm_num
  rw [hlhs, circleAverage_norm_sq_one_add] at h1
  linarith

end Complex
