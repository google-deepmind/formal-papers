module

public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.FourierKernel
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Lattice Heat Kernel Nash, Hölder, Weighted Summability, and Local CLT Estimates

Formalizes elementary trigonometric and exponential Hölder inequalities, unweighted real Fourier
Nash and space-time Hölder bounds for the continuous-time lattice heat kernel on `ℤ`, exponentially
weighted `ℓ¹(ℤ)` and `ℓ²(ℤ)` interpolation bounds, and uniform local central limit theorem
convergence to the continuum whole-line heat kernel.

## Main declarations

* `ProbabilityTheory.DiscreteHeat.two_div_pi_sq_mul_sq_le_one_sub_cos`,
  `ProbabilityTheory.DiscreteHeat.abs_cos_sub_cos_le_rpow`,
  `ProbabilityTheory.DiscreteHeat.abs_exp_neg_sub_exp_neg_le_rpow`,
  `ProbabilityTheory.DiscreteHeat.abs_one_sub_cos_sub_sq_div_two_le`: elementary trigonometric and
  exponential Hölder and Taylor remainder estimates.
* `ProbabilityTheory.DiscreteHeat.discreteHeatKernel_le_nash`,
  `ProbabilityTheory.DiscreteHeat.abs_discreteHeatKernel_sub_space_le`,
  `ProbabilityTheory.DiscreteHeat.abs_discreteHeatKernel_sub_time_dimensionless_le`,
  `ProbabilityTheory.DiscreteHeat.abs_discreteHeatKernel_sub_time_le`: unweighted real Fourier Nash
  and space-time Hölder estimates for `discreteHeatKernel`.
* `ProbabilityTheory.DiscreteHeat.tsum_discreteHeatKernel_weighted_l1_l2_le`,
  `ProbabilityTheory.DiscreteHeat.tsum_abs_discreteHeatKernel_sub_space_weighted_l1_l2_le`,
  `ProbabilityTheory.DiscreteHeat.tsum_abs_discreteHeatKernel_sub_time_weighted_l1_l2_le`:
  exponentially weighted `ℓ¹(ℤ)` and `ℓ²(ℤ)` interpolation bounds.
* `ProbabilityTheory.DiscreteHeat.tauCeti_heatKernel_half_mul_eq`,
  `ProbabilityTheory.DiscreteHeat.fourier_integral_eq_tauCeti_heatKernel`,
  `ProbabilityTheory.DiscreteHeat.exists_nat_abs_localCLT_sub_lt`,
  `ProbabilityTheory.DiscreteHeat.tendstoUniformlyOn_localCLT_sub`,
  `ProbabilityTheory.DiscreteHeat.tendstoUniformlyOn_localCLT_explicit_sub`,
  `ProbabilityTheory.DiscreteHeat.tendstoUniformlyOn_localCLT_explicit_box`,
  `ProbabilityTheory.DiscreteHeat.tendsto_localCLT_origin`,
  `ProbabilityTheory.DiscreteHeat.discreteHeatKernel_nash_holder_localCLT_witness`: bridge to
  `TauCeti.heatKernel`, real Fourier inversion, uniform Local CLT (in both `TauCeti.heatKernel`
  and explicit Gaussian forms, plus compact-box specialization), and concrete non-vacuity
  witnesses.

## References

* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory.DiscreteHeat

/-! ### 1. Elementary Trigonometric and Exponential Hölder Inequalities -/

private lemma rpow_interp_le {D A B u : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ∈ Icc (0 : ℝ) 1) (hDA : D ≤ A) (hDB : D ≤ B) :
    D ≤ A ^ (1 - u) * B ^ u := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · exact mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  · calc D
      _ = D ^ ((1 - u) + u) := by rw [sub_add_cancel, Real.rpow_one]
      _ = D ^ (1 - u) * D ^ u := Real.rpow_add hD_pos (1 - u) u
      _ ≤ A ^ (1 - u) * B ^ u :=
        mul_le_mul (Real.rpow_le_rpow hD hDA (sub_nonneg.mpr hu.2))
          (Real.rpow_le_rpow hD hDB hu.1) (Real.rpow_nonneg hD _) (Real.rpow_nonneg hA _)

/-- Quadratic lower bound $(2 / \pi^2) \theta^2 \le 1 - \cos \theta$ on $[-\pi, \pi]$. -/
theorem two_div_pi_sq_mul_sq_le_one_sub_cos {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  linarith [Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr hθ)]

/-- Fractional Hölder bound $|\cos(\theta x) - \cos(\theta y)| \le 2^{1 - u} |\theta|^u |x - y|^u$
for all $\theta, x, y \in \mathbb{R}$ and $u \in [0, 1]$. -/
theorem abs_cos_sub_cos_le_rpow (θ x y : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |Real.cos (θ * x) - Real.cos (θ * y)| ≤ (2 : ℝ) ^ (1 - u) * |θ| ^ u * |x - y| ^ u := by
  have h2 : |Real.cos (θ * x) - Real.cos (θ * y)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (θ * x), Real.abs_cos_le_one (θ * y)])
  have h1 : |Real.cos (θ * x) - Real.cos (θ * y)| ≤ |θ| * |x - y| :=
    (Real.abs_cos_sub_cos_le (θ * x) (θ * y)).trans_eq (by rw [← mul_sub, abs_mul])
  refine (rpow_interp_le (abs_nonneg _) (by positivity) (by positivity) hu h2 h1).trans_eq ?_
  rw [Real.mul_rpow (abs_nonneg θ) (abs_nonneg (x - y)), mul_assoc]

/-- Fractional Hölder bound $|\exp(-A) - \exp(-B)| \le |A - B|^u$ for $A, B \ge 0$ and
$u \in [0, 1]$. -/
theorem abs_exp_neg_sub_exp_neg_le_rpow {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| ^ u := by
  have hexp_ord {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
      |Real.exp (-s) - Real.exp (-t)| ≤ 1 ∧ |Real.exp (-s) - Real.exp (-t)| ≤ t - s := by
    have hge : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hs1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    have h1 : 1 - (t - s) ≤ Real.exp (-(t - s)) := by linarith [Real.add_one_le_exp (-(t - s))]
    have hmul : Real.exp (-s) * (1 - (t - s)) ≤ Real.exp (-t) :=
      (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    exact ⟨by linarith [Real.exp_pos (-t)], by nlinarith [sub_nonneg.mpr ht, Real.exp_pos (-s)]⟩
  have hbound : |Real.exp (-A) - Real.exp (-B)| ≤ 1 ∧
      |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| := by
    rcases le_total A B with hAB | hBA
    · rw [abs_sub_comm A B, abs_of_nonneg (sub_nonneg.mpr hAB)]; exact hexp_ord hA hAB
    · rw [abs_sub_comm (Real.exp (-A)) (Real.exp (-B)), abs_of_nonneg (sub_nonneg.mpr hBA)]
      exact hexp_ord hB hBA
  simpa using rpow_interp_le (abs_nonneg _) zero_le_one (abs_nonneg _) hu hbound.1 hbound.2

/-- Fourth-order Taylor remainder $|(1 - \cos u) - u^2 / 2| \le u^4 / 24$ for all
$u \in \mathbb{R}$. -/
theorem abs_one_sub_cos_sub_sq_div_two_le (u : ℝ) :
    |(1 - Real.cos u) - u ^ 2 / 2| ≤ u ^ 4 / 24 := by
  suffices h : ∀ v : ℝ, 0 ≤ v → |(1 - Real.cos v) - v ^ 2 / 2| ≤ v ^ 4 / 24 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have hneg := h (-u) (neg_nonneg.mpr hu)
      rwa [Real.cos_neg, neg_sq, Even.neg_pow (by decide : Even 4)] at hneg
  intro v hv
  have hge : 1 - Real.cos v ≤ v ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := v)]
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - (1 - Real.cos s))
      (t - Real.sin t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin t) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (hd1.sub hd2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
    (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ t - Real.sin t).intervalIntegrable 0 v)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.cos_zero,
    sub_self, sub_zero] at hftc
  have hftc_pow := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := v)
    (fun t _ ↦ ((hasDerivAt_pow 4 t).div_const 24).congr_deriv (by ring))
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 / 6).intervalIntegrable 0 v)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    at hftc_pow
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge), ← hftc, ← hftc_pow]
  exact intervalIntegral.integral_mono_on hv
    ((by fun_prop : Continuous fun t : ℝ ↦ t - Real.sin t).intervalIntegrable 0 v)
    ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 / 6).intervalIntegrable 0 v)
    fun t ht ↦ by linarith [Real.sin_ge_sub_cube ht.1]

/-! ### 2. Unweighted Real Fourier Nash and Space-Time Hölder Bounds -/

private lemma intervalIntegral_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) :
    (∫ θ in -Real.pi..Real.pi, Real.exp (-b * θ ^ 2)) ≤ Real.sqrt (Real.pi / b) := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian b]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma intervalIntegral_abs_mul_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) :
    (∫ θ in -Real.pi..Real.pi, |θ| * Real.exp (-b * θ ^ 2)) ≤ 1 / b := by
  have hd (θ : ℝ) : HasDerivAt (fun t : ℝ ↦ -Real.exp (-b * t ^ 2) / (2 * b))
      (θ * Real.exp (-b * θ ^ 2)) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-2 * b * θ) θ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 θ).const_mul (-b)
    exact ((((Real.hasDerivAt_exp _).scomp θ h1).neg).div_const (2 * b)).congr_deriv
      (by simp [smul_eq_mul]; field_simp [hb.ne'])
  have hpos : (∫ θ in (0 : ℝ)..Real.pi, θ * Real.exp (-b * θ ^ 2)) ≤ 1 / (2 * b) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi) (fun θ _ ↦ hd θ)
      ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp (-b * θ ^ 2)).intervalIntegrable 0
        Real.pi)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      neg_div, sub_neg_eq_add]
    linarith [show 0 ≤ Real.exp (-b * Real.pi ^ 2) / (2 * b) by positivity]
  have hcont_abs : Continuous fun θ : ℝ ↦ |θ| * Real.exp (-b * θ ^ 2) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := -Real.pi) (b := 0) (c := Real.pi) (μ := volume)
    (hcont_abs.intervalIntegrable (-Real.pi) 0) (hcont_abs.intervalIntegrable 0 Real.pi)).symm
  have hleft : (∫ θ in -Real.pi..(0 : ℝ), |θ| * Real.exp (-b * θ ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, θ * Real.exp (-b * θ ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ ↦ |θ| * Real.exp (-b * θ ^ 2)) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero, abs_neg, neg_sq] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; rw [abs_of_nonneg hθ.1]
  have hright : (∫ θ in (0 : ℝ)..Real.pi, |θ| * Real.exp (-b * θ ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, θ * Real.exp (-b * θ ^ 2) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ; rw [abs_of_nonneg hθ.1]
  rw [hsplit, hleft, hright]
  linarith [show 1 / (2 * b) + 1 / (2 * b) = 1 / b by field_simp; ring]

private lemma exp_fourier_le_gaussian {α τ θ : ℝ} (haτ : 0 ≤ α * τ)
    (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    Real.exp (-α * τ * (1 - Real.cos θ)) ≤ Real.exp (-(2 * α * τ / Real.pi ^ 2) * θ ^ 2) := by
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left (two_div_pi_sq_mul_sq_le_one_sub_cos hθ) haτ
  linarith [show α * τ * (2 / Real.pi ^ 2 * θ ^ 2) = 2 * α * τ / Real.pi ^ 2 * θ ^ 2 by ring]

private lemma inv_le_two_mul_one_add_inv {u : ℝ} (hu : 1 < u) : u⁻¹ ≤ 2 * (1 + u)⁻¹ := by
  have hu0 : 0 < u := by linarith
  calc u⁻¹ = 2 * (2 * u)⁻¹ := by field_simp [hu0.ne']
    _ ≤ 2 * (1 + u)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) zero_le_two

/-- Unweighted Nash diffusive decay bound: for $\alpha > 0, \tau \ge 0$, and $x \in \mathbb{Z}$,
`discreteHeatKernel α τ x ≤ 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ))`. -/
theorem discreteHeatKernel_le_nash {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) (x : ℤ) :
    discreteHeatKernel α τ x ≤ 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ)) := by
  have h1aτ_pos : 0 < 1 + α * τ := by positivity
  rcases le_or_gt (α * τ) 1 with hsmall | hlarge
  · refine (discreteHeatKernel_le_one α τ x).trans ?_
    have hmono : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 + α * τ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1aτ_pos (by linarith) (by norm_num)
    have h2rpow : 1 ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left zero_le_two).mpr (by norm_num)
      exact (le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr (by linarith)
    linarith
  · rw [discreteHeatKernel_of_pos_of_nonneg hα hτ x]
    let b : ℝ := 2 * α * τ / Real.pi ^ 2
    have hb_pos : 0 < b := div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
    have hint_le : (∫ θ in -Real.pi..Real.pi,
          Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))) ≤
        ∫ θ in -Real.pi..Real.pi, Real.exp (-b * θ ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ hθ ↦
          (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
            (exp_fourier_le_gaussian (by positivity) hθ)
    have hsqrt_eq : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / b) =
        Real.sqrt (Real.pi / 8) * (α * τ) ^ (-(1 / 2 : ℝ)) := by
      have haτ_pos : 0 < α * τ := by linarith
      have hpi_b : Real.pi / b = (Real.pi ^ 2) * ((Real.pi / 2) * (α * τ)⁻¹) := by
        dsimp only [b]; field_simp
      rw [hpi_b, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
        Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow (α * τ),
        ← Real.rpow_neg haτ_pos.le]
      have h8 : (2 : ℝ)⁻¹ * Real.sqrt (Real.pi / 2) = Real.sqrt (Real.pi / 8) := by
        have h4 : (2 : ℝ)⁻¹ = Real.sqrt (1 / 4) := by
          rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [h4, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
      calc (2 * Real.pi)⁻¹ * (Real.pi * (Real.sqrt (Real.pi / 2) * (α * τ) ^ (-(1 / 2 : ℝ))))
        _ = ((2 : ℝ)⁻¹ * Real.sqrt (Real.pi / 2)) * (α * τ) ^ (-(1 / 2 : ℝ)) := by
          field_simp [Real.pi_ne_zero]
        _ = Real.sqrt (Real.pi / 8) * (α * τ) ^ (-(1 / 2 : ℝ)) := by rw [h8]
    have hrpow_cmp : (α * τ) ^ (-(1 / 2 : ℝ)) ≤
        Real.sqrt 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos h1aτ_pos (by linarith : 1 + α * τ ≤ 2 * (α * τ))
        (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow zero_le_two (by positivity)] at h1
      have h2inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt 2 = 1 := by
        rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
      calc (α * τ) ^ (-(1 / 2 : ℝ))
        _ = Real.sqrt 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (α * τ) ^ (-(1 / 2 : ℝ))) := by
          linear_combination -(α * τ) ^ (-(1 / 2 : ℝ)) * h2inv
        _ ≤ Real.sqrt 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    have hconst_le : Real.sqrt (Real.pi / 8) * Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_mul (by positivity), show Real.pi / 8 * 2 = Real.pi / 4 by ring,
        Real.sqrt_le_left zero_le_two]
      linarith [Real.pi_le_four]
    calc (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
          Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))
      _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / b) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (intervalIntegral_exp_neg_mul_sq_le hb_pos))
          (by positivity)
      _ = Real.sqrt (Real.pi / 8) * (α * τ) ^ (-(1 / 2 : ℝ)) := hsqrt_eq
      _ ≤ (Real.sqrt (Real.pi / 8) * Real.sqrt 2) * (1 + α * τ) ^ (-(1 / 2 : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_cmp (Real.sqrt_nonneg _)
      _ ≤ 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)

private lemma abs_discreteHeatKernel_sub_space_lipschitz {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (x y : ℤ) :
    |discreteHeatKernel α τ x - discreteHeatKernel α τ y| ≤
      Real.pi * |(x : ℝ) - (y : ℝ)| * (1 + α * τ)⁻¹ := by
  have h1aτ_pos : 0 < 1 + α * τ := by positivity
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxy_ge1 : (1 : ℝ) ≤ |(x : ℝ) - (y : ℝ)| := by
      rw [← Int.cast_sub]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hxy)
    rcases le_or_gt (α * τ) 1 with hsmall | hlarge
    · have hle1 : |discreteHeatKernel α τ x - discreteHeatKernel α τ y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [discreteHeatKernel_nonneg α τ x, discreteHeatKernel_le_one α τ y],
          by linarith [discreteHeatKernel_le_one α τ x, discreteHeatKernel_nonneg α τ y]⟩
      calc |discreteHeatKernel α τ x - discreteHeatKernel α τ y|
        _ ≤ Real.pi * |(x : ℝ) - (y : ℝ)| * (2 : ℝ)⁻¹ :=
          hle1.trans (by nlinarith [Real.two_le_pi])
        _ ≤ Real.pi * |(x : ℝ) - (y : ℝ)| * (1 + α * τ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ h1aτ_pos (by linarith)) (by positivity)
    · rw [discreteHeatKernel_of_pos_of_nonneg hα hτ x, discreteHeatKernel_of_pos_of_nonneg hα hτ y,
        ← mul_sub, ← intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
      let b : ℝ := 2 * α * τ / Real.pi ^ 2
      have hb_pos : 0 < b := div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hint_dom : (∫ θ in -Real.pi..Real.pi,
            |Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
              Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (y : ℝ))|) ≤
          |(x : ℝ) - (y : ℝ)| * ∫ θ in -Real.pi..Real.pi, |θ| * Real.exp (-b * θ ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hpi_le
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ hθ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hcos_lip : |Real.cos (θ * (x : ℝ)) - Real.cos (θ * (y : ℝ))| ≤
            |θ| * |(x : ℝ) - (y : ℝ)| :=
          (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← mul_sub, abs_mul])
        exact (mul_le_mul (exp_fourier_le_gaussian (by positivity) hθ) hcos_lip
          (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
      have h1b : (2 * Real.pi)⁻¹ * (1 / b) = (Real.pi / 4) * (α * τ)⁻¹ := by
        dsimp only [b]; field_simp; ring
      calc (2 * Real.pi)⁻¹ * |∫ θ in -Real.pi..Real.pi,
            (Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
              Real.exp (-α * τ * (1 - Real.cos θ)) * Real.cos (θ * (y : ℝ)))|
        _ ≤ (2 * Real.pi)⁻¹ * (|(x : ℝ) - (y : ℝ)| * (1 / b)) :=
          mul_le_mul_of_nonneg_left
            ((intervalIntegral.abs_integral_le_integral_abs (μ := volume) hpi_le).trans <|
              hint_dom.trans <| mul_le_mul_of_nonneg_left
                (intervalIntegral_abs_mul_exp_neg_mul_sq_le hb_pos) (abs_nonneg _)) (by positivity)
        _ = |(x : ℝ) - (y : ℝ)| * ((Real.pi / 4) * (α * τ)⁻¹) := by rw [← h1b]; ring
        _ ≤ |(x : ℝ) - (y : ℝ)| * ((Real.pi / 4) * (2 * (1 + α * τ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_le_two_mul_one_add_inv hlarge)
            (by positivity)) (abs_nonneg _)
        _ ≤ Real.pi * |(x : ℝ) - (y : ℝ)| * (1 + α * τ)⁻¹ := by
          have heq : |(x : ℝ) - (y : ℝ)| * ((Real.pi / 4) * (2 * (1 + α * τ)⁻¹)) =
              (Real.pi / 2) * |(x : ℝ) - (y : ℝ)| * (1 + α * τ)⁻¹ := by ring
          rw [heq]; gcongr; linarith [Real.pi_pos]

/-- Unweighted spatial-Hölder estimate for `discreteHeatKernel`: for $u \in [0, 1]$, $\alpha > 0$,
$\tau \ge 0$, and $x, y \in \mathbb{Z}$,
$|p_\tau(x) - p_\tau(y)| \le 4 |(x - y : \mathbb{R})|^u (1 + \alpha \tau)^{-(1 + u) / 2}$. -/
theorem abs_discreteHeatKernel_sub_space_le {α τ u : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (hu : u ∈ Icc (0 : ℝ) 1) (x y : ℤ) :
    |discreteHeatKernel α τ x - discreteHeatKernel α τ y| ≤
      4 * |(x : ℝ) - (y : ℝ)| ^ u * (1 + α * τ) ^ (-(1 + u) / 2) := by
  have h1aτ_nn : 0 ≤ 1 + α * τ := by positivity
  have h1aτ_pos : 0 < 1 + α * τ := by positivity
  have hu0 : |discreteHeatKernel α τ x - discreteHeatKernel α τ y| ≤
      4 * (1 + α * τ) ^ (-(1 / 2 : ℝ)) := by
    have hpos_rpow : 0 ≤ (1 + α * τ) ^ (-(1 / 2 : ℝ)) := by positivity
    exact abs_le.mpr
      ⟨by linarith [discreteHeatKernel_nonneg α τ x, discreteHeatKernel_le_nash hα hτ y],
       by linarith [discreteHeatKernel_le_nash hα hτ x, discreteHeatKernel_nonneg α τ y]⟩
  have hu1 : |discreteHeatKernel α τ x - discreteHeatKernel α τ y| ≤
      4 * |(x : ℝ) - (y : ℝ)| * (1 + α * τ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    exact (abs_discreteHeatKernel_sub_space_lipschitz hα hτ x y).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg _))
        (by positivity)
  refine (rpow_interp_le (abs_nonneg _) (by positivity) (by positivity) hu hu0 hu1).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (abs_nonneg _)]
  calc (4 : ℝ) ^ (1 - u) * ((1 + α * τ) ^ (-(1 / 2 : ℝ))) ^ (1 - u) *
        ((4 : ℝ) ^ u * |(x : ℝ) - (y : ℝ)| ^ u * ((1 + α * τ) ^ (-1 : ℝ)) ^ u)
    _ = ((4 : ℝ) ^ (1 - u) * (4 : ℝ) ^ u) * |(x : ℝ) - (y : ℝ)| ^ u *
          (((1 + α * τ) ^ (-(1 / 2 : ℝ))) ^ (1 - u) * ((1 + α * τ) ^ (-1 : ℝ)) ^ u) := by ring
    _ = 4 * |(x : ℝ) - (y : ℝ)| ^ u * (1 + α * τ) ^ (-(1 + u) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), sub_add_cancel, Real.rpow_one,
        ← Real.rpow_mul h1aτ_nn, ← Real.rpow_mul h1aτ_nn, ← Real.rpow_add h1aτ_pos]
      congr 2; ring

private lemma abs_discreteHeatKernel_sub_time_half {α τ₁ τ₂ : ℝ} (hα : 0 < α) (hτ₁ : 0 ≤ τ₁)
    (hτ₂ : τ₁ ≤ τ₂) (x : ℤ) :
    |discreteHeatKernel α τ₂ x - discreteHeatKernel α τ₁ x| ≤
      8 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 + α * τ₁)⁻¹ := by
  have h1aτ₁_pos : 0 < 1 + α * τ₁ := by positivity
  have hτ_sub : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hτ₂
  have haτ_rpow_nn : 0 ≤ (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg hα.le hτ_sub) _
  rw [discreteHeatKernel_of_pos_of_nonneg hα (hτ₁.trans hτ₂) x,
    discreteHeatKernel_of_pos_of_nonneg hα hτ₁ x, ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hpi_le
    (f := fun θ : ℝ ↦ Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
      Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)))
  have hpointwise (θ : ℝ) :
      |Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
        Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))| ≤
      (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (|θ| * Real.exp (-α * τ₁ * (1 - Real.cos θ))) := by
    rw [← sub_mul, abs_mul]
    have hcos1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have haτ_sub_nn : 0 ≤ α * (τ₂ - τ₁) := mul_nonneg hα.le hτ_sub
    have harg_nn : 0 ≤ α * (τ₂ - τ₁) * (1 - Real.cos θ) := mul_nonneg haτ_sub_nn hcos1
    have hfac : |Real.exp (-α * τ₂ * (1 - Real.cos θ)) - Real.exp (-α * τ₁ * (1 - Real.cos θ))| =
        Real.exp (-α * τ₁ * (1 - Real.cos θ)) *
          |Real.exp (-(α * (τ₂ - τ₁) * (1 - Real.cos θ))) - Real.exp (-0)| := by
      rw [show -α * τ₂ * (1 - Real.cos θ) =
          -α * τ₁ * (1 - Real.cos θ) + -(α * (τ₂ - τ₁) * (1 - Real.cos θ)) by ring,
        Real.exp_add, neg_zero, Real.exp_zero, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_half : |Real.exp (-(α * (τ₂ - τ₁) * (1 - Real.cos θ))) - Real.exp (-0)| ≤
        (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 - Real.cos θ) ^ (1 / 2 : ℝ) := by
      have hh := abs_exp_neg_sub_exp_neg_le_rpow harg_nn le_rfl
        (u := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      rwa [sub_zero, abs_of_nonneg harg_nn, Real.mul_rpow haτ_sub_nn hcos1] at hh
    have hcos_theta : (1 - Real.cos θ) ^ (1 / 2 : ℝ) ≤ |θ| := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ), sq_nonneg θ])
    calc |Real.exp (-α * τ₂ * (1 - Real.cos θ)) - Real.exp (-α * τ₁ * (1 - Real.cos θ))| *
          |Real.cos (θ * (x : ℝ))|
      _ ≤ Real.exp (-α * τ₁ * (1 - Real.cos θ)) *
            |Real.exp (-(α * (τ₂ - τ₁) * (1 - Real.cos θ))) - Real.exp (-0)| := by
        rw [← hfac]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ Real.exp (-α * τ₁ * (1 - Real.cos θ)) * ((α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * |θ|) :=
        mul_le_mul_of_nonneg_left
          (hexp_half.trans (mul_le_mul_of_nonneg_left hcos_theta haτ_rpow_nn)) (Real.exp_pos _).le
      _ = (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (|θ| * Real.exp (-α * τ₁ * (1 - Real.cos θ))) := by ring
  rcases le_or_gt (α * τ₁) 1 with hsmall | hlarge
  · have hint_le : (∫ θ in -Real.pi..Real.pi,
          |Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
            Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))|) ≤
        (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (2 * Real.pi ^ 2) := by
      have hdom : (∫ θ in -Real.pi..Real.pi,
            |Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
              Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))|) ≤
          ∫ _ in -Real.pi..Real.pi, (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * Real.pi :=
        intervalIntegral.integral_mono_on hpi_le
          ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const
          fun θ hθ ↦ by
            have hexp1 : Real.exp (-α * τ₁ * (1 - Real.cos θ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by
                have := mul_nonneg (mul_nonneg hα.le hτ₁) (sub_nonneg.mpr (Real.cos_le_one θ))
                linarith)
            exact (hpointwise θ).trans (mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_right (abs_nonneg θ) hexp1).trans (abs_le.mpr hθ)) haτ_rpow_nn)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hdom
      exact hdom.trans_eq (by ring)
    calc (2 * Real.pi)⁻¹ * |∫ θ in -Real.pi..Real.pi,
          (Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
            Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)))|
      _ ≤ (2 * Real.pi)⁻¹ * ((α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (2 * Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left (hint_abs.trans hint_le) (by positivity)
      _ = Real.pi * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) := by field_simp [Real.pi_ne_zero]
      _ ≤ 8 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ := by
        rw [show 8 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ =
          4 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right Real.pi_le_four haτ_rpow_nn
      _ ≤ 8 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 + α * τ₁)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ h1aτ₁_pos (by linarith)) (by positivity)
  · let b : ℝ := 2 * α * τ₁ / Real.pi ^ 2
    have hb_pos : 0 < b := div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
    have hint_dom : (∫ θ in -Real.pi..Real.pi,
          |Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
            Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ))|) ≤
        (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * ∫ θ in -Real.pi..Real.pi, |θ| * Real.exp (-b * θ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hpi_le
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun θ hθ ↦
          (hpointwise θ).trans <| mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (exp_fourier_le_gaussian (by positivity) hθ) (abs_nonneg θ))
            haτ_rpow_nn
    have h1b : (2 * Real.pi)⁻¹ * (1 / b) = (Real.pi / 4) * (α * τ₁)⁻¹ := by
      dsimp only [b]; field_simp; ring
    calc (2 * Real.pi)⁻¹ * |∫ θ in -Real.pi..Real.pi,
          (Real.exp (-α * τ₂ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)) -
            Real.exp (-α * τ₁ * (1 - Real.cos θ)) * Real.cos (θ * (x : ℝ)))|
      _ ≤ (2 * Real.pi)⁻¹ * ((α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 / b)) :=
        mul_le_mul_of_nonneg_left (hint_abs.trans <| hint_dom.trans <|
          mul_le_mul_of_nonneg_left (intervalIntegral_abs_mul_exp_neg_mul_sq_le hb_pos) haτ_rpow_nn)
          (by positivity)
      _ = (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * ((Real.pi / 4) * (α * τ₁)⁻¹) := by rw [← h1b]; ring
      _ ≤ (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * ((Real.pi / 4) * (2 * (1 + α * τ₁)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_le_two_mul_one_add_inv hlarge)
          (by positivity)) haτ_rpow_nn
      _ ≤ 8 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 + α * τ₁)⁻¹ := by
        rw [show (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * ((Real.pi / 4) * (2 * (1 + α * τ₁)⁻¹)) =
          (Real.pi / 2) * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 + α * τ₁)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) haτ_rpow_nn) (by positivity)

/-- Dimensionless temporal-Hölder estimate for `discreteHeatKernel`: for $u \in [0, 1]$,
$\alpha > 0$, $0 \le \tau_1 \le \tau_2$, and $x \in \mathbb{Z}$,
$|p_{\tau_2}(x) - p_{\tau_1}(x)| \le 8 (\alpha (\tau_2 - \tau_1))^{u / 2}
(1 + \alpha \tau_1)^{-(1 + u) / 2}$. -/
theorem abs_discreteHeatKernel_sub_time_dimensionless_le {α τ₁ τ₂ u : ℝ} (hα : 0 < α)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₁ ≤ τ₂) (hu : u ∈ Icc (0 : ℝ) 1) (x : ℤ) :
    |discreteHeatKernel α τ₂ x - discreteHeatKernel α τ₁ x| ≤
      8 * (α * (τ₂ - τ₁)) ^ (u / 2) * (1 + α * τ₁) ^ (-(1 + u) / 2) := by
  have h1aτ₁_nn : 0 ≤ 1 + α * τ₁ := by positivity
  have h1aτ₁_pos : 0 < 1 + α * τ₁ := by positivity
  have hτ_sub_nn : 0 ≤ α * (τ₂ - τ₁) := mul_nonneg hα.le (sub_nonneg.mpr hτ₂)
  have hu0 : |discreteHeatKernel α τ₂ x - discreteHeatKernel α τ₁ x| ≤
      8 * (1 + α * τ₁) ^ (-(1 / 2 : ℝ)) := by
    have h1 := discreteHeatKernel_le_nash hα hτ₁ x
    have h2 := (discreteHeatKernel_le_nash hα (hτ₁.trans hτ₂) x).trans <|
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos h1aτ₁_pos (by nlinarith) (by norm_num)) zero_le_two
    have hpos_rpow : 0 ≤ (1 + α * τ₁) ^ (-(1 / 2 : ℝ)) := by positivity
    exact abs_le.mpr
      ⟨by linarith [discreteHeatKernel_nonneg α τ₂ x],
       by linarith [discreteHeatKernel_nonneg α τ₁ x]⟩
  have hu1 : |discreteHeatKernel α τ₂ x - discreteHeatKernel α τ₁ x| ≤
      8 * (α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ) * (1 + α * τ₁) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact abs_discreteHeatKernel_sub_time_half hα hτ₁ hτ₂ x
  refine (rpow_interp_le (abs_nonneg _) (by positivity) (by positivity) hu hu0 hu1).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity)]
  calc (8 : ℝ) ^ (1 - u) * ((1 + α * τ₁) ^ (-(1 / 2 : ℝ))) ^ (1 - u) *
        ((8 : ℝ) ^ u * ((α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ)) ^ u * ((1 + α * τ₁) ^ (-1 : ℝ)) ^ u)
    _ = ((8 : ℝ) ^ (1 - u) * (8 : ℝ) ^ u) * ((α * (τ₂ - τ₁)) ^ (1 / 2 : ℝ)) ^ u *
          (((1 + α * τ₁) ^ (-(1 / 2 : ℝ))) ^ (1 - u) * ((1 + α * τ₁) ^ (-1 : ℝ)) ^ u) := by ring
    _ = 8 * (α * (τ₂ - τ₁)) ^ (u / 2) * (1 + α * τ₁) ^ (-(1 + u) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 8), sub_add_cancel, Real.rpow_one,
        ← Real.rpow_mul hτ_sub_nn, ← Real.rpow_mul h1aτ₁_nn, ← Real.rpow_mul h1aτ₁_nn,
        ← Real.rpow_add h1aτ₁_pos]
      rw [show (1 / 2 : ℝ) * u = u / 2 by ring,
        show -(1 / 2 : ℝ) * (1 - u) + -1 * u = -(1 + u) / 2 by ring]

/-- Unweighted temporal-Hölder estimate for `discreteHeatKernel`: for $u \in [0, 1]$, $\alpha > 0$,
$0 \le \tau_1 \le \tau_2$, and $x \in \mathbb{Z}$,
$|p_{\tau_2}(x) - p_{\tau_1}(x)| \le (8 \alpha^{u / 2})\,(\tau_2 - \tau_1)^{u / 2}\,
(1 + \alpha \tau_1)^{-(1 + u) / 2}$. -/
theorem abs_discreteHeatKernel_sub_time_le {α τ₁ τ₂ u : ℝ} (hα : 0 < α) (hτ₁ : 0 ≤ τ₁)
    (hτ₂ : τ₁ ≤ τ₂) (hu : u ∈ Icc (0 : ℝ) 1) (x : ℤ) :
    |discreteHeatKernel α τ₂ x - discreteHeatKernel α τ₁ x| ≤
      (8 * α ^ (u / 2)) * (τ₂ - τ₁) ^ (u / 2) * (1 + α * τ₁) ^ (-(1 + u) / 2) := by
  refine (abs_discreteHeatKernel_sub_time_dimensionless_le hα hτ₁ hτ₂ hu x).trans_eq ?_
  rw [Real.mul_rpow hα.le (sub_nonneg.mpr hτ₂)]; ring

/-! ### 3. Exponentially Weighted `ℓ¹(ℤ)` and `ℓ²(ℤ)` Interpolation Bounds -/

private lemma summable_and_tsum_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Summable (fun z : ℤ ↦ Real.exp (-c * |(z : ℝ)|)) ∧
      (∑' z : ℤ, Real.exp (-c * |(z : ℝ)|)) = (1 + Real.exp (-c)) / (1 - Real.exp (-c)) := by
  let r : ℝ := Real.exp (-c)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  let g : ℤ → ℝ := Int.rec (fun n ↦ r ^ n) (fun n ↦ r * r ^ n)
  have hfg : (fun z : ℤ ↦ Real.exp (-c * |(z : ℝ)|)) = g := by
    ext (n | n)
    · change Real.exp (-c * |((n : ℤ) : ℝ)|) = r ^ n
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
    · change Real.exp (-c * |((Int.negSucc n) : ℝ)|) = r * r ^ n
      have hcast : ((Int.negSucc n) : ℝ) = -((n : ℝ) + 1) := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hcast, abs_neg, abs_of_nonneg (by positivity)]
      dsimp only [r]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [hfg]
  refine ⟨Summable.int_rec hgeom (hgeom.mul_left r), ?_⟩
  rw [tsum_int_rec hgeom (hgeom.mul_left r), tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hne : 1 - Real.exp (-c) ≠ 0 := sub_ne_zero.mpr hr1.ne'
  dsimp only [r]; field_simp [hne]

private lemma tsum_exp_neg_abs_le_four :
    Summable (fun z : ℤ ↦ Real.exp (-|(z : ℝ)|)) ∧
      (∑' z : ℤ, Real.exp (-|(z : ℝ)|)) ≤ 4 := by
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_exp_neg_mul_abs zero_lt_one
  simp only [neg_one_mul] at hsum htsum
  refine ⟨hsum, htsum.le.trans ?_⟩
  have hexp_inv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [div_le_iff₀ (by linarith)]; linarith

private lemma tsum_exp_neg_two_mul_abs_le_two :
    Summable (fun z : ℤ ↦ Real.exp (-2 * |(z : ℝ)|)) ∧
      (∑' z : ℤ, Real.exp (-2 * |(z : ℝ)|)) ≤ 2 := by
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_exp_neg_mul_abs zero_lt_two
  refine ⟨hsum, htsum.le.trans ?_⟩
  have hexp_inv : Real.exp (-2) ≤ (3 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
  rw [div_le_iff₀ (by linarith)]; linarith

private lemma weighted_l1_l2_of_unweighted_and_exp_moment {f : ℤ → ℝ} {M E Λ δ : ℝ}
    (hf_nn : ∀ z : ℤ, 0 ≤ f z) (hM_nn : 0 ≤ M) (hE_nn : 0 ≤ E)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hf_le : ∀ z : ℤ, f z ≤ M)
    (hsum_exp : Summable fun z : ℤ ↦ f z * Real.exp (((Λ + 1) / δ) * |(z : ℝ)|))
    (htsum_exp : (∑' z : ℤ, f z * Real.exp (((Λ + 1) / δ) * |(z : ℝ)|)) ≤ E) :
    Summable (fun z : ℤ ↦ f z * Real.exp (Λ * |(z : ℝ)|)) ∧
      (∑' z : ℤ, f z * Real.exp (Λ * |(z : ℝ)|)) ≤ 4 * M ^ (1 - δ) * E ^ δ ∧
      Summable (fun z : ℤ ↦ (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|)) ∧
      (∑' z : ℤ, (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|)) ≤
        2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) := by
  have hpt (z : ℤ) : f z * Real.exp (Λ * |(z : ℝ)|) ≤
      M ^ (1 - δ) * E ^ δ * Real.exp (-|(z : ℝ)|) := by
    let β : ℝ := (Λ + 1) / δ
    have hterm_le : f z * Real.exp (β * |(z : ℝ)|) ≤ E :=
      (hsum_exp.le_tsum z fun w _ ↦ mul_nonneg (hf_nn w) (Real.exp_pos _).le).trans htsum_exp
    have hf_exp : f z ≤ E * Real.exp (-β * |(z : ℝ)|) :=
      (show f z = (f z * Real.exp (β * |(z : ℝ)|)) * Real.exp (-β * |(z : ℝ)|) by
        rw [mul_assoc, ← Real.exp_add, show β * |(z : ℝ)| + -β * |(z : ℝ)| = 0 by ring,
          Real.exp_zero, mul_one]).le.trans
        (mul_le_mul_of_nonneg_right hterm_le (Real.exp_pos _).le)
    have hinterp := rpow_interp_le (hf_nn z) hM_nn (mul_nonneg hE_nn (Real.exp_pos _).le)
      ⟨hδ.1.le, hδ.2⟩ (hf_le z) hf_exp
    have hexp_rpow : (E * Real.exp (-β * |(z : ℝ)|)) ^ δ =
        E ^ δ * Real.exp (-(Λ + 1) * |(z : ℝ)|) := by
      rw [Real.mul_rpow hE_nn (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; dsimp only [β]; field_simp [hδ.1.ne']
    calc f z * Real.exp (Λ * |(z : ℝ)|)
      _ ≤ (M ^ (1 - δ) * (E * Real.exp (-β * |(z : ℝ)|)) ^ δ) * Real.exp (Λ * |(z : ℝ)|) :=
        mul_le_mul_of_nonneg_right hinterp (Real.exp_pos _).le
      _ = M ^ (1 - δ) * E ^ δ * Real.exp (-|(z : ℝ)|) := by
        rw [hexp_rpow, show M ^ (1 - δ) * (E ^ δ * Real.exp (-(Λ + 1) * |(z : ℝ)|)) *
          Real.exp (Λ * |(z : ℝ)|) = M ^ (1 - δ) * E ^ δ *
            (Real.exp (-(Λ + 1) * |(z : ℝ)|) * Real.exp (Λ * |(z : ℝ)|)) by ring, ← Real.exp_add]
        congr 2; ring
  obtain ⟨hsum1, hle4⟩ := tsum_exp_neg_abs_le_four
  obtain ⟨hsum2, hle2⟩ := tsum_exp_neg_two_mul_abs_le_two
  have hME_nn : 0 ≤ M ^ (1 - δ) * E ^ δ :=
    mul_nonneg (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg hE_nn _)
  have hl1_sum : Summable fun z : ℤ ↦ f z * Real.exp (Λ * |(z : ℝ)|) :=
    Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (hf_nn z) (Real.exp_pos _).le) hpt
      (hsum1.mul_left _)
  have hl1_bound : (∑' z : ℤ, f z * Real.exp (Λ * |(z : ℝ)|)) ≤ 4 * M ^ (1 - δ) * E ^ δ := by
    calc (∑' z : ℤ, f z * Real.exp (Λ * |(z : ℝ)|))
      _ ≤ M ^ (1 - δ) * E ^ δ * ∑' z : ℤ, Real.exp (-|(z : ℝ)|) :=
        (hl1_sum.tsum_le_tsum hpt (hsum1.mul_left _)).trans_eq tsum_mul_left
      _ ≤ 4 * M ^ (1 - δ) * E ^ δ :=
        (mul_le_mul_of_nonneg_left hle4 hME_nn).trans_eq (by ring)
  have hpt2 (z : ℤ) : (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) ≤
      (M ^ (2 * (1 - δ)) * E ^ (2 * δ)) * Real.exp (-2 * |(z : ℝ)|) := by
    have hsq_eq : (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) =
        (f z * Real.exp (Λ * |(z : ℝ)|)) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    have hrhs_eq : (M ^ (1 - δ) * E ^ δ * Real.exp (-|(z : ℝ)|)) ^ 2 =
        (M ^ (2 * (1 - δ)) * E ^ (2 * δ)) * Real.exp (-2 * |(z : ℝ)|) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hM_nn, ← Real.rpow_mul hE_nn, ← Real.exp_natCast_mul]
      push_cast
      rw [show (1 - δ) * 2 = 2 * (1 - δ) by ring, show δ * 2 = 2 * δ by ring,
        show 2 * -|(z : ℝ)| = -2 * |(z : ℝ)| by ring]
    rw [hsq_eq, ← hrhs_eq]
    exact pow_le_pow_left₀ (mul_nonneg (hf_nn z) (Real.exp_pos _).le) (hpt z) 2
  have hME2_nn : 0 ≤ M ^ (2 * (1 - δ)) * E ^ (2 * δ) :=
    mul_nonneg (Real.rpow_nonneg hM_nn _) (Real.rpow_nonneg hE_nn _)
  have hl2_sum : Summable fun z : ℤ ↦ (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) :=
    Summable.of_nonneg_of_le (fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hpt2
      (hsum2.mul_left _)
  have hl2_bound : (∑' z : ℤ, (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|)) ≤
      2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) := by
    calc (∑' z : ℤ, (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|))
      _ ≤ (M ^ (2 * (1 - δ)) * E ^ (2 * δ)) * ∑' z : ℤ, Real.exp (-2 * |(z : ℝ)|) :=
        (hl2_sum.tsum_le_tsum hpt2 (hsum2.mul_left _)).trans_eq tsum_mul_left
      _ ≤ 2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) :=
        (mul_le_mul_of_nonneg_left hle2 hME2_nn).trans_eq (by ring)
  exact ⟨hl1_sum, hl1_bound, hl2_sum, hl2_bound⟩

private lemma summable_and_tsum_discreteHeatKernel_sub_mul_exp_abs_le {α τ β : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (fun z : ℤ ↦ discreteHeatKernel α τ (x - z) * Real.exp (β * |(z : ℝ)|)) ∧
      (∑' z : ℤ, discreteHeatKernel α τ (x - z) * Real.exp (β * |(z : ℝ)|)) ≤
        2 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ) := by
  let e : ℤ ≃ ℤ := Equiv.subLeft x
  have hdom : Summable fun w : ℤ ↦
      Real.exp (β * |(x : ℝ)|) * (discreteHeatKernel α τ w * Real.exp (β * |(w : ℝ)|)) :=
    (summable_discreteHeatKernel_mul_exp_abs α τ β).mul_left _
  have hcomp_le (w : ℤ) :
      discreteHeatKernel α τ (x - e w) * Real.exp (β * |(e w : ℝ)|) ≤
        Real.exp (β * |(x : ℝ)|) * (discreteHeatKernel α τ w * Real.exp (β * |(w : ℝ)|)) := by
    have hew : x - e w = w := sub_sub_cancel x w
    have htri : |(e w : ℝ)| ≤ |(x : ℝ)| + |(w : ℝ)| := by
      dsimp only [e]; rw [Equiv.subLeft_apply, Int.cast_sub]; exact abs_sub (x : ℝ) (w : ℝ)
    rw [hew, mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (discreteHeatKernel_nonneg α τ w)
  have hsum_e : Summable fun w : ℤ ↦
      discreteHeatKernel α τ (x - e w) * Real.exp (β * |(e w : ℝ)|) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (discreteHeatKernel_nonneg α τ _) (Real.exp_pos _).le) hcomp_le hdom
  refine ⟨e.summable_iff.mp hsum_e, ?_⟩
  rw [← e.tsum_eq (fun z : ℤ ↦ discreteHeatKernel α τ (x - z) * Real.exp (β * |(z : ℝ)|))]
  calc (∑' w : ℤ, discreteHeatKernel α τ (x - e w) * Real.exp (β * |(e w : ℝ)|))
    _ ≤ Real.exp (β * |(x : ℝ)|) *
          ∑' w : ℤ, discreteHeatKernel α τ w * Real.exp (β * |(w : ℝ)|) :=
      (hsum_e.tsum_le_tsum hcomp_le hdom).trans_eq tsum_mul_left
    _ ≤ 2 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ) :=
      (mul_le_mul_of_nonneg_left (tsum_discreteHeatKernel_mul_exp_abs_le hα hτ β)
        (Real.exp_pos _).le).trans_eq (by ring)

/-- Exponentially weighted $\ell^1(\mathbb{Z})$ and $\ell^2(\mathbb{Z})$ Nash decay bounds obtained
by interpolating $(1 - \delta)$ of the unweighted Fourier Nash bound with $\delta$ of the
exponential spatial moment bound ($\alpha > 0, \tau \ge 0, \Lambda \in \mathbb{R},
\delta \in (0, 1]$). -/
theorem tsum_discreteHeatKernel_weighted_l1_l2_le {α τ δ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (Λ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Summable (fun x : ℤ ↦ (discreteHeatKernel α τ x) ^ 2 * Real.exp (2 * Λ * |(x : ℝ)|)) ∧
      (∑' x : ℤ, discreteHeatKernel α τ x * Real.exp (Λ * |(x : ℝ)|)) ≤
        8 * (1 + α * τ) ^ (-(1 - δ) / 2) *
          Real.exp (δ * α * (Real.cosh ((Λ + 1) / δ) - 1) * τ) ∧
      (∑' x : ℤ, (discreteHeatKernel α τ x) ^ 2 * Real.exp (2 * Λ * |(x : ℝ)|)) ≤
        8 * (1 + α * τ) ^ (-(1 - δ)) *
          Real.exp (2 * δ * α * (Real.cosh ((Λ + 1) / δ) - 1) * τ) := by
  let β : ℝ := (Λ + 1) / δ
  let M : ℝ := 2 * (1 + α * τ) ^ (-(1 / 2 : ℝ))
  let E : ℝ := 2 * Real.exp (α * (Real.cosh β - 1) * τ)
  have h1aτ_nn : 0 ≤ 1 + α * τ := by positivity
  obtain ⟨_, hl1, hl2_sum, hl2⟩ := weighted_l1_l2_of_unweighted_and_exp_moment
    (discreteHeatKernel_nonneg α τ) (by positivity : 0 ≤ M) (by positivity : 0 ≤ E) hδ
    (discreteHeatKernel_le_nash hα hτ) (summable_discreteHeatKernel_mul_exp_abs α τ β)
    (tsum_discreteHeatKernel_mul_exp_abs_le hα hτ β)
  have h2_1 : (2 : ℝ) ^ (1 - δ) * (2 : ℝ) ^ δ = 2 := by
    rw [← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
  have h2_2 : (2 : ℝ) ^ (2 * (1 - δ)) * (2 : ℝ) ^ (2 * δ) = 4 := by
    rw [← Real.rpow_add zero_lt_two, show 2 * (1 - δ) + 2 * δ = (2 : ℝ) by ring, Real.rpow_two]
    norm_num
  have hME1 : 4 * M ^ (1 - δ) * E ^ δ =
      8 * (1 + α * τ) ^ (-(1 - δ) / 2) * Real.exp (δ * α * (Real.cosh β - 1) * τ) := by
    dsimp only [M, E]
    rw [Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow zero_le_two (Real.exp_pos _).le,
      ← Real.rpow_mul h1aτ_nn, ← Real.exp_mul,
      show -(1 / 2 : ℝ) * (1 - δ) = -(1 - δ) / 2 by ring,
      show α * (Real.cosh β - 1) * τ * δ = δ * α * (Real.cosh β - 1) * τ by ring]
    linear_combination 4 * (1 + α * τ) ^ (-(1 - δ) / 2) *
      Real.exp (δ * α * (Real.cosh β - 1) * τ) * h2_1
  have hME2 : 2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) =
      8 * (1 + α * τ) ^ (-(1 - δ)) * Real.exp (2 * δ * α * (Real.cosh β - 1) * τ) := by
    dsimp only [M, E]
    rw [Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow zero_le_two (Real.exp_pos _).le,
      ← Real.rpow_mul h1aτ_nn, ← Real.exp_mul,
      show -(1 / 2 : ℝ) * (2 * (1 - δ)) = -(1 - δ) by ring,
      show α * (Real.cosh β - 1) * τ * (2 * δ) = 2 * δ * α * (Real.cosh β - 1) * τ by ring]
    linear_combination 2 * (1 + α * τ) ^ (-(1 - δ)) *
      Real.exp (2 * δ * α * (Real.cosh β - 1) * τ) * h2_2
  exact ⟨hl2_sum, hl1.trans_eq hME1, hl2.trans_eq hME2⟩

/-- Exponentially weighted $\ell^1(\mathbb{Z})$ and $\ell^2(\mathbb{Z})$ spatial-Hölder difference
bounds for $z \mapsto |p_\tau(x - z) - p_\tau(y - z)|$ ($\alpha > 0, \tau \ge 0, u \in [0, 1],
\Lambda \ge 0, \delta \in (0, 1]$). -/
theorem tsum_abs_discreteHeatKernel_sub_space_weighted_l1_l2_le {α τ u Λ δ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) (hu : u ∈ Icc (0 : ℝ) 1) (hΛ : 0 ≤ Λ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x y : ℤ) :
    let β := (Λ + 1) / δ
    let E := 2 * (Real.exp (β * |(x : ℝ)|) + Real.exp (β * |(y : ℝ)|)) *
      Real.exp (α * (Real.cosh β - 1) * τ)
    Summable (fun z : ℤ ↦ |discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)| *
        Real.exp (Λ * |(z : ℝ)|)) ∧
      (∑' z : ℤ, |discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)| *
          Real.exp (Λ * |(z : ℝ)|)) ≤
        16 * |(x : ℝ) - (y : ℝ)| ^ ((1 - δ) * u) *
          (1 + α * τ) ^ (-(1 - δ) * (1 + u) / 2) * E ^ δ ∧
      Summable (fun z : ℤ ↦
        (discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)) ^ 2 *
          Real.exp (2 * Λ * |(z : ℝ)|)) ∧
      (∑' z : ℤ, (discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)) ^ 2 *
          Real.exp (2 * Λ * |(z : ℝ)|)) ≤
        32 * |(x : ℝ) - (y : ℝ)| ^ (2 * (1 - δ) * u) *
          (1 + α * τ) ^ (-(1 - δ) * (1 + u)) * E ^ (2 * δ) := by
  intro β E
  have hβ_nn : 0 ≤ β := div_nonneg (by linarith) hδ.1.le
  let f : ℤ → ℝ := fun z ↦ |discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)|
  let M : ℝ := 4 * |(x : ℝ) - (y : ℝ)| ^ u * (1 + α * τ) ^ (-(1 + u) / 2)
  have h1aτ_nn : 0 ≤ 1 + α * τ := by positivity
  have hxy_rpow_nn : 0 ≤ |(x : ℝ) - (y : ℝ)| ^ u := Real.rpow_nonneg (abs_nonneg _) _
  have hf_le (z : ℤ) : f z ≤ M := by
    have h := abs_discreteHeatKernel_sub_space_le hα hτ hu (x - z) (y - z)
    rwa [show ((x - z : ℤ) : ℝ) - ((y - z : ℤ) : ℝ) = (x : ℝ) - (y : ℝ) by push_cast; ring] at h
  obtain ⟨hsum_x, htsum_x⟩ :=
    summable_and_tsum_discreteHeatKernel_sub_mul_exp_abs_le hα hτ hβ_nn x
  obtain ⟨hsum_y, htsum_y⟩ :=
    summable_and_tsum_discreteHeatKernel_sub_mul_exp_abs_le hα hτ hβ_nn y
  have hdom_le (z : ℤ) : f z * Real.exp (β * |(z : ℝ)|) ≤
      discreteHeatKernel α τ (x - z) * Real.exp (β * |(z : ℝ)|) +
        discreteHeatKernel α τ (y - z) * Real.exp (β * |(z : ℝ)|) := by
    have htri : f z ≤ discreteHeatKernel α τ (x - z) + discreteHeatKernel α τ (y - z) :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (discreteHeatKernel_nonneg α τ _),
          abs_of_nonneg (discreteHeatKernel_nonneg α τ _)])
    linarith [mul_le_mul_of_nonneg_right htri (Real.exp_pos (β * |(z : ℝ)|)).le]
  have hsum_f_exp : Summable fun z : ℤ ↦ f z * Real.exp (β * |(z : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hdom_le
      (hsum_x.add hsum_y)
  have htsum_f_exp : (∑' z : ℤ, f z * Real.exp (β * |(z : ℝ)|)) ≤ E :=
    ((hsum_f_exp.tsum_le_tsum hdom_le (hsum_x.add hsum_y)).trans_eq (hsum_x.tsum_add hsum_y)).trans
      ((add_le_add htsum_x htsum_y).trans_eq (by dsimp only [E]; ring))
  obtain ⟨hl1_sum, hl1, hl2_sum, hl2⟩ := weighted_l1_l2_of_unweighted_and_exp_moment
    (fun _ ↦ abs_nonneg _) (by positivity : 0 ≤ M) (by positivity : 0 ≤ E) hδ hf_le
    hsum_f_exp htsum_f_exp
  have h4_le : 4 * (4 : ℝ) ^ (1 - δ) ≤ 16 := by
    have hle := Real.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num)
      (by linarith [hδ.1] : 1 - δ ≤ 1)
    rw [Real.rpow_one] at hle; linarith
  have h2_le : 2 * (4 : ℝ) ^ (2 * (1 - δ)) ≤ 32 := by
    have hle := Real.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num)
      (by linarith [hδ.1] : 2 * (1 - δ) ≤ 2)
    rw [Real.rpow_two] at hle; norm_num at hle ⊢; linarith
  have hl1_rhs : 4 * M ^ (1 - δ) * E ^ δ ≤
      16 * |(x : ℝ) - (y : ℝ)| ^ ((1 - δ) * u) *
        (1 + α * τ) ^ (-(1 - δ) * (1 + u) / 2) * E ^ δ := by
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hxy_rpow_nn,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul h1aτ_nn,
      show u * (1 - δ) = (1 - δ) * u by ring,
      show -(1 + u) / 2 * (1 - δ) = -(1 - δ) * (1 + u) / 2 by ring]
    exact (show 4 * ((4 : ℝ) ^ (1 - δ) * |(x : ℝ) - (y : ℝ)| ^ ((1 - δ) * u) *
          (1 + α * τ) ^ (-(1 - δ) * (1 + u) / 2)) * E ^ δ =
        (4 * (4 : ℝ) ^ (1 - δ)) * (|(x : ℝ) - (y : ℝ)| ^ ((1 - δ) * u) *
          (1 + α * τ) ^ (-(1 - δ) * (1 + u) / 2) * E ^ δ) by ring).le.trans <|
      (mul_le_mul_of_nonneg_right h4_le (by positivity)).trans_eq (by ring)
  have hl2_rhs : 2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) ≤
      32 * |(x : ℝ) - (y : ℝ)| ^ (2 * (1 - δ) * u) *
        (1 + α * τ) ^ (-(1 - δ) * (1 + u)) * E ^ (2 * δ) := by
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hxy_rpow_nn,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul h1aτ_nn,
      show u * (2 * (1 - δ)) = 2 * (1 - δ) * u by ring,
      show -(1 + u) / 2 * (2 * (1 - δ)) = -(1 - δ) * (1 + u) by ring]
    exact (show 2 * ((4 : ℝ) ^ (2 * (1 - δ)) * |(x : ℝ) - (y : ℝ)| ^ (2 * (1 - δ) * u) *
          (1 + α * τ) ^ (-(1 - δ) * (1 + u))) * E ^ (2 * δ) =
        (2 * (4 : ℝ) ^ (2 * (1 - δ))) * (|(x : ℝ) - (y : ℝ)| ^ (2 * (1 - δ) * u) *
          (1 + α * τ) ^ (-(1 - δ) * (1 + u)) * E ^ (2 * δ)) by ring).le.trans <|
      (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans_eq (by ring)
  have hl2_sum' : Summable fun z : ℤ ↦
      (discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)) ^ 2 *
        Real.exp (2 * Λ * |(z : ℝ)|) :=
    hl2_sum.congr fun z ↦ by
      change (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) = _; dsimp only [f]; rw [sq_abs]
  have hl2_eq : (∑' z : ℤ, (discreteHeatKernel α τ (x - z) - discreteHeatKernel α τ (y - z)) ^ 2 *
        Real.exp (2 * Λ * |(z : ℝ)|)) = ∑' z : ℤ, (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) :=
    tsum_congr fun z ↦ by dsimp only [f]; rw [sq_abs]
  exact ⟨hl1_sum, hl1.trans hl1_rhs, hl2_sum', hl2_eq.le.trans (hl2.trans hl2_rhs)⟩

/-- Exponentially weighted $\ell^1(\mathbb{Z})$ and $\ell^2(\mathbb{Z})$ temporal-Hölder difference
bounds for $z \mapsto |p_{\tau_2}(x - z) - p_{\tau_1}(x - z)|$ ($\alpha > 0,
0 \le \tau_1 \le \tau_2, u \in [0, 1], \Lambda \ge 0, \delta \in (0, 1]$). -/
theorem tsum_abs_discreteHeatKernel_sub_time_weighted_l1_l2_le {α τ₁ τ₂ u Λ δ : ℝ}
    (hα : 0 < α) (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₁ ≤ τ₂) (hu : u ∈ Icc (0 : ℝ) 1)
    (hΛ : 0 ≤ Λ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x : ℤ) :
    let β := (Λ + 1) / δ
    let E := 4 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ₂)
    Summable (fun z : ℤ ↦ |discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)| *
        Real.exp (Λ * |(z : ℝ)|)) ∧
      (∑' z : ℤ, |discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)| *
          Real.exp (Λ * |(z : ℝ)|)) ≤
        32 * (α * (τ₂ - τ₁)) ^ ((1 - δ) * u / 2) *
          (1 + α * τ₁) ^ (-(1 - δ) * (1 + u) / 2) * E ^ δ ∧
      Summable (fun z : ℤ ↦
        (discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)) ^ 2 *
          Real.exp (2 * Λ * |(z : ℝ)|)) ∧
      (∑' z : ℤ, (discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)) ^ 2 *
          Real.exp (2 * Λ * |(z : ℝ)|)) ≤
        128 * (α * (τ₂ - τ₁)) ^ ((1 - δ) * u) *
          (1 + α * τ₁) ^ (-(1 - δ) * (1 + u)) * E ^ (2 * δ) := by
  intro β E
  have hβ_nn : 0 ≤ β := div_nonneg (by linarith) hδ.1.le
  let f : ℤ → ℝ := fun z ↦ |discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)|
  let M : ℝ := 8 * (α * (τ₂ - τ₁)) ^ (u / 2) * (1 + α * τ₁) ^ (-(1 + u) / 2)
  have h1aτ₁_nn : 0 ≤ 1 + α * τ₁ := by positivity
  have haτ_sub_nn : 0 ≤ α * (τ₂ - τ₁) := mul_nonneg hα.le (sub_nonneg.mpr hτ₂)
  obtain ⟨hsum_2, htsum_2⟩ :=
    summable_and_tsum_discreteHeatKernel_sub_mul_exp_abs_le hα (hτ₁.trans hτ₂) hβ_nn x
  obtain ⟨hsum_1, htsum_1⟩ :=
    summable_and_tsum_discreteHeatKernel_sub_mul_exp_abs_le hα hτ₁ hβ_nn x
  have hexp_mono : Real.exp (α * (Real.cosh β - 1) * τ₁) ≤
      Real.exp (α * (Real.cosh β - 1) * τ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ₂
      (mul_nonneg hα.le (sub_nonneg.mpr (Real.one_le_cosh β))))
  have hdom_le (z : ℤ) : f z * Real.exp (β * |(z : ℝ)|) ≤
      discreteHeatKernel α τ₂ (x - z) * Real.exp (β * |(z : ℝ)|) +
        discreteHeatKernel α τ₁ (x - z) * Real.exp (β * |(z : ℝ)|) := by
    have htri : f z ≤ discreteHeatKernel α τ₂ (x - z) + discreteHeatKernel α τ₁ (x - z) :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (discreteHeatKernel_nonneg α τ₂ _),
          abs_of_nonneg (discreteHeatKernel_nonneg α τ₁ _)])
    linarith [mul_le_mul_of_nonneg_right htri (Real.exp_pos (β * |(z : ℝ)|)).le]
  have hsum_f_exp : Summable fun z : ℤ ↦ f z * Real.exp (β * |(z : ℝ)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hdom_le
      (hsum_2.add hsum_1)
  have htsum_f_exp : (∑' z : ℤ, f z * Real.exp (β * |(z : ℝ)|)) ≤ E := by
    calc (∑' z : ℤ, f z * Real.exp (β * |(z : ℝ)|))
      _ ≤ (∑' z : ℤ, discreteHeatKernel α τ₂ (x - z) * Real.exp (β * |(z : ℝ)|)) +
            ∑' z : ℤ, discreteHeatKernel α τ₁ (x - z) * Real.exp (β * |(z : ℝ)|) :=
        (hsum_f_exp.tsum_le_tsum hdom_le (hsum_2.add hsum_1)).trans_eq (hsum_2.tsum_add hsum_1)
      _ ≤ 2 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ₂) +
            2 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ₁) :=
        add_le_add htsum_2 htsum_1
      _ ≤ 2 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ₂) +
            2 * Real.exp (β * |(x : ℝ)|) * Real.exp (α * (Real.cosh β - 1) * τ₂) := by gcongr
      _ = E := by dsimp only [E]; ring
  obtain ⟨hl1_sum, hl1, hl2_sum, hl2⟩ := weighted_l1_l2_of_unweighted_and_exp_moment
    (fun _ ↦ abs_nonneg _) (by positivity : 0 ≤ M) (by positivity : 0 ≤ E) hδ
    (fun z ↦ abs_discreteHeatKernel_sub_time_dimensionless_le hα hτ₁ hτ₂ hu (x - z))
    hsum_f_exp htsum_f_exp
  have h8_le1 : 4 * (8 : ℝ) ^ (1 - δ) ≤ 32 := by
    have hle := Real.rpow_le_rpow_of_exponent_le (x := 8) (by norm_num)
      (by linarith [hδ.1] : 1 - δ ≤ 1)
    rw [Real.rpow_one] at hle; linarith
  have h8_le2 : 2 * (8 : ℝ) ^ (2 * (1 - δ)) ≤ 128 := by
    have hle := Real.rpow_le_rpow_of_exponent_le (x := 8) (by norm_num)
      (by linarith [hδ.1] : 2 * (1 - δ) ≤ 2)
    rw [Real.rpow_two] at hle; norm_num at hle ⊢; linarith
  have hl1_rhs : 4 * M ^ (1 - δ) * E ^ δ ≤
      32 * (α * (τ₂ - τ₁)) ^ ((1 - δ) * u / 2) *
        (1 + α * τ₁) ^ (-(1 - δ) * (1 + u) / 2) * E ^ δ := by
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul haτ_sub_nn, ← Real.rpow_mul h1aτ₁_nn,
      show u / 2 * (1 - δ) = (1 - δ) * u / 2 by ring,
      show -(1 + u) / 2 * (1 - δ) = -(1 - δ) * (1 + u) / 2 by ring]
    exact (show 4 * ((8 : ℝ) ^ (1 - δ) * (α * (τ₂ - τ₁)) ^ ((1 - δ) * u / 2) *
          (1 + α * τ₁) ^ (-(1 - δ) * (1 + u) / 2)) * E ^ δ =
        (4 * (8 : ℝ) ^ (1 - δ)) * ((α * (τ₂ - τ₁)) ^ ((1 - δ) * u / 2) *
          (1 + α * τ₁) ^ (-(1 - δ) * (1 + u) / 2) * E ^ δ) by ring).le.trans <|
      (mul_le_mul_of_nonneg_right h8_le1 (by positivity)).trans_eq (by ring)
  have hl2_rhs : 2 * M ^ (2 * (1 - δ)) * E ^ (2 * δ) ≤
      128 * (α * (τ₂ - τ₁)) ^ ((1 - δ) * u) *
        (1 + α * τ₁) ^ (-(1 - δ) * (1 + u)) * E ^ (2 * δ) := by
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul haτ_sub_nn, ← Real.rpow_mul h1aτ₁_nn,
      show u / 2 * (2 * (1 - δ)) = (1 - δ) * u by ring,
      show -(1 + u) / 2 * (2 * (1 - δ)) = -(1 - δ) * (1 + u) by ring]
    exact (show 2 * ((8 : ℝ) ^ (2 * (1 - δ)) * (α * (τ₂ - τ₁)) ^ ((1 - δ) * u) *
          (1 + α * τ₁) ^ (-(1 - δ) * (1 + u))) * E ^ (2 * δ) =
        (2 * (8 : ℝ) ^ (2 * (1 - δ))) * ((α * (τ₂ - τ₁)) ^ ((1 - δ) * u) *
          (1 + α * τ₁) ^ (-(1 - δ) * (1 + u)) * E ^ (2 * δ)) by ring).le.trans <|
      (mul_le_mul_of_nonneg_right h8_le2 (by positivity)).trans_eq (by ring)
  have hl2_sum' : Summable fun z : ℤ ↦
      (discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)) ^ 2 *
        Real.exp (2 * Λ * |(z : ℝ)|) :=
    hl2_sum.congr fun z ↦ by
      change (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) = _; dsimp only [f]; rw [sq_abs]
  have hl2_eq : (∑' z : ℤ,
        (discreteHeatKernel α τ₂ (x - z) - discreteHeatKernel α τ₁ (x - z)) ^ 2 *
          Real.exp (2 * Λ * |(z : ℝ)|)) = ∑' z : ℤ, (f z) ^ 2 * Real.exp (2 * Λ * |(z : ℝ)|) :=
    tsum_congr fun z ↦ by dsimp only [f]; rw [sq_abs]
  exact ⟨hl1_sum, hl1.trans hl1_rhs, hl2_sum', hl2_eq.le.trans (hl2.trans hl2_rhs)⟩

/-! ### 4. Continuum Whole-Line Heat Kernel and Uniform Local Central Limit Theorem -/

/-- Exact evaluation of `TauCeti.heatKernel (α * t / 2) x` on $\mathbb{R}$ as
$(2 \pi \alpha t)^{-1/2} \exp(-x^2 / (2 \alpha t))$. -/
theorem tauCeti_heatKernel_half_mul_eq (α t x : ℝ) :
    TauCeti.heatKernel (α * t / 2) x =
      (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * t)) := by
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  congr 1
  · congr 1 <;> ring
  · congr 1; ring

/-- Real Fourier inversion identity for `TauCeti.heatKernel (α * t / 2) Δ` ($\alpha > 0, t > 0$):
$(2\pi)^{-1} \int_{\mathbb{R}} \exp(-(\alpha t / 2)\,\xi^2)\,\cos(\xi \Delta)\,\mathrm{d}\xi =
\mathrm{TauCeti.heatKernel}\,(\alpha t / 2)\,\Delta$. -/
theorem fourier_integral_eq_tauCeti_heatKernel {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (Δ : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ ξ : ℝ, Real.exp (-(α * t / 2) * ξ ^ 2) * Real.cos (ξ * Δ)) =
      TauCeti.heatKernel (α * t / 2) Δ := by
  let c : ℝ := α * t / 2
  have hc_pos : 0 < c := by positivity
  have hc_re : 0 < ((c : ℂ)).re := by simpa using hc_pos
  have hf_int : Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (Δ : ℂ) * (ξ : ℂ)) * Complex.exp (-(c : ℂ) * (ξ : ℂ) ^ 2)) :=
    (integrable_cexp_quadratic hc_re (Complex.I * (Δ : ℂ)) 0).congr (.of_forall fun ξ ↦ by
      dsimp only; rw [add_zero, add_comm, Complex.exp_add])
  have hre_pointwise (ξ : ℝ) :
      (Complex.exp (Complex.I * (Δ : ℂ) * (ξ : ℂ)) * Complex.exp (-(c : ℂ) * (ξ : ℂ) ^ 2)).re =
        Real.exp (-c * ξ ^ 2) * Real.cos (ξ * Δ) := by
    have he1 : Complex.I * (Δ : ℂ) * (ξ : ℂ) = ((ξ * Δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have he2 : -(c : ℂ) * (ξ : ℂ) ^ 2 = ((-c * ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he1, he2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_exp, mul_comm, Complex.re_ofReal_mul, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hint_re : (∫ ξ : ℝ, Real.exp (-c * ξ ^ 2) * Real.cos (ξ * Δ)) =
      (∫ ξ : ℝ, Complex.exp (Complex.I * (Δ : ℂ) * (ξ : ℂ)) *
        Complex.exp (-(c : ℂ) * (ξ : ℂ) ^ 2)).re := by
    have hre_int := integral_re hf_int
    simp only [RCLike.re_eq_complex_re] at hre_int
    rw [← hre_int]
    exact integral_congr_ae (.of_forall fun ξ ↦ (hre_pointwise ξ).symm)
  have hfg := fourierIntegral_gaussian hc_re (Δ : ℂ)
  have hrhs_re : (((Real.pi : ℂ) / (c : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(Δ : ℂ) ^ 2 / (4 * (c : ℂ)))).re =
      (Real.pi / c) ^ (1 / 2 : ℝ) * Real.exp (-Δ ^ 2 / (4 * c)) := by
    have hpow_eq : ((Real.pi : ℂ) / (c : ℂ)) ^ (1 / 2 : ℂ) =
        (((Real.pi / c) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by positivity)]
    have hexp_eq : Complex.exp (-(Δ : ℂ) ^ 2 / (4 * (c : ℂ))) =
        ((Real.exp (-Δ ^ 2 / (4 * c)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hpow_eq, hexp_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [show -(α * t / 2) = -c by rfl, hint_re, hfg, hrhs_re, tauCeti_heatKernel_half_mul_eq]
  have h4c : -Δ ^ 2 / (4 * c) = -(Δ ^ 2) / (2 * α * t) := by dsimp only [c]; field_simp; ring
  have hpref : (2 * Real.pi)⁻¹ * (Real.pi / c) ^ (1 / 2 : ℝ) =
      (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) := by
    have hpic : Real.pi / c = (2 * Real.pi) ^ 2 * (2 * Real.pi * α * t)⁻¹ := by
      dsimp only [c]; field_simp [Real.pi_ne_zero]
    rw [hpic, Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow ((2 * Real.pi) ^ 2), Real.sqrt_sq (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    field_simp [Real.pi_ne_zero]
  rw [h4c, ← mul_assoc, hpref]

private lemma tendsto_setIntegral_compl_Icc_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ∫ ξ in (Icc (-(n : ℝ)) (n : ℝ))ᶜ, Real.exp (-b * ξ ^ 2))
      atTop (𝓝 0) := by
  let s : ℕ → Set ℝ := fun n ↦ (Icc (-(n : ℝ)) (n : ℝ))ᶜ
  have hanti : Antitone s := fun m n hmn ↦ compl_subset_compl.mpr <|
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hempty : (⋂ n : ℕ, s n) = ∅ := by
    ext ξ; simp only [s, mem_iInter, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false,
      not_forall, not_not]
    obtain ⟨n, hn⟩ := exists_nat_ge |ξ|
    exact ⟨n, abs_le.mp hn⟩
  have htend := tendsto_setIntegral_of_antitone (fun _ ↦ isClosed_Icc.measurableSet.compl) hanti
    ⟨0, (integrable_exp_neg_mul_sq hb).integrableOn⟩
  rwa [hempty, setIntegral_empty] at htend

private lemma mul_discreteHeatKernel_rescaled_eq_fourier {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (y : ℤ) :
    (N : ℝ) * discreteHeatKernel α ((N : ℝ) ^ 2 * t) (⌊(N : ℝ) * x⌋ - y) =
      (2 * Real.pi)⁻¹ * ∫ ξ in -((N : ℝ) * Real.pi)..((N : ℝ) * Real.pi),
        Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
          Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [discreteHeatKernel_of_pos_of_nonneg hα (mul_nonneg (sq_nonneg _) ht)]
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-α * ((N : ℝ) ^ 2 * t) * (1 - Real.cos θ)) *
    Real.cos (θ * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))
  have hsub := intervalIntegral.integral_comp_div g hN_ne
    (a := -((N : ℝ) * Real.pi)) (b := (N : ℝ) * Real.pi)
  rw [show -((N : ℝ) * Real.pi) / (N : ℝ) = -Real.pi by field_simp [hN_ne],
    show ((N : ℝ) * Real.pi) / (N : ℝ) = Real.pi by field_simp [hN_ne], smul_eq_mul] at hsub
  calc (N : ℝ) * ((2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi, g θ)
    _ = (2 * Real.pi)⁻¹ * ((N : ℝ) * ∫ θ in -Real.pi..Real.pi, g θ) := by ring
    _ = (2 * Real.pi)⁻¹ * ∫ ξ in -((N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), g (ξ / (N : ℝ)) := by
      rw [← hsub]
    _ = _ := congrArg ((2 * Real.pi)⁻¹ * ·) <|
      intervalIntegral.integral_congr fun ξ _ ↦ by dsimp only [g]; ring_nf

private lemma localCLT_core_integral_sub_le {α t T R : ℝ} {N : ℕ} (hα : 0 < α) (ht : 0 ≤ t)
    (htT : t ≤ T) (hR : 0 ≤ R) (hN : 1 ≤ N) (x : ℝ) (y : ℤ) :
    |(∫ ξ in -R..R,
        Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
          Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))) -
      ∫ ξ in -R..R,
        Real.exp (-(α * t / 2) * ξ ^ 2) * Real.cos (ξ * (x - (y : ℝ) / (N : ℝ)))| ≤
      (2 * R) * (α * T * R ^ 4 / 24 + R) / (N : ℝ) := by
  have hT_nn : 0 ≤ T := ht.trans htT
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let Δ : ℝ := x - (y : ℝ) / (N : ℝ)
  let f_disc : ℝ → ℝ := fun ξ ↦
    Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
      Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))
  let f_cont : ℝ → ℝ := fun ξ ↦ Real.exp (-(α * t / 2) * ξ ^ 2) * Real.cos (ξ * Δ)
  change |(∫ ξ in -R..R, f_disc ξ) - ∫ ξ in -R..R, f_cont ξ| ≤ _
  rw [← intervalIntegral.integral_sub
    ((by fun_prop : Continuous f_disc).intervalIntegrable _ _)
    ((by fun_prop : Continuous f_cont).intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (by linarith : -R ≤ R)).trans ?_
  have hpt_core (ξ : ℝ) (hξ : ξ ∈ Icc (-R) R) :
      |f_disc ξ - f_cont ξ| ≤ (α * T * R ^ 4 / 24 + R) / (N : ℝ) := by
    have hξ_abs : |ξ| ≤ R := abs_le.mpr hξ
    let A_N : ℝ := α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))
    let A_0 : ℝ := (α * t / 2) * ξ ^ 2
    let θ_N : ℝ := (ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ)
    let θ_0 : ℝ := ξ * Δ
    have hA_N_nn : 0 ≤ A_N := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
    have hA_0_nn : 0 ≤ A_0 := by positivity
    have hsplit_pt : |f_disc ξ - f_cont ξ| ≤
        |Real.exp (-A_N) - Real.exp (-A_0)| + |Real.cos θ_N - Real.cos θ_0| := by
      have hrew : f_disc ξ - f_cont ξ =
          (Real.exp (-A_N) - Real.exp (-A_0)) * Real.cos θ_N +
            Real.exp (-A_0) * (Real.cos θ_N - Real.cos θ_0) := by
        dsimp only [f_disc, f_cont, A_N, A_0, θ_N, θ_0]
        rw [show -α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ))) =
            -(α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) by ring,
          show -(α * t / 2) * ξ ^ 2 = -(α * t / 2 * ξ ^ 2) by ring]
        ring
      rw [hrew]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA_0_nn))
    have hamp : |Real.exp (-A_N) - Real.exp (-A_0)| ≤ (α * T * R ^ 4 / 24) / (N : ℝ) := by
      have hexp1 :=
        abs_exp_neg_sub_exp_neg_le_rpow hA_N_nn hA_0_nn (u := 1) ⟨zero_le_one, le_rfl⟩
      rw [Real.rpow_one] at hexp1
      have hdiff_eq : A_N - A_0 = α * t * (N : ℝ) ^ 2 *
          ((1 - Real.cos (ξ / (N : ℝ))) - (ξ / (N : ℝ)) ^ 2 / 2) := by
        dsimp only [A_N, A_0]; field_simp [hN_ne]
      have hξ4 : (ξ / (N : ℝ)) ^ 4 ≤ R ^ 4 / (N : ℝ) ^ 4 := by
        rw [div_pow, show ξ ^ 4 = |ξ| ^ 4 from (Even.pow_abs (by decide : Even 4) ξ).symm]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hξ_abs 4) (by positivity)
      have hN2_le : (1 : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        rw [one_div, one_div]; exact inv_anti₀ hN_pos (by nlinarith)
      calc |Real.exp (-A_N) - Real.exp (-A_0)|
        _ ≤ α * t * (N : ℝ) ^ 2 *
              |(1 - Real.cos (ξ / (N : ℝ))) - (ξ / (N : ℝ)) ^ 2 / 2| :=
          hexp1.trans_eq (by rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)])
        _ ≤ α * t * (N : ℝ) ^ 2 * ((ξ / (N : ℝ)) ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left (abs_one_sub_cos_sub_sq_div_two_le _) (by positivity)
        _ ≤ α * T * (N : ℝ) ^ 2 * ((R ^ 4 / (N : ℝ) ^ 4) / 24) := by gcongr
        _ = (α * T * R ^ 4 / 24) * (1 / (N : ℝ) ^ 2) := by field_simp [hN_ne]
        _ ≤ (α * T * R ^ 4 / 24) / (N : ℝ) :=
          (mul_le_mul_of_nonneg_left hN2_le (by positivity)).trans_eq (by ring)
    have hphase : |Real.cos θ_N - Real.cos θ_0| ≤ R / (N : ℝ) := by
      have hθ_diff : θ_N - θ_0 = (ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ : ℝ) - (N : ℝ) * x) := by
        dsimp only [θ_N, θ_0, Δ]; push_cast; field_simp [hN_ne]; ring
      have hfloor_abs : |(⌊(N : ℝ) * x⌋ : ℝ) - (N : ℝ) * x| ≤ 1 :=
        abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor ((N : ℝ) * x)],
          by linarith [Int.floor_le ((N : ℝ) * x)]⟩
      calc |Real.cos θ_N - Real.cos θ_0|
        _ ≤ (|ξ| / (N : ℝ)) * |(⌊(N : ℝ) * x⌋ : ℝ) - (N : ℝ) * x| :=
          (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [hθ_diff, abs_mul, abs_div,
            abs_of_pos hN_pos])
        _ ≤ R / (N : ℝ) :=
          (mul_le_mul (div_le_div_of_nonneg_right hξ_abs hN_pos.le) hfloor_abs
            (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    linarith [show (α * T * R ^ 4 / 24) / (N : ℝ) + R / (N : ℝ) =
      (α * T * R ^ 4 / 24 + R) / (N : ℝ) by ring]
  refine (intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous fun ξ ↦ |f_disc ξ - f_cont ξ|).intervalIntegrable _ _)
    intervalIntegrable_const hpt_core).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma localCLT_disc_tail_integral_le {α ε t R : ℝ} {N : ℕ} (hα : 0 < α) (hε : 0 < ε)
    (hεt : ε ≤ t) (hR : 0 ≤ R) (hN : 1 ≤ N) (hRNpi : R ≤ (N : ℝ) * Real.pi) (x : ℝ) (y : ℤ) :
    |(∫ ξ in -((N : ℝ) * Real.pi)..(-R),
        Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
          Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))) +
      ∫ ξ in R..((N : ℝ) * Real.pi),
        Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
          Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))| ≤
      ∫ ξ in (Icc (-R) R)ᶜ, Real.exp (-(2 * α * ε / Real.pi ^ 2) * ξ ^ 2) := by
  let b₀ : ℝ := 2 * α * ε / Real.pi ^ 2
  have hb₀_pos : 0 < b₀ := div_pos (by positivity) (sq_pos_of_pos Real.pi_pos)
  have ht_pos : 0 < t := hε.trans_le hεt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let f_disc : ℝ → ℝ := fun ξ ↦
    Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
      Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))
  change |(∫ ξ in -((N : ℝ) * Real.pi)..(-R), f_disc ξ) +
    ∫ ξ in R..((N : ℝ) * Real.pi), f_disc ξ| ≤ ∫ ξ in (Icc (-R) R)ᶜ, Real.exp (-b₀ * ξ ^ 2)
  have hdisc_pt (ξ : ℝ) (hξ : ξ ∈ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) :
      |f_disc ξ| ≤ Real.exp (-b₀ * ξ ^ 2) := by
    dsimp only [f_disc]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiv_mem : ξ / (N : ℝ) ∈ Icc (-Real.pi) Real.pi :=
      ⟨(le_div_iff₀ hN_pos).mpr (by linarith [hξ.1]),
       (div_le_iff₀ hN_pos).mpr (by linarith [hξ.2])⟩
    have hcos_lb := two_div_pi_sq_mul_sq_le_one_sub_cos hdiv_mem
    have hexp_le : Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) ≤
        Real.exp (-b₀ * ξ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hmul1 := mul_le_mul_of_nonneg_left hcos_lb (by positivity : 0 ≤ α * (N : ℝ) ^ 2 * t)
      have hsimp : α * (N : ℝ) ^ 2 * t * (2 / Real.pi ^ 2 * (ξ / (N : ℝ)) ^ 2) =
          (2 * α * t / Real.pi ^ 2) * ξ ^ 2 := by field_simp [hN_ne]
      have hεt : b₀ * ξ ^ 2 ≤ (2 * α * t / Real.pi ^ 2) * ξ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)) (sq_nonneg _)
      linarith
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans hexp_le
  have hl_le : |∫ ξ in -((N : ℝ) * Real.pi)..(-R), f_disc ξ| ≤
      ∫ ξ in Ioo (-((N : ℝ) * Real.pi)) (-R), Real.exp (-b₀ * ξ ^ 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (by linarith : -((N : ℝ) * Real.pi) ≤ -R)).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith : -((N : ℝ) * Real.pi) ≤ -R)
      (μ := volume) ((by fun_prop : Continuous fun ξ ↦ |f_disc ξ|).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun ξ ↦ Real.exp (-b₀ * ξ ^ 2)).intervalIntegrable _ _)
      fun ξ hξ ↦ hdisc_pt ξ ⟨hξ.1, by linarith [hξ.2]⟩).trans_eq ?_
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hr_le : |∫ ξ in R..((N : ℝ) * Real.pi), f_disc ξ| ≤
      ∫ ξ in Ioo R ((N : ℝ) * Real.pi), Real.exp (-b₀ * ξ ^ 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hRNpi).trans ?_
    refine (intervalIntegral.integral_mono_on hRNpi (μ := volume)
      ((by fun_prop : Continuous fun ξ ↦ |f_disc ξ|).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun ξ ↦ Real.exp (-b₀ * ξ ^ 2)).intervalIntegrable _ _)
      fun ξ hξ ↦ hdisc_pt ξ ⟨by linarith [hξ.1], hξ.2⟩).trans_eq ?_
    rw [intervalIntegral.integral_of_le hRNpi, integral_Ioc_eq_integral_Ioo]
  have hdisj : Disjoint (Ioo (-((N : ℝ) * Real.pi)) (-R)) (Ioo R ((N : ℝ) * Real.pi)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hsub_compl : Ioo (-((N : ℝ) * Real.pi)) (-R) ∪ Ioo R ((N : ℝ) * Real.pi) ⊆
      (Icc (-R) R)ᶜ := fun ξ hξ ↦ by
    rw [mem_compl_iff, mem_Icc, not_and_or]
    rcases hξ with h1 | h2
    · exact Or.inl (not_le.mpr h1.2)
    · exact Or.inr (not_le.mpr h2.1)
  have hgauss_int := integrable_exp_neg_mul_sq hb₀_pos
  calc |(∫ ξ in -((N : ℝ) * Real.pi)..(-R), f_disc ξ) +
          ∫ ξ in R..((N : ℝ) * Real.pi), f_disc ξ|
    _ ≤ (∫ ξ in Ioo (-((N : ℝ) * Real.pi)) (-R), Real.exp (-b₀ * ξ ^ 2)) +
          ∫ ξ in Ioo R ((N : ℝ) * Real.pi), Real.exp (-b₀ * ξ ^ 2) :=
      (abs_add_le _ _).trans (add_le_add hl_le hr_le)
    _ = ∫ ξ in Ioo (-((N : ℝ) * Real.pi)) (-R) ∪ Ioo R ((N : ℝ) * Real.pi),
          Real.exp (-b₀ * ξ ^ 2) :=
      (setIntegral_union hdisj measurableSet_Ioo hgauss_int.integrableOn
        hgauss_int.integrableOn).symm
    _ ≤ ∫ ξ in (Icc (-R) R)ᶜ, Real.exp (-b₀ * ξ ^ 2) :=
      setIntegral_mono_set hgauss_int.integrableOn
        (.of_forall fun _ ↦ (Real.exp_pos _).le) hsub_compl.eventuallySubset

/-- Uniform Local Central Limit Theorem for the continuous-time lattice heat kernel on $\mathbb{Z}$
(unrestricted spatial uniformity): for every $\alpha > 0, \varepsilon > 0, T \in \mathbb{R}$, and
$\eta > 0$, for all sufficiently large $N \in \mathbb{N}$,
$|N p_{N^2 t}(\lfloor N x \rfloor - y) - \mathrm{TauCeti.heatKernel}\,(\alpha t / 2)\,(x - y / N)| <
\eta$ uniformly over all $t \in [\varepsilon, T], x \in \mathbb{R}$, and $y \in \mathbb{Z}$. -/
theorem exists_nat_abs_localCLT_sub_lt {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (T : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc ε T, ∀ x : ℝ, ∀ y : ℤ,
      |(N : ℝ) * discreteHeatKernel α ((N : ℝ) ^ 2 * t) (⌊(N : ℝ) * x⌋ - y) -
        TauCeti.heatKernel (α * t / 2) (x - (y : ℝ) / (N : ℝ))| < η := by
  rcases lt_or_ge T ε with hTε | hεT
  · exact ⟨1, le_rfl, fun _ _ _ ht _ _ ↦ absurd (ht.1.trans ht.2) (not_le.mpr hTε)⟩
  · let b₀ : ℝ := 2 * α * ε / Real.pi ^ 2
    have hb₀_pos : 0 < b₀ := div_pos (by positivity) (sq_pos_of_pos Real.pi_pos)
    have hb₀_le_c (t : ℝ) (ht : t ∈ Icc ε T) : b₀ ≤ α * t / 2 := by
      have h1 : 2 * α * ε / Real.pi ^ 2 ≤ 2 * α * ε / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith [Real.two_le_pi])
      linarith [mul_le_mul_of_nonneg_left ht.1 hα.le]
    obtain ⟨R_nat, hR_tail⟩ := (Metric.tendsto_atTop.mp
      (tendsto_setIntegral_compl_Icc_exp_neg_mul_sq hb₀_pos)) (Real.pi * η / 2) (by positivity)
    let R : ℝ := (max R_nat 1 : ℕ)
    have hR_pos : 0 < R := Nat.cast_pos.mpr (Nat.le_max_right R_nat 1)
    have hR_tail_bound : (∫ ξ in (Icc (-R) R)ᶜ, Real.exp (-b₀ * ξ ^ 2)) < Real.pi * η / 2 := by
      have h := hR_tail (max R_nat 1) (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at h
    have hT_pos : 0 < T := hε.trans_le hεT
    let C_core : ℝ := (2 * R) * (α * T * R ^ 4 / 24 + R) + 1
    obtain ⟨N₁, hN₁_gt⟩ := exists_nat_gt (C_core / (Real.pi * η))
    obtain ⟨N₂, hN₂_gt⟩ := exists_nat_gt (R / Real.pi)
    refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun N hN t ht x y ↦ ?_⟩
    have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hN_N1 : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hN
    have hN_N2 : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRNpi : R ≤ (N : ℝ) * Real.pi :=
      ((div_lt_iff₀ Real.pi_pos).mp (hN₂_gt.trans_le (Nat.cast_le.mpr hN_N2))).le
    have ht_pos : 0 < t := hε.trans_le ht.1
    let Δ : ℝ := x - (y : ℝ) / (N : ℝ)
    let f_disc : ℝ → ℝ := fun ξ ↦
      Real.exp (-α * (N : ℝ) ^ 2 * t * (1 - Real.cos (ξ / (N : ℝ)))) *
        Real.cos ((ξ / (N : ℝ)) * ((⌊(N : ℝ) * x⌋ - y : ℤ) : ℝ))
    let f_cont : ℝ → ℝ := fun ξ ↦ Real.exp (-(α * t / 2) * ξ ^ 2) * Real.cos (ξ * Δ)
    rw [mul_discreteHeatKernel_rescaled_eq_fourier hα ht_pos.le hN1 x y,
      ← fourier_integral_eq_tauCeti_heatKernel hα ht_pos Δ, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    change (2 * Real.pi)⁻¹ *
        |(∫ ξ in -((N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), f_disc ξ) - ∫ ξ : ℝ, f_cont ξ| < η
    have hf_cont_int : Integrable f_cont :=
      Integrable.mono' (integrable_exp_neg_mul_sq (by positivity : 0 < α * t / 2))
        (by fun_prop : Continuous f_cont).aestronglyMeasurable (.of_forall fun ξ ↦ by
          dsimp only [f_cont]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have hcont_split : (∫ ξ : ℝ, f_cont ξ) =
        (∫ ξ in -R..R, f_cont ξ) + ∫ ξ in (Icc (-R) R)ᶜ, f_cont ξ := by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        integral_add_compl isClosed_Icc.measurableSet hf_cont_int]
    have hdisc_cont : Continuous f_disc := by fun_prop
    have hdisc_split : (∫ ξ in -((N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), f_disc ξ) =
        (∫ ξ in -R..R, f_disc ξ) +
          ((∫ ξ in -((N : ℝ) * Real.pi)..(-R), f_disc ξ) +
            ∫ ξ in R..((N : ℝ) * Real.pi), f_disc ξ) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (a := -((N : ℝ) * Real.pi)) (b := -R) (c := R) (μ := volume)
        (hdisc_cont.intervalIntegrable _ _) (hdisc_cont.intervalIntegrable _ _)).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (a := -((N : ℝ) * Real.pi)) (b := R) (c := (N : ℝ) * Real.pi) (μ := volume)
        (hdisc_cont.intervalIntegrable _ _) (hdisc_cont.intervalIntegrable _ _)).symm
      linarith
    have hcore_le :=
      localCLT_core_integral_sub_le hα ht_pos.le ht.2 hR_pos.le hN1 x y
    have hdisc_tail_le :=
      localCLT_disc_tail_integral_le hα hε ht.1 hR_pos.le hN1 hRNpi x y
    have hcont_tail_le : |∫ ξ in (Icc (-R) R)ᶜ, f_cont ξ| ≤
        ∫ ξ in (Icc (-R) R)ᶜ, Real.exp (-b₀ * ξ ^ 2) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans <|
        integral_mono_ae hf_cont_int.norm.integrableOn
          (integrable_exp_neg_mul_sq hb₀_pos).integrableOn (.of_forall fun ξ ↦ ?_)
      dsimp only [f_cont]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
        (Real.exp_le_exp.mpr (by nlinarith [hb₀_le_c t ht, sq_nonneg ξ]))
    have hcore_small : (2 * R) * (α * T * R ^ 4 / 24 + R) / (N : ℝ) < Real.pi * η := by
      have hmul_lt : C_core < (N : ℝ) * (Real.pi * η) :=
        (div_lt_iff₀ (by positivity : 0 < Real.pi * η)).mp
          (hN₁_gt.trans_le (Nat.cast_le.mpr hN_N1))
      rw [div_lt_iff₀ hN_pos]; dsimp only [C_core] at hmul_lt; linarith
    have htotal_int_lt :
        |(∫ ξ in -((N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), f_disc ξ) - ∫ ξ : ℝ, f_cont ξ| <
          2 * Real.pi * η := by
      rw [hdisc_split, hcont_split]
      let I_core := (∫ ξ in -R..R, f_disc ξ) - ∫ ξ in -R..R, f_cont ξ
      let I_dtail := (∫ ξ in -((N : ℝ) * Real.pi)..(-R), f_disc ξ) +
        ∫ ξ in R..((N : ℝ) * Real.pi), f_disc ξ
      let I_ctail := ∫ ξ in (Icc (-R) R)ᶜ, f_cont ξ
      have heq : ((∫ ξ in -R..R, f_disc ξ) + I_dtail) - ((∫ ξ in -R..R, f_cont ξ) + I_ctail) =
          (I_core + I_dtail) - I_ctail := by dsimp only [I_core]; ring
      rw [heq]
      have htri : |(I_core + I_dtail) - I_ctail| ≤ |I_core| + |I_dtail| + |I_ctail| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    calc (2 * Real.pi)⁻¹ *
          |(∫ ξ in -((N : ℝ) * Real.pi)..((N : ℝ) * Real.pi), f_disc ξ) - ∫ ξ : ℝ, f_cont ξ|
      _ < (2 * Real.pi)⁻¹ * (2 * Real.pi * η) :=
        mul_lt_mul_of_pos_left htotal_int_lt (by positivity)
      _ = η := by field_simp [Real.pi_ne_zero]

/-- Filter-theoretic uniform Local Central Limit Theorem (`TendstoUniformlyOn`) in terms of
`TauCeti.heatKernel`: for $\alpha > 0, \varepsilon > 0$, and $T \in \mathbb{R}$,
$(t, x, y) \mapsto N p_{N^2 t}(\lfloor N x \rfloor - y) -
\mathrm{TauCeti.heatKernel}\,(\alpha t / 2)\,(x - y / N)$ converges uniformly to $0$ on
$[\varepsilon, T] \times \mathbb{R} \times \mathbb{Z}$ as $N \to \infty$. -/
theorem tendstoUniformlyOn_localCLT_sub {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (T : ℝ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ × ℤ) ↦
        (N : ℝ) * discreteHeatKernel α ((N : ℝ) ^ 2 * p.1) (⌊(N : ℝ) * p.2.1⌋ - p.2.2) -
          TauCeti.heatKernel (α * p.1 / 2) (p.2.1 - (p.2.2 : ℝ) / (N : ℝ)))
      0 atTop (Icc ε T ×ˢ (univ : Set (ℝ × ℤ))) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_abs_localCLT_sub_lt hα hε T hη
  refine eventually_atTop.mpr ⟨N₀, fun N hN ⟨t, x, y⟩ hp ↦ ?_⟩
  simpa [Real.dist_eq, abs_sub_comm] using hN₀ N hN t hp.1 x y

/-- Explicit-Gaussian uniform Local Central Limit Theorem (`TendstoUniformlyOn`): for $\alpha > 0,
\varepsilon > 0$, and $T \in \mathbb{R}$,
$N p_{N^2 t}(\lfloor N x \rfloor - y) -
(2 \pi \alpha t)^{-1/2} \exp(-(x - y / N)^2 / (2 \alpha t))$ converges uniformly to $0$ on
$[\varepsilon, T] \times \mathbb{R} \times \mathbb{Z}$ as $N \to \infty$. -/
theorem tendstoUniformlyOn_localCLT_explicit_sub {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (T : ℝ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ × ℤ) ↦
        (N : ℝ) * discreteHeatKernel α ((N : ℝ) ^ 2 * p.1) (⌊(N : ℝ) * p.2.1⌋ - p.2.2) -
          (2 * Real.pi * α * p.1) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((p.2.1 - (p.2.2 : ℝ) / (N : ℝ)) ^ 2) / (2 * α * p.1)))
      0 atTop (Icc ε T ×ˢ (univ : Set (ℝ × ℤ))) := by
  simpa only [tauCeti_heatKernel_half_mul_eq] using tendstoUniformlyOn_localCLT_sub hα hε T

/-- Compact-box explicit-Gaussian uniform Local Central Limit Theorem: for $\alpha > 0,
\varepsilon > 0, T \in \mathbb{R}, K \ge 0$, and $\eta > 0$, for all sufficiently large $N$,
$|N p_{N^2 t}(\lfloor N x \rfloor - y) -
(2 \pi \alpha t)^{-1/2} \exp(-(x - y / N)^2 / (2 \alpha t))| < \eta$ for all
$t \in [\varepsilon, T], |x| \le K$, and $|y / N| \le K$. -/
theorem tendstoUniformlyOn_localCLT_explicit_box {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (T K : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ t ∈ Icc ε T, ∀ x : ℝ, |x| ≤ K →
      ∀ y : ℤ, |(y : ℝ) / (N : ℝ)| ≤ K →
        |(N : ℝ) * discreteHeatKernel α ((N : ℝ) ^ 2 * t) (⌊(N : ℝ) * x⌋ - y) -
          (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((x - (y : ℝ) / (N : ℝ)) ^ 2) / (2 * α * t))| < η := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_nat_abs_localCLT_sub_lt hα hε T hη
  refine ⟨N₀, hN₀_ge, fun N hN t ht x _ y _ ↦ ?_⟩
  rw [← tauCeti_heatKernel_half_mul_eq]
  exact hN₀ N hN t ht x y

/-- Pointwise Local Central Limit Theorem at macroscopic coordinates $(t, x)$ starting from lattice
origin $y = 0$: for $\alpha > 0, t > 0$, and $x \in \mathbb{R}$,
$N p_{N^2 t}(\lfloor N x \rfloor) \to \mathrm{TauCeti.heatKernel}\,(\alpha t / 2)\,x$ as
$N \to \infty$. -/
theorem tendsto_localCLT_origin {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * discreteHeatKernel α ((N : ℝ) ^ 2 * t) ⌊(N : ℝ) * x⌋)
      atTop (𝓝 (TauCeti.heatKernel (α * t / 2) x)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_abs_localCLT_sub_lt hα ht t hη
  exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN t ⟨le_rfl, le_rfl⟩ x 0⟩

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete non-vacuity witness on $\mathbb{Z}$ at $\alpha = 2, \tau = 1, u = 1 / 2,
\Lambda = 1, \delta = 1 / 2$: simultaneously verifies strict continuum heat kernel positivity, the
Nash diffusive bound, the spatial $1 / 2$-Hölder bound, the weighted $\ell^2(\mathbb{Z})$ bound,
and Local CLT convergence at $(t, x) = (1, 0)$. -/
theorem discreteHeatKernel_nash_holder_localCLT_witness :
    0 < TauCeti.heatKernel 1 (0 : ℝ) ∧
      discreteHeatKernel 2 1 0 ≤ 2 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      |discreteHeatKernel 2 1 1 - discreteHeatKernel 2 1 0| ≤
        4 * (3 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      (∑' x : ℤ, (discreteHeatKernel 2 1 x) ^ 2 * Real.exp (2 * |(x : ℝ)|)) ≤
        8 * (3 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (2 * (Real.cosh 4 - 1)) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * discreteHeatKernel 2 ((N : ℝ) ^ 2) 0)
        atTop (𝓝 ((4 * Real.pi) ^ (-(1 / 2 : ℝ)))) := by
  refine ⟨TauCeti.heatKernel_pos zero_lt_one (0 : ℝ), ?_, ?_, ?_, ?_⟩
  · refine (discreteHeatKernel_le_nash (α := 2) (τ := 1) zero_lt_two zero_le_one 0).trans_eq ?_
    norm_num
  · refine (abs_discreteHeatKernel_sub_space_le (α := 2) (τ := 1) (u := (1 / 2 : ℝ))
      zero_lt_two zero_le_one ⟨by norm_num, by norm_num⟩ 1 0).trans_eq ?_
    norm_num
  · have hw := (tsum_discreteHeatKernel_weighted_l1_l2_le (α := 2) (τ := 1) (δ := (1 / 2 : ℝ))
      zero_lt_two zero_le_one 1 ⟨by norm_num, by norm_num⟩).2.2
    rw [show (2 : ℝ) * 1 = 2 by norm_num] at hw
    exact hw.trans_eq (by norm_num)
  · have hclt := tendsto_localCLT_origin (α := 2) (t := 1) zero_lt_two zero_lt_one 0
    have hc0 : TauCeti.heatKernel (2 * 1 / 2) (0 : ℝ) = (4 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
      rw [tauCeti_heatKernel_half_mul_eq, show (2 : ℝ) * Real.pi * 2 * 1 = 4 * Real.pi by ring]
      norm_num
    rw [hc0] at hclt
    exact hclt.congr fun N ↦ by simp

end ProbabilityTheory.DiscreteHeat
