module
public import PaperLib.Probability.RandomMatrixUniversality.JohanssonPhase
public import PaperLib.Probability.RandomMatrixUniversality.AiryIntegral
import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# Ellipse Contour Representation and Gauge Scaling of the Johansson Kernel

This file proves the path-integral factorization of the empirical Stieltjes product, Cauchy
Taylor / finite-difference derivative bounds, the Cauchy residue formula on Joukowsky ellipses,
the exact ellipse double contour representation of `ProbabilityTheory.johanssonKernel`, and the
edge-rescaled, diagonally gauged kernel `ProbabilityTheory.gaugedJohanssonKernel` together with
its Fredholm determinant invariance.

## Main Results

* `ProbabilityTheory.prod_div_eq_exp_integral_empiricalCauchy`: exact path-integral factorization
  `∏_m (γ(u₁) - a_m) / (γ(u₀) - a_m) = exp(N ∫_{u₀}^{u₁} g_N(γ(u)) γ'(u) du)`.
* `ProbabilityTheory.norm_taylor3_remainder_le`,
  `ProbabilityTheory.norm_integral_taylor3_remainder_le`,
  `ProbabilityTheory.norm_deriv_and_iteratedDeriv_two_of_three_points`: quantitative Cauchy
  Taylor remainder and three-point finite-difference bounds.
* `ProbabilityTheory.ellipse_cauchy_residue`,
  `ProbabilityTheory.johanssonKernel_eq_ellipse_contour`: exact double contour integral of
  `johanssonKernel` on a Joukowsky ellipse and vertical line.
* `ProbabilityTheory.gaugedJohanssonKernel`,
  `ProbabilityTheory.integral_det_johanssonKernel_eq_gauged`,
  `ProbabilityTheory.gaugedJohanssonKernel_eq_ellipse_contour`: edge-rescaled, diagonally gauged
  Johansson kernel preserving all `k × k` Fredholm determinants.
-/

open MeasureTheory Filter Topology Complex
open scoped BigOperators Real ComplexConjugate Pointwise

namespace ProbabilityTheory

public section

/-! ### Path-Integral Factorization and Cauchy Taylor Bounds -/

/-- **Exact path-integral factorization** of the empirical product ratio along any `C¹` contour
`γ : [u₀, u₁] → ℂ` avoiding `{a_m}`:
`∏ m, (γ(u₁) - a_m) / (γ(u₀) - a_m) = exp(N ∫_{u₀}^{u₁} empiricalCauchy a (γ u) * γ'(u) du)`. -/
theorem prod_div_eq_exp_integral_empiricalCauchy {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) {γ γ' : ℝ → ℂ}
    (hγ_deriv : ∀ u ∈ Set.Icc u₀ u₁, HasDerivAt γ (γ' u) u)
    (hγ'_cont : ContinuousOn γ' (Set.Icc u₀ u₁))
    (hγ_av : ∀ u ∈ Set.Icc u₀ u₁, ∀ m : Fin N, γ u ≠ (a m : ℂ)) :
    ∏ m : Fin N, ((γ u₁ - (a m : ℂ)) / (γ u₀ - (a m : ℂ))) =
      Complex.exp ((N : ℂ) * ∫ u in u₀..u₁, empiricalCauchy a (γ u) * γ' u) := by
  have hγ_cont : ContinuousOn γ (Set.Icc u₀ u₁) :=
    fun u hmem ↦ (hγ_deriv u hmem).continuousAt.continuousWithinAt
  have hgc_cont : ContinuousOn (fun u ↦ empiricalCauchy a (γ u) * γ' u) (Set.Icc u₀ u₁) := by
    refine ContinuousOn.mul ?_ hγ'_cont
    simp_rw [empiricalCauchy_def]
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun m _ ↦ ?_)
    exact (hγ_cont.sub continuousOn_const).inv₀ fun u hmem ↦ sub_ne_zero.mpr (hγ_av u hmem m)
  let Φ : ℝ → ℂ := fun u ↦ ∫ s in u₀..u, empiricalCauchy a (γ s) * γ' s
  let G : ℝ → ℂ := fun u ↦ (∏ m : Fin N, (γ u - (a m : ℂ))) * Complex.exp (-((N : ℂ) * Φ u))
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hG_deriv : ∀ u ∈ Set.Ioo u₀ u₁, HasDerivAt G 0 u := by
    intro u hu_mem
    have huIcc : u ∈ Set.Icc u₀ u₁ := Set.Ioo_subset_Icc_self hu_mem
    have hIcc_nhds : Set.Icc u₀ u₁ ∈ 𝓝 u := Icc_mem_nhds hu_mem.1 hu_mem.2
    have hcont_u : ContinuousAt (fun s ↦ empiricalCauchy a (γ s) * γ' s) u :=
      hgc_cont.continuousAt hIcc_nhds
    have hΦ_d : HasDerivAt Φ (empiricalCauchy a (γ u) * γ' u) u :=
      intervalIntegral.integral_hasDerivAt_right
        (hgc_cont.mono (by rw [Set.uIcc_of_le huIcc.1]; exact Set.Icc_subset_Icc_right huIcc.2)
          |>.intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hgc_cont.mono Set.Ioo_subset_Icc_self) u hu_mem)
        hcont_u
    have hexp_d : HasDerivAt (fun s ↦ Complex.exp (-((N : ℂ) * Φ s)))
        (Complex.exp (-((N : ℂ) * Φ u)) * (-((N : ℂ) * (empiricalCauchy a (γ u) * γ' u)))) u :=
      ((hΦ_d.const_mul (N : ℂ)).neg).cexp
    have hprod_d : HasDerivAt (fun s ↦ ∏ m : Fin N, (γ s - (a m : ℂ)))
        ((∏ m : Fin N, (γ u - (a m : ℂ))) *
          ∑ m : Fin N, (γ u - (a m : ℂ))⁻¹ * γ' u) u := by
      have h1 := HasDerivAt.fun_finsetProd (u := Finset.univ)
        (f := fun m s ↦ γ s - (a m : ℂ)) (f' := fun _ ↦ γ' u) (x := u)
        fun m _ ↦ (hγ_deriv u huIcc).sub_const (a m : ℂ)
      convert h1 using 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ γ u - (a k : ℂ)) (Finset.mem_univ m),
        smul_eq_mul]
      have hne : γ u - (a m : ℂ) ≠ 0 := sub_ne_zero.mpr (hγ_av u huIcc m)
      field_simp [hne]
    have hsum_eq : (N : ℂ) * (empiricalCauchy a (γ u) * γ' u) =
        ∑ m : Fin N, (γ u - (a m : ℂ))⁻¹ * γ' u := by
      rw [empiricalCauchy_def, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul,
        Finset.sum_mul]
    convert hprod_d.mul hexp_d using 1
    rw [hsum_eq]; ring
  have hG_cont : ContinuousOn G (Set.Icc u₀ u₁) := by
    refine (continuousOn_finsetProd Finset.univ fun m _ ↦
      hγ_cont.sub continuousOn_const).mul ?_
    have hΦ_cont : ContinuousOn Φ (Set.Icc u₀ u₁) := fun u hu_mem ↦ by
      have hint : IntegrableOn (fun s ↦ empiricalCauchy a (γ s) * γ' s) (Set.uIcc u₀ u₁) volume :=
        (hgc_cont.mono (by rw [Set.uIcc_of_le hu])).integrableOn_compact isCompact_uIcc
      have hc := intervalIntegral.continuousOn_primitive_interval hint
      rw [Set.uIcc_of_le hu] at hc
      exact hc u hu_mem
    exact Complex.continuous_exp.comp_continuousOn ((hΦ_cont.const_mul (N : ℂ)).neg)
  have hG_eq : G u₁ = G u₀ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hG_cont
      (fun u hu_mem ↦ hG_deriv u hu_mem) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  dsimp only [G, Φ] at hG_eq
  simp only [intervalIntegral.integral_same, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hG_eq
  have hden0 : ∏ m : Fin N, (γ u₀ - (a m : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ sub_ne_zero.mpr (hγ_av u₀ ⟨le_rfl, hu⟩ m)
  rw [Finset.prod_div_distrib, div_eq_iff hden0, ← hG_eq, mul_comm (Complex.exp _), mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- If `f : ℂ → ℂ` is holomorphic on `Metric.ball (x₀ : ℂ) R` and purely real on `(x₀ - R, x₀ + R)`,
then `deriv f` is also purely real on `(x₀ - R, x₀ + R)`. -/
theorem im_deriv_eq_zero_of_im_eq_zero {f : ℂ → ℂ} {x₀ R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (x₀ : ℂ) R))
    (him : ∀ x : ℝ, |x - x₀| < R → (f (x : ℂ)).im = 0) :
    ∀ x : ℝ, |x - x₀| < R → (deriv f (x : ℂ)).im = 0 := by
  intro x hx
  have hmem : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hd : HasDerivAt (fun u : ℝ ↦ f (u : ℂ)) (deriv f (x : ℂ)) x := by
    have hfc := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
    simpa using hfc.comp_ofReal
  have hdi : HasDerivAt (fun u : ℝ ↦ (f (u : ℂ)).im) (deriv f (x : ℂ)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hzero : (fun u : ℝ ↦ (f (u : ℂ)).im) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hε : 0 < R - |x - x₀| := sub_pos.mpr hx
    filter_upwards [Metric.ball_mem_nhds x hε] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    exact him u (by
      have := abs_add_le (u - x) (x - x₀)
      rw [sub_add_sub_cancel] at this; linarith)
  exact hdi.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero)

/-- Order-3 Cauchy Taylor remainder bound on `Metric.closedBall z₀ (R / 2)` for any function
holomorphic and bounded by `M` on `Metric.closedBall z₀ R`. -/
theorem norm_taylor3_remainder_le {g : ℂ → ℂ} {z₀ w : ℂ} {R M : ℝ}
    (hR : 0 < R) (_hM : 0 ≤ M) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ R))
    (hbd : ∀ ζ ∈ Metric.closedBall z₀ R, ‖g ζ‖ ≤ M) (hw : ‖w‖ ≤ R / 2) :
    ‖g (z₀ + w) - g z₀ - deriv g z₀ * w - (2 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * w ^ 2‖ ≤
      8 * M * (‖w‖ / R) ^ 3 := by
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball z₀ R) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      (hg.mono Metric.ball_subset_closedBall)
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, z₀ + (u : ℂ) * w ∈ Metric.closedBall z₀ (R / 2) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    nlinarith [hu.2, norm_nonneg w]
  have hsub_ball : Metric.closedBall z₀ (R / 2) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  have hd3_bd : ∀ ζ ∈ Metric.closedBall z₀ (R / 2), ‖iteratedDeriv 3 g ζ‖ ≤ 48 * M / R ^ 3 := by
    intro ζ hζ
    have hsub : Metric.closedBall ζ (R / 2) ⊆ Metric.closedBall z₀ R := fun ξ hξ ↦ by
      rw [Metric.mem_closedBall] at hζ hξ ⊢; linarith [dist_triangle ξ ζ z₀]
    have hdc : DiffContOnCl ℂ g (Metric.ball ζ (R / 2)) :=
      ⟨(hg.mono hsub).mono Metric.ball_subset_closedBall,
       (hg.mono hsub).continuousOn.mono (Metric.closure_ball_subset_closedBall)⟩
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := ζ) (R := R / 2)
      (C := M) 3 (half_pos hR) hdc (fun ξ hξ ↦ hbd ξ (hsub (Metric.sphere_subset_closedBall hξ)))
    have hcalc : (Nat.factorial 3 : ℝ) * M / (R / 2) ^ 3 = 48 * M / R ^ 3 := by
      norm_num [Nat.factorial]; ring
    linarith
  let φ : ℝ → ℂ := fun u ↦
    g (z₀ + (u : ℂ) * w) + (((1 - u : ℝ) : ℂ) * w) * deriv g (z₀ + (u : ℂ) * w) +
      (((1 - u) ^ 2 / 2 : ℝ) : ℂ) * w ^ 2 * iteratedDeriv 2 g (z₀ + (u : ℂ) * w)
  have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ
      ((((1 - u) ^ 2 / 2 : ℝ) : ℂ) * w ^ 3 * iteratedDeriv 3 g (z₀ + (u : ℂ) * w)) u := by
    intro u hu
    set ζ := z₀ + (u : ℂ) * w
    have hζ_mem : ζ ∈ Metric.ball z₀ R := hsub_ball (hseg u hu)
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) * w) w u := by
      simpa using (hasDerivAt_const u z₀).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w)
    have hd0 : HasDerivAt (fun s : ℝ ↦ g (z₀ + (s : ℂ) * w)) (deriv g ζ * w) u := by
      have hf := (hg_an ζ hζ_mem).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      simpa [Function.comp_def, mul_comm] using hf.comp_hasDerivAt u hline
    have hd1 : HasDerivAt (fun s : ℝ ↦ deriv g (z₀ + (s : ℂ) * w))
        (iteratedDeriv 2 g ζ * w) u := by
      have hf := (hg_an.deriv ζ hζ_mem).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have h := hf.comp_hasDerivAt u hline
      rw [show deriv (deriv g) ζ = iteratedDeriv 2 g ζ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
      simpa [Function.comp_def, mul_comm] using h
    have hd2 : HasDerivAt (fun s : ℝ ↦ iteratedDeriv 2 g (z₀ + (s : ℂ) * w))
        (iteratedDeriv 3 g ζ * w) u := by
      have h2an : AnalyticAt ℂ (iteratedDeriv 2 g) ζ := by
        simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hg_an.deriv).deriv ζ hζ_mem
      have hf := h2an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have h := hf.comp_hasDerivAt u hline
      have h3 : deriv (iteratedDeriv 2 g) ζ = iteratedDeriv 3 g ζ :=
        (congrFun (iteratedDeriv_succ (n := 2) (f := g)) ζ).symm
      rw [h3] at h
      simpa [Function.comp_def, mul_comm] using h
    have hc1 : HasDerivAt (fun s : ℝ ↦ (((1 - s : ℝ) : ℂ) * w)) (-w) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using h2.mul_const w
    have hc2 : HasDerivAt (fun s : ℝ ↦ (((1 - s) ^ 2 / 2 : ℝ) : ℂ) * w ^ 2)
        (((u : ℂ) - 1) * w ^ 2) u := by
      have h : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (u - 1) u := by
        have h' := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_pow 2).div_const 2
        convert h' using 1; ring
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u h
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using h2.mul_const (w ^ 2)
    have htot := (hd0.fun_add (hc1.fun_mul hd1)).fun_add (hc2.fun_mul hd2)
    convert htot using 1; dsimp only [ζ]; push_cast; ring
  have hcont3 : ContinuousOn (fun u : ℝ ↦
      (((1 - u) ^ 2 / 2 : ℝ) : ℂ) * w ^ 3 * iteratedDeriv 3 g (z₀ + (u : ℂ) * w))
      (Set.Icc 0 1) := by
    have h3an : AnalyticOnNhd ℂ (iteratedDeriv 3 g) (Metric.ball z₀ R) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using ((hg_an.deriv).deriv).deriv
    refine ContinuousOn.mul (by fun_prop) (h3an.continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) fun u hu ↦ hsub_ball (hseg u hu))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hφ_deriv u (by rwa [Set.uIcc_of_le zero_le_one] at hu))
    (hcont3.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hφ_sub : φ 1 - φ 0 =
      g (z₀ + w) - g z₀ - deriv g z₀ * w - (2 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * w ^ 2 := by
    dsimp only [φ]; simp; ring
  rw [← hφ_sub, ← hftc]
  calc ‖∫ u in (0 : ℝ)..1,
          (((1 - u) ^ 2 / 2 : ℝ) : ℂ) * w ^ 3 * iteratedDeriv 3 g (z₀ + (u : ℂ) * w)‖
      ≤ ∫ u in (0 : ℝ)..1, ((1 - u) ^ 2 / 2) * ‖w‖ ^ 3 * (48 * M / R ^ 3) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun u hu ↦ ?_)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
        exact mul_le_mul_of_nonneg_left (hd3_bd _ (hseg u huIcc)) (by positivity)
    _ = 8 * M * (‖w‖ / R) ^ 3 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
        have hint : ∫ u in (0 : ℝ)..1, (1 - u) ^ 2 / 2 = 1 / 6 := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
            (f := fun u ↦ -((1 - u) ^ 3 / 6)) (f' := fun u ↦ (1 - u) ^ 2 / 2)
            (fun u _ ↦ by
              have hd := ((((hasDerivAt_const u (1 : ℝ)).fun_sub
                (hasDerivAt_id' u)).fun_pow 3).div_const 6).neg
              convert hd using 1; ring)
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
          simpa using h
        rw [hint, div_pow]; field_simp [hR.ne']; ring

/-- Order-4 path-integral Taylor remainder bound along the straight segment `u ↦ z₀ + u w`. -/
theorem norm_integral_taylor3_remainder_le {g : ℂ → ℂ} {z₀ w : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ R))
    (hbd : ∀ ζ ∈ Metric.closedBall z₀ R, ‖g ζ‖ ≤ M) (hw : ‖w‖ ≤ R / 2) :
    ‖(∫ u in (0 : ℝ)..1, g (z₀ + (u : ℂ) * w) * w) -
        (g z₀ * w + (2 : ℂ)⁻¹ * deriv g z₀ * w ^ 2 + (6 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * w ^ 3)‖ ≤
      2 * M * ‖w‖ ^ 4 / R ^ 3 := by
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, z₀ + (u : ℂ) * w ∈ Metric.closedBall z₀ R := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    nlinarith [hu.2, norm_nonneg w]
  let P : ℝ → ℂ := fun u ↦
    (g z₀ + deriv g z₀ * ((u : ℂ) * w) + (2 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * ((u : ℂ) * w) ^ 2) * w
  have hP_int : ∫ u in (0 : ℝ)..1, P u =
      g z₀ * w + (2 : ℂ)⁻¹ * deriv g z₀ * w ^ 2 + (6 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * w ^ 3 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun u : ℝ ↦ g z₀ * ((u : ℂ) * w) + (2 : ℂ)⁻¹ * deriv g z₀ * ((u : ℂ) * w) ^ 2 +
        (6 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * ((u : ℂ) * w) ^ 3)
      (f' := P)
      (fun u _ ↦ by
        have hu : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const w
        have h1 := hu.const_mul (g z₀)
        have h2 := (hu.fun_pow 2).const_mul ((2 : ℂ)⁻¹ * deriv g z₀)
        have h3 := (hu.fun_pow 3).const_mul ((6 : ℂ)⁻¹ * iteratedDeriv 2 g z₀)
        convert (h1.fun_add h2).fun_add h3 using 1; dsimp only [P]; ring)
      (Continuous.intervalIntegrable (by dsimp only [P]; fun_prop) 0 1)
    simpa using hftc
  have hg_cont : ContinuousOn (fun u : ℝ ↦ g (z₀ + (u : ℂ) * w) * w) (Set.Icc 0 1) :=
    (hg.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hseg).mul continuousOn_const
  rw [← hP_int, ← intervalIntegral.integral_sub
    (hg_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    (Continuous.intervalIntegrable (by dsimp only [P]; fun_prop) 0 1)]
  calc ‖∫ u in (0 : ℝ)..1, (g (z₀ + (u : ℂ) * w) * w - P u)‖
      ≤ ∫ u in (0 : ℝ)..1, 8 * M * (u * ‖w‖ / R) ^ 3 * ‖w‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun u hu ↦ ?_)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
        have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
        have hsub : g (z₀ + (u : ℂ) * w) * w - P u =
            (g (z₀ + (u : ℂ) * w) - g z₀ - deriv g z₀ * ((u : ℂ) * w) -
              (2 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * ((u : ℂ) * w) ^ 2) * w := by
          dsimp only [P]; ring
        rw [hsub, norm_mul]
        have huw : ‖(u : ℂ) * w‖ ≤ R / 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg huIcc.1]
          nlinarith [huIcc.2, norm_nonneg w]
        have hrem := norm_taylor3_remainder_le hR hM hg hbd huw
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg huIcc.1] at hrem
        exact mul_le_mul_of_nonneg_right hrem (norm_nonneg w)
    _ = 2 * M * ‖w‖ ^ 4 / R ^ 3 := by
        have hrew (u : ℝ) : 8 * M * (u * ‖w‖ / R) ^ 3 * ‖w‖ =
            (8 * M * ‖w‖ ^ 4 / R ^ 3) * u ^ 3 := by ring
        simp_rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        norm_num; ring

/-- Three-point finite-difference recovery of `deriv g z₀` and `iteratedDeriv 2 g z₀` from
`‖g (z₀ + j h)‖ ≤ ε` (`j = 0, 1, 2`) and global bound `‖g‖ ≤ M` on `Metric.closedBall z₀ R`. -/
theorem norm_deriv_and_iteratedDeriv_two_of_three_points {g : ℂ → ℂ} {z₀ : ℂ} {R M h ε : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hh : 0 < h) (h2h : 2 * h ≤ R / 2)
    (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ R))
    (hbd : ∀ ζ ∈ Metric.closedBall z₀ R, ‖g ζ‖ ≤ M)
    (hpts : ∀ j : Fin 3, ‖g (z₀ + (((j : ℕ) : ℝ) * h : ℝ))‖ ≤ ε) :
    ‖deriv g z₀‖ ≤ 4 * ε / h + 48 * M * h ^ 2 / R ^ 3 ∧
      ‖iteratedDeriv 2 g z₀‖ ≤ 4 * ε / h ^ 2 + 80 * M * h / R ^ 3 := by
  have h0 : ‖g z₀‖ ≤ ε := by simpa using hpts 0
  have h1 : ‖g (z₀ + (h : ℂ))‖ ≤ ε := by simpa using hpts 1
  have h2 : ‖g (z₀ + ((2 * h : ℝ) : ℂ))‖ ≤ ε := by simpa using hpts 2
  set R₁ := g (z₀ + (h : ℂ)) - g z₀ - deriv g z₀ * (h : ℂ) -
    (2 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * (h : ℂ) ^ 2
  set R₂ := g (z₀ + ((2 * h : ℝ) : ℂ)) - g z₀ - deriv g z₀ * ((2 * h : ℝ) : ℂ) -
    (2 : ℂ)⁻¹ * iteratedDeriv 2 g z₀ * ((2 * h : ℝ) : ℂ) ^ 2
  have hR₁ : ‖R₁‖ ≤ 8 * M * (h / R) ^ 3 := by
    have hrem := norm_taylor3_remainder_le hR hM hg hbd (w := (h : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hh.le]; linarith)
    simpa [R₁, Complex.norm_real, Real.norm_of_nonneg hh.le] using hrem
  have hR₂ : ‖R₂‖ ≤ 64 * M * (h / R) ^ 3 := by
    have hrem := norm_taylor3_remainder_le hR hM hg hbd (w := ((2 * h : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact h2h)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hrem
    have heq : 8 * M * (2 * h / R) ^ 3 = 64 * M * (h / R) ^ 3 := by ring
    simpa [R₂, heq] using hrem
  have hid2 : (h : ℂ) ^ 2 * iteratedDeriv 2 g z₀ =
      g (z₀ + ((2 * h : ℝ) : ℂ)) - 2 * g (z₀ + (h : ℂ)) + g z₀ - R₂ + 2 * R₁ := by
    dsimp only [R₁, R₂]; push_cast; ring
  have hid1 : (h : ℂ) * deriv g z₀ =
      -(2 : ℂ)⁻¹ * g (z₀ + ((2 * h : ℝ) : ℂ)) + 2 * g (z₀ + (h : ℂ)) -
        (3 / 2 : ℂ) * g z₀ + (2 : ℂ)⁻¹ * R₂ - 2 * R₁ := by
    dsimp only [R₁, R₂]; push_cast; ring
  constructor
  · have hn1 : h * ‖deriv g z₀‖ ≤ 4 * ε + 48 * M * (h / R) ^ 3 := by
      have hL : h * ‖deriv g z₀‖ = ‖(h : ℂ) * deriv g z₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      rw [hL, hid1]
      have ha := norm_sub_le (-(2 : ℂ)⁻¹ * g (z₀ + ((2 * h : ℝ) : ℂ)) +
        2 * g (z₀ + (h : ℂ)) - (3 / 2 : ℂ) * g z₀ + (2 : ℂ)⁻¹ * R₂) (2 * R₁)
      have hb := norm_add_le (-(2 : ℂ)⁻¹ * g (z₀ + ((2 * h : ℝ) : ℂ)) +
        2 * g (z₀ + (h : ℂ)) - (3 / 2 : ℂ) * g z₀) ((2 : ℂ)⁻¹ * R₂)
      have hc := norm_sub_le (-(2 : ℂ)⁻¹ * g (z₀ + ((2 * h : ℝ) : ℂ)) +
        2 * g (z₀ + (h : ℂ))) ((3 / 2 : ℂ) * g z₀)
      have hd := norm_add_le (-(2 : ℂ)⁻¹ * g (z₀ + ((2 * h : ℝ) : ℂ))) (2 * g (z₀ + (h : ℂ)))
      have hn_half : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num
      have hn_32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      have hn_2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_mul, norm_neg, hn_half, hn_32, hn_2] at ha hb hc hd
      linarith
    calc ‖deriv g z₀‖ ≤ (4 * ε + 48 * M * (h / R) ^ 3) / h := (le_div_iff₀' hh).mpr hn1
      _ = 4 * ε / h + 48 * M * h ^ 2 / R ^ 3 := by field_simp [hh.ne', hR.ne']
  · have hn2 : h ^ 2 * ‖iteratedDeriv 2 g z₀‖ ≤ 4 * ε + 80 * M * (h / R) ^ 3 := by
      have hL : h ^ 2 * ‖iteratedDeriv 2 g z₀‖ = ‖(h : ℂ) ^ 2 * iteratedDeriv 2 g z₀‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
      rw [hL, hid2]
      have ha := norm_add_le
        (g (z₀ + ((2 * h : ℝ) : ℂ)) - 2 * g (z₀ + (h : ℂ)) + g z₀ - R₂) (2 * R₁)
      have hb := norm_sub_le (g (z₀ + ((2 * h : ℝ) : ℂ)) - 2 * g (z₀ + (h : ℂ)) + g z₀) R₂
      have hc := norm_add_le (g (z₀ + ((2 * h : ℝ) : ℂ)) - 2 * g (z₀ + (h : ℂ))) (g z₀)
      have hd := norm_sub_le (g (z₀ + ((2 * h : ℝ) : ℂ))) (2 * g (z₀ + (h : ℂ)))
      have hn_2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [norm_mul, hn_2] at ha hb hc hd
      linarith
    calc ‖iteratedDeriv 2 g z₀‖ ≤ (4 * ε + 80 * M * (h / R) ^ 3) / h ^ 2 :=
        (le_div_iff₀' (sq_pos_of_pos hh)).mpr hn2
      _ = 4 * ε / h ^ 2 + 80 * M * h / R ^ 3 := by field_simp [hh.ne', hR.ne']

/-! ### Ellipse Cauchy Residue and Gauged Johansson Kernel -/

/-- Shared periodic-homotopy invariance lemma: if `∂_r F(r, θ) = ∂_θ G(r, θ)` with
`G(r, π) = G(r, -π)`, then `∫_{-π}^π F(b, θ) dθ = ∫_{-π}^π F(a, θ) dθ`. -/
private lemma periodic_homotopy_const {a b : ℝ} (hab : a ≤ b) {F F' G : ℝ → ℝ → ℂ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hd_r : ∀ r ∈ Set.Ioo a b, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      HasDerivAt (fun u ↦ F u θ) (F' r θ) r)
    (hd_θ : ∀ r ∈ Set.Ioo a b, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      HasDerivAt (fun φ ↦ G r φ) (F' r θ) θ)
    (hper : ∀ r ∈ Set.Ioo a b, G r Real.pi = G r (-Real.pi)) :
    ∫ θ in (-Real.pi)..Real.pi, F b θ = ∫ θ in (-Real.pi)..Real.pi, F a θ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF_cont
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  let I : ℝ → ℂ := fun s ↦ ∫ θ in (-Real.pi)..Real.pi, F s θ
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF_slice (r : ℝ) (hr : r ∈ Set.Icc a b) : ContinuousOn (F r) (Set.Icc (-Real.pi) Real.pi) :=
    hF_cont.comp (f := fun θ : ℝ ↦ (r, θ)) (Continuous.continuousOn (by fun_prop))
      fun θ hθ ↦ ⟨hr, hθ⟩
  have hF'_slice (r : ℝ) (hr : r ∈ Set.Icc a b) :
      ContinuousOn (F' r) (Set.Icc (-Real.pi) Real.pi) :=
    hF'_cont.comp (f := fun θ : ℝ ↦ (r, θ)) (Continuous.continuousOn (by fun_prop))
      fun θ hθ ↦ ⟨hr, hθ⟩
  have hI_d (s : ℝ) (hs : s ∈ Set.Ioo a b) : HasDerivAt I 0 s := by
    have hε : 0 < min (s - a) (b - s) := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    have hsub : Metric.ball s (min (s - a) (b - s)) ⊆ Set.Ioo a b := fun r hr ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      exact ⟨by linarith [min_le_left (s - a) (b - s)], by linarith [min_le_right (s - a) (b - s)]⟩
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ M) (Metric.ball_mem_nhds s hε)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds s hε) fun r hr ↦
        ((hF_slice r (Set.Ioo_subset_Icc_self (hsub hr))).mono
          (by rw [Set.uIoc_of_le hpi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      (((hF_slice s (Set.Ioo_subset_Icc_self hs)).mono
        (by rw [Set.uIcc_of_le hpi])).intervalIntegrable)
      (((hF'_slice s (Set.Ioo_subset_Icc_self hs)).mono
        (by rw [Set.uIoc_of_le hpi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
      (ae_of_all _ fun θ hθ r hr ↦ by
        rw [Set.uIoc_of_le hpi] at hθ
        exact hM (r, θ) ⟨Set.Ioo_subset_Icc_self (hsub hr), Set.Ioc_subset_Icc_self hθ⟩)
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun θ hθ r hr ↦ by
        rw [Set.uIoc_of_le hpi] at hθ
        exact hd_r r (hsub hr) θ (Set.Ioc_subset_Icc_self hθ))
    have hftc : ∫ θ in (-Real.pi)..Real.pi, F' s θ = G s Real.pi - G s (-Real.pi) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ ↦ hd_θ s hs θ (by rwa [Set.uIcc_of_le hpi] at hθ))
        (((hF'_slice s (Set.Ioo_subset_Icc_self hs)).mono
          (by rw [Set.uIcc_of_le hpi])).intervalIntegrable)
    rw [hper s hs, sub_self] at hftc
    have hd := hdom.2
    rwa [hftc] at hd
  have hI_cont : ContinuousOn I (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine intervalIntegral.continuous_of_dominated_interval
      (F := fun s : Set.Icc a b ↦ F s.val) (bound := fun _ ↦ M₀)
      (fun s ↦ ((hF_slice s.val s.property).mono
        (by rw [Set.uIoc_of_le hpi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
      (fun s ↦ ae_of_all _ fun θ hθ ↦ by
        rw [Set.uIoc_of_le hpi] at hθ
        exact hM₀ (s.val, θ) ⟨s.property, Set.Ioc_subset_Icc_self hθ⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ hθ ↦ by
        rw [Set.uIoc_of_le hpi] at hθ
        have hc : ContinuousOn (fun r : ℝ ↦ F r θ) (Set.Icc a b) :=
          hF_cont.comp (f := fun r : ℝ ↦ (r, θ)) (Continuous.continuousOn (by fun_prop))
            fun r hr ↦ ⟨hr, Set.Ioc_subset_Icc_self hθ⟩
        exact continuousOn_iff_continuous_domRestrict.mp hc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hI_cont
    (fun s hs ↦ hI_d s hs) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

private lemma hasDerivAt_ellipse (A B θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (A * Real.cos s : ℝ) + ((B * Real.sin s : ℝ) : ℂ) * Complex.I)
      ((-(A * Real.sin θ) : ℝ) + ((B * Real.cos θ : ℝ) : ℂ) * Complex.I) θ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((A * Real.cos s : ℝ) : ℂ))
      ((-(A * Real.sin θ) : ℝ) : ℂ) θ := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ ((Real.hasDerivAt_cos θ).const_mul A)
    simpa [Function.comp_def, Complex.ofRealCLM_apply, mul_neg] using hd
  have h2 : HasDerivAt (fun s : ℝ ↦ ((B * Real.sin s : ℝ) : ℂ) * Complex.I)
      (((B * Real.cos θ : ℝ) : ℂ) * Complex.I) θ := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
      ((Real.hasDerivAt_sin θ).const_mul B)).mul_const Complex.I
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using hd
  exact h1.fun_add h2

private lemma ellipse_integral_eq_zero_of_holomorphic {A B c : ℝ} (hA : 0 < A) (hAc : A < c)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | z.re < c}) :
    ∫ θ in (-Real.pi)..Real.pi,
        g ((A * Real.cos θ : ℝ) + ((B * Real.sin θ : ℝ) : ℂ) * Complex.I) *
          ((-(A * Real.sin θ) : ℝ) + ((B * Real.cos θ : ℝ) : ℂ) * Complex.I) = 0 := by
  let E : ℝ → ℂ := fun θ ↦ (A * Real.cos θ : ℝ) + ((B * Real.sin θ : ℝ) : ℂ) * Complex.I
  let E' : ℝ → ℂ := fun θ ↦ (-(A * Real.sin θ) : ℝ) + ((B * Real.cos θ : ℝ) : ℂ) * Complex.I
  have hg_an : AnalyticOnNhd ℂ g {z : ℂ | z.re < c} :=
    (Complex.analyticOnNhd_iff_differentiableOn
      (isOpen_lt Complex.continuous_re continuous_const)).mpr hg
  have hmem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) : (s : ℂ) * E θ ∈ {z : ℂ | z.re < c} := by
    change ((s : ℂ) * E θ).re < c
    simp only [E, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    have hcos : A * Real.cos θ ≤ A := by nlinarith [Real.cos_le_one θ]
    have hsA : s * (A * Real.cos θ) ≤ A := by nlinarith [hs.1, hs.2, hcos]
    linarith
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * E p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    Continuous.continuousOn (by dsimp only [E]; fun_prop)
  have h := periodic_homotopy_const zero_le_one
    (F := fun r θ ↦ g ((r : ℂ) * E θ) * ((r : ℂ) * E' θ))
    (F' := fun r θ ↦ deriv g ((r : ℂ) * E θ) * E θ * ((r : ℂ) * E' θ) + g ((r : ℂ) * E θ) * E' θ)
    (G := fun r θ ↦ g ((r : ℂ) * E θ) * E θ)
    ((hg_an.continuousOn.comp hmap fun p hp ↦ hmem p.1 hp.1 p.2).mul
      (Continuous.continuousOn (by dsimp only [E']; fun_prop)))
    ((((hg_an.deriv.continuousOn.comp hmap fun p hp ↦ hmem p.1 hp.1 p.2).mul
      (Continuous.continuousOn (by dsimp only [E]; fun_prop))).mul
      (Continuous.continuousOn (by dsimp only [E']; fun_prop))).add
      ((hg_an.continuousOn.comp hmap fun p hp ↦ hmem p.1 hp.1 p.2).mul
        (Continuous.continuousOn (by dsimp only [E']; fun_prop))))
    (fun r hr θ _ ↦ by
      have hline : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * E θ) (E θ) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (E θ)
      have hf := (hg_an _ (hmem r (Set.Ioo_subset_Icc_self hr) θ)).differentiableAt.hasDerivAt
        |>.hasFDerivAt.restrictScalars ℝ
      have hd1 : HasDerivAt (fun u : ℝ ↦ g ((u : ℂ) * E θ))
          (deriv g ((r : ℂ) * E θ) * E θ) r := by
        simpa [Function.comp_def, mul_comm] using hf.comp_hasDerivAt r hline
      have hd2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * E' θ) (E' θ) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (E' θ)
      exact hd1.fun_mul hd2)
    (fun r hr θ _ ↦ by
      have hf := (hg_an _ (hmem r (Set.Ioo_subset_Icc_self hr) θ)).differentiableAt.hasDerivAt
        |>.hasFDerivAt.restrictScalars ℝ
      have hd1 : HasDerivAt (fun φ : ℝ ↦ g ((r : ℂ) * E φ))
          (deriv g ((r : ℂ) * E θ) * ((r : ℂ) * E' θ)) θ := by
        simpa [Function.comp_def, E, E', mul_comm] using
          hf.comp_hasDerivAt θ ((hasDerivAt_ellipse A B θ).const_mul (r : ℂ))
      convert hd1.fun_mul (hasDerivAt_ellipse A B θ) using 1; ring)
    (fun r _ ↦ by simp [E])
  simpa [E, E'] using h

private lemma ellipse_ne_ofReal {A B y : ℝ} (hB : 0 < B) (hyL : -A < y) (hyR : y < A) (θ : ℝ) :
    (A * Real.cos θ : ℝ) + ((B * Real.sin θ : ℝ) : ℂ) * Complex.I - (y : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  have hsin : Real.sin θ = 0 := by nlinarith
  have hcos : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hca : (A * Real.cos θ) ^ 2 = A ^ 2 := by rw [mul_pow, hcos, mul_one]
  nlinarith

private lemma ellipse_integral_inv_sub {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hxL : -A < x) (hxR : x < A) :
    ∫ θ in (-Real.pi)..Real.pi,
        ((A * Real.cos θ : ℝ) + ((B * Real.sin θ : ℝ) : ℂ) * Complex.I - (x : ℂ))⁻¹ *
          ((-(A * Real.sin θ) : ℝ) + ((B * Real.cos θ : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let E : ℝ → ℝ → ℂ := fun b θ ↦ (A * Real.cos θ : ℝ) + ((b * Real.sin θ : ℝ) : ℂ) * Complex.I
  let E' : ℝ → ℝ → ℂ := fun b θ ↦ (-(A * Real.sin θ) : ℝ) + ((b * Real.cos θ : ℝ) : ℂ) * Complex.I
  have hstep1 : ∫ θ in (-Real.pi)..Real.pi, (E B θ - (x : ℂ))⁻¹ * E' B θ =
      ∫ θ in (-Real.pi)..Real.pi, (E B θ)⁻¹ * E' B θ := by
    have hdeform (u v : ℝ) (huv : u ≤ v) (hu : -A < u) (hv : v < A) :
        ∫ θ in (-Real.pi)..Real.pi, (E B θ - (v : ℂ))⁻¹ * E' B θ =
          ∫ θ in (-Real.pi)..Real.pi, (E B θ - (u : ℂ))⁻¹ * E' B θ :=
      periodic_homotopy_const huv
        (F := fun r θ ↦ (E B θ - (r : ℂ))⁻¹ * E' B θ)
        (F' := fun r θ ↦ ((E B θ - (r : ℂ)) ^ 2)⁻¹ * E' B θ)
        (G := fun r θ ↦ -(E B θ - (r : ℂ))⁻¹)
        ((ContinuousOn.inv₀ (Continuous.continuousOn (by dsimp only [E]; fun_prop))
          fun p hp ↦ ellipse_ne_ofReal hB (by linarith [hp.1.1]) (by linarith [hp.1.2]) p.2).mul
          (Continuous.continuousOn (by dsimp only [E']; fun_prop)))
        ((ContinuousOn.inv₀ (Continuous.continuousOn (by dsimp only [E]; fun_prop))
          fun p hp ↦ pow_ne_zero 2
            (ellipse_ne_ofReal hB (by linarith [hp.1.1]) (by linarith [hp.1.2]) p.2)).mul
          (Continuous.continuousOn (by dsimp only [E']; fun_prop)))
        (fun r hr θ _ ↦ by
          have hne := ellipse_ne_ofReal (A := A) (B := B) (y := r) hB
            (by linarith [hr.1]) (by linarith [hr.2]) θ
          have hd0 : HasDerivAt (fun s : ℝ ↦ E B θ - (s : ℂ)) (-1) r := by
            simpa using (hasDerivAt_const r (E B θ)).fun_sub (Complex.ofRealCLM.hasDerivAt (x := r))
          convert (hd0.inv hne).mul_const (E' B θ) using 1; field_simp [hne])
        (fun r hr θ _ ↦ by
          have hne := ellipse_ne_ofReal (A := A) (B := B) (y := r) hB
            (by linarith [hr.1]) (by linarith [hr.2]) θ
          convert (((hasDerivAt_ellipse A B θ).sub_const (r : ℂ)).inv hne).neg using 1
          dsimp only [E, E']; field_simp [hne])
        (fun r _ ↦ by simp [E])
    by_cases h0 : 0 ≤ x
    · have h := hdeform 0 x h0 (by linarith) hxR; simpa using h
    · have h := (hdeform x 0 (le_of_not_ge h0) hxL hA).symm; simpa using h
  have hstep2 : ∫ θ in (-Real.pi)..Real.pi, (E B θ)⁻¹ * E' B θ =
      ∫ θ in (-Real.pi)..Real.pi, (E A θ)⁻¹ * E' A θ := by
    have hdeform (b₁ b₂ : ℝ) (h12 : b₁ ≤ b₂) (hb₁ : 0 < b₁) :
        ∫ θ in (-Real.pi)..Real.pi, (E b₂ θ)⁻¹ * E' b₂ θ =
          ∫ θ in (-Real.pi)..Real.pi, (E b₁ θ)⁻¹ * E' b₁ θ :=
      periodic_homotopy_const h12
        (F := fun r θ ↦ (E r θ)⁻¹ * E' r θ)
        (F' := fun r θ ↦
          (Complex.I * (Real.cos θ : ℂ) * E r θ - Complex.I * (Real.sin θ : ℂ) * E' r θ) /
            (E r θ) ^ 2)
        (G := fun r θ ↦ Complex.I * (Real.sin θ : ℂ) / E r θ)
        ((ContinuousOn.inv₀ (Continuous.continuousOn (by dsimp only [E]; fun_prop))
          fun p hp ↦ by
            have h := ellipse_ne_ofReal (A := A) (B := p.1) (y := 0)
              (by linarith [hp.1.1]) (by linarith) hA p.2
            simpa [E] using h).mul
          (Continuous.continuousOn (by dsimp only [E']; fun_prop)))
        ((Continuous.continuousOn (by dsimp only [E, E']; fun_prop)).div
          (Continuous.continuousOn (by dsimp only [E]; fun_prop))
          fun p hp ↦ pow_ne_zero 2 (by
            have h := ellipse_ne_ofReal (A := A) (B := p.1) (y := 0)
              (by linarith [hp.1.1]) (by linarith) hA p.2
            simpa [E] using h))
        (fun r hr θ _ ↦ by
          have hne : E r θ ≠ 0 := by
            have h := ellipse_ne_ofReal (A := A) (B := r) (y := 0)
              (by linarith [hr.1]) (by linarith) hA θ
            simpa [E] using h
          have hdE : HasDerivAt (fun u : ℝ ↦ E u θ) (Complex.I * (Real.sin θ : ℂ)) r := by
            have h1 := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
              (Real.sin θ : ℂ)).mul_const Complex.I
            have h2 := (hasDerivAt_const r ((A * Real.cos θ : ℝ) : ℂ)).fun_add h1
            have hfn : (fun u : ℝ ↦ E u θ) = fun u : ℝ ↦ ((A * Real.cos θ : ℝ) : ℂ) +
                ((u : ℂ) * (Real.sin θ : ℂ)) * Complex.I := funext fun u ↦ by simp [E]
            rw [hfn]
            simpa [Complex.ofRealCLM_apply, mul_comm, mul_left_comm, mul_assoc] using h2
          have hdE' : HasDerivAt (fun u : ℝ ↦ E' u θ) (Complex.I * (Real.cos θ : ℂ)) r := by
            have h1 := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const
              (Real.cos θ : ℂ)).mul_const Complex.I
            have h2 := (hasDerivAt_const r ((-(A * Real.sin θ) : ℝ) : ℂ)).fun_add h1
            have hfn : (fun u : ℝ ↦ E' u θ) = fun u : ℝ ↦ ((-(A * Real.sin θ) : ℝ) : ℂ) +
                ((u : ℂ) * (Real.cos θ : ℂ)) * Complex.I := funext fun u ↦ by simp [E']
            rw [hfn]
            simpa [Complex.ofRealCLM_apply, mul_comm, mul_left_comm, mul_assoc] using h2
          convert (hdE.inv hne).fun_mul hdE' using 1
          simp only [Pi.inv_apply]; field_simp [hne]; ring)
        (fun r hr θ _ ↦ by
          have hne : E r θ ≠ 0 := by
            have h := ellipse_ne_ofReal (A := A) (B := r) (y := 0)
              (by linarith [hr.1]) (by linarith) hA θ
            simpa [E] using h
          have hsin_d : HasDerivAt (fun s : ℝ ↦ Complex.I * (Real.sin s : ℂ))
              (Complex.I * (Real.cos θ : ℂ)) θ :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).const_mul
              Complex.I
          convert hsin_d.fun_div (hasDerivAt_ellipse A r θ) hne using 1)
        (fun r _ ↦ by simp [Real.sin_pi])
    rcases le_total A B with hAB | hBA
    · exact hdeform A B hAB hA
    · exact (hdeform B A hBA hB).symm
  rw [hstep1, hstep2]
  have hcircle (θ : ℝ) : (E A θ)⁻¹ * E' A θ = Complex.I := by
    have hne : E A θ ≠ 0 := by
      have h := ellipse_ne_ofReal (A := A) (B := A) (y := 0) hA (by linarith) hA θ
      simpa [E] using h
    rw [inv_mul_eq_iff_eq_mul₀ hne]
    simp only [E, E']; push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hcircle, intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring

private lemma dividedDiff_inv_sub_eq {K : Type*} [Field K] :
    ∀ {N : ℕ}, 0 < N → ∀ {a : Fin N → K}, Function.Injective a → ∀ {z : K},
      (∀ j, z ≠ a j) →
      Lagrange.dividedDiff a (fun x ↦ (z - x)⁻¹) = (∏ j : Fin N, (z - a j))⁻¹ := by
  intro N hN; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction m with
  | zero => intro a _ z _; simp [Lagrange.dividedDiff_apply]
  | succ m ih =>
    intro a ha z hz
    have hstep := Lagrange.sub_mul_dividedDiff_tail_init ha (fun x ↦ (z - x)⁻¹)
    have ht := ih (Nat.succ_pos m) (a := Fin.tail a) (ha.comp (Fin.succ_injective _))
      (fun j ↦ hz j.succ)
    have hi := ih (Nat.succ_pos m) (a := Fin.init a) (ha.comp (Fin.castSucc_injective _))
      (fun j ↦ hz j.castSucc)
    rw [ht, hi] at hstep
    have h1 : (∏ j : Fin (m + 1), (z - Fin.tail a j))⁻¹ =
        (z - a 0) * (∏ j : Fin (m + 2), (z - a j))⁻¹ := by
      simp only [Fin.tail]
      rw [eq_comm, Fin.prod_univ_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hz 0)), one_mul]
    have h2 : (∏ j : Fin (m + 1), (z - Fin.init a j))⁻¹ =
        (z - a (Fin.last (m + 1))) * (∏ j : Fin (m + 2), (z - a j))⁻¹ := by
      simp only [Fin.init]
      rw [eq_comm, Fin.prod_univ_castSucc (n := m + 1), mul_inv,
        mul_comm _ (z - a (Fin.last (m + 1)))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hz (Fin.last (m + 1)))), one_mul]
    refine mul_left_cancel₀ (sub_ne_zero.mpr (ha.ne Fin.last_pos.ne')) (hstep.trans ?_)
    rw [h1, h2]; ring

/-- **Cauchy residue theorem on an ellipse**: for `A, B > 0`, `A < c`, injective
`a : Fin N → (-A, A)`, and `g` holomorphic on `{z | z.re < c}`,
`(2πi)⁻¹ ∫_{-π}^π (g(E(θ)) / ∏_m (E(θ) - a_m)) * E'(θ) dθ = ∑_j g(a_j) / ∏_{m ≠ j} (a_j - a_m)`. -/
theorem ellipse_cauchy_residue {N : ℕ} (hN : 0 < N) {A B c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAc : A < c) {a : Fin N → ℝ} (ha : Function.Injective a)
    (haL : ∀ j, -A < a j) (haR : ∀ j, a j < A)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {z : ℂ | z.re < c}) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          (g ((A * Real.cos θ : ℝ) + ((B * Real.sin θ : ℝ) : ℂ) * Complex.I) /
              ∏ m : Fin N, ((A * Real.cos θ : ℝ) +
                ((B * Real.sin θ : ℝ) : ℂ) * Complex.I - (a m : ℂ))) *
            ((-(A * Real.sin θ) : ℝ) + ((B * Real.cos θ : ℝ) : ℂ) * Complex.I) =
      ∑ j : Fin N, g (a j : ℂ) / ∏ m ∈ Finset.univ.erase j, ((a j : ℂ) - (a m : ℂ)) := by
  let E : ℝ → ℂ := fun θ ↦ (A * Real.cos θ : ℝ) + ((B * Real.sin θ : ℝ) : ℂ) * Complex.I
  let E' : ℝ → ℂ := fun θ ↦ (-(A * Real.sin θ) : ℝ) + ((B * Real.cos θ : ℝ) : ℂ) * Complex.I
  have hE_ne (θ : ℝ) (j : Fin N) : E θ ≠ (a j : ℂ) :=
    sub_ne_zero.mp (ellipse_ne_ofReal hB (haL j) (haR j) θ)
  have hE_mem (θ : ℝ) : E θ ∈ {z : ℂ | z.re < c} := by
    change (E θ).re < c
    simp only [E, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    nlinarith [Real.cos_le_one θ]
  have hsingle (j : Fin N) :
      ∫ θ in (-Real.pi)..Real.pi, (g (E θ) / (E θ - (a j : ℂ))) * E' θ =
        2 * (Real.pi : ℂ) * Complex.I * g (a j : ℂ) := by
    have hmem_aj : {z : ℂ | z.re < c} ∈ 𝓝 (a j : ℂ) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (by change ((a j : ℂ)).re < c; simp; linarith [haR j])
    have hdslope_diff : DifferentiableOn ℂ (dslope g (a j : ℂ)) {z : ℂ | z.re < c} :=
      (Complex.differentiableOn_dslope hmem_aj).mpr hg
    have hsplit (θ : ℝ) : (g (E θ) / (E θ - (a j : ℂ))) * E' θ =
        dslope g (a j : ℂ) (E θ) * E' θ + g (a j : ℂ) * ((E θ - (a j : ℂ))⁻¹ * E' θ) := by
      have hne := hE_ne θ j
      simp only [dslope_of_ne _ hne, slope_def_field]
      have hsub := sub_ne_zero.mpr hne; field_simp [hsub]; ring
    simp_rw [hsplit]
    have hc1 : Continuous fun θ : ℝ ↦ dslope g (a j : ℂ) (E θ) * E' θ :=
      (hdslope_diff.continuousOn.comp_continuous (by dsimp only [E]; fun_prop) hE_mem).mul
        (by dsimp only [E']; fun_prop)
    have hc2 : Continuous fun θ : ℝ ↦ g (a j : ℂ) * ((E θ - (a j : ℂ))⁻¹ * E' θ) :=
      continuous_const.mul ((Continuous.inv₀ (by dsimp only [E]; fun_prop)
        fun θ ↦ sub_ne_zero.mpr (hE_ne θ j)).mul (by dsimp only [E']; fun_prop))
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ellipse_integral_eq_zero_of_holomorphic hA hAc hdslope_diff, zero_add,
      intervalIntegral.integral_const_mul, ellipse_integral_inv_sub hA hB (haL j) (haR j)]
    ring
  have hpf (θ : ℝ) : (g (E θ) / ∏ m : Fin N, (E θ - (a m : ℂ))) * E' θ =
      ∑ j : Fin N, (∏ m ∈ Finset.univ.erase j, ((a j : ℂ) - (a m : ℂ)))⁻¹ *
        ((g (E θ) / (E θ - (a j : ℂ))) * E' θ) := by
    have hdd := dividedDiff_inv_sub_eq hN (a := fun m : Fin N ↦ (a m : ℂ))
      (Complex.ofReal_injective.comp ha) (hE_ne θ)
    rw [div_eq_mul_inv, ← hdd, Lagrange.dividedDiff_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_inv_distrib, div_eq_mul_inv]; ring
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpf θ, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, hsingle]
    rw [Finset.mul_sum]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv]; field_simp [h2pi]
  · intro j _
    refine (Continuous.mul continuous_const (((hg.continuousOn.comp_continuous
      (by dsimp only [E]; fun_prop) hE_mem).div (by dsimp only [E]; fun_prop)
      fun θ ↦ sub_ne_zero.mpr (hE_ne θ j)).mul
      (by dsimp only [E']; fun_prop))).intervalIntegrable _ _

private lemma integrable_one_add_abs_pow_exp_neg_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ m * Real.exp (-b * y ^ 2)) volume := by
  have hpoly (y : ℝ) : (1 + |y|) ^ m * Real.exp (-b * y ^ 2) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (|y| ^ k * Real.exp (-b * y ^ 2)) := by
    rw [add_comm 1 |y|, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp; ring
  simp_rw [hpoly]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hk : Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-b * y ^ 2)) volume := by
    have h0 := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
    refine h0.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow,
      abs_of_pos (Real.exp_pos _), neg_mul]
  exact hk.const_mul _

private lemma norm_exp_mul_poly_le {b v R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) (S : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (-R) R, ∀ y : ℝ,
      ‖Complex.exp ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          S.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * ((1 + |y|) ^ S.natDegree * Real.exp (-b * y ^ 2)) := by
  refine ⟨Real.exp (b * (R + |v|) ^ 2) *
      (∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖) * (1 + R) ^ S.natDegree,
    by positivity, fun x hx y ↦ ?_⟩
  have hre : ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2).re =
      b * (x - v) ^ 2 - b * y ^ 2 := by rw [sq]; simp [Complex.mul_re, Complex.mul_im]; ring
  rw [norm_mul, Complex.norm_exp, hre, sub_eq_add_neg, Real.exp_add]
  have hxv : (x - v) ^ 2 ≤ (R + |v|) ^ 2 := by
    have : |x - v| ≤ R + |v| := (abs_sub x v).trans (by linarith [abs_le.mpr hx])
    nlinarith [sq_abs (x - v), abs_nonneg (x - v)]
  have hS : ‖S.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖) * (1 + R) ^ S.natDegree *
        (1 + |y|) ^ S.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * ((x : ℂ) + (y : ℂ) * Complex.I) ^ k‖
        ≤ ∑ k ∈ Finset.range (S.natDegree + 1),
            ‖S.coeff k‖ * ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ k := by
          simpa only [norm_mul, norm_pow] using
            norm_sum_le (Finset.range (S.natDegree + 1))
              (fun k ↦ S.coeff k * ((x : ℂ) + (y : ℂ) * Complex.I) ^ k)
      _ ≤ ∑ k ∈ Finset.range (S.natDegree + 1),
            ‖S.coeff k‖ * ((1 + R) * (1 + |y|)) ^ S.natDegree := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h1 := norm_add_le (x : ℂ) ((y : ℂ) * Complex.I)
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one] at h1
          have hxy : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ (1 + R) * (1 + |y|) := by
            nlinarith [abs_le.mpr hx, abs_nonneg y]
          exact (pow_le_pow_left₀ (norm_nonneg _) hxy k).trans
            (pow_le_pow_right₀ (by nlinarith [abs_nonneg y])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = _ := by rw [← Finset.sum_mul, mul_pow]; ring
  have hexp : Real.exp (b * (x - v) ^ 2) * Real.exp (-(b * y ^ 2)) ≤
      Real.exp (b * (R + |v|) ^ 2) * Real.exp (-b * y ^ 2) := by
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)
  exact (mul_le_mul hexp hS (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_exp_mul_poly {b : ℝ} (hb : 0 < b) (v x : ℝ) (S : Polynomial ℂ) :
    Integrable (fun y : ℝ ↦
      Complex.exp ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
        S.eval ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
  obtain ⟨C, _, hC⟩ := norm_exp_mul_poly_le (v := v) hb (abs_nonneg x) S
  exact ((integrable_one_add_abs_pow_exp_neg_sq hb S.natDegree).const_mul C).mono' (by fun_prop)
    (ae_of_all _ fun y ↦ hC x ⟨neg_abs_le x, le_abs_self x⟩ y)

/-- Vertical contour shift of `exp(b (w - v)²) P(w)` from `Re w = c` to `Re w = v` for any
polynomial `P : Polynomial ℂ` and `b > 0`. -/
private lemma integral_vertical_shift_poly_gaussian {b : ℝ} (hb : 0 < b) (v c : ℝ)
    (P : Polynomial ℂ) :
    ∫ y : ℝ, Complex.exp ((b : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
        P.eval ((c : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, Complex.exp (-(b : ℂ) * (y : ℂ) ^ 2) * P.eval ((v : ℂ) + (y : ℂ) * Complex.I) := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp ((b : ℂ) * (w - (v : ℂ)) ^ 2) * P.eval w
  let Q : Polynomial ℂ :=
    Polynomial.C (2 * (b : ℂ)) * (Polynomial.X - Polynomial.C (v : ℂ)) * P + P.derivative
  have hf_deriv (w : ℂ) :
      HasDerivAt f (Complex.exp ((b : ℂ) * (w - (v : ℂ)) ^ 2) * Q.eval w) w := by
    have hsq : HasDerivAt (fun z : ℂ ↦ (b : ℂ) * (z - (v : ℂ)) ^ 2)
        (2 * (b : ℂ) * (w - (v : ℂ))) w := by
      convert (((hasDerivAt_id' w).sub_const (v : ℂ)).fun_pow 2).const_mul (b : ℂ) using 1; ring
    convert hsq.cexp.fun_mul (Polynomial.hasDerivAt P w) using 1; simp [Q]; ring
  have hderiv0 (x₀ : ℝ) :
      HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ, f ((x : ℂ) + (y : ℂ) * Complex.I)) 0 x₀ := by
    obtain ⟨C, _, hC⟩ := norm_exp_mul_poly_le (v := v) hb (by positivity : 0 ≤ |x₀| + 1) Q
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I))
      (F' := fun x y : ℝ ↦
        Complex.exp ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          Q.eval ((x : ℂ) + (y : ℂ) * Complex.I))
      (bound := fun y : ℝ ↦ C * ((1 + |y|) ^ Q.natDegree * Real.exp (-b * y ^ 2)))
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (integrable_exp_mul_poly hb v x P).aestronglyMeasurable)
      (integrable_exp_mul_poly hb v x₀ P) (integrable_exp_mul_poly hb v x₀ Q).aestronglyMeasurable
      (ae_of_all _ fun y x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
        exact hC x ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩ y)
      ((integrable_one_add_abs_pow_exp_neg_sq hb Q.natDegree).const_mul C)
      (ae_of_all _ fun y x _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
        simpa [Function.comp_def] using
          (hf_deriv ((x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
            |>.comp_hasDerivAt x hline)
    have hzero : ∫ y : ℝ, Complex.exp ((b : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
        Q.eval ((x₀ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
      have hI : ∫ y : ℝ, Complex.I *
          (Complex.exp ((b : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
            Q.eval ((x₀ : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable
          (f := fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
          (fun y ↦ by
            have hline : HasDerivAt (fun s : ℝ ↦ (x₀ : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
              simpa using (hasDerivAt_const y (x₀ : ℂ)).fun_add
                ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
            have h := (hf_deriv ((x₀ : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ
              |>.comp_hasDerivAt y hline
            simpa [Function.comp_def, mul_comm Complex.I] using h)
          ((integrable_exp_mul_poly hb v x₀ Q).const_mul Complex.I)
          (integrable_exp_mul_poly hb v x₀ P)
      rw [integral_const_mul] at hI
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    have hd := hdom.2
    rwa [hzero] at hd
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hderiv0 x).differentiableAt)
    (fun x ↦ (hderiv0 x).deriv) c v
  refine hconst.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only [f]; congr 2; ring_nf; rw [Complex.I_sq]; ring

/-- **Exact double contour integral representation of `johanssonKernel`** on a Joukowsky ellipse
`z = joukowskyEllipse t α θ` and vertical line `w = c_w + i y`. -/
theorem johanssonKernel_eq_ellipse_contour {N : ℕ} (hN : 0 < N) {t α c_w : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hα : Real.sqrt (1 - t) < α)
    {a : Fin N → ℝ} (ha : Function.Injective a)
    (haL : ∀ j, -joukowskyA t α < a j) (haR : ∀ j, a j < joukowskyA t α)
    (hAcw : joukowskyA t α < c_w) (u v : ℝ) :
    johanssonKernel t a u v =
      ((N : ℝ) / (2 * Real.pi * t)) *
        (∫ y : ℝ, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
                (((c_w : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2 -
                  (joukowskyEllipse t α θ - (u : ℂ)) ^ 2)) /
                ((c_w : ℂ) + (y : ℂ) * Complex.I - joukowskyEllipse t α θ) *
              (∏ m : Fin N, (((c_w : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) /
                (joukowskyEllipse t α θ - (a m : ℂ)))) *
              ((-(joukowskyA t α * Real.sin θ) : ℝ) +
                ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I)).re := by
  have hb : 0 < (N : ℝ) / (2 * t) := div_pos (Nat.cast_pos.mpr hN) (by positivity)
  have hA : 0 < joukowskyA t α := by
    have hα_pos : 0 < α := lt_of_le_of_lt (Real.sqrt_nonneg _) hα
    rw [joukowskyA_def]; exact add_pos hα_pos (div_pos (by linarith) hα_pos)
  have hB : 0 < joukowskyB t α := by
    have hα_pos : 0 < α := lt_of_le_of_lt (Real.sqrt_nonneg _) hα
    rw [joukowskyB_def, sub_pos, div_lt_iff₀ hα_pos]
    have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (1 - t)]
  let P (j : Fin N) : Polynomial ℂ := ∏ m ∈ Finset.univ.erase j,
    Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (a m : ℂ))
  have hP (j : Fin N) (w : ℂ) : (P j).eval w =
      ∏ m ∈ Finset.univ.erase j, ((w - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
    simp [P, Polynomial.eval_prod, div_eq_inv_mul]
  have hinner (y : ℝ) :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
              (((c_w : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2 -
                (joukowskyEllipse t α θ - (u : ℂ)) ^ 2)) /
              ((c_w : ℂ) + (y : ℂ) * Complex.I - joukowskyEllipse t α θ) *
            (∏ m : Fin N, (((c_w : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) /
              (joukowskyEllipse t α θ - (a m : ℂ)))) *
            ((-(joukowskyA t α * Real.sin θ) : ℝ) +
              ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I) =
      ∑ j : Fin N, Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
        (Complex.exp ((((N : ℝ) / (2 * t) : ℝ) : ℂ) *
            ((c_w : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          (P j).eval ((c_w : ℂ) + (y : ℂ) * Complex.I)) := by
    set w : ℂ := (c_w : ℂ) + (y : ℂ) * Complex.I
    let g : ℂ → ℂ := fun z ↦
      Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - (v : ℂ)) ^ 2 - (z - (u : ℂ)) ^ 2)) /
        (w - z) * ∏ m : Fin N, (w - (a m : ℂ))
    have hg : DifferentiableOn ℂ g {z : ℂ | z.re < c_w} :=
      ((Differentiable.differentiableOn (by fun_prop)).div
        (differentiableOn_const w |>.sub differentiableOn_id) fun z hz h0 ↦ by
          have := congrArg Complex.re (sub_eq_zero.mp h0)
          simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
          exact (lt_irrefl c_w) (this ▸ hz)).mul (differentiableOn_const _)
    have hpt (θ : ℝ) :
        Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
            ((w - (v : ℂ)) ^ 2 - (joukowskyEllipse t α θ - (u : ℂ)) ^ 2)) /
            (w - joukowskyEllipse t α θ) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (joukowskyEllipse t α θ - (a m : ℂ)))) *
          ((-(joukowskyA t α * Real.sin θ) : ℝ) +
            ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I) =
        (g ((joukowskyA t α * Real.cos θ : ℝ) +
              ((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I) /
            ∏ m : Fin N, ((joukowskyA t α * Real.cos θ : ℝ) +
              ((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I - (a m : ℂ))) *
          ((-(joukowskyA t α * Real.sin θ) : ℝ) +
            ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I) := by
      simp only [g, joukowskyEllipse_def, Finset.prod_div_distrib]; ring
    simp_rw [hpt]
    rw [ellipse_cauchy_residue hN hA hB hAcw ha haL haR hg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwaj : w - (a j : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h0)
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      linarith [haR j]
    dsimp only [g]
    rw [hP j w, ← Finset.mul_prod_erase Finset.univ (fun m ↦ w - (a m : ℂ)) (Finset.mem_univ j),
      Finset.prod_div_distrib]
    have hα_c : (((N : ℝ) / (2 * t) : ℝ) : ℂ) = (N : ℂ) / (2 * (t : ℂ)) := by push_cast; ring
    have hexp : Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
        ((w - (v : ℂ)) ^ 2 - ((a j : ℂ) - (u : ℂ)) ^ 2)) =
        Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
          Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * (w - (v : ℂ)) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hα_c, hexp]; field_simp [hwaj]
  simp_rw [hinner]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_exp_mul_poly hb v c_w (P j)).const_mul _]
  simp_rw [integral_const_mul, integral_vertical_shift_poly_gaussian hb v c_w]
  have hconstC : (((N : ℝ) / (2 * Real.pi * t) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) := by
    have hconst : (N : ℝ) / (2 * Real.pi * t) =
        (Real.sqrt (2 * Real.pi * t / N))⁻¹ * (Real.sqrt (2 * Real.pi * t / N))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_div]
    exact_mod_cast hconst
  rw [Complex.re_sum, Finset.mul_sum, johanssonKernel_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgauss (z : ℝ) : ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
      Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (z : ℂ) ^ 2) =
        (gaussianHeatKernel t N z : ℂ) := by
    rw [gaussianHeatKernel_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    congr 1; exact congr_arg Complex.exp (by push_cast; ring)
  have hprod_eq : (((N : ℝ) / (2 * Real.pi * t) : ℝ) : ℂ) *
      (Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
        ∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
          (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I)) =
      (gaussianHeatKernel t N (u - a j) : ℂ) * ((johanssonDualPoly t a j v : ℝ) : ℂ) := by
    rw [johanssonDualPoly_eq_complex ht0 hN a j v, hconstC]
    have h1 : ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
        Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) =
        (gaussianHeatKernel t N (u - a j) : ℂ) := by
      rw [← hgauss (u - a j)]; congr 2; push_cast; ring
    have h2 : ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
        (∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
          (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
          ∏ m ∈ Finset.univ.erase j,
            (((v : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [← mul_assoc, hgauss y, hP j]
    calc ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
          (Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
            ∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
              (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I))
        = (((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
            Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2)) *
          (((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
            ∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
              (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [h1, h2]
  have hre := congrArg Complex.re hprod_eq
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  rw [← johanssonDualPoly_def]
  exact hre.symm

/-- Edge-scaling gauge factor `exp(N^{1/3} u + N^{-1/3} / (2 t) * u²)` cancelling the linear and
quadratic `(u, v)` shift terms in the Johansson contour integral. -/
noncomputable def gaugedFactor (t : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  Real.exp ((N : ℝ) ^ ((1 : ℝ) / 3) * u + (N : ℝ) ^ (-(1 : ℝ) / 3) / (2 * t) * u ^ 2)

/-- Definitional expansion of `ProbabilityTheory.gaugedFactor`. -/
theorem gaugedFactor_def (t : ℝ) (N : ℕ) (u : ℝ) :
    gaugedFactor t N u =
      Real.exp ((N : ℝ) ^ ((1 : ℝ) / 3) * u + (N : ℝ) ^ (-(1 : ℝ) / 3) / (2 * t) * u ^ 2) := (rfl)

/-- At `u = 0`, the diagonal gauge factor equals `1`. -/
@[simp] theorem gaugedFactor_zero (t : ℝ) (N : ℕ) :
    gaugedFactor t N 0 = 1 := by simp [gaugedFactor_def]

/-- Edge-rescaled, diagonally gauged Johansson kernel. -/
noncomputable def gaugedJohanssonKernel (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (u v : ℝ) : ℝ :=
  (N : ℝ) ^ (-(2 : ℝ) / 3) * (gaugedFactor t N u / gaugedFactor t N v) *
    johanssonKernel t a (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * u) (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * v)

/-- Definitional expansion of `ProbabilityTheory.gaugedJohanssonKernel`. -/
theorem gaugedJohanssonKernel_def (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (u v : ℝ) :
    gaugedJohanssonKernel t a u v =
      (N : ℝ) ^ (-(2 : ℝ) / 3) * (gaugedFactor t N u / gaugedFactor t N v) *
        johanssonKernel t a (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * u)
          (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * v) := (rfl)

/-- **Exact rescaling and gauge invariance of every `k × k` Fredholm determinant integral**:
changing variables `x_i = 2 + N^{-2/3} u_i` and conjugating by `gaugedFactor t N` leaves every
`k`-dimensional determinant integral invariant. -/
theorem integral_det_johanssonKernel_eq_gauged {N : ℕ} (hN : 0 < N) (t : ℝ) (a : Fin N → ℝ)
    (k : ℕ) (s : ℝ) :
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s)),
        (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det =
      ∫ u in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s),
        (Matrix.of fun i j : Fin k ↦ gaugedJohanssonKernel t a (u i) (u j)).det := by
  set h : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  have hh : 0 < h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hdet (u : Fin k → ℝ) :
      (Matrix.of fun i j : Fin k ↦ gaugedJohanssonKernel t a (u i) (u j)).det =
        h ^ k * (Matrix.of fun i j : Fin k ↦
          johanssonKernel t a (2 + h * u i) (2 + h * u j)).det := by
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i ↦ gaugedFactor t N (u i))
    let Dinv : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i ↦ (gaugedFactor t N (u i))⁻¹)
    let M : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ johanssonKernel t a (2 + h * u i) (2 + h * u j)
    have hmat : (Matrix.of fun i j : Fin k ↦ gaugedJohanssonKernel t a (u i) (u j)) =
        h • (D * M * Dinv) := by
      ext i j
      simp [gaugedJohanssonKernel_def, h, D, Dinv, M, Matrix.mul_diagonal, Matrix.diagonal_mul,
        div_eq_mul_inv, mul_assoc, mul_comm]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, mul_right_comm, ← Finset.prod_mul_distrib]
    have hprod1 : (∏ i : Fin k, gaugedFactor t N (u i) * (gaugedFactor t N (u i))⁻¹) = 1 :=
      Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (Real.exp_ne_zero _)
    rw [hprod1, one_mul]
  simp_rw [hdet]
  have hshift :
      (∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + h * s)),
          (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det) =
        ∫ y in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (h * s)),
          (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (2 + y i) (2 + y j)).det := by
    rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
      ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
      ← MeasureTheory.integral_add_left_eq_self _ (fun _ : Fin k ↦ (2 : ℝ))]
    congr 1; ext y
    have hmem : ((fun _ : Fin k ↦ (2 : ℝ)) + y) ∈
        Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + h * s)) ↔
        y ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (h * s)) := by
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left, Pi.add_apply]
      exact ⟨fun hy i ↦ by linarith [hy i], fun hy i ↦ by linarith [hy i]⟩
    by_cases hy : y ∈ Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (h * s))
    · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
  rw [hshift]
  have hsmul_set : h • Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s) =
      Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (h * s)) := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hh.ne']
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun hy i ↦ by
        have h1 := mul_lt_mul_of_pos_left (hy i) hh
        rwa [mul_inv_cancel_left₀ hh.ne'] at h1,
      fun hy i ↦ by
        have h1 := mul_lt_mul_of_pos_left (hy i) (inv_pos.mpr hh)
        rwa [inv_mul_cancel_left₀ hh.ne'] at h1⟩
  have hscale := MeasureTheory.Measure.setIntegral_comp_smul_of_pos volume
    (fun y : Fin k → ℝ ↦
      (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (2 + y i) (2 + y j)).det)
    (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi s)) hh
  rw [hsmul_set, Module.finrank_fin_fun] at hscale
  rw [integral_const_mul]
  have h1 := congrArg (h ^ k * ·) hscale
  rw [smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero k hh.ne')] at h1
  exact h1.symm

/-- **Exact gauged ellipse double contour integral** for `gaugedJohanssonKernel t a u v`:
all `(u², v²)` and constant `(u, v)` shift terms cancel algebraically, leaving purely linear
edge couplings `-(N^{1/3} / t) v (w - (2 - t)) + (N^{1/3} / t) u (z - (2 - t))`. -/
theorem gaugedJohanssonKernel_eq_ellipse_contour {N : ℕ} (hN : 0 < N) {t α c_w : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hα : Real.sqrt (1 - t) < α)
    {a : Fin N → ℝ} (ha : Function.Injective a)
    (haL : ∀ j, -joukowskyA t α < a j) (haR : ∀ j, a j < joukowskyA t α)
    (hAcw : joukowskyA t α < c_w) (u v : ℝ) :
    gaugedJohanssonKernel t a u v =
      ((N : ℝ) ^ ((1 : ℝ) / 3) / (2 * Real.pi * t)) *
        (∫ y : ℝ, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
                (((c_w : ℂ) + (y : ℂ) * Complex.I - 2) ^ 2 -
                  (joukowskyEllipse t α θ - 2) ^ 2) -
                (((N : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * (v : ℂ) *
                  ((c_w : ℂ) + (y : ℂ) * Complex.I - ((2 - t : ℝ) : ℂ)) +
                (((N : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * (u : ℂ) *
                  (joukowskyEllipse t α θ - ((2 - t : ℝ) : ℂ))) /
                ((c_w : ℂ) + (y : ℂ) * Complex.I - joukowskyEllipse t α θ) *
              (∏ m : Fin N, (((c_w : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) /
                (joukowskyEllipse t α θ - (a m : ℂ)))) *
              ((-(joukowskyA t α * Real.sin θ) : ℝ) +
                ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I)).re := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set r1 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  set r2 : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
  set r3 : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3)
  have hpow1 : r2 * (N : ℝ) = r1 := by
    dsimp only [r1, r2]; conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]; norm_num
  have hpow2 : (N : ℝ) * r2 = r1 := by rw [mul_comm]; exact hpow1
  have hpow3 : (N : ℝ) * r2 ^ 2 = r3 := by
    dsimp only [r2, r3] at *; rw [sq, ← mul_assoc, hpow2, ← Real.rpow_add hNpos]; norm_num
  set gR : ℝ := gaugedFactor t N u / gaugedFactor t N v
  have hgR_eq : (gR : ℂ) =
      Complex.exp (((r1 * (u - v) + r3 / (2 * t) * (u ^ 2 - v ^ 2) : ℝ) : ℂ)) := by
    dsimp only [gR]; rw [gaugedFactor_def, gaugedFactor_def, ← Real.exp_sub, Complex.ofReal_exp]
    congr 1; exact_mod_cast (by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 3) = r1 := rfl
      have h3 : (N : ℝ) ^ (((Rat.divInt (Int.negSucc 0) 3 : ℚ) : ℝ)) = r3 := by
        dsimp only [r3]; congr 1; rw [Rat.cast_divInt]; norm_num
      rw [h1, h3]; ring)
  rw [gaugedJohanssonKernel_def,
    johanssonKernel_eq_ellipse_contour hN ht0 ht1 hα ha haL haR hAcw]
  have hpre : r2 * gR * ((N : ℝ) / (2 * Real.pi * t)) = (r1 / (2 * Real.pi * t)) * gR := by
    calc r2 * gR * ((N : ℝ) / (2 * Real.pi * t))
        = (r2 * (N : ℝ)) / (2 * Real.pi * t) * gR := by ring
      _ = _ := by rw [hpow1]
  rw [← mul_assoc, hpre, mul_assoc]
  congr 1
  set I : ℂ := ∫ y : ℝ, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
          (((c_w : ℂ) + (y : ℂ) * Complex.I - ((2 + r2 * v : ℝ) : ℂ)) ^ 2 -
            (joukowskyEllipse t α θ - ((2 + r2 * u : ℝ) : ℂ)) ^ 2)) /
          ((c_w : ℂ) + (y : ℂ) * Complex.I - joukowskyEllipse t α θ) *
        (∏ m : Fin N, (((c_w : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) /
          (joukowskyEllipse t α θ - (a m : ℂ)))) *
        ((-(joukowskyA t α * Real.sin θ) : ℝ) +
          ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I)
  rw [show gR * I.re = ((gR : ℂ) * I).re from (Complex.re_ofReal_mul gR I).symm]
  dsimp only [I]
  rw [← integral_const_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← mul_assoc, mul_comm (gR : ℂ), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set w : ℂ := (c_w : ℂ) + (y : ℂ) * Complex.I
  set z : ℂ := joukowskyEllipse t α θ
  have hexp : (gR : ℂ) * Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
        ((w - ((2 + r2 * v : ℝ) : ℂ)) ^ 2 - (z - ((2 + r2 * u : ℝ) : ℂ)) ^ 2)) =
      Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
          ((r1 / t : ℝ) : ℂ) * (v : ℂ) * (w - ((2 - t : ℝ) : ℂ)) +
          ((r1 / t : ℝ) : ℂ) * (u : ℂ) * (z - ((2 - t : ℝ) : ℂ))) := by
    rw [hgR_eq, ← Complex.exp_add]; congr 1
    have hp2 : (N : ℂ) * (r2 : ℂ) = (r1 : ℂ) := by exact_mod_cast hpow2
    have hp3 : (N : ℂ) * (r2 : ℂ) ^ 2 = (r3 : ℂ) := by exact_mod_cast hpow3
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    push_cast
    field_simp [htc]
    linear_combination
      (2 * (u : ℂ) * (z - 2) - 2 * (v : ℂ) * (w - 2)) * hp2 +
      ((v : ℂ) ^ 2 - (u : ℂ) ^ 2) * hp3
  calc (gR : ℂ) * (Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
            ((w - ((2 + r2 * v : ℝ) : ℂ)) ^ 2 - (z - ((2 + r2 * u : ℝ) : ℂ)) ^ 2)) / (w - z) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) *
          ((-(joukowskyA t α * Real.sin θ) : ℝ) +
            ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I))
      = ((gR : ℂ) * Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
            ((w - ((2 + r2 * v : ℝ) : ℂ)) ^ 2 - (z - ((2 + r2 * u : ℝ) : ℂ)) ^ 2))) / (w - z) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) *
          ((-(joukowskyA t α * Real.sin θ) : ℝ) +
            ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I) := by ring
    _ = _ := by rw [hexp]

/-! ### Section 6: Compact Exterior Domain and Cauchy Transform Separation -/

/-- Explicit compact exterior domain separated from `[-2 √(1 - t), 2 √(1 - t)]` by `t² / 32`
and bounded by `4 / t + 4`. -/
def exteriorCompact (t : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ 4 / t + 4 ∧
    ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      t ^ 2 / 32 ≤ ‖z - (x : ℂ)‖}

/-- Definitional expansion of `ProbabilityTheory.exteriorCompact`. -/
theorem exteriorCompact_def (t : ℝ) :
    exteriorCompact t =
      {z : ℂ | ‖z‖ ≤ 4 / t + 4 ∧
        ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
          t ^ 2 / 32 ≤ ‖z - (x : ℂ)‖} := (rfl)

/-- `exteriorCompact t` is compact for every `t : ℝ`. -/
theorem isCompact_exteriorCompact (t : ℝ) : IsCompact (exteriorCompact t) := by
  have hsub : exteriorCompact t ⊆ Metric.closedBall (0 : ℂ) (4 / t + 4) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz.1
  have hclosed : IsClosed (exteriorCompact t) := by
    rw [exteriorCompact_def, Set.ofPred_and]
    refine (isClosed_le (continuous_norm (E := ℂ)) continuous_const).inter ?_
    have heq : {z : ℂ | ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
          t ^ 2 / 32 ≤ ‖z - (x : ℂ)‖} =
        ⋂ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
          {z : ℂ | t ^ 2 / 32 ≤ ‖z - (x : ℂ)‖} := by ext z; simp
    rw [heq]
    exact isClosed_biInter fun x _ ↦
      isClosed_le continuous_const
        ((continuous_norm (E := ℂ)).comp (continuous_id.sub continuous_const))
  exact (isCompact_closedBall (0 : ℂ) (4 / t + 4)).of_isClosed_subset hclosed hsub

/-- Lower bound `t² / 4 ≤ (2 - t) - 2 √(1 - t)` on the gap from the saddle to the edge. -/
theorem two_sub_t_sub_two_sqrt_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t ^ 2 / 4 ≤ (2 - t) - 2 * Real.sqrt (1 - t) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hsq : Real.sqrt (1 - t) ≤ 1 - t / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hid : (2 - t) - 2 * Real.sqrt (1 - t) = (1 - Real.sqrt (1 - t)) ^ 2 := by
    nlinarith [Real.sq_sqrt h1t]
  rw [hid]; nlinarith

/-- For `t ∈ (0, 1/8]`, the closed ball `Metric.closedBall (2 - t) (t² / 8)` lies inside
`exteriorCompact t`. -/
theorem closedBall_saddle_subset_exteriorCompact {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8) :
    Metric.closedBall ((2 - t : ℝ) : ℂ) (t ^ 2 / 8) ⊆ exteriorCompact t := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have htri := norm_le_norm_sub_add z ((2 - t : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
    have h4t : (0 : ℝ) < 4 / t := div_pos (by norm_num) ht0
    nlinarith
  · have hgap := two_sub_t_sub_two_sqrt_ge ht0 (by linarith)
    have hdx_nn : 0 ≤ (2 - t) - x := by nlinarith [hx.2, sq_nonneg t]
    have hdx : t ^ 2 / 4 ≤ ‖((2 - t : ℝ) : ℂ) - (x : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdx_nn]
      linarith [hx.2]
    have htri := norm_add_le (z - (x : ℂ)) (((2 - t : ℝ) : ℂ) - z)
    have hsum : (z - (x : ℂ)) + (((2 - t : ℝ) : ℂ) - z) = ((2 - t : ℝ) : ℂ) - (x : ℂ) := by ring
    rw [hsum, norm_sub_rev ((2 - t : ℝ) : ℂ) z] at htri
    nlinarith [sq_nonneg t]

/-- For `t ∈ (0, 1/8]` and `α ∈ [1 - t/4, 1]`, the Joukowsky ellipse lies in `exteriorCompact t`. -/
theorem joukowskyEllipse_mem_exteriorCompact {t α : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (hα_lo : 1 - t / 4 ≤ α) (hα_hi : α ≤ 1) (θ : ℝ) :
    joukowskyEllipse t α θ ∈ exteriorCompact t := by
  have hα_pos : 0 < α := by linarith
  have hsq : Real.sqrt (1 - t) < α := by
    have hlt : Real.sqrt (1 - t) < 1 - t / 2 := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  have hA_le : joukowskyA t α ≤ 2 := by
    rw [joukowskyA_def, ← sub_nonpos]
    have h1 : α + (1 - t) / α - 2 = ((α - 1) ^ 2 - t) / α := by field_simp [hα_pos.ne']; ring
    rw [h1]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hα_pos.le
  have hB_le : joukowskyB t α ≤ 2 := by
    rw [joukowskyB_def]; have : 0 ≤ (1 - t) / α := div_nonneg (by linarith) hα_pos.le; linarith
  have hA_pos : 0 < joukowskyA t α := by
    rw [joukowskyA_def]; exact add_pos hα_pos (div_pos (by linarith) hα_pos)
  have hB_pos : 0 < joukowskyB t α := by
    rw [joukowskyB_def, sub_pos, div_lt_iff₀ hα_pos]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), Real.sqrt_nonneg (1 - t)]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have htri : ‖joukowskyEllipse t α θ‖ ≤
        |joukowskyA t α * Real.cos θ| + |joukowskyB t α * Real.sin θ| := by
      rw [joukowskyEllipse_def]
      calc ‖((joukowskyA t α * Real.cos θ : ℝ) : ℂ) +
              ((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((joukowskyA t α * Real.cos θ : ℝ) : ℂ)‖ +
              ‖((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |joukowskyA t α * Real.cos θ| + |joukowskyB t α * Real.sin θ| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hc : |joukowskyA t α * Real.cos θ| ≤ 2 := by
      rw [abs_mul, abs_of_pos hA_pos]; nlinarith [Real.abs_cos_le_one θ]
    have hs : |joukowskyB t α * Real.sin θ| ≤ 2 := by
      rw [abs_mul, abs_of_pos hB_pos]; nlinarith [Real.abs_sin_le_one θ]
    have h4t : (0 : ℝ) < 4 / t := div_pos (by norm_num) ht0
    linarith
  · have h1 := joukowskyA_sub_two_sqrt_ge ht0 ht1 hα_lo hα_hi
    have h2 := norm_joukowskyEllipse_sub_ofReal_ge (by linarith) hsq θ hx
    nlinarith [sq_nonneg t]

/-- For `t ∈ (0, 1/8]`, `c_w ∈ [2 - t, 2]`, and `|y| ≤ √(2 t)`, the vertical contour point
`c_w + i y` lies in `exteriorCompact t`. -/
theorem vertical_mem_exteriorCompact {t c_w y : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (hcw_lo : 2 - t ≤ c_w) (hcw_hi : c_w ≤ 2) (hy : |y| ≤ Real.sqrt (2 * t)) :
    (c_w : ℂ) + (y : ℂ) * Complex.I ∈ exteriorCompact t := by
  have hysq : |y| ≤ 1 := hy.trans (by rw [Real.sqrt_le_one]; linarith)
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have htri := norm_add_le (c_w : ℂ) ((y : ℂ) * Complex.I)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at htri
    have h4t : (0 : ℝ) < 4 / t := div_pos (by norm_num) ht0
    linarith
  · have hgap := two_sub_t_sub_two_sqrt_ge ht0 (by linarith)
    have hre : c_w - x ≤ ‖((c_w : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ)‖ := by
      calc c_w - x = (((c_w : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ)).re := by simp
        _ ≤ ‖((c_w : ℂ) + (y : ℂ) * Complex.I) - (x : ℂ)‖ := Complex.re_le_norm _
    nlinarith [hx.2, sq_nonneg t]

/-- Real points `u ∈ [2 √(1 - t) + t² / 32, 2]` lie in `exteriorCompact t`. -/
theorem real_mem_exteriorCompact {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (hu_lo : 2 * Real.sqrt (1 - t) + t ^ 2 / 32 ≤ u) (hu_hi : u ≤ 2) :
    (u : ℂ) ∈ exteriorCompact t := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [Real.sqrt_nonneg (1 - t)])]
    have h4t : (0 : ℝ) < 4 / t := div_pos (by norm_num) ht0
    linarith
  · rw [← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hx.2, sq_nonneg t])]
    linarith [hx.2]

/-- Separation of any `z ∈ exteriorCompact t` from atoms `a m` supported in
`[-(2 √(1 - t) + t² / 64), 2 √(1 - t) + t² / 64]`. -/
theorem norm_sub_a_ge_of_mem_exteriorCompact {t : ℝ} {N : ℕ} {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {z : ℂ} (hz : z ∈ exteriorCompact t) (m : Fin N) :
    t ^ 2 / 64 ≤ ‖z - (a m : ℂ)‖ := by
  set R₀ := 2 * Real.sqrt (1 - t)
  have hR₀ : 0 ≤ R₀ := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  let x₀ : ℝ := max (-R₀) (min R₀ (a m))
  have hx₀ : x₀ ∈ Set.Icc (-R₀) R₀ :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hdist : |a m - x₀| ≤ t ^ 2 / 64 := by
    have hbd := abs_le.mp (ha_supp m)
    dsimp only [x₀]
    rcases le_total (a m) R₀ with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (-R₀) (a m) with h2 | h2
      · rw [max_eq_right h2, sub_self, abs_zero]; positivity
      · rw [max_eq_left h2, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hzx := hz.2 x₀ hx₀
  have htri := norm_add_le (z - (a m : ℂ)) ((a m : ℂ) - (x₀ : ℂ))
  have hsum : (z - (a m : ℂ)) + ((a m : ℂ) - (x₀ : ℂ)) = z - (x₀ : ℂ) := by ring
  rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
  linarith

/-- Every `z ∈ exteriorCompact t` avoids the scaled semicircle support. -/
theorem ne_ofReal_of_mem_exteriorCompact {t : ℝ} (ht0 : 0 < t)
    {z : ℂ} (hz : z ∈ exteriorCompact t) :
    ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), z ≠ (x : ℂ) := by
  intro x hx h
  have hge := hz.2 x hx
  rw [h, sub_self, norm_zero] at hge
  have : (0 : ℝ) < t ^ 2 / 32 := by positivity
  linarith

/-- Uniform bound `‖scaledSemicircleCauchy t z‖ ≤ 32 / t²` on `exteriorCompact t`. -/
theorem norm_scaledSemicircleCauchy_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {z : ℂ} (hz : z ∈ exteriorCompact t) :
    ‖scaledSemicircleCauchy t z‖ ≤ 32 / t ^ 2 := by
  rw [scaledSemicircleCauchy_def]
  set S := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
  have hpos : (0 : ℝ) < t ^ 2 / 32 := by positivity
  have hρ_cont : ContinuousOn (scaledSemicircleDensity t) S := by
    rw [show scaledSemicircleDensity t = fun x ↦
      (2 * Real.pi * (1 - t))⁻¹ * Real.sqrt (4 * (1 - t) - x ^ 2) from
      funext (scaledSemicircleDensity_def t)]
    exact Continuous.continuousOn (by fun_prop)
  calc ‖∫ x in S, (z - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)‖
      ≤ ∫ x in S, ‖(z - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, scaledSemicircleDensity t x * (32 / t ^ 2) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun x hx ↦ ?_
        · refine (ContinuousOn.norm (((continuousOn_const.sub
            Complex.continuous_ofReal.continuousOn).inv₀ fun x hx h ↦
              ne_ofReal_of_mem_exteriorCompact ht0 hz x hx (sub_eq_zero.mp h)).mul
            (Complex.continuous_ofReal.comp_continuousOn hρ_cont))).integrableOn_compact
            isCompact_Icc
        · exact (hρ_cont.mul continuousOn_const).integrableOn_compact isCompact_Icc
        · rw [norm_mul, Complex.norm_real, norm_inv, mul_comm]
          have hnn : 0 ≤ scaledSemicircleDensity t x := by
            rw [scaledSemicircleDensity_def]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          rw [Real.norm_of_nonneg hnn]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          calc ‖z - (x : ℂ)‖⁻¹ ≤ (t ^ 2 / 32)⁻¹ := inv_anti₀ hpos (hz.2 x hx)
            _ = 32 / t ^ 2 := by rw [inv_div]
    _ = 32 / t ^ 2 := by
        rw [integral_mul_const, integral_scaledSemicircleDensity ht1, one_mul]

/-- Uniform Lipschitz bound `5120 / t⁴` for `empiricalCauchy a - scaledSemicircleCauchy t`
on `exteriorCompact t`. -/
theorem norm_sub_empirical_semicircle_lipschitz {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {z w : ℂ} (hz : z ∈ exteriorCompact t) (hw : w ∈ exteriorCompact t) :
    ‖(empiricalCauchy a z - scaledSemicircleCauchy t z) -
        (empiricalCauchy a w - scaledSemicircleCauchy t w)‖ ≤
      (5120 / t ^ 4) * ‖z - w‖ := by
  have hpos64 : (0 : ℝ) < t ^ 2 / 64 := by positivity
  have hpos32 : (0 : ℝ) < t ^ 2 / 32 := by positivity
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hemp : ‖empiricalCauchy a z - empiricalCauchy a w‖ ≤ (4096 / t ^ 4) * ‖z - w‖ := by
    rw [empiricalCauchy_def, empiricalCauchy_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
      norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ m : Fin N, ((z - (a m : ℂ))⁻¹ - (w - (a m : ℂ))⁻¹)‖
        ≤ (N : ℝ)⁻¹ * ∑ m : Fin N, ‖(z - (a m : ℂ))⁻¹ - (w - (a m : ℂ))⁻¹‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _m : Fin N, ((4096 / t ^ 4) * ‖z - w‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          have hzm := norm_sub_a_ge_of_mem_exteriorCompact ha_supp hz m
          have hwm := norm_sub_a_ge_of_mem_exteriorCompact ha_supp hw m
          have hne1 : z - (a m : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hzm; linarith
          have hne2 : w - (a m : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hwm; linarith
          have hdiff : (z - (a m : ℂ))⁻¹ - (w - (a m : ℂ))⁻¹ =
              -(z - w) / ((z - (a m : ℂ)) * (w - (a m : ℂ))) := by field_simp [hne1, hne2]; ring
          rw [hdiff, norm_div, norm_neg, norm_mul, div_eq_mul_inv, mul_comm ‖z - w‖]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hprod : (t ^ 2 / 64) ^ 2 ≤ ‖z - (a m : ℂ)‖ * ‖w - (a m : ℂ)‖ := by
            rw [sq]; exact mul_le_mul hzm hwm hpos64.le (by positivity)
          calc (‖z - (a m : ℂ)‖ * ‖w - (a m : ℂ)‖)⁻¹ ≤ ((t ^ 2 / 64) ^ 2)⁻¹ :=
                inv_anti₀ (sq_pos_of_pos hpos64) hprod
            _ = 4096 / t ^ 4 := by field_simp [ht0.ne']; ring
      _ = (4096 / t ^ 4) * ‖z - w‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hNpos.ne']
  have hsc : ‖scaledSemicircleCauchy t z - scaledSemicircleCauchy t w‖ ≤
      (1024 / t ^ 4) * ‖z - w‖ := by
    set S := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
    have hρ_cont : ContinuousOn (scaledSemicircleDensity t) S := by
      rw [show scaledSemicircleDensity t = fun x ↦
        (2 * Real.pi * (1 - t))⁻¹ * Real.sqrt (4 * (1 - t) - x ^ 2) from
        funext (scaledSemicircleDensity_def t)]
      exact Continuous.continuousOn (by fun_prop)
    have hint (ζ : ℂ) (hζ : ζ ∈ exteriorCompact t) :
        IntegrableOn (fun x : ℝ ↦ (ζ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)) S volume :=
      (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).inv₀ fun x hx h ↦
        ne_ofReal_of_mem_exteriorCompact ht0 hζ x hx (sub_eq_zero.mp h)).mul
        (Complex.continuous_ofReal.comp_continuousOn hρ_cont)).integrableOn_compact isCompact_Icc
    rw [scaledSemicircleCauchy_def, scaledSemicircleCauchy_def,
      ← integral_sub (hint z hz) (hint w hw)]
    calc ‖∫ x in S, ((z - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ) -
            (w - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ))‖
        ≤ ∫ x in S, ‖(z - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ) -
            (w - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in S, scaledSemicircleDensity t x * ((1024 / t ^ 4) * ‖z - w‖) := by
          refine setIntegral_mono_on ((hint z hz).sub (hint w hw)).norm
            ((hρ_cont.mul continuousOn_const).integrableOn_compact isCompact_Icc)
            measurableSet_Icc fun x hx ↦ ?_
          rw [← sub_mul, norm_mul, Complex.norm_real, mul_comm]
          have hnn : 0 ≤ scaledSemicircleDensity t x := by
            rw [scaledSemicircleDensity_def]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          rw [Real.norm_of_nonneg hnn]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          have hzx := hz.2 x hx; have hwx := hw.2 x hx
          have hne1 : z - (x : ℂ) ≠ 0 :=
            sub_ne_zero.mpr (ne_ofReal_of_mem_exteriorCompact ht0 hz x hx)
          have hne2 : w - (x : ℂ) ≠ 0 :=
            sub_ne_zero.mpr (ne_ofReal_of_mem_exteriorCompact ht0 hw x hx)
          have hdiff : (z - (x : ℂ))⁻¹ - (w - (x : ℂ))⁻¹ =
              -(z - w) / ((z - (x : ℂ)) * (w - (x : ℂ))) := by field_simp [hne1, hne2]; ring
          rw [hdiff, norm_div, norm_neg, norm_mul, div_eq_mul_inv, mul_comm ‖z - w‖]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hprod : (t ^ 2 / 32) ^ 2 ≤ ‖z - (x : ℂ)‖ * ‖w - (x : ℂ)‖ := by
            rw [sq]; exact mul_le_mul hzx hwx hpos32.le (by positivity)
          calc (‖z - (x : ℂ)‖ * ‖w - (x : ℂ)‖)⁻¹ ≤ ((t ^ 2 / 32) ^ 2)⁻¹ :=
                inv_anti₀ (sq_pos_of_pos hpos32) hprod
            _ = 1024 / t ^ 4 := by field_simp [ht0.ne']; ring
      _ = (1024 / t ^ 4) * ‖z - w‖ := by
          rw [integral_mul_const, integral_scaledSemicircleDensity ht1, one_mul]
  calc ‖(empiricalCauchy a z - scaledSemicircleCauchy t z) -
          (empiricalCauchy a w - scaledSemicircleCauchy t w)‖
      = ‖(empiricalCauchy a z - empiricalCauchy a w) -
          (scaledSemicircleCauchy t z - scaledSemicircleCauchy t w)‖ := by congr 1; ring
    _ ≤ ‖empiricalCauchy a z - empiricalCauchy a w‖ +
          ‖scaledSemicircleCauchy t z - scaledSemicircleCauchy t w‖ := norm_sub_le _ _
    _ ≤ (5120 / t ^ 4) * ‖z - w‖ := (add_le_add hemp hsc).trans_eq (by ring)

end

end ProbabilityTheory
