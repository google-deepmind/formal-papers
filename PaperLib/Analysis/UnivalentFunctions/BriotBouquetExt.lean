module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExtra
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Miller–Mocanu Briot–Bouquet Differential Subordination

Develops the Miller–Mocanu Briot–Bouquet differential subordination theory on
`Metric.ball (0 : ℂ) 1` using standard Lean axioms:

1. **Briot–Bouquet kernel and closed-form solution**: defines the exponential kernel
   `Complex.briotBouquetExpKernel`, the integral denominator `Complex.briotBouquetDenom`, and the
   closed-form solution `Complex.briotBouquetSolution`, together with their definitional/evaluation
   APIs and positive real-axis integral representations.
2. **Briot–Bouquet differential subordination, best dominant, and uniqueness**: proves
   `Complex.briotBouquet_subordination`, the positive-real-part corollary
   `Complex.re_mul_add_pos_of_briotBouquet_subordination`, best-dominant optimality
   `Complex.briotBouquet_bestDominant`, and solution uniqueness
   `Complex.briotBouquet_solution_eq`.
3. **Witnesses**: verifies the explicit exponential kernel formula for `h z = 1 + z`, the Cayley
   half-plane positive witness (`h z = (1 + z) / (1 - z)` with exact best dominant
   `q z = (1 - z)⁻¹`), and a sharpness witness showing that `0 < (η * h z + μ).re` cannot be
   omitted from `Complex.briotBouquet_subordination`.

## Main declarations

- `Complex.briotBouquetExpKernel`, `Complex.briotBouquetExpKernel_def`,
  `Complex.briotBouquetExpKernel_apply`, `Complex.briotBouquetExpKernel_zero`.
- `Complex.briotBouquetDenom`, `Complex.briotBouquetDenom_def`,
  `Complex.briotBouquetDenom_apply`, `Complex.briotBouquetDenom_zero`.
- `Complex.briotBouquetSolution`, `Complex.briotBouquetSolution_def`,
  `Complex.briotBouquetSolution_apply`, `Complex.briotBouquetSolution_zero`,
  `Complex.briotBouquetSolution_ofReal_pos`, `Complex.briotBouquetSolution_one_ofReal_pos`.
- `Complex.briotBouquet_subordination`, `Complex.re_mul_add_pos_of_briotBouquet_subordination`,
  `Complex.briotBouquet_bestDominant`, `Complex.briotBouquet_solution_eq`.
- Witnesses: `Complex.briotBouquetExpKernel_one_add`,
  `Complex.briotBouquetSolution_cayley_halfPlane`,
  `Complex.not_isSubordinate_briotBouquet_of_re_nonpos`.

## References

* Asena Cetinkaya, Sahsene Altinkaya, *Briot-Bouquet differential subordinations of analytic
  functions involving the Mittag-Leffler function defined in Cardioid domain*, arXiv:2510.23560
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Complex

/-! ### Private complex-power and interval-integral helpers -/

private lemma hasDerivAt_ofReal_cpow_const {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := s) (x := (u : ℂ))
    (Or.inl (by simpa using hu))).hasDerivAt
  exact (h1.scomp u (hasDerivAt_id' u).ofReal_comp).congr_deriv (by simp [smul_eq_mul])

private lemma tendsto_cpow_zero_right {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun u : ℝ ↦ (u : ℂ) ^ s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hc := (Complex.continuous_ofReal_cpow_const hs).continuousAt (x := (0 : ℝ))
  simpa [Complex.zero_cpow hs_ne] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma intervalIntegrable_cpow_sub_one_mul {s : ℂ} (hs : 0 < s.re) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * φ u) volume 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ.norm).bddAbove
  have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (s.re - 1) * M) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).mul_const M
  refine hpow.mono_fun' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1)) (Set.Ioo (0 : ℝ) 1) :=
      fun u hu ↦ (Complex.continuousAt_ofReal_cpow_const u (s - 1)
        (Or.inr hu.1.ne')).continuousWithinAt
    have hmeas_pow : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1))
        (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
    have hmeas_φ : AEStronglyMeasurable φ (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hmeas_pow.mul hmeas_φ
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (hM ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
      (Real.rpow_nonneg hu.1.le _)

private lemma integral_cpow_sub_one_zero_one {s : ℂ} (hs : 0 < s.re) :
    ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (s - 1) = s⁻¹ := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ s / s
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((u : ℂ) ^ (s - 1)) u := fun u hu ↦
    ((hasDerivAt_ofReal_cpow_const hu.1 s).div_const s).congr_deriv
      (by simp [mul_div_cancel_left₀ _ hs_ne])
  have h0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [F] using (tendsto_cpow_zero_right hs).div_const s
  have h1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 s⁻¹) := by
    have hc : ContinuousAt F 1 :=
      (Complex.continuousAt_ofReal_cpow_const 1 s (Or.inr one_ne_zero)).div_const s
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1)) volume 0 1 := by
    simpa using intervalIntegrable_cpow_sub_one_mul hs (φ := fun _ ↦ 1) continuousOn_const
  simpa using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint h0 h1

private lemma cpow_eq_mul_cpow_sub_one {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    x ^ s = x * x ^ (s - 1) := by
  conv_lhs => rw [show s = 1 + (s - 1) by ring]
  rw [cpow_add _ _ hx, cpow_one]

/-! ### Briot–Bouquet Kernel, Denominator, and Closed-Form Solution -/

section BriotBouquet

/-- The Briot–Bouquet exponential kernel $H(z) = z \exp \int_0^z \frac{h(t) - 1}{t}\,dt$,
expressed via `dslope (fun w ↦ h w - 1) 0` to remain globally well-defined at `0`. -/
noncomputable def briotBouquetExpKernel (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * Complex.exp (z * ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * z))

/-- Definitional formula for `Complex.briotBouquetExpKernel`. -/
theorem briotBouquetExpKernel_def (h : ℂ → ℂ) :
    briotBouquetExpKernel h = fun z ↦
      z * Complex.exp (z * ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * z)) := by
  funext z; rw [briotBouquetExpKernel]

/-- Pointwise evaluation formula for `Complex.briotBouquetExpKernel`. -/
@[grind =]
theorem briotBouquetExpKernel_apply (h : ℂ → ℂ) (z : ℂ) :
    briotBouquetExpKernel h z =
      z * Complex.exp (z * ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * z)) := by
  rw [briotBouquetExpKernel_def]

/-- Evaluation at `0`: `briotBouquetExpKernel h 0 = 0`. -/
@[simp]
theorem briotBouquetExpKernel_zero (h : ℂ → ℂ) : briotBouquetExpKernel h 0 = 0 := by
  simp [briotBouquetExpKernel_apply]

/-- The Briot–Bouquet integral denominator
`η * ∫ u in 0..1, u ^ (η + μ - 1) * exp (-η * z * ∫ s in u..1, dslope (h - 1) 0 (s * z))`. -/
noncomputable def briotBouquetDenom (η μ : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  η * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (η + μ - 1) *
    Complex.exp (-η * z * ∫ s in u..1, dslope (fun w ↦ h w - 1) 0 ((s : ℂ) * z))

/-- Definitional formula for `Complex.briotBouquetDenom`. -/
theorem briotBouquetDenom_def (η μ : ℂ) (h : ℂ → ℂ) :
    briotBouquetDenom η μ h = fun z ↦
      η * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (η + μ - 1) *
        Complex.exp (-η * z * ∫ s in u..1, dslope (fun w ↦ h w - 1) 0 ((s : ℂ) * z)) := by
  funext z; rw [briotBouquetDenom]

/-- Pointwise evaluation formula for `Complex.briotBouquetDenom`. -/
@[simp, grind =]
theorem briotBouquetDenom_apply (η μ : ℂ) (h : ℂ → ℂ) (z : ℂ) :
    briotBouquetDenom η μ h z =
      η * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (η + μ - 1) *
        Complex.exp (-η * z * ∫ s in u..1, dslope (fun w ↦ h w - 1) 0 ((s : ℂ) * z)) := by
  rw [briotBouquetDenom_def]

/-- Evaluation at `0`: for `0 < (η + μ).re`, `briotBouquetDenom η μ h 0 = η / (η + μ)`. -/
theorem briotBouquetDenom_zero {η μ : ℂ} (hre : 0 < (η + μ).re) (h : ℂ → ℂ) :
    briotBouquetDenom η μ h 0 = η / (η + μ) := by
  simp only [briotBouquetDenom_apply, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [integral_cpow_sub_one_zero_one hre, div_eq_mul_inv]

/-- The closed-form Briot–Bouquet differential equation solution
`q(z) = (briotBouquetDenom η μ h z)⁻¹ - μ / η`. -/
noncomputable def briotBouquetSolution (η μ : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (briotBouquetDenom η μ h z)⁻¹ - μ / η

/-- Definitional formula for `Complex.briotBouquetSolution`. -/
theorem briotBouquetSolution_def (η μ : ℂ) (h : ℂ → ℂ) :
    briotBouquetSolution η μ h = fun z ↦ (briotBouquetDenom η μ h z)⁻¹ - μ / η := by
  funext z; rw [briotBouquetSolution]

/-- Pointwise evaluation formula for `Complex.briotBouquetSolution`. -/
@[simp, grind =]
theorem briotBouquetSolution_apply (η μ : ℂ) (h : ℂ → ℂ) (z : ℂ) :
    briotBouquetSolution η μ h z = (briotBouquetDenom η μ h z)⁻¹ - μ / η := by
  rw [briotBouquetSolution_def]

/-- Evaluation at `0`: for `η ≠ 0` and `0 < (η + μ).re`, `briotBouquetSolution η μ h 0 = 1`. -/
theorem briotBouquetSolution_zero {η μ : ℂ} (hη : η ≠ 0) (hre : 0 < (η + μ).re) (h : ℂ → ℂ) :
    briotBouquetSolution η μ h 0 = 1 := by
  rw [briotBouquetSolution_apply, briotBouquetDenom_zero hre h, inv_div]; field_simp [hη]; ring

/-- Positive real-axis formula for `Complex.briotBouquetSolution`: for `h` holomorphic on
`Metric.ball (0 : ℂ) 1` and `0 < x < 1`, `briotBouquetSolution η μ h x` equals the classical
exponential-power integral ratio. -/
theorem briotBouquetSolution_ofReal_pos {η μ : ℂ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    briotBouquetSolution η μ h x =
      (x : ℂ) ^ (η + μ) *
          Complex.exp (η * ((x : ℂ) *
            ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * (x : ℂ)))) *
          (η * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (η + μ - 1) *
            Complex.exp (η * ((t : ℂ) *
              ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * (t : ℂ)))))⁻¹ -
        μ / η := by
  let g : ℂ → ℂ := dslope (fun w ↦ h w - 1) 0
  let L : ℂ → ℂ := fun z ↦ z * ∫ u in (0 : ℝ)..1, g ((u : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (hh.sub (differentiableOn_const 1))
  have hg_cont : ContinuousOn (fun s : ℝ ↦ g ((s : ℂ) * (x : ℂ))) (Set.Icc 0 1) :=
    hg_diff.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn fun s hs ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs.1,
        Real.norm_of_nonneg hx0.le]
      exact (mul_le_of_le_one_left hx0.le hs.2).trans_lt hx1
  have hL_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      -(x : ℂ) * ∫ s in u..1, g ((s : ℂ) * (x : ℂ)) = L ((u : ℂ) * (x : ℂ)) - L (x : ℂ) := by
    intro u hu
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ ↦ g ((s : ℂ) * (x : ℂ))) (a := 0) (b := 1) (c := u) hu.1.ne'
    simp only [mul_zero, mul_one, Complex.real_smul, ofReal_inv] at hsub
    have h0u : (x : ℂ) * ∫ s in (0 : ℝ)..u, g ((s : ℂ) * (x : ℂ)) = L ((u : ℂ) * (x : ℂ)) := by
      have h1 := congrArg (fun v : ℂ ↦ (u : ℂ) * v) hsub
      simp only [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul] at h1
      rw [← h1]; dsimp only [L]
      have harg : (fun v : ℝ ↦ g (((u * v : ℝ) : ℂ) * (x : ℂ))) =
          fun v : ℝ ↦ g ((v : ℂ) * ((u : ℂ) * (x : ℂ))) := funext fun v ↦ by
        rw [ofReal_mul]; ring_nf
      rw [harg]; ring
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := u) (c := 1)
      ((hg_cont.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc
        (μ := volume) hu.1.le)
      ((hg_cont.mono (Icc_subset_Icc_left hu.1.le)).intervalIntegrable_of_Icc
        (μ := volume) hu.2.le)
    rw [← h0u, show L (x : ℂ) = (x : ℂ) * ∫ s in (0 : ℝ)..1, g ((s : ℂ) * (x : ℂ)) from rfl,
      ← hadd]; ring
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hchange : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (η + μ - 1) * Complex.exp (η * L (t : ℂ)) =
      (x : ℂ) ^ (η + μ) * Complex.exp (η * L (x : ℂ)) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (η + μ - 1) *
          Complex.exp (-η * (x : ℂ) * ∫ s in u..1, g ((s : ℂ) * (x : ℂ))) := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ (t : ℂ) ^ (η + μ - 1) * Complex.exp (η * L (t : ℂ)))
      (a := 0) (b := 1) (c := x) hx0.ne'
    simp only [mul_zero, mul_one, Complex.real_smul, ofReal_inv] at hsub
    have hstep : (x : ℂ) * ∫ u in (0 : ℝ)..1,
        (((x * u : ℝ) : ℂ)) ^ (η + μ - 1) * Complex.exp (η * L ((x * u : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (η + μ - 1) * Complex.exp (η * L (t : ℂ)) := by
      have h1 := congrArg (fun v : ℂ ↦ (x : ℂ) * v) hsub
      simpa [← mul_assoc, mul_inv_cancel₀ hx_ne] using h1
    rw [← hstep, cpow_eq_mul_cpow_sub_one hx_ne, mul_assoc, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) 1), u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae] with u hu
    rw [ofReal_mul, ofReal_mul_cpow hx0.le, mul_comm (x : ℂ) (u : ℂ)]
    have hexp_eq : Complex.exp (η * L (x : ℂ)) *
        Complex.exp (-η * (x : ℂ) * ∫ s in u..1, g ((s : ℂ) * (x : ℂ))) =
        Complex.exp (η * L ((u : ℂ) * (x : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; linear_combination η * hL_diff u hu
    rw [← hexp_eq]; ring
  have hxp_pow_ne : (x : ℂ) ^ (η + μ) ≠ 0 := fun h0 ↦ hx_ne ((cpow_eq_zero_iff _ _).mp h0).1
  have hdenom : briotBouquetDenom η μ h (x : ℂ) =
      ((x : ℂ) ^ (η + μ) * Complex.exp (η * L (x : ℂ)))⁻¹ *
        (η * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (η + μ - 1) * Complex.exp (η * L (t : ℂ))) := by
    rw [briotBouquetDenom_apply, hchange]
    dsimp only [g, L]
    field_simp [hxp_pow_ne, Complex.exp_ne_zero]
  rw [briotBouquetSolution_apply, hdenom, mul_inv, inv_inv]

/-- Specialization `η = 1` of `Complex.briotBouquetSolution_ofReal_pos` in terms of
`Complex.briotBouquetExpKernel`. -/
theorem briotBouquetSolution_one_ofReal_pos {μ : ℂ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    briotBouquetSolution 1 μ h x =
      (x : ℂ) ^ μ * briotBouquetExpKernel h x *
          (∫ t in (0 : ℝ)..x, briotBouquetExpKernel h t * (t : ℂ) ^ (μ - 1))⁻¹ - μ := by
  rw [briotBouquetSolution_ofReal_pos hh hx0 hx1]
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have h1 : (x : ℂ) ^ (1 + μ) *
      Complex.exp (1 * ((x : ℂ) *
        ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * (x : ℂ)))) =
      (x : ℂ) ^ μ * briotBouquetExpKernel h x := by
    rw [cpow_add _ _ hx_ne, cpow_one, one_mul, briotBouquetExpKernel_apply]; ring
  have h2 : (1 : ℂ) * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (1 + μ - 1) *
      Complex.exp (1 * ((t : ℂ) *
        ∫ u in (0 : ℝ)..1, dslope (fun w ↦ h w - 1) 0 ((u : ℂ) * (t : ℂ)))) =
      ∫ t in (0 : ℝ)..x, briotBouquetExpKernel h t * (t : ℂ) ^ (μ - 1) := by
    rw [one_mul, intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le hx0.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [one_mul, briotBouquetExpKernel_apply, show (1 : ℂ) + μ - 1 = 1 + (μ - 1) by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'), cpow_one]; ring
  rw [h1, h2, div_one]

/-- **Miller–Mocanu Briot–Bouquet differential subordination theorem (1985).** Suppose `h` is
holomorphic and injective on `Metric.ball (0 : ℂ) 1` with real-convex image, `h 0 = 1`, and
`0 < (η * h z + μ).re` for all `z ∈ Metric.ball (0 : ℂ) 1`; `φ` is holomorphic on
`Metric.ball (0 : ℂ) 1` with `φ 0 = 1` satisfying `φ z + z * deriv φ z / (η * φ z + μ) ≺ h`; and
`q` is holomorphic and injective on `Metric.ball (0 : ℂ) 1` with `q 0 = 1` solving
`q z + z * deriv q z / (η * q z + μ) = h z` on `Metric.ball (0 : ℂ) 1`. Then `φ ≺ q` and
`q ≺ h`. -/
theorem briotBouquet_subordination {η μ : ℂ} {h φ q : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh_inj : Set.InjOn h (Metric.ball 0 1))
    (hh_conv : Convex ℝ (h '' Metric.ball 0 1)) (hh0 : h 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (η * h z + μ).re)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hsub : IsSubordinate (fun z ↦ φ z + z * deriv φ z / (η * φ z + μ)) h)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq_inj : Set.InjOn q (Metric.ball 0 1))
    (hq0 : q 0 = 1)
    (hq_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / (η * q z + μ) = h z) :
    IsSubordinate φ q ∧ IsSubordinate q h :=
  isSubordinate_of_ode_convex_image (F := fun w ↦ η * w + μ) hh hh_inj hh_conv hre
    hq hq_inj (hq0.trans hh0.symm) hq_ode hφ (hφ0.trans hh0.symm) hsub

/-- **Positive real part of Briot–Bouquet denominators.** If `0 < (η * h z + μ).re` throughout
`Metric.ball (0 : ℂ) 1` and `φ ≺ q` and `q ≺ h`, then both `η * φ z + μ` and `η * q z + μ` have
strictly positive real part (and in particular are nonzero) throughout `Metric.ball (0 : ℂ) 1`. -/
theorem re_mul_add_pos_of_briotBouquet_subordination {η μ : ℂ} {h φ q : ℂ → ℂ}
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (η * h z + μ).re)
    (hφq : IsSubordinate φ q) (hqh : IsSubordinate q h) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (η * φ z + μ).re) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (η * q z + μ).re) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨w, hw, hweq⟩ := (hφq.trans hqh).image_subset (mem_image_of_mem φ hz)
    exact hweq ▸ hre w hw
  · obtain ⟨w, hw, hweq⟩ := hqh.image_subset (mem_image_of_mem q hz)
    exact hweq ▸ hre w hw

/-- **Best-dominant optimality for Briot–Bouquet differential subordination.** Any `q'`
dominating every holomorphic solution `φ` of `φ + z φ' / (η φ + μ) ≺ h` with `φ 0 = 1` and
`η φ + μ ≠ 0` is dominated by the exact solution `q`. -/
theorem briotBouquet_bestDominant {η μ : ℂ} {h q q' : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1)
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, η * q z + μ ≠ 0)
    (hq_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / (η * q z + μ) = h z)
    (hq'_dom : ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) → φ 0 = 1 →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, η * φ z + μ ≠ 0) →
      IsSubordinate (fun z ↦ φ z + z * deriv φ z / (η * φ z + μ)) h → IsSubordinate φ q') :
    IsSubordinate q q' :=
  hq'_dom q hq hq0 hq_ne ((IsSubordinate.refl h).congr_left fun z hz ↦ (hq_ode z hz).symm)

/-- **Uniqueness and integral representation of the Briot–Bouquet solution.** Any holomorphic
solution `q` on `Metric.ball (0 : ℂ) 1` of `q z + z * deriv q z / (η * q z + μ) = h z` with
`η ≠ 0`, `h 0 = 1`, `0 < (η + μ).re`, and `η * q z + μ ≠ 0` agrees with
`Complex.briotBouquetSolution η μ h` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem briotBouquet_solution_eq {η μ : ℂ} {h q : ℂ → ℂ} (hη : η ≠ 0)
    (hre : 0 < (η + μ).re) (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 1)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, η * q z + μ ≠ 0)
    (hq_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / (η * q z + μ) = h z) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, q z = briotBouquetSolution η μ h z := by
  let g : ℂ → ℂ := dslope (fun w ↦ h w - 1) 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (hh.sub (differentiableOn_const 1))
  have hg_mul : ∀ w : ℂ, w * g w = h w - 1 := fun w ↦ by
    simpa [g, hh0] using sub_smul_dslope (fun v ↦ h v - 1) 0 w
  let R : ℂ → ℂ := fun w ↦ (η * q w + μ)⁻¹
  have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 1) :=
    (((differentiableOn_const η).mul hq).add (differentiableOn_const μ)).inv hq_ne
  have hR_ode : ∀ w ∈ Metric.ball (0 : ℂ) 1, w * deriv R w + (η * h w + μ) * R w = 1 := by
    intro w hw
    have hQ_d : HasDerivAt (fun v ↦ η * q v + μ) (η * deriv q w) w := by
      simpa using ((hq.differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul η).add_const μ
    have hRd : deriv R w = -(η * deriv q w) / (η * q w + μ) ^ 2 :=
      (hQ_d.fun_inv (hq_ne w hw)).deriv
    have hQ_ne := hq_ne w hw
    have hq1 : (η * q w + μ) * q w + w * deriv q w = (η * q w + μ) * h w := by
      have h0 := congrArg (fun v ↦ (η * q w + μ) * v) (hq_ode w hw)
      simpa [mul_add, mul_div_cancel₀ _ hQ_ne] using h0
    dsimp only [R]; rw [hRd]; field_simp [hQ_ne]
    linear_combination -η * hq1
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have huz_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun s hs ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hs.2).trans_lt hz1
  have hg_ray_cont : ContinuousOn (fun s : ℝ ↦ g ((s : ℂ) * z)) (Set.Icc 0 1) :=
    hg_diff.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn huz_mem
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-η * z * ∫ s in u..1, g ((s : ℂ) * z))
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (η + μ) * E u * R ((u : ℂ) * z)
  have hE_cont : ContinuousOn E (Set.Icc 0 1) := by
    have hI_cont : ContinuousOn (fun u : ℝ ↦ ∫ s in u..1, g ((s : ℂ) * z)) (Set.Icc 0 1) := by
      have hint : IntegrableOn (fun s : ℝ ↦ g ((s : ℂ) * z)) (Set.uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact hg_ray_cont.integrableOn_Icc
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval_left hint
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont)
  have hE_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt E (η * z * g ((u : ℂ) * z) * E u) u := by
    intro u hu
    have hcont_at : ContinuousAt (fun s : ℝ ↦ g ((s : ℂ) * z)) u :=
      hg_ray_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ g ((s : ℂ) * z)) (𝓝 u) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((hg_ray_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet)
        (isOpen_Ioo.mem_nhds hu)
    have hI_d := intervalIntegral.integral_hasDerivAt_left
      ((hg_ray_cont.mono (Icc_subset_Icc_left hu.1.le)).intervalIntegrable_of_Icc
        (μ := volume) hu.2.le)
      hmeas hcont_at
    exact ((hI_d.const_mul (-η * z)).cexp).congr_deriv (by dsimp [E]; ring)
  have hF_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((u : ℂ) ^ (η + μ - 1) * E u) u := by
    intro u hu
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    have hR_at : HasDerivAt R (deriv R ((u : ℂ) * z)) ((u : ℂ) * z) :=
      (hR_diff.differentiableAt (isOpen_ball.mem_nhds
        (huz_mem u (Ioo_subset_Icc_self hu)))).hasDerivAt
    have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z u := by
      simpa using (hasDerivAt_id u).ofReal_comp.mul_const z
    have hR_d : HasDerivAt (fun t : ℝ ↦ R ((t : ℂ) * z)) (z * deriv R ((u : ℂ) * z)) u := by
      have h1 : HasDerivAt (R ∘ fun t : ℝ ↦ (t : ℂ) * z) (z • deriv R ((u : ℂ) * z)) u :=
        HasDerivAt.scomp (g₁ := R) u hR_at hmul
      exact h1.congr_deriv (by simp [smul_eq_mul])
    refine (((hasDerivAt_ofReal_cpow_const hu.1 (η + μ)).fun_mul
      (hE_deriv u hu)).fun_mul hR_d).congr_deriv ?_
    rw [cpow_eq_mul_cpow_sub_one hu_ne (η + μ)]
    linear_combination (u : ℂ) ^ (η + μ - 1) * E u *
      (η * R ((u : ℂ) * z) * hg_mul ((u : ℂ) * z) + hR_ode ((u : ℂ) * z)
        (huz_mem u (Ioo_subset_Icc_self hu)))
  have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hE_lim : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 (E 0)) :=
      (hE_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)))
    have hR_lim : Tendsto (fun u : ℝ ↦ R ((u : ℂ) * z)) (𝓝[>] (0 : ℝ)) (𝓝 (R 0)) := by
      have hc : ContinuousAt (fun u : ℝ ↦ R ((u : ℂ) * z)) 0 :=
        (hR_diff.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (by simp))).comp
            (continuous_ofReal.mul continuous_const).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using ((tendsto_cpow_zero_right hre).mul hE_lim).mul hR_lim
  have hF1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (R z)) := by
    have hpow1 : Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (η + μ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using (Complex.continuousAt_ofReal_cpow_const 1 (η + μ)
        (Or.inr one_ne_zero)).tendsto.mono_left nhdsWithin_le_nhds
    have hE1 : Tendsto E (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h := (hE_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)))
      simpa [E] using h
    have hR1 : Tendsto (fun u : ℝ ↦ R ((u : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (R z)) := by
      have hc : ContinuousAt (fun u : ℝ ↦ R ((u : ℂ) * z)) 1 :=
        (hR_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simpa using hz))).comp
          (continuous_ofReal.mul continuous_const).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [F] using (hpow1.mul hE1).mul hR1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv
    (intervalIntegrable_cpow_sub_one_mul hre hE_cont) hF0 hF1
  rw [sub_zero] at hftc
  rw [briotBouquetSolution_apply, briotBouquetDenom_apply, hftc, mul_inv, inv_inv]
  field_simp [hη]; ring

end BriotBouquet

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Explicit kernel witness:** for `h z = 1 + z`, the Briot–Bouquet exponential kernel is
`briotBouquetExpKernel (fun w ↦ 1 + w) z = z * Complex.exp z` for every `z : ℂ`. -/
theorem briotBouquetExpKernel_one_add (z : ℂ) :
    briotBouquetExpKernel (fun w ↦ 1 + w) z = z * Complex.exp z := by
  have hdslope : dslope (fun w : ℂ ↦ w) 0 = fun _ ↦ 1 := by
    funext w
    by_cases hw : w = 0
    · subst hw; rw [dslope_same]; exact (hasDerivAt_id (0 : ℂ)).deriv
    · rw [dslope_of_ne _ hw, slope_def_field]; simp [div_self hw]
  simp [briotBouquetExpKernel_apply, hdslope]

/-- **Positive witness for Briot–Bouquet subordination and integral representation:** for `η = 1`,
`μ = 0`, and the Cayley right-half-plane dominant `h z = (1 + z) / (1 - z)`, the univalent map
`q z = (1 - z)⁻¹` agrees with `briotBouquetSolution 1 0 h` on `Metric.ball (0 : ℂ) 1` and
satisfies `q ≺ h`. -/
theorem briotBouquetSolution_cayley_halfPlane :
    Set.EqOn (briotBouquetSolution 1 0 (fun w : ℂ ↦ (1 + w) / (1 - w)))
      (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball 0 1) ∧
    IsSubordinate (fun z : ℂ ↦ (1 - z)⁻¹) (fun z : ℂ ↦ (1 + z) / (1 - z)) := by
  let h : ℂ → ℂ := fun w ↦ (1 + w) / (1 - w)
  let q : ℂ → ℂ := fun w ↦ (1 - w)⁻¹
  have h1sub_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz h0 ↦ by
    have hlt := mem_ball_zero_iff.mp hz
    rw [show z = 1 by linear_combination -h0, norm_one] at hlt; linarith
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    ((differentiableOn_const 1).add differentiableOn_id).div
      ((differentiableOn_const 1).sub differentiableOn_id) h1sub_ne
  have hh_inj : Set.InjOn h (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 := h1sub_ne z₁ hz₁; have h2 := h1sub_ne z₂ hz₂
    dsimp only [h] at heq; field_simp [h1, h2] at heq; linear_combination (1 / 2 : ℂ) * heq
  have hh_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 * h z + 0).re := fun z hz ↦ by
    have hre : (h z).re = (1 - normSq z) / normSq (1 - z) := by
      dsimp only [h]
      rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      simp only [normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im, zero_add,
        zero_sub, conj_re, conj_im, mul_re]; ring
    rw [one_mul, add_zero, hre]
    refine div_pos ?_ (normSq_pos.mpr (h1sub_ne z hz))
    rw [normSq_eq_norm_sq]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hh_img : h '' Metric.ball 0 1 = {w : ℂ | 0 < w.re} := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hh_re z hz
    · intro hw; change 0 < w.re at hw
      have hw1_ne : w + 1 ≠ 0 := fun h0 ↦ by
        have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre; linarith
      refine ⟨(w - 1) / (w + 1), ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hw1_ne)]
        have hsq : normSq (w - 1) < normSq (w + 1) := by
          simp only [normSq_apply, sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero,
            add_zero]; nlinarith
        rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
      · dsimp only [h]
        have hdenom : 1 - (w - 1) / (w + 1) ≠ 0 := by
          rw [show 1 - (w - 1) / (w + 1) = 2 / (w + 1) by field_simp [hw1_ne]; ring]
          exact div_ne_zero two_ne_zero hw1_ne
        field_simp [hw1_ne, hdenom]; ring
  have hh_conv : Convex ℝ (h '' Metric.ball 0 1) := by
    rw [hh_img]; intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [mem_ofPred_eq, add_re, Complex.real_smul, re_ofReal_mul] at hw₁ hw₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [show b = 1 by linarith]; linarith
    · nlinarith
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub differentiableOn_id).inv h1sub_ne
  have hq_inj : Set.InjOn q (Metric.ball 0 1) := fun _ _ _ _ heq ↦ by
    have h1 := inv_injective heq; linear_combination -h1
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) * q z + 0 ≠ 0 := fun z hz ↦ by
    simpa [q] using inv_ne_zero (h1sub_ne z hz)
  have hq_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      q z + z * deriv q z / (1 * q z + 0) = h z := fun z hz ↦ by
    have h1 := h1sub_ne z hz
    have hd : HasDerivAt q ((1 - z) ^ 2)⁻¹ z := by
      have hs : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      simpa [q, div_eq_mul_inv] using hs.fun_inv h1
    dsimp only [q, h]; rw [hd.deriv]; field_simp [h1]; ring
  have hsol : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z = briotBouquetSolution 1 0 h z :=
    briotBouquet_solution_eq one_ne_zero (by simp) hh_diff (by simp [h]) hq_diff hq_ne hq_ode
  have hsub := (briotBouquet_subordination hh_diff hh_inj hh_conv (by simp [h]) hh_re
    hq_diff (by simp [q]) ((IsSubordinate.refl h).congr_left fun z hz ↦ (hq_ode z hz).symm)
    hq_diff hq_inj (by simp [q]) hq_ode).2
  exact ⟨fun z hz ↦ (hsol z hz).symm, hsub⟩

/-- **Sharpness witness for `0 < (η * h z + μ).re` in `Complex.briotBouquet_subordination`:** for
`η = 0`, `μ = -2`, the convex univalent map `h z = 1 + z`, and the univalent map `q z = 1 + 2 * z`,
every hypothesis of `Complex.briotBouquet_subordination` holds except `0 < (η * h z + μ).re`
(which equals `-2 ≤ 0`), and `¬ IsSubordinate q h`. -/
theorem not_isSubordinate_briotBouquet_of_re_nonpos :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + 2 * z) + z * deriv (fun w : ℂ ↦ 1 + 2 * w) z / (0 * (1 + 2 * z) + (-2)) = 1 + z) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ((0 : ℂ) * (1 + z) + (-2)).re ≤ 0) ∧
    ¬ IsSubordinate (fun z : ℂ ↦ 1 + 2 * z) (fun z : ℂ ↦ 1 + z) := by
  refine ⟨fun z _ ↦ ?_, fun z _ ↦ by norm_num, fun hsub ↦ ?_⟩
  · have hd : HasDerivAt (fun w : ℂ ↦ 1 + 2 * w) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add 1
    rw [hd.deriv]; ring
  · obtain ⟨w, hw, hweq⟩ := hsub.image_subset
      (mem_image_of_mem (fun z : ℂ ↦ 1 + 2 * z) (show (3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff]; norm_num))
    have hlt := mem_ball_zero_iff.mp hw
    rw [show w = (3 / 2 : ℂ) by linear_combination hweq] at hlt
    norm_num at hlt

end Witnesses

end Complex
