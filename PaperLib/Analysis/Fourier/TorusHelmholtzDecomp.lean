module

public import PaperLib.Analysis.Fourier.TorusHelmholtzHodge

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Torus Fourier Synthesis, Poisson Equation, and Helmholtz--Hodge Decomposition

This module proves exponential Fourier decay and analytic Fourier synthesis on two-dimensional
Bravais reciprocal tori, solves the periodic Poisson equation $\Delta f = g$ on a fundamental
reciprocal cell $D^*$, and establishes existence, regularity, $L^2$ orthogonality, and uniqueness
of the two-dimensional torus Helmholtz--Hodge decomposition for real-analytic reciprocal-periodic
vector fields.

## Main declarations

* `Fourier.exists_exp_decay_fourierCoeff_abs_sum_of_analytic_periodic`,
  `Fourier.exists_exp_decay_fourierCoeff_of_analytic_periodic`: exponential decay of 2D Fourier
  coefficients of real-analytic reciprocal-periodic functions.
* `Fourier.fourierSeriesSum`, `Fourier.summable_norm_vec_pow_mul_of_exp_decay`,
  `Fourier.summable_of_exp_decay`, `Fourier.isReciprocalPeriodic_fourierSeriesSum`,
  `Fourier.analyticOnNhd_tsum_fourierSeries`, `Fourier.fourierCoeff_fourierSeriesSum`,
  `Fourier.kDerivX_fourierSeriesSum`, `Fourier.kDerivY_fourierSeriesSum`,
  `Fourier.laplacian2D_fourierSeriesSum`, `Fourier.fourierSeriesSum_fourierCoeff_eq`:
  analytic Fourier synthesis, termwise differentiation, coefficient recovery, and inversion.
* `Fourier.fourierCoeff_ofReal_neg`, `Fourier.fourierSeriesSum_im_eq_zero_of_neg_eq_star`,
  `Fourier.im_eq_zero_iff_fourierCoeff_neg_eq_star`: conjugate-even reality characterizations.
* `Fourier.torusPoissonPotential`, `Fourier.torusPoissonPotential_spec`,
  `Fourier.torusPoisson_solvable_iff_integral_eq_zero`: periodic Poisson potential and solvability.
* `Fourier.helmholtzCurlFreePotential`, `Fourier.helmholtzDivFreePotential`,
  `Fourier.helmholtzHarmonicPart`, `Fourier.helmholtz_hodge_decomposition`,
  `Fourier.squareLattice2D`, `Fourier.squareLatticeTrigField`,
  `Fourier.squareLatticeTrigField_helmholtz_nonvacuous`: 2D torus Helmholtz--Hodge decomposition
  and non-degenerate trigonometric witness on the unit square lattice.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped BigOperators Real RealInnerProductSpace Interval ContDiff

namespace Fourier

/-! ### 1. Exponential Fourier Decay and Analytic Fourier Synthesis -/

private lemma intRec (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) : IntegrableOn f L.recCell :=
  hf.continuousOn.integrableOn_compact L.isCompact_recCell

private lemma abs_le_of_mem_uIcc_zero {t y η : ℝ} (ht : t ∈ uIcc (0 : ℝ) y) (hy : |y| ≤ η) :
    |t| ≤ η := by
  have h := Set.abs_sub_left_of_mem_uIcc ht; simp only [sub_zero] at h; exact h.trans hy

private lemma convex_reProdIm_Ioo (a b c d : ℝ) : Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  have heq : Set.Ioo a b ×ℂ Set.Ioo c d =
      ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b}) ∩ ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d}) := by
    ext z; simp only [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_inter_iff]; rfl
  rw [heq]
  exact ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).inter
    ((convex_halfSpace_im_gt c).inter (convex_halfSpace_im_lt d))

private lemma shift_rect_period_one {h : ℂ → ℂ} {y η : ℝ} (_hη : 0 < η) (hy : |y| ≤ η)
    (hdiff : DifferentiableOn ℂ h (Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-2 * η) (2 * η)))
    (hper : ∀ t ∈ uIcc (0 : ℝ) y, h ((1 / 2 : ℂ) + t * I) = h ((-1 / 2 : ℂ) + t * I)) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), h x = ∫ x in (-1 / 2 : ℝ)..(1 / 2), h (x + y * I) := by
  have hre1 : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
  have hre2 : ((1 / 2 : ℂ) + y * I).re = 1 / 2 := by simp
  have him1 : ((-1 / 2 : ℂ)).im = 0 := by norm_num
  have him2 : ((1 / 2 : ℂ) + y * I).im = y := by simp
  have hrect : DifferentiableOn ℂ h
      (uIcc ((-1 / 2 : ℂ)).re ((1 / 2 : ℂ) + y * I).re ×ℂ
        uIcc ((-1 / 2 : ℂ)).im ((1 / 2 : ℂ) + y * I).im) := hdiff.mono fun z hz ↦ by
    rw [Complex.mem_reProdIm, hre1, hre2, him1, him2,
      uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hz
    have him := abs_le.mp (abs_le_of_mem_uIcc_zero hz.2 hy)
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [him.1], by linarith [him.2]⟩⟩
  have hkey := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    (-1 / 2 : ℂ) ((1 / 2 : ℂ) + y * I) hrect
  rw [hre1, hre2, him1, him2] at hkey; simp only [ofReal_zero, zero_mul, add_zero] at hkey
  have hside : (∫ t in (0 : ℝ)..y, h (((1 / 2 : ℝ) : ℂ) + t * I)) =
      ∫ t in (0 : ℝ)..y, h (((-1 / 2 : ℝ) : ℂ) + t * I) :=
    intervalIntegral.integral_congr fun t ht ↦ by simpa [ofReal_div, ofReal_neg] using hper t ht
  rw [hside, add_sub_cancel_right, sub_eq_zero] at hkey; exact hkey

private lemma intervalIntegral_swap_unit {g : ℝ → ℝ → ℂ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), ∫ y in (-1 / 2 : ℝ)..(1 / 2), g x y) =
      ∫ y in (-1 / 2 : ℝ)..(1 / 2), ∫ x in (-1 / 2 : ℝ)..(1 / 2), g x y := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    ← integral_Icc_eq_integral_Ioc]
  exact MeasureTheory.integral_integral_swap
    (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ _ ▸
      hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

/-- Coordinate-sum exponential decay of the Fourier coefficients of a real-analytic
reciprocal-periodic function on a planar Bravais lattice. -/
theorem exists_exp_decay_fourierCoeff_abs_sum_of_analytic_periodic (L : Lattice2D)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper : L.IsReciprocalPeriodic f) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
      ‖L.fourierCoeff f m‖ ≤ C * Real.exp (-α * (|(m 0 : ℝ)| + |(m 1 : ℝ)|)) := by
  have hre : AnalyticOnNhd ℝ (fun κ : Fin 2 → ℝ ↦ (f (L.kEquiv κ)).re) Set.univ := fun κ _ ↦
    (Complex.reCLM.analyticAt _).comp ((hf _ (mem_univ _)).comp (L.kEquiv.analyticAt κ))
  have him : AnalyticOnNhd ℝ (fun κ : Fin 2 → ℝ ↦ (f (L.kEquiv κ)).im) Set.univ := fun κ _ ↦
    (Complex.imCLM.analyticAt _).comp ((hf _ (mem_univ _)).comp (L.kEquiv.analyticAt κ))
  obtain ⟨W₁, hW₁, hW₁R, _, G₁, hG₁, hG₁eq, _⟩ := hre.exists_complexification isOpen_univ
  obtain ⟨W₂, hW₂, hW₂R, _, G₂, hG₂, hG₂eq, _⟩ := him.exists_complexification isOpen_univ
  let W : Set (Fin 2 → ℂ) := W₁ ∩ W₂
  let G : (Fin 2 → ℂ) → ℂ := fun z ↦ G₁ z + I * G₂ z
  have hG : AnalyticOnNhd ℂ G W := fun z hz ↦ (hG₁ z hz.1).add (analyticAt_const.mul (hG₂ z hz.2))
  have hG_real : ∀ x : Fin 2 → ℝ, G (fun i ↦ (x i : ℂ)) = f (L.kEquiv x) := fun x ↦ by
    simp only [G, hG₁eq x (mem_univ x), hG₂eq x (mem_univ x)]; rw [mul_comm I]
    exact Complex.re_add_im _
  let K : Set (Fin 2 → ℂ) :=
    (fun x : Fin 2 → ℝ ↦ fun i ↦ (x i : ℂ)) '' (Set.univ.pi fun _ ↦ Set.Icc (-2 : ℝ) 3)
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i))
  obtain ⟨r, hr, hrW⟩ := hK.exists_thickening_subset_open (hW₁.inter hW₂) (by
    rintro _ ⟨x, _, rfl⟩; exact ⟨(hW₁R x).2 (mem_univ x), (hW₂R x).2 (mem_univ x)⟩)
  set η : ℝ := r / 3
  have hη : 0 < η := by positivity
  have hboxW : ∀ {z : Fin 2 → ℂ},
      (∀ i, (z i).re ∈ Set.Icc (-2 : ℝ) 3 ∧ |(z i).im| ≤ 2 * η) → z ∈ W := by
    intro z hz
    refine hrW (Metric.mem_thickening_iff.2 ⟨fun i ↦ ((z i).re : ℂ),
      ⟨fun i ↦ (z i).re, fun i _ ↦ (hz i).1, rfl⟩, (dist_pi_lt_iff hr).2 fun i ↦ ?_⟩)
    have hsub : z i - ((z i).re : ℂ) = ((z i).im : ℂ) * I := by apply Complex.ext <;> simp
    rw [dist_eq_norm, hsub, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
    have hi := (hz i).2; dsimp only [η] at hi; linarith
  let V : Set (Fin 2 → ℂ) := Set.univ.pi fun _ ↦ Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-2 * η) (2 * η)
  have hV_preconn : IsPreconnected V :=
    (convex_pi fun _ _ ↦ convex_reProdIm_Ioo (-1) 1 (-2 * η) (2 * η)).isPreconnected
  have h0V : (0 : Fin 2 → ℂ) ∈ V := fun _ _ ↦
    ⟨⟨by norm_num, by norm_num⟩, ⟨by simp [hη], by simp [hη]⟩⟩
  have hVW : V ⊆ W := fun z hz ↦ hboxW fun i ↦ by
    obtain ⟨h1, h2⟩ := hz i (mem_univ i)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
      abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  let eℂ : Fin 2 → Fin 2 → ℂ := fun j i ↦ ((Pi.single (M := fun _ ↦ ℤ) j 1 i : ℤ) : ℂ)
  have hV_shiftW : ∀ (j : Fin 2) {z : Fin 2 → ℂ}, z ∈ V → z + eℂ j ∈ W := fun j z hz ↦
    hboxW fun i ↦ by
      obtain ⟨h1, h2⟩ := hz i (mem_univ i)
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, eℂ, Pi.single_eq_same, Int.cast_one, add_re, one_re,
          add_im, one_im, add_zero]
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
          abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
      · simp only [Pi.add_apply, eℂ, Pi.single_eq_of_ne hij, Int.cast_zero, add_zero]
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩,
          abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hG_per : ∀ (j : Fin 2) {z : Fin 2 → ℂ}, z ∈ V → G (z + eℂ j) = G z := fun j ↦ by
    have hshift_an : AnalyticOnNhd ℂ (fun z ↦ G (z + eℂ j)) V := fun z hz ↦
      AnalyticAt.comp (f := fun w ↦ w + eℂ j) (x := z) (hG (z + eℂ j) (hV_shiftW j hz))
        (analyticAt_id.add analyticAt_const)
    refine hshift_an.eqOn_of_preconnected_of_eventuallyEq (hG.mono hVW) hV_preconn h0V ?_
    have h0eq : (fun _ : Fin 2 ↦ ((0 : ℝ) : ℂ)) = (0 : Fin 2 → ℂ) := by ext; simp
    rw [← h0eq]
    refine (h0eq.symm ▸ hshift_an 0 h0V).eventuallyEq_of_eventually_real
      (h0eq.symm ▸ hG 0 (hVW h0V)) (Eventually.of_forall fun x ↦ ?_)
    have hx_add : ((fun i ↦ (x i : ℂ)) + eℂ j) =
        fun i ↦ (((x + fun l ↦ (Pi.single (M := fun _ ↦ ℤ) j 1 l : ℝ)) i : ℝ) : ℂ) := by
      ext i; simp [eℂ]
    change G ((fun i ↦ (x i : ℂ)) + eℂ j) = G (fun i ↦ (x i : ℂ))
    rw [hx_add, hG_real, hG_real, hper.comp_kEquiv_periodic]
  let Rbox : Set (Fin 2 → ℂ) := Set.univ.pi fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (-η) η
  have hRV : Rbox ⊆ V := fun z hz i _ ↦ by
    obtain ⟨h1, h2⟩ := hz i (mem_univ i)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc.reProdIm isCompact_Icc
      : IsCompact Rbox).exists_bound_of_continuousOn (hG.continuousOn.mono (hRV.trans hVW))
  set C : ℝ := max M₀ 1
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_right M₀ 1), 2 * Real.pi * η, by positivity, fun m ↦ ?_⟩
  have hy_pick : ∀ n : ℤ, ∃ y : ℝ, |y| = η ∧ (n : ℝ) * y = -(|(n : ℝ)| * η) := fun n ↦ by
    rcases le_or_gt 0 (n : ℝ) with hn | hn
    · exact ⟨-η, by simp [abs_of_pos hη], by rw [abs_of_nonneg hn]; ring⟩
    · exact ⟨η, abs_of_pos hη, by rw [abs_of_neg hn]; ring⟩
  obtain ⟨y₀, hy₀, hmy₀⟩ := hy_pick (m 0)
  obtain ⟨y₁, hy₁, hmy₁⟩ := hy_pick (m 1)
  let H : (Fin 2 → ℂ) → ℂ := fun z ↦
    Complex.exp (-2 * Real.pi * I * ((m 0 : ℂ) * z 0 + (m 1 : ℂ) * z 1)) * G z
  have hH_diff : DifferentiableOn ℂ H V :=
    (Complex.differentiable_exp.comp (differentiable_const _ |>.mul
      (((differentiable_apply 0).const_mul _).add
        ((differentiable_apply 1).const_mul _)))).differentiableOn.mul
      (hG.mono hVW).differentiableOn
  have hH_per : ∀ (j : Fin 2) {z : Fin 2 → ℂ}, z ∈ V → H (z + eℂ j) = H z := fun j z hz ↦ by
    simp only [H, hG_per j hz]; congr 1
    have hlin : (m 0 : ℂ) * (z + eℂ j) 0 + (m 1 : ℂ) * (z + eℂ j) 1 =
        ((m 0 : ℂ) * z 0 + (m 1 : ℂ) * z 1) + (m j : ℂ) := by
      fin_cases j <;> simp [eℂ] <;> ring
    have hexp : -2 * (Real.pi : ℂ) * I * ((m 0 : ℂ) * (z + eℂ j) 0 + (m 1 : ℂ) * (z + eℂ j) 1) =
        -2 * Real.pi * I * ((m 0 : ℂ) * z 0 + (m 1 : ℂ) * z 1) +
          ((-m j : ℤ) : ℂ) * (2 * Real.pi * I) := by rw [hlin, Int.cast_neg]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfc_eq : L.fourierCoeff f m =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), H ![(κ₁ : ℂ), (κ₂ : ℂ)] := by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    have harea : (L.cellArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.cellArea_pos.ne'
    have hcont : ContinuousOn (fun k ↦ Complex.exp (-I * ⟪L.vec m, k⟫) * f k) L.recCell :=
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
          hf.continuous).continuousOn
    rw [Lattice2D.fourierCoeff_def, integral_recCell_eq L hcont]
    simp only [real_smul, Complex.ofReal_div, Complex.ofReal_pow, ← mul_assoc]; push_cast
    have hc : (L.cellArea : ℂ) / (2 * Real.pi) ^ 2 * ((2 * Real.pi) ^ 2 / L.cellArea) = 1 := by
      field_simp
    rw [hc, one_mul]
    refine intervalIntegral.integral_congr fun κ₁ _ ↦ intervalIntegral.integral_congr fun κ₂ _ ↦ ?_
    have hrv : ![(κ₁ : ℂ), (κ₂ : ℂ)] = fun i ↦ ((![κ₁, κ₂] : Fin 2 → ℝ) i : ℂ) :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    dsimp only [H]
    rw [L.inner_vec_kEquiv m ![κ₁, κ₂], ← hG_real ![κ₁, κ₂], ← hrv]
    congr 2; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast; ring
  have hmem_im : ∀ {x y : ℝ}, x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → |y| ≤ η →
      (x : ℂ) + y * I ∈ Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-2 * η) (2 * η) := fun hx hy ↦ by
    simp only [Complex.mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, Set.mem_Ioo]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩⟩
  have hmem_real : ∀ {x : ℝ}, x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      (x : ℂ) ∈ Set.Ioo (-1 : ℝ) 1 ×ℂ Set.Ioo (-2 * η) (2 * η) := fun hx ↦ by
    simpa using hmem_im hx (by simpa using hη.le : |(0 : ℝ)| ≤ η)
  have hshift2 : ∀ κ₁ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
      (∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), H ![(κ₁ : ℂ), (κ₂ : ℂ)]) =
        ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), H ![(κ₁ : ℂ), (κ₂ : ℂ) + y₁ * I] := fun κ₁ hκ₁ ↦ by
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hκ₁
    refine shift_rect_period_one (h := fun w ↦ H ![(κ₁ : ℂ), w]) hη hy₁.le ?_ fun t ht ↦ ?_
    · have hmap : Differentiable ℂ (fun w : ℂ ↦ ![(κ₁ : ℂ), w]) := differentiable_pi.2
        (Fin.forall_fin_two.2 ⟨differentiable_const _, differentiable_id⟩)
      exact hH_diff.comp hmap.differentiableOn fun w hw i _ ↦ by
        fin_cases i
        · exact hmem_real hκ₁
        · exact hw
    · have hmt := abs_le_of_mem_uIcc_zero ht hy₁.le
      have hzV : ![(κ₁ : ℂ), ((-1 / 2 : ℝ) : ℂ) + t * I] ∈ V := fun i _ ↦ by
        fin_cases i
        · exact hmem_real hκ₁
        · exact hmem_im ⟨by norm_num, by norm_num⟩ hmt
      have heq1 : ![(κ₁ : ℂ), (1 / 2 : ℂ) + t * I] =
          ![(κ₁ : ℂ), ((-1 / 2 : ℝ) : ℂ) + t * I] + eℂ 1 :=
        funext (Fin.forall_fin_two.2 ⟨by simp [eℂ], by
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, eℂ,
            Pi.single_eq_same, Int.cast_one, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
          ring⟩)
      have heq2 : ![(κ₁ : ℂ), (-1 / 2 : ℂ) + t * I] = ![(κ₁ : ℂ), ((-1 / 2 : ℝ) : ℂ) + t * I] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, by simp⟩)
      change H ![(κ₁ : ℂ), (1 / 2 : ℂ) + t * I] = H ![(κ₁ : ℂ), (-1 / 2 : ℂ) + t * I]
      rw [heq1, heq2, hH_per 1 hzV]
  have hcont_mid : ContinuousOn (fun p : ℝ × ℝ ↦ H ![(p.1 : ℂ), (p.2 : ℂ) + y₁ * I])
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ ![(p.1 : ℂ), (p.2 : ℂ) + y₁ * I]) :=
      continuous_pi (Fin.forall_fin_two.2 ⟨by fun_prop, by fun_prop⟩)
    exact hH_diff.continuousOn.comp hmap.continuousOn fun p hp i _ ↦ by
      fin_cases i
      · exact hmem_real hp.1
      · exact hmem_im hp.2 hy₁.le
  have hshift1 : ∀ κ₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
      (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), H ![(κ₁ : ℂ), (κ₂ : ℂ) + y₁ * I]) =
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), H ![(κ₁ : ℂ) + y₀ * I, (κ₂ : ℂ) + y₁ * I] := fun κ₂ hκ₂ ↦ by
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hκ₂
    refine shift_rect_period_one (h := fun w ↦ H ![w, (κ₂ : ℂ) + y₁ * I]) hη hy₀.le ?_ fun t ht ↦ ?_
    · have hmap : Differentiable ℂ (fun w : ℂ ↦ ![w, (κ₂ : ℂ) + y₁ * I]) := differentiable_pi.2
        (Fin.forall_fin_two.2 ⟨differentiable_id, differentiable_const _⟩)
      exact hH_diff.comp hmap.differentiableOn fun w hw i _ ↦ by
        fin_cases i
        · exact hw
        · exact hmem_im hκ₂ hy₁.le
    · have hmt := abs_le_of_mem_uIcc_zero ht hy₀.le
      have hzV : ![((-1 / 2 : ℝ) : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I] ∈ V := fun i _ ↦ by
        fin_cases i
        · exact hmem_im ⟨by norm_num, by norm_num⟩ hmt
        · exact hmem_im hκ₂ hy₁.le
      have heq1 : ![(1 / 2 : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I] =
          ![((-1 / 2 : ℝ) : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I] + eℂ 0 :=
        funext (Fin.forall_fin_two.2 ⟨by
          simp only [Matrix.cons_val_zero, Pi.add_apply, eℂ, Pi.single_eq_same, Int.cast_one,
            ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
          ring, by simp [eℂ]⟩)
      have heq2 : ![(-1 / 2 : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I] =
          ![((-1 / 2 : ℝ) : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I] :=
        funext (Fin.forall_fin_two.2 ⟨by simp, rfl⟩)
      change H ![(1 / 2 : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I] =
        H ![(-1 / 2 : ℂ) + t * I, (κ₂ : ℂ) + y₁ * I]
      rw [heq1, heq2, hH_per 0 hzV]
  rw [hfc_eq, intervalIntegral.integral_congr hshift2, intervalIntegral_swap_unit hcont_mid,
    intervalIntegral.integral_congr hshift1]
  set B : ℝ := C * Real.exp (-(2 * Real.pi * η) * (|(m 0 : ℝ)| + |(m 1 : ℝ)|))
  have hmem_R : ∀ {x y : ℝ}, x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) → |y| ≤ η →
      (x : ℂ) + y * I ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ Set.Icc (-η) η := fun hx hy ↦ by
    simp only [Complex.mem_reProdIm, Set.mem_Icc, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
    exact ⟨hx, abs_le.mp hy⟩
  have hpt_bound : ∀ κ₁ ∈ uIcc (-1 / 2 : ℝ) (1 / 2), ∀ κ₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
      ‖H ![(κ₁ : ℂ) + y₀ * I, (κ₂ : ℂ) + y₁ * I]‖ ≤ B := fun κ₁ hκ₁ κ₂ hκ₂ ↦ by
    rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hκ₁ hκ₂
    have hzR : ![(κ₁ : ℂ) + y₀ * I, (κ₂ : ℂ) + y₁ * I] ∈ Rbox := fun i _ ↦ by
      fin_cases i
      · exact hmem_R hκ₁ hy₀.le
      · exact hmem_R hκ₂ hy₁.le
    have hG_le : ‖G ![(κ₁ : ℂ) + y₀ * I, (κ₂ : ℂ) + y₁ * I]‖ ≤ C :=
      (hM₀ _ hzR).trans (le_max_left M₀ 1)
    have hre_exp : (-2 * (Real.pi : ℂ) * I *
        ((m 0 : ℂ) * ((κ₁ : ℂ) + y₀ * I) + (m 1 : ℂ) * ((κ₂ : ℂ) + y₁ * I))).re =
        -(2 * Real.pi * η) * (|(m 0 : ℝ)| + |(m 1 : ℝ)|) := by
      have halg : -2 * (Real.pi : ℂ) * I *
          ((m 0 : ℂ) * ((κ₁ : ℂ) + y₀ * I) + (m 1 : ℂ) * ((κ₂ : ℂ) + y₁ * I)) =
          ((2 * Real.pi * ((m 0 : ℝ) * y₀ + (m 1 : ℝ) * y₁) : ℝ) : ℂ) +
            ((-2 * Real.pi * ((m 0 : ℝ) * κ₁ + (m 1 : ℝ) * κ₂) : ℝ) : ℂ) * I := by
        push_cast
        linear_combination (-2 * (Real.pi : ℂ) * ((m 0 : ℂ) * y₀ + (m 1 : ℂ) * y₁)) * I_sq
      rw [halg]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, hmy₀, hmy₁]; ring
    simp only [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
      Complex.norm_exp, hre_exp, B]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hG_le (Real.exp_nonneg _)
  have h1 : ∀ κ₂ ∈ uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), H ![(κ₁ : ℂ) + y₀ * I, (κ₂ : ℂ) + y₁ * I]‖ ≤ B :=
    fun κ₂ hκ₂ ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun κ₁ hκ₁ ↦
      hpt_bound κ₁ (uIoc_subset_uIcc hκ₁) κ₂ (uIoc_subset_uIcc hκ₂)).trans_eq (by norm_num)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by norm_num)

/-- Exponential decay of the Fourier coefficients of a real-analytic reciprocal-periodic function
in terms of the direct lattice norm `‖L.vec m‖`. -/
theorem exists_exp_decay_fourierCoeff_of_analytic_periodic (L : Lattice2D)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper : L.IsReciprocalPeriodic f) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
      ‖L.fourierCoeff f m‖ ≤ C * Real.exp (-α * ‖L.vec m‖) := by
  obtain ⟨C, hC, β, hβ, hbound⟩ :=
    exists_exp_decay_fourierCoeff_abs_sum_of_analytic_periodic L hf hper
  have hapos : 0 < ‖L.a₁‖ + ‖L.a₂‖ :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (L.linIndep.ne_zero 0)) (norm_nonneg L.a₂)
  refine ⟨C, hC, β / (‖L.a₁‖ + ‖L.a₂‖), div_pos hβ hapos, fun m ↦ (hbound m).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hapos]
  have hvec : ‖L.vec m‖ ≤ (‖L.a₁‖ + ‖L.a₂‖) * (|(m 0 : ℝ)| + |(m 1 : ℝ)|) :=
    (norm_add_le _ _).trans (by
      simp only [norm_smul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (m 0 : ℝ), abs_nonneg (m 1 : ℝ), norm_nonneg L.a₁, norm_nonneg L.a₂])
  nlinarith [mul_le_mul_of_nonneg_left hvec hβ.le]

/-- Two-dimensional Fourier series synthesis `∑' m, c m * exp(i ⟪L.vec m, k⟫)`. -/
def fourierSeriesSum (L : Lattice2D) (c : (Fin 2 → ℤ) → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' m : Fin 2 → ℤ, c m * Complex.exp (Complex.I * ⟪L.vec m, k⟫)

theorem fourierSeriesSum_def (L : Lattice2D) (c : (Fin 2 → ℤ) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierSeriesSum L c k = ∑' m : Fin 2 → ℤ, c m * Complex.exp (Complex.I * ⟪L.vec m, k⟫) := by
  unfold fourierSeriesSum; rfl

private lemma exists_pow_le_exp_mul {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    ∃ K > (0 : ℝ), ∀ x ≥ (0 : ℝ), x ^ r ≤ K * Real.exp (δ * x) := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨1, one_pos, fun x hx ↦ by simp [Real.one_le_exp (mul_nonneg hδ.le hx)]⟩
  · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    refine ⟨(r / δ) ^ r, by positivity, fun x hx ↦ ?_⟩
    have hpow : (x * (δ / r)) ^ r ≤ Real.exp (δ * x) :=
      (pow_le_pow_left₀ (by positivity)
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) r).trans_eq
        ((Real.exp_natCast_mul r _).symm.trans (by congr 1; field_simp))
    have hrew : x ^ r = (r / δ) ^ r * (x * (δ / r)) ^ r := by rw [← mul_pow]; congr 1; field_simp
    rw [hrew]; exact mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma summable_pow_norm_vec_mul_exp (L : Lattice2D) {β : ℝ} (hβ : 0 < β) (r : ℕ) :
    Summable (fun m : Fin 2 → ℤ ↦ ‖L.vec m‖ ^ r * Real.exp (-β * ‖L.vec m‖)) := by
  have hbpos : 0 < ‖L.b₁‖ + ‖L.b₂‖ :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (L.linIndep_reciprocal.ne_zero 0)) (norm_nonneg _)
  set γ : ℝ := 2 * Real.pi * (β / 2) / (‖L.b₁‖ + ‖L.b₂‖)
  have hγ : 0 < γ := by positivity
  have hgeom := summable_geometric_of_lt_one (Real.exp_nonneg (-γ))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  have h1d : Summable (fun n : ℤ ↦ Real.exp (-γ * |(n : ℝ)|)) :=
    Summable.of_nat_of_neg
      (hgeom.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun n ↦ le_of_eq (by
        rw [← Real.exp_natCast_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℤ))]
        congr 1; push_cast; ring))
      (hgeom.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun n ↦ le_of_eq (by
        rw [← Real.exp_natCast_mul, Int.cast_neg, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℤ))]
        congr 1; push_cast; ring))
  have h2d : Summable (fun m : Fin 2 → ℤ ↦ Real.exp (-(β / 2) * ‖L.vec m‖)) := by
    have hprod : Summable (fun m : Fin 2 → ℤ ↦ Real.exp (-γ * (|(m 0 : ℝ)| + |(m 1 : ℝ)|))) :=
      ((finTwoArrowEquiv ℤ).summable_iff.mpr (Summable.mul_of_nonneg h1d h1d
        (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _))).congr fun m ↦ by
          change Real.exp (-γ * |(m 0 : ℝ)|) * Real.exp (-γ * |(m 1 : ℝ)|) = _
          rw [← Real.exp_add]; congr 1; ring
    refine hprod.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun m ↦ Real.exp_le_exp.mpr ?_
    rw [neg_mul, neg_mul, neg_le_neg_iff]; dsimp only [γ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hbpos]
    nlinarith [L.two_pi_mul_abs_sum_le_norm_vec m]
  obtain ⟨K, _, hK⟩ := exists_pow_le_exp_mul (half_pos hβ) r
  refine (h2d.mul_left K).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  calc ‖L.vec m‖ ^ r * Real.exp (-β * ‖L.vec m‖)
      ≤ (K * Real.exp ((β / 2) * ‖L.vec m‖)) * Real.exp (-β * ‖L.vec m‖) :=
        mul_le_mul_of_nonneg_right (hK _ (norm_nonneg _)) (Real.exp_nonneg _)
    _ = K * Real.exp (-(β / 2) * ‖L.vec m‖) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Polynomial moments `‖L.vec m‖ ^ r * ‖c m‖` are summable under exponential decay of `c`. -/
theorem summable_norm_vec_pow_mul_of_exp_decay (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) (r : ℕ) :
    Summable (fun m : Fin 2 → ℤ ↦ ‖L.vec m‖ ^ r * ‖c m‖) := by
  obtain ⟨C, _, α, hα, hcm⟩ := hc
  refine ((summable_pow_norm_vec_mul_exp L hα r).mul_left C).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ ?_
  nlinarith [mul_le_mul_of_nonneg_left (hcm m) (pow_nonneg (norm_nonneg (L.vec m)) r)]

/-- Exponentially decaying 2D Fourier coefficient families are summable. -/
theorem summable_of_exp_decay (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) :
    Summable c :=
  Summable.of_norm (by simpa using summable_norm_vec_pow_mul_of_exp_decay L hc 0)

private lemma exp_decay_mul_coord (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) (j : Fin 2) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ m, ‖Complex.I * (L.vec m j : ℂ) * c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖) := by
  obtain ⟨C, hC, α, hα, hcm⟩ := hc
  obtain ⟨K, hK, hKbound⟩ := exists_pow_le_exp_mul (half_pos hα) 1
  refine ⟨C * K, mul_pos hC hK, α / 2, half_pos hα, fun m ↦ ?_⟩
  have hj : |(L.vec m j : ℝ)| ≤ ‖L.vec m‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (L.vec m) j
  calc ‖Complex.I * (L.vec m j : ℂ) * c m‖ = |(L.vec m j : ℝ)| * ‖c m‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖L.vec m‖ ^ 1 * (C * Real.exp (-α * ‖L.vec m‖)) := by
        rw [pow_one]; exact mul_le_mul hj (hcm m) (norm_nonneg _) (norm_nonneg _)
    _ ≤ (K * Real.exp ((α / 2) * ‖L.vec m‖)) * (C * Real.exp (-α * ‖L.vec m‖)) :=
        mul_le_mul_of_nonneg_right (hKbound _ (norm_nonneg _)) (by positivity)
    _ = C * K * Real.exp (-(α / 2) * ‖L.vec m‖) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm K C]; congr 2; ring

private lemma summable_mode (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (k : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun m : Fin 2 → ℤ ↦ c m * Complex.exp (Complex.I * ⟪L.vec m, k⟫)) :=
  Summable.of_norm_bounded (summable_of_exp_decay L hc).norm fun m ↦ by
    have hre : (I * (⟪L.vec m, k⟫ : ℂ)).re = 0 := by simp
    simp [Complex.norm_exp, hre]

/-- `fourierSeriesSum L c` is reciprocal-periodic for any coefficient family `c`. -/
theorem isReciprocalPeriodic_fourierSeriesSum (L : Lattice2D) (c : (Fin 2 → ℤ) → ℂ) :
    L.IsReciprocalPeriodic (fourierSeriesSum L c) := by
  intro k p; simp only [fourierSeriesSum_def]; congr 1; ext m; congr 1
  rw [inner_add_right, L.inner_vec_recVec m p]
  have harg : I * ((⟪L.vec m, k⟫ + 2 * Real.pi * ((m 0 : ℝ) * p 0 + (m 1 : ℝ) * p 1) : ℝ) : ℂ) =
      I * (⟪L.vec m, k⟫ : ℂ) + ((m 0 * p 0 + m 1 * p 1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exponential decay of Fourier coefficients implies real-analyticity of `fourierSeriesSum L c`. -/
theorem analyticOnNhd_tsum_fourierSeries (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) :
    AnalyticOnNhd ℝ (fourierSeriesSum L c) Set.univ := by
  obtain ⟨C, hC, α, hα, hcm⟩ := hc
  set δ : ℝ := α / 4
  have hδ : 0 < δ := by positivity
  let Λ : (Fin 2 → ℤ) → ((Fin 2 → ℂ) →L[ℂ] ℂ) := fun m ↦
    (I * (L.vec m 0 : ℂ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
      (I * (L.vec m 1 : ℂ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
  have hcoord : ∀ m (j : Fin 2), |(L.vec m j : ℝ)| ≤ ‖L.vec m‖ := fun m j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (L.vec m) j
  have hΛ_norm : ∀ m, ‖Λ m‖ ≤ 2 * ‖L.vec m‖ := fun m ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
      calc ‖Λ m z‖ = ‖I * (L.vec m 0 : ℂ) * z 0 + I * (L.vec m 1 : ℂ) * z 1‖ := by
              simp [Λ, mul_assoc]
        _ ≤ |(L.vec m 0 : ℝ)| * ‖z 0‖ + |(L.vec m 1 : ℝ)| * ‖z 1‖ :=
              (norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])
        _ ≤ ‖L.vec m‖ * ‖z‖ + ‖L.vec m‖ * ‖z‖ := add_le_add
              (mul_le_mul (hcoord m 0) (norm_le_pi_norm z 0) (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (hcoord m 1) (norm_le_pi_norm z 1) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖L.vec m‖ * ‖z‖ := by ring
  let g : (Fin 2 → ℤ) → (Fin 2 → ℂ) → ℂ := fun m z ↦ c m * Complex.exp (Λ m z)
  let g' : (Fin 2 → ℤ) → (Fin 2 → ℂ) → ((Fin 2 → ℂ) →L[ℂ] ℂ) :=
    fun m z ↦ (c m * Complex.exp (Λ m z)) • Λ m
  have hg_deriv : ∀ m z, HasFDerivAt (g m) (g' m z) z := fun m z ↦
    ((Complex.hasDerivAt_exp (Λ m z)).const_mul (c m)).comp_hasFDerivAt z (Λ m).hasFDerivAt
  let S : Set (Fin 2 → ℂ) := Set.univ.pi fun _ ↦ {w : ℂ | -δ < w.im} ∩ {w : ℂ | w.im < δ}
  have hS_open : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ ↦
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hS_preconn : IsPreconnected S := (convex_pi fun _ _ ↦
    (convex_halfSpace_im_gt (-δ)).inter (convex_halfSpace_im_lt δ)).isPreconnected
  have h0S : (0 : Fin 2 → ℂ) ∈ S := fun _ _ ↦ ⟨by simpa using neg_lt_zero.mpr hδ, by simpa⟩
  let u : (Fin 2 → ℤ) → ℝ := fun m ↦ 2 * C * (‖L.vec m‖ ^ 1 * Real.exp (-(α / 2) * ‖L.vec m‖))
  have hu_summ : Summable u := (summable_pow_norm_vec_mul_exp L (half_pos hα) 1).mul_left (2 * C)
  have hg'_bound : ∀ m z, z ∈ S → ‖g' m z‖ ≤ u m := fun m z hz ↦ by
    have hre : (Λ m z).re ≤ (α / 2) * ‖L.vec m‖ := by
      have hre_eq : (Λ m z).re = -(L.vec m 0 * (z 0).im + L.vec m 1 * (z 1).im) := by
        simp [Λ, mul_re, add_re, ofReal_re, ofReal_im]; ring
      rw [hre_eq]
      calc -(L.vec m 0 * (z 0).im + L.vec m 1 * (z 1).im)
          ≤ |L.vec m 0| * |(z 0).im| + |L.vec m 1| * |(z 1).im| :=
            (neg_le_abs _).trans ((abs_add_le _ _).trans_eq (by simp [abs_mul]))
        _ ≤ ‖L.vec m‖ * δ + ‖L.vec m‖ * δ := add_le_add
            (mul_le_mul (hcoord m 0) (abs_le.2 ⟨(hz 0 (mem_univ 0)).1.le, (hz 0 (mem_univ 0)).2.le⟩)
              (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (hcoord m 1) (abs_le.2 ⟨(hz 1 (mem_univ 1)).1.le, (hz 1 (mem_univ 1)).2.le⟩)
              (abs_nonneg _) (norm_nonneg _))
        _ = (α / 2) * ‖L.vec m‖ := by dsimp only [δ]; ring
    calc ‖g' m z‖ = (‖c m‖ * Real.exp (Λ m z).re) * ‖Λ m‖ := by
            simp only [g', norm_smul, norm_mul, Complex.norm_exp]
      _ ≤ (C * Real.exp (-α * ‖L.vec m‖) * Real.exp ((α / 2) * ‖L.vec m‖)) * (2 * ‖L.vec m‖) :=
            mul_le_mul
              (mul_le_mul (hcm m) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) (by positivity))
              (hΛ_norm m) (norm_nonneg _) (by positivity)
      _ = u m := by
            dsimp only [u]; rw [pow_one, mul_assoc C, ← Real.exp_add]
            have hexp : -α * ‖L.vec m‖ + α / 2 * ‖L.vec m‖ = -(α / 2) * ‖L.vec m‖ := by ring
            rw [hexp]; ring
  have hg0 : Summable (fun m ↦ g m 0) := by
    simpa [g] using summable_of_exp_decay L ⟨C, hC, α, hα, hcm⟩
  have hF_diff : DifferentiableOn ℂ (fun z ↦ ∑' m, g m z) S := fun z hz ↦
    (hasFDerivAt_tsum_of_isPreconnected hu_summ hS_open hS_preconn
      (fun m w _ ↦ hg_deriv m w) hg'_bound h0S hg0 hz).differentiableAt.differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ (fun z ↦ ∑' m, g m z) S :=
    hF_diff.analyticOnNhd_of_finiteDimensional hS_open
  let embed : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.piMap fun _ : Fin 2 ↦ Complex.ofRealCLM).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  intro k _
  have heq : fourierSeriesSum L c = fun x ↦ ∑' m, g m (embed x) := by
    ext x; simp only [fourierSeriesSum_def, g]; congr 1; ext m; congr 2
    simp only [Λ, embed, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    change I * ((x 0 * L.vec m 0 + x 1 * L.vec m 1 : ℝ) : ℂ) =
      I * (L.vec m 0 : ℂ) * (x 0 : ℂ) + I * (L.vec m 1 : ℂ) * (x 1 : ℂ)
    push_cast; ring
  rw [heq]
  exact ((hF_an (embed k) (fun _ _ ↦ by simp [embed, neg_lt_zero.mpr hδ, hδ])).restrictScalars
    (𝕜 := ℝ)).comp (embed.analyticAt k)

/-- Recovery of Fourier coefficients `L.fourierCoeff (fourierSeriesSum L c) m = c m`. -/
theorem fourierCoeff_fourierSeriesSum (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : Summable c) (m : Fin 2 → ℤ) :
    L.fourierCoeff (fourierSeriesSum L c) m = c m := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have harea : (L.cellArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.cellArea_pos.ne'
  rw [Lattice2D.fourierCoeff_def]
  let F : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) → ℂ := fun n k ↦
    c n * (Complex.exp (-I * ⟪L.vec m, k⟫) * Complex.exp (I * ⟪L.vec n, k⟫))
  have hrew : (fun k ↦ Complex.exp (-I * ⟪L.vec m, k⟫) * fourierSeriesSum L c k) =
      fun k ↦ ∑' n, F n k := by
    ext k; rw [fourierSeriesSum_def, ← tsum_mul_left]; congr 1; ext n; dsimp only [F]; ring
  have hF_int : ∀ n, IntegrableOn (F n) L.recCell := fun n ↦ intRec L
    (continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))))
  have hF_sum : Summable (fun n ↦ ∫ k in L.recCell, ‖F n k‖) := by
    have heq : (fun n ↦ ∫ k in L.recCell, ‖F n k‖) =
        fun n ↦ ((2 * Real.pi) ^ 2 / L.cellArea) * ‖c n‖ := funext fun n ↦ by
      have hfn : (fun k ↦ ‖F n k‖) = fun _ ↦ ‖c n‖ := funext fun k ↦ by
        have h2 : (I * (⟪L.vec n, k⟫ : ℂ)).re = 0 := by simp
        simp [F, Complex.norm_exp, h2]
      rw [hfn, integral_recCell_const, smul_eq_mul]
    rw [heq]; exact hc.norm.mul_left _
  rw [hrew, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n, ∫ k in L.recCell, F n k =
      if m = n then c n * ((2 * Real.pi) ^ 2 / L.cellArea : ℂ) else 0 := fun n ↦ by
    dsimp only [F]; rw [integral_const_mul, integral_recCell_character_mul]; split_ifs <;> simp
  simp_rw [hterm]
  rw [tsum_eq_single m fun n hnm ↦ by simp [hnm.symm] ]
  simp only [↓reduceIte]; field_simp

private lemma fderiv_fourierSeriesSum_apply (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (k v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fourierSeriesSum L c) k v =
      ∑' m : Fin 2 → ℤ,
        (Complex.I * (⟪L.vec m, v⟫ : ℂ) * c m) * Complex.exp (Complex.I * ⟪L.vec m, k⟫) := by
  let μm : (Fin 2 → ℤ) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun m ↦ innerSL ℝ (L.vec m)
  let h : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun m x ↦ c m * Complex.exp (I * (μm m x : ℂ))
  let h' : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    fun m x ↦ (μm m).smulRight (c m * (Complex.exp (I * (μm m x : ℂ)) * I))
  have hh_deriv : ∀ m x, HasFDerivAt (h m) (h' m x) x := fun m x ↦ by
    let Lm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := (μm m).smulRight I
    have hLm : ∀ y, Lm y = I * (μm m y : ℂ) := fun y ↦ by simp [Lm, Complex.real_smul, mul_comm]
    have hexp := (((Complex.hasDerivAt_exp (Lm x)).const_mul (c m)).hasFDerivAt.restrictScalars
      ℝ).comp x Lm.hasFDerivAt
    refine (hexp.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y ↦ by simp [h, hLm])
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, Lm, h', hLm, Complex.real_smul]
    ring
  have hu : Summable (fun m ↦ ‖L.vec m‖ ^ 1 * ‖c m‖) :=
    summable_norm_vec_pow_mul_of_exp_decay L hc 1
  have hh'_bound : ∀ m x, ‖h' m x‖ ≤ ‖L.vec m‖ ^ 1 * ‖c m‖ := fun m x ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      have hexp_norm : ‖Complex.exp (I * (μm m x : ℂ))‖ = 1 := by
        have hre : (I * (μm m x : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      have hμw : ‖μm m w‖ ≤ ‖L.vec m‖ * ‖w‖ := by
        simpa [μm, Real.norm_eq_abs] using abs_real_inner_le_norm (L.vec m) w
      calc ‖h' m x w‖ = ‖μm m w‖ * ‖c m‖ := by simp [h', hexp_norm]
        _ ≤ (‖L.vec m‖ * ‖w‖) * ‖c m‖ := mul_le_mul_of_nonneg_right hμw (norm_nonneg _)
        _ = ‖L.vec m‖ ^ 1 * ‖c m‖ * ‖w‖ := by ring
  have hh0 : Summable (fun m ↦ h m 0) := by simpa [h, μm] using summable_of_exp_decay L hc
  have htsum := hasFDerivAt_tsum hu hh_deriv hh'_bound hh0 k
  have hf_eq : fourierSeriesSum L c = fun x ↦ ∑' m, h m x :=
    funext fun x ↦ fourierSeriesSum_def L c x
  rw [hf_eq, htsum.fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℂ v).map_tsum
    (Summable.of_norm_bounded hu fun m ↦ hh'_bound m k)).trans (tsum_congr fun m ↦ by
      simp only [ContinuousLinearMap.apply_apply, h', ContinuousLinearMap.smulRight_apply, μm,
        innerSL_apply_apply, Complex.real_smul]; ring)

/-- Termwise first Cartesian partial derivative `kDerivX` of `fourierSeriesSum L c`. -/
theorem kDerivX_fourierSeriesSum (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivX (fourierSeriesSum L c) k =
      ∑' m : Fin 2 → ℤ,
        (Complex.I * (L.vec m 0 : ℂ) * c m) * Complex.exp (Complex.I * ⟪L.vec m, k⟫) := by
  rw [kDerivX_def, fderiv_fourierSeriesSum_apply L hc]; congr 1; ext m; simp [PiLp.inner_apply]

/-- Termwise second Cartesian partial derivative `kDerivY` of `fourierSeriesSum L c`. -/
theorem kDerivY_fourierSeriesSum (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivY (fourierSeriesSum L c) k =
      ∑' m : Fin 2 → ℤ,
        (Complex.I * (L.vec m 1 : ℂ) * c m) * Complex.exp (Complex.I * ⟪L.vec m, k⟫) := by
  rw [kDerivY_def, fderiv_fourierSeriesSum_apply L hc]; congr 1; ext m; simp [PiLp.inner_apply]

/-- Termwise 2D Laplacian `laplacian2D` of `fourierSeriesSum L c`. -/
theorem laplacian2D_fourierSeriesSum (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (k : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D (fourierSeriesSum L c) k =
      ∑' m : Fin 2 → ℤ,
        (-((‖L.vec m‖ : ℂ) ^ 2) * c m) * Complex.exp (Complex.I * ⟪L.vec m, k⟫) := by
  have hc0 := exp_decay_mul_coord L hc 0
  have hc1 := exp_decay_mul_coord L hc 1
  have hdx : kDerivX (fourierSeriesSum L c) =
      fourierSeriesSum L (fun m ↦ I * (L.vec m 0 : ℂ) * c m) :=
    funext fun x ↦ (kDerivX_fourierSeriesSum L hc x).trans (fourierSeriesSum_def L _ x).symm
  have hdy : kDerivY (fourierSeriesSum L c) =
      fourierSeriesSum L (fun m ↦ I * (L.vec m 1 : ℂ) * c m) :=
    funext fun x ↦ (kDerivY_fourierSeriesSum L hc x).trans (fourierSeriesSum_def L _ x).symm
  rw [laplacian2D_def, hdx, hdy, kDerivX_fourierSeriesSum L hc0 k,
    kDerivY_fourierSeriesSum L hc1 k,
    ← (summable_mode L (exp_decay_mul_coord L hc0 0) k).tsum_add
      (summable_mode L (exp_decay_mul_coord L hc1 1) k)]
  congr 1; ext m
  have hnorm_sq : ((‖L.vec m‖ : ℂ) ^ 2) = (L.vec m 0 : ℂ) ^ 2 + (L.vec m 1 : ℂ) ^ 2 := by
    exact_mod_cast (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] :
      ‖L.vec m‖ ^ 2 = L.vec m 0 ^ 2 + L.vec m 1 ^ 2)
  rw [hnorm_sq]
  linear_combination (((L.vec m 0 : ℂ) ^ 2 + (L.vec m 1 : ℂ) ^ 2) * c m *
    Complex.exp (I * ⟪L.vec m, k⟫)) * I_sq

private lemma exists_add_recVec_mem_recCell (L : Lattice2D) (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ m : Fin 2 → ℤ, k + L.recVec m ∈ L.recCell := by
  let m : Fin 2 → ℤ := fun i ↦ -round (L.kEquiv.symm k i)
  refine ⟨m, fun i ↦ L.kEquiv.symm k i - round (L.kEquiv.symm k i), fun i _ ↦ ?_, ?_⟩
  · rw [mem_Icc]; simpa [neg_div] using abs_le.1 (abs_sub_round (L.kEquiv.symm k i))
  · have harg : (fun i ↦ (L.kEquiv.symm k i - round (L.kEquiv.symm k i) : ℝ)) =
        L.kEquiv.symm k + fun i ↦ (m i : ℝ) := by ext i; simp [m, sub_eq_add_neg]
    rw [harg, map_add, L.kEquiv.apply_symm_apply, L.kEquiv_int_eq_recVec]

/-- Pointwise Fourier inversion for real-analytic reciprocal-periodic functions on `L`. -/
theorem fourierSeriesSum_fourierCoeff_eq (L : Lattice2D) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hper : L.IsReciprocalPeriodic f)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierSeriesSum L (L.fourierCoeff f) k = f k := by
  have hc := exists_exp_decay_fourierCoeff_of_analytic_periodic L hf hper
  let g := fourierSeriesSum L (L.fourierCoeff f)
  have hg_cont : Continuous g := (analyticOnNhd_tsum_fourierSeries L hc).continuous
  let d : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ f x - g x
  have hd_cont : Continuous d := hf.continuous.sub hg_cont
  have hd_per : L.IsReciprocalPeriodic d := hper.sub (isReciprocalPeriodic_fourierSeriesSum L _)
  have hd_fc : ∀ m, L.fourierCoeff d m = 0 := fun m ↦ by
    have hch : Continuous (fun x ↦ Complex.exp (-I * ⟪L.vec m, x⟫)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.exp (-I * ⟪L.vec m, x⟫) * f x
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.exp (-I * ⟪L.vec m, x⟫) * g x
    have hsub : L.fourierCoeff d m = L.fourierCoeff f m - L.fourierCoeff g m := by
      simp only [Lattice2D.fourierCoeff_def, d, mul_sub]
      change _ * (∫ x in L.recCell, (f₁ x - f₂ x)) = _
      rw [integral_sub (f := f₁) (g := f₂) (intRec L (hch.mul hf.continuous))
        (intRec L (hch.mul hg_cont)), mul_sub]
    rw [hsub, fourierCoeff_fourierSeriesSum L (summable_of_exp_decay L hc) m, sub_self]
  have hparseval := hasSum_norm_sq_fourierCoeff L hd_cont hd_per
  simp only [hd_fc, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hparseval
  have hcoef_pos : 0 < L.cellArea / (2 * Real.pi) ^ 2 := by
    have harea := L.cellArea_pos; positivity
  have hint_zero : ∫ x in L.recCell, ‖d x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (hparseval.unique hasSum_zero)).resolve_left hcoef_pos.ne'
  have hcell := eq_zero_on_recCell_of_integral_eq_zero L (hd_cont.norm.pow 2)
    (fun _ ↦ sq_nonneg _) hint_zero
  obtain ⟨m, hm⟩ := exists_add_recVec_mem_recCell L k
  have hd0 : d (k + L.recVec m) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hcell _ hm))
  rw [hd_per k m] at hd0; exact (sub_eq_zero.mp hd0).symm

/-- Conjugate symmetry `ĉ_{-m} = conj ĉ_m` of Fourier coefficients of a real-valued function. -/
theorem fourierCoeff_ofReal_neg (L : Lattice2D) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : Fin 2 → ℤ) :
    L.fourierCoeff (fun k ↦ (u k : ℂ)) (-m) = star (L.fourierCoeff (fun k ↦ (u k : ℂ)) m) := by
  simp only [Lattice2D.fourierCoeff_def, RCLike.star_def, map_mul]
  have hcoef : (starRingEnd ℂ) ((L.cellArea : ℂ) / (2 * (Real.pi : ℂ)) ^ 2) =
      (L.cellArea : ℂ) / (2 * (Real.pi : ℂ)) ^ 2 := by norm_cast; exact Complex.conj_ofReal _
  rw [hcoef, ← integral_conj]; congr 1
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  rw [L.vec_neg, inner_neg_left, Complex.ofReal_neg, map_mul, Complex.conj_ofReal]; simp

/-- Conjugate-even coefficients `c (-m) = star (c m)` synthesize a purely real-valued series. -/
theorem fourierSeriesSum_im_eq_zero_of_neg_eq_star (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc : ∀ m : Fin 2 → ℤ, c (-m) = star (c m)) (k : EuclideanSpace ℝ (Fin 2)) :
    (fourierSeriesSum L c k).im = 0 := by
  rw [← Complex.conj_eq_iff_im]; change star (fourierSeriesSum L c k) = fourierSeriesSum L c k
  rw [fourierSeriesSum_def, tsum_star]
  have hterm : (fun m : Fin 2 → ℤ ↦ star (c m * Complex.exp (I * ⟪L.vec m, k⟫))) =
      fun m ↦ c (-m) * Complex.exp (I * ⟪L.vec (-m), k⟫) := by
    ext m; rw [star_mul', ← hc m, RCLike.star_def, ← Complex.exp_conj]; congr 2
    rw [L.vec_neg, inner_neg_left, Complex.ofReal_neg, map_mul, Complex.conj_ofReal]; simp
  rw [hterm]
  exact (Equiv.neg (Fin 2 → ℤ)).tsum_eq (fun m ↦ c m * Complex.exp (I * ⟪L.vec m, k⟫))

/-- A real-analytic reciprocal-periodic function `f` is real-valued iff `ĉ_{-m} = star ĉ_m`. -/
theorem im_eq_zero_iff_fourierCoeff_neg_eq_star (L : Lattice2D)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hper : L.IsReciprocalPeriodic f) :
    (∀ k, (f k).im = 0) ↔ ∀ m : Fin 2 → ℤ, L.fourierCoeff f (-m) = star (L.fourierCoeff f m) := by
  refine ⟨fun him m ↦ ?_, fun hsym k ↦ ?_⟩
  · have hf_re : f = fun k ↦ ((f k).re : ℂ) :=
      funext fun k ↦ Complex.ext (by simp) (by simp [him k])
    rw [hf_re]; exact fourierCoeff_ofReal_neg L (fun k ↦ (f k).re) m
  · rw [← fourierSeriesSum_fourierCoeff_eq L hf hper k]
    exact fourierSeriesSum_im_eq_zero_of_neg_eq_star L hsym k

/-! ### 2. Torus Poisson Equation -/

private lemma ofReal_fderiv_apply {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Differentiable ℝ u)
    (k v : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ u k v : ℂ) = fderiv ℝ (fun x ↦ (u x : ℂ)) k v :=
  (congrArg (fun T ↦ T v) (Complex.ofRealCLM.hasFDerivAt.comp k (hu k).hasFDerivAt).fderiv).symm

private lemma fderiv_apply_linear {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (a b c : ℝ)
    (k v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x ↦ a * f x + b * g x + c) k v = a * fderiv ℝ f k v + b * fderiv ℝ g k v := by
  have hd := (((hf k).hasFDerivAt.const_mul a).add ((hg k).hasFDerivAt.const_mul b)).add_const c
  simpa using congrArg (fun T ↦ T v) hd.fderiv

private lemma diff_kDerivX {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (kDerivX u) :=
  (((contDiff_succ_iff_fderiv.1 hu).2.2).clm_apply contDiff_const).differentiable one_ne_zero

private lemma diff_kDerivY {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (kDerivY u) :=
  (((contDiff_succ_iff_fderiv.1 hu).2.2).clm_apply contDiff_const).differentiable one_ne_zero

private lemma realPotential_props (L : Lattice2D) {c : (Fin 2 → ℤ) → ℂ}
    (hc_decay : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖c m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (hc_sym : ∀ m, c (-m) = star (c m)) (hc_zero : c 0 = 0) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ (fourierSeriesSum L c k).re
    AnalyticOnNhd ℝ u Set.univ ∧
      L.IsReciprocalPeriodic u ∧
      (∫ k in L.recCell, u k = 0) ∧
      (∀ k, ((kDerivX u k : ℝ) : ℂ) = kDerivX (fourierSeriesSum L c) k) ∧
      (∀ k, ((kDerivY u k : ℝ) : ℂ) = kDerivY (fourierSeriesSum L c) k) ∧
      (∀ k, ((laplacian2D u k : ℝ) : ℂ) = laplacian2D (fourierSeriesSum L c) k) := by
  intro u
  have hu_fn : (fun k ↦ (u k : ℂ)) = fourierSeriesSum L c := funext fun k ↦
    Complex.ext (by simp [u]) (by simp [fourierSeriesSum_im_eq_zero_of_neg_eq_star L hc_sym k])
  have hu_an : AnalyticOnNhd ℝ u Set.univ := fun k hk ↦
    (Complex.reCLM.analyticAt _).comp (analyticOnNhd_tsum_fourierSeries L hc_decay k hk)
  have hu_per : L.IsReciprocalPeriodic u := fun k m ↦
    congrArg Complex.re (isReciprocalPeriodic_fourierSeriesSum L c k m)
  have hu_int : ∫ k in L.recCell, u k = 0 := by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
    have harea : (L.cellArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.cellArea_pos.ne'
    have hfc0 := fourierCoeff_fourierSeriesSum L (summable_of_exp_decay L hc_decay) 0
    rw [hc_zero, Lattice2D.fourierCoeff_def] at hfc0
    simp only [L.vec_zero, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul] at hfc0
    have hint_c : ∫ k in L.recCell, fourierSeriesSum L c k = 0 :=
      (mul_eq_zero.mp hfc0).resolve_left (div_ne_zero harea (pow_ne_zero 2 h2pi))
    have hcomm : ((∫ k in L.recCell, u k : ℝ) : ℂ) = ∫ k in L.recCell, fourierSeriesSum L c k := by
      rw [← hu_fn]; exact (Complex.ofRealCLM.integral_comp_comm (intRec L hu_an.continuous)).symm
    exact Complex.ofReal_eq_zero.mp (hcomm.trans hint_c)
  have hu_c2 : ContDiff ℝ 2 u := hu_an.contDiff (n := 2)
  have hu_diff : Differentiable ℝ u := hu_c2.differentiable (by norm_num)
  have hdx : ∀ k, ((kDerivX u k : ℝ) : ℂ) = kDerivX (fourierSeriesSum L c) k := fun k ↦ by
    rw [← hu_fn, kDerivX_def, kDerivX_def]; exact ofReal_fderiv_apply hu_diff k _
  have hdy : ∀ k, ((kDerivY u k : ℝ) : ℂ) = kDerivY (fourierSeriesSum L c) k := fun k ↦ by
    rw [← hu_fn, kDerivY_def, kDerivY_def]; exact ofReal_fderiv_apply hu_diff k _
  have hlap : ∀ k, ((laplacian2D u k : ℝ) : ℂ) = laplacian2D (fourierSeriesSum L c) k := fun k ↦ by
    rw [laplacian2D_def, laplacian2D_def, Complex.ofReal_add]; congr 1
    · rw [kDerivX_def, ofReal_fderiv_apply (diff_kDerivX hu_c2), funext hdx, ← kDerivX_def]
    · rw [kDerivY_def, ofReal_fderiv_apply (diff_kDerivY hu_c2), funext hdy, ← kDerivY_def]
  exact ⟨hu_an, hu_per, hu_int, hdx, hdy, hlap⟩

/-- Mean-zero periodic Poisson potential solving `laplacian2D f = g` on `L.recCell`. -/
def torusPoissonPotential (L : Lattice2D) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑' m : Fin 2 → ℤ,
    if m = 0 then (0 : ℂ)
    else -(L.fourierCoeff (fun x ↦ (g x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
      Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re

theorem torusPoissonPotential_def (L : Lattice2D) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    torusPoissonPotential L g k =
      (∑' m : Fin 2 → ℤ,
        if m = 0 then (0 : ℂ)
        else -(L.fourierCoeff (fun x ↦ (g x : ℂ)) m / ((‖L.vec m‖ : ℂ) ^ 2)) *
          Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re := by
  unfold torusPoissonPotential; rfl

/-- Regularity, periodicity, zero-mean normalization, PDE satisfaction, and uniqueness up to
additive constants for `torusPoissonPotential L g`. -/
theorem torusPoissonPotential_spec (L : Lattice2D) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hper : L.IsReciprocalPeriodic g)
    (hint : ∫ k in L.recCell, g k = 0) :
    AnalyticOnNhd ℝ (torusPoissonPotential L g) Set.univ ∧
      L.IsReciprocalPeriodic (torusPoissonPotential L g) ∧
      (∫ k in L.recCell, torusPoissonPotential L g k = 0) ∧
      (∀ k, laplacian2D (torusPoissonPotential L g) k = g k) ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 f → L.IsReciprocalPeriodic f →
        (∀ k, laplacian2D f k = g k) → ∃ c : ℝ, ∀ k, f k = torusPoissonPotential L g k + c) := by
  let gℂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (g x : ℂ)
  have hgℂ_an : AnalyticOnNhd ℝ gℂ Set.univ := fun k hk ↦
    (Complex.ofRealCLM.analyticAt _).comp (hg k hk)
  obtain ⟨C, hC, α, hα, hg_dec⟩ :=
    exists_exp_decay_fourierCoeff_of_analytic_periodic L hgℂ_an hper.ofReal
  obtain ⟨c₀, hc₀, hvec_lb⟩ := L.exists_pos_le_norm_vec
  let cP : (Fin 2 → ℤ) → ℂ := fun m ↦
    if m = 0 then 0 else -(L.fourierCoeff gℂ m / ((‖L.vec m‖ : ℂ) ^ 2))
  have hpot_eq : torusPoissonPotential L g = fun k ↦ (fourierSeriesSum L cP k).re := by
    ext k; rw [torusPoissonPotential_def, fourierSeriesSum_def]
    congr 1; congr 1; ext m; dsimp only [cP, gℂ]; split_ifs <;> simp
  have hcP_decay : ∃ C' > (0 : ℝ), ∃ α' > (0 : ℝ),
      ∀ m, ‖cP m‖ ≤ C' * Real.exp (-α' * ‖L.vec m‖) := by
    refine ⟨C / c₀ ^ 2, div_pos hC (sq_pos_of_pos hc₀), α, hα, fun m ↦ ?_⟩
    by_cases hm : m = 0
    · simp only [cP, hm, ↓reduceIte, norm_zero]; positivity
    · simp only [cP, hm, ↓reduceIte, norm_neg, norm_div, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact (div_le_div₀ (by positivity) (hg_dec m) (sq_pos_of_pos hc₀)
        (pow_le_pow_left₀ hc₀.le (hvec_lb m hm) 2)).trans_eq (by ring)
  have hcP_sym : ∀ m, cP (-m) = star (cP m) := fun m ↦ by
    by_cases hm : m = 0
    · simp [cP, hm]
    · have hnm : -m ≠ 0 := neg_ne_zero.mpr hm
      dsimp only [cP, gℂ]
      simp only [hm, hnm, ↓reduceIte, L.vec_neg, norm_neg, fourierCoeff_ofReal_neg L g m,
        star_neg, star_div₀, RCLike.star_def, map_pow, Complex.conj_ofReal]
  obtain ⟨hu_an, hu_per, hu_int, _, _, hlap_coe⟩ := realPotential_props L hcP_decay hcP_sym rfl
  rw [← hpot_eq] at hu_an hu_per hu_int hlap_coe
  have hgℂ_zero : L.fourierCoeff gℂ 0 = 0 := by
    rw [Lattice2D.fourierCoeff_def]
    simp only [L.vec_zero, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show ∫ k in L.recCell, gℂ k = ((∫ k in L.recCell, g k : ℝ) : ℂ) from
      Complex.ofRealCLM.integral_comp_comm (intRec L hg.continuous), hint, ofReal_zero, mul_zero]
  have hlap_eq : ∀ k, laplacian2D (torusPoissonPotential L g) k = g k := fun k ↦ by
    apply Complex.ofReal_injective
    rw [hlap_coe k, laplacian2D_fourierSeriesSum L hcP_decay k]
    change _ = gℂ k
    rw [← fourierSeriesSum_fourierCoeff_eq L hgℂ_an hper.ofReal k, fourierSeriesSum_def]
    congr 1; ext m; by_cases hm : m = 0
    · subst hm; simp [cP, hgℂ_zero]
    · have hnz : (‖L.vec m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L.norm_vec_pos hm).ne'
      simp only [cP, hm, ↓reduceIte]; field_simp
  refine ⟨hu_an, hu_per, hu_int, hlap_eq, fun f hf hf_per hf_lap ↦ ?_⟩
  set u := torusPoissonPotential L g
  have hu_c2 : ContDiff ℝ 2 u := hu_an.contDiff (n := 2)
  have hdiff_lap : ∀ k, laplacian2D (fun x ↦ f x - u x) k = 0 := fun k ↦ by
    have hsub_fn : (fun x ↦ f x - u x) = fun x ↦ 1 * f x + (-1) * u x + 0 := by ext x; ring
    have hdx : kDerivX (fun x ↦ f x - u x) = fun x ↦ 1 * kDerivX f x + (-1) * kDerivX u x + 0 :=
      funext fun x ↦ by
        simp only [kDerivX_def]
        rw [hsub_fn, fderiv_apply_linear (hf.differentiable (by norm_num))
          (hu_c2.differentiable (by norm_num))]; ring
    have hdy : kDerivY (fun x ↦ f x - u x) = fun x ↦ 1 * kDerivY f x + (-1) * kDerivY u x + 0 :=
      funext fun x ↦ by
        simp only [kDerivY_def]
        rw [hsub_fn, fderiv_apply_linear (hf.differentiable (by norm_num))
          (hu_c2.differentiable (by norm_num))]; ring
    rw [laplacian2D_def, hdx, hdy, kDerivX_def,
      fderiv_apply_linear (diff_kDerivX hf) (diff_kDerivX hu_c2),
      kDerivY_def, fderiv_apply_linear (diff_kDerivY hf) (diff_kDerivY hu_c2)]
    have hfl := hf_lap k; have hul := hlap_eq k
    simp only [laplacian2D_def, kDerivX_def, kDerivY_def] at hfl hul ⊢
    linarith
  obtain ⟨c, hc⟩ := eq_const_of_laplacian2D_eq_zero L (hf.sub hu_c2) (hf_per.sub hu_per) hdiff_lap
  exact ⟨c, fun k ↦ eq_add_of_sub_eq' (by linarith [hc k])⟩

/-- Periodic Poisson solvability criterion: `laplacian2D f = g` admits a $C^2$ reciprocal-periodic
solution if and only if `∫ k in L.recCell, g k = 0`. -/
theorem torusPoisson_solvable_iff_integral_eq_zero (L : Lattice2D)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ)
    (hper : L.IsReciprocalPeriodic g) :
    (∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 f ∧ L.IsReciprocalPeriodic f ∧ ∀ k, laplacian2D f k = g k) ↔
      ∫ k in L.recCell, g k = 0 := by
  refine ⟨fun ⟨f, hf, hf_per, hf_lap⟩ ↦ ?_, fun hint ↦ ?_⟩
  · have hfx : ContDiff ℝ 1 (kDerivX f) :=
      ((contDiff_succ_iff_fderiv.1 hf).2.2).clm_apply contDiff_const
    have hfy : ContDiff ℝ 1 (kDerivY f) :=
      ((contDiff_succ_iff_fderiv.1 hf).2.2).clm_apply contDiff_const
    calc ∫ k in L.recCell, g k
        = ∫ k in L.recCell, (kDerivX (kDerivX f) k + kDerivY (kDerivY f) k) :=
            integral_congr_ae (.of_forall fun k ↦ (hf_lap k).symm.trans (laplacian2D_def f k))
      _ = (∫ k in L.recCell, kDerivX (kDerivX f) k) + ∫ k in L.recCell, kDerivY (kDerivY f) k :=
            integral_add
              (intRec L ((hfx.continuous_fderiv one_ne_zero).clm_apply continuous_const))
              (intRec L ((hfy.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      _ = 0 := by
            rw [integral_recCell_kDerivX_eq_zero L hfx hf_per.kDerivX,
              integral_recCell_kDerivY_eq_zero L hfy hf_per.kDerivY, add_zero]
  · obtain ⟨hu_an, hu_per, _, hlap, _⟩ := torusPoissonPotential_spec L hg hper hint
    exact ⟨torusPoissonPotential L g, hu_an.contDiff (n := 2), hu_per, hlap⟩

/-! ### 3. Two-Dimensional Torus Helmholtz--Hodge Decomposition -/

private lemma kDerivX_kDerivY_comm {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivX (kDerivY u) k = kDerivY (kDerivX u) k := by
  have hfd : Differentiable ℝ (fderiv ℝ u) :=
    ((contDiff_succ_iff_fderiv.1 hu).2.2).differentiable one_ne_zero
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hxy : kDerivX (kDerivY u) k = fderiv ℝ (fderiv ℝ u) k e₀ e₁ :=
    congrArg (fun T ↦ T e₀)
      ((ContinuousLinearMap.apply ℝ ℝ e₁).hasFDerivAt.comp k (hfd k).hasFDerivAt).fderiv
  have hyx : kDerivY (kDerivX u) k = fderiv ℝ (fderiv ℝ u) k e₁ e₀ :=
    congrArg (fun T ↦ T e₁)
      ((ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp k (hfd k).hasFDerivAt).fderiv
  rw [hxy, hyx]; exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq e₀ e₁

/-- Every $C^2$ scalar potential has curl-free gradient: `curl2D (grad2D ψ) = 0`. -/
theorem curl2D_grad2D_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (k : EuclideanSpace ℝ (Fin 2)) : curl2D (grad2D ψ) k = 0 := by
  simp only [curl2D_def, grad2D_apply_zero, grad2D_apply_one]
  exact sub_eq_zero.mpr (kDerivX_kDerivY_comm hψ k)

/-- Every $C^2$ scalar potential has divergence-free rotated gradient:
`div2D (perpGrad2D Φ) = 0`. -/
theorem div2D_perpGrad2D_eq_zero {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (k : EuclideanSpace ℝ (Fin 2)) : div2D (perpGrad2D Φ) k = 0 := by
  simp only [div2D_def, perpGrad2D_apply_zero, perpGrad2D_apply_one]
  have hneg : kDerivY (fun x ↦ -kDerivX Φ x) k = -kDerivY (kDerivX Φ) k := by
    simp only [kDerivY_def]
    rw [show (fun x ↦ -kDerivX Φ x) = fun x ↦ (-1) * kDerivX Φ x + 0 * kDerivX Φ x + 0 by
      ext x; ring, fderiv_apply_linear (diff_kDerivX hΦ) (diff_kDerivX hΦ)]; ring
  rw [hneg, kDerivX_kDerivY_comm hΦ k, add_neg_cancel]

private lemma div2D_linear_decomp {ψ Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hΦ : ContDiff ℝ 2 Φ) (h : EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2)) :
    div2D (fun x ↦ -grad2D ψ x + perpGrad2D Φ x + h) k = -laplacian2D ψ k := by
  have hc0 : (fun x ↦ (-grad2D ψ x + perpGrad2D Φ x + h) 0) =
      fun x ↦ (-1) * kDerivX ψ x + 1 * kDerivY Φ x + h 0 := by ext x; simp
  have hc1 : (fun x ↦ (-grad2D ψ x + perpGrad2D Φ x + h) 1) =
      fun x ↦ (-1) * kDerivY ψ x + (-1) * kDerivX Φ x + h 1 := by ext x; simp
  rw [div2D_def, hc0, hc1, kDerivX_def, fderiv_apply_linear (diff_kDerivX hψ) (diff_kDerivY hΦ),
    kDerivY_def, fderiv_apply_linear (diff_kDerivY hψ) (diff_kDerivX hΦ)]
  simp only [← kDerivX_def, ← kDerivY_def, kDerivX_kDerivY_comm hΦ k, laplacian2D_def]; ring

private lemma curl2D_linear_decomp {ψ Φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hΦ : ContDiff ℝ 2 Φ) (h : EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2)) :
    curl2D (fun x ↦ -grad2D ψ x + perpGrad2D Φ x + h) k = -laplacian2D Φ k := by
  have hc0 : (fun x ↦ (-grad2D ψ x + perpGrad2D Φ x + h) 0) =
      fun x ↦ (-1) * kDerivX ψ x + 1 * kDerivY Φ x + h 0 := by ext x; simp
  have hc1 : (fun x ↦ (-grad2D ψ x + perpGrad2D Φ x + h) 1) =
      fun x ↦ (-1) * kDerivY ψ x + (-1) * kDerivX Φ x + h 1 := by ext x; simp
  rw [curl2D_def, hc0, hc1, kDerivX_def, fderiv_apply_linear (diff_kDerivY hψ) (diff_kDerivX hΦ),
    kDerivY_def, fderiv_apply_linear (diff_kDerivX hψ) (diff_kDerivY hΦ)]
  simp only [← kDerivX_def, ← kDerivY_def, kDerivX_kDerivY_comm hψ k, laplacian2D_def]; ring

/-- Curl-free scalar potential `ψ` in `F = -grad2D ψ + perpGrad2D Φ + h`. -/
def helmholtzCurlFreePotential (L : Lattice2D)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑' m : Fin 2 → ℤ,
    if m = 0 then (0 : ℂ)
    else ((Complex.I * ((L.vec m 0 : ℂ) * L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) m +
        (L.vec m 1 : ℂ) * L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) m)) / ((‖L.vec m‖ : ℂ) ^ 2)) *
      Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re

theorem helmholtzCurlFreePotential_def (L : Lattice2D)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2)) :
    helmholtzCurlFreePotential L F k = (∑' m : Fin 2 → ℤ, if m = 0 then (0 : ℂ)
      else ((Complex.I * ((L.vec m 0 : ℂ) * L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) m +
        (L.vec m 1 : ℂ) * L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) m)) / ((‖L.vec m‖ : ℂ) ^ 2)) *
        Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re := by unfold helmholtzCurlFreePotential; rfl

/-- Divergence-free stream potential `Φ` in `F = -grad2D ψ + perpGrad2D Φ + h`. -/
def helmholtzDivFreePotential (L : Lattice2D)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑' m : Fin 2 → ℤ, if m = 0 then (0 : ℂ)
    else ((Complex.I * ((L.vec m 0 : ℂ) * L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) m -
      (L.vec m 1 : ℂ) * L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) m)) / ((‖L.vec m‖ : ℂ) ^ 2)) *
      Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re

theorem helmholtzDivFreePotential_def (L : Lattice2D)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (k : EuclideanSpace ℝ (Fin 2)) :
    helmholtzDivFreePotential L F k = (∑' m : Fin 2 → ℤ, if m = 0 then (0 : ℂ)
      else ((Complex.I * ((L.vec m 0 : ℂ) * L.fourierCoeff (fun x ↦ (F x 1 : ℂ)) m -
        (L.vec m 1 : ℂ) * L.fourierCoeff (fun x ↦ (F x 0 : ℂ)) m)) / ((‖L.vec m‖ : ℂ) ^ 2)) *
        Complex.exp (Complex.I * ⟪L.vec m, k⟫)).re := by unfold helmholtzDivFreePotential; rfl

/-- Constant harmonic (mean) component `(L.cellArea / (2π)^2) • ∫_{D*} F`. -/
def helmholtzHarmonicPart (L : Lattice2D)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (L.cellArea / (2 * Real.pi) ^ 2) • ∫ k in L.recCell, F k

theorem helmholtzHarmonicPart_def (L : Lattice2D)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    helmholtzHarmonicPart L F = (L.cellArea / (2 * Real.pi) ^ 2) • ∫ k in L.recCell, F k := by
  unfold helmholtzHarmonicPart; rfl

/-- Each Cartesian coordinate of `helmholtzHarmonicPart L F` equals the zero-mode Fourier
coefficient of the corresponding component of `F` when `F` is integrable on `L.recCell`. -/
theorem helmholtzHarmonicPart_apply_eq_fourierCoeff_zero (L : Lattice2D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : IntegrableOn F L.recCell)
    (i : Fin 2) :
    (helmholtzHarmonicPart L F i : ℂ) = L.fourierCoeff (fun x ↦ (F x i : ℂ)) 0 := by
  rw [helmholtzHarmonicPart_def, Lattice2D.fourierCoeff_def]
  simp only [L.vec_zero, inner_zero_left, ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    PiLp.smul_apply, smul_eq_mul, ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat]
  congr 1
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp := p.integral_comp_comm hF
  have hc := Complex.ofRealCLM.integral_comp_comm (p.integrable_comp hF)
  exact (congrArg (fun r : ℝ ↦ (r : ℂ)) hp.symm).trans hc.symm

private lemma helmholtz_coeff_decay (L : Lattice2D) {a b : (Fin 2 → ℤ) → ℂ}
    (ha : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖a m‖ ≤ C * Real.exp (-α * ‖L.vec m‖))
    (hb : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m, ‖b m‖ ≤ C * Real.exp (-α * ‖L.vec m‖)) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ m : Fin 2 → ℤ,
      ‖if m = 0 then (0 : ℂ)
        else (I * ((L.vec m 0 : ℂ) * a m + (L.vec m 1 : ℂ) * b m)) / ((‖L.vec m‖ : ℂ) ^ 2)‖ ≤
        C * Real.exp (-α * ‖L.vec m‖) := by
  obtain ⟨Ca, hCa, αa, hαa, ham⟩ := ha
  obtain ⟨Cb, hCb, αb, hαb, hbm⟩ := hb
  obtain ⟨c₀, hc₀, hlb⟩ := L.exists_pos_le_norm_vec
  set α := min αa αb
  refine ⟨(Ca + Cb) / c₀, div_pos (add_pos hCa hCb) hc₀, α, lt_min hαa hαb, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte, norm_zero]; positivity
  · simp only [hm, ↓reduceIte, norm_div, norm_mul, norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    have h0 : |(L.vec m 0 : ℝ)| ≤ ‖L.vec m‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (L.vec m) 0
    have h1 : |(L.vec m 1 : ℝ)| ≤ ‖L.vec m‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (L.vec m) 1
    have hexpa : Real.exp (-αa * ‖L.vec m‖) ≤ Real.exp (-α * ‖L.vec m‖) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left αa αb, norm_nonneg (L.vec m)])
    have hexpb : Real.exp (-αb * ‖L.vec m‖) ≤ Real.exp (-α * ‖L.vec m‖) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right αa αb, norm_nonneg (L.vec m)])
    have hnum : ‖(L.vec m 0 : ℂ) * a m + (L.vec m 1 : ℂ) * b m‖ ≤
        ‖L.vec m‖ * ((Ca + Cb) * Real.exp (-α * ‖L.vec m‖)) :=
      ((norm_add_le _ _).trans_eq (by simp [Real.norm_eq_abs])).trans
        ((add_le_add
          (mul_le_mul h0 ((ham m).trans (mul_le_mul_of_nonneg_left hexpa hCa.le))
            (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul h1 ((hbm m).trans (mul_le_mul_of_nonneg_left hexpb hCb.le))
            (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
    have hpos_v : 0 < ‖L.vec m‖ := L.norm_vec_pos hm
    calc ‖(L.vec m 0 : ℂ) * a m + (L.vec m 1 : ℂ) * b m‖ / ‖L.vec m‖ ^ 2
        ≤ (‖L.vec m‖ * ((Ca + Cb) * Real.exp (-α * ‖L.vec m‖))) / ‖L.vec m‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((Ca + Cb) * Real.exp (-α * ‖L.vec m‖)) / ‖L.vec m‖ := by field_simp
      _ ≤ ((Ca + Cb) / c₀) * Real.exp (-α * ‖L.vec m‖) :=
          (div_le_div_of_nonneg_left (by positivity) hc₀ (hlb m hm)).trans_eq (by ring)

private lemma helmholtz_sym (L : Lattice2D) {a b : (Fin 2 → ℤ) → ℂ}
    (ha : ∀ m, a (-m) = star (a m)) (hb : ∀ m, b (-m) = star (b m)) (m : Fin 2 → ℤ) :
    (if -m = 0 then (0 : ℂ)
      else (I * ((L.vec (-m) 0 : ℂ) * a (-m) + (L.vec (-m) 1 : ℂ) * b (-m))) /
        ((‖L.vec (-m)‖ : ℂ) ^ 2)) =
      star (if m = 0 then (0 : ℂ)
        else (I * ((L.vec m 0 : ℂ) * a m + (L.vec m 1 : ℂ) * b m)) / ((‖L.vec m‖ : ℂ) ^ 2)) := by
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, neg_ne_zero.mpr hm, ↓reduceIte, L.vec_neg, norm_neg, PiLp.neg_apply, ofReal_neg,
      ha m, hb m, star_div₀, star_mul', star_add, RCLike.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_pow]; ring

private lemma orthog_grad_perpGrad (L : Lattice2D) {ψ Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_per : L.IsReciprocalPeriodic ψ)
    (hΦ : ContDiff ℝ 2 Φ) (hΦ_per : L.IsReciprocalPeriodic Φ) :
    ∫ k in L.recCell, ⟪-grad2D ψ k, perpGrad2D Φ k⟫ = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hΦx : ContDiff ℝ 1 (kDerivX Φ) :=
    ((contDiff_succ_iff_fderiv.1 hΦ).2.2).clm_apply contDiff_const
  have hΦy : ContDiff ℝ 1 (kDerivY Φ) :=
    ((contDiff_succ_iff_fderiv.1 hΦ).2.2).clm_apply contDiff_const
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ -(kDerivX ψ k * kDerivY Φ k)
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ kDerivY ψ k * kDerivX Φ k
  have hinner : (fun k ↦ ⟪-grad2D ψ k, perpGrad2D Φ k⟫) = fun k ↦ f₁ k + f₂ k := by
    ext k; simp [f₁, f₂, PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hinner, integral_add (f := f₁) (g := f₂)
    (intRec L ((diff_kDerivX hψ).continuous.mul hΦy.continuous).neg)
    (intRec L ((diff_kDerivY hψ).continuous.mul hΦx.continuous))]
  have hneg1 : ∫ k in L.recCell, f₁ k = -(∫ k in L.recCell, kDerivX ψ k * kDerivY Φ k) :=
    integral_neg (f := fun k ↦ kDerivX ψ k * kDerivY Φ k)
  have hx' : ∫ k in L.recCell, kDerivX ψ k * kDerivY Φ k =
      -∫ k in L.recCell, kDerivX (kDerivY Φ) k * ψ k := by
    simpa [mul_comm] using integral_recCell_mul_kDerivX L hΦy hΦ_per.kDerivY hψ1 hψ_per
  have hy' : ∫ k in L.recCell, kDerivY ψ k * kDerivX Φ k =
      -∫ k in L.recCell, kDerivY (kDerivX Φ) k * ψ k := by
    simpa [mul_comm] using integral_recCell_mul_kDerivY L hΦx hΦ_per.kDerivX hψ1 hψ_per
  have hcomm_eq : (∫ k in L.recCell, kDerivX (kDerivY Φ) k * ψ k) =
      ∫ k in L.recCell, kDerivY (kDerivX Φ) k * ψ k :=
    integral_congr_ae (.of_forall fun k ↦ by dsimp only; rw [kDerivX_kDerivY_comm hΦ k])
  dsimp only [f₂]; linarith

private lemma orthog_grad_const (L : Lattice2D) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_per : L.IsReciprocalPeriodic ψ) (h : EuclideanSpace ℝ (Fin 2)) :
    (∫ k in L.recCell, ⟪-grad2D ψ k, h⟫ = 0) ∧ (∫ k in L.recCell, ⟪perpGrad2D ψ k, h⟫ = 0) := by
  have hx_c : Continuous (kDerivX ψ) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hy_c : Continuous (kDerivY ψ) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hx0 := integral_recCell_kDerivX_eq_zero L hψ hψ_per
  have hy0 := integral_recCell_kDerivY_eq_zero L hψ hψ_per
  refine ⟨?_, ?_⟩
  · have heq : (fun k ↦ ⟪-grad2D ψ k, h⟫) =
        fun k ↦ -(h 0) * kDerivX ψ k + -(h 1) * kDerivY ψ k := by
      ext k; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [heq, integral_add (f := fun k ↦ -(h 0) * kDerivX ψ k) (g := fun k ↦ -(h 1) * kDerivY ψ k)
      (intRec L (hx_c.const_mul _)) (intRec L (hy_c.const_mul _)),
      integral_const_mul, integral_const_mul, hx0, hy0, mul_zero, mul_zero, add_zero]
  · have heq : (fun k ↦ ⟪perpGrad2D ψ k, h⟫) =
        fun k ↦ h 0 * kDerivY ψ k + -(h 1) * kDerivX ψ k := by
      ext k; simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [heq, integral_add (f := fun k ↦ h 0 * kDerivY ψ k) (g := fun k ↦ -(h 1) * kDerivX ψ k)
      (intRec L (hy_c.const_mul _)) (intRec L (hx_c.const_mul _)),
      integral_const_mul, integral_const_mul, hy0, hx0, mul_zero, mul_zero, add_zero]

/-- **Two-Dimensional Torus Helmholtz--Hodge Decomposition.** Every real-analytic
reciprocal-periodic vector field `F` on `EuclideanSpace ℝ (Fin 2)` decomposes uniquely (up to
additive constants in the potentials) into a curl-free gradient `-grad2D ψ`, a divergence-free
rotated gradient `perpGrad2D Φ`, and its constant harmonic mean `helmholtzHarmonicPart L F`, with
pairwise $L^2(D^*)$ orthogonality and Parseval/Pythagorean energy splitting. -/
theorem helmholtz_hodge_decomposition (L : Lattice2D)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : AnalyticOnNhd ℝ F Set.univ) (hper : L.IsReciprocalPeriodic F) :
    (AnalyticOnNhd ℝ (helmholtzCurlFreePotential L F) Set.univ ∧
      AnalyticOnNhd ℝ (helmholtzDivFreePotential L F) Set.univ) ∧
    (L.IsReciprocalPeriodic (helmholtzCurlFreePotential L F) ∧
      L.IsReciprocalPeriodic (helmholtzDivFreePotential L F)) ∧
    ((∫ k in L.recCell, helmholtzCurlFreePotential L F k = 0) ∧
      (∫ k in L.recCell, helmholtzDivFreePotential L F k = 0)) ∧
    (∀ k, F k = -grad2D (helmholtzCurlFreePotential L F) k +
      perpGrad2D (helmholtzDivFreePotential L F) k + helmholtzHarmonicPart L F) ∧
    ((∀ k, laplacian2D (helmholtzCurlFreePotential L F) k = -div2D F k) ∧
      (∀ k, laplacian2D (helmholtzDivFreePotential L F) k = -curl2D F k)) ∧
    ((∀ k, curl2D (grad2D (helmholtzCurlFreePotential L F)) k = 0) ∧
      (∀ k, div2D (perpGrad2D (helmholtzDivFreePotential L F)) k = 0)) ∧
    ((∫ k in L.recCell,
        ⟪-grad2D (helmholtzCurlFreePotential L F) k,
          perpGrad2D (helmholtzDivFreePotential L F) k⟫ = 0) ∧
      (∫ k in L.recCell,
        ⟪-grad2D (helmholtzCurlFreePotential L F) k, helmholtzHarmonicPart L F⟫ = 0) ∧
      (∫ k in L.recCell,
        ⟪perpGrad2D (helmholtzDivFreePotential L F) k, helmholtzHarmonicPart L F⟫ = 0) ∧
      (∫ k in L.recCell, ‖F k‖ ^ 2 =
        (∫ k in L.recCell, ‖grad2D (helmholtzCurlFreePotential L F) k‖ ^ 2) +
          (∫ k in L.recCell, ‖perpGrad2D (helmholtzDivFreePotential L F) k‖ ^ 2) +
          ((2 * Real.pi) ^ 2 / L.cellArea) * ‖helmholtzHarmonicPart L F‖ ^ 2)) ∧
    (∀ (ψ' Φ' : EuclideanSpace ℝ (Fin 2) → ℝ) (h' : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 ψ' → L.IsReciprocalPeriodic ψ' → ContDiff ℝ 2 Φ' → L.IsReciprocalPeriodic Φ' →
      (∀ k, F k = -grad2D ψ' k + perpGrad2D Φ' k + h') →
      h' = helmholtzHarmonicPart L F ∧
        grad2D ψ' = grad2D (helmholtzCurlFreePotential L F) ∧
        perpGrad2D Φ' = perpGrad2D (helmholtzDivFreePotential L F) ∧
        (∃ c₁ : ℝ, ∀ k, ψ' k = helmholtzCurlFreePotential L F k + c₁) ∧
        (∃ c₂ : ℝ, ∀ k, Φ' k = helmholtzDivFreePotential L F k + c₂)) := by
  let fx : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (F x 0 : ℂ)
  let fy : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (F x 1 : ℂ)
  have hfx_an : AnalyticOnNhd ℝ fx Set.univ := fun k hk ↦ (Complex.ofRealCLM.analyticAt _).comp
    (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _).comp (hF k hk))
  have hfy_an : AnalyticOnNhd ℝ fy Set.univ := fun k hk ↦ (Complex.ofRealCLM.analyticAt _).comp
    (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _).comp (hF k hk))
  have hfx_per : L.IsReciprocalPeriodic fx := fun k m ↦ by simp [fx, hper k m]
  have hfy_per : L.IsReciprocalPeriodic fy := fun k m ↦ by simp [fy, hper k m]
  have hd_fx := exists_exp_decay_fourierCoeff_of_analytic_periodic L hfx_an hfx_per
  have hd_fy := exists_exp_decay_fourierCoeff_of_analytic_periodic L hfy_an hfy_per
  have hd_nfx : ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
      ∀ m, ‖-L.fourierCoeff fx m‖ ≤ C * Real.exp (-α * ‖L.vec m‖) := by
    obtain ⟨C, hC, α, hα, hb⟩ := hd_fx; exact ⟨C, hC, α, hα, fun m ↦ by simpa using hb m⟩
  let cψ : (Fin 2 → ℤ) → ℂ := fun m ↦ if m = 0 then 0 else
    (I * ((L.vec m 0 : ℂ) * L.fourierCoeff fx m + (L.vec m 1 : ℂ) * L.fourierCoeff fy m)) /
      ((‖L.vec m‖ : ℂ) ^ 2)
  let cΦ : (Fin 2 → ℤ) → ℂ := fun m ↦ if m = 0 then 0 else
    (I * ((L.vec m 0 : ℂ) * L.fourierCoeff fy m + (L.vec m 1 : ℂ) * (-L.fourierCoeff fx m))) /
      ((‖L.vec m‖ : ℂ) ^ 2)
  have hψ_eq : helmholtzCurlFreePotential L F = fun k ↦ (fourierSeriesSum L cψ k).re := by
    ext k; rw [helmholtzCurlFreePotential_def, fourierSeriesSum_def]
    congr 1; congr 1; ext m; dsimp only [cψ, fx, fy]; split_ifs <;> simp
  have hΦ_eq : helmholtzDivFreePotential L F = fun k ↦ (fourierSeriesSum L cΦ k).re := by
    ext k; rw [helmholtzDivFreePotential_def, fourierSeriesSum_def]
    congr 1; congr 1; ext m; dsimp only [cΦ, fx, fy]; split_ifs <;> simp [sub_eq_add_neg]
  have hcψ_dec := helmholtz_coeff_decay L hd_fx hd_fy
  have hcΦ_dec := helmholtz_coeff_decay L hd_fy hd_nfx
  have hcψ_sym : ∀ m, cψ (-m) = star (cψ m) :=
    helmholtz_sym L (fourierCoeff_ofReal_neg L fun x ↦ F x 0)
      (fourierCoeff_ofReal_neg L fun x ↦ F x 1)
  have hcΦ_sym : ∀ m, cΦ (-m) = star (cΦ m) :=
    helmholtz_sym (b := fun m ↦ -L.fourierCoeff fx m) L
      (fourierCoeff_ofReal_neg L fun x ↦ F x 1) fun m ↦ by
        rw [show fx = fun x ↦ (F x 0 : ℂ) from rfl, fourierCoeff_ofReal_neg L (fun x ↦ F x 0) m,
          star_neg]
  obtain ⟨hψ_an, hψ_per, hψ_int, hψ_dx, hψ_dy, _⟩ :=
    realPotential_props (c := cψ) L hcψ_dec hcψ_sym rfl
  obtain ⟨hΦ_an, hΦ_per, hΦ_int, hΦ_dx, hΦ_dy, _⟩ :=
    realPotential_props (c := cΦ) L hcΦ_dec hcΦ_sym rfl
  rw [← hψ_eq] at hψ_an hψ_per hψ_int hψ_dx hψ_dy
  rw [← hΦ_eq] at hΦ_an hΦ_per hΦ_int hΦ_dx hΦ_dy
  set ψ := helmholtzCurlFreePotential L F
  set Φ := helmholtzDivFreePotential L F
  set h := helmholtzHarmonicPart L F
  have hψ_c2 : ContDiff ℝ 2 ψ := hψ_an.contDiff (n := 2)
  have hΦ_c2 : ContDiff ℝ 2 Φ := hΦ_an.contDiff (n := 2)
  have hF_int : IntegrableOn F L.recCell := intRec L hF.continuous
  have hnsq : ∀ m : Fin 2 → ℤ, ((‖L.vec m‖ : ℂ) ^ 2) = (L.vec m 0 : ℂ) ^ 2 + (L.vec m 1 : ℂ) ^ 2 :=
    fun m ↦ by
      exact_mod_cast (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] :
        ‖L.vec m‖ ^ 2 = L.vec m 0 ^ 2 + L.vec m 1 ^ 2)
  have hrecon : ∀ k, F k = -grad2D ψ k + perpGrad2D Φ k + h := fun k ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]; constructor
    · apply Complex.ofReal_injective
      simp only [PiLp.add_apply, PiLp.neg_apply, grad2D_apply_zero, perpGrad2D_apply_zero,
        ofReal_add, ofReal_neg, hψ_dx k, hΦ_dy k, h,
        helmholtzHarmonicPart_apply_eq_fourierCoeff_zero L hF_int 0]
      rw [kDerivX_fourierSeriesSum L hcψ_dec k, kDerivY_fourierSeriesSum L hcΦ_dec k]
      have hsψ := summable_mode L (exp_decay_mul_coord L hcψ_dec 0) k
      have hsΦ := summable_mode L (exp_decay_mul_coord L hcΦ_dec 1) k
      have h0_ite := (hasSum_ite_eq (0 : Fin 2 → ℤ) (L.fourierCoeff fx 0)).summable
      rw [← tsum_neg, ← hsψ.neg.tsum_add hsΦ, ← (hasSum_ite_eq (0 : Fin 2 → ℤ)
        (L.fourierCoeff fx 0)).tsum_eq, ← (hsψ.neg.add hsΦ).tsum_add h0_ite]
      change fx k = _; rw [← fourierSeriesSum_fourierCoeff_eq L hfx_an hfx_per k,
        fourierSeriesSum_def]
      congr 1; ext m; by_cases hm : m = 0
      · subst hm; simp [fx]
      · have hnz : (‖L.vec m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L.norm_vec_pos hm).ne'
        simp only [hm, ↓reduceIte, add_zero]; field_simp; rw [hnsq m]
        ring_nf; rw [I_sq]; ring
    · apply Complex.ofReal_injective
      simp only [PiLp.add_apply, PiLp.neg_apply, grad2D_apply_one, perpGrad2D_apply_one,
        ofReal_add, ofReal_neg, hψ_dy k, hΦ_dx k, h,
        helmholtzHarmonicPart_apply_eq_fourierCoeff_zero L hF_int 1]
      rw [kDerivY_fourierSeriesSum L hcψ_dec k, kDerivX_fourierSeriesSum L hcΦ_dec k]
      have hsψ := summable_mode L (exp_decay_mul_coord L hcψ_dec 1) k
      have hsΦ := summable_mode L (exp_decay_mul_coord L hcΦ_dec 0) k
      have h0_ite := (hasSum_ite_eq (0 : Fin 2 → ℤ) (L.fourierCoeff fy 0)).summable
      rw [← tsum_neg, ← tsum_neg, ← hsψ.neg.tsum_add hsΦ.neg, ← (hasSum_ite_eq (0 : Fin 2 → ℤ)
        (L.fourierCoeff fy 0)).tsum_eq, ← (hsψ.neg.add hsΦ.neg).tsum_add h0_ite]
      change fy k = _; rw [← fourierSeriesSum_fourierCoeff_eq L hfy_an hfy_per k,
        fourierSeriesSum_def]
      congr 1; ext m; by_cases hm : m = 0
      · subst hm; simp [fy]
      · have hnz : (‖L.vec m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (L.norm_vec_pos hm).ne'
        simp only [hm, ↓reduceIte, add_zero]; field_simp; rw [hnsq m]
        ring_nf; rw [I_sq]; ring
  have hF_eq : F = fun x ↦ -grad2D ψ x + perpGrad2D Φ x + h := funext hrecon
  have hlap_ψ : ∀ k, laplacian2D ψ k = -div2D F k := fun k ↦ by
    rw [hF_eq, div2D_linear_decomp hψ_c2 hΦ_c2 h k, neg_neg]
  have hlap_Φ : ∀ k, laplacian2D Φ k = -curl2D F k := fun k ↦ by
    rw [hF_eq, curl2D_linear_decomp hψ_c2 hΦ_c2 h k, neg_neg]
  have horth1 := orthog_grad_perpGrad L hψ_c2 hψ_per hΦ_c2 hΦ_per
  have horth2 := (orthog_grad_const L (hψ_c2.of_le (by norm_num)) hψ_per h).1
  have horth3 := (orthog_grad_const L (hΦ_c2.of_le (by norm_num)) hΦ_per h).2
  have intAdd : ∀ {u v : EuclideanSpace ℝ (Fin 2) → ℝ},
      Integrable u (volume.restrict L.recCell) → Integrable v (volume.restrict L.recCell) →
      Integrable (fun k ↦ u k + v k) (volume.restrict L.recCell) :=
    fun {u v} hu hv ↦ funext (Pi.add_apply u v) ▸ hu.add hv
  have hpythag : ∫ k in L.recCell, ‖F k‖ ^ 2 =
      (∫ k in L.recCell, ‖grad2D ψ k‖ ^ 2) + (∫ k in L.recCell, ‖perpGrad2D Φ k‖ ^ 2) +
        ((2 * Real.pi) ^ 2 / L.cellArea) * ‖h‖ ^ 2 := by
    have hgc : Continuous (grad2D ψ) := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi (Fin.forall_fin_two.2 ⟨(diff_kDerivX hψ_c2).continuous,
        (diff_kDerivY hψ_c2).continuous⟩))
    have hpc : Continuous (perpGrad2D Φ) := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi (Fin.forall_fin_two.2 ⟨(diff_kDerivY hΦ_c2).continuous,
        (diff_kDerivX hΦ_c2).continuous.neg⟩))
    have hpt : ∀ k, ‖F k‖ ^ 2 =
        (‖grad2D ψ k‖ ^ 2 + ‖perpGrad2D Φ k‖ ^ 2 + ‖h‖ ^ 2) +
          (2 * ⟪-grad2D ψ k, perpGrad2D Φ k⟫ + 2 * ⟪-grad2D ψ k, h⟫ +
            2 * ⟪perpGrad2D Φ k, h⟫) := fun k ↦ by
      rw [hrecon k]
      simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.neg_apply]; ring
    have hcg : Continuous fun k ↦ ‖grad2D ψ k‖ ^ 2 := hgc.norm.pow 2
    have hcp : Continuous fun k ↦ ‖perpGrad2D Φ k‖ ^ 2 := hpc.norm.pow 2
    have hch : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ ‖h‖ ^ 2 := continuous_const
    have hc12 : Continuous fun k ↦ 2 * ⟪-grad2D ψ k, perpGrad2D Φ k⟫ :=
      (Continuous.inner (𝕜 := ℝ) hgc.neg hpc).const_mul 2
    have hc13 : Continuous fun k ↦ 2 * ⟪-grad2D ψ k, h⟫ :=
      (Continuous.inner (𝕜 := ℝ) hgc.neg continuous_const).const_mul 2
    have hc23 : Continuous fun k ↦ 2 * ⟪perpGrad2D Φ k, h⟫ :=
      (Continuous.inner (𝕜 := ℝ) hpc continuous_const).const_mul 2
    have ig := intRec L hcg; have ip := intRec L hcp; have ih := intRec L hch
    have i12 := intRec L hc12; have i13 := intRec L hc13; have i23 := intRec L hc23
    rw [integral_congr_ae (.of_forall hpt),
      integral_add (intAdd (intAdd ig ip) ih) (intAdd (intAdd i12 i13) i23),
      integral_add (intAdd ig ip) ih, integral_add ig ip,
      integral_add (intAdd i12 i13) i23, integral_add i12 i13,
      integral_const_mul, integral_const_mul, integral_const_mul,
      horth1, horth2, horth3, integral_recCell_const, smul_eq_mul]; ring
  refine ⟨⟨hψ_an, hΦ_an⟩, ⟨hψ_per, hΦ_per⟩, ⟨hψ_int, hΦ_int⟩, hrecon, ⟨hlap_ψ, hlap_Φ⟩,
    ⟨curl2D_grad2D_eq_zero hψ_c2, div2D_perpGrad2D_eq_zero hΦ_c2⟩,
    ⟨horth1, horth2, horth3, hpythag⟩,
    fun ψ' Φ' h' hψ'_c2 hψ'_per hΦ'_c2 hΦ'_per hF' ↦ ?_⟩
  have hh_eq : h' = h := by
    have intNeg : ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ},
        Integrable u (volume.restrict L.recCell) →
        Integrable (fun k ↦ -u k) (volume.restrict L.recCell) :=
      fun {u} hu ↦ funext (Pi.neg_apply u) ▸ hu.neg
    have hψ'1 : ContDiff ℝ 1 ψ' := hψ'_c2.of_le (by norm_num)
    have hΦ'1 : ContDiff ℝ 1 Φ' := hΦ'_c2.of_le (by norm_num)
    have hgx := integral_recCell_kDerivX_eq_zero L hψ'1 hψ'_per
    have hgy := integral_recCell_kDerivY_eq_zero L hψ'1 hψ'_per
    have hpx := integral_recCell_kDerivX_eq_zero L hΦ'1 hΦ'_per
    have hpy := integral_recCell_kDerivY_eq_zero L hΦ'1 hΦ'_per
    have icx := intRec L (diff_kDerivX hψ'_c2).continuous
    have icy := intRec L (diff_kDerivY hψ'_c2).continuous
    have idx := intRec L (diff_kDerivX hΦ'_c2).continuous
    have idy := intRec L (diff_kDerivY hΦ'_c2).continuous
    ext i
    have hproj : ∫ k in L.recCell, F k i = ((2 * Real.pi) ^ 2 / L.cellArea) * h' i := by
      revert i; rw [Fin.forall_fin_two]; constructor
      · have hf0 : (fun k ↦ F k 0) = fun k ↦ (-kDerivX ψ' k + kDerivY Φ' k) + h' 0 := by
          ext k; simp [hF' k]
        rw [hf0, integral_add (intAdd (intNeg icx) idy) (intRec L continuous_const),
          integral_add (intNeg icx) idy, integral_neg, hgx, hpy,
          integral_recCell_const, smul_eq_mul]; ring
      · have hf1 : (fun k ↦ F k 1) = fun k ↦ (-kDerivY ψ' k + -kDerivX Φ' k) + h' 1 := by
          ext k; simp [hF' k]
        rw [hf1, integral_add (intAdd (intNeg icy) (intNeg idx)) (intRec L continuous_const),
          integral_add (intNeg icy) (intNeg idx), integral_neg, integral_neg, hgy, hpx,
          integral_recCell_const, smul_eq_mul]; ring
    have hp := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hF_int
    change (∫ x in L.recCell, F x i) = (∫ x in L.recCell, F x) i at hp
    have hh_i : h i = (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, F k i := by
      dsimp only [h]; rw [helmholtzHarmonicPart_def, PiLp.smul_apply, smul_eq_mul, ← hp]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harea : L.cellArea ≠ 0 := L.cellArea_pos.ne'
    rw [hh_i, hproj]; field_simp
  have hF'_fn : F = fun x ↦ -grad2D ψ' x + perpGrad2D Φ' x + h' := funext hF'
  have hlap_ψ' : ∀ k, laplacian2D ψ' k = -div2D F k := fun k ↦ by
    rw [hF'_fn, div2D_linear_decomp hψ'_c2 hΦ'_c2 h' k, neg_neg]
  have hlap_Φ' : ∀ k, laplacian2D Φ' k = -curl2D F k := fun k ↦ by
    rw [hF'_fn, curl2D_linear_decomp hψ'_c2 hΦ'_c2 h' k, neg_neg]
  obtain ⟨_, _, _, _, huniq_ψ⟩ := torusPoissonPotential_spec L (analyticOnNhd_div2D hF).neg
    hper.div2D.neg ((torusPoisson_solvable_iff_integral_eq_zero L
      (analyticOnNhd_div2D hF).neg hper.div2D.neg).mp ⟨ψ, hψ_c2, hψ_per, hlap_ψ⟩)
  obtain ⟨_, _, _, _, huniq_Φ⟩ := torusPoissonPotential_spec L (analyticOnNhd_curl2D hF).neg
    hper.curl2D.neg ((torusPoisson_solvable_iff_integral_eq_zero L
      (analyticOnNhd_curl2D hF).neg hper.curl2D.neg).mp ⟨Φ, hΦ_c2, hΦ_per, hlap_Φ⟩)
  obtain ⟨a₁, ha₁⟩ := huniq_ψ ψ hψ_c2 hψ_per hlap_ψ
  obtain ⟨a₂, ha₂⟩ := huniq_ψ ψ' hψ'_c2 hψ'_per hlap_ψ'
  obtain ⟨b₁, hb₁⟩ := huniq_Φ Φ hΦ_c2 hΦ_per hlap_Φ
  obtain ⟨b₂, hb₂⟩ := huniq_Φ Φ' hΦ'_c2 hΦ'_per hlap_Φ'
  have hc₁ : ∀ k, ψ' k = ψ k + (a₂ - a₁) := fun k ↦ by linarith [ha₁ k, ha₂ k]
  have hc₂ : ∀ k, Φ' k = Φ k + (b₂ - b₁) := fun k ↦ by linarith [hb₁ k, hb₂ k]
  have hadd_const : ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : Differentiable ℝ u) (d : ℝ)
      (k v : EuclideanSpace ℝ (Fin 2)), fderiv ℝ (fun x ↦ u x + d) k v = fderiv ℝ u k v :=
    fun u hu d k v ↦ by
      rw [show (fun x ↦ u x + d) = fun x ↦ 1 * u x + 0 * u x + d by ext x; ring,
        fderiv_apply_linear hu hu]; ring
  have hgrad_eq : grad2D ψ' = grad2D ψ := by
    ext k i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      simp only [grad2D_apply_zero, grad2D_apply_one, kDerivX_def, kDerivY_def, funext hc₁,
        hadd_const ψ (hψ_c2.differentiable (by norm_num))]
  have hperp_eq : perpGrad2D Φ' = perpGrad2D Φ := by
    ext k i; revert i; rw [Fin.forall_fin_two]; constructor <;>
      simp only [perpGrad2D_apply_zero, perpGrad2D_apply_one, kDerivX_def, kDerivY_def, funext hc₂,
        hadd_const Φ (hΦ_c2.differentiable (by norm_num))]
  exact ⟨hh_eq, hgrad_eq, hperp_eq, ⟨a₂ - a₁, hc₁⟩, ⟨b₂ - b₁, hc₂⟩⟩

/-! ### 4. Unit Square Lattice and Non-Degenerate Trigonometric Witness -/

/-- The unit planar square lattice spanned by `![1, 0]` and `![0, 1]`. -/
def squareLattice2D : Lattice2D where
  a₁ := WithLp.toLp 2 ![1, 0]
  a₂ := WithLp.toLp 2 ![0, 1]
  linIndep := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc
    fin_cases i <;> simpa [Fin.sum_univ_two] using h0

@[simp] theorem squareLattice2D_det : squareLattice2D.det = 1 := by
  simp [Lattice2D.det_def, squareLattice2D]

@[simp] theorem squareLattice2D_cellArea : squareLattice2D.cellArea = 1 := by
  simp [Lattice2D.cellArea_def]

/-- Concrete real-analytic `(2π ℤ)²`-periodic vector field `k ↦ ![sin(k₀) + 1, cos(k₀) + 2]`
having non-zero curl-free, divergence-free, and harmonic Helmholtz--Hodge components. -/
def squareLatticeTrigField (k : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin (k 0) + 1, Real.cos (k 0) + 2]

theorem squareLatticeTrigField_def (k : EuclideanSpace ℝ (Fin 2)) :
    squareLatticeTrigField k = WithLp.toLp 2 ![Real.sin (k 0) + 1, Real.cos (k 0) + 2] := by
  unfold squareLatticeTrigField; rfl

/-- Non-vacuity of `helmholtz_hodge_decomposition` on `squareLattice2D`: `squareLatticeTrigField`
satisfies all hypotheses and has non-zero curl-free, divergence-free, and harmonic parts. -/
theorem squareLatticeTrigField_helmholtz_nonvacuous :
    AnalyticOnNhd ℝ squareLatticeTrigField Set.univ ∧
      squareLattice2D.IsReciprocalPeriodic squareLatticeTrigField ∧
      -grad2D (helmholtzCurlFreePotential squareLattice2D squareLatticeTrigField) ≠ 0 ∧
      perpGrad2D (helmholtzDivFreePotential squareLattice2D squareLatticeTrigField) ≠ 0 ∧
      helmholtzHarmonicPart squareLattice2D squareLatticeTrigField ≠ 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hF_smul : squareLatticeTrigField = fun k ↦
      (Real.sin (p₀ k) + 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
        (Real.cos (p₀ k) + 2) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext k i; fin_cases i <;> simp [squareLatticeTrigField_def, p₀]
  have hF_an : AnalyticOnNhd ℝ squareLatticeTrigField Set.univ := fun k _ ↦ by
    rw [hF_smul]
    exact (((Real.analyticAt_sin.comp (p₀.analyticAt k)).add analyticAt_const).smul
      analyticAt_const).add
      (((Real.analyticAt_cos.comp (p₀.analyticAt k)).add analyticAt_const).smul analyticAt_const)
  have hrec0 : ∀ m : Fin 2 → ℤ, squareLattice2D.recVec m 0 = (m 0 : ℝ) * (2 * Real.pi) := fun m ↦ by
    rw [Lattice2D.recVec_def]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Lattice2D.b₁_apply_zero, Lattice2D.b₂_apply_zero, squareLattice2D_det]; simp [squareLattice2D]
  have hF_per : squareLattice2D.IsReciprocalPeriodic squareLatticeTrigField := fun k m ↦ by
    ext i; fin_cases i <;>
      simp [squareLatticeTrigField_def, hrec0 m, Real.sin_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi]
  let ψw : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ Real.cos (p₀ k)
  let Φw : EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ -Real.sin (p₀ k)
  let hw : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hψw_c2 : ContDiff ℝ 2 ψw := Real.contDiff_cos.comp p₀.contDiff
  have hΦw_c2 : ContDiff ℝ 2 Φw := (Real.contDiff_sin.comp p₀.contDiff).neg
  have hψw_per : squareLattice2D.IsReciprocalPeriodic ψw := fun k m ↦ by
    simp [ψw, p₀, hrec0 m, Real.cos_add_int_mul_two_pi]
  have hΦw_per : squareLattice2D.IsReciprocalPeriodic Φw := fun k m ↦ by
    simp [Φw, p₀, hrec0 m, Real.sin_add_int_mul_two_pi]
  have hp0_e0 : p₀ (EuclideanSpace.single 0 1) = 1 := by simp [p₀]
  have hp0_e1 : p₀ (EuclideanSpace.single 1 1) = 0 := by simp [p₀]
  have hd_cos : ∀ k, HasFDerivAt ψw ((-Real.sin (k 0)) • p₀) k := fun k ↦
    (Real.hasDerivAt_cos (p₀ k)).comp_hasFDerivAt k p₀.hasFDerivAt
  have hd_sin : ∀ k, HasFDerivAt Φw ((-Real.cos (k 0)) • p₀) k := fun k ↦ by
    rw [neg_smul]; exact ((Real.hasDerivAt_sin (p₀ k)).comp_hasFDerivAt k p₀.hasFDerivAt).neg
  have hsplit : ∀ k, squareLatticeTrigField k = -grad2D ψw k + perpGrad2D Φw k + hw := fun k ↦ by
    ext i; fin_cases i <;> simp [squareLatticeTrigField_def, hw, grad2D_apply_zero,
      grad2D_apply_one, perpGrad2D_apply_zero, perpGrad2D_apply_one, kDerivX_def, kDerivY_def,
      (hd_cos k).fderiv, (hd_sin k).fderiv, hp0_e0, hp0_e1]
  obtain ⟨_, _, _, _, _, _, _, huniq⟩ := helmholtz_hodge_decomposition squareLattice2D hF_an hF_per
  obtain ⟨hh_eq, hgrad_eq, hperp_eq, _, _⟩ := huniq ψw Φw hw hψw_c2 hψw_per hΦw_c2 hΦw_per hsplit
  refine ⟨hF_an, hF_per, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hval := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      g (WithLp.toLp 2 ![Real.pi / 2, 0]) 0) (hgrad_eq.trans (neg_eq_zero.mp h0))
    simp [grad2D_apply_zero, kDerivX_def, (hd_cos _).fderiv, hp0_e0] at hval
  · have hval := congrArg (fun g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      g 0 1) (hperp_eq.trans h0)
    simp [perpGrad2D_apply_one, kDerivX_def, (hd_sin _).fderiv, hp0_e0] at hval
  · have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hh_eq.trans h0)
    simp [hw] at hval

end Fourier
