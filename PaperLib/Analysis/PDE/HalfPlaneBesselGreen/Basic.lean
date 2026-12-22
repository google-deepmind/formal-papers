module

public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
public import TauCeti.Analysis.PDE.HeatKernel.Resolvent

import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Planar Bessel Fundamental Solution and Upper Half-Plane Dirichlet Green Kernel

Develops the real-variable kernel theory of the planar screened Poisson (Bessel) operator
`-\Delta + I` on `EuclideanSpace ℝ (Fin 2)` — realized via the upstream heat resolvent kernel
`TauCeti.heatResolventKernel 1` — and its homogeneous Dirichlet Green function on the open upper
half-plane `upperHalfPlane = {x | 0 < x 1}`.

## Main declarations

* `Real.strictAntiOn_besselK`, `Real.strictAntiOn_besselK_zero`: strict antitonicity of
  `Real.besselK ν` on `(0, ∞)`.
* `PDE.upperHalfPlane`, `PDE.reflectSecond`: the open planar upper half-plane and
  the involutive, measure-preserving linear isometry `(x₀, x₁) ↦ (x₀, -x₁)`.
* `PDE.heatResolventKernel_one_eq_besselK`: identifies the planar heat resolvent kernel
  `TauCeti.heatResolventKernel 1` with Macdonald's fundamental solution `(2π)⁻¹ K₀(‖x‖)`, together
  with positivity, strict radial antitonicity, logarithmic small-argument and Gaussian–exponential
  large-argument bounds, scaled agreement with `TauCeti.besselKernel 2`, global `L^p(ℝ²)`
  membership for all `1 ≤ p < ∞` (including `p = 1, 2, 4`), and endpoint sharpness
  `not_memLp_heatResolventKernel_one_top`.
* `PDE.besselGreenHalfPlane`: the upper half-plane Dirichlet Green function
  `G₁(x - y) - G₁(reflectSecond x - y)`, with symmetry, horizontal translation invariance, boundary
  vanishing, strict interior positivity, strict upward vertical-shift monotonicity, Dirichlet
  heat-kernel subordination, horizontal-slice evenness and strict antitonicity, and concrete
  positive witness `besselGreenHalfPlane_witness_pos`.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

/-! ### Strict antitonicity of Macdonald's `besselK` on `(0, ∞)` -/

namespace Real

/-- Macdonald's modified Bessel function `Real.besselK ν` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselK (ν : ℝ) : StrictAntiOn (besselK ν) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [besselK_def, besselK_def, ← sub_pos,
    ← integral_sub (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx)
      (integrableOn_exp_neg_mul_cosh_mul_cosh ν hy)]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : (Function.support fun t : ℝ ↦
        exp (-x * cosh t) * cosh (ν * t) - exp (-y * cosh t) * cosh (ν * t)) = univ := by
      refine eq_univ_iff_forall.mpr fun t ↦ ne_of_gt (sub_pos.mpr ?_)
      exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by nlinarith [cosh_pos t])) (cosh_pos _)
    rw [hsupp, univ_inter]
    simp
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t _ ↦ sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [cosh_pos t])) (cosh_pos _).le
  · exact (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx).sub
      (integrableOn_exp_neg_mul_cosh_mul_cosh ν hy)

/-- `Real.besselK 0` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselK_zero : StrictAntiOn (besselK 0) (Ioi 0) :=
  strictAntiOn_besselK 0

end Real

namespace PDE

/-! ### 1. Open planar upper half-plane and horizontal-axis reflection -/

/-- The open upper half-plane `{x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}`. -/
def upperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 1}

/-- Unfolds `upperHalfPlane` to `{x | 0 < x 1}`. -/
theorem upperHalfPlane_def :
    upperHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by rfl

@[simp, grind =]
theorem mem_upperHalfPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ upperHalfPlane ↔ 0 < x 1 := by rfl

/-- `upperHalfPlane` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

/-- `upperHalfPlane` is Borel measurable. -/
theorem measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane :=
  isOpen_upperHalfPlane.measurableSet

/-- `upperHalfPlane` is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane := fun _ hx _ hy _ _ ha hb hab ↦ by
  simp only [mem_upperHalfPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; linarith
  · nlinarith

/-- `upperHalfPlane` is nonempty, witnessed by `!₂[0, 1]`. -/
theorem nonempty_upperHalfPlane : upperHalfPlane.Nonempty :=
  ⟨!₂[0, 1], by simp⟩

/-- Orthogonal reflection `(x₀, x₁) ↦ (x₀, -x₁)` across the horizontal axis `{x | x 1 = 0}` on
`EuclideanSpace ℝ (Fin 2)`, bundled as a linear isometry equivalence. -/
def reflectSecond : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change x 0 ^ 2 + (-x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    ring

/-- Coordinate formula for `reflectSecond`. -/
theorem reflectSecond_def (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSecond x = !₂[x 0, -x 1] := by rfl

@[simp, grind =]
theorem reflectSecond_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSecond x 0 = x 0 := by rfl

@[simp, grind =]
theorem reflectSecond_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSecond x 1 = -x 1 := by rfl

@[simp, grind =]
theorem reflectSecond_symm : reflectSecond.symm = reflectSecond := by rfl

@[simp, grind =]
theorem reflectSecond_reflectSecond (x : EuclideanSpace ℝ (Fin 2)) :
    reflectSecond (reflectSecond x) = x :=
  reflectSecond.left_inv x

/-- `reflectSecond` is an involution on `EuclideanSpace ℝ (Fin 2)`. -/
theorem reflectSecond_involutive : Function.Involutive reflectSecond :=
  reflectSecond_reflectSecond

/-- `reflectSecond` preserves the Euclidean norm. -/
theorem norm_reflectSecond (x : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectSecond x‖ = ‖x‖ :=
  reflectSecond.norm_map x

/-- `reflectSecond` preserves two-dimensional Lebesgue measure. -/
theorem measurePreserving_reflectSecond :
    MeasurePreserving reflectSecond volume volume :=
  reflectSecond.measurePreserving

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp

/-! ### 2. Planar heat resolvent kernel `TauCeti.heatResolventKernel 1` and `Real.besselK 0` -/

private lemma heatKernel_plane_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatKernel t x = (4 * π * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_plane]
  norm_num
  rw [Real.rpow_neg_one]
  ring

private lemma not_integrableOn_exp_neg_div_Ioi :
    ¬ IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (π / u)) (Ioi 0) := by
  intro hint
  have hIoc : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (π / u)) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hinv : IntegrableOn (fun u : ℝ ↦ (π * Real.exp (-1)) * u⁻¹) (Ioc 0 1) := by
    refine hIoc.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (by have := hu.1; positivity)]
    have hexp : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
    calc π * Real.exp (-1) * u⁻¹ = Real.exp (-1) * (π / u) := by ring
      _ ≤ Real.exp (-u) * (π / u) :=
        mul_le_mul_of_nonneg_right hexp (div_nonneg Real.pi_pos.le hu.1.le)
  have hinv' : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.congr_fun (hinv.const_mul (π * Real.exp (-1))⁻¹)
      (fun u _ ↦ ?_) measurableSet_Ioc
    field_simp [Real.pi_pos.ne', (Real.exp_pos (-1)).ne']
  exact (intervalIntegrable_inv_iff.mp hinv').resolve_left (by norm_num) left_mem_uIcc

/-- For `x ≠ 0`, the subordinated heat-kernel integrand `t ↦ exp (-t) * heatKernel t x` is
integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_heatKernel {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * TauCeti.heatKernel t x) (Ioi 0) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr2 : 0 < ‖x‖ / 2 := half_pos hr
  have himg : (fun u : ℝ ↦ ‖x‖ / 2 * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ mul_pos hr2 hu, fun ht ↦ ⟨2 / ‖x‖ * t, by positivity, ?_⟩⟩
    field_simp [hr.ne']
  have hd : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ ‖x‖ / 2 * u) (‖x‖ / 2) (Ioi 0) u := fun u _ ↦
    (((hasDerivAt_id' u).const_mul (‖x‖ / 2)).congr_deriv (mul_one _)).hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
    (mul_right_injective₀ hr2.ne').injOn]
  refine IntegrableOn.congr_fun ((Real.integrableOn_bassetMacdonald 0 hr).const_mul (4 * π)⁻¹)
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, abs_of_pos hr2, heatKernel_plane_apply, zero_sub, Real.rpow_neg_one]
  have hexp : -(‖x‖ / 2 * u) + -‖x‖ ^ 2 / (4 * (‖x‖ / 2 * u)) = -(‖x‖ / 2) * (u + u⁻¹) := by
    field_simp [hr.ne', hu.ne']
    ring
  have hmul : ‖x‖ / 2 * (Real.exp (-(‖x‖ / 2 * u)) *
        ((4 * π * (‖x‖ / 2 * u))⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * (‖x‖ / 2 * u))))) =
      (4 * π)⁻¹ * u⁻¹ *
        (Real.exp (-(‖x‖ / 2 * u)) * Real.exp (-‖x‖ ^ 2 / (4 * (‖x‖ / 2 * u)))) := by
    field_simp [hr.ne', hu.ne', Real.pi_pos.ne']
  rw [hmul, ← Real.exp_add, hexp]
  ring

/-- At the origin of `ℝ²`, the integral defining `TauCeti.heatResolventKernel 1 0` diverges, so
the totalized Bochner integral takes the value `0`. -/
@[simp, grind =]
theorem heatResolventKernel_one_zero :
    TauCeti.heatResolventKernel 1 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [TauCeti.heatResolventKernel_apply]
  have hcongr : EqOn
      (fun t : ℝ ↦ Real.exp (-(1 * t)) * TauCeti.heatKernel t (0 : EuclideanSpace ℝ (Fin 2)))
      (fun t : ℝ ↦ (4 * π ^ 2)⁻¹ * (Real.exp (-t) * (π / t))) (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [one_mul, heatKernel_plane_apply, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    field_simp [ht.ne', Real.pi_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_undef not_integrableOn_exp_neg_div_Ioi, mul_zero]

/-- **Planar Bessel representation of the heat resolvent kernel**: for every
`x : EuclideanSpace ℝ (Fin 2)`, `TauCeti.heatResolventKernel 1 x = (2 * π)⁻¹ * Real.besselK 0 ‖x‖`.
-/
theorem heatResolventKernel_one_eq_besselK (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatResolventKernel 1 x = (2 * π)⁻¹ * Real.besselK 0 ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [heatResolventKernel_one_zero, norm_zero, Real.besselK_def,
      integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos 0 le_rfl),
      mul_zero]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hr2 : 0 < ‖x‖ / 2 := half_pos hr
    have himg : (fun u : ℝ ↦ ‖x‖ / 2 * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t
      simp only [mem_image, mem_Ioi]
      refine ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ mul_pos hr2 hu, fun ht ↦ ⟨2 / ‖x‖ * t, by positivity, ?_⟩⟩
      field_simp [hr.ne']
    have hd : ∀ u ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun u : ℝ ↦ ‖x‖ / 2 * u) (‖x‖ / 2) (Ioi 0) u := fun u _ ↦
      (((hasDerivAt_id' u).const_mul (‖x‖ / 2)).congr_deriv (mul_one _)).hasDerivWithinAt
    rw [TauCeti.heatResolventKernel_apply]
    simp_rw [one_mul]
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
      (mul_right_injective₀ hr2.ne').injOn]
    have hcongr : ∫ u in Ioi (0 : ℝ),
          |‖x‖ / 2| • (Real.exp (-(‖x‖ / 2 * u)) * TauCeti.heatKernel (‖x‖ / 2 * u) x) =
        (4 * π)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ ((0 : ℝ) - 1) * Real.exp (-(‖x‖ / 2) * (u + u⁻¹)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [smul_eq_mul, abs_of_pos hr2, heatKernel_plane_apply, zero_sub, Real.rpow_neg_one]
      have hexp : -(‖x‖ / 2 * u) + -‖x‖ ^ 2 / (4 * (‖x‖ / 2 * u)) = -(‖x‖ / 2) * (u + u⁻¹) := by
        field_simp [hr.ne', hu.ne']
        ring
      have hmul : ‖x‖ / 2 * (Real.exp (-(‖x‖ / 2 * u)) *
            ((4 * π * (‖x‖ / 2 * u))⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * (‖x‖ / 2 * u))))) =
          (4 * π)⁻¹ * u⁻¹ *
            (Real.exp (-(‖x‖ / 2 * u)) * Real.exp (-‖x‖ ^ 2 / (4 * (‖x‖ / 2 * u)))) := by
        field_simp [hr.ne', hu.ne', Real.pi_pos.ne']
      rw [hmul, ← Real.exp_add, hexp]
      ring
    rw [hcongr, Real.besselK_eq_basset_integral 0 hr]
    ring

/-- Difference symmetry `G_λ(x - y) = G_λ(y - x)` for `TauCeti.heatResolventKernel`. -/
theorem heatResolventKernel_sub_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : ℝ) (x y : E) :
    TauCeti.heatResolventKernel lam (x - y) = TauCeti.heatResolventKernel lam (y - x) := by
  rw [← neg_sub y x, TauCeti.heatResolventKernel_neg]

/-- Invariance of `TauCeti.heatResolventKernel` under any linear isometry. -/
@[simp, grind =]
theorem heatResolventKernel_comp_linearIsometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (lam : ℝ) (L : E →ₗᵢ[ℝ] E) (x : E) :
    TauCeti.heatResolventKernel lam (L x) = TauCeti.heatResolventKernel lam x :=
  TauCeti.heatResolventKernel_eq_of_norm_eq lam (L.norm_map x)

@[simp, grind =]
theorem heatResolventKernel_reflectSecond (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatResolventKernel lam (reflectSecond x) = TauCeti.heatResolventKernel lam x :=
  TauCeti.heatResolventKernel_eq_of_norm_eq lam (reflectSecond.norm_map x)

/-- Strict positivity `0 < TauCeti.heatResolventKernel 1 x` away from the origin in `ℝ²`. -/
theorem heatResolventKernel_one_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < TauCeti.heatResolventKernel 1 x := by
  rw [heatResolventKernel_one_eq_besselK]
  exact mul_pos (by positivity) (Real.besselK_pos 0 (norm_pos_iff.mpr hx))

@[simp, grind =]
theorem heatResolventKernel_one_pos_iff {x : EuclideanSpace ℝ (Fin 2)} :
    0 < TauCeti.heatResolventKernel 1 x ↔ x ≠ 0 := by
  refine ⟨fun h hx ↦ ?_, heatResolventKernel_one_pos⟩
  rw [hx, heatResolventKernel_one_zero] at h
  exact lt_irrefl 0 h

/-- Strict radial antitonicity: for `x ≠ 0` and `‖x‖ < ‖y‖` in `ℝ²`,
`TauCeti.heatResolventKernel 1 y < TauCeti.heatResolventKernel 1 x`. -/
theorem heatResolventKernel_one_lt_of_norm_lt {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hxy : ‖x‖ < ‖y‖) :
    TauCeti.heatResolventKernel 1 y < TauCeti.heatResolventKernel 1 x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := hx0.trans hxy
  rw [heatResolventKernel_one_eq_besselK, heatResolventKernel_one_eq_besselK]
  exact mul_lt_mul_of_pos_left (Real.strictAntiOn_besselK_zero hx0 hy0 hxy) (by positivity)

/-- Radial antitonicity: for `x ≠ 0` and `‖x‖ ≤ ‖y‖` in `ℝ²`,
`TauCeti.heatResolventKernel 1 y ≤ TauCeti.heatResolventKernel 1 x`. -/
theorem heatResolventKernel_one_le_of_norm_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    TauCeti.heatResolventKernel 1 y ≤ TauCeti.heatResolventKernel 1 x := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · exact (TauCeti.heatResolventKernel_eq_of_norm_eq 1 heq.symm).le
  · exact (heatResolventKernel_one_lt_of_norm_lt hx hlt).le

/-- `TauCeti.heatResolventKernel 1` is continuous on `ℝ² \ {0}`. -/
theorem continuousOn_heatResolventKernel_one_compl_zero :
    ContinuousOn (TauCeti.heatResolventKernel 1) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun x ↦ (2 * π)⁻¹ * Real.besselK 0 ‖x‖ :=
    funext heatResolventKernel_one_eq_besselK
  rw [heq]
  have hk : ContinuousOn (Real.besselK 0) (Ioi 0) :=
    (Real.contDiffOn_besselK_Ioi 0).continuousOn
  refine continuousOn_const.mul (hk.comp continuous_norm.continuousOn ?_)
  intro x hx
  exact norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx)

/-- `TauCeti.heatResolventKernel 1` is Borel measurable on `ℝ²`. -/
@[fun_prop]
theorem measurable_heatResolventKernel_one :
    Measurable (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  classical
  have hpiece : (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) =
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))).piecewise
        (TauCeti.heatResolventKernel 1) (fun _ ↦ 0) := by
    ext x
    by_cases hx : x = 0
    · subst hx; simp
    · simp [Set.piecewise_eq_of_mem _ _ _ (mem_compl_singleton_iff.mpr hx)]
  rw [hpiece]
  exact continuousOn_heatResolventKernel_one_compl_zero.measurable_piecewise
    continuous_const.continuousOn (measurableSet_singleton 0).compl

/-! ### 3. Quantitative small-argument and large-argument bounds -/

/-- Small-argument logarithmic bound: for `x ≠ 0` with `‖x‖ ≤ 2`,
`TauCeti.heatResolventKernel 1 x ≤ (2 * π)⁻¹ * (Real.log (2 / ‖x‖) + Real.exp (-1))`. -/
theorem heatResolventKernel_one_le_log_of_norm_le_two {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hx2 : ‖x‖ ≤ 2) :
    TauCeti.heatResolventKernel 1 x ≤ (2 * π)⁻¹ * (Real.log (2 / ‖x‖) + Real.exp (-1)) := by
  rw [heatResolventKernel_one_eq_besselK]
  exact mul_le_mul_of_nonneg_left
    (Real.besselK_zero_le_log_two_div_add_exp_neg_one (norm_pos_iff.mpr hx) hx2) (by positivity)

/-- Gaussian–exponential upper bound on `ℝ² \ {0}`: for `x ≠ 0`,
`TauCeti.heatResolventKernel 1 x ≤ (2 * π)⁻¹ * √(π / (2 * ‖x‖)) * Real.exp (-‖x‖)`. -/
theorem heatResolventKernel_one_le_sqrt_mul_exp_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    TauCeti.heatResolventKernel 1 x ≤ (2 * π)⁻¹ * √(π / (2 * ‖x‖)) * Real.exp (-‖x‖) := by
  rw [heatResolventKernel_one_eq_besselK, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.besselK_zero_le_sqrt_pi_div_two_mul_exp_neg (norm_pos_iff.mpr hx)) (by positivity)

/-- Sharp exponential upper bound for `2 ≤ ‖x‖`:
`TauCeti.heatResolventKernel 1 x ≤ (4 * √π)⁻¹ * Real.exp (-‖x‖)`. -/
theorem heatResolventKernel_one_le_const_mul_exp_neg_of_two_le_norm
    {x : EuclideanSpace ℝ (Fin 2)} (hx2 : 2 ≤ ‖x‖) :
    TauCeti.heatResolventKernel 1 x ≤ (4 * √π)⁻¹ * Real.exp (-‖x‖) := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hxne : x ≠ 0 := norm_pos_iff.mp hx0
  refine (heatResolventKernel_one_le_sqrt_mul_exp_neg hxne).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hrad : √(π / (2 * ‖x‖)) ≤ √π / 2 := by
    calc √(π / (2 * ‖x‖)) ≤ √(π / 4) := by
          apply Real.sqrt_le_sqrt
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
      _ = √π / 2 := by
          rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two]
  calc (2 * π)⁻¹ * √(π / (2 * ‖x‖)) ≤ (2 * π)⁻¹ * (√π / 2) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
    _ = (4 * √π)⁻¹ := by
        have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        linarith

/-- Exponential half-rate upper bound with explicit constant `(4 * √π)⁻¹` for `2 ≤ ‖x‖`. -/
theorem heatResolventKernel_one_le_const_mul_exp_neg_half_of_two_le_norm
    {x : EuclideanSpace ℝ (Fin 2)} (hx2 : 2 ≤ ‖x‖) :
    TauCeti.heatResolventKernel 1 x ≤ (4 * √π)⁻¹ * Real.exp (-‖x‖ / 2) := by
  refine (heatResolventKernel_one_le_const_mul_exp_neg_of_two_le_norm hx2).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- Unit-prefactor exponential half-rate upper bound for `2 ≤ ‖x‖`:
`TauCeti.heatResolventKernel 1 x ≤ Real.exp (-‖x‖ / 2)`. -/
theorem heatResolventKernel_one_le_exp_neg_half_of_two_le_norm
    {x : EuclideanSpace ℝ (Fin 2)} (hx2 : 2 ≤ ‖x‖) :
    TauCeti.heatResolventKernel 1 x ≤ Real.exp (-‖x‖ / 2) := by
  refine (heatResolventKernel_one_le_const_mul_exp_neg_half_of_two_le_norm hx2).trans ?_
  have hpi1 : 1 ≤ √π := by
    rw [Real.le_sqrt zero_le_one Real.pi_pos.le]
    linarith [Real.two_le_pi]
  have hinv : (4 * √π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le).trans_eq (one_mul _)

/-! ### 4. Relation to `TauCeti.besselKernel 2` and planar `L^p(ℝ²)` theory -/

/-- Exact relation between `TauCeti.heatResolventKernel 1` on `ℝ²` and the Fourier-normalized
Bessel potential kernel `TauCeti.besselKernel 2`:
`TauCeti.heatResolventKernel 1 x = ((2 * π) ^ 2)⁻¹ * TauCeti.besselKernel 2 ((2 * π)⁻¹ • x)`. -/
theorem heatResolventKernel_one_eq_besselKernel (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.heatResolventKernel 1 x = ((2 * π) ^ 2)⁻¹ * TauCeti.besselKernel 2 ((2 * π)⁻¹ • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [heatResolventKernel_one_zero, smul_zero, TauCeti.besselKernel_def]
    have hcongr : EqOn (fun u : ℝ ↦ u ^ ((2 : ℝ) / 2 - 1) * Real.exp (-u) *
        TauCeti.heatKernel (u / (2 * π) ^ 2) (0 : EuclideanSpace ℝ (Fin 2)))
        (fun u : ℝ ↦ Real.exp (-u) * (π / u)) (Ioi 0) := by
      intro u (hu : 0 < u)
      dsimp only
      rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
        heatKernel_plane_apply, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      field_simp [hu.ne', Real.pi_pos.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_undef not_integrableOn_exp_neg_div_Ioi, mul_zero, mul_zero]
  · rw [TauCeti.heatResolventKernel_apply, TauCeti.besselKernel_def]
    simp_rw [one_mul]
    have hgamma : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
    rw [hgamma, inv_one, one_mul]
    have hcongr : EqOn (fun u : ℝ ↦ u ^ ((2 : ℝ) / 2 - 1) * Real.exp (-u) *
          TauCeti.heatKernel (u / (2 * π) ^ 2) ((2 * π)⁻¹ • x))
        (fun u : ℝ ↦ (2 * π) ^ 2 * (Real.exp (-u) * TauCeti.heatKernel u x)) (Ioi 0) := by
      intro u (hu : 0 < u)
      dsimp only
      rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
        heatKernel_plane_apply, heatKernel_plane_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
      have hexp : -(((2 * π)⁻¹ * ‖x‖) ^ 2) / (4 * (u / (2 * π) ^ 2)) = -‖x‖ ^ 2 / (4 * u) := by
        field_simp [hu.ne', Real.pi_pos.ne']
      rw [hexp]
      field_simp [hu.ne', Real.pi_pos.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      inv_mul_cancel_left₀ (by positivity)]

private lemma measurable_heatSubord :
    Measurable (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
      ENNReal.ofReal (Real.exp (-t) * TauCeti.heatKernel t x)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.exp (-p.2)) :=
    Real.continuous_exp.measurable.comp measurable_snd.neg
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ TauCeti.heatKernel p.2 p.1) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ TauCeti.heatKernel p.2 p.1) =
        fun p ↦ (4 * π * p.2) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) *
          Real.exp (-‖p.1‖ ^ 2 / (4 * p.2)) :=
      funext fun p ↦ TauCeti.heatKernel_apply p.2 p.1
    rw [heq]
    exact ((measurable_const.mul measurable_snd).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_fst).pow_const 2).neg.div
          (measurable_const.mul measurable_snd)))
  exact h1.mul h2

/-- Quantitative `L^p(ℝ²)` seminorm bound for `1 ≤ p < ∞`:
`eLpNorm (TauCeti.heatResolventKernel 1) p volume ≤ (4π)^(1/p - 1) Γ(1/p)`. -/
theorem eLpNorm_heatResolventKernel_one_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) p volume ≤
      ENNReal.ofReal ((4 * π) ^ (1 / p.toReal - 1) * Real.Gamma (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set r : ℝ := p.toReal
  have hr1 : 1 ≤ r := by exact_mod_cast ENNReal.toReal_mono hptop hp1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hinv_pos : 0 < 1 / r := one_div_pos.mpr hr0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
    measurable_heatResolventKernel_one.aestronglyMeasurable]
  set F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ≥0∞ :=
    fun x t ↦ ENNReal.ofReal (Real.exp (-t) * TauCeti.heatKernel t x)
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume,
      ‖TauCeti.heatResolventKernel 1 x‖ₑ ^ r = (∫⁻ t in Ioi (0 : ℝ), F x t) ^ r := by
    have hzero : ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈ ae volume := by
      rw [compl_mem_ae_iff, measure_singleton]
    filter_upwards [hzero] with x hx
    have hx' : x ≠ 0 := mem_compl_singleton_iff.mp hx
    congr 1
    rw [Real.eNorm_eq_ofReal (TauCeti.heatResolventKernel_nonneg 1 x),
      TauCeti.heatResolventKernel_apply]
    simp_rw [one_mul]
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_heatKernel hx')]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact mul_nonneg (Real.exp_pos _).le (TauCeti.heatKernel_pos ht x).le
  rw [lintegral_congr_ae hae]
  calc (∫⁻ x : EuclideanSpace ℝ (Fin 2), (∫⁻ t in Ioi (0 : ℝ), F x t) ^ r) ^ (1 / r)
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x t ^ r) ^ (1 / r) :=
        TauCeti.lintegral_Lp_lintegral_le measurable_heatSubord.aemeasurable hr1
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((4 * π) ^ (1 / r - 1) * (t ^ (1 / r - 1) * Real.exp (-t))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hK := TauCeti.eLpNorm_heatKernel_le (E := EuclideanSpace ℝ (Fin 2)) ht hp1
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
          (TauCeti.contDiff_heatKernel (k := ⊤) t).continuous.aestronglyMeasurable] at hK
        have hpull : (∫⁻ x : EuclideanSpace ℝ (Fin 2), F x t ^ r) ^ (1 / r) =
            ENNReal.ofReal (Real.exp (-t)) *
              (∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖TauCeti.heatKernel t x‖ₑ ^ r) ^ (1 / r) := by
          have hc : ∀ x : EuclideanSpace ℝ (Fin 2),
              F x t ^ r = ENNReal.ofReal (Real.exp (-t)) ^ r * ‖TauCeti.heatKernel t x‖ₑ ^ r := by
            intro x
            dsimp only [F]
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos ht x).le,
              ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          simp_rw [hc]
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le, ← ENNReal.rpow_mul,
            mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
        rw [hpull]
        refine (mul_le_mul_of_nonneg_left hK bot_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [finrank_plane]
        have hexp_eq : -((2 : ℕ) : ℝ) / 2 * (1 - 1 / p.toReal) = 1 / r - 1 := by
          dsimp [r]; ring
        rw [hexp_eq, Real.mul_rpow (by positivity) ht.le]
        ring
    _ = ENNReal.ofReal ((4 * π) ^ (1 / r - 1) * Real.Gamma (1 / r)) := by
        have hg_int : IntegrableOn
            (fun t : ℝ ↦ (4 * π) ^ (1 / r - 1) * (t ^ (1 / r - 1) * Real.exp (-t))) (Ioi 0) :=
          (IntegrableOn.congr_fun (Real.GammaIntegral_convergent hinv_pos)
            (fun t _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int
          (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t (ht : 0 < t) ↦ by
            positivity),
          integral_const_mul, Real.Gamma_eq_integral hinv_pos]
        congr 2
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- `TauCeti.heatResolventKernel 1` belongs to `L^p(ℝ²)` for every `1 ≤ p < ∞`. -/
theorem memLp_heatResolventKernel_one {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) :
    MemLp (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) p volume :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').mpr
    ((eLpNorm_heatResolventKernel_one_le hp1 hptop).trans_lt ENNReal.ofReal_lt_top)

/-- `TauCeti.heatResolventKernel 1` belongs to `L¹(ℝ²)`. -/
theorem memLp_heatResolventKernel_one_one :
    MemLp (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume :=
  memLp_heatResolventKernel_one le_rfl ENNReal.one_ne_top

/-- `TauCeti.heatResolventKernel 1` belongs to `L²(ℝ²)`. -/
theorem memLp_heatResolventKernel_one_two :
    MemLp (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume :=
  memLp_heatResolventKernel_one one_le_two (by norm_num)

/-- `TauCeti.heatResolventKernel 1` belongs to `L⁴(ℝ²)`. -/
theorem memLp_heatResolventKernel_one_four :
    MemLp (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 4 volume :=
  memLp_heatResolventKernel_one (by norm_num) (by norm_num)

/-- `x ↦ TauCeti.heatResolventKernel 1 x ^ 2` is globally integrable on `ℝ²`. -/
theorem integrable_heatResolventKernel_one_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.heatResolventKernel 1 x ^ 2) volume :=
  memLp_heatResolventKernel_one_two.integrable_sq

/-- `x ↦ TauCeti.heatResolventKernel 1 x ^ 4` is globally integrable on `ℝ²`. -/
theorem integrable_heatResolventKernel_one_pow_four :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.heatResolventKernel 1 x ^ 4) volume := by
  have h := memLp_heatResolventKernel_one_four.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (TauCeti.heatResolventKernel_nonneg 1 x)]

private lemma log_div_le_besselK_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.exp (-1) * Real.log (1 / r) ≤ Real.besselK 0 r := by
  set T : ℝ := Real.log (1 / r)
  have hT : 0 < T := Real.log_pos ((one_lt_div hr0).mpr hr1)
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * Real.cosh t) * Real.cosh (0 * t))
      (Ioc 0 T) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hr0).mono_set Ioc_subset_Ioi_self
  have hmono : ∫ _ in Ioc (0 : ℝ) T, Real.exp (-1) ≤
      ∫ t in Ioc (0 : ℝ) T, Real.exp (-r * Real.cosh t) * Real.cosh (0 * t) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint
      measurableSet_Ioc fun t ht ↦ ?_
    simp only [zero_mul, Real.cosh_zero, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have hcosh : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith [ht.1] : -t ≤ t)]
    have hexpt : Real.exp t ≤ 1 / r := by
      calc Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
        _ = 1 / r := Real.exp_log (by positivity)
    have hmul : r * Real.cosh t ≤ 1 := by
      calc r * Real.cosh t ≤ r * Real.exp t := mul_le_mul_of_nonneg_left hcosh hr0.le
        _ ≤ r * (1 / r) := mul_le_mul_of_nonneg_left hexpt hr0.le
        _ = 1 := mul_one_div_cancel hr0.ne'
    linarith
  have hset : ∫ t in Ioc (0 : ℝ) T, Real.exp (-r * Real.cosh t) * Real.cosh (0 * t) ≤
      Real.besselK 0 r := by
    rw [Real.besselK_def]
    exact setIntegral_mono_set (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hr0)
      (ae_of_all _ fun t ↦ (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le)
      Ioc_subset_Ioi_self.eventuallySubset
  have heval : ∫ _ in Ioc (0 : ℝ) T, Real.exp (-1) = Real.exp (-1) * T := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul, mul_comm]
  exact heval ▸ hmono.trans hset

/-- Endpoint sharpness: `TauCeti.heatResolventKernel 1` does not belong to `L^∞(ℝ²)` because of
its logarithmic singularity at the origin. -/
theorem not_memLp_heatResolventKernel_one_top :
    ¬ MemLp (TauCeti.heatResolventKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) ∞
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  intro htop
  set G : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.heatResolventKernel 1
  set M : ℝ := (eLpNorm G ∞ volume).toReal
  set r : ℝ := min (1 / 2) (Real.exp (-(2 * π * Real.exp 1 * (|M| + 1))))
  have hr0 : 0 < r := lt_min (by norm_num) (Real.exp_pos _)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlog : 2 * π * Real.exp 1 * (|M| + 1) ≤ Real.log (1 / r) := by
    have hle : r ≤ Real.exp (-(2 * π * Real.exp 1 * (|M| + 1))) := min_le_right _ _
    have hdiv : Real.exp (2 * π * Real.exp 1 * (|M| + 1)) ≤ 1 / r := by
      rw [le_one_div (Real.exp_pos _) hr0, one_div, ← Real.exp_neg]
      exact hle
    exact (Real.log_exp (2 * π * Real.exp 1 * (|M| + 1))).symm.trans_le
      (Real.log_le_log (Real.exp_pos _) hdiv)
  have hae := ae_le_eLpNormEssSup (f := G) (μ := volume)
  rw [← eLpNorm_exponent_top measurable_heatResolventKernel_one.aestronglyMeasurable] at hae
  have hfin : eLpNorm G ∞ volume ≠ ∞ := htop.eLpNorm_ne_top
  let S : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 r \ {0}
  have hS_pos : 0 < volume S := by
    rw [measure_sdiff_null (measure_singleton 0)]
    exact measure_ball_pos volume 0 hr0
  have hsub : S ⊆ {x | eLpNorm G ∞ volume < ‖G x‖ₑ} := by
    intro x ⟨hx_ball, hx0⟩
    have hx_ne : x ≠ 0 := mem_singleton_iff.not.mp hx0
    have hxr : ‖x‖ < r := by simpa using hx_ball
    have hgt : |M| + 1 ≤ G x := by
      have hk1 : Real.besselK 0 r ≤ Real.besselK 0 ‖x‖ :=
        Real.besselK_anti_right 0 (norm_pos_iff.mpr hx_ne) hxr.le
      have hk2 : 2 * π * (|M| + 1) ≤ Real.besselK 0 r := by
        calc 2 * π * (|M| + 1)
            = Real.exp (-1) * (2 * π * Real.exp 1 * (|M| + 1)) := by
              rw [show Real.exp (-1) * (2 * π * Real.exp 1 * (|M| + 1)) =
                (Real.exp (-1) * Real.exp 1) * (2 * π * (|M| + 1)) by ring,
                ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-1) * Real.log (1 / r) :=
              mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
          _ ≤ Real.besselK 0 r := log_div_le_besselK_zero hr0 hr1
      dsimp only [G]
      rw [heatResolventKernel_one_eq_besselK]
      calc |M| + 1 = (2 * π)⁻¹ * (2 * π * (|M| + 1)) := by
            field_simp [Real.pi_pos.ne']
        _ ≤ (2 * π)⁻¹ * Real.besselK 0 ‖x‖ :=
            mul_le_mul_of_nonneg_left (hk2.trans hk1) (by positivity)
    have hlt : M < G x := (le_abs_self M).trans_lt (by linarith)
    change eLpNorm G ∞ volume < ‖G x‖ₑ
    rw [Real.eNorm_eq_ofReal (TauCeti.heatResolventKernel_nonneg 1 x), ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (heatResolventKernel_one_pos hx_ne)).mpr hlt
  have hnull : volume {x | eLpNorm G ∞ volume < ‖G x‖ₑ} = 0 := by
    rw [ae_iff] at hae
    simpa [not_le] using hae
  exact hS_pos.ne' (measure_mono_null hsub hnull)

/-! ### 5. Upper half-plane Dirichlet Green function `besselGreenHalfPlane` -/

/-- The homogeneous Dirichlet Green function on the planar upper half-plane `upperHalfPlane` for
`-Δ + I`: `besselGreenHalfPlane x y = G₁(x - y) - G₁(reflectSecond x - y)` where
`G₁ = TauCeti.heatResolventKernel 1`. -/
def besselGreenHalfPlane (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.heatResolventKernel 1 (x - y) - TauCeti.heatResolventKernel 1 (reflectSecond x - y)

/-- Unfolds `besselGreenHalfPlane` to its method-of-images difference formula. -/
theorem besselGreenHalfPlane_def (x y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane x y =
      TauCeti.heatResolventKernel 1 (x - y) -
        TauCeti.heatResolventKernel 1 (reflectSecond x - y) := by rfl

/-- Joint Borel measurability of `besselGreenHalfPlane` on `ℝ² × ℝ²`. -/
@[fun_prop]
theorem measurable_besselGreenHalfPlane :
    Measurable (Function.uncurry besselGreenHalfPlane) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.heatResolventKernel 1 (p.1 - p.2)) :=
    measurable_heatResolventKernel_one.comp (measurable_fst.sub measurable_snd)
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.heatResolventKernel 1 (reflectSecond p.1 - p.2)) :=
    measurable_heatResolventKernel_one.comp
      ((reflectSecond.continuous.measurable.comp measurable_fst).sub measurable_snd)
  exact h1.sub h2

private lemma norm_reflectSecond_sub_sq_sub_norm_sub_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectSecond x - y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * x 1 * y 1 := by
  rw [norm_sq_fin_two, norm_sq_fin_two]
  simp only [PiLp.sub_apply, reflectSecond_apply_zero, reflectSecond_apply_one]
  ring

/-- Symmetry `besselGreenHalfPlane x y = besselGreenHalfPlane y x` for all `x, y ∈ ℝ²`. -/
theorem besselGreenHalfPlane_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane x y = besselGreenHalfPlane y x := by
  rw [besselGreenHalfPlane_def, besselGreenHalfPlane_def, heatResolventKernel_sub_comm 1 x y]
  congr 1
  apply TauCeti.heatResolventKernel_eq_of_norm_eq
  calc ‖reflectSecond x - y‖
      = ‖reflectSecond (reflectSecond x - y)‖ := (reflectSecond.norm_map _).symm
    _ = ‖x - reflectSecond y‖ := by
        rw [map_sub, reflectSecond_reflectSecond]
    _ = ‖reflectSecond y - x‖ := norm_sub_rev _ _

/-- Reflection antisymmetry in the first variable:
`besselGreenHalfPlane (reflectSecond x) y = -besselGreenHalfPlane x y`. -/
@[simp, grind =]
theorem besselGreenHalfPlane_reflectSecond_left (x y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane (reflectSecond x) y = -besselGreenHalfPlane x y := by
  rw [besselGreenHalfPlane_def, besselGreenHalfPlane_def, reflectSecond_reflectSecond]
  ring

/-- Reflection antisymmetry in the second variable:
`besselGreenHalfPlane x (reflectSecond y) = -besselGreenHalfPlane x y`. -/
@[simp, grind =]
theorem besselGreenHalfPlane_reflectSecond_right (x y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane x (reflectSecond y) = -besselGreenHalfPlane x y := by
  rw [besselGreenHalfPlane_symm, besselGreenHalfPlane_reflectSecond_left,
    besselGreenHalfPlane_symm]

/-- Horizontal translation invariance of `besselGreenHalfPlane`:
`besselGreenHalfPlane (x + !₂[c, 0]) (y + !₂[c, 0]) = besselGreenHalfPlane x y`. -/
@[simp, grind =]
theorem besselGreenHalfPlane_translate_first (x y : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    besselGreenHalfPlane (x + !₂[c, 0]) (y + !₂[c, 0]) = besselGreenHalfPlane x y := by
  rw [besselGreenHalfPlane_def, besselGreenHalfPlane_def, add_sub_add_right_eq_sub, map_add]
  have hc : reflectSecond !₂[c, 0] = !₂[c, 0] := by
    ext i; fin_cases i <;> simp
  rw [hc, add_sub_add_right_eq_sub]

/-- Homogeneous Dirichlet boundary condition in the first variable: if `x 1 = 0`, then
`besselGreenHalfPlane x y = 0`. -/
theorem besselGreenHalfPlane_zero_boundary {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane x y = 0 := by
  have href : reflectSecond x = x := by
    ext i; fin_cases i <;> simp [hx]
  rw [besselGreenHalfPlane_def, href, sub_self]

/-- Homogeneous Dirichlet boundary condition in the second variable: if `y 1 = 0`, then
`besselGreenHalfPlane x y = 0`. -/
theorem besselGreenHalfPlane_zero_boundary_right (x : EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y 1 = 0) :
    besselGreenHalfPlane x y = 0 := by
  rw [besselGreenHalfPlane_symm, besselGreenHalfPlane_zero_boundary hy]

/-- Pointwise domination `besselGreenHalfPlane x y ≤ TauCeti.heatResolventKernel 1 (x - y)` for
all `x, y ∈ ℝ²`. -/
theorem besselGreenHalfPlane_le_heatResolventKernel_one (x y : EuclideanSpace ℝ (Fin 2)) :
    besselGreenHalfPlane x y ≤ TauCeti.heatResolventKernel 1 (x - y) :=
  sub_le_self _ (TauCeti.heatResolventKernel_nonneg 1 _)

/-- Nonnegativity `0 ≤ besselGreenHalfPlane x y` for distinct points in the closed upper
half-plane (`0 ≤ x 1`, `0 ≤ y 1`, `x ≠ y`). -/
theorem besselGreenHalfPlane_nonneg {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 ≤ x 1) (hy : 0 ≤ y 1) (hxy : x ≠ y) :
    0 ≤ besselGreenHalfPlane x y := by
  rw [besselGreenHalfPlane_def, sub_nonneg]
  refine heatResolventKernel_one_le_of_norm_le (sub_ne_zero.mpr hxy) ?_
  have hsq : ‖x - y‖ ^ 2 ≤ ‖reflectSecond x - y‖ ^ 2 := by
    linarith [norm_reflectSecond_sub_sq_sub_norm_sub_sq x y, mul_nonneg hx hy]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Almost-everywhere nonnegativity of `y ↦ besselGreenHalfPlane x y` on `upperHalfPlane` whenever
`0 ≤ x 1`. -/
theorem ae_besselGreenHalfPlane_nonneg {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 1) :
    ∀ᵐ y ∂volume.restrict upperHalfPlane, 0 ≤ besselGreenHalfPlane x y := by
  have hne : ∀ᵐ y ∂volume.restrict upperHalfPlane, y ≠ x := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ mem_singleton_iff.mpr (Classical.not_not.mp hy)) ?_
    exact le_antisymm
      ((Measure.restrict_apply_le _ {x}).trans_eq (measure_singleton x)) (bot_le)
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane, hne] with y hy hyx
  exact besselGreenHalfPlane_nonneg hx hy.le hyx.symm

/-- Strict positivity `0 < besselGreenHalfPlane x y` for distinct points `x, y ∈ upperHalfPlane`. -/
theorem besselGreenHalfPlane_pos {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfPlane) (hy : y ∈ upperHalfPlane) (hxy : x ≠ y) :
    0 < besselGreenHalfPlane x y := by
  rw [besselGreenHalfPlane_def, sub_pos]
  refine heatResolventKernel_one_lt_of_norm_lt (sub_ne_zero.mpr hxy) ?_
  have hx' : 0 < x 1 := hx
  have hy' : 0 < y 1 := hy
  have hsq : ‖x - y‖ ^ 2 < ‖reflectSecond x - y‖ ^ 2 := by
    nlinarith [norm_reflectSecond_sub_sq_sub_norm_sub_sq x y]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

/-- Strict upper bound `besselGreenHalfPlane x y < TauCeti.heatResolventKernel 1 (x - y)` on
`upperHalfPlane`. -/
theorem besselGreenHalfPlane_lt_heatResolventKernel_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfPlane) (hy : y ∈ upperHalfPlane) :
    besselGreenHalfPlane x y < TauCeti.heatResolventKernel 1 (x - y) := by
  have hne : reflectSecond x - y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [PiLp.sub_apply, reflectSecond_apply_one, PiLp.zero_apply] at h1
    have hx' : 0 < x 1 := hx
    have hy' : 0 < y 1 := hy
    linarith
  exact sub_lt_self _ (heatResolventKernel_one_pos hne)

/-- Concrete positive witness: `0 < besselGreenHalfPlane !₂[0, 1] !₂[1, 1]`. -/
theorem besselGreenHalfPlane_witness_pos :
    0 < besselGreenHalfPlane !₂[0, 1] !₂[1, 1] := by
  refine besselGreenHalfPlane_pos (by simp) (by simp) ?_
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num at h0

/-- **Strict upward vertical-shift monotonicity**: for `x, y ∈ upperHalfPlane` and `τ > 0`,
`besselGreenHalfPlane x y < besselGreenHalfPlane (x + !₂[0, τ]) (y + !₂[0, τ])`. -/
theorem besselGreenHalfPlane_strictMono_vertical_shift {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfPlane) (hy : y ∈ upperHalfPlane) {τ : ℝ} (hτ : 0 < τ) :
    besselGreenHalfPlane x y < besselGreenHalfPlane (x + !₂[0, τ]) (y + !₂[0, τ]) := by
  rw [besselGreenHalfPlane_def, besselGreenHalfPlane_def, add_sub_add_right_eq_sub,
    sub_lt_sub_iff_left]
  have hx' : 0 < x 1 := hx
  have hy' : 0 < y 1 := hy
  have hne : reflectSecond x - y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [PiLp.sub_apply, reflectSecond_apply_one, PiLp.zero_apply] at h1
    linarith
  refine heatResolventKernel_one_lt_of_norm_lt hne ?_
  have hsq1 : ‖reflectSecond x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 + y 1) ^ 2 := by
    rw [norm_sq_fin_two]
    simp only [PiLp.sub_apply, reflectSecond_apply_zero, reflectSecond_apply_one]
    ring
  have hsq2 : ‖reflectSecond (x + !₂[0, τ]) - (y + !₂[0, τ])‖ ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 + y 1 + 2 * τ) ^ 2 := by
    rw [norm_sq_fin_two]
    simp only [map_add, PiLp.sub_apply, PiLp.add_apply, reflectSecond_apply_zero,
      reflectSecond_apply_one]
    change (x 0 + 0 - (y 0 + 0)) ^ 2 + (-x 1 + -τ - (y 1 + τ)) ^ 2 = _
    ring
  have hlt : ‖reflectSecond x - y‖ ^ 2 < ‖reflectSecond (x + !₂[0, τ]) - (y + !₂[0, τ])‖ ^ 2 := by
    rw [hsq1, hsq2]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt

/-! ### 6. Dirichlet heat-kernel subordination and horizontal slice monotonicity -/

/-- **Dirichlet heat-kernel subordination**: for distinct `x, y ∈ upperHalfPlane`,
`besselGreenHalfPlane x y` is the Laplace transform at `1` of the Dirichlet heat kernel. -/
theorem besselGreenHalfPlane_eq_integral_heatKernel {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ upperHalfPlane) (hy : y ∈ upperHalfPlane) (hxy : x ≠ y) :
    besselGreenHalfPlane x y =
      ∫ s in Ioi (0 : ℝ),
        Real.exp (-s) *
          (TauCeti.heatKernel s (x - y) - TauCeti.heatKernel s (reflectSecond x - y)) := by
  have hne1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hne2 : reflectSecond x - y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [PiLp.sub_apply, reflectSecond_apply_one, PiLp.zero_apply] at h1
    have hx' : 0 < x 1 := hx
    have hy' : 0 < y 1 := hy
    linarith
  rw [besselGreenHalfPlane_def, TauCeti.heatResolventKernel_apply,
    TauCeti.heatResolventKernel_apply]
  simp_rw [one_mul]
  rw [← integral_sub (integrableOn_exp_neg_mul_heatKernel hne1)
      (integrableOn_exp_neg_mul_heatKernel hne2)]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (mul_sub _ _ _).symm

/-- Horizontal slice evenness: `t ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]` is even on `ℝ`. -/
@[simp, grind =]
theorem besselGreenHalfPlane_horiz_even (t x₂ y₂ : ℝ) :
    besselGreenHalfPlane !₂[-t, x₂] !₂[0, y₂] = besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂] := by
  have hn1 : ‖!₂[-t, x₂] - !₂[0, y₂]‖ = ‖!₂[t, x₂] - !₂[0, y₂]‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin_two, norm_sq_fin_two]
    simp only [PiLp.sub_apply]
    change (-t - 0) ^ 2 + (x₂ - y₂) ^ 2 = (t - 0) ^ 2 + (x₂ - y₂) ^ 2
    ring
  have hn2 : ‖reflectSecond !₂[-t, x₂] - !₂[0, y₂]‖ = ‖reflectSecond !₂[t, x₂] - !₂[0, y₂]‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_fin_two, norm_sq_fin_two]
    simp only [PiLp.sub_apply, reflectSecond_apply_zero, reflectSecond_apply_one]
    change (-t - 0) ^ 2 + (-x₂ - y₂) ^ 2 = (t - 0) ^ 2 + (-x₂ - y₂) ^ 2
    ring
  rw [besselGreenHalfPlane_def, besselGreenHalfPlane_def,
    TauCeti.heatResolventKernel_eq_of_norm_eq 1 hn1,
    TauCeti.heatResolventKernel_eq_of_norm_eq 1 hn2]

private lemma besselGreenHalfPlane_horiz_lt {x₂ y₂ t₁ t₂ : ℝ}
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (ht₁ : 0 ≤ t₁) (htt : t₁ < t₂)
    (hne₁ : !₂[t₁, x₂] ≠ !₂[0, y₂]) :
    besselGreenHalfPlane !₂[t₂, x₂] !₂[0, y₂] < besselGreenHalfPlane !₂[t₁, x₂] !₂[0, y₂] := by
  have ht₂ : 0 < t₂ := ht₁.trans_lt htt
  have hne₂ : !₂[t₂, x₂] ≠ !₂[0, y₂] := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change t₂ = 0 at h0
    exact ht₂.ne' h0
  have hx₁_mem : !₂[t₁, x₂] ∈ upperHalfPlane := hx₂
  have hx₂_mem : !₂[t₂, x₂] ∈ upperHalfPlane := hx₂
  have hy_mem : !₂[0, y₂] ∈ upperHalfPlane := hy₂
  have hr₁ : reflectSecond !₂[t₁, x₂] - !₂[0, y₂] ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change -x₂ - y₂ = 0 at h1
    linarith
  have hr₂ : reflectSecond !₂[t₂, x₂] - !₂[0, y₂] ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change -x₂ - y₂ = 0 at h1
    linarith
  have hint₁ : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₁, x₂] - !₂[0, y₂]) -
        TauCeti.heatKernel s (reflectSecond !₂[t₁, x₂] - !₂[0, y₂]))) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_heatKernel (sub_ne_zero.mpr hne₁)).sub
        (integrableOn_exp_neg_mul_heatKernel hr₁)) (fun s _ ↦ ?_) measurableSet_Ioi
    exact (mul_sub _ _ _).symm
  have hint₂ : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₂, x₂] - !₂[0, y₂]) -
        TauCeti.heatKernel s (reflectSecond !₂[t₂, x₂] - !₂[0, y₂]))) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_neg_mul_heatKernel (sub_ne_zero.mpr hne₂)).sub
        (integrableOn_exp_neg_mul_heatKernel hr₂)) (fun s _ ↦ ?_) measurableSet_Ioi
    exact (mul_sub _ _ _).symm
  rw [besselGreenHalfPlane_eq_integral_heatKernel hx₂_mem hy_mem hne₂,
    besselGreenHalfPlane_eq_integral_heatKernel hx₁_mem hy_mem hne₁,
    ← sub_pos, ← integral_sub hint₁ hint₂]
  have hfactor : ∀ s : ℝ, 0 < s →
      Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₁, x₂] - !₂[0, y₂]) -
          TauCeti.heatKernel s (reflectSecond !₂[t₁, x₂] - !₂[0, y₂])) -
        Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₂, x₂] - !₂[0, y₂]) -
          TauCeti.heatKernel s (reflectSecond !₂[t₂, x₂] - !₂[0, y₂])) =
      Real.exp (-s) * (4 * π * s)⁻¹ *
        (Real.exp (-t₁ ^ 2 / (4 * s)) - Real.exp (-t₂ ^ 2 / (4 * s))) *
        (Real.exp (-(x₂ - y₂) ^ 2 / (4 * s)) - Real.exp (-(x₂ + y₂) ^ 2 / (4 * s))) := by
    intro s _
    rw [heatKernel_plane_apply, heatKernel_plane_apply,
      heatKernel_plane_apply, heatKernel_plane_apply]
    have hn11 : ‖!₂[t₁, x₂] - !₂[0, y₂]‖ ^ 2 = t₁ ^ 2 + (x₂ - y₂) ^ 2 := by
      rw [norm_sq_fin_two]; simp only [PiLp.sub_apply]
      change (t₁ - 0) ^ 2 + (x₂ - y₂) ^ 2 = _; ring
    have hn12 : ‖reflectSecond !₂[t₁, x₂] - !₂[0, y₂]‖ ^ 2 = t₁ ^ 2 + (x₂ + y₂) ^ 2 := by
      rw [norm_sq_fin_two]
      simp only [PiLp.sub_apply, reflectSecond_apply_zero, reflectSecond_apply_one]
      change (t₁ - 0) ^ 2 + (-x₂ - y₂) ^ 2 = _; ring
    have hn21 : ‖!₂[t₂, x₂] - !₂[0, y₂]‖ ^ 2 = t₂ ^ 2 + (x₂ - y₂) ^ 2 := by
      rw [norm_sq_fin_two]; simp only [PiLp.sub_apply]
      change (t₂ - 0) ^ 2 + (x₂ - y₂) ^ 2 = _; ring
    have hn22 : ‖reflectSecond !₂[t₂, x₂] - !₂[0, y₂]‖ ^ 2 = t₂ ^ 2 + (x₂ + y₂) ^ 2 := by
      rw [norm_sq_fin_two]
      simp only [PiLp.sub_apply, reflectSecond_apply_zero, reflectSecond_apply_one]
      change (t₂ - 0) ^ 2 + (-x₂ - y₂) ^ 2 = _; ring
    rw [hn11, hn12, hn21, hn22]
    have he11 : Real.exp (-(t₁ ^ 2 + (x₂ - y₂) ^ 2) / (4 * s)) =
        Real.exp (-t₁ ^ 2 / (4 * s)) * Real.exp (-(x₂ - y₂) ^ 2 / (4 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he12 : Real.exp (-(t₁ ^ 2 + (x₂ + y₂) ^ 2) / (4 * s)) =
        Real.exp (-t₁ ^ 2 / (4 * s)) * Real.exp (-(x₂ + y₂) ^ 2 / (4 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he21 : Real.exp (-(t₂ ^ 2 + (x₂ - y₂) ^ 2) / (4 * s)) =
        Real.exp (-t₂ ^ 2 / (4 * s)) * Real.exp (-(x₂ - y₂) ^ 2 / (4 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he22 : Real.exp (-(t₂ ^ 2 + (x₂ + y₂) ^ 2) / (4 * s)) =
        Real.exp (-t₂ ^ 2 / (4 * s)) * Real.exp (-(x₂ + y₂) ^ 2 / (4 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he11, he12, he21, he22]
    ring
  have hpos : ∀ s : ℝ, 0 < s →
      0 < Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₁, x₂] - !₂[0, y₂]) -
          TauCeti.heatKernel s (reflectSecond !₂[t₁, x₂] - !₂[0, y₂])) -
        Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₂, x₂] - !₂[0, y₂]) -
          TauCeti.heatKernel s (reflectSecond !₂[t₂, x₂] - !₂[0, y₂])) := by
    intro s hs
    rw [hfactor s hs]
    have ht_lt : t₁ ^ 2 < t₂ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg ht₁, abs_of_pos ht₂]; exact htt)
    have hxy_lt : (x₂ - y₂) ^ 2 < (x₂ + y₂) ^ 2 := by nlinarith
    have hd1 : 0 < Real.exp (-t₁ ^ 2 / (4 * s)) - Real.exp (-t₂ ^ 2 / (4 * s)) := by
      refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    have hd2 : 0 < Real.exp (-(x₂ - y₂) ^ 2 / (4 * s)) - Real.exp (-(x₂ + y₂) ^ 2 / (4 * s)) := by
      refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
      rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ (Function.support fun s : ℝ ↦
        Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₁, x₂] - !₂[0, y₂]) -
          TauCeti.heatKernel s (reflectSecond !₂[t₁, x₂] - !₂[0, y₂])) -
        Real.exp (-s) * (TauCeti.heatKernel s (!₂[t₂, x₂] - !₂[0, y₂]) -
          TauCeti.heatKernel s (reflectSecond !₂[t₂, x₂] - !₂[0, y₂]))) ∩ Ioi 0 :=
      fun s hs ↦ ⟨(hpos s hs).ne', hs⟩
    exact (by simp : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))).trans_le (measure_mono hsub)
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun s hs ↦ (hpos s hs).le
  · exact hint₁.sub hint₂

/-- **Horizontal slice strict antitonicity on `(0, ∞)`**: for any `x₂ > 0` and `y₂ > 0`,
`t ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_besselGreenHalfPlane_horiz_Ioi {x₂ y₂ : ℝ} (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    StrictAntiOn (fun t : ℝ ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]) (Ioi 0) := by
  intro t₁ (ht₁ : 0 < t₁) t₂ _ htt
  refine besselGreenHalfPlane_horiz_lt hx₂ hy₂ ht₁.le htt ?_
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  change t₁ = 0 at h0
  exact ht₁.ne' h0

/-- **Horizontal slice strict antitonicity on `[0, ∞)`**: for `x₂ > 0` and `y₂ > 0` with
`x₂ ≠ y₂`, `t ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_besselGreenHalfPlane_horiz_Ici {x₂ y₂ : ℝ}
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hxy : x₂ ≠ y₂) :
    StrictAntiOn (fun t : ℝ ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]) (Ici 0) := by
  intro t₁ (ht₁ : 0 ≤ t₁) t₂ _ htt
  refine besselGreenHalfPlane_horiz_lt hx₂ hy₂ ht₁ htt ?_
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  change x₂ = y₂ at h1
  exact hxy h1

/-- **Horizontal slice antitonicity on `[0, ∞)`**: for `x₂ > 0` and `y₂ > 0` with `x₂ ≠ y₂`,
`t ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]` is antitone on `[0, ∞)`. -/
theorem antitoneOn_besselGreenHalfPlane_horiz_Ici {x₂ y₂ : ℝ}
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hxy : x₂ ≠ y₂) :
    AntitoneOn (fun t : ℝ ↦ besselGreenHalfPlane !₂[t, x₂] !₂[0, y₂]) (Ici 0) :=
  (strictAntiOn_besselGreenHalfPlane_horiz_Ici hx₂ hy₂ hxy).antitoneOn

end PDE

end
