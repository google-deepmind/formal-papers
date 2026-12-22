module

public import PaperLib.Geometry.Integral.DirectionalProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic, Polar-Coordinate, and Trigonometric Kernels for Planar Integral Geometry

Principal arccotangent `PaperLib.Real.arccot` and its half-angle/double-angle identities for the
Garwood--Tanner disk chord density; $2\pi$-periodic angular Lebesgue integral shifts and
tangent-aligned planar polar coordinates on `EuclideanSpace ℝ (Fin 2)`; and closed-form symmetric
box distance integrals, single-point straddle integrals, and semicircular moments.

## Main definitions

- `PaperLib.Real.arccot`: principal arccotangent
  $\mathrm{arccot}(u) = \frac{\pi}{2} - \arctan(u) \in (0, \pi)$ on $\mathbb{R}$.

## Main results

- `PaperLib.Real.arccot_two_mul_add_div_sqrt`, `PaperLib.Real.sin_two_mul_arccos_div`,
  `PaperLib.Real.garwoodTannerTrig_eq_arccot`: half-angle and double-angle identities and
  equivalence between the trigonometric and arccotangent forms of the disk chord kernel.
- `PaperLib.MeasureTheory.setLIntegral_Ioo_two_pi_add_right`,
  `PaperLib.MeasureTheory.setLIntegral_Icc_two_pi_add_right`,
  `PaperLib.MeasureTheory.lintegral_euclideanSpace_fin_two_polarUnitVec`,
  `PaperLib.MeasureTheory.lintegral_euclideanSpace_fin_two_polarOrthVec`: periodic angular shifts
  and planar polar coordinates along `polarUnitVec` and `polarOrthVec`.
- `PaperLib.MeasureTheory.setIntegral_Icc_abs_sub_Icc`,
  `PaperLib.MeasureTheory.setLIntegral_Icc_abs_sub_Icc`,
  `PaperLib.MeasureTheory.setIntegral_Icc_sq_sub_Icc`,
  `PaperLib.MeasureTheory.setIntegral_Icc_abs_sub_straddle`,
  `PaperLib.MeasureTheory.setLIntegral_Icc_abs_sub_straddle`: pairwise-distance and straddle box
  integrals on $[-L, L]^2$.
- `PaperLib.MeasureTheory.setIntegral_Icc_sub_sq_rpow_three_halves`,
  `PaperLib.MeasureTheory.setIntegral_Icc_mul_sub_sq_rpow_three_halves`,
  `PaperLib.MeasureTheory.setIntegral_Icc_sq_mul_sub_sq_rpow_three_halves`,
  `PaperLib.MeasureTheory.setIntegral_Icc_sub_sq_sq`,
  `PaperLib.MeasureTheory.setIntegral_Icc_sqrt_sub_sq`: semicircular and polynomial chord moments
  on $[0, R]$ and $[s / 2, R]$.

## References

- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd ed., Cambridge Mathematical
  Library, Cambridge University Press, 2004, `doi:10.1017/cbo9780511617331`.
- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Probability and Its Applications,
  Springer-Verlag, 2008, `doi:10.1007/978-3-540-78859-1`.
* Paulo Manrique-Mirón, *Angle between two random segments*, arXiv:2309.03032 (2023) (source
  licensed under CC BY 4.0).
-/

public section

section ArccotSection

open Real

namespace PaperLib.Real

/-- The principal arccotangent $\mathrm{arccot}(u) = \frac{\pi}{2} - \arctan(u) \in (0, \pi)$ on
$\mathbb{R}$. -/
@[expose, pp_nodot]
noncomputable def arccot (u : ℝ) : ℝ := Real.pi / 2 - Real.arctan u

/-- Unfolding identity for `PaperLib.Real.arccot`. -/
theorem arccot_def (u : ℝ) : arccot u = Real.pi / 2 - Real.arctan u := rfl

@[simp, grind =] theorem arccot_zero : arccot 0 = Real.pi / 2 := by simp [arccot_def]

/-- `PaperLib.Real.arccot` is strictly positive on $\mathbb{R}$. -/
theorem arccot_pos (u : ℝ) : 0 < arccot u :=
  sub_pos.mpr (Real.arctan_lt_pi_div_two u)

/-- `PaperLib.Real.arccot` is strictly bounded above by $\pi$ on $\mathbb{R}$. -/
theorem arccot_lt_pi (u : ℝ) : arccot u < Real.pi := by
  rw [arccot_def]
  linarith [Real.neg_pi_div_two_lt_arctan u]

/-- `PaperLib.Real.arccot` takes values in the open interval $(0, \pi)$. -/
theorem arccot_mem_Ioo (u : ℝ) : arccot u ∈ Set.Ioo 0 Real.pi :=
  ⟨arccot_pos u, arccot_lt_pi u⟩

/-- Reflection identity $\mathrm{arccot}(-u) = \pi - \mathrm{arccot}(u)$ for $u \in \mathbb{R}$. -/
theorem arccot_neg (u : ℝ) : arccot (-u) = Real.pi - arccot u := by
  rw [arccot_def, arccot_def, Real.arctan_neg]
  ring

/-- `PaperLib.Real.arccot` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_arccot : Continuous arccot :=
  continuous_const.sub Real.continuous_arctan

/-- `PaperLib.Real.arccot` is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_arccot : Measurable arccot :=
  continuous_arccot.measurable

/-- `PaperLib.Real.arccot` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_arccot : StrictAnti arccot :=
  fun _ _ h ↦ sub_lt_sub_left (Real.arctan_strictMono h) _

private lemma sin_arccos_div_two_mul {R s : ℝ} (hR : 0 < R) (hs : s ∈ Set.Ioo 0 (2 * R)) :
    Real.sin (Real.arccos (s / (2 * R))) = √(4 * R ^ 2 - s ^ 2) / (2 * R) := by
  have hsub : 0 ≤ 4 * R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h2R : (0 : ℝ) ≤ 2 * R := by positivity
  have hR_ne : R ≠ 0 := hR.ne'
  rw [Real.sin_arccos, show 1 - (s / (2 * R)) ^ 2 = (4 * R ^ 2 - s ^ 2) / (2 * R) ^ 2 by
    field_simp; ring, Real.sqrt_div hsub, Real.sqrt_sq h2R]

/-- Half-angle arccotangent identity $\mathrm{arccot}\!\left(\frac{2R + s}{\sqrt{4R^2 - s^2}}\right)
= \frac{1}{2}\arccos\frac{s}{2R}$ for $R > 0$ and $s \in (0, 2R)$. -/
theorem arccot_two_mul_add_div_sqrt {R s : ℝ} (hR : 0 < R) (hs : s ∈ Set.Ioo 0 (2 * R)) :
    arccot ((2 * R + s) / √(4 * R ^ 2 - s ^ 2)) = Real.arccos (s / (2 * R)) / 2 := by
  have hx0 : 0 < s / (2 * R) := div_pos hs.1 (by positivity)
  have hx1 : s / (2 * R) < 1 := (div_lt_one (by positivity)).mpr hs.2
  set α : ℝ := Real.arccos (s / (2 * R))
  have hα0 : 0 < α := Real.arccos_pos.mpr hx1
  have hαpi : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hx0
  have hcos_ne : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hsin_ne : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hsub_pos : 0 < 4 * R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have _hsqrt_ne : √(4 * R ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hR_ne : R ≠ 0 := hR.ne'
  have hcosα : Real.cos α = s / (2 * R) := Real.cos_arccos (by linarith) hx1.le
  have hsinα : Real.sin α = √(4 * R ^ 2 - s ^ 2) / (2 * R) := sin_arccos_div_two_mul hR hs
  have htan : Real.tan (Real.pi / 2 - α / 2) = (2 * R + s) / √(4 * R ^ 2 - s ^ 2) := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have hnum : 2 * Real.cos (α / 2) ^ 2 = 1 + Real.cos α := by
      have h2 := Real.cos_two_mul (α / 2)
      ring_nf at h2 ⊢
      linarith
    have hden : 2 * Real.sin (α / 2) * Real.cos (α / 2) = Real.sin α := by
      have h2 := Real.sin_two_mul (α / 2)
      ring_nf at h2 ⊢
      linarith
    calc Real.cos (α / 2) / Real.sin (α / 2)
        = (2 * Real.cos (α / 2) ^ 2) / (2 * Real.sin (α / 2) * Real.cos (α / 2)) := by
          field_simp
      _ = (1 + Real.cos α) / Real.sin α := by rw [hnum, hden]
      _ = (2 * R + s) / √(4 * R ^ 2 - s ^ 2) := by
          rw [hcosα, hsinα]
          field_simp
  have harctan : Real.arctan ((2 * R + s) / √(4 * R ^ 2 - s ^ 2)) = Real.pi / 2 - α / 2 :=
    Real.arctan_eq_of_tan_eq htan ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [arccot_def, harctan]
  ring

/-- Double-angle sine identity $\sin\bigl(2\arccos\frac{s}{2R}\bigr) =
\frac{4R^2 s - s^3}{2R^2\sqrt{4R^2 - s^2}}$ for $R > 0$ and $s \in (0, 2R)$. -/
theorem sin_two_mul_arccos_div {R s : ℝ} (hR : 0 < R) (hs : s ∈ Set.Ioo 0 (2 * R)) :
    Real.sin (2 * Real.arccos (s / (2 * R))) =
      (4 * R ^ 2 * s - s ^ 3) / (2 * R ^ 2 * √(4 * R ^ 2 - s ^ 2)) := by
  have hx0 : 0 < s / (2 * R) := div_pos hs.1 (by positivity)
  have hx1 : s / (2 * R) < 1 := (div_lt_one (by positivity)).mpr hs.2
  have hsub_pos : 0 < 4 * R ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsqrt_ne : √(4 * R ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
  have hR_ne : R ≠ 0 := hR.ne'
  rw [Real.sin_two_mul, sin_arccos_div_two_mul hR hs, Real.cos_arccos (by linarith) hx1.le]
  have hsq : √(4 * R ^ 2 - s ^ 2) ^ 2 = 4 * R ^ 2 - s ^ 2 := Real.sq_sqrt hsub_pos.le
  field_simp
  linear_combination s * hsq

/-- Pointwise equality on $\mathbb{R}$ between the trigonometric $\arccos$ kernel on $[0, 2R]$ and
the Garwood--Tanner $\mathrm{arccot}$ kernel on $(0, 2R)$ for $R > 0$. -/
theorem garwoodTannerTrig_eq_arccot {R : ℝ} (hR : 0 < R) (s : ℝ) :
    Set.indicator (Set.Icc 0 (2 * R))
      (fun x ↦ (2 * x / (Real.pi * R ^ 2)) *
        (2 * Real.arccos (x / (2 * R)) - Real.sin (2 * Real.arccos (x / (2 * R))))) s =
    Set.indicator (Set.Ioo 0 (2 * R))
      (fun x ↦ (x / (Real.pi * R ^ 4)) *
        ((-4 * R ^ 2 * x + x ^ 3 +
          8 * R ^ 2 * √(4 * R ^ 2 - x ^ 2) *
            arccot ((2 * R + x) / √(4 * R ^ 2 - x ^ 2))) /
          √(4 * R ^ 2 - x ^ 2))) s := by
  by_cases hsIcc : s ∈ Set.Icc 0 (2 * R)
  · rcases eq_or_lt_of_le hsIcc.1 with rfl | hs0
    · simp [Set.indicator_of_mem hsIcc]
    · rcases eq_or_lt_of_le hsIcc.2 with h2R | hs2R
      · subst h2R
        have hdiv : (2 * R) / (2 * R) = 1 := div_self (by positivity)
        simp [Set.indicator_of_mem hsIcc, hdiv]
      · have hsIoo : s ∈ Set.Ioo 0 (2 * R) := ⟨hs0, hs2R⟩
        have hsub_pos : 0 < 4 * R ^ 2 - s ^ 2 := by nlinarith [hs0, hs2R]
        rw [Set.indicator_of_mem hsIcc, Set.indicator_of_mem hsIoo,
          arccot_two_mul_add_div_sqrt hR hsIoo, sin_two_mul_arccos_div hR hsIoo]
        set q : ℝ := √(4 * R ^ 2 - s ^ 2)
        have hq_ne : q ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
        have hR_ne : R ≠ 0 := hR.ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
        ring
  · have hsIoo : s ∉ Set.Ioo 0 (2 * R) := fun h ↦ hsIcc (Set.Ioo_subset_Icc_self h)
    rw [Set.indicator_of_notMem hsIcc, Set.indicator_of_notMem hsIoo]

end PaperLib.Real

end ArccotSection

section IntegralGeometryKernelsSection

open MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-- Shifting a $2\pi$-periodic Borel measurable function $h : \mathbb{R} \to [0, \infty]$ by any
$\delta \in \mathbb{R}$ preserves its Lebesgue integral over $(0, 2\pi)$. -/
theorem setLIntegral_Ioo_two_pi_add_right {h : ℝ → ℝ≥0∞} (hmeas : Measurable h)
    (hper : Function.Periodic h (2 * Real.pi)) (δ : ℝ) :
    ∫⁻ γ in Set.Ioo 0 (2 * Real.pi), h (γ + δ) = ∫⁻ γ in Set.Ioo 0 (2 * Real.pi), h γ := by
  have hmap : Measure.map (· + δ) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) =
      volume.restrict (Set.Ioc δ (δ + 2 * Real.pi)) := by
    ext s hs
    rw [Measure.map_apply (measurable_add_const δ) hs,
      Measure.restrict_apply (hs.preimage (measurable_add_const δ)),
      Measure.restrict_apply hs,
      ← (measurePreserving_add_right volume δ).measure_preimage
        (hs.inter measurableSet_Ioc).nullMeasurableSet]
    congr 1
    ext γ
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _h2, _h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, _h2, _h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  calc ∫⁻ γ in Set.Ioo 0 (2 * Real.pi), h (γ + δ)
      = ∫⁻ γ in Set.Ioc 0 (2 * Real.pi), h (γ + δ) := setLIntegral_congr Ioo_ae_eq_Ioc
    _ = ∫⁻ u, h u ∂Measure.map (· + δ) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        (lintegral_map hmeas (measurable_add_const δ)).symm
    _ = ∫⁻ u in Set.Ioc δ (δ + 2 * Real.pi), h u := by rw [hmap]
    _ = ∫⁻ u in Set.Ioc 0 (0 + 2 * Real.pi), h u :=
        (isAddFundamentalDomain_Ioc Real.two_pi_pos δ).setLIntegral_eq
          (isAddFundamentalDomain_Ioc Real.two_pi_pos 0) h hper.map_vadd_zmultiples
    _ = ∫⁻ γ in Set.Ioo 0 (2 * Real.pi), h γ := by
        rw [zero_add]
        exact setLIntegral_congr Ioo_ae_eq_Ioc.symm

/-- Shifting a $2\pi$-periodic Borel measurable function $h : \mathbb{R} \to [0, \infty]$ by any
$\delta \in \mathbb{R}$ preserves its Lebesgue integral over $[0, 2\pi]$. -/
theorem setLIntegral_Icc_two_pi_add_right {h : ℝ → ℝ≥0∞} (hmeas : Measurable h)
    (hper : Function.Periodic h (2 * Real.pi)) (δ : ℝ) :
    ∫⁻ γ in Set.Icc 0 (2 * Real.pi), h (γ + δ) = ∫⁻ γ in Set.Icc 0 (2 * Real.pi), h γ := by
  rw [setLIntegral_congr Ioo_ae_eq_Icc.symm, setLIntegral_Ioo_two_pi_add_right hmeas hper δ,
    setLIntegral_congr Ioo_ae_eq_Icc]

private lemma periodic_polarUnitVec : Function.Periodic polarUnitVec (2 * Real.pi) := fun γ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma complexEuclideanEquiv_polarCoord_symm (r γ : ℝ) :
    complexEuclideanEquiv (Complex.polarCoord.symm (r, γ)) = r • polarUnitVec γ := by
  have hz : Complex.polarCoord.symm (r, γ) = r • unitDir γ := by
    apply Complex.ext <;>
      simp only [Complex.polarCoord_symm_apply, Complex.real_smul, re_unitDir, im_unitDir,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring
  rw [hz, map_smul, complexEuclideanEquiv_unitDir]

/-- Planar polar-coordinate change of variables on `EuclideanSpace ℝ (Fin 2)` along
`polarUnitVec` with angle integrated over $(0, 2\pi)$. -/
theorem lintegral_euclideanSpace_fin_two_polarUnitVec
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ENNReal.ofReal r * g (r • polarUnitVec γ) := by
  have hjoint : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (p.1 • polarUnitVec p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hg.comp (continuous_fst.smul (continuous_polarUnitVec.comp continuous_snd)).measurable)
  calc ∫⁻ z, g z
      = ∫⁻ w : ℂ, g (complexEuclideanEquiv w) := by
        rw [← measurePreserving_complexEuclideanEquiv.lintegral_comp_emb
          complexEuclideanEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding g]
    _ = ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • g (complexEuclideanEquiv (Complex.polarCoord.symm p)) :=
        (Complex.lintegral_comp_polarCoord_symm (fun w ↦ g (complexEuclideanEquiv w))).symm
    _ = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 * g (p.1 • polarUnitVec p.2) := by
        rw [polarCoord_target]
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, γ⟩ _ ↦ ?_
        rw [smul_eq_mul, complexEuclideanEquiv_polarCoord_symm]
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * g (r • polarUnitVec γ) := by
        rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod _ hjoint.aemeasurable]
    _ = ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
          ENNReal.ofReal r * g (r • polarUnitVec γ) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        let h : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal r * g (r • polarUnitVec γ)
        have hh_meas : Measurable h :=
          measurable_const.mul (hg.comp (continuous_polarUnitVec.const_smul r).measurable)
        have hh_per : Function.Periodic h (2 * Real.pi) := fun γ ↦ by
          simp only [h, periodic_polarUnitVec γ]
        have hshift : ∫⁻ γ in Set.Ioo 0 (2 * Real.pi), h (γ + -Real.pi) =
            ∫⁻ u in Set.Ioo (-Real.pi) Real.pi, h u := by
          rw [(measurePreserving_add_right volume (-Real.pi)).setLIntegral_comp_emb
            (measurableEmbedding_addRight (-Real.pi)) h (Set.Ioo 0 (2 * Real.pi)),
            Set.image_add_const_Ioo, zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring]
        exact hshift.symm.trans (setLIntegral_Ioo_two_pi_add_right hh_meas hh_per (-Real.pi))

/-- Tangent-aligned planar polar-coordinate change of variables on `EuclideanSpace ℝ (Fin 2)` along
`polarOrthVec` with angle integrated over $(0, 2\pi)$. -/
theorem lintegral_euclideanSpace_fin_two_polarOrthVec
    {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ γ in Set.Ioo 0 (2 * Real.pi),
        ENNReal.ofReal r * g (r • polarOrthVec γ) := by
  rw [lintegral_euclideanSpace_fin_two_polarUnitVec hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  let h : ℝ → ℝ≥0∞ := fun γ ↦ ENNReal.ofReal r * g (r • polarUnitVec γ)
  have hh_meas : Measurable h :=
    measurable_const.mul (hg.comp (continuous_polarUnitVec.const_smul r).measurable)
  have hh_per : Function.Periodic h (2 * Real.pi) := fun γ ↦ by
    simp only [h, periodic_polarUnitVec γ]
  rw [← setLIntegral_Ioo_two_pi_add_right hh_meas hh_per (Real.pi / 2)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun γ _ ↦ ?_
  simp only [h, polarOrthVec_eq_polarUnitVec]

private lemma setIntegral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, f x = ∫ x in a..b, f x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma cont_ii {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private lemma setIntegral_Icc_abs_sub_inner {L t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (-L) L) :
    ∫ t₂ in Set.Icc (-L) L, |t₁ - t₂| = t₁ ^ 2 + L ^ 2 := by
  have hL2 : -L ≤ L := by linarith [ht₁.1, ht₁.2]
  rw [setIntegral_Icc_eq_intervalIntegral hL2,
    ← intervalIntegral.integral_add_adjacent_intervals (b := t₁)
      (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _)]
  have h1 : ∫ t₂ in (-L)..t₁, |t₁ - t₂| = (t₁ + L) ^ 2 / 2 := by
    have hcongr : ∫ t₂ in (-L)..t₁, |t₁ - t₂| = ∫ t₂ in (-L)..t₁, (t₁ - t₂) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₂ ht₂ ↦ ?_)
      rw [Set.uIoc_of_le ht₁.1] at ht₂
      exact abs_of_nonneg (sub_nonneg.mpr ht₂.2)
    rw [hcongr, intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _)
      (cont_ii (by fun_prop) _ _), intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have h2 : ∫ t₂ in t₁..L, |t₁ - t₂| = (L - t₁) ^ 2 / 2 := by
    have hcongr : ∫ t₂ in t₁..L, |t₁ - t₂| = ∫ t₂ in t₁..L, (t₂ - t₁) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₂ ht₂ ↦ ?_)
      rw [Set.uIoc_of_le ht₁.2] at ht₂
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr ht₂.1.le)
    rw [hcongr, intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _)
      (cont_ii (by fun_prop) _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1, h2]
  ring

/-- Symmetric pairwise-distance box integral $\int_{-L}^L \int_{-L}^L |t_1 - t_2|\,\mathrm{d}t_2\,
\mathrm{d}t_1 = \frac{8}{3} L^3$ for $L \ge 0$. -/
theorem setIntegral_Icc_abs_sub_Icc {L : ℝ} (hL : 0 ≤ L) :
    ∫ t₁ in Set.Icc (-L) L, ∫ t₂ in Set.Icc (-L) L, |t₁ - t₂| = (8 / 3 : ℝ) * L ^ 3 := by
  have hcongr : ∫ t₁ in Set.Icc (-L) L, (∫ t₂ in Set.Icc (-L) L, |t₁ - t₂|) =
      ∫ t₁ in Set.Icc (-L) L, (t₁ ^ 2 + L ^ 2) :=
    setIntegral_congr_fun measurableSet_Icc fun t₁ ht₁ ↦ setIntegral_Icc_abs_sub_inner ht₁
  rw [hcongr, setIntegral_Icc_eq_intervalIntegral (by linarith),
    intervalIntegral.integral_add (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
    integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Extended nonnegative symmetric pairwise-distance box integral on $[-L, L]^2$ for $L \ge 0$. -/
theorem setLIntegral_Icc_abs_sub_Icc {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ t₁ in Set.Icc (-L) L, ∫⁻ t₂ in Set.Icc (-L) L, ENNReal.ofReal |t₁ - t₂| =
      ENNReal.ofReal ((8 / 3 : ℝ) * L ^ 3) := by
  have hinner : ∀ t₁ : ℝ, ∫⁻ t₂ in Set.Icc (-L) L, ENNReal.ofReal |t₁ - t₂| =
      ENNReal.ofReal (∫ t₂ in Set.Icc (-L) L, |t₁ - t₂|) := fun t₁ ↦
    (ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun t₂ : ℝ ↦ |t₁ - t₂|).integrableOn_Icc)
      (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  have houter_int : IntegrableOn (fun t₁ ↦ ∫ t₂ in Set.Icc (-L) L, |t₁ - t₂|)
      (Set.Icc (-L) L) :=
    IntegrableOn.congr_fun
      ((by fun_prop : Continuous fun t₁ : ℝ ↦ t₁ ^ 2 + L ^ 2).integrableOn_Icc)
      (fun t₁ ht₁ ↦ (setIntegral_Icc_abs_sub_inner ht₁).symm) measurableSet_Icc
  rw [setLIntegral_congr_fun measurableSet_Icc fun t₁ _ ↦ hinner t₁,
    ← ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _),
    setIntegral_Icc_abs_sub_Icc hL]

/-- Symmetric squared-distance box integral $\int_{-L}^L \int_{-L}^L (t_1 - t_2)^2\,\mathrm{d}t_2\,
\mathrm{d}t_1 = \frac{8}{3} L^4$ for $L \ge 0$. -/
theorem setIntegral_Icc_sq_sub_Icc {L : ℝ} (hL : 0 ≤ L) :
    ∫ t₁ in Set.Icc (-L) L, ∫ t₂ in Set.Icc (-L) L, (t₁ - t₂) ^ 2 = (8 / 3 : ℝ) * L ^ 4 := by
  have hL2 : -L ≤ L := by linarith
  have hinner : ∀ t₁ : ℝ, ∫ t₂ in Set.Icc (-L) L, (t₁ - t₂) ^ 2 =
      2 * L * t₁ ^ 2 + (2 / 3 : ℝ) * L ^ 3 := fun t₁ ↦ by
    rw [setIntegral_Icc_eq_intervalIntegral hL2]
    have hexp : (fun t₂ : ℝ ↦ (t₁ - t₂) ^ 2) =
        fun t₂ : ℝ ↦ (t₁ ^ 2 - 2 * t₁ * t₂) + t₂ ^ 2 := by ext t₂; ring
    rw [hexp, intervalIntegral.integral_add (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
      intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    ring
  simp_rw [hinner]
  rw [setIntegral_Icc_eq_intervalIntegral hL2,
    intervalIntegral.integral_add (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integrableOn_Icc_straddle_ge (L s t₁ : ℝ) :
    IntegrableOn (fun t₂ ↦ if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) (Set.Icc (-L) L) := by
  by_cases h : s ≤ t₁
  · have hfn : (fun t₂ : ℝ ↦ if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) =
        (Set.Iic s).indicator (fun t₂ : ℝ ↦ |t₁ - t₂|) := by
      ext t₂; by_cases ht₂ : t₂ ≤ s <;> simp [ht₂, h]
    rw [hfn]
    exact ((by fun_prop : Continuous fun t₂ : ℝ ↦ |t₁ - t₂|).integrableOn_Icc).indicator
      measurableSet_Iic
  · simp [h]

private lemma integrableOn_Icc_straddle_le (L s t₁ : ℝ) :
    IntegrableOn (fun t₂ ↦ if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0) (Set.Icc (-L) L) := by
  by_cases h : t₁ ≤ s
  · have hfn : (fun t₂ : ℝ ↦ if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0) =
        (Set.Ici s).indicator (fun t₂ : ℝ ↦ |t₁ - t₂|) := by
      ext t₂; by_cases ht₂ : s ≤ t₂ <;> simp [ht₂, h]
    rw [hfn]
    exact ((by fun_prop : Continuous fun t₂ : ℝ ↦ |t₁ - t₂|).integrableOn_Icc).indicator
      measurableSet_Ici
  · simp [h]

private lemma setIntegral_Icc_straddle_ge_inner {L s t₁ : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) =
      if s ≤ t₁ then (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2 else 0 := by
  by_cases hst₁ : s ≤ t₁
  · simp only [hst₁, and_true, ↓reduceIte]
    have hL2 : -L ≤ L := by linarith [hs.1, hs.2]
    let f : ℝ → ℝ := (Set.Iic s).indicator (fun t₂ : ℝ ↦ |t₁ - t₂|)
    have hfn : (fun t₂ : ℝ ↦ if t₂ ≤ s then |t₁ - t₂| else 0) = f := by
      ext t₂; by_cases ht₂ : t₂ ≤ s <;> simp [f, ht₂]
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
      (((by fun_prop : Continuous fun t₂ : ℝ ↦ |t₁ - t₂|).integrableOn_uIcc).indicator
        measurableSet_Iic).intervalIntegrable
    rw [hfn, setIntegral_Icc_eq_intervalIntegral hL2,
      ← intervalIntegral.integral_add_adjacent_intervals (b := s) (hf_int (-L) s) (hf_int s L)]
    have h1 : ∫ t₂ in (-L)..s, f t₂ = ∫ t₂ in (-L)..s, (t₁ - t₂) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₂ ht₂ ↦ ?_)
      rw [Set.uIoc_of_le hs.1] at ht₂
      have hmem : t₂ ∈ Set.Iic s := ht₂.2
      simp only [f, Set.indicator_of_mem hmem]
      exact abs_of_nonneg (by linarith [ht₂.2])
    have h2 : ∫ t₂ in s..L, f t₂ = 0 := by
      rw [← intervalIntegral.integral_zero (a := s) (b := L)]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₂ ht₂ ↦ ?_)
      rw [Set.uIoc_of_le hs.2] at ht₂
      have hnot : t₂ ∉ Set.Iic s := not_le.mpr ht₂.1
      simp only [f, Set.indicator_of_notMem hnot]
    rw [h1, h2, add_zero, intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _)
      (cont_ii (by fun_prop) _ _), intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  · simp [hst₁]

private lemma integrableOn_Icc_straddle_ge_outer {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    IntegrableOn (fun t₁ ↦ ∫ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0))
      (Set.Icc (-L) L) := by
  simp_rw [setIntegral_Icc_straddle_ge_inner hs]
  have hfn : (fun t₁ : ℝ ↦ if s ≤ t₁ then (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2 else 0) =
      (Set.Ici s).indicator (fun t₁ : ℝ ↦ (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2) := by
    ext t₁; by_cases h : s ≤ t₁ <;> simp [h]
  rw [hfn]
  have hc : Continuous fun t₁ : ℝ ↦ (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2 := by fun_prop
  exact hc.integrableOn_Icc.indicator measurableSet_Ici

/-- Ordered straddle integral $\int_{-L}^L \int_{-L}^L \mathbf{1}_{\{t_2 \le s \le t_1\}}
|t_1 - t_2|\,\mathrm{d}t_2\,\mathrm{d}t_1 = L (L^2 - s^2)$ for $s \in [-L, L]$. -/
theorem setIntegral_Icc_abs_sub_straddle_ge {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫ t₁ in Set.Icc (-L) L, ∫ t₂ in Set.Icc (-L) L,
      (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) = L * (L ^ 2 - s ^ 2) := by
  have hL2 : -L ≤ L := by linarith [hs.1, hs.2]
  simp_rw [setIntegral_Icc_straddle_ge_inner hs]
  let g : ℝ → ℝ := (Set.Ici s).indicator (fun t₁ : ℝ ↦ (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2)
  have hg_eq : (fun t₁ : ℝ ↦ if s ≤ t₁ then (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2 else 0) = g := by
    ext t₁; by_cases h : s ≤ t₁ <;> simp [g, h]
  have hc : Continuous fun t₁ : ℝ ↦ (s + L) * t₁ - (s ^ 2 - L ^ 2) / 2 := by fun_prop
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (hc.integrableOn_uIcc.indicator measurableSet_Ici).intervalIntegrable
  rw [hg_eq, setIntegral_Icc_eq_intervalIntegral hL2,
    ← intervalIntegral.integral_add_adjacent_intervals (b := s) (hg_int (-L) s) (hg_int s L)]
  have h1 : ∫ t₁ in (-L)..s, g t₁ = 0 := by
    rw [intervalIntegral.integral_of_le hs.1, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t₁ ht₁ ↦ ?_
    have hnot : t₁ ∉ Set.Ici s := not_le.mpr ht₁.2
    simp only [g, Set.indicator_of_notMem hnot]
  have h2 : ∫ t₁ in s..L, g t₁ =
      ∫ t₁ in s..L, ((s + L) * t₁ - (s ^ 2 - L ^ 2) / 2) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₁ ht₁ ↦ ?_)
    rw [Set.uIoc_of_le hs.2] at ht₁
    have hmem : t₁ ∈ Set.Ici s := ht₁.1.le
    simp only [g, Set.indicator_of_mem hmem]
  rw [h1, zero_add, h2, intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _)
    (cont_ii (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma setIntegral_Icc_straddle_le_inner {L s t₁ : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0) =
      if t₁ ≤ s then (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁ else 0 := by
  by_cases ht₁s : t₁ ≤ s
  · simp only [ht₁s, true_and, ↓reduceIte]
    have hL2 : -L ≤ L := by linarith [hs.1, hs.2]
    let f : ℝ → ℝ := (Set.Ici s).indicator (fun t₂ : ℝ ↦ |t₁ - t₂|)
    have hfn : (fun t₂ : ℝ ↦ if s ≤ t₂ then |t₁ - t₂| else 0) = f := by
      ext t₂; by_cases ht₂ : s ≤ t₂ <;> simp [f, ht₂]
    have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
      (((by fun_prop : Continuous fun t₂ : ℝ ↦ |t₁ - t₂|).integrableOn_uIcc).indicator
        measurableSet_Ici).intervalIntegrable
    rw [hfn, setIntegral_Icc_eq_intervalIntegral hL2,
      ← intervalIntegral.integral_add_adjacent_intervals (b := s) (hf_int (-L) s) (hf_int s L)]
    have h1 : ∫ t₂ in (-L)..s, f t₂ = 0 := by
      rw [intervalIntegral.integral_of_le hs.1, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t₂ ht₂ ↦ ?_
      have hnot : t₂ ∉ Set.Ici s := not_le.mpr ht₂.2
      simp only [f, Set.indicator_of_notMem hnot]
    have h2 : ∫ t₂ in s..L, f t₂ = ∫ t₂ in s..L, (t₂ - t₁) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₂ ht₂ ↦ ?_)
      rw [Set.uIoc_of_le hs.2] at ht₂
      have hmem : t₂ ∈ Set.Ici s := ht₂.1.le
      simp only [f, Set.indicator_of_mem hmem]
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith [ht₂.1.le])
    rw [h1, zero_add, h2, intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _)
      (cont_ii (by fun_prop) _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]
  · simp [ht₁s]

private lemma integrableOn_Icc_straddle_le_outer {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    IntegrableOn (fun t₁ ↦ ∫ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0))
      (Set.Icc (-L) L) := by
  simp_rw [setIntegral_Icc_straddle_le_inner hs]
  have hfn : (fun t₁ : ℝ ↦ if t₁ ≤ s then (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁ else 0) =
      (Set.Iic s).indicator (fun t₁ : ℝ ↦ (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁) := by
    ext t₁; by_cases h : t₁ ≤ s <;> simp [h]
  rw [hfn]
  exact ((by fun_prop : Continuous fun t₁ : ℝ ↦ (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁
    ).integrableOn_Icc).indicator measurableSet_Iic

/-- Ordered straddle integral $\int_{-L}^L \int_{-L}^L \mathbf{1}_{\{t_1 \le s \le t_2\}}
|t_1 - t_2|\,\mathrm{d}t_2\,\mathrm{d}t_1 = L (L^2 - s^2)$ for $s \in [-L, L]$. -/
theorem setIntegral_Icc_abs_sub_straddle_le {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫ t₁ in Set.Icc (-L) L, ∫ t₂ in Set.Icc (-L) L,
      (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0) = L * (L ^ 2 - s ^ 2) := by
  have hL2 : -L ≤ L := by linarith [hs.1, hs.2]
  simp_rw [setIntegral_Icc_straddle_le_inner hs]
  let g : ℝ → ℝ := (Set.Iic s).indicator (fun t₁ : ℝ ↦ (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁)
  have hg_eq : (fun t₁ : ℝ ↦ if t₁ ≤ s then (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁ else 0) = g := by
    ext t₁; by_cases h : t₁ ≤ s <;> simp [g, h]
  have hc : Continuous fun t₁ : ℝ ↦ (L ^ 2 - s ^ 2) / 2 - (L - s) * t₁ := by fun_prop
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (hc.integrableOn_uIcc.indicator measurableSet_Iic).intervalIntegrable
  rw [hg_eq, setIntegral_Icc_eq_intervalIntegral hL2,
    ← intervalIntegral.integral_add_adjacent_intervals (b := s) (hg_int (-L) s) (hg_int s L)]
  have h1 : ∫ t₁ in (-L)..s, g t₁ =
      ∫ t₁ in (-L)..s, ((L ^ 2 - s ^ 2) / 2 - (L - s) * t₁) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₁ ht₁ ↦ ?_)
    rw [Set.uIoc_of_le hs.1] at ht₁
    have hmem : t₁ ∈ Set.Iic s := ht₁.2
    simp only [g, Set.indicator_of_mem hmem]
  have h2 : ∫ t₁ in s..L, g t₁ = 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := L)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t₁ ht₁ ↦ ?_)
    rw [Set.uIoc_of_le hs.2] at ht₁
    have hnot : t₁ ∉ Set.Iic s := not_le.mpr ht₁.1
    simp only [g, Set.indicator_of_notMem hnot]
  rw [h1, h2, add_zero, intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _)
    (cont_ii (by fun_prop) _ _), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id]
  ring

private lemma straddle_abs_sub_eq_add (s t₁ t₂ : ℝ) :
    (if min t₁ t₂ ≤ s ∧ s ≤ max t₁ t₂ then |t₁ - t₂| else 0) =
      (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) +
        (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0) := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hnot : ¬(t₂ ≤ s ∧ s ≤ t₁) := fun ⟨h1, h2⟩ ↦ (not_le_of_gt hlt) (h1.trans h2)
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    simp [hnot]
  · simp
  · have hnot : ¬(t₁ ≤ s ∧ s ≤ t₂) := fun ⟨h1, h2⟩ ↦ (not_le_of_gt hgt) (h1.trans h2)
    rw [min_eq_right hgt.le, max_eq_left hgt.le]
    simp [hnot]

/-- Single-point straddle integral $\int_{-L}^L \int_{-L}^L
\mathbf{1}_{\{\min(t_1, t_2) \le s \le \max(t_1, t_2)\}} |t_1 - t_2|\,\mathrm{d}t_2\,\mathrm{d}t_1
= 2 L (L^2 - s^2)$ for $s \in [-L, L]$. -/
theorem setIntegral_Icc_abs_sub_straddle {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫ t₁ in Set.Icc (-L) L, ∫ t₂ in Set.Icc (-L) L,
      (if min t₁ t₂ ≤ s ∧ s ≤ max t₁ t₂ then |t₁ - t₂| else 0) =
      2 * L * (L ^ 2 - s ^ 2) := by
  simp_rw [straddle_abs_sub_eq_add s]
  have hsplit : ∀ t₁ : ℝ,
      ∫ t₂ in Set.Icc (-L) L, ((if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) +
        (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0)) =
      (∫ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0)) +
        (∫ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0)) := fun t₁ ↦
    integral_add (integrableOn_Icc_straddle_ge L s t₁) (integrableOn_Icc_straddle_le L s t₁)
  simp_rw [hsplit]
  rw [integral_add (integrableOn_Icc_straddle_ge_outer hs) (integrableOn_Icc_straddle_le_outer hs),
    setIntegral_Icc_abs_sub_straddle_ge hs, setIntegral_Icc_abs_sub_straddle_le hs]
  ring

private lemma lintegral_Icc_straddle_ge_inner (L s t₁ : ℝ) :
    ∫⁻ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0) =
      ENNReal.ofReal (∫ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0)) := by
  have heq : ∫⁻ t₂ in Set.Icc (-L) L,
      ENNReal.ofReal (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0) =
      ENNReal.ofReal (∫ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then |t₁ - t₂| else 0)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_Icc_straddle_ge L s t₁)
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> positivity)).symm
  rw [← heq]
  refine setLIntegral_congr_fun measurableSet_Icc fun t₂ _ ↦ ?_
  by_cases h : t₂ ≤ s ∧ s ≤ t₁ <;> simp [h]

private lemma lintegral_Icc_straddle_le_inner (L s t₁ : ℝ) :
    ∫⁻ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then ENNReal.ofReal |t₁ - t₂| else 0) =
      ENNReal.ofReal (∫ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0)) := by
  have heq : ∫⁻ t₂ in Set.Icc (-L) L,
      ENNReal.ofReal (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0) =
      ENNReal.ofReal (∫ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then |t₁ - t₂| else 0)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_Icc_straddle_le L s t₁)
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> positivity)).symm
  rw [← heq]
  refine setLIntegral_congr_fun measurableSet_Icc fun t₂ _ ↦ ?_
  by_cases h : t₁ ≤ s ∧ s ≤ t₂ <;> simp [h]

/-- Extended nonnegative ordered straddle integral for $t_2 \le s \le t_1$ on $[-L, L]^2$. -/
theorem setLIntegral_Icc_abs_sub_straddle_ge {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫⁻ t₁ in Set.Icc (-L) L, ∫⁻ t₂ in Set.Icc (-L) L,
      (if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0) =
      ENNReal.ofReal (L * (L ^ 2 - s ^ 2)) := by
  simp_rw [lintegral_Icc_straddle_ge_inner L s]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Icc_straddle_ge_outer hs)
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ by split_ifs <;> positivity),
    setIntegral_Icc_abs_sub_straddle_ge hs]

/-- Extended nonnegative ordered straddle integral for $t_1 \le s \le t_2$ on $[-L, L]^2$. -/
theorem setLIntegral_Icc_abs_sub_straddle_le {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫⁻ t₁ in Set.Icc (-L) L, ∫⁻ t₂ in Set.Icc (-L) L,
      (if t₁ ≤ s ∧ s ≤ t₂ then ENNReal.ofReal |t₁ - t₂| else 0) =
      ENNReal.ofReal (L * (L ^ 2 - s ^ 2)) := by
  simp_rw [lintegral_Icc_straddle_le_inner L s]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Icc_straddle_le_outer hs)
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ by split_ifs <;> positivity),
    setIntegral_Icc_abs_sub_straddle_le hs]

/-- Extended nonnegative single-point straddle integral on $[-L, L]^2$ for $s \in [-L, L]$. -/
theorem setLIntegral_Icc_abs_sub_straddle {L s : ℝ} (hs : s ∈ Set.Icc (-L) L) :
    ∫⁻ t₁ in Set.Icc (-L) L, ∫⁻ t₂ in Set.Icc (-L) L,
      (if min t₁ t₂ ≤ s ∧ s ≤ max t₁ t₂ then ENNReal.ofReal |t₁ - t₂| else 0) =
      ENNReal.ofReal (2 * L * (L ^ 2 - s ^ 2)) := by
  have hpt : ∀ t₁ t₂ : ℝ,
      (if min t₁ t₂ ≤ s ∧ s ≤ max t₁ t₂ then ENNReal.ofReal |t₁ - t₂| else 0) =
        (if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0) +
          (if t₁ ≤ s ∧ s ≤ t₂ then ENNReal.ofReal |t₁ - t₂| else 0) := fun t₁ t₂ ↦ by
    have h := congrArg ENNReal.ofReal (straddle_abs_sub_eq_add s t₁ t₂)
    rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)] at h
    simpa [apply_ite ENNReal.ofReal] using h
  have hmeas_ge : ∀ t₁ : ℝ,
      Measurable (fun t₂ : ℝ ↦ if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0) :=
    fun t₁ ↦ by
      by_cases h : s ≤ t₁
      · have hfn : (fun t₂ : ℝ ↦ if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0) =
            (Set.Iic s).indicator (fun t₂ : ℝ ↦ ENNReal.ofReal |t₁ - t₂|) := by
          ext t₂; by_cases ht₂ : t₂ ≤ s <;> simp [ht₂, h]
        rw [hfn]
        have hc : Continuous fun t₂ : ℝ ↦ |t₁ - t₂| := by fun_prop
        exact (ENNReal.measurable_ofReal.comp hc.measurable).indicator measurableSet_Iic
      · simp [h]
  have houter_meas_ge : Measurable (fun t₁ : ℝ ↦ ∫⁻ t₂ in Set.Icc (-L) L,
      (if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0)) := by
    have heq : (fun t₁ : ℝ ↦ ∫⁻ t₂ in Set.Icc (-L) L,
        (if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0)) =
        fun t₁ : ℝ ↦ ENNReal.ofReal
          ((Set.Ici s).indicator (fun x : ℝ ↦ (s + L) * x - (s ^ 2 - L ^ 2) / 2) t₁) := by
      ext t₁
      rw [lintegral_Icc_straddle_ge_inner L s t₁, setIntegral_Icc_straddle_ge_inner hs]
      by_cases h : s ≤ t₁ <;> simp [h]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (((by fun_prop : Continuous fun x : ℝ ↦ (s + L) * x - (s ^ 2 - L ^ 2) / 2).measurable
        ).indicator measurableSet_Ici)
  simp_rw [hpt]
  have hadd_in : ∀ t₁ : ℝ, ∫⁻ t₂ in Set.Icc (-L) L,
      ((if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0) +
        (if t₁ ≤ s ∧ s ≤ t₂ then ENNReal.ofReal |t₁ - t₂| else 0)) =
      (∫⁻ t₂ in Set.Icc (-L) L, (if t₂ ≤ s ∧ s ≤ t₁ then ENNReal.ofReal |t₁ - t₂| else 0)) +
        (∫⁻ t₂ in Set.Icc (-L) L, (if t₁ ≤ s ∧ s ≤ t₂ then ENNReal.ofReal |t₁ - t₂| else 0)) :=
    fun t₁ ↦ lintegral_add_left (hmeas_ge t₁) _
  simp_rw [hadd_in]
  have hnonneg : 0 ≤ L * (L ^ 2 - s ^ 2) :=
    mul_nonneg (by linarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
  rw [lintegral_add_left houter_meas_ge _, setLIntegral_Icc_abs_sub_straddle_ge hs,
    setLIntegral_Icc_abs_sub_straddle_le hs, ← ENNReal.ofReal_add hnonneg hnonneg]
  congr 1
  ring

private lemma setIntegral_Icc_zero_comp_mul_sin {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ ρ in Set.Icc 0 R, g ρ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g (R * Real.sin θ) * (R * Real.cos θ) := by
  rw [setIntegral_Icc_eq_intervalIntegral hR]
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun θ ↦ R * Real.sin θ) (f' := fun θ ↦ R * Real.cos θ)
    (a := 0) (b := Real.pi / 2)
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul R)
    (by fun_prop) hg.continuousOn
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one, Function.comp_apply] at hsub
  exact hsub.symm

private lemma rpow_three_halves_mul_sin {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    (R ^ 2 - (R * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) = R ^ 3 * Real.cos θ ^ 3 := by
  have hcos_nn : 0 ≤ R * Real.cos θ :=
    mul_nonneg hR (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
  have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
    linear_combination R ^ 2 * (Real.sin_sq_add_cos_sq θ).symm
  rw [hsq, ← Real.rpow_natCast (R * Real.cos θ) 2, ← Real.rpow_mul hcos_nn,
    show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]

private lemma integral_cos_pow_four_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 4 = 3 * Real.pi / 16 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, integral_cos_pow]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
    integral_cos_sq]
  ring

/-- Semicircular moment $\int_0^R (R^2 - \rho^2)^{3/2}\,\mathrm{d}\rho = \frac{3\pi}{16} R^4$ for
$R \ge 0$. -/
theorem setIntegral_Icc_sub_sq_rpow_three_halves {R : ℝ} (hR : 0 ≤ R) :
    ∫ ρ in Set.Icc 0 R, (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2) = (3 * Real.pi / 16) * R ^ 4 := by
  rw [setIntegral_Icc_zero_comp_mul_sin hR (g := fun ρ ↦ (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2))
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      (by fun_prop : Continuous fun ρ : ℝ ↦ R ^ 2 - ρ ^ 2))]
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (R ^ 2 - (R * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) * (R * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), R ^ 4 * Real.cos θ ^ 4 := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le (by positivity)] at hθ
    rw [rpow_three_halves_mul_sin hR ⟨hθ.1.le, hθ.2⟩]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_cos_pow_four_pi_div_two]
  ring

/-- First semicircular moment $\int_0^R \rho (R^2 - \rho^2)^{3/2}\,\mathrm{d}\rho = \frac{1}{5} R^5$
for $R \ge 0$. -/
theorem setIntegral_Icc_mul_sub_sq_rpow_three_halves {R : ℝ} (hR : 0 ≤ R) :
    ∫ ρ in Set.Icc 0 R, ρ * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2) = (1 / 5 : ℝ) * R ^ 5 := by
  rw [setIntegral_Icc_zero_comp_mul_sin hR (g := fun ρ ↦ ρ * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2))
    (continuous_id.mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      (by fun_prop : Continuous fun ρ : ℝ ↦ R ^ 2 - ρ ^ 2)))]
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      R * Real.sin θ * (R ^ 2 - (R * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) * (R * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), R ^ 5 * (Real.sin θ ^ (2 * 0 + 1) * Real.cos θ ^ 4) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le (by positivity)] at hθ
    rw [rpow_three_halves_mul_sin hR ⟨hθ.1.le, hθ.2⟩]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pow_odd_mul_cos_pow 0 4]
  simp only [Real.cos_pi_div_two, Real.cos_zero, pow_zero, mul_one, integral_pow]
  ring

/-- Second semicircular moment $\int_0^R \rho^2 (R^2 - \rho^2)^{3/2}\,\mathrm{d}\rho =
\frac{\pi}{32} R^6$ for $R \ge 0$. -/
theorem setIntegral_Icc_sq_mul_sub_sq_rpow_three_halves {R : ℝ} (hR : 0 ≤ R) :
    ∫ ρ in Set.Icc 0 R, ρ ^ 2 * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2) = (Real.pi / 32) * R ^ 6 := by
  rw [setIntegral_Icc_zero_comp_mul_sin hR
    (g := fun ρ ↦ ρ ^ 2 * (R ^ 2 - ρ ^ 2) ^ ((3 : ℝ) / 2))
    ((continuous_id.pow 2).mul ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      (by fun_prop : Continuous fun ρ : ℝ ↦ R ^ 2 - ρ ^ 2)))]
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (R * Real.sin θ) ^ 2 * (R ^ 2 - (R * Real.sin θ) ^ 2) ^ ((3 : ℝ) / 2) * (R * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), R ^ 6 * (Real.cos θ ^ 4 - Real.cos θ ^ 6) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le (by positivity)] at hθ
    rw [rpow_three_halves_mul_sin hR ⟨hθ.1.le, hθ.2⟩]
    linear_combination R ^ 6 * Real.cos θ ^ 4 * Real.sin_sq_add_cos_sq θ
  have hcos6 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 6 = 5 * Real.pi / 32 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, integral_cos_pow, integral_cos_pow_four_pi_div_two]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
    integral_cos_pow_four_pi_div_two, hcos6]
  ring

/-- Quartic chord-length polynomial integral $\int_0^R (R^2 - \rho^2)^2\,\mathrm{d}\rho =
\frac{8}{15} R^5$ for $R \ge 0$. -/
theorem setIntegral_Icc_sub_sq_sq {R : ℝ} (hR : 0 ≤ R) :
    ∫ ρ in Set.Icc 0 R, (R ^ 2 - ρ ^ 2) ^ 2 = (8 / 15 : ℝ) * R ^ 5 := by
  rw [setIntegral_Icc_eq_intervalIntegral hR]
  have hexp : (fun ρ : ℝ ↦ (R ^ 2 - ρ ^ 2) ^ 2) =
      fun ρ : ℝ ↦ (R ^ 4 - 2 * R ^ 2 * ρ ^ 2) + ρ ^ 4 := by ext ρ; ring
  rw [hexp, intervalIntegral.integral_add (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
    intervalIntegral.integral_sub (cont_ii (by fun_prop) _ _) (cont_ii (by fun_prop) _ _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  ring

/-- Circular-segment integral $\int_{s / 2}^R \sqrt{R^2 - t^2}\,\mathrm{d}t =
\frac{R^2}{4}\bigl(2\arccos\frac{s}{2R} - \sin\bigl(2\arccos\frac{s}{2R}\bigr)\bigr)$ for $R > 0$
and $s \in [0, 2R]$. -/
theorem setIntegral_Icc_sqrt_sub_sq {R s : ℝ} (hR : 0 < R) (hs : s ∈ Set.Icc 0 (2 * R)) :
    ∫ t in Set.Icc (s / 2) R, √(R ^ 2 - t ^ 2) =
      (R ^ 2 / 4) * (2 * Real.arccos (s / (2 * R)) - Real.sin (2 * Real.arccos (s / (2 * R)))) := by
  have hsR : s / 2 ≤ R := by linarith [hs.2]
  have hx0 : 0 ≤ s / (2 * R) := div_nonneg hs.1 (by positivity)
  have hx1 : s / (2 * R) ≤ 1 := (div_le_one (by positivity)).mpr hs.2
  set α : ℝ := Real.arccos (s / (2 * R))
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαpi : α ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx0
  have hcosα : R * Real.cos α = s / 2 := by
    have hR_ne : R ≠ 0 := hR.ne'
    rw [Real.cos_arccos (by linarith) hx1]
    field_simp
  have hcos0 : R * Real.cos 0 = R := by simp
  have hend : ∫ t in (s / 2)..R, √(R ^ 2 - t ^ 2) =
      ∫ t in (R * Real.cos α)..(R * Real.cos 0), √(R ^ 2 - t ^ 2) := by
    rw [hcosα, hcos0]
  rw [setIntegral_Icc_eq_intervalIntegral hsR, hend]
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun θ ↦ R * Real.cos θ) (f' := fun θ ↦ R * -Real.sin θ)
    (g := fun t : ℝ ↦ √(R ^ 2 - t ^ 2))
    (a := α) (b := 0)
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).const_mul R)
    (by fun_prop)
    (by fun_prop : Continuous fun t : ℝ ↦ √(R ^ 2 - t ^ 2)).continuousOn
  simp only [Function.comp_apply] at hsub
  rw [← hsub, intervalIntegral.integral_symm]
  have hneg : -∫ θ in (0 : ℝ)..α, √(R ^ 2 - (R * Real.cos θ) ^ 2) * (R * -Real.sin θ) =
      ∫ θ in (0 : ℝ)..α, R ^ 2 * Real.sin θ ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le hα0] at hθ
    have hsin_nn : 0 ≤ R * Real.sin θ :=
      mul_nonneg hR.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos, hθ.2, hαpi]))
    have hsq : R ^ 2 - (R * Real.cos θ) ^ 2 = (R * Real.sin θ) ^ 2 := by
      linear_combination R ^ 2 * (Real.sin_sq_add_cos_sq θ).symm
    rw [hsq, Real.sqrt_sq hsin_nn]
    ring
  rw [hneg, intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, zero_mul,
    Real.sin_two_mul]
  ring

end PaperLib.MeasureTheory

end IntegralGeometryKernelsSection
