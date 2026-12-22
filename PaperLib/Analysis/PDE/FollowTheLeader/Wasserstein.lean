/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FollowTheLeader.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF

/-!
# Rescaled $1$-Wasserstein Initialization and Strict Quantile Atomization

Cumulative distribution functions, the rescaled $1$-Wasserstein distance between integrable
densities on $\mathbb{R}$, its bridge to `TauCeti.wassersteinEDist 1`, the $O(\max_i w_i)$
initial approximation bound for weighted Follow-the-Leader Eulerian densities, and strict
quantile atomization of compactly supported initial densities.

## Main declarations

* `FollowTheLeader.cdfDensity`, `FollowTheLeader.cdfDensity_def`: cumulative distribution function
  $F_f(x) = \int_{-\infty}^x f(y)\, dy$ of a real density $f : \mathbb{R} \to \mathbb{R}$, with
  continuity (`continuous_cdfDensity`), monotonicity (`cdfDensity_mono`), and interval-integral
  identities (`cdfDensity_sub_cdfDensity`, `integrable_cdfDensity_sub`).
* `FollowTheLeader.wassersteinL1Dist`, `FollowTheLeader.wassersteinL1Dist_def`: rescaled
  $1$-Wasserstein distance $\mathrm{W}_{L,1}(f, g) = \int_{\mathbb{R}} |F_f(x) - F_g(x)|\, dx$,
  with nonnegativity (`wassersteinL1Dist_nonneg`), symmetry (`wassersteinL1Dist_comm`), triangle
  inequality (`wassersteinL1Dist_triangle`), and $L^1$ comparison
  (`wassersteinL1Dist_le_sub_mul_integral_abs_sub`).
* `FollowTheLeader.lintegral_enorm_cdfDensity_sub_eq_mul_wassersteinEDist_one` and
  `FollowTheLeader.wassersteinL1Dist_eq_mul_wassersteinEDist_one`: exact identification of
  `wassersteinL1Dist f g` with $L \cdot W_1(L^{-1} f\, dx, L^{-1} g\, dx)$ via
  `TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`.
* `FollowTheLeader.wassersteinL1Dist_ftlEulerianDensity_init_le_sum_ae`,
  `FollowTheLeader.wassersteinL1Dist_ftlEulerianDensity_init_le`, and
  `FollowTheLeader.tendsto_wassersteinL1Dist_ftlEulerianDensity_init`: initial Eulerian
  approximation bound $\mathrm{W}_{L,1}(\rho_{\mathrm{disc}}(0), \bar{\rho}) \le
  (\max_i w_i)(\bar{x}_n - \bar{x}_0)$ and convergence as $\max_i w_i \to 0$.
* `FollowTheLeader.strictAtomizationPts`, `FollowTheLeader.strictAtomizationPts_zero`,
  `FollowTheLeader.strictAtomizationPts_last_le`,
  `FollowTheLeader.strictMono_strictAtomizationPts`,
  `FollowTheLeader.integral_strictAtomizationPts_eq`,
  `FollowTheLeader.ae_eq_zero_notMem_Icc_strictAtomizationPts`,
  `FollowTheLeader.ftlDiscreteDensity_strictAtomizationPts_le`, and
  `FollowTheLeader.wassersteinL1Dist_ftlEulerianDensity_strictAtomization_le`: recursive strict
  quantile atomization of a compactly supported density, cell mass equipartition, maximum
  density preservation, and initialization error bound.
* `FollowTheLeader.strictAtomizationPts_piecewise_witness`,
  `FollowTheLeader.wassersteinL1Dist_piecewise_witness`, and
  `FollowTheLeader.not_strictMono_strictAtomizationPts_of_mass_mismatch`: concrete active and
  negative witnesses.

## References

* Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy, *Traffic Flow Reconstruction from
  Limited Collected Data*, arXiv:2602.11336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace FollowTheLeader

/-! ### 1. Cumulative Distribution Functions and Rescaled $1$-Wasserstein Distance -/

section WassersteinL1

/-- Cumulative distribution function `F_f(x) = ∫ y in (-∞, x], f(y) dy` of a density `f`. -/
@[expose]
def cdfDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, f y

/-- Definitional formula for `cdfDensity`. -/
theorem cdfDensity_def (f : ℝ → ℝ) (x : ℝ) :
    cdfDensity f x = ∫ y in Set.Iic x, f y := rfl

@[simp]
theorem cdfDensity_zero (x : ℝ) : cdfDensity (0 : ℝ → ℝ) x = 0 := by
  simp [cdfDensity_def]

/-- Nonnegativity of `cdfDensity` for pointwise nonnegative densities. -/
theorem cdfDensity_nonneg {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ cdfDensity f x :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ hf y

/-- Difference of `cdfDensity` values equals the interval integral over `[a, b]`. -/
theorem cdfDensity_sub_cdfDensity {f : ℝ → ℝ} (hf : Integrable f volume) (a b : ℝ) :
    cdfDensity f b - cdfDensity f a = ∫ y in a..b, f y :=
  intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn

/-- Continuity of `cdfDensity f` for an integrable density `f`. -/
theorem continuous_cdfDensity {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (cdfDensity f) := by
  have heq : cdfDensity f = fun x ↦ cdfDensity f 0 + ∫ y in (0 : ℝ)..x, f y := by
    ext x
    linarith [cdfDensity_sub_cdfDensity hf 0 x]
  rw [heq]
  exact continuous_const.add (hf.continuous_primitive 0)

/-- Monotonicity of `cdfDensity f` for a nonnegative integrable density `f`. -/
theorem cdfDensity_mono {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f volume) :
    Monotone (cdfDensity f) := fun _ _ hxy ↦
  setIntegral_mono_set hf_int.integrableOn (ae_of_all _ hf_nn) (Eventually.of_forall fun _ hz ↦
    Set.Iic_subset_Iic.mpr hxy hz)

/-- Vanishing of `cdfDensity f x` to the left of the essential support `[a, b]`. -/
theorem cdfDensity_eq_zero_of_ae_zero_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (h_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → f y = 0) (hx : x ≤ a) :
    cdfDensity f x = 0 := by
  rw [cdfDensity_def, integral_Iic_eq_integral_Iio]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h_supp] with y hy hy_mem
  exact hy fun hmem ↦ (Set.mem_Iio.mp hy_mem).not_ge (hx.trans hmem.1)

/-- Saturation of `cdfDensity f x` at the total integral `∫ f` to the right of `[a, b]`. -/
theorem cdfDensity_eq_integral_of_ae_zero_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf_int : Integrable f volume) (h_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → f y = 0)
    (hx : b ≤ x) :
    cdfDensity f x = ∫ y, f y := by
  have hIoi : ∫ y in Set.Ioi x, f y = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h_supp] with y hy hy_mem
    exact hy fun hmem ↦ (Set.mem_Ioi.mp hy_mem).not_ge (hmem.2.trans hx)
  have hsum := intervalIntegral.integral_Iic_add_Ioi hf_int.integrableOn hf_int.integrableOn
    (b := x)
  rw [hIoi, add_zero] at hsum
  exact hsum

/-- Global Lebesgue integral equals the interval integral over `[a, b]` when `f = 0` a.e. outside
`[a, b]`. -/
theorem integral_eq_intervalIntegral_of_ae_zero_outside {f : ℝ → ℝ} {a b : ℝ}
    (hf_int : Integrable f volume) (h_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → f y = 0) :
    ∫ y, f y = ∫ y in a..b, f y := by
  rw [← cdfDensity_sub_cdfDensity hf_int a b,
    cdfDensity_eq_integral_of_ae_zero_Icc hf_int h_supp le_rfl,
    cdfDensity_eq_zero_of_ae_zero_Icc h_supp le_rfl, sub_zero]

/-- Integrability of `F_f - F_g` for equal-mass integrable functions essentially supported in
`[a, b]`. -/
theorem integrable_cdfDensity_sub {f g : ℝ → ℝ} {a b : ℝ} (hf_int : Integrable f volume)
    (hg_int : Integrable g volume) (hf_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → f y = 0)
    (hg_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → g y = 0) (hmass : ∫ y, f y = ∫ y, g y) :
    Integrable (fun x ↦ cdfDensity f x - cdfDensity g x) volume := by
  have hcont : Continuous (fun x ↦ cdfDensity f x - cdfDensity g x) :=
    (continuous_cdfDensity hf_int).sub (continuous_cdfDensity hg_int)
  rcases le_or_gt a b with hab | hba
  · refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) ?_)
    intro x hx
    by_contra hnot
    apply hx
    dsimp only
    rcases not_and_or.mp hnot with hlt | hgt
    · have hle : x ≤ a := (not_le.mp hlt).le
      rw [cdfDensity_eq_zero_of_ae_zero_Icc hf_supp hle,
        cdfDensity_eq_zero_of_ae_zero_Icc hg_supp hle, sub_self]
    · have hge : b ≤ x := (not_le.mp hgt).le
      rw [cdfDensity_eq_integral_of_ae_zero_Icc hf_int hf_supp hge,
        cdfDensity_eq_integral_of_ae_zero_Icc hg_int hg_supp hge, hmass, sub_self]
  · have hfa : ∀ᵐ y ∂volume, f y = 0 := hf_supp.mono fun y hy ↦ hy fun hmem ↦
      hba.not_ge (hmem.1.trans hmem.2)
    have hga : ∀ᵐ y ∂volume, g y = 0 := hg_supp.mono fun y hy ↦ hy fun hmem ↦
      hba.not_ge (hmem.1.trans hmem.2)
    have hzero : (fun x ↦ cdfDensity f x - cdfDensity g x) = 0 := by
      ext x
      have hf0 : cdfDensity f x = 0 :=
        setIntegral_eq_zero_of_ae_eq_zero (hfa.mono fun _ hy _ ↦ hy)
      have hg0 : cdfDensity g x = 0 :=
        setIntegral_eq_zero_of_ae_eq_zero (hga.mono fun _ hy _ ↦ hy)
      simp [hf0, hg0]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- Rescaled $1$-Wasserstein distance `W_{L,1}(f, g) = ∫ x, |F_f(x) - F_g(x)| dx` between two
densities on `ℝ`. -/
@[expose]
def wassersteinL1Dist (f g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, |cdfDensity f x - cdfDensity g x|

/-- Definitional formula for `wassersteinL1Dist`. -/
theorem wassersteinL1Dist_def (f g : ℝ → ℝ) :
    wassersteinL1Dist f g = ∫ x : ℝ, |cdfDensity f x - cdfDensity g x| := rfl

@[simp]
theorem wassersteinL1Dist_self (f : ℝ → ℝ) : wassersteinL1Dist f f = 0 := by
  simp [wassersteinL1Dist_def]

/-- Nonnegativity of `wassersteinL1Dist`. -/
theorem wassersteinL1Dist_nonneg (f g : ℝ → ℝ) : 0 ≤ wassersteinL1Dist f g :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Symmetry of `wassersteinL1Dist`. -/
theorem wassersteinL1Dist_comm (f g : ℝ → ℝ) :
    wassersteinL1Dist f g = wassersteinL1Dist g f := by
  simp only [wassersteinL1Dist_def, abs_sub_comm]

/-- Triangle inequality for `wassersteinL1Dist`. -/
theorem wassersteinL1Dist_triangle {f g h : ℝ → ℝ}
    (hfg : Integrable (fun x ↦ cdfDensity f x - cdfDensity g x) volume)
    (hgh : Integrable (fun x ↦ cdfDensity g x - cdfDensity h x) volume) :
    wassersteinL1Dist f h ≤ wassersteinL1Dist f g + wassersteinL1Dist g h := by
  have hfun : (fun x ↦ cdfDensity f x - cdfDensity h x) =
      (fun x ↦ cdfDensity f x - cdfDensity g x) + (fun x ↦ cdfDensity g x - cdfDensity h x) := by
    ext x
    simp only [Pi.add_apply, sub_add_sub_cancel]
  have hfh : Integrable (fun x ↦ cdfDensity f x - cdfDensity h x) volume := by
    rw [hfun]
    exact hfg.add hgh
  rw [wassersteinL1Dist_def, wassersteinL1Dist_def, wassersteinL1Dist_def,
    ← integral_add hfg.abs hgh.abs]
  exact integral_mono hfh.abs (hfg.abs.add hgh.abs) fun x ↦ abs_sub_le _ _ _

/-- Control of `wassersteinL1Dist f g` by `(b - a) * ‖f - g‖_{L^1}` on `[a, b]`. -/
theorem wassersteinL1Dist_le_sub_mul_integral_abs_sub {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → f y = 0)
    (hg_supp : ∀ᵐ y ∂volume, y ∉ Set.Icc a b → g y = 0)
    (hmass : ∫ y, f y = ∫ y, g y) :
    wassersteinL1Dist f g ≤ (b - a) * ∫ y, |f y - g y| := by
  have hfg_int : Integrable (fun x ↦ cdfDensity f x - cdfDensity g x) volume :=
    integrable_cdfDensity_sub hf_int hg_int hf_supp hg_supp hmass
  have hzero : ∀ x ∉ Set.Ioc a b, |cdfDensity f x - cdfDensity g x| = 0 := fun x hx ↦ by
    rcases not_and_or.mp hx with hle | hgt
    · have hxa : x ≤ a := not_lt.mp hle
      rw [cdfDensity_eq_zero_of_ae_zero_Icc hf_supp hxa,
        cdfDensity_eq_zero_of_ae_zero_Icc hg_supp hxa, sub_self, abs_zero]
    · have hbx : b ≤ x := (not_le.mp hgt).le
      rw [cdfDensity_eq_integral_of_ae_zero_Icc hf_int hf_supp hbx,
        cdfDensity_eq_integral_of_ae_zero_Icc hg_int hg_supp hbx, hmass, sub_self, abs_zero]
  have hpt : ∀ x ∈ Set.Ioc a b, |cdfDensity f x - cdfDensity g x| ≤ ∫ y, |f y - g y| := by
    intro x _
    calc |cdfDensity f x - cdfDensity g x|
        = |∫ y in Set.Iic x, (f y - g y)| := by
          rw [cdfDensity_def, cdfDensity_def,
            ← integral_sub hf_int.integrableOn hg_int.integrableOn]
      _ ≤ ∫ y in Set.Iic x, |f y - g y| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - g y)
      _ ≤ ∫ y, |f y - g y| :=
          setIntegral_le_integral (hf_int.sub hg_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hind : (fun x ↦ |cdfDensity f x - cdfDensity g x|) =
      (Set.Ioc a b).indicator fun x ↦ |cdfDensity f x - cdfDensity g x| := by
    ext x
    by_cases hx : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  rw [wassersteinL1Dist_def, hind, integral_indicator measurableSet_Ioc]
  calc ∫ x in Set.Ioc a b, |cdfDensity f x - cdfDensity g x|
      ≤ ∫ _ in Set.Ioc a b, ∫ y, |f y - g y| :=
        setIntegral_mono_on hfg_int.abs.integrableOn
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    _ = (b - a) * ∫ y, |f y - g y| := by
        rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

end WassersteinL1

/-! ### 2. Bridge to `TauCeti.wassersteinEDist 1` -/

section WassersteinBridge

private lemma isProbabilityMeasure_inv_smul_withDensity {f : ℝ → ℝ} {L : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_mass : ∫ x, f x = L)
    (hL : 0 < L) :
    IsProbabilityMeasure
      ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_mass]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top

private lemma cdf_inv_smul_withDensity {f : ℝ → ℝ} {L : ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (hf_mass : ∫ x, f x = L) (hL : 0 < L) (x : ℝ) :
    cdf ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) x =
      L⁻¹ * cdfDensity f x := by
  have hp : IsProbabilityMeasure
      ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) :=
    isProbabilityMeasure_inv_smul_withDensity hf_nn hf_int hf_mass hL
  rw [cdf_eq_real, measureReal_def, smul_apply, smul_eq_mul,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
    ← cdfDensity_def, ← ENNReal.ofReal_inv_of_pos hL,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hL.le) (cdfDensity_nonneg hf_nn x))]

/-- Extended Lebesgue integral of `|F_f - F_g|` equals `ENNReal.ofReal L` times
`TauCeti.wassersteinEDist 1` on normalized probability densities. -/
theorem lintegral_enorm_cdfDensity_sub_eq_mul_wassersteinEDist_one {f g : ℝ → ℝ} {L : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hf_mass : ∫ x, f x = L) (hg_mass : ∫ x, g x = L) (hL : 0 < L) :
    ∫⁻ x : ℝ, ‖cdfDensity f x - cdfDensity g x‖ₑ =
      ENNReal.ofReal L *
        TauCeti.wassersteinEDist 1
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  let μ := (ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let ν := (ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_inv_smul_withDensity hf_nn hf_int hf_mass hL
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_inv_smul_withDensity hg_nn hg_int hg_mass hL
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν, ← lintegral_const_mul _]
  · refine lintegral_congr fun x ↦ ?_
    rw [cdf_inv_smul_withDensity hf_nn hf_int hf_mass hL x,
      cdf_inv_smul_withDensity hg_nn hg_int hg_mass hL x,
      ← mul_sub, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_mul, abs_of_pos (inv_pos.mpr hL),
      ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), ENNReal.ofReal_inv_of_pos hL,
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top,
      one_mul]
  · exact ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).eNorm

/-- Identification of `wassersteinL1Dist f g` with `L` times `TauCeti.wassersteinEDist 1` of the
normalized probability measures `L⁻¹ f dx` and `L⁻¹ g dx`. -/
theorem wassersteinL1Dist_eq_mul_wassersteinEDist_one {f g : ℝ → ℝ} {L : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hfg_int : Integrable (fun x ↦ cdfDensity f x - cdfDensity g x) volume)
    (hf_mass : ∫ x, f x = L) (hg_mass : ∫ x, g x = L) (hL : 0 < L) :
    ENNReal.ofReal (wassersteinL1Dist f g) =
      ENNReal.ofReal L *
        TauCeti.wassersteinEDist 1
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  rw [wassersteinL1Dist_def,
    ofReal_integral_eq_lintegral_ofReal hfg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
  simpa only [Real.eNorm_eq_ofReal_abs] using
    lintegral_enorm_cdfDensity_sub_eq_mul_wassersteinEDist_one hf_nn hg_nn hf_int hg_int
      hf_mass hg_mass hL

/-- Real-valued identification of `wassersteinL1Dist f g` with `L * (wassersteinEDist 1).toReal`.
-/
theorem wassersteinL1Dist_eq_mul_toReal_wassersteinEDist_one {f g : ℝ → ℝ} {L : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hfg_int : Integrable (fun x ↦ cdfDensity f x - cdfDensity g x) volume)
    (hf_mass : ∫ x, f x = L) (hg_mass : ∫ x, g x = L) (hL : 0 < L) :
    wassersteinL1Dist f g =
      L *
        (TauCeti.wassersteinEDist 1
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))).toReal := by
  have heq := wassersteinL1Dist_eq_mul_wassersteinEDist_one hf_nn hg_nn hf_int hg_int hfg_int
    hf_mass hg_mass hL
  have hW_ne_top :
      TauCeti.wassersteinEDist 1
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL).ne'] at heq
    exact ENNReal.ofReal_ne_top heq
  have htoReal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (wassersteinL1Dist_nonneg f g), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hL.le] at htoReal
  exact htoReal

end WassersteinBridge

/-! ### 3. Initial Eulerian $1$-Wasserstein Error Bound -/

section InitializationBound

private lemma sum_sub_succ_castSucc {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (x i.succ - x i.castSucc) = x ⟨n, Nat.lt_succ_self n⟩ - x 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j ↦ x j.castSucc)
    have hcast : ∑ i : Fin m, (x i.castSucc.succ - x i.castSucc.castSucc) =
        ∑ i : Fin m, (x i.succ.castSucc - x i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.castSucc_succ]
    rw [hcast, hih]
    change (x ⟨m, by omega⟩ - x 0) + (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩) =
      x ⟨m + 1, by omega⟩ - x 0
    ring

private lemma sum_ite_lt_succ {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if j.val < i.succ.val then w j else 0) =
      (∑ j : Fin n, if j.val < i.castSucc.val then w j else 0) + w i := by
  have hsplit : ∀ j : Fin n,
      (if j.val < i.succ.val then w j else 0) =
        (if j.val < i.castSucc.val then w j else 0) + (if j = i then w j else 0) := by
    intro j
    change (if j.val < i.val + 1 then w j else 0) =
      (if j.val < i.val then w j else 0) + (if j = i then w j else 0)
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · have hne : j ≠ i := fun h ↦ hlt.ne (congrArg Fin.val h)
      rw [ite_eq_left (Nat.lt_succ_of_lt hlt), ite_eq_left hlt, ite_eq_right hne, add_zero]
    · have hji : j = i := Fin.ext heq
      subst hji
      rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (lt_irrefl _), ite_eq_left rfl, zero_add]
    · have hne : j ≠ i := fun h ↦ hgt.ne' (congrArg Fin.val h)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]

/-- Cell mass integral of `ftlEulerianDensity w x₀` on `[x₀ i, x₀ (i + 1)]`. -/
theorem intervalIntegral_ftlEulerianDensity_cell {n : ℕ} (w : Fin n → ℝ)
    {x₀ : Fin (n + 1) → ℝ} (hx₀ : StrictMono x₀) (i : Fin n) :
    ∫ z in x₀ i.castSucc..x₀ i.succ, ftlEulerianDensity w x₀ z = w i := by
  have hle : x₀ i.castSucc ≤ x₀ i.succ := (hx₀ i.castSucc_lt_succ).le
  have hgap : 0 < x₀ i.succ - x₀ i.castSucc := sub_pos.mpr (hx₀ i.castSucc_lt_succ)
  rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc]
  have hcongr : ∫ z in Set.Ico (x₀ i.castSucc) (x₀ i.succ), ftlEulerianDensity w x₀ z =
      ∫ _ in Set.Ico (x₀ i.castSucc) (x₀ i.succ), ftlDiscreteDensity w x₀ i :=
    setIntegral_congr_fun measurableSet_Ico fun z hz ↦
      ftlEulerianDensity_eq_of_mem_Ico hx₀.monotone hz
  rw [hcongr, setIntegral_const, Real.volume_real_Ico, max_eq_left hgap.le, smul_eq_mul,
    ftlDiscreteDensity_apply]
  exact mul_div_cancel₀ _ hgap.ne'

private lemma cdfDensity_eq_sum_prefix {n : ℕ} {h : ℝ → ℝ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} (hh_int : Integrable h volume)
    (hh_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩) → h z = 0)
    (hh_mass : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, h z = w i)
    (k : Fin (n + 1)) :
    cdfDensity h (x₀ k) = ∑ j : Fin n, if j.val < k.val then w j else 0 := by
  induction k using Fin.induction with
  | zero =>
    simp [cdfDensity_eq_zero_of_ae_zero_Icc hh_supp le_rfl]
  | succ i ih =>
    have hstep : cdfDensity h (x₀ i.succ) - cdfDensity h (x₀ i.castSucc) = w i := by
      rw [cdfDensity_sub_cdfDensity hh_int, hh_mass i]
    rw [sum_ite_lt_succ w i, ← ih]
    linarith

private lemma ioc_eq_biUnion_cells {n : ℕ} {x₀ : Fin (n + 1) → ℝ} (hx₀ : Monotone x₀) :
    Set.Ioc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩) =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), Set.Ioc (x₀ i.castSucc) (x₀ i.succ) := by
  ext z
  simp only [Set.mem_Ioc, Finset.mem_univ, Set.mem_iUnion, exists_true_left]
  constructor
  · intro ⟨hz0, hzn⟩
    by_contra! hex
    have hlt : ∀ k : Fin (n + 1), x₀ k < z := by
      intro k
      induction k using Fin.induction with
      | zero => exact hz0
      | succ i ih =>
        by_contra! hle
        exact hle.not_gt (hex i ih)
    exact (hlt ⟨n, Nat.lt_succ_self n⟩).not_ge hzn
  · rintro ⟨i, hzi1, hzi2⟩
    exact ⟨(hx₀ (Fin.zero_le i.castSucc)).trans_lt hzi1,
      hzi2.trans (hx₀ (Nat.le_of_lt_succ i.succ.isLt))⟩

private lemma pairwiseDisjoint_cells {n : ℕ} {x₀ : Fin (n + 1) → ℝ} (hx₀ : Monotone x₀) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i : Fin n ↦ Set.Ioc (x₀ i.castSucc) (x₀ i.succ)) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_iff]
  intro z ⟨hzi, hzj⟩
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    linarith [hzi.2, hzj.1, hx₀ hle]
  · exact hij heq
  · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    linarith [hzj.2, hzi.1, hx₀ hle]

/-- Cell-weighted rescaled `1`-Wasserstein initialization bound under a.e. support. -/
theorem wassersteinL1Dist_ftlEulerianDensity_init_le_sum_ae {n : ℕ} {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {ρ₀ : ℝ → ℝ} (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩) → ρ₀ z = 0)
    (hρ_mass : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, ρ₀ z = w i) :
    wassersteinL1Dist (ftlEulerianDensity w x₀) ρ₀ ≤
      ∑ i : Fin n, w i * (x₀ i.succ - x₀ i.castSucc) := by
  let f : ℝ → ℝ := ftlEulerianDensity w x₀
  let A : ℝ := x₀ 0
  let B : ℝ := x₀ ⟨n, Nat.lt_succ_self n⟩
  have hf_nn : ∀ z, 0 ≤ f z := ftlEulerianDensity_nonneg (fun i ↦ (hw i).le) hx₀.monotone
  have hf_int : Integrable f volume := integrable_ftlEulerianDensity w x₀
  have hf_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc A B → f z = 0 :=
    ae_of_all _ fun z hz ↦ ftlEulerianDensity_eq_zero_of_notMem_Ico hx₀.monotone fun hmem ↦
      hz ⟨hmem.1, hmem.2.le⟩
  have hf_cell : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, f z = w i :=
    fun i ↦ intervalIntegral_ftlEulerianDensity_cell w hx₀ i
  have hf_mass_eq : ∫ z, f z = ∑ i : Fin n, w i := integral_ftlEulerianDensity_eq_sum hx₀
  have hρ_mass_eq : ∫ z, ρ₀ z = ∑ i : Fin n, w i := by
    have hf_sub : cdfDensity f B - cdfDensity f A = ∫ z, f z := by
      rw [cdfDensity_eq_integral_of_ae_zero_Icc hf_int hf_supp le_rfl,
        cdfDensity_eq_zero_of_ae_zero_Icc hf_supp le_rfl, sub_zero]
    have hρ_sub : cdfDensity ρ₀ B - cdfDensity ρ₀ A = ∫ z, ρ₀ z := by
      rw [cdfDensity_eq_integral_of_ae_zero_Icc hρ_int hρ_supp le_rfl,
        cdfDensity_eq_zero_of_ae_zero_Icc hρ_supp le_rfl, sub_zero]
    have hcdf_eq : cdfDensity ρ₀ B - cdfDensity ρ₀ A = cdfDensity f B - cdfDensity f A := by
      rw [cdfDensity_eq_sum_prefix hρ_int hρ_supp hρ_mass ⟨n, Nat.lt_succ_self n⟩,
        cdfDensity_eq_sum_prefix hρ_int hρ_supp hρ_mass 0,
        cdfDensity_eq_sum_prefix hf_int hf_supp hf_cell ⟨n, Nat.lt_succ_self n⟩,
        cdfDensity_eq_sum_prefix hf_int hf_supp hf_cell 0]
    linarith [hf_mass_eq, hf_sub, hρ_sub, hcdf_eq]
  have hfg_int : Integrable (fun x ↦ cdfDensity f x - cdfDensity ρ₀ x) volume :=
    integrable_cdfDensity_sub hf_int hρ_int hf_supp hρ_supp (hf_mass_eq.trans hρ_mass_eq.symm)
  have hzero : ∀ x ∉ Set.Ioc A B, |cdfDensity f x - cdfDensity ρ₀ x| = 0 := fun x hx ↦ by
    rcases not_and_or.mp hx with hle | hgt
    · have hxa : x ≤ A := not_lt.mp hle
      rw [cdfDensity_eq_zero_of_ae_zero_Icc hf_supp hxa,
        cdfDensity_eq_zero_of_ae_zero_Icc hρ_supp hxa, sub_self, abs_zero]
    · have hbx : B ≤ x := (not_le.mp hgt).le
      rw [cdfDensity_eq_integral_of_ae_zero_Icc hf_int hf_supp hbx,
        cdfDensity_eq_integral_of_ae_zero_Icc hρ_int hρ_supp hbx,
        hf_mass_eq, hρ_mass_eq, sub_self, abs_zero]
  have hind : (fun x ↦ |cdfDensity f x - cdfDensity ρ₀ x|) =
      (Set.Ioc A B).indicator fun x ↦ |cdfDensity f x - cdfDensity ρ₀ x| := by
    ext x
    by_cases hx : x ∈ Set.Ioc A B
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  have hbiUnion : ∫ x in Set.Ioc A B, |cdfDensity f x - cdfDensity ρ₀ x| =
      ∑ i : Fin n, ∫ x in Set.Ioc (x₀ i.castSucc) (x₀ i.succ),
        |cdfDensity f x - cdfDensity ρ₀ x| := by
    rw [ioc_eq_biUnion_cells hx₀.monotone]
    exact integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_Ioc)
      (pairwiseDisjoint_cells hx₀.monotone) fun i _ ↦ hfg_int.abs.integrableOn
  rw [wassersteinL1Dist_def, hind, integral_indicator measurableSet_Ioc, hbiUnion]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hf_left : cdfDensity f (x₀ i.castSucc) = cdfDensity ρ₀ (x₀ i.castSucc) := by
    rw [cdfDensity_eq_sum_prefix hf_int hf_supp hf_cell i.castSucc,
      cdfDensity_eq_sum_prefix hρ_int hρ_supp hρ_mass i.castSucc]
  have hf_step : cdfDensity f (x₀ i.succ) = cdfDensity f (x₀ i.castSucc) + w i := by
    have := cdfDensity_sub_cdfDensity hf_int (x₀ i.castSucc) (x₀ i.succ)
    rw [hf_cell i] at this
    linarith
  have hρ_step : cdfDensity ρ₀ (x₀ i.succ) = cdfDensity f (x₀ i.castSucc) + w i := by
    have := cdfDensity_sub_cdfDensity hρ_int (x₀ i.castSucc) (x₀ i.succ)
    rw [hρ_mass i, ← hf_left] at this
    linarith
  have hpt : ∀ x ∈ Set.Ioc (x₀ i.castSucc) (x₀ i.succ),
      |cdfDensity f x - cdfDensity ρ₀ x| ≤ w i := by
    intro x ⟨hx1, hx2⟩
    have hf1 : cdfDensity f (x₀ i.castSucc) ≤ cdfDensity f x :=
      cdfDensity_mono hf_nn hf_int hx1.le
    have hf2 : cdfDensity f x ≤ cdfDensity f (x₀ i.succ) :=
      cdfDensity_mono hf_nn hf_int hx2
    have hρ1 : cdfDensity ρ₀ (x₀ i.castSucc) ≤ cdfDensity ρ₀ x :=
      cdfDensity_mono hρ_nn hρ_int hx1.le
    have hρ2 : cdfDensity ρ₀ x ≤ cdfDensity ρ₀ (x₀ i.succ) :=
      cdfDensity_mono hρ_nn hρ_int hx2
    rw [abs_le]
    constructor <;> linarith [hf_left, hf_step, hρ_step]
  have hgap : 0 ≤ x₀ i.succ - x₀ i.castSucc := sub_nonneg.mpr (hx₀ i.castSucc_lt_succ).le
  calc ∫ x in Set.Ioc (x₀ i.castSucc) (x₀ i.succ), |cdfDensity f x - cdfDensity ρ₀ x|
      ≤ ∫ _ in Set.Ioc (x₀ i.castSucc) (x₀ i.succ), w i :=
        setIntegral_mono_on hfg_int.abs.integrableOn
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    _ = w i * (x₀ i.succ - x₀ i.castSucc) := by
        rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left hgap, smul_eq_mul, mul_comm]

/-- Uniform `O(max_i w_i)` rescaled `1`-Wasserstein initialization bound under a.e. support. -/
theorem wassersteinL1Dist_ftlEulerianDensity_init_le_ae {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {ρ₀ : ℝ → ℝ} (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩) → ρ₀ z = 0)
    (hρ_mass : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, ρ₀ z = w i) :
    wassersteinL1Dist (ftlEulerianDensity w x₀) ρ₀ ≤
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w) *
        (x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0) := by
  let W := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w
  have hsum : ∑ i : Fin n, w i * (x₀ i.succ - x₀ i.castSucc) ≤
      W * (x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0) := by
    calc ∑ i : Fin n, w i * (x₀ i.succ - x₀ i.castSucc)
        ≤ ∑ i : Fin n, W * (x₀ i.succ - x₀ i.castSucc) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i))
            (sub_nonneg.mpr (hx₀ i.castSucc_lt_succ).le)
      _ = W * ∑ i : Fin n, (x₀ i.succ - x₀ i.castSucc) := (Finset.mul_sum _ _ _).symm
      _ = W * (x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0) := by rw [sum_sub_succ_castSucc]
  exact (wassersteinL1Dist_ftlEulerianDensity_init_le_sum_ae hw hx₀ hρ_nn hρ_int hρ_supp
    hρ_mass).trans hsum

/-- Uniform `O(max_i w_i)` rescaled `1`-Wasserstein initialization bound for Eulerian discrete
densities. -/
theorem wassersteinL1Dist_ftlEulerianDensity_init_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    {x₀ : Fin (n + 1) → ℝ} {ρ₀ : ℝ → ℝ} (hw : ∀ i, 0 < w i) (hx₀ : StrictMono x₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc (x₀ 0) (x₀ ⟨n, Nat.lt_succ_self n⟩), ρ₀ z = 0)
    (hρ_mass : ∀ i : Fin n, ∫ z in x₀ i.castSucc..x₀ i.succ, ρ₀ z = w i) :
    wassersteinL1Dist (ftlEulerianDensity w x₀) ρ₀ ≤
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w) *
        (x₀ ⟨n, Nat.lt_succ_self n⟩ - x₀ 0) :=
  wassersteinL1Dist_ftlEulerianDensity_init_le_ae hn hw hx₀ hρ_nn hρ_int (ae_of_all _ hρ_supp)
    hρ_mass

/-- Convergence of initial Eulerian densities to `ρ₀` in `wassersteinL1Dist` under a.e. support.
-/
theorem tendsto_wassersteinL1Dist_ftlEulerianDensity_init_ae {ρ₀ : ℝ → ℝ} {n : ℕ → ℕ}
    {w : ∀ k, Fin (n k) → ℝ} {x₀ : ∀ k, Fin (n k + 1) → ℝ} {D : ℝ}
    (hn : ∀ k, 0 < n k) (hw : ∀ k i, 0 < w k i) (hx₀ : ∀ k, StrictMono (x₀ k))
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ k, ∀ᵐ z ∂volume,
      z ∉ Set.Icc (x₀ k 0) (x₀ k ⟨n k, Nat.lt_succ_self (n k)⟩) → ρ₀ z = 0)
    (hρ_mass : ∀ k (i : Fin (n k)), ∫ z in x₀ k i.castSucc..x₀ k i.succ, ρ₀ z = w k i)
    (hD : ∀ k, x₀ k ⟨n k, Nat.lt_succ_self (n k)⟩ - x₀ k 0 ≤ D)
    (hw_tendsto :
      Tendsto (fun k ↦ Finset.univ.sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ (w k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ wassersteinL1Dist (ftlEulerianDensity (w k) (x₀ k)) ρ₀) atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun k ↦ (Finset.univ.sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ (w k)) * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using hw_tendsto.mul_const D
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k ↦ wassersteinL1Dist_nonneg _ _) fun k ↦ ?_
  have hW_pos : 0 < Finset.univ.sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ (w k) :=
    (hw k ⟨0, hn k⟩).trans_le (Finset.le_sup' (w k) (Finset.mem_univ ⟨0, hn k⟩))
  exact (wassersteinL1Dist_ftlEulerianDensity_init_le_ae (hn k) (hw k) (hx₀ k) hρ_nn hρ_int
    (hρ_supp k) (hρ_mass k)).trans (mul_le_mul_of_nonneg_left (hD k) hW_pos.le)

/-- Convergence of initial Eulerian discrete densities to `ρ₀` in `wassersteinL1Dist` whenever
`max_i w_i → 0`. -/
theorem tendsto_wassersteinL1Dist_ftlEulerianDensity_init {ρ₀ : ℝ → ℝ} {n : ℕ → ℕ}
    {w : ∀ k, Fin (n k) → ℝ} {x₀ : ∀ k, Fin (n k + 1) → ℝ} {D : ℝ}
    (hn : ∀ k, 0 < n k) (hw : ∀ k i, 0 < w k i) (hx₀ : ∀ k, StrictMono (x₀ k))
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ k, ∀ z ∉ Set.Icc (x₀ k 0) (x₀ k ⟨n k, Nat.lt_succ_self (n k)⟩), ρ₀ z = 0)
    (hρ_mass : ∀ k (i : Fin (n k)), ∫ z in x₀ k i.castSucc..x₀ k i.succ, ρ₀ z = w k i)
    (hD : ∀ k, x₀ k ⟨n k, Nat.lt_succ_self (n k)⟩ - x₀ k 0 ≤ D)
    (hw_tendsto :
      Tendsto (fun k ↦ Finset.univ.sup' ⟨⟨0, hn k⟩, Finset.mem_univ _⟩ (w k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ wassersteinL1Dist (ftlEulerianDensity (w k) (x₀ k)) ρ₀) atTop (𝓝 0) :=
  tendsto_wassersteinL1Dist_ftlEulerianDensity_init_ae hn hw hx₀ hρ_nn hρ_int
    (fun k ↦ ae_of_all _ (hρ_supp k)) hρ_mass hD hw_tendsto

end InitializationBound

/-! ### 4. Strict Quantile Atomization -/

section StrictAtomization

/-- Recursive strict quantile atomization points `x₀ < x₁ < ... < x_n` of a density `ρ₀` on
`[a, b]` with prescribed cell masses `w₀, ..., w_{n-1}`: `x₀ = a` and
`x_{i+1} = sSup {x ∈ [x_i, b] | ∫ y in x_i..x, ρ₀ y < w_i}`. -/
@[expose]
def strictAtomizationPts {n : ℕ} (ρ₀ : ℝ → ℝ) (a b : ℝ) (w : Fin n → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  Nat.rec a (fun m prev ↦
    if hm : m < n then
      sSup {x ∈ Set.Icc prev b | ∫ y in prev..x, ρ₀ y < w ⟨m, hm⟩}
    else b) k.val

/-- Definitional formula for `strictAtomizationPts`. -/
theorem strictAtomizationPts_def {n : ℕ} (ρ₀ : ℝ → ℝ) (a b : ℝ) (w : Fin n → ℝ)
    (k : Fin (n + 1)) :
    strictAtomizationPts ρ₀ a b w k =
      Nat.rec a (fun m prev ↦
        if hm : m < n then
          sSup {x ∈ Set.Icc prev b | ∫ y in prev..x, ρ₀ y < w ⟨m, hm⟩}
        else b) k.val := rfl

@[simp]
theorem strictAtomizationPts_zero {n : ℕ} (ρ₀ : ℝ → ℝ) (a b : ℝ) (w : Fin n → ℝ) :
    strictAtomizationPts ρ₀ a b w 0 = a := rfl

/-- Successor recurrence formula for `strictAtomizationPts`. -/
theorem strictAtomizationPts_succ {n : ℕ} (ρ₀ : ℝ → ℝ) (a b : ℝ) (w : Fin n → ℝ)
    (i : Fin n) :
    strictAtomizationPts ρ₀ a b w i.succ =
      sSup {x ∈ Set.Icc (strictAtomizationPts ρ₀ a b w i.castSucc) b |
        ∫ y in strictAtomizationPts ρ₀ a b w i.castSucc..x, ρ₀ y < w i} := by
  simp only [strictAtomizationPts_def, Fin.val_succ, Fin.val_castSucc, dite_eq_left i.isLt,
    Fin.eta]

/-- Every strict quantile atomization point remains in `[a, b]`. -/
theorem strictAtomizationPts_mem_Icc {n : ℕ} {ρ₀ : ℝ → ℝ} {a b : ℝ} {w : Fin n → ℝ}
    (hab : a ≤ b) (hw : ∀ i, 0 < w i) (k : Fin (n + 1)) :
    strictAtomizationPts ρ₀ a b w k ∈ Set.Icc a b := by
  induction k using Fin.induction with
  | zero =>
    rw [strictAtomizationPts_zero]
    exact ⟨le_rfl, hab⟩
  | succ i ih =>
    let prev := strictAtomizationPts ρ₀ a b w i.castSucc
    let S : Set ℝ := {x ∈ Set.Icc prev b | ∫ y in prev..x, ρ₀ y < w i}
    have hmem : prev ∈ S := ⟨⟨le_rfl, ih.2⟩, by simpa using hw i⟩
    have hne : S.Nonempty := ⟨prev, hmem⟩
    have hbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
    rw [strictAtomizationPts_succ]
    exact ⟨ih.1.trans (le_csSup hbdd hmem), csSup_le hne fun _ hx ↦ hx.1.2⟩

/-- Upper bound `x_n ≤ b` for the final strict quantile atomization point. -/
theorem strictAtomizationPts_last_le {n : ℕ} {ρ₀ : ℝ → ℝ} {a b : ℝ} {w : Fin n → ℝ}
    (hab : a ≤ b) (hw : ∀ i, 0 < w i) :
    strictAtomizationPts ρ₀ a b w ⟨n, Nat.lt_succ_self n⟩ ≤ b :=
  (strictAtomizationPts_mem_Icc hab hw ⟨n, Nat.lt_succ_self n⟩).2

private lemma sum_ite_le_of_prefix {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, w j) - (∑ j : Fin n, if j.val < i.val then w j else 0) =
      ∑ j : Fin n, if i.val ≤ j.val then w j else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < i.val
  · have hj' : ¬ i.val ≤ j.val := not_le.mpr hj
    rw [ite_eq_left hj, ite_eq_right hj', sub_self]
  · have hj' : i.val ≤ j.val := not_lt.mp hj
    rw [ite_eq_right hj, ite_eq_left hj', sub_zero]

private lemma strictAtomization_step {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {w : Fin n → ℝ}
    (hab : a ≤ b) (hρ_int : Integrable ρ₀ volume) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L) :
    (∀ k : Fin (n + 1), ∫ z in a..strictAtomizationPts ρ₀ a b w k, ρ₀ z =
      ∑ j : Fin n, if j.val < k.val then w j else 0) ∧
    (∀ i : Fin n,
      strictAtomizationPts ρ₀ a b w i.castSucc < strictAtomizationPts ρ₀ a b w i.succ ∧
        ∫ z in strictAtomizationPts ρ₀ a b w i.castSucc..strictAtomizationPts ρ₀ a b w i.succ,
          ρ₀ z = w i) := by
  have hprefix : ∀ k : Fin (n + 1),
      ∫ z in a..strictAtomizationPts ρ₀ a b w k, ρ₀ z =
        ∑ j : Fin n, if j.val < k.val then w j else 0 := by
    intro k
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      let prev := strictAtomizationPts ρ₀ a b w i.castSucc
      let next := strictAtomizationPts ρ₀ a b w i.succ
      have hprev_mem : prev ∈ Set.Icc a b := strictAtomizationPts_mem_Icc hab hw i.castSucc
      have hrem : ∫ z in prev..b, ρ₀ z = ∑ j : Fin n, if i.val ≤ j.val then w j else 0 := by
        rw [← intervalIntegral.integral_interval_sub_left hρ_int.intervalIntegrable
          hρ_int.intervalIntegrable, hρ_mass, ih, ← hw_sum]
        exact sum_ite_le_of_prefix w i
      have hwi_le_rem : w i ≤ ∫ z in prev..b, ρ₀ z := by
        rw [hrem]
        have hsum_single := Finset.single_le_sum
          (f := fun j : Fin n ↦ if i.val ≤ j.val then w j else 0)
          (fun j _ ↦ by
            split_ifs
            · exact (hw j).le
            · exact le_rfl)
          (Finset.mem_univ i)
        simpa [ite_eq_left le_rfl] using hsum_single
      let G : ℝ → ℝ := fun x ↦ ∫ y in prev..x, ρ₀ y
      let S : Set ℝ := {x ∈ Set.Icc prev b | G x < w i}
      have hG_cont : Continuous G := hρ_int.continuous_primitive prev
      have hS_mem : prev ∈ S := ⟨⟨le_rfl, hprev_mem.2⟩, by simpa [G] using hw i⟩
      have hS_ne : S.Nonempty := ⟨prev, hS_mem⟩
      have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
      have hnext_eq : next = sSup S := strictAtomizationPts_succ ρ₀ a b w i
      have hnext_le_b : next ≤ b := (strictAtomizationPts_mem_Icc hab hw i.succ).2
      have hprev_le_next : prev ≤ next := by
        rw [hnext_eq]
        exact le_csSup hS_bdd hS_mem
      have hnot_gt : ¬ w i < G next := by
        intro hgt
        obtain ⟨r, _, hr⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hG_cont) next hgt
        have hub : next - r ∈ upperBounds S := by
          intro x hx
          have hx_le : x ≤ next := hnext_eq ▸ le_csSup hS_bdd hx
          by_contra! hlt
          have hdist : dist x next < r := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx_le)]
            linarith
          exact (hr hdist).not_gt hx.2
        linarith [hnext_eq ▸ csSup_le hS_ne hub]
      have hnot_lt : ¬ G next < w i := by
        intro hlt
        have hnext_ne_b : next ≠ b := by
          intro heq
          rw [heq] at hlt
          exact hlt.not_ge hwi_le_rem
        have hnext_lt_b : next < b := lt_of_le_of_ne hnext_le_b hnext_ne_b
        obtain ⟨r, _, hr⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hG_cont) next hlt
        let c : ℝ := min b (next + r / 2)
        have hc_gt : next < c := lt_min hnext_lt_b (by linarith)
        have hc_mem : c ∈ Set.Icc prev b := ⟨hprev_le_next.trans hc_gt.le, min_le_left _ _⟩
        have hc_dist : dist c next < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
          linarith [min_le_right b (next + r / 2)]
        have hc_S : c ∈ S := ⟨hc_mem, hr hc_dist⟩
        linarith [hnext_eq ▸ le_csSup hS_bdd hc_S]
      have hG_next : ∫ y in prev..next, ρ₀ y = w i :=
        le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := prev)
        hρ_int.intervalIntegrable hρ_int.intervalIntegrable, ih, hG_next, sum_ite_lt_succ w i]
  refine ⟨hprefix, fun i ↦ ?_⟩
  let prev := strictAtomizationPts ρ₀ a b w i.castSucc
  let next := strictAtomizationPts ρ₀ a b w i.succ
  have hcell : ∫ z in prev..next, ρ₀ z = w i := by
    rw [← intervalIntegral.integral_interval_sub_left hρ_int.intervalIntegrable
      hρ_int.intervalIntegrable, hprefix i.succ, hprefix i.castSucc, sum_ite_lt_succ w i]
    ring
  have hprev_mem : prev ∈ Set.Icc a b := strictAtomizationPts_mem_Icc hab hw i.castSucc
  let G : ℝ → ℝ := fun x ↦ ∫ y in prev..x, ρ₀ y
  let S : Set ℝ := {x ∈ Set.Icc prev b | G x < w i}
  have hS_mem : prev ∈ S := ⟨⟨le_rfl, hprev_mem.2⟩, by simpa [G] using hw i⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hle : prev ≤ next := by
    change prev ≤ strictAtomizationPts ρ₀ a b w i.succ
    rw [strictAtomizationPts_succ]
    exact le_csSup hS_bdd hS_mem
  have hne : prev ≠ next := by
    intro heq
    rw [heq, intervalIntegral.integral_same] at hcell
    exact (hw i).ne hcell
  exact ⟨lt_of_le_of_ne hle hne, hcell⟩

/-- Strict monotonicity of the recursive `strictAtomizationPts` partition points on `[a, b]`. -/
theorem strictMono_strictAtomizationPts {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {w : Fin n → ℝ}
    (hab : a ≤ b) (hρ_int : Integrable ρ₀ volume) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L) :
    StrictMono (strictAtomizationPts ρ₀ a b w) :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦
    ((strictAtomization_step hab hρ_int hρ_mass hw hw_sum).2 i).1

/-- Mass equipartition: `∫ y in x_i..x_{i+1}, ρ₀ y = w i` along `strictAtomizationPts`. -/
theorem integral_strictAtomizationPts_eq {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {w : Fin n → ℝ}
    (hab : a ≤ b) (hρ_int : Integrable ρ₀ volume) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L) (i : Fin n) :
    ∫ y in strictAtomizationPts ρ₀ a b w i.castSucc..strictAtomizationPts ρ₀ a b w i.succ,
      ρ₀ y = w i :=
  ((strictAtomization_step hab hρ_int hρ_mass hw hw_sum).2 i).2

/-- Unbounded `ℝ`-supremum representation of `strictAtomizationPts` when `ρ₀` vanishes outside
`[a, b]`. -/
theorem strictAtomizationPts_succ_eq_sSup {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {w : Fin n → ℝ}
    (hab : a ≤ b) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L) (i : Fin n) :
    strictAtomizationPts ρ₀ a b w i.succ =
      sSup {x : ℝ | ∫ y in strictAtomizationPts ρ₀ a b w i.castSucc..x, ρ₀ y < w i} := by
  let prev := strictAtomizationPts ρ₀ a b w i.castSucc
  let S : Set ℝ := {x ∈ Set.Icc prev b | ∫ y in prev..x, ρ₀ y < w i}
  let T : Set ℝ := {x : ℝ | ∫ y in prev..x, ρ₀ y < w i}
  have hprev_mem : prev ∈ Set.Icc a b := strictAtomizationPts_mem_Icc hab hw i.castSucc
  have hS_mem : prev ∈ S := ⟨⟨le_rfl, hprev_mem.2⟩, by simpa using hw i⟩
  have hS_ne : S.Nonempty := ⟨prev, hS_mem⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hstep := strictAtomization_step hab hρ_int hρ_mass hw hw_sum
  have hrem : ∫ z in prev..b, ρ₀ z = ∑ j : Fin n, if i.val ≤ j.val then w j else 0 := by
    rw [← intervalIntegral.integral_interval_sub_left hρ_int.intervalIntegrable
      hρ_int.intervalIntegrable, hρ_mass, hstep.1 i.castSucc, ← hw_sum]
    exact sum_ite_le_of_prefix w i
  have hwi_le_b : w i ≤ ∫ z in prev..b, ρ₀ z := by
    rw [hrem]
    have hsum_single := Finset.single_le_sum
      (f := fun j : Fin n ↦ if i.val ≤ j.val then w j else 0)
      (fun j _ ↦ by
        split_ifs
        · exact (hw j).le
        · exact le_rfl)
      (Finset.mem_univ i)
    simpa [ite_eq_left le_rfl] using hsum_single
  have hT_ub : b ∈ upperBounds T := by
    intro x hx
    by_contra! hbx
    have hbx_int : ∫ y in b..x, ρ₀ y = 0 := by
      rw [intervalIntegral.integral_of_le hbx.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hρ_supp y fun hmem ↦
        (Set.mem_Ioc.mp hy).1.not_ge hmem.2
    have hge : w i ≤ ∫ y in prev..x, ρ₀ y := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := b)
        hρ_int.intervalIntegrable hρ_int.intervalIntegrable, hbx_int, add_zero]
      exact hwi_le_b
    exact hge.not_gt hx
  have hT_bdd : BddAbove T := ⟨b, hT_ub⟩
  have hS_sub_T : S ⊆ T := fun _ hx ↦ hx.2
  rw [strictAtomizationPts_succ]
  refine le_antisymm (csSup_le_csSup hT_bdd hS_ne hS_sub_T) (csSup_le (hS_ne.mono hS_sub_T)
    fun x hx ↦ ?_)
  rcases le_or_gt x prev with hxp | hpx
  · exact hxp.trans (le_csSup hS_bdd hS_mem)
  · have hxb : x ≤ b := hT_ub hx
    exact le_csSup hS_bdd ⟨⟨hpx.le, hxb⟩, hx⟩

/-- Almost-everywhere vanishing of `ρ₀` outside `[x₀, x_n]` for `strictAtomizationPts`. -/
theorem ae_eq_zero_notMem_Icc_strictAtomizationPts {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ}
    {w : Fin n → ℝ} (hab : a ≤ b) (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L) :
    ∀ᵐ z ∂volume, z ∉ Set.Icc (strictAtomizationPts ρ₀ a b w 0)
      (strictAtomizationPts ρ₀ a b w ⟨n, Nat.lt_succ_self n⟩) → ρ₀ z = 0 := by
  let x := strictAtomizationPts ρ₀ a b w
  have hxn_le : x ⟨n, Nat.lt_succ_self n⟩ ≤ b := strictAtomizationPts_last_le hab hw
  have hprefix := (strictAtomization_step hab hρ_int hρ_mass hw hw_sum).1 ⟨n, Nat.lt_succ_self n⟩
  have haxn : ∫ z in a..x ⟨n, Nat.lt_succ_self n⟩, ρ₀ z = L := by
    rw [hprefix, ← hw_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  have htail_zero : ∫ z in Set.Ioc (x ⟨n, Nat.lt_succ_self n⟩) b, ρ₀ z = 0 := by
    rw [← intervalIntegral.integral_of_le hxn_le,
      ← intervalIntegral.integral_interval_sub_left hρ_int.intervalIntegrable
        hρ_int.intervalIntegrable, hρ_mass, haxn, sub_self]
  have hae_tail : ∀ᵐ z ∂volume, z ∈ Set.Ioc (x ⟨n, Nat.lt_succ_self n⟩) b → ρ₀ z = 0 := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    exact (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hρ_nn)
      hρ_int.integrableOn).mp htail_zero
  filter_upwards [hae_tail] with z hz hnot
  by_cases hmem : z ∈ Set.Icc a b
  · have hz_gt : x ⟨n, Nat.lt_succ_self n⟩ < z := by
      rw [strictAtomizationPts_zero] at hnot
      by_contra! hle
      exact hnot ⟨hmem.1, hle⟩
    exact hz ⟨hz_gt, hmem.2⟩
  · exact hρ_supp z hmem

/-- Preservation of an a.e. `L^∞` upper bound `ρ₀ ≤ M` by strict-atomization cell densities. -/
theorem ftlDiscreteDensity_strictAtomizationPts_le {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L M : ℝ}
    {w : Fin n → ℝ} (hab : a ≤ b) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L)
    (hM : ∀ᵐ z ∂volume, ρ₀ z ≤ M) (i : Fin n) :
    ftlDiscreteDensity w (strictAtomizationPts ρ₀ a b w) i ≤ M := by
  let x := strictAtomizationPts ρ₀ a b w
  have hx_lt : x i.castSucc < x i.succ :=
    strictMono_strictAtomizationPts hab hρ_int hρ_mass hw hw_sum i.castSucc_lt_succ
  have hgap : 0 < x i.succ - x i.castSucc := sub_pos.mpr hx_lt
  have hwi : w i = ∫ z in Set.Ioc (x i.castSucc) (x i.succ), ρ₀ z := by
    rw [← intervalIntegral.integral_of_le hx_lt.le,
      integral_strictAtomizationPts_eq hab hρ_int hρ_mass hw hw_sum i]
  have hle : ∫ z in Set.Ioc (x i.castSucc) (x i.succ), ρ₀ z ≤
      ∫ _ in Set.Ioc (x i.castSucc) (x i.succ), M :=
    setIntegral_mono_ae_restrict hρ_int.integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ae_restrict_of_ae hM)
  rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left hgap.le, smul_eq_mul] at hle
  rw [ftlDiscreteDensity_apply, div_le_iff₀ hgap]
  linarith [hwi, hle]

/-- Rescaled `1`-Wasserstein initialization bound for `strictAtomizationPts` Eulerian densities. -/
theorem wassersteinL1Dist_ftlEulerianDensity_strictAtomization_le {n : ℕ} (hn : 0 < n)
    {ρ₀ : ℝ → ℝ} {a b L : ℝ} {w : Fin n → ℝ} (hab : a ≤ b) (hρ_nn : ∀ z, 0 ≤ ρ₀ z)
    (hρ_int : Integrable ρ₀ volume) (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = L) :
    wassersteinL1Dist (ftlEulerianDensity w (strictAtomizationPts ρ₀ a b w)) ρ₀ ≤
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w) *
        (strictAtomizationPts ρ₀ a b w ⟨n, Nat.lt_succ_self n⟩ - a) := by
  have hle := wassersteinL1Dist_ftlEulerianDensity_init_le_ae hn hw
    (strictMono_strictAtomizationPts hab hρ_int hρ_mass hw hw_sum) hρ_nn hρ_int
    (ae_eq_zero_notMem_Icc_strictAtomizationPts hab hρ_nn hρ_int hρ_supp hρ_mass hw hw_sum)
    (integral_strictAtomizationPts_eq hab hρ_int hρ_mass hw hw_sum)
  simpa only [strictAtomizationPts_zero] using hle

end StrictAtomization

/-! ### 5. Concrete Active and Negative Witnesses -/

section Witnesses

private lemma piecewiseDensity_eq_indicators :
    (fun z : ℝ ↦ if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
        else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) =
      (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ)) +
        (Set.Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z
  simp only [Pi.add_apply, Set.indicator_apply]
  split_ifs with h1 h2
  · exfalso; linarith [h1.2, h2.1]
  · ring
  · ring
  · ring

private lemma piecewiseDensity_integrable :
    Integrable (fun z : ℝ ↦ if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) volume := by
  rw [piecewiseDensity_eq_indicators]
  exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).add
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)))

private lemma piecewiseDensity_nonneg (z : ℝ) :
    0 ≤ (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) := by
  split_ifs <;> norm_num

private lemma piecewiseDensity_supp (z : ℝ) (hz : z ∉ Set.Icc (0 : ℝ) 1) :
    (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) = 0 := by
  split_ifs with h1 h2
  · exfalso; exact hz ⟨h1.1, h1.2.trans (by norm_num)⟩
  · exfalso; exact hz ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h2.1.le, h2.2⟩
  · rfl

private lemma integral_piecewiseDensity_Icc_half {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    ∫ z in (0 : ℝ)..c, (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) = 2 * c := by
  rw [intervalIntegral.integral_of_le hc0]
  have hcongr : ∫ z in Set.Ioc 0 c, (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) =
      ∫ _ in Set.Ioc 0 c, (2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      rw [ite_eq_left ⟨hz.1.le, hz.2.trans hc1⟩]
  rw [hcongr, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hc0, smul_eq_mul,
    mul_comm]

private lemma integral_piecewiseDensity_Ioc_top {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1) :
    ∫ z in (1 / 2 : ℝ)..c, (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) = c - 1 / 2 := by
  rw [intervalIntegral.integral_of_le hc0]
  have hcongr : ∫ z in Set.Ioc (1 / 2) c, (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) =
      ∫ _ in Set.Ioc (1 / 2) c, (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
      have hnot : ¬ z ∈ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ hz.1.not_ge h.2
      rw [ite_eq_right hnot, ite_eq_left ⟨hz.1, hz.2.trans hc1⟩]
  rw [hcongr, setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hc0),
    smul_eq_mul, mul_one]

private lemma integral_piecewiseDensity_total :
    ∫ z in (0 : ℝ)..1, (if z ∈ Set.Icc (0 : ℝ) (1 / 2) then (2 : ℝ)
      else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0) = 3 / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    piecewiseDensity_integrable.intervalIntegrable piecewiseDensity_integrable.intervalIntegrable,
    integral_piecewiseDensity_Icc_half (by norm_num) le_rfl,
    integral_piecewiseDensity_Ioc_top (c := 1) (by norm_num) le_rfl]
  norm_num

/-- Active witness with non-uniform initial density on `[0, 1]` and non-uniform weights
`![1 / 2, 1]`: `strictAtomizationPts` evaluates to `![0, 1 / 4, 1]` and is strictly
increasing. -/
theorem strictAtomizationPts_piecewise_witness :
    let ρ₀ : ℝ → ℝ := fun z ↦
      if z ∈ Set.Icc (0 : ℝ) (1 / 2) then 2 else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0
    let w : Fin 2 → ℝ := ![1 / 2, 1]
    strictAtomizationPts ρ₀ 0 1 w = ![0, 1 / 4, 1] ∧
      StrictMono (strictAtomizationPts ρ₀ 0 1 w) := by
  intro ρ₀ w
  have h01 : ∫ z in (0 : ℝ)..1, ρ₀ z = 3 / 2 := integral_piecewiseDensity_total
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i : Fin 2, w i = 3 / 2 := by norm_num [w, Fin.sum_univ_two]
  have hmono : StrictMono (strictAtomizationPts ρ₀ 0 1 w) :=
    strictMono_strictAtomizationPts (by norm_num) piecewiseDensity_integrable h01 hw hsum
  have hx0 : strictAtomizationPts ρ₀ 0 1 w 0 = 0 := rfl
  have hx1 : strictAtomizationPts ρ₀ 0 1 w 1 = 1 / 4 := by
    have h1 := integral_strictAtomizationPts_eq (a := 0) (b := 1) (by norm_num)
      piecewiseDensity_integrable h01 hw hsum 0
    have hmem := strictAtomizationPts_mem_Icc (n := 2) (ρ₀ := ρ₀) (a := 0) (b := 1)
      (by norm_num) hw 1
    change ∫ y in (0 : ℝ)..strictAtomizationPts ρ₀ 0 1 w 1, ρ₀ y = 1 / 2 at h1
    rcases le_or_gt (strictAtomizationPts ρ₀ 0 1 w 1) (1 / 2) with hle | hgt
    · rw [integral_piecewiseDensity_Icc_half hmem.1 hle] at h1
      linarith
    · exfalso
      have hint : ∫ y in (0 : ℝ)..strictAtomizationPts ρ₀ 0 1 w 1, ρ₀ y =
          (∫ y in (0 : ℝ)..(1 / 2 : ℝ), ρ₀ y) +
            ∫ y in (1 / 2 : ℝ)..strictAtomizationPts ρ₀ 0 1 w 1, ρ₀ y :=
        (intervalIntegral.integral_add_adjacent_intervals
          piecewiseDensity_integrable.intervalIntegrable
          piecewiseDensity_integrable.intervalIntegrable).symm
      rw [integral_piecewiseDensity_Icc_half (by norm_num) le_rfl,
        integral_piecewiseDensity_Ioc_top hgt.le hmem.2] at hint
      linarith
  have hx2 : strictAtomizationPts ρ₀ 0 1 w 2 = 1 := by
    have h2 := integral_strictAtomizationPts_eq (a := 0) (b := 1) (by norm_num)
      piecewiseDensity_integrable h01 hw hsum 1
    have hmem := strictAtomizationPts_mem_Icc (n := 2) (ρ₀ := ρ₀) (a := 0) (b := 1)
      (by norm_num) hw 2
    change ∫ y in strictAtomizationPts ρ₀ 0 1 w 1..
        strictAtomizationPts ρ₀ 0 1 w 2, ρ₀ y = 1 at h2
    rw [hx1] at h2
    have hsplit : ∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), ρ₀ y = 1 / 2 := by
      have ha := integral_piecewiseDensity_Icc_half (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      have hb := integral_piecewiseDensity_Icc_half (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
      have hsub := intervalIntegral.integral_interval_sub_left
        piecewiseDensity_integrable.intervalIntegrable
        piecewiseDensity_integrable.intervalIntegrable
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 / 4 : ℝ))
      linarith
    have hx2_gt : 1 / 2 ≤ strictAtomizationPts ρ₀ 0 1 w 2 := by
      have := hmono (by decide : (1 : Fin 3) < 2)
      rw [hx1] at this
      by_contra! hlt
      have ha := integral_piecewiseDensity_Icc_half (c := 1 / 4) (by norm_num) (by norm_num)
      have hb := integral_piecewiseDensity_Icc_half hmem.1 hlt.le
      have hsub := intervalIntegral.integral_interval_sub_left
        piecewiseDensity_integrable.intervalIntegrable
        piecewiseDensity_integrable.intervalIntegrable
        (a := (0 : ℝ)) (b := strictAtomizationPts ρ₀ 0 1 w 2) (c := (1 / 4 : ℝ))
      linarith
    have hint : ∫ y in (1 / 4 : ℝ)..strictAtomizationPts ρ₀ 0 1 w 2, ρ₀ y =
        (∫ y in (1 / 4 : ℝ)..(1 / 2 : ℝ), ρ₀ y) +
          ∫ y in (1 / 2 : ℝ)..strictAtomizationPts ρ₀ 0 1 w 2, ρ₀ y :=
      (intervalIntegral.integral_add_adjacent_intervals
        piecewiseDensity_integrable.intervalIntegrable
        piecewiseDensity_integrable.intervalIntegrable).symm
    rw [hsplit, integral_piecewiseDensity_Ioc_top hx2_gt hmem.2] at hint
    linarith
  refine ⟨?_, hmono⟩
  ext k
  fin_cases k
  · exact hx0
  · exact hx1
  · exact hx2

/-- Active Wasserstein witness: the piecewise-constant `[0, 1]` density atomization satisfies
`wassersteinL1Dist ≤ 1` and matches `3 / 2 * wassersteinEDist 1`. -/
theorem wassersteinL1Dist_piecewise_witness :
    let ρ₀ : ℝ → ℝ := fun z ↦
      if z ∈ Set.Icc (0 : ℝ) (1 / 2) then 2 else if z ∈ Set.Ioc (1 / 2 : ℝ) 1 then 1 else 0
    let w : Fin 2 → ℝ := ![1 / 2, 1]
    let x := strictAtomizationPts ρ₀ 0 1 w
    let f := ftlEulerianDensity w x
    wassersteinL1Dist f ρ₀ ≤ 1 ∧
      ENNReal.ofReal (wassersteinL1Dist f ρ₀) =
        ENNReal.ofReal (3 / 2) *
          TauCeti.wassersteinEDist 1
            ((ENNReal.ofReal (3 / 2))⁻¹ • volume.withDensity (fun z ↦ ENNReal.ofReal (f z)))
            ((ENNReal.ofReal (3 / 2))⁻¹ • volume.withDensity (fun z ↦ ENNReal.ofReal (ρ₀ z))) := by
  intro ρ₀ w x f
  have h01 : ∫ z in (0 : ℝ)..1, ρ₀ z = 3 / 2 := integral_piecewiseDensity_total
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i : Fin 2, w i = 3 / 2 := by norm_num [w, Fin.sum_univ_two]
  have hmono : StrictMono x :=
    strictMono_strictAtomizationPts (by norm_num) piecewiseDensity_integrable h01 hw hsum
  have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ w = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [w]
    · have := Finset.le_sup' w (Finset.mem_univ (1 : Fin 2))
      simpa [w] using this
  have hx2 : x 2 ≤ 1 := strictAtomizationPts_last_le (by norm_num) hw
  have hwass_le : wassersteinL1Dist f ρ₀ ≤ 1 := by
    have hbound := wassersteinL1Dist_ftlEulerianDensity_strictAtomization_le (n := 2) (by decide)
      (a := 0) (b := 1) (by norm_num) piecewiseDensity_nonneg piecewiseDensity_integrable
      piecewiseDensity_supp h01 hw hsum
    change wassersteinL1Dist f ρ₀ ≤
        (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ w) * (x 2 - 0) at hbound
    rw [hsup, one_mul, sub_zero] at hbound
    exact hbound.trans hx2
  have hf_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc (0 : ℝ) 1 → f z = 0 :=
    ae_of_all _ fun z hz ↦ ftlEulerianDensity_eq_zero_of_notMem_Ico hmono.monotone fun hmem ↦
      hz ⟨(strictAtomizationPts_zero ρ₀ 0 1 w).symm ▸ hmem.1, hmem.2.le.trans hx2⟩
  have hf_mass : ∫ z, f z = 3 / 2 := by
    rw [integral_ftlEulerianDensity_eq_sum hmono]
    exact hsum
  have hρ_mass : ∫ z, ρ₀ z = 3 / 2 := by
    rw [integral_eq_intervalIntegral_of_ae_zero_outside (a := 0) (b := 1)
      piecewiseDensity_integrable (ae_of_all _ piecewiseDensity_supp), h01]
  have hfg_int : Integrable (fun z ↦ cdfDensity f z - cdfDensity ρ₀ z) volume :=
    integrable_cdfDensity_sub (integrable_ftlEulerianDensity w x) piecewiseDensity_integrable
      hf_supp (ae_of_all _ piecewiseDensity_supp) (hf_mass.trans hρ_mass.symm)
  exact ⟨hwass_le, wassersteinL1Dist_eq_mul_wassersteinEDist_one
    (ftlEulerianDensity_nonneg (fun i ↦ (hw i).le) hmono.monotone) piecewiseDensity_nonneg
    (integrable_ftlEulerianDensity w x) piecewiseDensity_integrable hfg_int hf_mass hρ_mass
    (by norm_num)⟩

/-- Negative sharpness witness: if `∑ i, w i > ∫ a..b, ρ₀`, strict monotonicity of
`strictAtomizationPts` fails (`x₁ = x₂ = 1`). -/
theorem not_strictMono_strictAtomizationPts_of_mass_mismatch :
    let ρ₀ : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ ↦ 1
    let w : Fin 2 → ℝ := ![2, 1]
    ¬ StrictMono (strictAtomizationPts ρ₀ 0 1 w) := by
  intro ρ₀ w hmono
  have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hx1_ge : 1 ≤ strictAtomizationPts ρ₀ 0 1 w 1 := by
    change 1 ≤ strictAtomizationPts ρ₀ 0 1 w (0 : Fin 2).succ
    rw [strictAtomizationPts_succ]
    refine le_csSup ⟨1, fun _ hx ↦ hx.1.2⟩ ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change ∫ y in (0 : ℝ)..(1 : ℝ), ρ₀ y < w 0
    have hle : ∫ y in (0 : ℝ)..(1 : ℝ), ρ₀ y ≤ ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun y _ ↦ ?_
      · exact ((integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
      · simp [ρ₀, Set.indicator_apply]
        split_ifs <;> norm_num
    have hint1 : ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ) = 1 := by simp
    have hw0 : w 0 = 2 := by simp [w]
    linarith
  have hx2_le : strictAtomizationPts ρ₀ 0 1 w 2 ≤ 1 :=
    strictAtomizationPts_last_le (by norm_num) hw
  have hlt : strictAtomizationPts ρ₀ 0 1 w 1 < strictAtomizationPts ρ₀ 0 1 w 2 :=
    hmono (by decide : (1 : Fin 3) < 2)
  linarith

end Witnesses

end FollowTheLeader
