/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.PDE.ObliqueBoundaryGradient

/-!
# Punctured Half-Disk Gradient Bounds for Two-Sided Oblique Boundary Value Problems

This module scales the unit-disk interior and unit-half-disk flat oblique boundary gradient bounds
from `PaperLib.Analysis.PDE.ObliqueBoundaryGradient` down to a punctured half-disk around a two-ray
oblique boundary discontinuity, yielding an explicit `O(r⁻³)` gradient bound in terms of the
interior and boundary `L¹` norms.

## Main results

* `PaperLib.PDE.puncturedHalfDisk_oblique_gradient_bound`: `O(r⁻³)` gradient bound on a punctured
  half-disk with two-sided homogeneous oblique boundary conditions.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon Press / Addison--Wesley, 1962,
  Chapter III, § 4.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Chapter 6.
* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (source licensed under CC BY 4.0).
-/

open scoped Topology
open MeasureTheory Metric Filter Set

namespace PaperLib.PDE

public section

private lemma finrank_real_prod : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

private lemma uniqueDiffOn_halfDisk :
    UniqueDiffOn ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} := by
  have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.2} := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ (a • x + b • y).2; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [show (0 : ℝ) ≤ x.2 from hx, show (0 : ℝ) ≤ y.2 from hy]
  have hint : (interior {p : ℝ × ℝ | 0 ≤ p.2}).Nonempty :=
    ⟨(0, 1), interior_maximal (fun p hp ↦ show (0 : ℝ) ≤ p.2 from le_of_lt hp)
      (isOpen_lt continuous_const continuous_snd) (by norm_num)⟩
  simpa [Set.inter_def] using (uniqueDiffOn_convex hconv hint).inter
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)

private lemma integrableOn_affine_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {v : E → ℝ} {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hv : IntegrableOn v T μ) (c : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hmaps : MapsTo (fun ξ : E ↦ c + ρ • ξ) S T) :
    IntegrableOn (fun ξ : E ↦ v (c + ρ • ξ)) S μ ∧
      ∫ ξ in S, |v (c + ρ • ξ)| ∂μ ≤ (ρ ^ Module.finrank ℝ E)⁻¹ * ∫ q in T, |v q| ∂μ := by
  let f : E → ℝ := T.indicator v
  have hf_sc : Integrable (fun ξ : E ↦ f (c + ρ • ξ)) μ :=
    (integrable_comp_smul_iff μ (fun u ↦ f (c + u)) hρ.ne').mpr
      (((measurePreserving_add_left μ c).integrable_comp_emb (measurableEmbedding_addLeft c)).mpr
        ((integrable_indicator_iff hT).mpr hv))
  have hw_int : IntegrableOn (fun ξ : E ↦ v (c + ρ • ξ)) S μ :=
    hf_sc.integrableOn.congr_fun (fun ξ hξ ↦ Set.indicator_of_mem (hmaps hξ) v) hS
  refine ⟨hw_int, (?_ : _ ≤ ∫ ξ : E, |f (c + ρ • ξ)| ∂μ).trans_eq ?_⟩
  · rw [← integral_indicator hS]
    refine integral_mono ((integrable_indicator_iff hS).mpr hw_int.abs) hf_sc.abs fun ξ ↦ ?_
    by_cases hξ : ξ ∈ S
    · simp only [Set.indicator_of_mem hξ, f, Set.indicator_of_mem (hmaps hξ), le_refl]
    · rw [Set.indicator_of_notMem hξ]; exact abs_nonneg _
  · have hsc := Measure.integral_comp_smul_of_nonneg (μ := μ)
      (fun u : E ↦ |f (c + u)|) ρ (hR := hρ.le)
    rw [smul_eq_mul, integral_add_left_eq_self (fun u ↦ |f u|) c] at hsc
    rw [show ∫ u : E, |f u| ∂μ = ∫ q in T, |v q| ∂μ by
      rw [← integral_indicator hT]; congr 1; ext q; by_cases hq : q ∈ T <;> simp [f, hq]] at hsc
    exact hsc

private lemma deriv_affine_rescale (h : ℝ → ℝ) (a ρ t : ℝ) :
    deriv (fun r ↦ h (a + ρ * r)) t = ρ * deriv h (a + ρ * t) := by
  let g : ℝ → ℝ := fun u ↦ h (a + u)
  rw [show (fun r ↦ h (a + ρ * r)) = fun r ↦ g (ρ * r) from rfl, deriv_comp_mul_left ρ g t,
    smul_eq_mul]
  exact congr_arg (ρ * ·) (deriv_comp_const_add h a (ρ * t))

private lemma affine_rescale_pde {v : ℝ × ℝ → ℝ} {x₀ y₀ ρ mu1 mu2 ξ η : ℝ}
    (hpde : (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y₀ + ρ * η)) s) (x₀ + ρ * ξ) +
        deriv (fun s ↦ deriv (fun r ↦ v (x₀ + ρ * ξ, r)) s) (y₀ + ρ * η)) -
      mu1 * deriv (fun r ↦ v (r, y₀ + ρ * η)) (x₀ + ρ * ξ) +
      mu2 * deriv (fun r ↦ v (x₀ + ρ * ξ, r)) (y₀ + ρ * η) = 0) :
    let w : ℝ × ℝ → ℝ := fun q ↦ v (x₀ + ρ * q.1, y₀ + ρ * q.2)
    (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ w (r, η)) s) ξ +
        deriv (fun s ↦ deriv (fun r ↦ w (ξ, r)) s) η) -
      (ρ * mu1) * deriv (fun r ↦ w (r, η)) ξ + (ρ * mu2) * deriv (fun r ↦ w (ξ, r)) η = 0 := by
  intro w
  have hx1 : ∀ s, deriv (fun r ↦ w (r, η)) s =
      ρ * deriv (fun r ↦ v (r, y₀ + ρ * η)) (x₀ + ρ * s) :=
    fun s ↦ deriv_affine_rescale (fun r ↦ v (r, y₀ + ρ * η)) x₀ ρ s
  have hy1 : ∀ s, deriv (fun r ↦ w (ξ, r)) s =
      ρ * deriv (fun r ↦ v (x₀ + ρ * ξ, r)) (y₀ + ρ * s) :=
    fun s ↦ deriv_affine_rescale (fun r ↦ v (x₀ + ρ * ξ, r)) y₀ ρ s
  have hx2 : deriv (fun s ↦ deriv (fun r ↦ w (r, η)) s) ξ =
      ρ ^ 2 * deriv (fun s ↦ deriv (fun r ↦ v (r, y₀ + ρ * η)) s) (x₀ + ρ * ξ) := by
    simp_rw [hx1]; rw [deriv_const_mul_field, deriv_affine_rescale]; ring
  have hy2 : deriv (fun s ↦ deriv (fun r ↦ w (ξ, r)) s) η =
      ρ ^ 2 * deriv (fun s ↦ deriv (fun r ↦ v (x₀ + ρ * ξ, r)) s) (y₀ + ρ * η) := by
    simp_rw [hy1]; rw [deriv_const_mul_field, deriv_affine_rescale]; ring
  rw [hx1 ξ, hy1 η, hx2, hy2]; linear_combination ρ ^ 2 * hpde

private lemma norm_complex_scale {ρ a b : ℝ} (hρ : 0 < ρ) :
    ‖((ρ * a : ℝ) : ℂ) - ((ρ * b : ℝ) : ℂ) * Complex.I‖ =
      ρ * ‖(a : ℂ) - (b : ℂ) * Complex.I‖ := by
  rw [Complex.ofReal_mul, Complex.ofReal_mul,
    show (ρ : ℂ) * (a : ℂ) - (ρ : ℂ) * (b : ℂ) * Complex.I =
      (ρ : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

private lemma inv_le_of_div_lt {r ρ k : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hk : 0 < k) (h : r / k < ρ) :
    ρ⁻¹ ≤ k * r⁻¹ ∧ (ρ ^ 2)⁻¹ ≤ k ^ 2 * (r ^ 2)⁻¹ := by
  have h1 : ρ⁻¹ ≤ k * r⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hρ]
    have hmul := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hk).mp h).le (inv_nonneg.mpr hr.le)
    rw [inv_mul_cancel₀ hr.ne'] at hmul; linarith [show r⁻¹ * (ρ * k) = k * r⁻¹ * ρ by ring]
  refine ⟨h1, ?_⟩; rw [← inv_pow, ← inv_pow]
  calc ρ⁻¹ ^ 2 = ρ⁻¹ * ρ⁻¹ := sq _
    _ ≤ (k * r⁻¹) * (k * r⁻¹) := mul_self_le_mul_self (inv_nonneg.mpr hρ.le) h1
    _ = k ^ 2 * r⁻¹ ^ 2 := by ring

private lemma puncturedHalfDisk_case_boundary {rPos rNeg mu1 mu2 R R₁ x y : ℝ}
    (hR : 0 < R) (hR₁_le4 : R₁ ≤ R / 4) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hv_int : IntegrableOn v {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R})
    (hv_int_pos : IntegrableOn (fun t : ℝ ↦ v (t, 0)) (Ioo 0 R))
    (hv_int_neg : IntegrableOn (fun t : ℝ ↦ v (t, 0)) (Ioo (-R) 0))
    (hv_pde : ∀ a b : ℝ, 0 < b → ‖(a, b)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, b)) s) a +
        deriv (fun s ↦ deriv (fun r ↦ v (a, r)) s) b) -
        mu1 * deriv (fun r ↦ v (r, b)) a + mu2 * deriv (fun r ↦ v (a, r)) b = 0)
    (hv_bc_pos : ∀ t ∈ Ioo (0 : ℝ) R,
      derivWithin (fun r ↦ v (t, r)) (Ici 0) 0 - rPos * deriv (fun r ↦ v (r, 0)) t = 0)
    (hv_bc_neg : ∀ t ∈ Ioo (-R) (0 : ℝ),
      derivWithin (fun r ↦ v (t, r)) (Ici 0) 0 - rNeg * deriv (fun r ↦ v (r, 0)) t = 0)
    (hy : 0 ≤ y) (hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2)) (hr_lt : Real.sqrt (x ^ 2 + y ^ 2) < R₁)
    (hdrift : Real.sqrt (((|x| / 2) * mu1) ^ 2 + ((|x| / 2) * mu2) ^ 2) ≤ 1 / 300)
    (hcase : 8 * y < |x|) :
    ‖((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) (x, y) (1, 0) : ℝ) : ℂ) -
        ((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) (x, y) (0, 1) : ℝ) : ℂ) *
          Complex.I‖ ≤
      (262144 * (∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}, |v q|) +
        8192 * R₁ * ((∫ t in Ioo 0 R, |v (t, 0)|) + ∫ t in Ioo (-R) 0, |v (t, 0)|)) *
        (Real.sqrt (x ^ 2 + y ^ 2) ^ 3)⁻¹ := by
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}
  let Qpos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}
  have hQpos_open : IsOpen Qpos := by
    simpa [Qpos, Set.inter_def] using
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_norm continuous_const)
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hx_le_r : |x| ≤ r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hR₁_nn : 0 ≤ R₁ := by linarith
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hcase; linarith
  have hr_lt_2x : r < 2 * |x| := by
    have hsq : r ^ 2 < (2 * |x|) ^ 2 := by rw [hr_sq, mul_pow, sq_abs]; nlinarith
    nlinarith [hr_pos, abs_nonneg x]
  set ρ : ℝ := |x| / 2 with hρ_def; have hρ_pos : 0 < ρ := by positivity
  let T : ℝ × ℝ → ℝ × ℝ := fun ξ ↦ (x, 0) + ρ • ξ; let w : ℝ × ℝ → ℝ := fun ξ ↦ v (T ξ)
  let Dpos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}
  let Dpp : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1}
  have hT_coord : ∀ ξ : ℝ × ℝ, T ξ = (x + ρ * ξ.1, ρ * ξ.2) := fun ξ ↦ by ext <;> simp [T]
  have hmaps_pos : MapsTo T Dpos Q := fun ξ ⟨hξ2, hξ1⟩ ↦ by
    have h1 : |ξ.1| < 1 := by nlinarith [sq_abs ξ.1]
    have h2 : ξ.2 < 1 := by nlinarith
    rw [hT_coord]
    have hnorm : ‖(x + ρ * ξ.1, ρ * ξ.2)‖ < R := by
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hρ_pos.le hξ2)]
      have habs : |x + ρ * ξ.1| ≤ |x| + ρ * |ξ.1| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hρ_pos])
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨⟨mul_nonneg hρ_pos.le hξ2, hnorm⟩, fun h0 ↦ ?_⟩
    have hx0 : x + ρ * ξ.1 = 0 := congr_arg Prod.fst h0
    have : |x| = ρ * |ξ.1| := by
      rw [show x = -(ρ * ξ.1) by linarith, abs_neg, abs_mul, abs_of_pos hρ_pos]
    nlinarith
  have hmaps_pp : MapsTo T Dpp Qpos := fun ξ ⟨hξ2, hξ1⟩ ↦ by
    have hq := hmaps_pos ⟨hξ2.le, hξ1⟩; rw [hT_coord] at hq ⊢; exact ⟨mul_pos hρ_pos hξ2, hq.1.2⟩
  have hw_cd : ContDiffOn ℝ 2 w Dpos :=
    hv_cd.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn hmaps_pos
  have hDpp_m : MeasurableSet Dpp := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)).measurableSet
  obtain ⟨hw_int, hw_int_le⟩ :=
    integrableOn_affine_rescale hDpp_m hQpos_open.measurableSet hv_int (x, 0) hρ_pos hmaps_pp
  rw [finrank_real_prod] at hw_int_le
  have hw_pde : ∀ ξ η : ℝ, 0 < η → ξ ^ 2 + η ^ 2 < 1 →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ w (r, η)) s) ξ +
        deriv (fun s ↦ deriv (fun r ↦ w (ξ, r)) s) η) -
      (ρ * mu1) * deriv (fun r ↦ w (r, η)) ξ + (ρ * mu2) * deriv (fun r ↦ w (ξ, r)) η = 0 := by
    intro ξ η hη hsq; have hq := hmaps_pp (x := (ξ, η)) ⟨hη, hsq⟩; rw [hT_coord] at hq
    rw [show w = fun q : ℝ × ℝ ↦ v (x + ρ * q.1, 0 + ρ * q.2) by ext q; simp [w, hT_coord]]
    exact affine_rescale_pde (by simpa using hv_pde (x + ρ * ξ) (ρ * η) hq.1 hq.2)
  have hbc_scale : ∀ (r0 ξ : ℝ), ξ ∈ Ioo (-1 : ℝ) 1 →
      derivWithin (fun t ↦ v (x + ρ * ξ, t)) (Ici 0) 0 -
        r0 * deriv (fun t ↦ v (t, 0)) (x + ρ * ξ) = 0 →
      derivWithin (fun t ↦ w (ξ, t)) (Ici 0) 0 - r0 * deriv (fun t ↦ w (t, 0)) ξ = 0 := by
    intro r0 ξ ⟨hξ1, hξ2⟩ hbc
    have hq_mem : (x + ρ * ξ, (0 : ℝ)) ∈ Q := by
      simpa [hT_coord] using hmaps_pos (x := (ξ, (0 : ℝ))) ⟨le_rfl, by dsimp only; nlinarith⟩
    have hv_fd := (hv_cd.differentiableOn (by norm_num) _ hq_mem).hasFDerivWithinAt
    have hxR : |x + ρ * ξ| < R := by
      have := hq_mem.1.2; rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at this; exact this.1
    have hxne : x + ρ * ξ ≠ 0 := fun h0 ↦ hq_mem.2 (by ext <;> simp [h0])
    have hdy : ∀ c : ℝ, 0 < c → derivWithin (fun t : ℝ ↦ v (x + ρ * ξ, c * t)) (Ici 0) 0 =
        c * fderivWithin ℝ v Q (x + ρ * ξ, 0) (0, 1) := fun c hc ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (x + ρ * ξ, c * t)) ((0 : ℝ), c) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x + ρ * ξ)).prodMk
          ((hasDerivAt_id (0 : ℝ)).const_mul c)
      have hv_fd0 : HasFDerivWithinAt v (fderivWithin ℝ v Q (x + ρ * ξ, 0)) Q
          (x + ρ * ξ, c * (0 : ℝ)) := by rw [mul_zero]; exact hv_fd
      have hd := (hv_fd0.comp_hasDerivWithinAt 0 hlin.hasDerivWithinAt
        (fun t (ht : t ∈ Ico 0 (R / c)) ↦ ⟨⟨mul_nonneg hc.le ht.1, by
          rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hc.le ht.1)]
          exact ⟨hxR, (lt_div_iff₀' hc).mp ht.2⟩⟩, fun h0 ↦ hxne (congr_arg Prod.fst h0)⟩))
        |>.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio (R / c), isOpen_Iio, div_pos hR hc,
          fun t ht ↦ ⟨ht.2, ht.1⟩⟩) |>.derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
      change derivWithin (fun t : ℝ ↦ v (x + ρ * ξ, c * t)) (Ici 0) 0 =
        fderivWithin ℝ v Q (x + ρ * ξ, 0) ((0 : ℝ), c) at hd
      rw [show ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul] at hd
      exact hd
    have hdx : deriv (fun t ↦ w (t, 0)) ξ = ρ * deriv (fun t ↦ v (t, 0)) (x + ρ * ξ) := by
      rw [show (fun t ↦ w (t, 0)) = fun t ↦ v (x + ρ * t, 0) by ext t; simp [w, hT_coord]]
      exact deriv_affine_rescale (fun t ↦ v (t, 0)) x ρ ξ
    have hdy1 : derivWithin (fun t ↦ v (x + ρ * ξ, t)) (Ici 0) 0 =
        fderivWithin ℝ v Q (x + ρ * ξ, 0) (0, 1) := by simpa using hdy 1 one_pos
    have hdy2 : derivWithin (fun t ↦ w (ξ, t)) (Ici 0) 0 =
        ρ * fderivWithin ℝ v Q (x + ρ * ξ, 0) (0, 1) := by
      rw [show (fun t ↦ w (ξ, t)) = fun t ↦ v (x + ρ * ξ, ρ * t) by ext t; simp [w, hT_coord]]
      exact hdy ρ hρ_pos
    rw [hdx, hdy2, ← hdy1]; linear_combination ρ * hbc
  set A₀ : ℝ := ∫ q in Qpos, |v q|
  set B₀ : ℝ := (∫ t in Ioo 0 R, |v (t, 0)|) + ∫ t in Ioo (-R) 0, |v (t, 0)|
  have hA₀_nn : 0 ≤ A₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have _hB₀_nn : 0 ≤ B₀ := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have hside : ∀ {I : Set ℝ} {r0 : ℝ}, MeasurableSet I → IntegrableOn (fun t ↦ v (t, 0)) I →
      (∫ t in I, |v (t, 0)|) ≤ B₀ → MapsTo (fun ξ : ℝ ↦ x + ρ • ξ) (Ioo (-1) 1) I →
      (∀ t ∈ I, derivWithin (fun s ↦ v (t, s)) (Ici 0) 0 - r0 * deriv (fun s ↦ v (s, 0)) t = 0) →
      ∃ r0' : ℝ, IntegrableOn (fun ξ : ℝ ↦ w (ξ, 0)) (Ioo (-1) 1) ∧
        (∫ ξ in Ioo (-1 : ℝ) 1, |w (ξ, 0)|) ≤ ρ⁻¹ * B₀ ∧
        ∀ ξ ∈ Ioo (-1 : ℝ) 1,
          derivWithin (fun t ↦ w (ξ, t)) (Ici 0) 0 - r0' * deriv (fun t ↦ w (t, 0)) ξ = 0 := by
    intro I r0 hI hi_I hle_B hmaps hbc_I
    have hweq : ∀ ξ : ℝ, w (ξ, 0) = v (x + ρ • ξ, 0) := fun ξ ↦ by simp [w, hT_coord]
    obtain ⟨hi, hle⟩ := integrableOn_affine_rescale measurableSet_Ioo hI hi_I x hρ_pos hmaps
    rw [Module.finrank_self, pow_one] at hle
    refine ⟨r0, (funext hweq).symm ▸ hi, ?_, fun ξ hξ ↦ hbc_scale r0 ξ hξ (hbc_I _ (hmaps hξ))⟩
    simp_rw [hweq]; exact hle.trans (mul_le_mul_of_nonneg_left hle_B (inv_nonneg.mpr hρ_pos.le))
  have hbdry_case : ∃ r0' : ℝ, IntegrableOn (fun ξ : ℝ ↦ w (ξ, 0)) (Ioo (-1) 1) ∧
      (∫ ξ in Ioo (-1 : ℝ) 1, |w (ξ, 0)|) ≤ ρ⁻¹ * B₀ ∧
      ∀ ξ ∈ Ioo (-1 : ℝ) 1,
        derivWithin (fun t ↦ w (ξ, t)) (Ici 0) 0 - r0' * deriv (fun t ↦ w (t, 0)) ξ = 0 := by
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · exact hside measurableSet_Ioo hv_int_neg
        (le_add_of_nonneg_left (integral_nonneg fun _ ↦ abs_nonneg _))
        (fun ξ ⟨h1, h2⟩ ↦ by
          have := abs_of_neg hx_neg; simp only [smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩)
        hv_bc_neg
    · exact hside measurableSet_Ioo hv_int_pos
        (le_add_of_nonneg_right (integral_nonneg fun _ ↦ abs_nonneg _))
        (fun ξ ⟨h1, h2⟩ ↦ by
          have := abs_of_pos hx_pos; simp only [smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩)
        hv_bc_pos
  obtain ⟨r0, hw_bdry, hw_bdry_le, hw_bc⟩ := hbdry_case
  let ξ₀ : ℝ × ℝ := (0, y / ρ)
  have h4 : y / ρ < 1 / 4 := (div_lt_iff₀ hρ_pos).mpr (by linarith)
  have hξ₀_mem : ξ₀ ∈ Dpos := ⟨div_nonneg hy hρ_pos.le, by nlinarith [div_nonneg hy hρ_pos.le]⟩
  have hTξ₀ : T ξ₀ = (x, y) := by rw [hT_coord]; simp [ξ₀, mul_div_cancel₀ y hρ_pos.ne']
  have hfd_w : fderivWithin ℝ w Dpos ξ₀ = ρ • fderivWithin ℝ v Q (x, y) := by
    have hcomp := (((hv_cd.differentiableOn (by norm_num) (T ξ₀)
      (hmaps_pos hξ₀_mem)).hasFDerivWithinAt).comp ξ₀
      ((((hasFDerivAt_id ξ₀).const_smul ρ).const_add (x, 0)).hasFDerivWithinAt) hmaps_pos)
      |>.fderivWithin (uniqueDiffOn_halfDisk ξ₀ hξ₀_mem)
    rw [hTξ₀] at hcomp; change fderivWithin ℝ w Dpos ξ₀ = _ at hcomp
    rw [hcomp]; exact ContinuousLinearMap.ext fun q ↦ by simp [Q]
  have hbd_w := PaperLib.Analysis.PDE.unitHalfDisk_oblique_gradient_bound hdrift hw_cd hw_int
    hw_bdry hw_pde hw_bc ξ₀ hξ₀_mem.1 (by simp only [ξ₀]; nlinarith [div_nonneg hy hρ_pos.le])
  rw [hfd_w] at hbd_w; simp only [smul_apply, smul_eq_mul] at hbd_w
  rw [norm_complex_scale hρ_pos] at hbd_w
  obtain ⟨hinv_ρ, hinv_ρ2⟩ :=
    inv_le_of_div_lt hr_pos hρ_pos (by norm_num : (0 : ℝ) < 4) (by linarith)
  have hinv_r : r⁻¹ ≤ R₁ * (r ^ 2)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hr_lt.le (inv_nonneg.mpr hr_pos.le)
    rw [inv_mul_cancel₀ hr_pos.ne'] at h1
    calc r⁻¹ = r⁻¹ * 1 := (mul_one _).symm
      _ ≤ r⁻¹ * (r⁻¹ * R₁) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr_pos.le)
      _ = R₁ * (r ^ 2)⁻¹ := by field_simp [hr_pos.ne']
  have hrhs1 : 4096 * ((ρ ^ 2)⁻¹ * A₀) ≤ 65536 * A₀ * (r ^ 2)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hinv_ρ2 hA₀_nn; linarith
  have hrhs2 : 512 * (ρ⁻¹ * B₀) ≤ 2048 * R₁ * B₀ * (r ^ 2)⁻¹ := by
    calc 512 * (ρ⁻¹ * B₀) ≤ 512 * ((4 * r⁻¹) * B₀) := by gcongr
      _ = 2048 * B₀ * r⁻¹ := by ring
      _ ≤ 2048 * B₀ * (R₁ * (r ^ 2)⁻¹) := by gcongr
      _ = 2048 * R₁ * B₀ * (r ^ 2)⁻¹ := by ring
  have hstep : ‖((fderivWithin ℝ v Q (x, y) (1, 0) : ℝ) : ℂ) -
      ((fderivWithin ℝ v Q (x, y) (0, 1) : ℝ) : ℂ) * Complex.I‖ ≤
      ρ⁻¹ * ((65536 * A₀ + 2048 * R₁ * B₀) * (r ^ 2)⁻¹) := by
    rw [← mul_le_mul_iff_right₀ hρ_pos, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hw_int_le (by norm_num : (0 : ℝ) ≤ 4096))
      (mul_le_mul_of_nonneg_left hw_bdry_le (by norm_num : (0 : ℝ) ≤ 512))
    exact hbd_w.trans (hsum.trans ((add_le_add hrhs1 hrhs2).trans_eq (by ring)))
  calc ‖((fderivWithin ℝ v Q (x, y) (1, 0) : ℝ) : ℂ) -
        ((fderivWithin ℝ v Q (x, y) (0, 1) : ℝ) : ℂ) * Complex.I‖
    ≤ (4 * r⁻¹) * ((65536 * A₀ + 2048 * R₁ * B₀) * (r ^ 2)⁻¹) :=
      hstep.trans (mul_le_mul_of_nonneg_right hinv_ρ (by positivity))
    _ = (262144 * A₀ + 8192 * R₁ * B₀) * (r ^ 3)⁻¹ := by field_simp [hr_pos.ne']; ring

private lemma puncturedHalfDisk_case_interior {mu1 mu2 R R₁ x y : ℝ}
    (hR₁_le4 : R₁ ≤ R / 4) {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hv_int : IntegrableOn v {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R})
    (hv_pde : ∀ a b : ℝ, 0 < b → ‖(a, b)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, b)) s) a +
        deriv (fun s ↦ deriv (fun r ↦ v (a, r)) s) b) -
        mu1 * deriv (fun r ↦ v (r, b)) a + mu2 * deriv (fun r ↦ v (a, r)) b = 0)
    (hy : 0 ≤ y) (hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2)) (hr_lt : Real.sqrt (x ^ 2 + y ^ 2) < R₁)
    (hdrift : Real.sqrt (((y / 2) * mu1) ^ 2 + ((y / 2) * mu2) ^ 2) ≤ 1 / 300)
    (hcase : |x| ≤ 8 * y) :
    ‖((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) (x, y) (1, 0) : ℝ) : ℂ) -
        ((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) (x, y) (0, 1) : ℝ) : ℂ) *
          Complex.I‖ ≤
      (18 * 1300 * 324 * ∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}, |v q|) *
        (Real.sqrt (x ^ 2 + y ^ 2) ^ 3)⁻¹ := by
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}
  let Qpos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}
  have hQpos_open : IsOpen Qpos := by
    simpa [Qpos, Set.inter_def] using
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_norm continuous_const)
  have hQpos_sub : Qpos ⊆ Q := fun q hq ↦ ⟨⟨le_of_lt hq.1, hq.2⟩, fun h0 ↦ by
    have hq1 : 0 < q.2 := hq.1; rw [h0] at hq1; exact lt_irrefl 0 hq1⟩
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hx_le_r : |x| ≤ r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy_le_r : y ≤ r := by rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy_pos : 0 < y := by
    by_contra hle; push Not at hle; have hy0 : y = 0 := le_antisymm hle hy
    have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg x))
    linarith [show r = 0 by simp [r, hx0, hy0]]
  have hr_lt_9y : r < 9 * y := by
    have hx2 : x ^ 2 ≤ (8 * y) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have _hsq : r ^ 2 < (9 * y) ^ 2 := by rw [hr_sq]; nlinarith
    nlinarith [hr_pos]
  set ρ : ℝ := y / 2 with hρ_def; have hρ_pos : 0 < ρ := by positivity
  let T : ℝ × ℝ → ℝ × ℝ := fun ξ ↦ (x, y) + ρ • ξ; let w : ℝ × ℝ → ℝ := fun ξ ↦ v (T ξ)
  let D₁ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}
  have hT_coord : ∀ ξ : ℝ × ℝ, T ξ = (x + ρ * ξ.1, y + ρ * ξ.2) := fun ξ ↦ by ext <;> simp [T]
  have hmaps_D₁ : MapsTo T D₁ Qpos := fun ξ (hsq : ξ.1 ^ 2 + ξ.2 ^ 2 < 1) ↦ by
    have h1 : |ξ.1| < 1 := by nlinarith [sq_abs ξ.1]
    have h2' := abs_lt.mp (by nlinarith [sq_abs ξ.2] : |ξ.2| < 1)
    rw [hT_coord]; have hy_lo : 0 < y + ρ * ξ.2 := by nlinarith
    have habs : |x + ρ * ξ.1| ≤ |x| + ρ * |ξ.1| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hρ_pos])
    exact ⟨hy_lo, by
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy_lo]
      dsimp only; exact ⟨by nlinarith, by nlinarith⟩⟩
  have hw_cd : ContDiffOn ℝ 2 w D₁ :=
    hv_cd.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn
      (hmaps_D₁.mono_right hQpos_sub)
  have hD₁_m : MeasurableSet D₁ :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  obtain ⟨hw_int, hw_int_le⟩ :=
    integrableOn_affine_rescale hD₁_m hQpos_open.measurableSet hv_int (x, y) hρ_pos hmaps_D₁
  rw [finrank_real_prod] at hw_int_le
  have hw_pde : ∀ ξ η : ℝ, ξ ^ 2 + η ^ 2 < 1 →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ w (r, η)) s) ξ +
        deriv (fun s ↦ deriv (fun r ↦ w (ξ, r)) s) η) -
      (ρ * mu1) * deriv (fun r ↦ w (r, η)) ξ + (ρ * mu2) * deriv (fun r ↦ w (ξ, r)) η = 0 := by
    intro ξ η hsq; have hq := hmaps_D₁ (x := (ξ, η)) hsq; rw [hT_coord] at hq
    rw [show w = fun q : ℝ × ℝ ↦ v (x + ρ * q.1, y + ρ * q.2) by ext q; simp [w, hT_coord]]
    exact affine_rescale_pde (hv_pde (x + ρ * ξ) (y + ρ * η) hq.1 hq.2)
  have hbd_w := PaperLib.Analysis.PDE.unitDisk_interior_gradient_bound hdrift hw_cd hw_int hw_pde
  have hxy_in : (x, y) ∈ Qpos := by
    simpa [hT_coord] using hmaps_D₁ (x := ((0 : ℝ), (0 : ℝ)))
      (by change (0 : ℝ) ^ 2 + 0 ^ 2 < 1; norm_num)
  have hmemQ : Q ∈ 𝓝 (x, y) := Filter.mem_of_superset (hQpos_open.mem_nhds hxy_in) hQpos_sub
  have hv_at : DifferentiableAt ℝ v (x, y) :=
    (hv_cd.differentiableOn (by norm_num) (x, y) (hQpos_sub hxy_in)).differentiableAt hmemQ
  have hdir : ∀ d : ℝ × ℝ, deriv (fun t : ℝ ↦ w (t • d)) 0 = ρ * fderiv ℝ v (x, y) d := fun d ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ T (t • d)) (ρ • d) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (x, y) + t • (ρ • d)) (ρ • d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ρ • d)).const_add (x, y)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp only [T, smul_comm ρ t d])
    have hv0 : HasFDerivAt v (fderiv ℝ v (x, y)) ((fun t : ℝ ↦ T (t • d)) 0) := by
      simpa [T] using hv_at.hasFDerivAt
    have h := (hv0.comp_hasDerivAt (0 : ℝ) hline).deriv
    change deriv (fun t : ℝ ↦ w (t • d)) 0 = fderiv ℝ v (x, y) (ρ • d) at h
    rw [map_smul, smul_eq_mul] at h; exact h
  have hdx_w : deriv (fun t : ℝ ↦ w (t, 0)) 0 = ρ * fderiv ℝ v (x, y) (1, 0) := by
    simpa using hdir (1, 0)
  have hdy_w : deriv (fun t : ℝ ↦ w (0, t)) 0 = ρ * fderiv ℝ v (x, y) (0, 1) := by
    simpa using hdir (0, 1)
  rw [hdx_w, hdy_w, ← fderivWithin_of_mem_nhds hmemQ, norm_complex_scale hρ_pos] at hbd_w
  obtain ⟨hinv_ρ, hinv_ρ2⟩ :=
    inv_le_of_div_lt hr_pos hρ_pos (by norm_num : (0 : ℝ) < 18) (by linarith)
  set A₀ : ℝ := ∫ q in Qpos, |v q|; have hA₀_nn : 0 ≤ A₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have hstep : ‖((fderivWithin ℝ v Q (x, y) (1, 0) : ℝ) : ℂ) -
      ((fderivWithin ℝ v Q (x, y) (0, 1) : ℝ) : ℂ) * Complex.I‖ ≤
      ρ⁻¹ * (1300 * (324 * (r ^ 2)⁻¹ * A₀)) := by
    rw [← mul_le_mul_iff_right₀ hρ_pos, ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
    exact hbd_w.trans (mul_le_mul_of_nonneg_left
      (hw_int_le.trans (mul_le_mul_of_nonneg_right (by linarith : (ρ ^ 2)⁻¹ ≤ 324 * (r ^ 2)⁻¹)
        hA₀_nn)) (by norm_num))
  calc ‖((fderivWithin ℝ v Q (x, y) (1, 0) : ℝ) : ℂ) -
        ((fderivWithin ℝ v Q (x, y) (0, 1) : ℝ) : ℂ) * Complex.I‖
    ≤ (18 * r⁻¹) * (1300 * (324 * (r ^ 2)⁻¹ * A₀)) :=
      hstep.trans (mul_le_mul_of_nonneg_right hinv_ρ (by positivity))
    _ = (18 * 1300 * 324 * A₀) * (r ^ 3)⁻¹ := by field_simp [hr_pos.ne']

/-- Punctured half-disk `O(r⁻³)` gradient bound under two-sided oblique boundary conditions:
if `v` is `C²` on `Q_R \ {(0, 0)}`, integrable on `Q_R⁺`, `(0, R) × {0}`, and `(-R, 0) × {0}`,
solves `(1/2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` on `Q_R⁺`, and satisfies homogeneous oblique boundary
conditions with slopes `r₊` on `(0, R)` and `r₋` on `(-R, 0)`, then there exist `R₁ ∈ (0, R/2]`
and `C > 0` such that `|∂_x^+ v(p) - i ∂_y^+ v(p)| ≤ C r⁻³` for `0 < r = √(p₁² + p₂²) < R₁`. -/
theorem puncturedHalfDisk_oblique_gradient_bound {rPos rNeg mu1 mu2 R : ℝ} (hR : 0 < R)
    {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hv_int : IntegrableOn v {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R})
    (hv_int_pos : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo 0 R))
    (hv_int_neg : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo (-R) 0))
    (hv_pde : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
        deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
        mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0)
    (hv_bc_pos : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      derivWithin (fun r ↦ v (x, r)) (Set.Ici 0) 0 - rPos * deriv (fun r ↦ v (r, 0)) x = 0)
    (hv_bc_neg : ∀ x ∈ Set.Ioo (-R) (0 : ℝ),
      derivWithin (fun r ↦ v (x, r)) (Set.Ici 0) 0 - rNeg * deriv (fun r ↦ v (r, 0)) x = 0) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ R / 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.2 → 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) →
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < R₁ →
        ‖((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) p (1, 0) : ℝ) : ℂ) -
            ((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) p (0, 1) : ℝ) : ℂ) *
              Complex.I‖ ≤
          C * (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-3 : ℝ) := by
  set R₁ : ℝ := min (R / 4) (1 / (300 * (1 + |mu1| + |mu2|)))
  have hR₁_pos : 0 < R₁ := lt_min (by positivity) (by positivity)
  have hR₁_le4 : R₁ ≤ R / 4 := min_le_left _ _
  have hR₁_mu : R₁ * (|mu1| + |mu2|) ≤ 1 / 300 := by
    have hle : R₁ ≤ 1 / (300 * (1 + |mu1| + |mu2|)) := min_le_right _ _
    have hden : 0 < 1 + |mu1| + |mu2| := by positivity
    calc R₁ * (|mu1| + |mu2|) ≤ (1 / (300 * (1 + |mu1| + |mu2|))) * (|mu1| + |mu2|) := by gcongr
      _ ≤ (1 / (300 * (1 + |mu1| + |mu2|))) * (1 + |mu1| + |mu2|) := by gcongr; linarith
      _ = 1 / 300 := by field_simp [hden.ne']
  set A₀ : ℝ := ∫ q in {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}, |v q|
  set B₀ : ℝ := (∫ x in Ioo 0 R, |v (x, 0)|) + ∫ x in Ioo (-R) 0, |v (x, 0)|
  have _hA₀_nn : 0 ≤ A₀ := integral_nonneg fun _ ↦ abs_nonneg _
  have _hB₀_nn : 0 ≤ B₀ := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (integral_nonneg fun _ ↦ abs_nonneg _)
  set C₁ : ℝ := 262144 * A₀ + 8192 * R₁ * B₀; set C₂ : ℝ := 18 * 1300 * 324 * A₀
  set C : ℝ := max C₁ C₂ + 1
  refine ⟨R₁, hR₁_pos, by linarith, C, by positivity, fun ⟨x, y⟩ hy hr_pos hr_lt ↦ ?_⟩
  dsimp only at hy hr_pos hr_lt ⊢
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hx_le_r : |x| ≤ r := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hy_le_r : y ≤ r := by rw [← Real.sqrt_sq hy]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [show r ^ (-3 : ℝ) = (r ^ 3)⁻¹ by
    rw [Real.rpow_neg hr_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  have hdrift_le : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R₁ →
      Real.sqrt ((ρ * mu1) ^ 2 + (ρ * mu2) ^ 2) ≤ 1 / 300 := fun ρ hρ hρR ↦ by
    have h1 : (ρ * mu1) ^ 2 + (ρ * mu2) ^ 2 ≤ (ρ * (|mu1| + |mu2|)) ^ 2 := by
      have : 0 ≤ ρ ^ 2 * (|mu1| * |mu2|) := by positivity
      nlinarith [sq_abs mu1, sq_abs mu2]
    calc Real.sqrt ((ρ * mu1) ^ 2 + (ρ * mu2) ^ 2)
      ≤ Real.sqrt ((ρ * (|mu1| + |mu2|)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ρ * (|mu1| + |mu2|) := Real.sqrt_sq (by positivity)
      _ ≤ R₁ * (|mu1| + |mu2|) := by gcongr
      _ ≤ 1 / 300 := hR₁_mu
  by_cases hcase : 8 * y < |x|
  · exact (puncturedHalfDisk_case_boundary hR hR₁_le4 hv_cd hv_int hv_int_pos hv_int_neg hv_pde
      hv_bc_pos hv_bc_neg hy hr_pos hr_lt (hdrift_le (|x| / 2) (by positivity) (by linarith))
      hcase).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C₁ C₂]) (by positivity))
  · push Not at hcase
    exact (puncturedHalfDisk_case_interior hR₁_le4 hv_cd hv_int hv_pde hy hr_pos hr_lt
      (hdrift_le (y / 2) (by positivity) (by linarith)) hcase).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_right C₁ C₂]) (by positivity))

end

end PaperLib.PDE
