/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.AbelianPrimitive
public import PaperLib.Analysis.Matrix.SiegelSubharmonic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Riemann Bilinear Relations, Siegel Period Map, and Bergman–Siegel Identities

Building on `PaperLib.Analysis.HyperellipticPeriod.AbelianPrimitive` and
`PaperLib.Analysis.Matrix.SiegelSubharmonic`, this module establishes the first and second
Riemann bilinear relations for odd-degree hyperelliptic curves $y^2 = c \prod_{k=0}^{2g}(x - r_k)$
with strictly ordered branch-point moduli, proves that the normalized period matrix
$\tau = A^{-1} B$ lies in the Siegel upper half-space $\mathfrak{H}_g$, and derives the exact
Bergman–Siegel quadratic-form identities expressing the Bergman kernel densities $B_X(x)$ and
$B_Z(z)$ in terms of `Matrix.siegelQuadForm`.

## Main declarations

- `Hyperelliptic.periodA_mul_periodB_transpose`: first Riemann bilinear relation
  $A B^T = B A^T$.
- `Hyperelliptic.gramMatrix_eq_riemannBilinear`: second Riemann bilinear relation
  $G = \frac{i}{2}(A B^H - B A^H)$.
- `Hyperelliptic.isUnit_det_periodA`, `Hyperelliptic.normalizedPeriodMatrix`,
  `Hyperelliptic.normalizedPeriodMatrix_def`, `Hyperelliptic.isSymm_normalizedPeriodMatrix`,
  `Hyperelliptic.gramMatrix_eq_periodA_mul_im_normalizedPeriodMatrix`,
  `Hyperelliptic.posDef_im_normalizedPeriodMatrix`,
  `Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix`,
  `Hyperelliptic.siegelNormalizedPeriodMatrix`: invertibility of $A$ and Siegel upper half-space
  membership of $\tau = A^{-1} B$.
- `Hyperelliptic.bergmanKernelX_eq_siegelQuadForm`,
  `Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm`: exact Bergman–Siegel identities.
- `Hyperelliptic.isSiegelUpperHalf_normalizedPeriodMatrix_genusOne_witness`,
  `Hyperelliptic.bergmanKernelZ_eq_siegelQuadForm_genusOne_witness`: genus-$1$ witnesses on
  $y^2 = x(x - 1)(x - 2)$.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Hyperelliptic

/-! ### 1. Shared boundary-jump and Abel-summation helpers -/

section Helpers

private lemma ae_eq_of_subset_sdiff_null {s t : Set ℝ} (hst : t ⊆ s)
    (hnull : volume (s \ t) = 0) : s =ᵐ[volume] t :=
  ae_eq_set.mpr ⟨hnull, by simp [Set.sdiff_eq_empty.mpr hst]⟩

private lemma ae_Ioi_avoid_branch_norm {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < s ∧ ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := by
  have hnull : volume (Set.range fun k : Fin (2 * g + 1) ↦ ‖r k‖) = 0 :=
    (Set.finite_range _).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with s hs hnot
  exact ⟨hs, fun k hk ↦ hnot ⟨k, hk⟩⟩

private lemma abelPrimitive_uniform_bound {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∉ spiralSlit r, ‖abelPrimitive c r i x‖ ≤ M := by
  obtain ⟨B, hB_int, hB_nn, hB_bd⟩ := abelPrimitive_norm_le hc hr i
  refine ⟨∫ s in Ioi (0 : ℝ), B s,
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hB_nn s,
    fun x hx ↦ (hB_bd x hx).trans ?_⟩
  exact setIntegral_mono_set hB_int (Eventually.of_forall hB_nn)
    (EventuallySubset.of_subset (Ioi_subset_Ioi (norm_nonneg x)))

private lemma integrableOn_abelRadial_bd_local {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun s : ℝ ↦
        (spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0)
      (Ioi ρ) volume ∧
    IntegrableOn (fun s : ℝ ↦
        (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0)
      (Ioi ρ) volume := by
  obtain ⟨B, hB_int, _, _, hB_bd⟩ := exists_radial_dominator hc hr i
  let ω : ℂ → ℂ := fun x ↦ x ^ i.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := fun x hx ↦
    ((differentiableAt_id.pow i.val).div
      (differentiableAt_spiralSqrt c r fun h ↦ hx.2 (spiralBranchCuts_subset_spiralSlit hr h))
      (spiralSqrt_ne_zero hc hr fun h ↦ hx.2 (spiralBranchCuts_subset_spiralSlit hr h))
      ).differentiableWithinAt
  have hmeas_rad : Measurable (fun s : ℝ ↦ spiralAngleDeriv r s) :=
    Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const
  have hmeas_pr : ∀ φ : ℝ, Measurable (fun s : ℝ ↦ spiralPolarRadDeriv r s φ) := fun φ ↦
    (measurable_const.add ((measurable_const.mul Complex.continuous_ofReal.measurable).mul
      (Complex.continuous_ofReal.measurable.comp hmeas_rad))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_spiralAngle r).measurable.add measurable_const))))
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n : ℕ ↦ mem_Ioi.mpr (by positivity))
  have hcont_p : ∀ s : ℝ, Continuous fun ε : ℝ ↦ spiralPolar r s ε := fun s ↦
    (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
  have hcont_pr : ∀ s : ℝ, Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s ε := fun s ↦
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add continuous_id))).cexp)
  have hae_av := ae_Ioi_avoid_branch_norm r
  constructor
  · refine (hB_int.mono_set (Ioi_subset_Ioi hρ.le)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (n : ℕ) (s : ℝ) ↦
          ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹)
        (fun n ↦ by
          have h1 : (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
            ⟨by positivity, lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith))
              (by linarith [Real.two_le_pi])⟩
          have hcm : ContinuousOn (fun s ↦ ω (spiralPolar r s (n + 1 : ℝ)⁻¹)) (Ioi ρ) :=
            hω.continuousOn.comp ((continuous_spiralPolar r).comp
              (continuous_id.prodMk continuous_const)).continuousOn
              fun s hs ↦ (bijOn_spiralPolar r).mapsTo
                (x := (s, (n + 1 : ℝ)⁻¹)) ⟨hρ.trans hs, h1⟩
          exact (hcm.aestronglyMeasurable measurableSet_Ioi).mul
            ((hmeas_pr _).aestronglyMeasurable.mono_measure
              (Measure.restrict_mono (Ioi_subset_Ioi hρ.le) le_rfl)))
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le) hae_av]
              with s ⟨hs0, hav⟩
            exact (((((hcont_p s).pow i.val).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).comp ht).div
              ((tendsto_spiralSqrt_spiralSqrtPlus hc hr hs0 hav).comp ht)
              (spiralSqrtPlus_ne_zero hc hr hs0)).mul
              (((hcont_pr s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht))) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le) hae_av]
      with s ⟨hs0, hav⟩
    exact (hB_bd s hs0 hav).1
  · refine (hB_int.mono_set (Ioi_subset_Ioi hρ.le)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (n : ℕ) (s : ℝ) ↦
          ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
            spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹))
        (fun n ↦ by
          have h1 : (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
            ⟨by positivity, lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith))
              (by linarith [Real.two_le_pi])⟩
          have h2 : 2 * Real.pi - (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
            ⟨by linarith [h1.2], by linarith [h1.1]⟩
          have hcm : ContinuousOn (fun s ↦ ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)))
              (Ioi ρ) :=
            hω.continuousOn.comp ((continuous_spiralPolar r).comp
              (continuous_id.prodMk continuous_const)).continuousOn
              fun s hs ↦ (bijOn_spiralPolar r).mapsTo
                (x := (s, 2 * Real.pi - (n + 1 : ℝ)⁻¹)) ⟨hρ.trans hs, h2⟩
          exact (hcm.aestronglyMeasurable measurableSet_Ioi).mul
            ((hmeas_pr _).aestronglyMeasurable.mono_measure
              (Measure.restrict_mono (Ioi_subset_Ioi hρ.le) le_rfl)))
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le) hae_av]
              with s ⟨hs0, hav⟩
            have hc2 : Continuous fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ i.val :=
              ((hcont_p s).pow i.val).comp (continuous_const.sub continuous_id)
            have hp2 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) ^ i.val)
                atTop (𝓝 ((spiralPolar r s 0) ^ i.val)) := by
              simpa only [Function.comp_def, sub_zero, spiralPolar_two_pi] using
                ((hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).comp ht
            have hc3 : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε) :=
              (hcont_pr s).comp (continuous_const.sub continuous_id)
            have hpr2 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹))
                atTop (𝓝 (spiralPolarRadDeriv r s 0)) := by
              simpa only [Function.comp_def, sub_zero, spiralPolarRadDeriv_two_pi] using
                ((hc3.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).comp ht
            exact (hp2.div ((tendsto_spiralSqrt_spiralSqrtMinus hc hr hs0 hav).comp ht)
              (spiralSqrtMinus_ne_zero hc hr hs0)).mul hpr2)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le) hae_av]
      with s ⟨hs0, hav⟩
    exact (hB_bd s hs0 hav).2

private lemma abelPrimitiveMinus_eq_abelPrimitivePlus_of_lt_first {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < ‖r 0‖) :
    abelPrimitiveMinus c r i ρ = abelPrimitivePlus c r i ρ := by
  have htel := slitPlane_cauchy_telescoping hc hr i (F := fun _ ↦ (1 : ℂ))
    (differentiableOn_const (c := (1 : ℂ))) zero_le_one (fun _ _ ↦ by simp)
    (FPlus := fun _ ↦ 1) (FMinus := fun _ ↦ 1)
    (fun _ _ _ ↦ tendsto_const_nhds) (fun _ _ _ ↦ tendsto_const_nhds)
  let J : ℝ → ℂ := fun s ↦
    ((1 : ℂ) * ((spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s) -
      (1 : ℂ) * ((spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s)) *
      spiralPolarRadDeriv r s 0
  have hJ0 : ∀ s ∈ Ioo (0 : ℝ) ρ, J s = 0 := fun s hs ↦ by
    have hav : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := fun k hEq ↦ by
      have hle := hr.monotone (Fin.zero_le k)
      linarith [hs.2]
    have hnot : spiralPolar r s 0 ∉ spiralBranchCuts r :=
      notMem_spiralBranchCuts_of_lt_first hr
        (by rw [norm_spiralPolar r hs.1.le 0]; exact hs.2.trans hρ1)
    have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs.1 hav hnot
    dsimp only [J]; rw [hbd.1, hbd.2]; ring
  have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) ρ ∪ Ioi ρ : Set ℝ) :=
    ae_eq_of_subset_sdiff_null (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ hρ0.trans h))
      (measure_mono_null (fun s hs ↦ by
        rcases lt_trichotomy s ρ with h | rfl | h
        · exact absurd (Or.inl ⟨hs.1, h⟩) hs.2
        · rfl
        · exact absurd (Or.inr h) hs.2) (measure_singleton ρ))
  have htot : (∫ s in Ioi (0 : ℝ), J s) = 0 := htel.2.2
  rw [setIntegral_congr_set hae, setIntegral_union
    (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo 0 ρ) (h2 : x ∈ Ioi ρ) ↦ lt_asymm h1.2 h2)
    measurableSet_Ioi
    (htel.1.mono_set fun _ (h : _ ∈ Ioo 0 ρ) ↦ h.1)
    (htel.1.mono_set fun _ (h : _ ∈ Ioi ρ) ↦ hρ0.trans h)] at htot
  rw [setIntegral_eq_zero_of_forall_eq_zero hJ0, zero_add] at htot
  have hab := integrableOn_abelRadial_bd_local hc hr i hρ0
  have hsub : abelPrimitiveMinus c r i ρ - abelPrimitivePlus c r i ρ = 0 := by
    rw [abelPrimitiveMinus_def, abelPrimitivePlus_def, sub_neg_eq_add, neg_add_eq_sub,
      ← integral_sub hab.1 hab.2]
    have hflip :
        (∫ s in Ioi ρ,
          ((spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0 -
            (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0)) =
        -(∫ s in Ioi ρ, J s) := by
      rw [← integral_neg]; congr 1; ext s; dsimp only [J]; ring
    rw [hflip, htot, neg_zero]
  exact sub_eq_zero.mp hsub

private lemma integral_oddCut_eq_half_periodB {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (j m : Fin g) :
    (∫ s in Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖,
      (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0) =
      -(1 / 2 : ℂ) * periodB c r j m := by
  let k : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
  change (∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, _) = _
  rw [integral_Ioo_branch_eq_unit hr k, periodB_apply,
    ← mul_assoc, show -(1 / 2 : ℂ) * (-2) = 1 by ring, one_mul,
    intervalIntegral.integral_of_le (zero_le_one (α := ℝ)), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (zero_le_one (α := ℝ)), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun (E := ℂ) (measurableSet_Ioo (α := ℝ))
    fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ?_
  have hlt : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
  have hs_pos : 0 < (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ := by
    nlinarith [norm_nonneg (r k.castSucc), ht.1, ht.2]
  have hav : ∀ l : Fin (2 * g + 1), ‖r l‖ ≠ (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ := by
    intro l hl
    by_cases hle : l.val ≤ 2 * m.val + 1
    · have := hr.monotone (show l ≤ k.castSucc from hle); nlinarith [ht.1, ht.2]
    · have := hr.monotone (show k.succ ≤ l from by
        change 2 * m.val + 2 ≤ l.val; omega); nlinarith [ht.1, ht.2]
  have hnot : spiralPolar r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖) 0 ∉
      spiralBranchCuts r := by
    rw [spiralPolar_seg_eq hr k (Ioo_subset_Icc_self ht)]
    exact notMem_spiralBranchCuts_of_norm_mem_Ioo hr m (norm_spiralSeg_mem_Ioo hr k ht)
  have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs_pos hav hnot
  rw [hbd.1, spiralPolar_seg_eq hr k (Ioo_subset_Icc_self ht)]
  have hseg := spiralPolarRadDeriv_seg_eq hr k ht
  linear_combination ((spiralSeg r k t) ^ j.val / spiralSqrt c r (spiralSeg r k t)) * hseg

private lemma integral_evenCut_eq_half_evenCutPeriod {g : ℕ}
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (c : ℂ) (j m : Fin g) :
    (∫ s in Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖,
      (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0) =
      (1 / 2 : ℂ) * evenCutPeriod c r j m := by
  let k : Fin (2 * g) := ⟨2 * m.val, by omega⟩
  change (∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, _) = _
  rw [integral_Ioo_branch_eq_unit hr k, evenCutPeriod_apply,
    ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by ring, one_mul,
    intervalIntegral.integral_of_le (zero_le_one (α := ℝ)), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (zero_le_one (α := ℝ)), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun (E := ℂ) (measurableSet_Ioo (α := ℝ))
    fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ?_
  dsimp only [k]
  rw [spiralPolar_seg_eq hr ⟨2 * m.val, by omega⟩ (Ioo_subset_Icc_self ht),
    norm_spiralSeg_eq r ⟨2 * m.val, by omega⟩ (Ioo_subset_Icc_self ht)]
  have hseg := spiralPolarRadDeriv_seg_eq hr k ht
  linear_combination ((spiralSeg r k t) ^ j.val /
    spiralSqrtPlus c r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖)) * hseg

private lemma abel_sum_periodB {g : ℕ} (b w : Fin g → ℂ) :
    (∑ m : Fin g, (∑ k : Fin g with m ≤ k, b k) * w m) =
      ∑ k : Fin g, b k * (∑ m : Fin g with m ≤ k, w m) := by
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmk : m ≤ k <;> simp [hmk]

end Helpers

/-! ### 2. First Riemann Bilinear Relation ($A B^T = B A^T$) -/

section FirstRiemannBilinear

/-- **First Riemann Bilinear Relation (Period Symmetry).**
For every odd-degree hyperelliptic curve $y^2 = c \prod_{k=0}^{2g}(x - r_k)$ with $c \neq 0$ and
strictly ordered branch-point moduli, the period matrices $A = \mathrm{periodA}(c, r)$ and
$B = \mathrm{periodB}(c, r)$ satisfy $A B^T = B A^T$. -/
theorem periodA_mul_periodB_transpose {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    periodA c r * (periodB c r)ᵀ = periodB c r * (periodA c r)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  obtain ⟨M, hM, hF_bdd⟩ := abelPrimitive_uniform_bound hc hr i
  have htel := slitPlane_cauchy_telescoping hc hr j (F := abelPrimitive c r i)
    (differentiableOn_abelPrimitive hc hr i) hM hF_bdd
    (FPlus := abelPrimitivePlus c r i) (FMinus := abelPrimitiveMinus c r i)
    (fun _ h _ ↦ tendsto_abelPrimitive_abelPrimitivePlus hc hr i h)
    (fun _ h _ ↦ tendsto_abelPrimitive_abelPrimitiveMinus hc hr i h)
  let J : ℝ → ℂ := fun s ↦
    (abelPrimitiveMinus c r i s * ((spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s) -
      abelPrimitivePlus c r i s * ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s)) *
      spiralPolarRadDeriv r s 0
  have htot : (∫ s in Ioi (0 : ℝ), J s) = 0 := htel.2.2
  rw [integral_Ioi_split_branchRadii hr htel.1] at htot
  have h0_zero : (∫ s in Ioo (0 : ℝ) ‖r 0‖, J s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hav : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := fun k hEq ↦ by
      have hle := hr.monotone (Fin.zero_le k)
      linarith [hs.2]
    have hnot : spiralPolar r s 0 ∉ spiralBranchCuts r :=
      notMem_spiralBranchCuts_of_lt_first hr (by rw [norm_spiralPolar r hs.1.le 0]; exact hs.2)
    have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs.1 hav hnot
    have hF_eq := abelPrimitiveMinus_eq_abelPrimitivePlus_of_lt_first hc hr i hs.1 hs.2
    dsimp only [J]; rw [hbd.1, hbd.2, hF_eq]; ring
  have htail_zero : (∫ s in Ioi ‖r (Fin.last (2 * g))‖, J s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_gt : ‖r (Fin.last (2 * g))‖ < s := hs
    have hF_sum := abelPrimitivePlus_add_abelPrimitiveMinus_ray hc hr i hs_gt
    dsimp only [J]
    rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray hc hr hs_gt,
      eq_neg_of_add_eq_zero_right hF_sum]
    ring
  rw [h0_zero, htail_zero, zero_add, add_zero, sum_fin_two_mul] at htot
  have heven_sum : (∑ m : Fin g, ∫ s in Ioo ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).castSucc‖
      ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).succ‖, J s) =
      -(1 / 2 : ℂ) * ∑ m : Fin g,
        (∑ k : Fin g with m ≤ k, periodB c r i k) * evenCutPeriod c r j m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : (∫ s in Ioo ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).castSucc‖
        ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).succ‖, J s) =
        -(∑ k : Fin g with m ≤ k, periodB c r i k) *
          ∫ s in Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖,
            (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
              spiralPolarRadDeriv r s 0 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsm : s ∈ Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖ := hs
      have hF_sum := abelPrimitivePlus_add_abelPrimitiveMinus_even hc hr i m hsm
      dsimp only [J]
      rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_even hc hr m hsm]
      have halg :
          (abelPrimitiveMinus c r i s *
              ((spiralPolar r s 0) ^ j.val / -spiralSqrtPlus c r s) -
            abelPrimitivePlus c r i s *
              ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s)) *
            spiralPolarRadDeriv r s 0 =
          -(abelPrimitivePlus c r i s + abelPrimitiveMinus c r i s) *
            ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
              spiralPolarRadDeriv r s 0) := by ring
      rw [halg, hF_sum]
    rw [hcongr, integral_evenCut_eq_half_evenCutPeriod hr c j m]
    ring
  have hodd_sum : (∑ m : Fin g, ∫ s in Ioo ‖r (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g)).castSucc‖
      ‖r (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g)).succ‖, J s) =
      -(1 / 2 : ℂ) * ∑ m : Fin g, periodA c r i m * periodB c r j m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let k : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
    have hcongr : (∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, J s) =
        periodA c r i m *
          ∫ s in Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖,
            (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
              spiralPolarRadDeriv r s 0 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsm : s ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖ := hs
      have hs0 : 0 < s := (norm_nonneg _).trans_lt hsm.1
      have hav : ∀ l : Fin (2 * g + 1), ‖r l‖ ≠ s := fun l hl ↦ by
        by_cases hle : l.val ≤ 2 * m.val + 1
        · have := hr.monotone (show l ≤ k.castSucc from hle); linarith [hs.1]
        · have := hr.monotone (show k.succ ≤ l from by
            change 2 * m.val + 2 ≤ l.val; omega); linarith [hs.2]
      have hnot : spiralPolar r s 0 ∉ spiralBranchCuts r := by
        have hnorm_mem : ‖spiralPolar r s 0‖ ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖
            ‖r ⟨2 * m.val + 2, by omega⟩‖ := by
          rw [norm_spiralPolar r hs0.le 0]; exact hsm
        exact notMem_spiralBranchCuts_of_norm_mem_Ioo hr m hnorm_mem
      have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs0 hav hnot
      have hF_jump := abelPrimitiveMinus_sub_abelPrimitivePlus_odd hc hr i m hsm
      dsimp only [J]
      rw [hbd.1, hbd.2]
      have halg :
          (abelPrimitiveMinus c r i s *
              ((spiralPolar r s 0) ^ j.val / spiralSqrt c r (spiralPolar r s 0)) -
            abelPrimitivePlus c r i s *
              ((spiralPolar r s 0) ^ j.val / spiralSqrt c r (spiralPolar r s 0))) *
            spiralPolarRadDeriv r s 0 =
          (abelPrimitiveMinus c r i s - abelPrimitivePlus c r i s) *
            ((spiralPolar r s 0) ^ j.val / spiralSqrt c r (spiralPolar r s 0) *
              spiralPolarRadDeriv r s 0) := by ring
      rw [halg, hF_jump]
    rw [hcongr, integral_oddCut_eq_half_periodB hc hr j m]
    ring
  rw [heven_sum, hodd_sum] at htot
  have habel := abel_sum_periodB (periodB c r i) (evenCutPeriod c r j)
  have hnegA : (∑ k : Fin g, periodB c r i k * (∑ m : Fin g with m ≤ k, evenCutPeriod c r j m)) =
      -∑ k : Fin g, periodB c r i k * periodA c r j k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [periodA_eq_neg_sum_evenCutPeriod hc hr j k]; ring
  rw [habel, hnegA] at htot
  linear_combination -2 * htot

end FirstRiemannBilinear

/-! ### 3. Second Riemann Bilinear Relation ($G = \frac{i}{2}(A B^H - B A^H)$) -/

section SecondRiemannBilinear

private lemma integral_gramIntegrand_eq_spiralPolar {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i j : Fin g) :
    (∫ x : ℂ, gramIntegrand c r i j x) =
      (∫ s in Ioi (0 : ℝ), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * ((spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ)) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ))) ∧
    IntegrableOn (fun s : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * ((spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ)) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ)))
      (Ioi (0 : ℝ)) volume := by
  have hint_g : Integrable (gramIntegrand c r i j) volume :=
    integrable_gramIntegrand hc hr.injective i j
  have htarget : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hpc_cont : Continuous Complex.polarCoord.symm := by
    have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
      funext fun p ↦ by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [heq]; fun_prop
  have hint_pol : IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * gramIntegrand c r i j (Complex.polarCoord.symm p))
      Complex.polarCoord.target volume := by
    refine ⟨((Complex.continuous_ofReal.comp continuous_fst).measurable.mul
        ((measurable_gramIntegrand c r i j).comp hpc_cont.measurable)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm :
        (∫⁻ p in Complex.polarCoord.target,
          ‖(p.1 : ℂ) * gramIntegrand c r i j (Complex.polarCoord.symm p)‖ₑ) =
        ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 *
            ENNReal.ofReal ‖gramIntegrand c r i j (Complex.polarCoord.symm p)‖ := by
      refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
        fun p hp ↦ ?_
      rw [htarget] at hp
      rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le,
        ENNReal.ofReal_mul hp.1.le]
    rw [hnorm]
    have hlin := Complex.lintegral_comp_polarCoord_symm
      (fun x ↦ ENNReal.ofReal ‖gramIntegrand c r i j x‖)
    simp only [smul_eq_mul] at hlin
    have hfin := hint_g.2
    rw [HasFiniteIntegral] at hfin
    exact hlin.symm ▸ (by simpa only [ofReal_norm] using hfin)
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * gramIntegrand c r i j (Complex.polarCoord.symm p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← htarget]
    exact hint_pol
  have hinner : ∀ᵐ (s : ℝ) ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ θ in Ioo (-Real.pi) Real.pi,
        (s : ℂ) * gramIntegrand c r i j (Complex.polarCoord.symm (s, θ))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * ((spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ)) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ)) := by
    filter_upwards [ae_Ioi_avoid_branch_norm r] with s ⟨hs0, hav⟩
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    let g_s : ℝ → ℂ := fun θ ↦
      (s : ℂ) * gramIntegrand c r i j ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hg_cont : Continuous g_s := by
      have heq : g_s = fun θ : ℝ ↦
          (s : ℂ) * ((((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ i.val *
            conj (((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j.val)) /
            ((‖evalPoly c r ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ : ℝ) : ℂ)) :=
        funext fun θ ↦ by dsimp only [g_s]; rw [gramIntegrand_apply]
      rw [heq]
      refine continuous_const.mul (Continuous.div ?_ ?_ ?_)
      · fun_prop
      · exact Complex.continuous_ofReal.comp ((continuous_evalPoly c r).comp (by fun_prop)).norm
      · intro θ
        rw [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
        intro h0
        rcases (evalPoly_eq_zero_iff c r _).mp h0 with ⟨rfl, _⟩ | ⟨k, hEq⟩
        · exact hc rfl
        · have hn : ‖(s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = s := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hav k (by rw [← hn, hEq])
    have hpc_eq : ∀ θ : ℝ,
        (s : ℂ) * gramIntegrand c r i j (Complex.polarCoord.symm (s, θ)) = g_s θ := fun θ ↦ by
      dsimp only [g_s]
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp_rw [hpc_eq]
    have hper : Function.Periodic g_s (2 * Real.pi) := fun θ ↦ by
      dsimp only [g_s]; congr 3
      rw [show (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic]
    have hshift1 : (∫ θ in (-Real.pi)..Real.pi, g_s θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g_s θ := by
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using h1
    have hshift2 : (∫ φ in (0 : ℝ)..(2 * Real.pi), g_s (spiralAngle r s + φ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g_s θ := by
      rw [intervalIntegral.integral_comp_add_left]
      have h1 := hper.intervalIntegral_add_eq (spiralAngle r s) 0
      simpa only [add_zero, zero_add] using h1
    rw [hshift1, ← hshift2, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have hnot : spiralPolar r s φ ∉ spiralBranchCuts r := fun h ↦
      ((bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs0, hφ⟩).2
        (spiralBranchCuts_subset_spiralSlit hr h)
    have hsp_eq : (s : ℂ) * Complex.exp (((spiralAngle r s + φ : ℝ) : ℂ) * Complex.I) =
        spiralPolar r s φ := by
      rw [spiralPolar_def, mul_comm Complex.I _]
    dsimp only [g_s]
    rw [hsp_eq, gramIntegrand_apply]
    have hdenom : spiralSqrt c r (spiralPolar r s φ) *
        conj (spiralSqrt c r (spiralPolar r s φ)) =
        ((‖evalPoly c r (spiralPolar r s φ)‖ : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow,
        spiralSqrt_sq c hr hnot, evalPoly_def]
    rw [map_div₀, mul_assoc (s : ℂ), div_mul_div_comm, hdenom]
  refine ⟨?_, ?_⟩
  · rw [← Complex.integral_comp_polarCoord_symm (f := gramIntegrand c r i j)]
    simp only [Complex.real_smul]
    change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 : ℂ) * gramIntegrand c r i j (Complex.polarCoord.symm p)) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hint_prod]
    exact setIntegral_congr_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp hinner)
  · exact IntegrableOn.congr_fun_ae (Integrable.integral_prod_left hint_prod) hinner

private lemma abelPrimitive_deriv_bound_on_Icc {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (havoid : ∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Icc a b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc a b, ∀ φ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      ‖deriv (abelPrimitive c r i) (spiralPolar r s φ)‖ ≤ K := by
  let P : ℝ → ℝ := fun s ↦ ‖c‖ * ∏ k : Fin (2 * g + 1), |s - ‖r k‖|
  have hP_cont : Continuous P := by
    dsimp only [P]; fun_prop
  have hP_pos : ∀ s ∈ Icc a b, 0 < P s := fun s hs ↦
    mul_pos (norm_pos_iff.mpr hc) (Finset.prod_pos fun k _ ↦ abs_pos.mpr (sub_ne_zero.mpr
      fun hEq ↦ havoid k (hEq ▸ hs)))
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    hP_cont.continuousOn
  have hm_pos : 0 < P s₀ := hP_pos s₀ hs₀
  have hb_nn : 0 ≤ b := (ha.trans_le hab).le
  refine ⟨b ^ i.val / Real.sqrt (P s₀),
    div_nonneg (pow_nonneg hb_nn _) (Real.sqrt_nonneg _), fun s hs φ hφ ↦ ?_⟩
  have hs0 : 0 < s := ha.trans_le hs.1
  have hnot : spiralPolar r s φ ∉ spiralSlit r :=
    ((bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs0, hφ⟩).2
  rw [(hasDerivAt_abelPrimitive hc hr i hnot).deriv, norm_div, norm_pow,
    norm_spiralPolar r hs0.le φ]
  have hnum : s ^ i.val ≤ b ^ i.val := pow_le_pow_left₀ hs0.le hs.2 i.val
  have hprod_le : (∏ k : Fin (2 * g + 1), |s - ‖r k‖|) ≤
      ∏ k : Fin (2 * g + 1), ‖spiralPolar r s φ - r k‖ := by
    induction (Finset.univ : Finset (Fin (2 * g + 1))) using Finset.induction_on with
    | empty => simp
    | @insert k s' hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _)
      calc |s - ‖r k‖| = |‖spiralPolar r s φ‖ - ‖r k‖| := by rw [norm_spiralPolar r hs0.le φ]
        _ ≤ ‖spiralPolar r s φ - r k‖ := abs_norm_sub_norm_le _ _
  have hpoly_ge : P s ≤ ‖evalPoly c r (spiralPolar r s φ)‖ := by
    rw [norm_evalPoly]
    exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg c)
  have hsqrt_eq : Real.sqrt ‖evalPoly c r (spiralPolar r s φ)‖ =
      ‖spiralSqrt c r (spiralPolar r s φ)‖ := by
    have hnot_cut : spiralPolar r s φ ∉ spiralBranchCuts r := fun h ↦
      hnot (spiralBranchCuts_subset_spiralSlit hr h)
    rw [evalPoly_def, ← spiralSqrt_sq c hr hnot_cut, norm_pow,
      Real.sqrt_sq (norm_nonneg _)]
  have hden : Real.sqrt (P s₀) ≤ ‖spiralSqrt c r (spiralPolar r s φ)‖ := by
    rw [← hsqrt_eq]
    exact Real.sqrt_le_sqrt ((hmin hs).trans hpoly_ge)
  exact div_le_div₀ (pow_nonneg hb_nn _) hnum (Real.sqrt_pos.mpr hm_pos) hden

/-- **Second Riemann Bilinear Relation (Exact Gram–Period Identity).**
For every odd-degree hyperelliptic curve $y^2 = c \prod_{k=0}^{2g}(x - r_k)$ with $c \neq 0$ and
strictly ordered branch-point moduli, the canonical $L^2$ Gram matrix
$G = \mathrm{gramMatrix}(c, r)$ and the period matrices $A = \mathrm{periodA}(c, r)$,
$B = \mathrm{periodB}(c, r)$ satisfy
$$G = \frac{i}{2}\left(A B^H - B A^H\right).$$ -/
theorem gramMatrix_eq_riemannBilinear {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    gramMatrix c r =
      (Complex.I / 2) • (periodA c r * (periodB c r)ᴴ - periodB c r * (periodA c r)ᴴ) := by
  ext i j
  simp only [gramMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def]
  obtain ⟨M, hM, hF_bdd⟩ := abelPrimitive_uniform_bound hc hr i
  obtain ⟨hpol_eq, hpol_int⟩ := integral_gramIntegrand_eq_spiralPolar hc hr i j
  have harea_eq_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * deriv (abelPrimitive c r i) (spiralPolar r s φ) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * ((spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ)) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ)) := by
    intro s hs
    have hs0 : 0 < s := hs
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
    have hnot : spiralPolar r s φ ∉ spiralSlit r :=
      ((bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs0, hφ⟩).2
    rw [(hasDerivAt_abelPrimitive hc hr i hnot).deriv]
  have harea_int : IntegrableOn
      (fun s : ℝ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * deriv (abelPrimitive c r i) (spiralPolar r s φ) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ)))
      (Ioi (0 : ℝ)) volume :=
    hpol_int.congr_fun (fun s hs ↦ (harea_eq_s s hs).symm) measurableSet_Ioi
  have hgreen := slitPlane_green_telescoping hc hr j (F := abelPrimitive c r i)
    (differentiableOn_abelPrimitive hc hr i) hM hF_bdd
    (FPlus := abelPrimitivePlus c r i) (FMinus := abelPrimitiveMinus c r i)
    (fun _ h _ ↦ tendsto_abelPrimitive_abelPrimitivePlus hc hr i h)
    (fun _ h _ ↦ tendsto_abelPrimitive_abelPrimitiveMinus hc hr i h)
    (abelPrimitive_deriv_bound_on_Icc hc hr i) harea_int
  let J_slit : ℝ → ℂ := fun s ↦
    abelPrimitiveMinus c r i s * conj ((spiralPolar r s 0) ^ j.val / spiralSqrtMinus c r s *
        spiralPolarRadDeriv r s 0) -
      abelPrimitivePlus c r i s * conj ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
        spiralPolarRadDeriv r s 0)
  have harea_eq : (∫ x : ℂ, gramIntegrand c r i j x) =
      ∫ s in Ioi (0 : ℝ), ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (s : ℂ) * deriv (abelPrimitive c r i) (spiralPolar r s φ) *
          conj ((spiralPolar r s φ) ^ j.val / spiralSqrt c r (spiralPolar r s φ)) := by
    rw [hpol_eq]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ (harea_eq_s s hs).symm
  have hgreen_id : (-2 * Complex.I) * (∫ x : ℂ, gramIntegrand c r i j x) =
      -(∫ s in Ioi (0 : ℝ), J_slit s) := by
    rw [harea_eq]; exact hgreen.2
  have hjslit : (∫ s in Ioi (0 : ℝ), J_slit s) =
      -(1 / 2 : ℂ) * ((∑ k : Fin g, periodA c r i k * conj (periodB c r j k)) -
        ∑ k : Fin g, periodB c r i k * conj (periodA c r j k)) := by
    rw [integral_Ioi_split_branchRadii hr hgreen.1]
    have h0_zero : (∫ s in Ioo (0 : ℝ) ‖r 0‖, J_slit s) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hav : ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := fun k hEq ↦ by
        have hle := hr.monotone (Fin.zero_le k)
        linarith [hs.2]
      have hnot : spiralPolar r s 0 ∉ spiralBranchCuts r :=
        notMem_spiralBranchCuts_of_lt_first hr (by rw [norm_spiralPolar r hs.1.le 0]; exact hs.2)
      have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs.1 hav hnot
      have hF_eq := abelPrimitiveMinus_eq_abelPrimitivePlus_of_lt_first hc hr i hs.1 hs.2
      dsimp only [J_slit]; rw [hbd.1, hbd.2, hF_eq]; ring
    have htail_zero : (∫ s in Ioi ‖r (Fin.last (2 * g))‖, J_slit s) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hs_gt : ‖r (Fin.last (2 * g))‖ < s := hs
      have hF_sum := abelPrimitivePlus_add_abelPrimitiveMinus_ray hc hr i hs_gt
      dsimp only [J_slit]
      rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray hc hr hs_gt,
        eq_neg_of_add_eq_zero_right hF_sum]
      simp only [div_neg, neg_mul, map_neg]
      ring
    rw [h0_zero, htail_zero, zero_add, add_zero, sum_fin_two_mul]
    have heven_sum : (∑ m : Fin g, ∫ s in Ioo ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).castSucc‖
        ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).succ‖, J_slit s) =
        -(1 / 2 : ℂ) * ∑ m : Fin g,
          (∑ k : Fin g with m ≤ k, periodB c r i k) * conj (evenCutPeriod c r j m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcongr : (∫ s in Ioo ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).castSucc‖
          ‖r (⟨2 * m.val, by omega⟩ : Fin (2 * g)).succ‖, J_slit s) =
          -(∑ k : Fin g with m ≤ k, periodB c r i k) *
            conj (∫ s in Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖,
              (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
                spiralPolarRadDeriv r s 0) := by
        have hconj_int :
            conj (∫ s in Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖,
              (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
                spiralPolarRadDeriv r s 0) =
            ∫ s in Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖,
              conj ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
                spiralPolarRadDeriv r s 0) :=
          (integral_conj (f := fun s : ℝ ↦
            (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
              spiralPolarRadDeriv r s 0)).symm
        rw [hconj_int, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hsm : s ∈ Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖ := hs
        have hF_sum := abelPrimitivePlus_add_abelPrimitiveMinus_even hc hr i m hsm
        dsimp only [J_slit]
        rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_even hc hr m hsm]
        simp only [div_neg, neg_mul, map_neg, ← hF_sum]
        ring
      rw [hcongr, integral_evenCut_eq_half_evenCutPeriod hr c j m,
        map_mul (starRingEnd ℂ) (1 / 2 : ℂ) (evenCutPeriod c r j m)]
      simp only [map_div₀, map_one, map_ofNat]
      ring
    have hodd_sum : (∑ m : Fin g, ∫ s in Ioo ‖r (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g)).castSucc‖
        ‖r (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g)).succ‖, J_slit s) =
        -(1 / 2 : ℂ) * ∑ m : Fin g, periodA c r i m * conj (periodB c r j m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      let k : Fin (2 * g) := ⟨2 * m.val + 1, by omega⟩
      have hcongr : (∫ s in Ioo ‖r k.castSucc‖ ‖r k.succ‖, J_slit s) =
          periodA c r i m *
            conj (∫ s in Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖,
              (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
                spiralPolarRadDeriv r s 0) := by
        have hconj_int :
            conj (∫ s in Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖,
              (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
                spiralPolarRadDeriv r s 0) =
            ∫ s in Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖,
              conj ((spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
                spiralPolarRadDeriv r s 0) :=
          (integral_conj (f := fun s : ℝ ↦
            (spiralPolar r s 0) ^ j.val / spiralSqrtPlus c r s *
              spiralPolarRadDeriv r s 0)).symm
        rw [hconj_int, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hsm : s ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖ := hs
        have hs0 : 0 < s := (norm_nonneg _).trans_lt hsm.1
        have hav : ∀ l : Fin (2 * g + 1), ‖r l‖ ≠ s := fun l hl ↦ by
          by_cases hle : l.val ≤ 2 * m.val + 1
          · have := hr.monotone (show l ≤ k.castSucc from hle); linarith [hs.1]
          · have := hr.monotone (show k.succ ≤ l from by
              change 2 * m.val + 2 ≤ l.val; omega); linarith [hs.2]
        have hnot : spiralPolar r s 0 ∉ spiralBranchCuts r := by
          have hnorm_mem : ‖spiralPolar r s 0‖ ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖
              ‖r ⟨2 * m.val + 2, by omega⟩‖ := by
            rw [norm_spiralPolar r hs0.le 0]; exact hsm
          exact notMem_spiralBranchCuts_of_norm_mem_Ioo hr m hnorm_mem
        have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs0 hav hnot
        have hF_jump := abelPrimitiveMinus_sub_abelPrimitivePlus_odd hc hr i m hsm
        dsimp only [J_slit]
        rw [hbd.1, hbd.2, ← hF_jump]
        ring
      rw [hcongr, integral_oddCut_eq_half_periodB hc hr j m,
        map_mul (starRingEnd ℂ) (-(1 / 2 : ℂ)) (periodB c r j m)]
      simp only [map_neg, map_div₀, map_one, map_ofNat]
      ring
    rw [heven_sum, hodd_sum]
    have habel := abel_sum_periodB (periodB c r i) (fun m ↦ conj (evenCutPeriod c r j m))
    have hnegA :
        (∑ k : Fin g, periodB c r i k * (∑ m : Fin g with m ≤ k, conj (evenCutPeriod c r j m))) =
          -∑ k : Fin g, periodB c r i k * conj (periodA c r j k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← map_sum, periodA_eq_neg_sum_evenCutPeriod hc hr j k, map_neg]; ring
    rw [habel, hnegA]
    ring
  rw [hjslit] at hgreen_id
  have hI2 : Complex.I * (-2 * Complex.I) = 2 := by
    calc Complex.I * (-2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
      _ = -2 * (-1) := by rw [Complex.I_mul_I]
      _ = 2 := by ring
  calc 2 * ∫ x : ℂ, gramIntegrand c r i j x
      = Complex.I * ((-2 * Complex.I) * ∫ x : ℂ, gramIntegrand c r i j x) := by
          rw [← mul_assoc, hI2]
    _ = Complex.I * (-(-(1 / 2 : ℂ) *
          ((∑ k : Fin g, periodA c r i k * conj (periodB c r j k)) -
            ∑ k : Fin g, periodB c r i k * conj (periodA c r j k)))) := by
          rw [hgreen_id]
    _ = Complex.I / 2 *
          ((∑ k : Fin g, periodA c r i k * conj (periodB c r j k)) -
            ∑ k : Fin g, periodB c r i k * conj (periodA c r j k)) := by ring

end SecondRiemannBilinear

/-! ### 4. Siegel upper half-space membership and Bergman–Siegel identities -/

section SiegelAndBergman

/-- **Non-degeneracy of the $A$-period matrix.**
For $c \neq 0$ and strictly ordered branch-point moduli, `periodA c r` has unit determinant. -/
theorem isUnit_det_periodA {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    IsUnit (periodA c r).det := by
  let A : Matrix (Fin g) (Fin g) ℂ := periodA c r
  let B : Matrix (Fin g) (Fin g) ℂ := periodB c r
  have hdet_AH_ne : Aᴴ.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hG_pos : 0 < (star v ⬝ᵥ (gramMatrix c r *ᵥ v)).re :=
      (posDef_gramMatrix hc hr.injective).re_dotProduct_pos hv_ne
    have hGv : gramMatrix c r *ᵥ v = (Complex.I / 2) • (A *ᵥ (Bᴴ *ᵥ v)) := by
      rw [gramMatrix_eq_riemannBilinear hc hr, Matrix.smul_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
    have hstar : star v ᵥ* A = 0 := by
      have h1 : star (Aᴴ *ᵥ v) = star v ᵥ* Aᴴᴴ := Matrix.star_mulVec Aᴴ v
      rw [Matrix.conjTranspose_conjTranspose, hv, star_zero] at h1
      exact h1.symm
    have hdot : star v ⬝ᵥ (A *ᵥ (Bᴴ *ᵥ v)) = (star v ᵥ* A) ⬝ᵥ (Bᴴ *ᵥ v) :=
      Matrix.dotProduct_mulVec (star v) A (Bᴴ *ᵥ v)
    have hzero : star v ⬝ᵥ (gramMatrix c r *ᵥ v) = 0 := by
      rw [hGv, dotProduct_smul, hdot, hstar, zero_dotProduct, smul_zero]
    rw [hzero, Complex.zero_re] at hG_pos
    exact lt_irrefl 0 hG_pos
  have hdet_A_ne : A.det ≠ 0 := by
    rw [← Matrix.conjTranspose_conjTranspose A, Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hdet_AH_ne
  exact IsUnit.mk0 A.det hdet_A_ne

/-- The normalized hyperelliptic period matrix $\tau = A^{-1} B$ of size $g \times g$. -/
def normalizedPeriodMatrix {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (periodA c r)⁻¹ * periodB c r

/-- Unfolding identity for `Hyperelliptic.normalizedPeriodMatrix`. -/
theorem normalizedPeriodMatrix_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) :
    normalizedPeriodMatrix c r = (periodA c r)⁻¹ * periodB c r := rfl

private lemma periodA_mul_normalizedPeriodMatrix {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    periodA c r * normalizedPeriodMatrix c r = periodB c r := by
  rw [normalizedPeriodMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_periodA hc hr), Matrix.one_mul]

/-- **Symmetry of the normalized period matrix** ($\tau^T = \tau$). -/
theorem isSymm_normalizedPeriodMatrix {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    (normalizedPeriodMatrix c r).IsSymm := by
  let A : Matrix (Fin g) (Fin g) ℂ := periodA c r
  let τ : Matrix (Fin g) (Fin g) ℂ := normalizedPeriodMatrix c r
  have hB : periodB c r = A * τ := (periodA_mul_normalizedPeriodMatrix hc hr).symm
  have hrel := periodA_mul_periodB_transpose hc hr
  change A * (periodB c r)ᵀ = periodB c r * Aᵀ at hrel
  rw [hB, Matrix.transpose_mul, ← Matrix.mul_assoc] at hrel
  have hunit_A : IsUnit A.det := isUnit_det_periodA hc hr
  have hunit_AT : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hunit_A
  have h1 := congrArg (fun M ↦ A⁻¹ * M * Aᵀ⁻¹) hrel
  rw [← Matrix.mul_assoc A⁻¹ (A * τᵀ) Aᵀ, ← Matrix.mul_assoc A⁻¹ A τᵀ,
    Matrix.nonsing_inv_mul _ hunit_A, Matrix.one_mul,
    Matrix.mul_assoc τᵀ, Matrix.mul_nonsing_inv _ hunit_AT, Matrix.mul_one,
    ← Matrix.mul_assoc A⁻¹ (A * τ) Aᵀ, ← Matrix.mul_assoc A⁻¹ A τ,
    Matrix.nonsing_inv_mul _ hunit_A, Matrix.one_mul,
    Matrix.mul_assoc τ, Matrix.mul_nonsing_inv _ hunit_AT, Matrix.mul_one] at h1
  exact Matrix.IsSymm.ext fun i j ↦ congrFun (congrFun h1 i) j

/-- **Exact congruence relating `gramMatrix c r` and `Im (normalizedPeriodMatrix c r)`**:
$G = A \, \mathrm{Im}(\tau) \, A^H$. -/
theorem gramMatrix_eq_periodA_mul_im_normalizedPeriodMatrix {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    gramMatrix c r =
      periodA c r * ((normalizedPeriodMatrix c r).map Complex.im).map Complex.ofReal *
        (periodA c r)ᴴ := by
  let A : Matrix (Fin g) (Fin g) ℂ := periodA c r
  let τ : Matrix (Fin g) (Fin g) ℂ := normalizedPeriodMatrix c r
  have hB : periodB c r = A * τ := (periodA_mul_normalizedPeriodMatrix hc hr).symm
  have hsymm : τ.IsSymm := isSymm_normalizedPeriodMatrix hc hr
  have him_mat : (Complex.I / 2) • (τᴴ - τ) = (τ.map Complex.im).map Complex.ofReal := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, smul_eq_mul, Complex.star_def, hsymm.apply i j]
    apply Complex.ext <;> simp
    ring
  calc gramMatrix c r
      = (Complex.I / 2) • (A * (periodB c r)ᴴ - periodB c r * Aᴴ) :=
          gramMatrix_eq_riemannBilinear hc hr
    _ = (Complex.I / 2) • (A * (τᴴ * Aᴴ) - A * (τ * Aᴴ)) := by
          rw [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc A τ Aᴴ]
    _ = A * ((Complex.I / 2) • (τᴴ - τ)) * Aᴴ := by
          rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_assoc A (τᴴ - τ) Aᴴ,
            Matrix.mul_smul, Matrix.smul_mul]
    _ = A * ((τ.map Complex.im).map Complex.ofReal) * Aᴴ := by
          rw [him_mat]

/-- **Positive definiteness of `Im (normalizedPeriodMatrix c r)`.** -/
theorem posDef_im_normalizedPeriodMatrix {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    ((normalizedPeriodMatrix c r).map Complex.im).PosDef := by
  let Y : Matrix (Fin g) (Fin g) ℝ := (normalizedPeriodMatrix c r).map Complex.im
  have hY_symm : Y.IsSymm := (isSymm_normalizedPeriodMatrix hc hr).map Complex.im
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hY_symm fun x hx ↦ ?_
  let A : Matrix (Fin g) (Fin g) ℂ := periodA c r
  have hunit_AH : IsUnit Aᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact (isUnit_det_periodA hc hr).star
  let xC : Fin g → ℂ := fun i ↦ (x i : ℂ)
  let w : Fin g → ℂ := Aᴴ⁻¹ *ᵥ xC
  have hAHw : Aᴴ *ᵥ w = xC := by
    rw [show w = Aᴴ⁻¹ *ᵥ xC from rfl, Matrix.mulVec_mulVec xC Aᴴ Aᴴ⁻¹,
      Matrix.mul_nonsing_inv _ hunit_AH, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hx (funext fun i ↦ by
    have h1 := hAHw
    rw [hw0, Matrix.mulVec_zero] at h1
    exact Complex.ofReal_eq_zero.mp (congr_fun h1 i).symm)
  have hstarw : star w ᵥ* A = xC := by
    have h1 : star (Aᴴ *ᵥ w) = star w ᵥ* Aᴴᴴ := Matrix.star_mulVec Aᴴ w
    rw [Matrix.conjTranspose_conjTranspose, hAHw] at h1
    rw [← h1]
    ext i; simp [xC]
  have hdot : star w ⬝ᵥ (A *ᵥ ((Y.map Complex.ofReal) *ᵥ xC)) =
      (star w ᵥ* A) ⬝ᵥ ((Y.map Complex.ofReal) *ᵥ xC) :=
    Matrix.dotProduct_mulVec (star w) A ((Y.map Complex.ofReal) *ᵥ xC)
  have hquad : star w ⬝ᵥ (gramMatrix c r *ᵥ w) = ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
    rw [gramMatrix_eq_periodA_mul_im_normalizedPeriodMatrix hc hr,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAHw, hdot, hstarw]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, xC, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have hpos := (posDef_gramMatrix hc hr.injective).re_dotProduct_pos hw_ne
  rw [hquad] at hpos
  change 0 < ((x ⬝ᵥ Y *ᵥ x : ℝ) : ℂ).re at hpos
  rw [Complex.ofReal_re] at hpos
  simpa only [star_trivial] using hpos

/-- **Siegel upper half-space membership**: for every odd-degree hyperelliptic curve
$y^2 = c \prod_{k=0}^{2g}(x - r_k)$ with $c \neq 0$ and strictly ordered branch-point moduli,
$\tau = \mathrm{normalizedPeriodMatrix}(c, r) \in \mathfrak{H}_g$. -/
theorem isSiegelUpperHalf_normalizedPeriodMatrix {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    (normalizedPeriodMatrix c r).IsSiegelUpperHalf :=
  Matrix.isSiegelUpperHalf_iff.mpr
    ⟨isSymm_normalizedPeriodMatrix hc hr, posDef_im_normalizedPeriodMatrix hc hr⟩

/-- The normalized period matrix bundled as an element of `Matrix.SiegelUpperHalfSpace (Fin g)`. -/
def siegelNormalizedPeriodMatrix {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    Matrix.SiegelUpperHalfSpace (Fin g) :=
  Matrix.SiegelUpperHalfSpace.ofIsSiegelUpperHalf
    (isSiegelUpperHalf_normalizedPeriodMatrix hc hr)

private lemma inv_gramMatrix_eq_siegel {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) :
    (gramMatrix c r)⁻¹ =
      (periodA c r)ᴴ⁻¹ * (((normalizedPeriodMatrix c r).map Complex.im)⁻¹.map Complex.ofReal) *
        (periodA c r)⁻¹ := by
  let A : Matrix (Fin g) (Fin g) ℂ := periodA c r
  let Y : Matrix (Fin g) (Fin g) ℝ := (normalizedPeriodMatrix c r).map Complex.im
  let YC : Matrix (Fin g) (Fin g) ℂ := Y.map Complex.ofReal
  let YinvC : Matrix (Fin g) (Fin g) ℂ := Y⁻¹.map Complex.ofReal
  have hY_pos : Y.PosDef := posDef_im_normalizedPeriodMatrix hc hr
  have hY_unit : IsUnit Y.det := IsUnit.mk0 Y.det hY_pos.det_pos.ne'
  have hYC_inv : YC⁻¹ = YinvC := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [YC, YinvC, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv Y hY_unit) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]; split_ifs <;> simp
  have hunit_A : IsUnit A.det := isUnit_det_periodA hc hr
  have hunit_AH : IsUnit Aᴴ.det := by rw [Matrix.det_conjTranspose]; exact hunit_A.star
  have hYC_left : YinvC * YC = 1 := by
    ext i j
    simp only [YC, YinvC, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul Y hY_unit) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [hmul]; split_ifs <;> simp
  have hunit_YC : IsUnit YC.det := Matrix.isUnit_det_of_left_inverse hYC_left
  rw [gramMatrix_eq_periodA_mul_im_normalizedPeriodMatrix hc hr]
  change (A * YC * Aᴴ)⁻¹ = Aᴴ⁻¹ * YinvC * A⁻¹
  rw [Matrix.mul_inv_rev (A * YC) Aᴴ, Matrix.mul_inv_rev A YC, hYC_inv, Matrix.mul_assoc]

/-- **Bergman–Siegel identity in the global $x$-coordinate**:
$$B_X(x) = \frac{\mathrm{siegelQuadForm}(\tau, A^{-1} m(x))}{\|f_{c,r}(x)\|}.$$ -/
theorem bergmanKernelX_eq_siegelQuadForm {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (x : ℂ) :
    bergmanKernelX c r x =
      Matrix.siegelQuadForm (normalizedPeriodMatrix c r) ((periodA c r)⁻¹ *ᵥ monomialVec g x) /
        ‖evalPoly c r x‖ := by
  rw [bergmanKernelX_def, Matrix.siegelQuadForm_def, inv_gramMatrix_eq_siegel hc hr]
  congr 2
  let v : Fin g → ℂ := monomialVec g x
  let A : Matrix (Fin g) (Fin g) ℂ := periodA c r
  let K : Matrix (Fin g) (Fin g) ℂ :=
    ((normalizedPeriodMatrix c r).map Complex.im)⁻¹.map Complex.ofReal
  have hstar : star v ᵥ* Aᴴ⁻¹ = star (A⁻¹ *ᵥ v) := by
    rw [← Matrix.conjTranspose_nonsing_inv, ← Matrix.star_mulVec]
  calc star v ⬝ᵥ ((Aᴴ⁻¹ * K * A⁻¹) *ᵥ v)
      = star v ⬝ᵥ (Aᴴ⁻¹ *ᵥ (K *ᵥ (A⁻¹ *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (star v ᵥ* Aᴴ⁻¹) ⬝ᵥ (K *ᵥ (A⁻¹ *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec]
    _ = star (A⁻¹ *ᵥ v) ⬝ᵥ (K *ᵥ (A⁻¹ *ᵥ v)) := by
          rw [hstar]

/-- **Bergman–Siegel identity in the local branched coordinate $z = \sqrt{x}$**:
$$B_Z(z) = \frac{4 \|z\|^2 \, \mathrm{siegelQuadForm}(\tau, A^{-1} m(z^2))}{\|f_{c,r}(z^2)\|}.$$ -/
theorem bergmanKernelZ_eq_siegelQuadForm {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (z : ℂ) :
    bergmanKernelZ c r z =
      4 * ‖z‖ ^ 2 *
        Matrix.siegelQuadForm (normalizedPeriodMatrix c r)
          ((periodA c r)⁻¹ *ᵥ monomialVec g (z ^ 2)) /
        ‖evalPoly c r (z ^ 2)‖ := by
  rw [bergmanKernelZ_def, bergmanKernelX_eq_siegelQuadForm hc hr (z ^ 2), mul_div_assoc]

end SiegelAndBergman

/-! ### 5. Concrete genus-$1$ witnesses ($y^2 = x(x - 1)(x - 2)$) -/

section GenusOneWitnesses

private lemma isOrderedModuli_zero_one_two :
    IsOrderedModuli (![0, 1, 2] : Fin (2 * 1 + 1) → ℂ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- Genus-$1$ witness: for $y^2 = x(x - 1)(x - 2)$, the normalized period matrix
$\tau = A^{-1} B$ lies in the Siegel upper half-space $\mathfrak{H}_1$. -/
theorem isSiegelUpperHalf_normalizedPeriodMatrix_genusOne_witness :
    (normalizedPeriodMatrix (g := 1) 1 ![0, 1, 2]).IsSiegelUpperHalf :=
  isSiegelUpperHalf_normalizedPeriodMatrix one_ne_zero isOrderedModuli_zero_one_two

/-- Genus-$1$ witness: exact Bergman–Siegel quadratic-form formula on $y^2 = x(x - 1)(x - 2)$. -/
theorem bergmanKernelZ_eq_siegelQuadForm_genusOne_witness (z : ℂ) :
    bergmanKernelZ (g := 1) 1 ![0, 1, 2] z =
      4 * ‖z‖ ^ 2 *
        Matrix.siegelQuadForm (normalizedPeriodMatrix (g := 1) 1 ![0, 1, 2])
          ((periodA (g := 1) 1 ![0, 1, 2])⁻¹ *ᵥ monomialVec 1 (z ^ 2)) /
        ‖evalPoly (g := 1) 1 ![0, 1, 2] (z ^ 2)‖ :=
  bergmanKernelZ_eq_siegelQuadForm one_ne_zero isOrderedModuli_zero_one_two z

end GenusOneWitnesses

end Hyperelliptic

end
