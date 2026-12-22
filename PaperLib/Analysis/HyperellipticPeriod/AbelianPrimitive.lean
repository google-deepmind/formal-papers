/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HyperellipticPeriod.ContourDeformation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Global Holomorphic Abelian Primitives on the Spiral-Slit Hyperelliptic Plane

Building on `PaperLib.Analysis.HyperellipticPeriod.ContourDeformation`, this module constructs
the global holomorphic Abelian primitives `abelPrimitive c r i` of $x^i / \sqrt{f}_{c,r}(x)$ on
$\mathbb{C} \setminus S_r$ normalized to vanish at $\infty$, proves their complex
differentiability on $\mathbb{C} \setminus S_r$, establishes global $L^1$ domination and
$O(\|x\|^{-1/2})$ decay at $\infty$, proves existence of upper- and lower-edge slit boundary
limits `abelPrimitivePlus` and `abelPrimitiveMinus`, and derives their exact jump relations
across the outer ray and every even and odd branch cut.

## Main declarations

- `Hyperelliptic.abelPrimitive`, `Hyperelliptic.abelPrimitive_def`,
  `Hyperelliptic.abelPrimitivePlus`, `Hyperelliptic.abelPrimitivePlus_def`,
  `Hyperelliptic.abelPrimitiveMinus`, `Hyperelliptic.abelPrimitiveMinus_def`,
  `Hyperelliptic.abelPrimitive_spiralPolar`: normalized Abelian primitives and boundary limits.
- `Hyperelliptic.hasDerivAt_abelPrimitive`, `Hyperelliptic.differentiableOn_abelPrimitive`:
  complex differentiability on `Set.univ \ spiralSlit r`.
- `Hyperelliptic.abelPrimitive_norm_le`, `Hyperelliptic.abelPrimitive_norm_le_atInfinity`:
  global radial domination and $O(\|x\|^{-1/2})$ decay at $\infty$.
- `Hyperelliptic.tendsto_abelPrimitive_abelPrimitivePlus`,
  `Hyperelliptic.tendsto_abelPrimitive_abelPrimitiveMinus`: boundary limits along the slit.
- `Hyperelliptic.abelPrimitivePlus_add_abelPrimitiveMinus_ray`,
  `Hyperelliptic.abelPrimitiveMinus_sub_abelPrimitivePlus_odd`,
  `Hyperelliptic.abelPrimitivePlus_add_abelPrimitiveMinus_even`: exact slit-jump identities.

## References

* Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*,
  arXiv:2005.11826 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Hyperelliptic

/-! ### 3. Global holomorphic Abelian primitives on `ℂ \ spiralSlit r` -/

section AbelianPrimitives

/-- Global holomorphic Abelian primitive of `x^i / spiralSqrt c r x` on `ℂ \ spiralSlit r`,
normalized to vanish at `∞` via radial integration along `spiralPolar r s (spiralPolarAngle r x)`.
-/
def abelPrimitive {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g) (x : ℂ) : ℂ :=
  -∫ s in Ioi ‖x‖,
    (spiralPolar r s (spiralPolarAngle r x)) ^ i.val /
      spiralSqrt c r (spiralPolar r s (spiralPolarAngle r x)) *
      spiralPolarRadDeriv r s (spiralPolarAngle r x)

/-- Unfolding identity for `Hyperelliptic.abelPrimitive`. -/
theorem abelPrimitive_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g) (x : ℂ) :
    abelPrimitive c r i x =
      -∫ s in Ioi ‖x‖,
        (spiralPolar r s (spiralPolarAngle r x)) ^ i.val /
          spiralSqrt c r (spiralPolar r s (spiralPolarAngle r x)) *
          spiralPolarRadDeriv r s (spiralPolarAngle r x) := rfl

/-- Upper-edge boundary limit `lim_{φ → 0⁺} abelPrimitive c r i (spiralPolar r ρ φ)` for `ρ > 0`.
-/
def abelPrimitivePlus {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g) (ρ : ℝ) : ℂ :=
  -∫ s in Ioi ρ,
    (spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0

/-- Unfolding identity for `Hyperelliptic.abelPrimitivePlus`. -/
theorem abelPrimitivePlus_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g) (ρ : ℝ) :
    abelPrimitivePlus c r i ρ =
      -∫ s in Ioi ρ,
        (spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0 := rfl

/-- Lower-edge boundary limit `lim_{φ → 2π⁻} abelPrimitive c r i (spiralPolar r ρ φ)` for `ρ > 0`.
-/
def abelPrimitiveMinus {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g) (ρ : ℝ) : ℂ :=
  -∫ s in Ioi ρ,
    (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0

/-- Unfolding identity for `Hyperelliptic.abelPrimitiveMinus`. -/
theorem abelPrimitiveMinus_def {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g) (ρ : ℝ) :
    abelPrimitiveMinus c r i ρ =
      -∫ s in Ioi ρ,
        (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0 := rfl

/-- Evaluation of `abelPrimitive` in spiral-polar coordinates `(ρ, φ)` with `ρ > 0` and
`φ ∈ (0, 2π)`. -/
@[simp]
theorem abelPrimitive_spiralPolar {g : ℕ} (c : ℂ) (r : Fin (2 * g + 1) → ℂ) (i : Fin g)
    {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    abelPrimitive c r i (spiralPolar r ρ φ) =
      -∫ s in Ioi ρ,
        (spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ) *
          spiralPolarRadDeriv r s φ := by
  rw [abelPrimitive_def, norm_spiralPolar r hρ.le φ, spiralPolarAngle_spiralPolar r hρ hφ]

private lemma ae_eq_of_subset_sdiff_null {s t : Set ℝ} (hst : t ⊆ s)
    (hnull : volume (s \ t) = 0) : s =ᵐ[volume] t :=
  ae_eq_set.mpr ⟨hnull, measure_mono_null (Set.sdiff_eq_empty.mpr hst).subset (by simp)⟩

private lemma uIcc_subset_Ioo_of_mem {x y a b : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b := fun _ hz ↦ by
  rw [Set.mem_uIcc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hx.1.trans_le h1, h2.trans_lt hy.2⟩
  · exact ⟨hy.1.trans_le h1, h2.trans_lt hx.2⟩

private lemma differentiableOn_abelForm {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) :
    DifferentiableOn ℂ (fun x : ℂ ↦ x ^ i.val / spiralSqrt c r x) (Set.univ \ spiralSlit r) :=
  fun x hx ↦ by
    have hnot : x ∉ spiralBranchCuts r := fun h ↦ hx.2 (spiralBranchCuts_subset_spiralSlit hr h)
    exact ((differentiableAt_id.pow i.val).div (differentiableAt_spiralSqrt c r hnot)
      (spiralSqrt_ne_zero hc hr hnot)).differentiableWithinAt

private lemma measurable_spiralPolarRadDeriv {g : ℕ} (r : Fin (2 * g + 1) → ℂ) (φ : ℝ) :
    Measurable (fun s : ℝ ↦ spiralPolarRadDeriv r s φ) := by
  have hmeas_rad : Measurable (fun s : ℝ ↦ spiralAngleDeriv r s) :=
    Finset.measurable_sum _ fun k _ ↦
      Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) measurable_const measurable_const
  exact (measurable_const.add ((measurable_const.mul Complex.continuous_ofReal.measurable).mul
    (Complex.continuous_ofReal.measurable.comp hmeas_rad))).mul
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_spiralAngle r).measurable.add measurable_const))))

private lemma ae_Ioi_avoid_branch_norm {g : ℕ} (r : Fin (2 * g + 1) → ℂ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), 0 < s ∧ ∀ k : Fin (2 * g + 1), ‖r k‖ ≠ s := by
  have hnull : volume (Set.range fun k : Fin (2 * g + 1) ↦ ‖r k‖) = 0 :=
    (Set.finite_range _).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with s hs hnot
  exact ⟨hs, fun k hk ↦ hnot ⟨k, hk⟩⟩

private lemma integrableOn_abelRadial {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    IntegrableOn (fun s : ℝ ↦
        (spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ) *
          spiralPolarRadDeriv r s φ)
      (Ioi ρ) volume := by
  obtain ⟨B, hB_int, _, hB_in, _⟩ := exists_radial_dominator hc hr i
  let ω : ℂ → ℂ := fun x ↦ x ^ i.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr i
  have hcm : ContinuousOn (fun s ↦ ω (spiralPolar r s φ)) (Ioi 0) :=
    hω.continuousOn.comp ((continuous_spiralPolar r).comp
      (continuous_id.prodMk continuous_const)).continuousOn
      fun s hs ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs, hφ⟩
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      (spiralPolar r s φ) ^ i.val / spiralSqrt c r (spiralPolar r s φ) *
        spiralPolarRadDeriv r s φ) (volume.restrict (Ioi ρ)) :=
    ((hcm.mono (Ioi_subset_Ioi hρ.le)).aestronglyMeasurable measurableSet_Ioi).mul
      ((measurable_spiralPolarRadDeriv r φ).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi hρ.le) le_rfl))
  refine (hB_int.mono_set (Ioi_subset_Ioi hρ.le)).mono' hmeas ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
    (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
  exact hB_in s hs0 hav φ hφ

private lemma norm_spiralSqrt_ge_of_large {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) {s φ : ℝ}
    (hs_R₀ : 2 * ‖r (Fin.last (2 * g))‖ + 1 < s) (hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2) ≤
      ‖spiralSqrt c r (spiralPolar r s φ)‖ := by
  have hs_pos : 0 < s := by linarith [norm_nonneg (r (Fin.last (2 * g)))]
  have hnot : spiralPolar r s φ ∉ spiralSlit r :=
    ((bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs_pos, hφ⟩).2
  have hsq : ‖spiralSqrt c r (spiralPolar r s φ)‖ ^ 2 = ‖evalPoly c r (spiralPolar r s φ)‖ := by
    rw [← norm_pow, spiralSqrt_sq c hr (fun h ↦ hnot (spiralBranchCuts_subset_spiralSlit hr h)),
      evalPoly_def]
  have hnorm_gt : 2 * ‖r (Fin.last (2 * g))‖ + 1 < ‖spiralPolar r s φ‖ := by
    rw [norm_spiralPolar r hs_pos.le φ]; exact hs_R₀
  calc Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2)
      = Real.sqrt ‖c‖ * (‖spiralPolar r s φ‖ / 2) ^ ((2 * g + 1 : ℝ) / 2) := by
          rw [norm_spiralPolar r hs_pos.le φ]
    _ ≤ Real.sqrt (‖c‖ * ∏ k : Fin (2 * g + 1), |‖spiralPolar r s φ‖ - ‖r k‖|) :=
          sqrt_evalPoly_ge_of_large hc hr hnorm_gt
    _ ≤ Real.sqrt ‖evalPoly c r (spiralPolar r s φ)‖ := by
          rw [norm_evalPoly]
          refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          gcongr with k _
          exact abs_norm_sub_norm_le _ _
    _ = ‖spiralSqrt c r (spiralPolar r s φ)‖ := by
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma abelPrimitive_sub_eq_radial_angular {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {ρ₁ ρ₂ φ₁ φ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hφ₁ : φ₁ ∈ Ioo (0 : ℝ) (2 * Real.pi)) (hφ₂ : φ₂ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    abelPrimitive c r i (spiralPolar r ρ₂ φ₂) - abelPrimitive c r i (spiralPolar r ρ₁ φ₁) =
      (∫ s in ρ₁..ρ₂,
        (spiralPolar r s φ₂) ^ i.val / spiralSqrt c r (spiralPolar r s φ₂) *
          spiralPolarRadDeriv r s φ₂) +
      (∫ ψ in φ₁..φ₂,
        (spiralPolar r ρ₁ ψ) ^ i.val / spiralSqrt c r (spiralPolar r ρ₁ ψ) *
          (Complex.I * spiralPolar r ρ₁ ψ)) := by
  let ω : ℂ → ℂ := fun x ↦ x ^ i.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr i
  have hrect_gen : ∀ {a b s₁ s₂ ψ₁ ψ₂ : ℝ}, 0 ≤ a → a < s₁ → s₁ ≤ s₂ → s₂ < b →
      0 < ψ₁ → ψ₁ ≤ ψ₂ → ψ₂ < 2 * Real.pi →
      (∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b) →
      ((∫ ψ in ψ₁..ψ₂, ω (spiralPolar r s₂ ψ) * (Complex.I * spiralPolar r s₂ ψ)) -
        ∫ ψ in ψ₁..ψ₂, ω (spiralPolar r s₁ ψ) * (Complex.I * spiralPolar r s₁ ψ)) =
      ∫ s in s₁..s₂,
        (ω (spiralPolar r s ψ₂) * spiralPolarRadDeriv r s ψ₂ -
          ω (spiralPolar r s ψ₁) * spiralPolarRadDeriv r s ψ₁) := by
    intro a b s₁ s₂ ψ₁ ψ₂ ha hs₁ hs hs₂ hψ₁ hψ hψ₂ hav
    have hrc := (rect_cauchy_green hr ha hs₁ hs hs₂ hψ₁ hψ hψ₂ hav
      (differentiableOn_const (c := (1 : ℂ))) hω).1
    simpa only [one_mul, sub_eq_zero] using hrc
  have hang_diff : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ →
      ((∫ ψ in φ₁..φ₂, ω (spiralPolar r s₂ ψ) * (Complex.I * spiralPolar r s₂ ψ)) -
        ∫ ψ in φ₁..φ₂, ω (spiralPolar r s₁ ψ) * (Complex.I * spiralPolar r s₁ ψ)) =
      ∫ s in s₁..s₂,
        (ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
          ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁) := by
    let I_ang : ℝ → ℂ := fun s ↦
      ∫ ψ in φ₁..φ₂, ω (spiralPolar r s ψ) * (Complex.I * spiralPolar r s ψ)
    let J_ang : ℝ → ℂ := fun s ↦
      ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
        ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁
    have hI_cont : ContinuousOn I_ang (Ioi 0) := by
      intro s₀ hs₀
      have hs₀_pos : 0 < s₀ := hs₀
      refine ContinuousAt.continuousWithinAt ?_
      have hsub_u : uIcc φ₁ φ₂ ⊆ Ioo (0 : ℝ) (2 * Real.pi) :=
        uIcc_subset_Ioo_of_mem hφ₁ hφ₂
      have hK_comp : IsCompact (Icc (s₀ / 2) (s₀ + 1) ×ˢ uIcc φ₁ φ₂) :=
        isCompact_Icc.prod isCompact_uIcc
      have hK_maps : MapsTo (fun p : ℝ × ℝ ↦ spiralPolar r p.1 p.2)
          (Icc (s₀ / 2) (s₀ + 1) ×ˢ uIcc φ₁ φ₂) (Set.univ \ spiralSlit r) :=
        fun p hp ↦ (bijOn_spiralPolar r).mapsTo ⟨(half_pos hs₀_pos).trans_le hp.1.1, hsub_u hp.2⟩
      have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦
          ω (spiralPolar r p.1 p.2) * (Complex.I * spiralPolar r p.1 p.2))
          (Icc (s₀ / 2) (s₀ + 1) ×ˢ uIcc φ₁ φ₂) :=
        (hω.continuousOn.comp (continuous_spiralPolar r).continuousOn hK_maps).mul
          (continuousOn_const.mul (continuous_spiralPolar r).continuousOn)
      obtain ⟨C_K, hCK⟩ := hK_comp.exists_bound_of_continuousOn hc2
      have hnhds : Icc (s₀ / 2) (s₀ + 1) ∈ 𝓝 s₀ :=
        Icc_mem_nhds (by linarith) (by linarith)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max C_K 0) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hnhds] with s hs
        have hc2_s : ContinuousOn (fun ψ : ℝ ↦
            ω (spiralPolar r s ψ) * (Complex.I * spiralPolar r s ψ)) (uIcc φ₁ φ₂) :=
          hc2.comp (continuousOn_const.prodMk continuousOn_id) fun ψ hψ ↦ ⟨hs, hψ⟩
        exact (hc2_s.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hnhds] with s hs
        filter_upwards with ψ hψ
        exact (hCK (s, ψ) ⟨hs, Set.uIoc_subset_uIcc hψ⟩).trans (le_max_left _ _)
      · filter_upwards with ψ hψ
        have hopen := isOpen_compl_spiralSlit r
        have hmaps0 : spiralPolar r s₀ ψ ∈ Set.univ \ spiralSlit r :=
          (bijOn_spiralPolar r).mapsTo (x := (s₀, ψ))
            ⟨hs₀_pos, hsub_u (Set.uIoc_subset_uIcc hψ)⟩
        have hcont0 : ContinuousAt (fun s : ℝ ↦
            ω (spiralPolar r s ψ) * (Complex.I * spiralPolar r s ψ)) s₀ :=
          (ContinuousAt.comp (x := s₀) (g := ω) (f := fun s ↦ spiralPolar r s ψ)
            (hω.continuousOn.continuousAt (hopen.mem_nhds hmaps0))
            ((continuous_spiralPolar r).comp
              (continuous_id.prodMk continuous_const)).continuousAt).mul
            (continuousAt_const.mul ((continuous_spiralPolar r).comp
              (continuous_id.prodMk continuous_const)).continuousAt)
        exact hcont0.tendsto
    have hJ_int : IntegrableOn J_ang (Ioi 0) volume := by
      have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) 1 ∪ Ioi 1 : Set ℝ) :=
        ae_eq_of_subset_sdiff_null
          (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ zero_lt_one.trans h))
          (measure_mono_null (fun s hs ↦ by
            rcases lt_trichotomy s 1 with h | rfl | h
            · exact absurd (Or.inl ⟨hs.1, h⟩) hs.2
            · rfl
            · exact absurd (Or.inr h) hs.2) (measure_singleton 1))
      have hint1 : IntegrableOn J_ang (Ioi 1) volume :=
        (integrableOn_abelRadial hc hr i one_pos hφ₂).sub
          (integrableOn_abelRadial hc hr i one_pos hφ₁)
      have hint0_aux : ∀ {φ : ℝ}, φ ∈ Ioo (0 : ℝ) (2 * Real.pi) →
          IntegrableOn (fun s ↦ ω (spiralPolar r s φ) * spiralPolarRadDeriv r s φ)
            (Ioo (0 : ℝ) 1) volume := fun {φ} hφ ↦ by
        obtain ⟨B, hB_int, _, hB_in, _⟩ := exists_radial_dominator hc hr i
        have hcm : ContinuousOn (fun s ↦ ω (spiralPolar r s φ)) (Ioo 0 1) :=
          hω.continuousOn.comp ((continuous_spiralPolar r).comp
            (continuous_id.prodMk continuous_const)).continuousOn
            fun s hs ↦ (bijOn_spiralPolar r).mapsTo (x := (s, φ)) ⟨hs.1, hφ⟩
        refine (hB_int.mono_set Ioo_subset_Ioi_self).mono'
          ((hcm.aestronglyMeasurable measurableSet_Ioo).mul
            ((measurable_spiralPolarRadDeriv r φ).aestronglyMeasurable.mono_measure
              (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self
          (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
        exact hB_in s hs0 hav φ hφ
      rw [IntegrableOn, Measure.restrict_congr_set hae]
      exact (hint0_aux hφ₂ |>.sub (hint0_aux hφ₁)).union hint1
    refine telescoping_strip_integral (r := r) hI_cont hJ_int
      fun a b ha hab hav s₁ s₂ hs₁ hs hs₂ ↦ ?_
    rcases le_total φ₁ φ₂ with hφ | hφ
    · exact hrect_gen ha hs₁ hs hs₂ hφ₁.1 hφ hφ₂.2 hav
    · rw [intervalIntegral.integral_symm φ₂ φ₁]
      have hsym1 : (∫ ψ in φ₁..φ₂, ω (spiralPolar r s₁ ψ) * (Complex.I * spiralPolar r s₁ ψ)) =
          -∫ ψ in φ₂..φ₁, ω (spiralPolar r s₁ ψ) * (Complex.I * spiralPolar r s₁ ψ) :=
        intervalIntegral.integral_symm φ₂ φ₁
      rw [hsym1, neg_sub_neg, ← neg_sub, hrect_gen ha hs₁ hs hs₂ hφ₂.1 hφ hφ₁.2 hav,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hI_inf : Tendsto (fun s : ℝ ↦
      ∫ ψ in φ₁..φ₂, ω (spiralPolar r s ψ) * (Complex.I * spiralPolar r s ψ)) atTop (𝓝 0) := by
    have hC_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    set R₀ := 2 * ‖r (Fin.last (2 * g))‖ + 1
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg (r (Fin.last (2 * g)))]
    set K_inf := (2 : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / Real.sqrt ‖c‖
    have hlim_inf : Tendsto (fun s : ℝ ↦ K_inf * s ^ (-(1 / 2 : ℝ)) * |φ₂ - φ₁|) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K_inf).mul_const
          |φ₂ - φ₁|
    refine squeeze_zero_norm' ?_ hlim_inf
    filter_upwards [Ioi_mem_atTop R₀] with s hs
    have hs_R₀ : R₀ < s := hs
    have hs_pos : 0 < s := hR₀_pos.trans hs_R₀
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ψ hψ ↦ ?_
    have hψm : ψ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
      uIcc_subset_Ioo_of_mem hφ₁ hφ₂ (Set.uIoc_subset_uIcc hψ)
    have hsqrt_ge := norm_spiralSqrt_ge_of_large hc hr hs_R₀ hψm
    have hpow : s ^ (i.val + 1) ≤ s ^ (g : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by dsimp [R₀] at hs_R₀; linarith [norm_nonneg (r (Fin.last (2 * g)))])
        (Nat.cast_le.mpr i.isLt)
    calc ‖ω (spiralPolar r s ψ) * (Complex.I * spiralPolar r s ψ)‖
        = s ^ (i.val + 1) / ‖spiralSqrt c r (spiralPolar r s ψ)‖ := by
          simp [ω, norm_spiralPolar r hs_pos.le ψ, pow_succ, mul_div_assoc]; ring
      _ ≤ s ^ (g : ℝ) / (Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2)) :=
          div_le_div₀ (by positivity) hpow (by positivity) hsqrt_ge
      _ = K_inf * (s ^ (g : ℝ) / s ^ ((2 * g + 1 : ℝ) / 2)) := by
          dsimp only [K_inf]; rw [Real.div_rpow hs_pos.le (by positivity)]
          field_simp [(Real.sqrt_pos.mpr hC_pos).ne']
      _ = K_inf * s ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_sub hs_pos]; congr 2; ring
  have htail_ang : ∀ ρ > 0,
      abelPrimitive c r i (spiralPolar r ρ φ₂) - abelPrimitive c r i (spiralPolar r ρ φ₁) =
        ∫ ψ in φ₁..φ₂, ω (spiralPolar r ρ ψ) * (Complex.I * spiralPolar r ρ ψ) := fun ρ hρ ↦ by
    have h1 : Tendsto (fun R : ℝ ↦
        (∫ ψ in φ₁..φ₂, ω (spiralPolar r R ψ) * (Complex.I * spiralPolar r R ψ)) -
        ∫ ψ in φ₁..φ₂, ω (spiralPolar r ρ ψ) * (Complex.I * spiralPolar r ρ ψ)) atTop
        (𝓝 (-(∫ ψ in φ₁..φ₂, ω (spiralPolar r ρ ψ) * (Complex.I * spiralPolar r ρ ψ)))) := by
      simpa only [zero_sub] using hI_inf.sub tendsto_const_nhds
    have hint_diff : IntegrableOn (fun s ↦
        ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
          ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁) (Ioi ρ) volume :=
      (integrableOn_abelRadial hc hr i hρ hφ₂).sub (integrableOn_abelRadial hc hr i hρ hφ₁)
    have h2 : Tendsto (fun R : ℝ ↦ ∫ s in ρ..R,
        (ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
          ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁)) atTop
        (𝓝 (∫ s in Ioi ρ,
          (ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
            ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁))) :=
      intervalIntegral_tendsto_integral_Ioi ρ hint_diff tendsto_id
    have heq_lim : -(∫ ψ in φ₁..φ₂, ω (spiralPolar r ρ ψ) * (Complex.I * spiralPolar r ρ ψ)) =
        ∫ s in Ioi ρ,
          (ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
            ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁) :=
      tendsto_nhds_unique (h1.congr' (by
        filter_upwards [Ioi_mem_atTop ρ] with R hR; exact hang_diff ρ R hρ hR.le)) h2
    have hflip : (∫ s in Ioi ρ,
        (spiralPolar r s φ₁ ^ i.val / spiralSqrt c r (spiralPolar r s φ₁) *
          spiralPolarRadDeriv r s φ₁ -
        spiralPolar r s φ₂ ^ i.val / spiralSqrt c r (spiralPolar r s φ₂) *
          spiralPolarRadDeriv r s φ₂)) =
      -(∫ s in Ioi ρ,
        (ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ -
          ω (spiralPolar r s φ₁) * spiralPolarRadDeriv r s φ₁)) := by
      rw [← integral_neg]; congr 1; ext s; dsimp only [ω]; ring
    rw [abelPrimitive_spiralPolar c r i hρ hφ₂, abelPrimitive_spiralPolar c r i hρ hφ₁,
      sub_neg_eq_add, neg_add_eq_sub,
      ← integral_sub (integrableOn_abelRadial hc hr i hρ hφ₁)
        (integrableOn_abelRadial hc hr i hρ hφ₂),
      hflip, ← heq_lim, neg_neg]
  have hrad_diff :
      abelPrimitive c r i (spiralPolar r ρ₂ φ₂) - abelPrimitive c r i (spiralPolar r ρ₁ φ₂) =
        ∫ s in ρ₁..ρ₂, ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂ := by
    let f₂ : ℝ → ℂ := fun s ↦ ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂
    have hsplit_ioi : ∀ {a b : ℝ}, 0 < a → a ≤ b →
        (∫ s in Ioi a, f₂ s) = (∫ s in a..b, f₂ s) + ∫ s in Ioi b, f₂ s := fun {a b} ha hab ↦ by
      rcases hab.eq_or_lt with rfl | hlt; · simp
      have hae : (Ioi a : Set ℝ) =ᵐ[volume] (Ioo a b ∪ Ioi b : Set ℝ) :=
        ae_eq_of_subset_sdiff_null
          (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ hlt.trans h))
          (measure_mono_null (fun s hs ↦ by
            rcases lt_trichotomy s b with h | rfl | h
            · exact absurd (Or.inl ⟨hs.1, h⟩) hs.2
            · rfl
            · exact absurd (Or.inr h) hs.2) (measure_singleton b))
      have hi := integrableOn_abelRadial hc hr i ha hφ₂
      rw [setIntegral_congr_set hae, setIntegral_union
        (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioo a b) (h2 : x ∈ Ioi b) ↦
          lt_asymm h1.2 h2)
        measurableSet_Ioi
        (hi.mono_set fun _ (h : _ ∈ Ioo a b) ↦ h.1)
        (hi.mono_set fun _ (h : _ ∈ Ioi b) ↦ hlt.trans h),
        intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    rw [abelPrimitive_spiralPolar c r i hρ₂ hφ₂, abelPrimitive_spiralPolar c r i hρ₁ hφ₂]
    rcases le_total ρ₁ ρ₂ with hle | hle
    · rw [hsplit_ioi hρ₁ hle]; ring
    · rw [hsplit_ioi hρ₂ hle, intervalIntegral.integral_symm ρ₁ ρ₂]; ring
  calc abelPrimitive c r i (spiralPolar r ρ₂ φ₂) - abelPrimitive c r i (spiralPolar r ρ₁ φ₁)
      = (abelPrimitive c r i (spiralPolar r ρ₂ φ₂) -
          abelPrimitive c r i (spiralPolar r ρ₁ φ₂)) +
        (abelPrimitive c r i (spiralPolar r ρ₁ φ₂) -
          abelPrimitive c r i (spiralPolar r ρ₁ φ₁)) := by ring
    _ = (∫ s in ρ₁..ρ₂, ω (spiralPolar r s φ₂) * spiralPolarRadDeriv r s φ₂) +
        (∫ ψ in φ₁..φ₂, ω (spiralPolar r ρ₁ ψ) * (Complex.I * spiralPolar r ρ₁ ψ)) := by
          rw [hrad_diff, htail_ang ρ₁ hρ₁]

/-- Complex differentiability of `abelPrimitive c r i` at every point `x₀ ∉ spiralSlit r`, with
derivative `x₀ ^ i.val / spiralSqrt c r x₀`. -/
theorem hasDerivAt_abelPrimitive {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {x₀ : ℂ} (hx₀ : x₀ ∉ spiralSlit r) :
    HasDerivAt (abelPrimitive c r i) (x₀ ^ i.val / spiralSqrt c r x₀) x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ω : ℂ → ℂ := fun x ↦ x ^ i.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr i
  have hopen := isOpen_compl_spiralSlit r
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx₀ ((mem_spiralSlit_iff r x₀).mpr (Or.inl h))
  set ρ₀ := ‖x₀‖
  have hρ₀_pos : 0 < ρ₀ := norm_pos_iff.mpr hx₀_ne
  set φ₀ := spiralPolarAngle r x₀
  have hφ₀_ioo : φ₀ ∈ Ioo (0 : ℝ) (2 * Real.pi) := spiralPolarAngle_mem_Ioo r hx₀
  obtain ⟨_, M_θ, _, hM_θ_ge, _, hrad_le⟩ := norm_spiralPolarRadDeriv_le hr
  obtain ⟨C_φ, hC_φ⟩ := (isBigO_spiralPolarAngle_sub hr hx₀).bound
  set C_tot := M_θ + (ρ₀ + 1) * max C_φ 0
  have hC_tot_pos : 0 < C_tot := by positivity
  set ε' := ε / C_tot
  have hε' : 0 < ε' := div_pos hε hC_tot_pos
  have hω_cont : ContinuousAt ω x₀ :=
    hω.continuousOn.continuousAt (hopen.mem_nhds ⟨mem_univ _, hx₀⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hω_cont ε' hε'
  have hp_cont : ContinuousAt (fun p : ℝ × ℝ ↦ spiralPolar r p.1 p.2) (ρ₀, φ₀) :=
    (continuous_spiralPolar r).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hp_cont δ₁ hδ₁_pos
  have hφ_cont : ContinuousAt (spiralPolarAngle r) x₀ := continuousAt_spiralPolarAngle r hx₀
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp hφ_cont (δ₂ / 2) (half_pos hδ₂_pos)
  set η := min (min (ρ₀ / 2) 1) (min (δ₂ / 2) δ₃)
  have hη_pos : 0 < η :=
    lt_min (lt_min (half_pos hρ₀_pos) one_pos) (lt_min (half_pos hδ₂_pos) hδ₃_pos)
  filter_upwards [Metric.ball_mem_nhds x₀ hη_pos, hopen.mem_nhds ⟨mem_univ _, hx₀⟩, hC_φ]
    with z hz_ball hz_not hz_lip
  have hdist_z : dist z x₀ < η := Metric.mem_ball.mp hz_ball
  have hnorm_sub_z : ‖z - x₀‖ < η := by rwa [dist_eq_norm] at hdist_z
  have hdist_norm : |‖z‖ - ρ₀| < δ₂ / 2 :=
    (abs_norm_sub_norm_le z x₀).trans_lt
      (hnorm_sub_z.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hdist_ang : |spiralPolarAngle r z - φ₀| < δ₂ / 2 :=
    hδ₃ (hdist_z.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_pos : 0 < ‖z‖ := by
    have h1 := (abs_norm_sub_norm_le z x₀).trans_lt
      (hnorm_sub_z.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    linarith [(abs_lt.mp h1).1]
  have hρ_le : ‖z‖ ≤ ρ₀ + 1 := by
    have h1 := (abs_norm_sub_norm_le z x₀).trans_lt
      (hnorm_sub_z.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    linarith [(abs_lt.mp h1).2]
  have hφ_ioo : spiralPolarAngle r z ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
    spiralPolarAngle_mem_Ioo r hz_not.2
  have hp_z : spiralPolar r ‖z‖ (spiralPolarAngle r z) = z := spiralPolar_norm_spiralPolarAngle r z
  have hp_x₀ : spiralPolar r ρ₀ φ₀ = x₀ := spiralPolar_norm_spiralPolarAngle r x₀
  have hsub := abelPrimitive_sub_eq_radial_angular hc hr i hρ₀_pos hρ_pos hφ₀_ioo hφ_ioo
  rw [hp_z, hp_x₀] at hsub
  have hrad_ftc : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ →
      (∫ s in s₁..s₂, spiralPolarRadDeriv r s (spiralPolarAngle r z)) =
        spiralPolar r s₂ (spiralPolarAngle r z) - spiralPolar r s₁ (spiralPolarAngle r z) := by
    let φ := spiralPolarAngle r z
    have hlocal : ∀ a b : ℝ, 0 < a → a ≤ b → (∀ k : Fin (2 * g + 1), ‖r k‖ ∉ Ioo a b) →
        (∫ s in a..b, spiralPolarRadDeriv r s φ) = spiralPolar r b φ - spiralPolar r a φ := by
      intro a b ha hab hav; rcases hab.eq_or_lt with rfl | hlt; · simp
      obtain ⟨α₀, c_θ, haff⟩ := spiralAngle_eq_affine_on_Ioo hr hav
      let F_aff : ℝ → ℂ := fun s ↦ (s : ℂ) * Complex.exp (Complex.I * ((α₀ + c_θ * s + φ : ℝ) : ℂ))
      let d_aff : ℝ → ℂ := fun s ↦ ((1 : ℂ) + Complex.I * (s : ℂ) * (c_θ : ℂ)) *
        Complex.exp (Complex.I * ((α₀ + c_θ * s + φ : ℝ) : ℂ))
      have hd : ∀ s ∈ uIcc a b, HasDerivAt F_aff (d_aff s) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ α₀ + c_θ * t + φ) c_θ s := by
          simpa using ((hasDerivAt_const s α₀).add ((hasDerivAt_id s).const_mul c_θ)).add_const φ
        exact ((Complex.ofRealCLM.hasDerivAt (x := s)).fun_mul
          ((hlin.ofReal_comp.const_mul Complex.I).cexp)).congr_deriv (by
            dsimp only [d_aff]; simp only [Complex.ofRealCLM_apply]; push_cast; ring)
      have hcongr : ∀ s ∈ Ioo a b, spiralPolarRadDeriv r s φ = d_aff s := fun s hs ↦ by
        rw [spiralPolarRadDeriv_def, (haff s hs).1, (haff s hs).2]
      have hint_eq : (∫ s in a..b, spiralPolarRadDeriv r s φ) = ∫ s in a..b, d_aff s := by
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo hcongr
      have hF_eq : ∀ {x : ℝ} (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 x → (∀ᶠ t in l, t ∈ Ioo a b) →
          spiralPolar r x φ = F_aff x := fun {x} l _ hl hev ↦ tendsto_nhds_unique
        ((((continuous_spiralPolar r).comp
          (continuous_id.prodMk continuous_const)).continuousAt.tendsto.mono_left hl).congr'
          (hev.mono fun t ht ↦ by
            dsimp only [Function.comp_def, id_eq, F_aff, φ]
            rw [spiralPolar_def, (haff t ht).1, spiralPolarAngle_def]))
        ((by fun_prop : Continuous F_aff).continuousAt.tendsto.mono_left hl)
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous d_aff).intervalIntegrable a b),
        hF_eq (𝓝[<] b) nhdsWithin_le_nhds (Ioo_mem_nhdsLT hlt),
        hF_eq (𝓝[>] a) nhdsWithin_le_nhds (Ioo_mem_nhdsGT hlt)]
    have hind : ∀ n : ℕ, n ≤ 2 * g + 1 → ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ →
        (∀ k : Fin (2 * g + 1), n ≤ k.val → ‖r k‖ ∉ Ioo s₁ s₂) →
        (∫ s in s₁..s₂, spiralPolarRadDeriv r s φ) = spiralPolar r s₂ φ - spiralPolar r s₁ φ := by
      intro n hn; induction n with
      | zero => exact fun s₁ s₂ h1 h2 hav ↦ hlocal s₁ s₂ h1 h2 fun k ↦ hav k (Nat.zero_le _)
      | succ n ih =>
        intro s₁ s₂ h1 h2 hav; let kn : Fin (2 * g + 1) := ⟨n, hn⟩
        have hint_a : ∀ u v : ℝ, 0 < u → u ≤ v →
            IntervalIntegrable (fun s ↦ spiralPolarRadDeriv r s φ) volume u v := fun u v hu huv ↦ by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
          exact (integrableOn_const measure_Ioc_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ M_θ)
            (Ioc u v) volume).mono' (measurable_spiralPolarRadDeriv r φ).aestronglyMeasurable
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact hrad_le s (hu.trans hs.1).le φ)
        by_cases hmem : ‖r kn‖ ∈ Ioo s₁ s₂
        · have hL := ih (by omega) s₁ ‖r kn‖ h1 hmem.1.le fun k hk hm ↦
            (eq_or_lt_of_le hk).elim (fun h ↦ hm.2.ne (congrArg (fun j ↦ ‖r j‖) (Fin.ext h.symm)))
              (fun h ↦ hav k h ⟨hm.1, hm.2.trans hmem.2⟩)
          have hR := ih (by omega) ‖r kn‖ s₂ (h1.trans hmem.1) hmem.2.le fun k hk hm ↦
            (eq_or_lt_of_le hk).elim (fun h ↦ hm.1.ne (congrArg (fun j ↦ ‖r j‖) (Fin.ext h)))
              (fun h ↦ hav k h ⟨hmem.1.trans hm.1, hm.2⟩)
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_a s₁ ‖r kn‖ h1 hmem.1.le) (hint_a ‖r kn‖ s₂ (h1.trans hmem.1) hmem.2.le),
            hL, hR]; ring
        · exact ih (by omega) s₁ s₂ h1 h2 fun k hk ↦
            (eq_or_lt_of_le hk).elim (fun hEq ↦ (show k = kn from Fin.ext hEq.symm) ▸ hmem) (hav k)
    exact fun s₁ s₂ h1 h2 ↦
      hind (2 * g + 1) le_rfl s₁ s₂ h1 h2 fun k hk ↦ absurd k.isLt (not_lt.mpr hk)
  have hrad_id : (∫ s in ρ₀..‖z‖, ω x₀ * spiralPolarRadDeriv r s (spiralPolarAngle r z)) =
      ω x₀ * (z - spiralPolar r ρ₀ (spiralPolarAngle r z)) := by
    rw [intervalIntegral.integral_const_mul]
    rcases le_total ρ₀ ‖z‖ with hle | hle
    · rw [hrad_ftc ρ₀ ‖z‖ hρ₀_pos hle, hp_z]
    · rw [intervalIntegral.integral_symm ‖z‖ ρ₀, hrad_ftc ‖z‖ ρ₀ hρ_pos hle, hp_z]; ring
  have hang_id : (∫ ψ in φ₀..(spiralPolarAngle r z), ω x₀ * (Complex.I * spiralPolar r ρ₀ ψ)) =
      ω x₀ * (spiralPolar r ρ₀ (spiralPolarAngle r z) - x₀) := by
    have hc_ang : Continuous (fun ψ : ℝ ↦ Complex.I * spiralPolar r ρ₀ ψ) :=
      continuous_const.mul ((continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_const_mul, ← hp_x₀,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ψ _ ↦ hasDerivAt_spiralPolar_angle r ρ₀ ψ)
        (hc_ang.intervalIntegrable φ₀ (spiralPolarAngle r z))]
  have hdiff_split : abelPrimitive c r i z - abelPrimitive c r i x₀ - ω x₀ * (z - x₀) =
      (∫ s in ρ₀..‖z‖,
        (ω (spiralPolar r s (spiralPolarAngle r z)) - ω x₀) *
          spiralPolarRadDeriv r s (spiralPolarAngle r z)) +
      (∫ ψ in φ₀..(spiralPolarAngle r z),
        (ω (spiralPolar r ρ₀ ψ) - ω x₀) * (Complex.I * spiralPolar r ρ₀ ψ)) := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦
        ω (spiralPolar r s (spiralPolarAngle r z)) *
          spiralPolarRadDeriv r s (spiralPolarAngle r z)) volume ρ₀ ‖z‖ := by
      have hc_u : ContinuousOn (fun s ↦ ω (spiralPolar r s (spiralPolarAngle r z))) (uIcc ρ₀ ‖z‖) :=
        hω.continuousOn.comp ((continuous_spiralPolar r).comp
          (continuous_id.prodMk continuous_const)).continuousOn fun s hs ↦
          (bijOn_spiralPolar r).mapsTo (x := (s, spiralPolarAngle r z))
            ⟨lt_of_lt_of_le (lt_min hρ₀_pos hρ_pos) hs.1, hφ_ioo⟩
      obtain ⟨C_u, hCu⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc_u
      rw [intervalIntegrable_iff]
      exact (integrableOn_const measure_Ioc_lt_top.ne :
        IntegrableOn (fun _ : ℝ ↦ max C_u 0 * M_θ) (uIoc ρ₀ ‖z‖) volume).mono'
        ((hc_u.mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc).mul
          (measurable_spiralPolarRadDeriv r (spiralPolarAngle r z)).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
            rw [norm_mul]
            exact mul_le_mul ((hCu s (Set.uIoc_subset_uIcc hs)).trans (le_max_left _ _))
              (hrad_le s ((lt_min hρ₀_pos hρ_pos).trans_le (Set.uIoc_subset_uIcc hs).1).le _)
              (norm_nonneg _) (by positivity))
    have h2 : IntervalIntegrable (fun s : ℝ ↦
        ω x₀ * spiralPolarRadDeriv r s (spiralPolarAngle r z)) volume ρ₀ ‖z‖ := by
      rw [intervalIntegrable_iff]
      exact (integrableOn_const measure_Ioc_lt_top.ne :
        IntegrableOn (fun _ : ℝ ↦ ‖ω x₀‖ * M_θ) (uIoc ρ₀ ‖z‖) volume).mono'
        (aestronglyMeasurable_const.mul
          (measurable_spiralPolarRadDeriv r (spiralPolarAngle r z)).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (hrad_le s ((lt_min hρ₀_pos hρ_pos).trans_le (Set.uIoc_subset_uIcc hs).1).le _)
              (norm_nonneg _))
    have h3 : IntervalIntegrable
        (fun ψ : ℝ ↦ ω (spiralPolar r ρ₀ ψ) * (Complex.I * spiralPolar r ρ₀ ψ))
        volume φ₀ (spiralPolarAngle r z) := by
      have hsub_u : uIcc φ₀ (spiralPolarAngle r z) ⊆ Ioo (0 : ℝ) (2 * Real.pi) :=
        uIcc_subset_Ioo_of_mem hφ₀_ioo hφ_ioo
      exact ((hω.continuousOn.comp ((continuous_spiralPolar r).comp
        (continuous_const.prodMk continuous_id)).continuousOn
        fun ψ hψ ↦ (bijOn_spiralPolar r).mapsTo (x := (ρ₀, ψ)) ⟨hρ₀_pos, hsub_u hψ⟩).mul
        (continuousOn_const.mul ((continuous_spiralPolar r).comp
          (continuous_const.prodMk continuous_id)).continuousOn)).intervalIntegrable (μ := volume)
    have h4 : IntervalIntegrable (fun ψ : ℝ ↦ ω x₀ * (Complex.I * spiralPolar r ρ₀ ψ))
        volume φ₀ (spiralPolarAngle r z) :=
      (continuous_const.mul (continuous_const.mul ((continuous_spiralPolar r).comp
        (continuous_const.prodMk continuous_id)))).intervalIntegrable φ₀ (spiralPolarAngle r z)
    have hsub1 : (∫ s in ρ₀..‖z‖,
        (ω (spiralPolar r s (spiralPolarAngle r z)) - ω x₀) *
          spiralPolarRadDeriv r s (spiralPolarAngle r z)) =
        (∫ s in ρ₀..‖z‖,
          ω (spiralPolar r s (spiralPolarAngle r z)) *
            spiralPolarRadDeriv r s (spiralPolarAngle r z)) -
        ∫ s in ρ₀..‖z‖, ω x₀ * spiralPolarRadDeriv r s (spiralPolarAngle r z) := by
      simp_rw [sub_mul]; exact intervalIntegral.integral_sub h1 h2
    have hsub2 : (∫ ψ in φ₀..(spiralPolarAngle r z),
        (ω (spiralPolar r ρ₀ ψ) - ω x₀) * (Complex.I * spiralPolar r ρ₀ ψ)) =
        (∫ ψ in φ₀..(spiralPolarAngle r z),
          ω (spiralPolar r ρ₀ ψ) * (Complex.I * spiralPolar r ρ₀ ψ)) -
        ∫ ψ in φ₀..(spiralPolarAngle r z), ω x₀ * (Complex.I * spiralPolar r ρ₀ ψ) := by
      simp_rw [sub_mul]; exact intervalIntegral.integral_sub h3 h4
    rw [hsub, hsub1, hsub2, hrad_id, hang_id]
    ring
  have hE1 : ‖∫ s in ρ₀..‖z‖,
      (ω (spiralPolar r s (spiralPolarAngle r z)) - ω x₀) *
        spiralPolarRadDeriv r s (spiralPolarAngle r z)‖ ≤ ε' * M_θ * ‖z - x₀‖ := by
    have hbd : ∀ s ∈ uIoc ρ₀ ‖z‖,
        ‖(ω (spiralPolar r s (spiralPolarAngle r z)) - ω x₀) *
          spiralPolarRadDeriv r s (spiralPolarAngle r z)‖ ≤ ε' * M_θ := fun s hs ↦ by
      have hs_u := Set.uIoc_subset_uIcc hs
      have hs_dist : |s - ρ₀| ≤ |‖z‖ - ρ₀| := by
        rcases le_total ρ₀ ‖z‖ with hle | hle
        · rw [uIcc_of_le hle] at hs_u
          rw [abs_of_nonneg (sub_nonneg.mpr hs_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          exact sub_le_sub_right hs_u.2 ρ₀
        · rw [uIcc_comm, uIcc_of_le hle] at hs_u
          rw [abs_of_nonpos (sub_nonpos.mpr hs_u.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hs_u.1]
      have hp_dist : dist (s, spiralPolarAngle r z) (ρ₀, φ₀) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_le_of_lt hs_dist (lt_trans hdist_norm (half_lt_self hδ₂_pos)),
          lt_trans hdist_ang (half_lt_self hδ₂_pos)⟩
      have hω_le : ‖ω (spiralPolar r s (spiralPolarAngle r z)) - ω x₀‖ ≤ ε' := by
        have h1 := hδ₂ hp_dist
        dsimp only at h1
        rw [hp_x₀] at h1
        rw [← dist_eq_norm]; exact (hδ₁ h1).le
      rw [norm_mul]
      exact mul_le_mul hω_le
        (hrad_le s ((lt_min hρ₀_pos hρ_pos).trans_le hs_u.1).le _) (norm_nonneg _) hε'.le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z x₀) (by positivity))
  have hE2 : ‖∫ ψ in φ₀..(spiralPolarAngle r z),
      (ω (spiralPolar r ρ₀ ψ) - ω x₀) * (Complex.I * spiralPolar r ρ₀ ψ)‖ ≤
      ε' * (ρ₀ + 1) * (max C_φ 0 * ‖z - x₀‖) := by
    have hbd : ∀ ψ ∈ uIoc φ₀ (spiralPolarAngle r z),
        ‖(ω (spiralPolar r ρ₀ ψ) - ω x₀) * (Complex.I * spiralPolar r ρ₀ ψ)‖ ≤ ε' * (ρ₀ + 1) :=
      fun ψ hψ ↦ by
        have hψ_u := Set.uIoc_subset_uIcc hψ
        have hψ_dist : |ψ - φ₀| ≤ |spiralPolarAngle r z - φ₀| := by
          rcases le_total φ₀ (spiralPolarAngle r z) with hle | hle
          · rw [uIcc_of_le hle] at hψ_u
            rw [abs_of_nonneg (sub_nonneg.mpr hψ_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            exact sub_le_sub_right hψ_u.2 φ₀
          · rw [uIcc_comm, uIcc_of_le hle] at hψ_u
            rw [abs_of_nonpos (sub_nonpos.mpr hψ_u.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hψ_u.1]
        have hp_dist : dist (ρ₀, ψ) (ρ₀, φ₀) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simp [hδ₂_pos],
            lt_of_le_of_lt hψ_dist (lt_trans hdist_ang (half_lt_self hδ₂_pos))⟩
        have hω_le : ‖ω (spiralPolar r ρ₀ ψ) - ω x₀‖ ≤ ε' := by
          have h1 := hδ₂ hp_dist
          dsimp only at h1
          rw [hp_x₀] at h1
          rw [← dist_eq_norm]; exact (hδ₁ h1).le
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_spiralPolar r hρ₀_pos.le ψ]
        exact mul_le_mul hω_le (by linarith) (norm_nonneg _) hε'.le
    have hlip_z : |spiralPolarAngle r z - φ₀| ≤ max C_φ 0 * ‖z - x₀‖ := by
      rw [← Real.norm_eq_abs]
      exact hz_lip.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
      (mul_le_mul_of_nonneg_left hlip_z (by positivity))
  rw [smul_eq_mul, mul_comm (z - x₀)]
  change ‖abelPrimitive c r i z - abelPrimitive c r i x₀ - ω x₀ * (z - x₀)‖ ≤ ε * ‖z - x₀‖
  rw [hdiff_split]
  calc ‖(∫ s in ρ₀..‖z‖,
          (ω (spiralPolar r s (spiralPolarAngle r z)) - ω x₀) *
            spiralPolarRadDeriv r s (spiralPolarAngle r z)) +
        (∫ ψ in φ₀..(spiralPolarAngle r z),
          (ω (spiralPolar r ρ₀ ψ) - ω x₀) * (Complex.I * spiralPolar r ρ₀ ψ))‖
      ≤ ε' * M_θ * ‖z - x₀‖ + ε' * (ρ₀ + 1) * (max C_φ 0 * ‖z - x₀‖) :=
        (norm_add_le _ _).trans (add_le_add hE1 hE2)
    _ = ε' * C_tot * ‖z - x₀‖ := by dsimp only [C_tot]; ring
    _ = ε * ‖z - x₀‖ := by dsimp only [ε']; rw [div_mul_cancel₀ _ hC_tot_pos.ne']

/-- Holomorphicity of `abelPrimitive c r i` on the slit plane `Set.univ \ spiralSlit r`. -/
theorem differentiableOn_abelPrimitive {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) :
    DifferentiableOn ℂ (abelPrimitive c r i) (Set.univ \ spiralSlit r) :=
  fun _ hx ↦ DifferentiableAt.differentiableWithinAt
    (hasDerivAt_abelPrimitive hc hr i hx.2).differentiableAt

/-- Global bound on `‖abelPrimitive c r i x‖` via the `L¹(0, ∞)` radial dominator `B`. -/
theorem abelPrimitive_norm_le {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi (0 : ℝ)) volume ∧ (∀ s, 0 ≤ B s) ∧
      ∀ x ∉ spiralSlit r, ‖abelPrimitive c r i x‖ ≤ ∫ s in Ioi ‖x‖, B s := by
  obtain ⟨B, hB_int, hB_nn, hB_in, _⟩ := exists_radial_dominator hc hr i
  refine ⟨B, hB_int, hB_nn, fun x hx ↦ ?_⟩
  have hx_ne : x ≠ 0 := fun h ↦ hx ((mem_spiralSlit_iff r x).mpr (Or.inl h))
  have hρ : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hφ : spiralPolarAngle r x ∈ Ioo (0 : ℝ) (2 * Real.pi) := spiralPolarAngle_mem_Ioo r hx
  rw [abelPrimitive_def, norm_neg]
  refine norm_integral_le_of_norm_le (hB_int.mono_set (Ioi_subset_Ioi hρ.le)) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
    (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
  exact hB_in s hs0 hav _ hφ

/-- Asymptotic `O(‖x‖^{-1/2})` decay of `abelPrimitive c r i x` as `‖x‖ → ∞`. -/
theorem abelPrimitive_norm_le_atInfinity {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) :
    ∃ R₀ K : ℝ, 0 < R₀ ∧ 0 ≤ K ∧
      ∀ x ∉ spiralSlit r, R₀ < ‖x‖ → ‖abelPrimitive c r i x‖ ≤ K * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨_, M_θ, _, hM_θ_ge, _, hrad_le⟩ := norm_spiralPolarRadDeriv_le hr
  have hM_pos : 0 < M_θ := by linarith
  have hC_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set R₀ := 2 * ‖r (Fin.last (2 * g))‖ + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg (r (Fin.last (2 * g)))]
  set C_inf := M_θ * (2 : ℝ) ^ ((2 * g + 1 : ℝ) / 2) / Real.sqrt ‖c‖
  refine ⟨R₀, 2 * C_inf, hR₀_pos, by positivity, fun x hx hxR ↦ ?_⟩
  have hρ : 0 < ‖x‖ := hR₀_pos.trans hxR
  have hφ : spiralPolarAngle r x ∈ Ioo (0 : ℝ) (2 * Real.pi) := spiralPolarAngle_mem_Ioo r hx
  rw [abelPrimitive_def, norm_neg]
  have hint_rpow : IntegrableOn (fun s : ℝ ↦ C_inf * s ^ (-(3 / 2 : ℝ))) (Ioi ‖x‖) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hρ).const_mul C_inf
  have hle : ‖∫ s in Ioi ‖x‖,
      (spiralPolar r s (spiralPolarAngle r x)) ^ i.val /
        spiralSqrt c r (spiralPolar r s (spiralPolarAngle r x)) *
        spiralPolarRadDeriv r s (spiralPolarAngle r x)‖ ≤
      ∫ s in Ioi ‖x‖, C_inf * s ^ (-(3 / 2 : ℝ)) := by
    refine norm_integral_le_of_norm_le hint_rpow ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_R₀ : R₀ < s := hxR.trans hs
    have hs_pos : 0 < s := hR₀_pos.trans hs_R₀
    have hsqrt_ge := norm_spiralSqrt_ge_of_large hc hr hs_R₀ hφ
    have hpow : s ^ i.val ≤ s ^ ((g : ℝ) - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by dsimp [R₀] at hs_R₀; linarith [norm_nonneg (r (Fin.last (2 * g)))])
        (by have := i.isLt; exact_mod_cast (by omega : (i.val : ℤ) ≤ (g : ℤ) - 1))
    rw [div_mul_eq_mul_div, norm_div]
    calc ‖(spiralPolar r s (spiralPolarAngle r x)) ^ i.val *
            spiralPolarRadDeriv r s (spiralPolarAngle r x)‖ /
          ‖spiralSqrt c r (spiralPolar r s (spiralPolarAngle r x))‖
        ≤ s ^ ((g : ℝ) - 1) * M_θ / (Real.sqrt ‖c‖ * (s / 2) ^ ((2 * g + 1 : ℝ) / 2)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hsqrt_ge
          rw [norm_mul, norm_pow, norm_spiralPolar r hs_pos.le (spiralPolarAngle r x)]
          exact mul_le_mul hpow (hrad_le s hs_pos.le _) (norm_nonneg _) (by positivity)
      _ = C_inf * (s ^ ((g : ℝ) - 1) / s ^ ((2 * g + 1 : ℝ) / 2)) := by
          dsimp only [C_inf]; rw [Real.div_rpow hs_pos.le (by positivity)]
          field_simp [(Real.sqrt_pos.mpr hC_pos).ne']
      _ = C_inf * s ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_sub hs_pos]; congr 2; ring
  have heval : (∫ s in Ioi ‖x‖, C_inf * s ^ (-(3 / 2 : ℝ))) = 2 * C_inf * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hρ]
    norm_num; ring
  exact hle.trans_eq heval

/-- Upper-edge slit limit
`lim_{ε → 0⁺} abelPrimitive c r i (spiralPolar r ρ ε) = abelPrimitivePlus c r i ρ`. -/
theorem tendsto_abelPrimitive_abelPrimitivePlus {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ abelPrimitive c r i (spiralPolar r ρ ε))
      (𝓝[>] 0) (𝓝 (abelPrimitivePlus c r i ρ)) := by
  obtain ⟨B, hB_int, _, hB_in, _⟩ := exists_radial_dominator hc hr i
  have hrew : (fun ε : ℝ ↦ abelPrimitive c r i (spiralPolar r ρ ε)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ -∫ s in Ioi ρ,
        (spiralPolar r s ε) ^ i.val / spiralSqrt c r (spiralPolar r s ε) *
          spiralPolarRadDeriv r s ε := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
    exact abelPrimitive_spiralPolar c r i hρ hε
  rw [tendsto_congr' hrew, abelPrimitivePlus_def]
  refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence B
    (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)) fun ε hε ↦
      (integrableOn_abelRadial hc hr i hρ hε).aestronglyMeasurable)
    (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)) fun ε hε ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
        (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
      exact hB_in s hs0 hav ε hε)
    (hB_int.mono_set (Ioi_subset_Ioi hρ.le)) ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
    (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
  have hcont_p : Continuous fun ε : ℝ ↦ spiralPolar r s ε :=
    (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
  have hcont_pr : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s ε :=
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add continuous_id))).cexp)
  exact (((hcont_p.pow i.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
    (tendsto_spiralSqrt_spiralSqrtPlus hc hr hs0 hav)
    (spiralSqrtPlus_ne_zero hc hr hs0)).mul
    (hcont_pr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Lower-edge slit limit
`lim_{ε → 0⁺} abelPrimitive c r i (spiralPolar r ρ (2π - ε)) = abelPrimitiveMinus c r i ρ`. -/
theorem tendsto_abelPrimitive_abelPrimitiveMinus {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ε : ℝ ↦ abelPrimitive c r i (spiralPolar r ρ (2 * Real.pi - ε)))
      (𝓝[>] 0) (𝓝 (abelPrimitiveMinus c r i ρ)) := by
  obtain ⟨B, hB_int, _, hB_in, _⟩ := exists_radial_dominator hc hr i
  have hrew : (fun ε : ℝ ↦ abelPrimitive c r i (spiralPolar r ρ (2 * Real.pi - ε))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ -∫ s in Ioi ρ,
        (spiralPolar r s (2 * Real.pi - ε)) ^ i.val /
          spiralSqrt c r (spiralPolar r s (2 * Real.pi - ε)) *
          spiralPolarRadDeriv r s (2 * Real.pi - ε) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with ε hε
    exact abelPrimitive_spiralPolar c r i hρ ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [tendsto_congr' hrew, abelPrimitiveMinus_def]
  refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence B
    (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)) fun ε hε ↦
      (integrableOn_abelRadial hc hr i hρ
        ⟨by linarith [hε.2], by linarith [hε.1]⟩).aestronglyMeasurable)
    (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)) fun ε hε ↦ by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
        (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
      exact hB_in s hs0 hav (2 * Real.pi - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩)
    (hB_int.mono_set (Ioi_subset_Ioi hρ.le)) ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
    (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
  have hcont_p : Continuous fun ε : ℝ ↦ spiralPolar r s (2 * Real.pi - ε) :=
    (continuous_spiralPolar r).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hcont_pr : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε) :=
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.sub continuous_id)))).cexp)
  have hp2 : Tendsto (fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ i.val) (𝓝[>] 0)
      (𝓝 ((spiralPolar r s 0) ^ i.val)) := by
    have hc2 : Continuous fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ i.val :=
      (hcont_p.pow i.val)
    simpa only [sub_zero, spiralPolar_two_pi] using
      (hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpr2 : Tendsto (fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε)) (𝓝[>] 0)
      (𝓝 (spiralPolarRadDeriv r s 0)) := by
    simpa only [sub_zero, spiralPolarRadDeriv_two_pi] using
      (hcont_pr.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact (hp2.div (tendsto_spiralSqrt_spiralSqrtMinus hc hr hs0 hav)
    (spiralSqrtMinus_ne_zero hc hr hs0)).mul hpr2

private lemma integrableOn_abelRadial_bd {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun s : ℝ ↦
        (spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0)
      (Ioi ρ) volume ∧
    IntegrableOn (fun s : ℝ ↦
        (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0)
      (Ioi ρ) volume := by
  obtain ⟨B, hB_int, _, _, hB_bd⟩ := exists_radial_dominator hc hr i
  let ω : ℂ → ℂ := fun x ↦ x ^ i.val / spiralSqrt c r x
  have hω : DifferentiableOn ℂ ω (Set.univ \ spiralSlit r) := differentiableOn_abelForm hc hr i
  have hcont_p : ∀ s : ℝ, Continuous fun ε : ℝ ↦ spiralPolar r s ε := fun s ↦
    (continuous_spiralPolar r).comp (continuous_const.prodMk continuous_id)
  have hcont_pr : ∀ s : ℝ, Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s ε := fun s ↦
    continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add continuous_id))).cexp)
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n : ℕ ↦ mem_Ioi.mpr (by positivity))
  constructor
  · let seqP : ℕ → ℝ → ℂ := fun n s ↦
      ω (spiralPolar r s (n + 1 : ℝ)⁻¹) * spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
        (spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0)
        (volume.restrict (Ioi ρ)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := seqP) (fun n : ℕ ↦ ?_) ?_
      · have h1 : (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by positivity, lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith))
            (by linarith [Real.two_le_pi])⟩
        have hcm : ContinuousOn (fun s ↦ ω (spiralPolar r s (n + 1 : ℝ)⁻¹)) (Ioi ρ) :=
          hω.continuousOn.comp ((continuous_spiralPolar r).comp
            (continuous_id.prodMk continuous_const)).continuousOn
            fun s hs ↦ (bijOn_spiralPolar r).mapsTo (x := (s, (n + 1 : ℝ)⁻¹)) ⟨hρ.trans hs, h1⟩
        exact (hcm.aestronglyMeasurable measurableSet_Ioi).mul
          ((measurable_spiralPolarRadDeriv r (n + 1 : ℝ)⁻¹).aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (Ioi_subset_Ioi hρ.le) le_rfl))
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
          (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
        have hp0 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (n + 1 : ℝ)⁻¹) ^ i.val) atTop
            (𝓝 ((spiralPolar r s 0) ^ i.val)) :=
          (((hcont_p s).pow i.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht
        have hpr0 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (n + 1 : ℝ)⁻¹) atTop
            (𝓝 (spiralPolarRadDeriv r s 0)) :=
          ((hcont_pr s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp ht
        exact (hp0.div ((tendsto_spiralSqrt_spiralSqrtPlus hc hr hs0 hav).comp ht)
          (spiralSqrtPlus_ne_zero hc hr hs0)).mul hpr0
    refine (hB_int.mono_set (Ioi_subset_Ioi hρ.le)).mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
      (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
    exact (hB_bd s hs0 hav).1
  · let seqM : ℕ → ℝ → ℂ := fun n s ↦
      ω (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) *
        spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
        (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0)
        (volume.restrict (Ioi ρ)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := seqM) (fun n : ℕ ↦ ?_) ?_
      · have h1 : (n + 1 : ℝ)⁻¹ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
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
          ((measurable_spiralPolarRadDeriv r
            (2 * Real.pi - (n + 1 : ℝ)⁻¹)).aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (Ioi_subset_Ioi hρ.le) le_rfl))
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
          (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
        have hp2 : Tendsto (fun n : ℕ ↦ (spiralPolar r s (2 * Real.pi - (n + 1 : ℝ)⁻¹)) ^ i.val)
            atTop (𝓝 ((spiralPolar r s 0) ^ i.val)) := by
          have hc2 : Continuous fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ i.val :=
            ((hcont_p s).pow i.val).comp (continuous_const.sub continuous_id)
          have hlim2 : Tendsto (fun ε : ℝ ↦ (spiralPolar r s (2 * Real.pi - ε)) ^ i.val) (𝓝[>] 0)
              (𝓝 ((spiralPolar r s 0) ^ i.val)) := by
            simpa only [sub_zero, spiralPolar_two_pi] using
              (hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          exact hlim2.comp ht
        have hpr2 : Tendsto (fun n : ℕ ↦ spiralPolarRadDeriv r s (2 * Real.pi - (n + 1 : ℝ)⁻¹))
            atTop (𝓝 (spiralPolarRadDeriv r s 0)) := by
          have hc2 : Continuous fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε) :=
            (hcont_pr s).comp (continuous_const.sub continuous_id)
          have hlim2 : Tendsto (fun ε : ℝ ↦ spiralPolarRadDeriv r s (2 * Real.pi - ε)) (𝓝[>] 0)
              (𝓝 (spiralPolarRadDeriv r s 0)) := by
            simpa only [sub_zero, spiralPolarRadDeriv_two_pi] using
              (hc2.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          exact hlim2.comp ht
        exact (hp2.div ((tendsto_spiralSqrt_spiralSqrtMinus hc hr hs0 hav).comp ht)
          (spiralSqrtMinus_ne_zero hc hr hs0)).mul hpr2
    refine (hB_int.mono_set (Ioi_subset_Ioi hρ.le)).mono' hmeas ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hρ.le)
      (ae_Ioi_avoid_branch_norm r)] with s ⟨hs0, hav⟩
    exact (hB_bd s hs0 hav).2

/-- **Outer-ray jump relation**: for `ρ > ‖r (Fin.last (2 * g))‖`,
`abelPrimitivePlus c r i ρ + abelPrimitiveMinus c r i ρ = 0`. -/
theorem abelPrimitivePlus_add_abelPrimitiveMinus_ray {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i : Fin g)
    {ρ : ℝ} (hρ : ‖r (Fin.last (2 * g))‖ < ρ) :
    abelPrimitivePlus c r i ρ + abelPrimitiveMinus c r i ρ = 0 := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have hint := integrableOn_abelRadial_bd hc hr i hρ0
  rw [abelPrimitivePlus_def, abelPrimitiveMinus_def, ← neg_add, neg_eq_zero,
    ← integral_add hint.1 hint.2]
  refine setIntegral_eq_zero_of_forall_eq_zero (μ := volume) fun s (hs : s ∈ Ioi ρ) ↦ ?_
  rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray hc hr (hρ.trans hs)]
  ring

/-- **Odd-cut jump relation**: on the `m`-th odd spiral segment
`ρ ∈ (‖r (2m + 1)‖, ‖r (2m + 2)‖)`, the jump across the slit equals `periodA c r i m`. -/
theorem abelPrimitiveMinus_sub_abelPrimitivePlus_odd {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g)
    {ρ : ℝ} (hρ : ρ ∈ Ioo ‖r ⟨2 * m.val + 1, by omega⟩‖ ‖r ⟨2 * m.val + 2, by omega⟩‖) :
    abelPrimitiveMinus c r i ρ - abelPrimitivePlus c r i ρ = periodA c r i m := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ.1
  have htel := slitPlane_cauchy_telescoping hc hr i (F := fun _ ↦ (1 : ℂ))
    (differentiableOn_const (c := (1 : ℂ))) zero_le_one (fun _ _ ↦ by simp)
    (FPlus := fun _ ↦ 1) (FMinus := fun _ ↦ 1)
    (fun _ _ _ ↦ tendsto_const_nhds) (fun _ _ _ ↦ tendsto_const_nhds)
  let J : ℝ → ℂ := fun s ↦
    ((1 : ℂ) * ((spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s) -
      (1 : ℂ) * ((spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s)) *
      spiralPolarRadDeriv r s 0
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
  have hA_eq : periodA c r i m = ∫ s in Ioo (0 : ℝ) ρ, J s := by
    rw [periodA_eq_circleIntegral hc hr i m hρ.1 hρ.2]
    simpa only [periodA_apply, one_mul, J] using htel.2.1 ρ hρ0
  have hint := integrableOn_abelRadial_bd hc hr i hρ0
  have hjump_eq :
      abelPrimitiveMinus c r i ρ - abelPrimitivePlus c r i ρ = -(∫ s in Ioi ρ, J s) := by
    rw [abelPrimitiveMinus_def, abelPrimitivePlus_def, sub_neg_eq_add, neg_add_eq_sub,
      ← integral_sub hint.1 hint.2, ← integral_neg]
    congr 1; ext s; dsimp only [J]; ring
  rw [hjump_eq, hA_eq]
  exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact htot)

/-- **Even-cut jump relation**: on the `m`-th even spiral segment
`ρ ∈ (‖r (2m)‖, ‖r (2m + 1)‖)`, the sum `abelPrimitivePlus c r i ρ + abelPrimitiveMinus c r i ρ`
equals `∑ k : Fin g with m ≤ k, periodB c r i k`. -/
theorem abelPrimitivePlus_add_abelPrimitiveMinus_even {g : ℕ} {c : ℂ} (hc : c ≠ 0)
    {r : Fin (2 * g + 1) → ℂ} (hr : IsOrderedModuli r) (i m : Fin g)
    {ρ : ℝ} (hρ : ρ ∈ Ioo ‖r ⟨2 * m.val, by omega⟩‖ ‖r ⟨2 * m.val + 1, by omega⟩‖) :
    abelPrimitivePlus c r i ρ + abelPrimitiveMinus c r i ρ =
      ∑ k : Fin g with m ≤ k, periodB c r i k := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ.1
  let fP : ℝ → ℂ := fun s ↦
    (spiralPolar r s 0) ^ i.val / spiralSqrtPlus c r s * spiralPolarRadDeriv r s 0
  let fM : ℝ → ℂ := fun s ↦
    (spiralPolar r s 0) ^ i.val / spiralSqrtMinus c r s * spiralPolarRadDeriv r s 0
  have hint := integrableOn_abelRadial_bd hc hr i hρ0
  have hsum : abelPrimitivePlus c r i ρ + abelPrimitiveMinus c r i ρ =
      -∫ s in Ioi ρ, (fP s + fM s) := by
    rw [abelPrimitivePlus_def, abelPrimitiveMinus_def, ← neg_add, integral_add hint.1 hint.2]
  rw [hsum]
  let G : ℝ → ℂ := (Ioi ρ).indicator (fun s ↦ fP s + fM s)
  have hG_int : IntegrableOn G (Ioi (0 : ℝ)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr (hint.1.add hint.2)).integrableOn
  have hrew_G : (∫ s in Ioi ρ, (fP s + fM s)) = ∫ s in Ioi (0 : ℝ), G s := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_eq_right.mpr (Ioi_subset_Ioi hρ0.le)]
  rw [hrew_G, integral_Ioi_split_branchRadii hr hG_int]
  have h0_zero : (∫ s in Ioo (0 : ℝ) ‖r 0‖, G s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
    have hle := hr.monotone (Fin.zero_le (⟨2 * m.val, by omega⟩ : Fin (2 * g + 1)))
    linarith [hs.2, hρ.1, mem_Ioi.mp h]
  have htail_zero : (∫ s in Ioi ‖r (Fin.last (2 * g))‖, G s) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_gt : ‖r (Fin.last (2 * g))‖ < s := hs
    dsimp only [G]
    rw [Set.indicator_of_mem (show s ∈ Ioi ρ from hρ.2.trans
      ((hr.monotone (Fin.le_last (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)))).trans_lt hs_gt))]
    dsimp only [fP, fM]
    rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_ray hc hr hs_gt]
    ring
  rw [h0_zero, htail_zero, zero_add, add_zero, sum_fin_two_mul]
  have heven_zero : (∑ j : Fin g, ∫ s in Ioo ‖r (⟨2 * j.val, by omega⟩ : Fin (2 * g)).castSucc‖
      ‖r (⟨2 * j.val, by omega⟩ : Fin (2 * g)).succ‖, G s) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    by_cases hsm : s ∈ Ioi ρ
    · dsimp only [G]; rw [Set.indicator_of_mem hsm]
      have hje : s ∈ Ioo ‖r ⟨2 * j.val, by omega⟩‖ ‖r ⟨2 * j.val + 1, by omega⟩‖ := hs
      dsimp only [fP, fM]
      rw [spiralSqrtMinus_eq_neg_spiralSqrtPlus_even hc hr j hje]
      ring
    · exact Set.indicator_of_notMem hsm _
  rw [heven_zero, zero_add, ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let k : Fin (2 * g) := ⟨2 * j.val + 1, by omega⟩
  by_cases hmj : m ≤ j
  · simp only [hmj, ↓reduceIte]
    have hsub : Ioo ‖r k.castSucc‖ ‖r k.succ‖ ⊆ Ioi ρ := fun s hs ↦ by
      have hle := hr.monotone (show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * g + 1)) ≤
        ⟨2 * j.val + 1, by omega⟩ from by change 2 * m.val + 1 ≤ 2 * j.val + 1; omega)
      exact (hρ.2.trans_le hle).trans hs.1
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ Set.indicator_of_mem (hsub hs) _,
      integral_Ioo_branch_eq_unit hr k, periodB_apply,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hs_pos : 0 < (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ := by
      have hlt : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
      nlinarith [norm_nonneg (r k.castSucc), ht.1, ht.2]
    have hav : ∀ l : Fin (2 * g + 1), ‖r l‖ ≠ (1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖ := by
      have hlt : ‖r k.castSucc‖ < ‖r k.succ‖ := hr Fin.castSucc_lt_succ
      intro l hl
      by_cases hle : l.val ≤ 2 * j.val + 1
      · have := hr.monotone (show l ≤ k.castSucc from hle); nlinarith [ht.1, ht.2]
      · have := hr.monotone (show k.succ ≤ l from by
          change 2 * j.val + 2 ≤ l.val; omega); nlinarith [ht.1, ht.2]
    have hnot : spiralPolar r ((1 - t) * ‖r k.castSucc‖ + t * ‖r k.succ‖) 0 ∉
        spiralBranchCuts r := by
      rw [spiralPolar_seg_eq hr k (Ioo_subset_Icc_self ht)]
      exact notMem_spiralBranchCuts_of_norm_mem_Ioo hr j (norm_spiralSeg_mem_Ioo hr k ht)
    have hbd := spiralSqrt_bd_eq_of_notMem hc hr hs_pos hav hnot
    dsimp only [fP, fM]
    rw [hbd.1, hbd.2, spiralPolar_seg_eq hr k (Ioo_subset_Icc_self ht)]
    have hseg := spiralPolarRadDeriv_seg_eq hr k ht
    linear_combination (-(2 * ((spiralSeg r k t) ^ i.val /
      spiralSqrt c r (spiralSeg r k t)))) * hseg
  · simp only [hmj, ↓reduceIte]
    refine neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      Set.indicator_of_notMem (fun h ↦ ?_) _)
    have hs2 : s < ‖r ⟨2 * j.val + 2, by omega⟩‖ := hs.2
    have hle := hr.monotone (show (⟨2 * j.val + 2, by omega⟩ : Fin (2 * g + 1)) ≤
      ⟨2 * m.val, by omega⟩ from by
        change 2 * j.val + 2 ≤ 2 * m.val
        have : j.val < m.val := not_le.mp hmj; omega)
    linarith [hs2, hρ.1, mem_Ioi.mp h, hle]

end AbelianPrimitives

end Hyperelliptic

end
