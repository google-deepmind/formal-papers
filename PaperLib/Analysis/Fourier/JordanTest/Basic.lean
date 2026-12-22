module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.SpecialFunctions.SineIntegral

/-!
# Local Bounded Variation, Cumulative Variation Continuity, and the Bonnet–Dirichlet Estimate

This module develops the real-variable bounded-variation and oscillatory-integral foundations for
the Dirichlet–Jordan theory of Fourier series:
1. strict right and left limits `Function.rightLim` and `Function.leftLim` for functions of local
   bounded variation on `[x₀ - δ, x₀ + δ]` (`0 < δ`) into complete extended pseudometric spaces,
   together with real/complex coordinate compatibility and multiplication by continuous weights;
2. right-hand vanishing of subinterval variation under right-continuity, continuity and uniform
   continuity of the cumulative variation `y ↦ (eVariationOn f (Set.Icc a y)).toReal` for
   continuous functions of bounded variation on `[a, b]`, and the resulting uniform subinterval
   variation modulus;
3. standard regularity sufficient conditions for continuity and bounded variation on `[a, b]`
   (absolute continuity, Lipschitz continuity, `C¹` regularity, finite-partition glueing, and
   piecewise `C¹` regularity), single-point modification stability, and the punctured
   differentiability criterion for local bounded variation around a possibly discontinuous point;
4. the **Bonnet–Dirichlet oscillatory integral bound**
   `‖∫ t in 0..η, (Real.sin (ω * t) / t) • g t‖ ≤ (π + 4) * (‖g 0‖ + Var_{[0, η]}(g))`
   for Banach-space-valued functions `g` of bounded variation on `[0, η]`, uniform in `ω : ℝ` and
   `η > 0`.

## Main declarations

* `BoundedVariationOn.tendsto_rightLim_of_Icc`, `BoundedVariationOn.tendsto_leftLim_of_Icc`,
  `BoundedVariationOn.ofReal_comp`, `BoundedVariationOn.re_comp`, `BoundedVariationOn.im_comp`,
  `BoundedVariationOn.rightLim_ofReal_of_Icc`, `BoundedVariationOn.leftLim_ofReal_of_Icc`,
  `BoundedVariationOn.re_rightLim_of_Icc`, `BoundedVariationOn.im_rightLim_of_Icc`,
  `BoundedVariationOn.re_leftLim_of_Icc`, `BoundedVariationOn.im_leftLim_of_Icc`,
  `BoundedVariationOn.rightLim_mul_of_continuousAt_of_Icc`,
  `BoundedVariationOn.leftLim_mul_of_continuousAt_of_Icc`: local one-sided limits and coordinate /
  product compatibility.
* `BoundedVariationOn.tendsto_toReal_eVariationOn_Icc_zero_right`,
  `BoundedVariationOn.continuousOn_toReal_eVariationOn_Icc`,
  `BoundedVariationOn.uniformContinuousOn_toReal_eVariationOn_Icc`,
  `BoundedVariationOn.exists_delta_toReal_eVariationOn_Icc_lt`: right-hand vanishing, continuity,
  and uniform subinterval modulus of cumulative variation.
* `AbsolutelyContinuousOnInterval.continuousOn_and_boundedVariationOn_Icc`,
  `LipschitzOnWith.eVariationOn_Icc_le`,
  `LipschitzOnWith.continuousOn_and_boundedVariationOn_Icc`,
  `ContDiffOn.continuousOn_and_boundedVariationOn_Icc`,
  `BoundedVariationOn.of_partition_Icc`,
  `BoundedVariationOn.continuousOn_and_of_piecewise_contDiffOn_Icc`,
  `BoundedVariationOn.of_eqOn_compl_singleton`,
  `BoundedVariationOn.exists_Icc_of_punctured_differentiableAt`: regularity criteria and
  single-point / punctured-neighborhood stability for bounded variation.
* `MeasureTheory.intervalIntegrable_sin_mul_div_smul_of_boundedVariationOn`,
  `MeasureTheory.norm_integral_sin_mul_div_smul_le_of_boundedVariationOn`,
  `MeasureTheory.norm_integral_sin_mul_div_smul_le_of_boundedVariationOn_of_zero`,
  `MeasureTheory.abs_integral_mul_sin_div_le_of_boundedVariationOn`,
  `MeasureTheory.abs_integral_mul_sin_div_le_of_boundedVariationOn_of_zero`: the Bonnet–Dirichlet
  oscillatory integral bound.

## References

* Rodrigo López Pouso, *Fourier series for nonperiodic functions*, arXiv:2307.12611 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Finset NNReal Topology

private lemma eVariationOn_Icc_add_Icc {α M : Type*} [LinearOrder α] [PseudoEMetricSpace M]
    (f : α → M) {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)

namespace BoundedVariationOn

/-! ### 1. Local One-Sided Limits and Coordinate / Product Compatibility -/

section OneSidedLimits

/-- If `f : ℝ → M` into a complete extended pseudometric space has bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`), then `f` converges to `Function.rightLim f x₀` along `𝓝[>] x₀`. -/
theorem tendsto_rightLim_of_Icc {M : Type*} [PseudoEMetricSpace M] [CompleteSpace M]
    {f : ℝ → M} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto f (𝓝[>] x₀) (𝓝 (Function.rightLim f x₀)) := by
  apply tendsto_rightLim_of_tendsto
  obtain ⟨l, hl⟩ := hf.exists_tendsto_right x₀
  have hmem : Icc (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀ :=
    Icc_mem_nhds (show x₀ - δ < x₀ by linarith) (show x₀ < x₀ + δ by linarith)
  have hnhds : 𝓝[Icc (x₀ - δ) (x₀ + δ) ∩ Ioi x₀] x₀ = 𝓝[>] x₀ :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)
  exact ⟨l, hnhds ▸ hl⟩

/-- If `f : ℝ → M` into a complete extended pseudometric space has bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`), then `f` converges to `Function.leftLim f x₀` along `𝓝[<] x₀`. -/
theorem tendsto_leftLim_of_Icc {M : Type*} [PseudoEMetricSpace M] [CompleteSpace M]
    {f : ℝ → M} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto f (𝓝[<] x₀) (𝓝 (Function.leftLim f x₀)) := by
  apply tendsto_leftLim_of_tendsto
  obtain ⟨l, hl⟩ := hf.exists_tendsto_left x₀
  have hmem : Icc (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀ :=
    Icc_mem_nhds (show x₀ - δ < x₀ by linarith) (show x₀ < x₀ + δ by linarith)
  have hnhds : 𝓝[Icc (x₀ - δ) (x₀ + δ) ∩ Iio x₀] x₀ = 𝓝[<] x₀ :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hmem)
  exact ⟨l, hnhds ▸ hl⟩

/-- Coercing a real-valued bounded-variation function on `s` into `ℂ` preserves bounded
variation on `s`. -/
theorem ofReal_comp {α : Type*} [LinearOrder α] {g : α → ℝ} {s : Set α}
    (hg : BoundedVariationOn g s) : BoundedVariationOn (fun t ↦ (g t : ℂ)) s :=
  Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hg

/-- Taking the real part of a complex-valued bounded-variation function on `s` preserves bounded
variation on `s`. -/
theorem re_comp {α : Type*} [LinearOrder α] {h : α → ℂ} {s : Set α}
    (hh : BoundedVariationOn h s) : BoundedVariationOn (fun t ↦ (h t).re) s :=
  Complex.reCLM.lipschitzWith.comp_boundedVariationOn hh

/-- Taking the imaginary part of a complex-valued bounded-variation function on `s` preserves
bounded variation on `s`. -/
theorem im_comp {α : Type*} [LinearOrder α] {h : α → ℂ} {s : Set α}
    (hh : BoundedVariationOn h s) : BoundedVariationOn (fun t ↦ (h t).im) s :=
  Complex.imCLM.lipschitzWith.comp_boundedVariationOn hh

/-- Coercion `ℝ → ℂ` commutes with `Function.rightLim` at `x₀` for functions of bounded variation
on `[x₀ - δ, x₀ + δ]` (`0 < δ`). -/
theorem rightLim_ofReal_of_Icc {g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hg : BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ))) :
    Function.rightLim (fun t : ℝ ↦ (g t : ℂ)) x₀ = ((Function.rightLim g x₀ : ℝ) : ℂ) :=
  rightLim_eq_of_tendsto
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.tendsto_rightLim_of_Icc hδ))

/-- Coercion `ℝ → ℂ` commutes with `Function.leftLim` at `x₀` for functions of bounded variation
on `[x₀ - δ, x₀ + δ]` (`0 < δ`). -/
theorem leftLim_ofReal_of_Icc {g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hg : BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ))) :
    Function.leftLim (fun t : ℝ ↦ (g t : ℂ)) x₀ = ((Function.leftLim g x₀ : ℝ) : ℂ) :=
  leftLim_eq_of_tendsto
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.tendsto_leftLim_of_Icc hδ))

/-- `Complex.re` commutes with `Function.rightLim` at `x₀` for functions of bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`). -/
theorem re_rightLim_of_Icc {h : ℝ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hh : BoundedVariationOn h (Icc (x₀ - δ) (x₀ + δ))) :
    (Function.rightLim h x₀).re = Function.rightLim (fun t : ℝ ↦ (h t).re) x₀ :=
  (rightLim_eq_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (hh.tendsto_rightLim_of_Icc hδ))).symm

/-- `Complex.im` commutes with `Function.rightLim` at `x₀` for functions of bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`). -/
theorem im_rightLim_of_Icc {h : ℝ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hh : BoundedVariationOn h (Icc (x₀ - δ) (x₀ + δ))) :
    (Function.rightLim h x₀).im = Function.rightLim (fun t : ℝ ↦ (h t).im) x₀ :=
  (rightLim_eq_of_tendsto
    (Complex.continuous_im.continuousAt.tendsto.comp (hh.tendsto_rightLim_of_Icc hδ))).symm

/-- `Complex.re` commutes with `Function.leftLim` at `x₀` for functions of bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`). -/
theorem re_leftLim_of_Icc {h : ℝ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hh : BoundedVariationOn h (Icc (x₀ - δ) (x₀ + δ))) :
    (Function.leftLim h x₀).re = Function.leftLim (fun t : ℝ ↦ (h t).re) x₀ :=
  (leftLim_eq_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (hh.tendsto_leftLim_of_Icc hδ))).symm

/-- `Complex.im` commutes with `Function.leftLim` at `x₀` for functions of bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`). -/
theorem im_leftLim_of_Icc {h : ℝ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hh : BoundedVariationOn h (Icc (x₀ - δ) (x₀ + δ))) :
    (Function.leftLim h x₀).im = Function.leftLim (fun t : ℝ ↦ (h t).im) x₀ :=
  (leftLim_eq_of_tendsto
    (Complex.continuous_im.continuousAt.tendsto.comp (hh.tendsto_leftLim_of_Icc hδ))).symm

/-- Multiplying a locally bounded-variation function `f : ℝ → 𝕜` into a complete normed ring by a
function `φ : ℝ → 𝕜` continuous at `x₀` multiplies `Function.rightLim` by `φ x₀`. -/
theorem rightLim_mul_of_continuousAt_of_Icc {𝕜 : Type*} [NormedRing 𝕜] [CompleteSpace 𝕜]
    {f φ : ℝ → 𝕜} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ))) (hφ : ContinuousAt φ x₀) :
    Function.rightLim (fun t : ℝ ↦ f t * φ t) x₀ = Function.rightLim f x₀ * φ x₀ :=
  rightLim_eq_of_tendsto
    ((hf.tendsto_rightLim_of_Icc hδ).mul (hφ.tendsto.mono_left nhdsWithin_le_nhds))

/-- Multiplying a locally bounded-variation function `f : ℝ → 𝕜` into a complete normed ring by a
function `φ : ℝ → 𝕜` continuous at `x₀` multiplies `Function.leftLim` by `φ x₀`. -/
theorem leftLim_mul_of_continuousAt_of_Icc {𝕜 : Type*} [NormedRing 𝕜] [CompleteSpace 𝕜]
    {f φ : ℝ → 𝕜} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ))) (hφ : ContinuousAt φ x₀) :
    Function.leftLim (fun t : ℝ ↦ f t * φ t) x₀ = Function.leftLim f x₀ * φ x₀ :=
  leftLim_eq_of_tendsto
    ((hf.tendsto_leftLim_of_Icc hδ).mul (hφ.tendsto.mono_left nhdsWithin_le_nhds))

end OneSidedLimits

/-! ### 2. Continuity and Uniform Modulus of Cumulative Variation -/

section CumulativeVariation

/-- If `f : ℝ → M` has bounded variation on `[x₀, x₀ + δ]` (`0 < δ`) and is right-continuous at
`x₀`, then `(eVariationOn f (Set.Icc x₀ (x₀ + η))).toReal → 0` as `η → 0⁺`. -/
theorem tendsto_toReal_eVariationOn_Icc_zero_right {M : Type*} [PseudoEMetricSpace M]
    {f : ℝ → M} {x₀ δ : ℝ} (hδ : 0 < δ) (hf : BoundedVariationOn f (Icc x₀ (x₀ + δ)))
    (hcont : ContinuousWithinAt f (Ici x₀) x₀) :
    Tendsto (fun η : ℝ ↦ (eVariationOn f (Icc x₀ (x₀ + η))).toReal) (𝓝[>] 0) (𝓝 0) := by
  have hcont' : ContinuousWithinAt f (Icc x₀ (x₀ + δ) ∩ Ici x₀) x₀ :=
    hcont.mono inter_subset_right
  have hshift : Tendsto (fun η : ℝ ↦ x₀ + η) (𝓝[>] (0 : ℝ)) (𝓝[Icc x₀ (x₀ + δ)] x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont_add : Continuous (fun η : ℝ ↦ x₀ + η) := continuous_const.add continuous_id
      have ht : Tendsto (fun η : ℝ ↦ x₀ + η) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + 0)) :=
        (hcont_add.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [add_zero] at ht
    · filter_upwards [Ioo_mem_nhdsGT hδ] with η hη using ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hev := ((ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp
    (hf.tendsto_eVariationOn_Icc_zero_right hcont')).comp hshift
  simp only [ENNReal.toReal_zero, Function.comp_def] at hev
  refine hev.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  have hsub : Icc x₀ (x₀ + δ) ∩ Icc x₀ (x₀ + η) = Icc x₀ (x₀ + η) :=
    inter_eq_right.mpr fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith [hη.2])⟩
  rw [hsub]

/-- **Continuity of cumulative variation**: if `f : ℝ → M` is continuous and has bounded variation
on `[a, b]`, then `y ↦ (eVariationOn f (Set.Icc a y)).toReal` is continuous on `[a, b]`. -/
theorem continuousOn_toReal_eVariationOn_Icc {M : Type*} [PseudoEMetricSpace M]
    {a b : ℝ} {f : ℝ → M} (hf_cont : ContinuousOn f (Icc a b))
    (hf_bv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (fun y : ℝ ↦ (eVariationOn f (Icc a y)).toReal) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge]; exact continuousOn_empty _
  · have hcongr : EqOn (fun y : ℝ ↦ (eVariationOn f (Icc a y)).toReal)
        (variationOnFromTo f (Icc a b) a) (Icc a b) := fun y hy ↦ by
      rw [variationOnFromTo.eq_of_le f (Icc a b) hy.1]
      have hinter : Icc a b ∩ Icc a y = Icc a y :=
        inter_eq_right.mpr fun t ht ↦ ⟨ht.1, ht.2.trans hy.2⟩
      rw [hinter]
    refine ContinuousOn.congr (fun y hy ↦ ?_) hcongr
    exact (hf_bv.continuousWithinAt_variationOnFromTo_iff (left_mem_Icc.mpr hab) hy).mpr
      (hf_cont y hy)

/-- **Uniform continuity of cumulative variation**: if `f : ℝ → M` is continuous and has bounded
variation on `[a, b]`, then `y ↦ (eVariationOn f (Set.Icc a y)).toReal` is uniformly continuous
on `[a, b]`. -/
theorem uniformContinuousOn_toReal_eVariationOn_Icc {M : Type*} [PseudoEMetricSpace M]
    {a b : ℝ} {f : ℝ → M} (hf_cont : ContinuousOn f (Icc a b))
    (hf_bv : BoundedVariationOn f (Icc a b)) :
    UniformContinuousOn (fun y : ℝ ↦ (eVariationOn f (Icc a y)).toReal) (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous
    (hf_bv.continuousOn_toReal_eVariationOn_Icc hf_cont)

/-- **Uniform subinterval variation modulus**: if `f : ℝ → M` is continuous and has bounded
variation on `[a, b]`, then for every `ε > 0` there exists `δ > 0` such that
`(eVariationOn f (Set.Icc x y)).toReal < ε` whenever `x, y ∈ [a, b]` satisfy `x ≤ y` and
`y - x < δ`. -/
theorem exists_delta_toReal_eVariationOn_Icc_lt {M : Type*} [PseudoEMetricSpace M]
    {a b : ℝ} {f : ℝ → M} (hf_cont : ContinuousOn f (Icc a b))
    (hf_bv : BoundedVariationOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x⦄, x ∈ Icc a b → ∀ ⦃y⦄, y ∈ Icc a b →
      x ≤ y → y - x < δ → (eVariationOn f (Icc x y)).toReal < ε := by
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hf_bv.uniformContinuousOn_toReal_eVariationOn_Icc hf_cont) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy hdiff ↦ ?_⟩
  have hdist : dist x y < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hdiff
  have hv_lt := hunif x hx y hy hdist
  have hax : eVariationOn f (Icc a x) ≠ ∞ :=
    hf_bv.mono fun t ht ↦ ⟨ht.1, ht.2.trans (hxy.trans hy.2)⟩
  have hxy_fin : eVariationOn f (Icc x y) ≠ ∞ :=
    hf_bv.mono fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  have hadd : (eVariationOn f (Icc a x)).toReal + (eVariationOn f (Icc x y)).toReal =
      (eVariationOn f (Icc a y)).toReal := by
    rw [← ENNReal.toReal_add hax hxy_fin, eVariationOn_Icc_add_Icc f hx.1 hxy]
  rw [Real.dist_eq] at hv_lt
  linarith [abs_lt.mp hv_lt]

end CumulativeVariation

/-! ### 3. Regularity Criteria, Single-Point Stability, and Punctured Differentiability -/

section Regularity

/-- Absolute continuity on `[a, b]` (`a ≤ b`) for a function into a seminormed additive group
implies both continuity and bounded variation on `[a, b]`. -/
theorem _root_.AbsolutelyContinuousOnInterval.continuousOn_and_boundedVariationOn_Icc
    {F : Type*} [SeminormedAddCommGroup F] {a b : ℝ} (hab : a ≤ b) {f : ℝ → F}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ContinuousOn f (Icc a b) ∧ BoundedVariationOn f (Icc a b) := by
  refine ⟨?_, hf.boundedVariationOn.mono (by rw [uIcc_of_le hab])⟩
  have hc := hf.continuousOn
  rwa [uIcc_of_le hab] at hc

/-- A `K`-Lipschitz map on `[a, b]` has Jordan variation bounded by `K * ENNReal.ofReal (b - a)`. -/
theorem _root_.LipschitzOnWith.eVariationOn_Icc_le {M : Type*} [PseudoEMetricSpace M]
    {K : ℝ≥0} {a b : ℝ} {f : ℝ → M} (hf : LipschitzOnWith K f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ K * ENNReal.ofReal (b - a) := by
  simpa only [Function.comp_id, eVariationOn_id_Icc] using hf.comp_eVariationOn_le (mapsTo_id _)

/-- Lipschitz continuity on `[a, b]` implies both continuity and bounded variation on `[a, b]`. -/
theorem _root_.LipschitzOnWith.continuousOn_and_boundedVariationOn_Icc
    {M : Type*} [PseudoEMetricSpace M] {K : ℝ≥0} {a b : ℝ} {f : ℝ → M}
    (hf : LipschitzOnWith K f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧ BoundedVariationOn f (Icc a b) :=
  ⟨hf.continuousOn, ne_top_of_le_ne_top (by finiteness) hf.eVariationOn_Icc_le⟩

/-- Continuous differentiability `ContDiffOn ℝ 1 f (Set.Icc a b)` (`a ≤ b`) implies both
continuity and bounded variation on `[a, b]`. -/
theorem _root_.ContDiffOn.continuousOn_and_boundedVariationOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧ BoundedVariationOn f (Icc a b) := by
  have hac : AbsolutelyContinuousOnInterval f a b := by
    refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rwa [uIcc_of_le hab]
  exact hac.continuousOn_and_boundedVariationOn_Icc hab

private lemma of_partition_Icc_aux {M : Type*} [PseudoEMetricSpace M] {f : ℝ → M} :
    ∀ {p : ℕ} {x : Fin (p + 1) → ℝ}, Monotone x →
      (∀ k : Fin p, BoundedVariationOn f (Icc (x k.castSucc) (x k.succ))) →
      BoundedVariationOn f (Icc (x 0) (x (Fin.last p)))
  | 0, x, _, _ => by
      change BoundedVariationOn f (Icc (x 0) (x 0))
      simp [BoundedVariationOn]
  | q + 1, x, hmono, hpiece => by
      have hmono' : Monotone (fun i : Fin (q + 1) ↦ x i.castSucc) := fun i j hij ↦
        hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hbv_init : BoundedVariationOn f (Icc (x 0) (x (Fin.last q).castSucc)) :=
        of_partition_Icc_aux hmono' fun k ↦ by
          have heq2 : (k.succ).castSucc = k.castSucc.succ := Fin.ext (by simp)
          rw [heq2]
          exact hpiece k.castSucc
      have hbv_last :
          BoundedVariationOn f (Icc (x (Fin.last q).castSucc) (x (Fin.last (q + 1)))) := by
        simpa only [Fin.succ_last] using hpiece (Fin.last q)
      have h1 : x 0 ≤ x (Fin.last q).castSucc := hmono (Fin.zero_le _)
      have h2 : x (Fin.last q).castSucc ≤ x (Fin.last (q + 1)) := hmono (Fin.le_last _)
      rw [BoundedVariationOn, ← eVariationOn_Icc_add_Icc f h1 h2]
      exact ENNReal.add_ne_top.mpr ⟨hbv_init, hbv_last⟩

/-- **Finite-partition glueing of bounded variation**: if `a = x 0 ≤ x 1 ≤ ... ≤ x p = b` and `f`
has bounded variation on `[x k, x (k + 1)]` for every `k : Fin p`, then `f` has bounded variation
on `[a, b]`. -/
theorem of_partition_Icc {M : Type*} [PseudoEMetricSpace M] {a b : ℝ} {p : ℕ}
    {x : Fin (p + 1) → ℝ} {f : ℝ → M} (hx0 : x 0 = a) (hxp : x (Fin.last p) = b)
    (hmono : Monotone x)
    (hpiece : ∀ k : Fin p, BoundedVariationOn f (Icc (x k.castSucc) (x k.succ))) :
    BoundedVariationOn f (Icc a b) := by
  rw [← hx0, ← hxp]
  exact of_partition_Icc_aux hmono hpiece

private lemma continuousOn_partition_Icc_aux {X : Type*} [TopologicalSpace X] {f : ℝ → X} :
    ∀ {p : ℕ} {x : Fin (p + 1) → ℝ}, Monotone x →
      (∀ k : Fin p, ContinuousOn f (Icc (x k.castSucc) (x k.succ))) →
      ContinuousOn f (Icc (x 0) (x (Fin.last p)))
  | 0, x, _, _ => by
      change ContinuousOn f (Icc (x 0) (x 0))
      rw [Icc_self]
      exact continuousOn_singleton f (x 0)
  | q + 1, x, hmono, hpiece => by
      have hmono' : Monotone (fun i : Fin (q + 1) ↦ x i.castSucc) := fun i j hij ↦
        hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hc_init : ContinuousOn f (Icc (x 0) (x (Fin.last q).castSucc)) :=
        continuousOn_partition_Icc_aux hmono' fun k ↦ by
          have heq2 : (k.succ).castSucc = k.castSucc.succ := Fin.ext (by simp)
          rw [heq2]
          exact hpiece k.castSucc
      have hc_last : ContinuousOn f (Icc (x (Fin.last q).castSucc) (x (Fin.last (q + 1)))) := by
        simpa only [Fin.succ_last] using hpiece (Fin.last q)
      have h1 : x 0 ≤ x (Fin.last q).castSucc := hmono (Fin.zero_le _)
      have h2 : x (Fin.last q).castSucc ≤ x (Fin.last (q + 1)) := hmono (Fin.le_last _)
      rw [← Icc_union_Icc_eq_Icc h1 h2,
        continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      exact ⟨hc_init, hc_last⟩

/-- **Piecewise `C¹` regularity on a finite partition**: if `a = x 0 ≤ x 1 ≤ ... ≤ x p = b` and
`ContDiffOn ℝ 1 f (Set.Icc (x k.castSucc) (x k.succ))` holds for every `k : Fin p`, then `f` is
both continuous and of bounded variation on `[a, b]`. -/
theorem continuousOn_and_of_piecewise_contDiffOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {p : ℕ}
    {x : Fin (p + 1) → ℝ} {f : ℝ → E} (hx0 : x 0 = a) (hxp : x (Fin.last p) = b)
    (hmono : Monotone x)
    (hpiece : ∀ k : Fin p, ContDiffOn ℝ 1 f (Icc (x k.castSucc) (x k.succ))) :
    ContinuousOn f (Icc a b) ∧ BoundedVariationOn f (Icc a b) := by
  have hsub (k : Fin p) :
      ContinuousOn f (Icc (x k.castSucc) (x k.succ)) ∧
        BoundedVariationOn f (Icc (x k.castSucc) (x k.succ)) :=
    (hpiece k).continuousOn_and_boundedVariationOn_Icc (hmono (Fin.castSucc_le_succ k))
  refine ⟨?_, of_partition_Icc hx0 hxp hmono fun k ↦ (hsub k).2⟩
  rw [← hx0, ← hxp]
  exact continuousOn_partition_Icc_aux hmono fun k ↦ (hsub k).1

/-- Modifying a bounded-variation function into a pseudometric space at a single point `c`
preserves bounded variation on any subset `s`. -/
theorem of_eqOn_compl_singleton {α M : Type*} [LinearOrder α] [PseudoMetricSpace M]
    {f g : α → M} {s : Set α} (c : α) (hf : BoundedVariationOn f s)
    (hfg : ∀ x ∈ s, x ≠ c → g x = f x) : BoundedVariationOn g s := by
  suffices hle : eVariationOn g s ≤ eVariationOn f s + 2 * edist (g c) (f c) from
    ne_top_of_le_ne_top (by finiteness) hle
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  apply iSup_le
  rintro ⟨m, u, hu_mono, hu_mem⟩
  -- Each adjacent pair `(u i, u (i + 1))` has `u i < u (i + 1)`, so `c` can occur at most once
  -- among `u 0, ..., u m`, hence in at most two adjacent pairs.
  have hpair (i : ℕ) (hi : i ∈ Finset.range m) :
      edist (g (u (i + 1))) (g (u i)) ≤
        edist (f (u (i + 1))) (f (u i)) +
          ((if u (i + 1) = c then edist (g c) (f c) else 0) +
            if u i = c then edist (g c) (f c) else 0) := by
    have hi_le : i ∈ Iic m := mem_Iic.mpr (Nat.le_of_lt (Finset.mem_range.mp hi))
    have hi1_le : i + 1 ∈ Iic m := mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hd1 : edist (g (u (i + 1))) (f (u (i + 1))) ≤
        if u (i + 1) = c then edist (g c) (f c) else 0 := by
      split_ifs with h1
      · simp [h1]
      · simp [hfg _ (hu_mem _ hi1_le) h1]
    have hd0 : edist (f (u i)) (g (u i)) ≤
        if u i = c then edist (g c) (f c) else 0 := by
      split_ifs with h0
      · simp [h0, edist_comm]
      · simp [hfg _ (hu_mem _ hi_le) h0]
    calc
      edist (g (u (i + 1))) (g (u i))
          ≤ edist (g (u (i + 1))) (f (u (i + 1))) + edist (f (u (i + 1))) (f (u i)) +
              edist (f (u i)) (g (u i)) := edist_triangle4 _ _ _ _
      _ ≤ _ := by
            grw [hd1, hd0]
            exact le_of_eq (by ring)
  have hcard_le (f_idx : ℕ → α)
      (hinj : ∀ ⦃i j⦄, i ∈ Finset.range m → j ∈ Finset.range m → f_idx i = f_idx j → i = j) :
      (∑ i ∈ Finset.range m, if f_idx i = c then edist (g c) (f c) else 0) ≤
        edist (g c) (f c) := by
    classical
    rw [← Finset.sum_filter, Finset.sum_const]
    have hle_one : #{i ∈ Finset.range m | f_idx i = c} ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj ↦ by
        rw [Finset.mem_filter] at hi hj
        exact hinj hi.1 hj.1 (hi.2.trans hj.2.symm)
    calc
      #{i ∈ Finset.range m | f_idx i = c} • edist (g c) (f c)
          ≤ (1 : ℕ) • edist (g c) (f c) := by gcongr
      _ = edist (g c) (f c) := one_nsmul _
  have hinj0 : ∀ ⦃i j⦄, i ∈ Finset.range m → j ∈ Finset.range m → u i = u j → i = j := by
    intro i j hi hj hij
    exact hu_mono.injOn (mem_Iic.mpr (Nat.le_of_lt (Finset.mem_range.mp hi)))
      (mem_Iic.mpr (Nat.le_of_lt (Finset.mem_range.mp hj))) hij
  have hinj1 : ∀ ⦃i j⦄, i ∈ Finset.range m → j ∈ Finset.range m →
      u (i + 1) = u (j + 1) → i = j := by
    intro i j hi hj hij
    exact Nat.succ_injective (hu_mono.injOn
      (mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      (mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) hij)
  calc
    ∑ i ∈ Finset.range m, edist (g (u (i + 1))) (g (u i))
        ≤ ∑ i ∈ Finset.range m, (edist (f (u (i + 1))) (f (u i)) +
            ((if u (i + 1) = c then edist (g c) (f c) else 0) +
              if u i = c then edist (g c) (f c) else 0)) := Finset.sum_le_sum hpair
    _ = (∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i))) +
          ((∑ i ∈ Finset.range m, if u (i + 1) = c then edist (g c) (f c) else 0) +
            ∑ i ∈ Finset.range m, if u i = c then edist (g c) (f c) else 0) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ eVariationOn f s + (edist (g c) (f c) + edist (g c) (f c)) := by
          gcongr
          · exact eVariationOn.sum_le_of_monotoneOn_Iic hu_mono.monotoneOn hu_mem
          · exact hcard_le (fun i ↦ u (i + 1)) hinj1
          · exact hcard_le u hinj0
    _ = eVariationOn f s + 2 * edist (g c) (f c) := by rw [two_mul]

/-- **Punctured differentiability criterion for local bounded variation**: if `f : ℝ → E` into a
real Banach space is differentiable on `(x₀ - r, x₀)` and `(x₀, x₀ + r)` (`0 < r`) and `deriv f`
admits finite left and right limits at `x₀` (without assuming continuity of `f` at `x₀`), then
there exists `δ ∈ (0, r)` such that `f` has bounded variation on `[x₀ - δ, x₀ + δ]`. -/
theorem exists_Icc_of_punctured_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {x₀ r : ℝ} (hr : 0 < r)
    (hdiff_left : ∀ x ∈ Ioo (x₀ - r) x₀, DifferentiableAt ℝ f x)
    (hdiff_right : ∀ x ∈ Ioo x₀ (x₀ + r), DifferentiableAt ℝ f x)
    {L₁ L₂ : E}
    (hlim_left : Tendsto (deriv f) (𝓝[<] x₀) (𝓝 L₁))
    (hlim_right : Tendsto (deriv f) (𝓝[>] x₀) (𝓝 L₂)) :
    ∃ δ ∈ Ioo 0 r, BoundedVariationOn f (Icc (x₀ - δ) (x₀ + δ)) := by
  set M : ℝ := max ‖L₁‖ ‖L₂‖ + 1
  have hM_nonneg : 0 ≤ M := by positivity
  let C : ℝ≥0 := ⟨M, hM_nonneg⟩
  have hlt₁ : ‖L₁‖ < M := by dsimp [M]; linarith [le_max_left ‖L₁‖ ‖L₂‖]
  have hlt₂ : ‖L₂‖ < M := by dsimp [M]; linarith [le_max_right ‖L₁‖ ‖L₂‖]
  have hev_left : ∀ᶠ x in 𝓝[<] x₀, ‖deriv f x‖ < M :=
    hlim_left.norm (Iio_mem_nhds hlt₁)
  have hev_right : ∀ᶠ x in 𝓝[>] x₀, ‖deriv f x‖ < M :=
    hlim_right.norm (Iio_mem_nhds hlt₂)
  obtain ⟨u₁, hu₁_lt, hu₁_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset.mp hev_left)
  obtain ⟨u₂, hu₂_gt, hu₂_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hev_right)
  set δ : ℝ := min (r / 2) (min ((x₀ - u₁) / 2) ((u₂ - x₀) / 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (half_pos hr)
      (lt_min (half_pos (sub_pos.mpr hu₁_lt)) (half_pos (sub_pos.mpr hu₂_gt)))
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδ_u₁ : u₁ < x₀ - δ := by
    have hle : δ ≤ (x₀ - u₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hu₁_lt]
  have hδ_u₂ : x₀ + δ < u₂ := by
    have hle : δ ≤ (u₂ - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hu₂_gt]
  -- Left half-open interval `[x₀ - δ, x₀)`
  have hlip_left : LipschitzOnWith C f (Ico (x₀ - δ) x₀) := by
    refine (convex_Ico (x₀ - δ) x₀).lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
      (fun x hx ↦ hdiff_left x ⟨by linarith [hx.1], hx.2⟩) fun x hx ↦ ?_
    exact NNReal.coe_le_coe.mp (hu₁_sub ⟨by linarith [hx.1], hx.2⟩).le
  have hbv_Ico : BoundedVariationOn f (Ico (x₀ - δ) x₀) := by
    have hle : eVariationOn f (Ico (x₀ - δ) x₀) ≤ C * eVariationOn id (Ico (x₀ - δ) x₀) := by
      simpa only [Function.comp_id] using hlip_left.comp_eVariationOn_le (mapsTo_id _)
    have hid : eVariationOn id (Ico (x₀ - δ) x₀) ≤ ENNReal.ofReal δ := by
      calc
        eVariationOn id (Ico (x₀ - δ) x₀) ≤ eVariationOn id (Icc (x₀ - δ) x₀) :=
          eVariationOn.mono id Ico_subset_Icc_self
        _ = ENNReal.ofReal δ := by simp
    have hbound_left : eVariationOn f (Ico (x₀ - δ) x₀) ≤ C * ENNReal.ofReal δ :=
      hle.trans (by gcongr)
    exact ne_top_of_le_ne_top (by finiteness) hbound_left
  obtain ⟨l1, hl_left⟩ := hbv_Ico.exists_tendsto_left x₀
  have hnhds_left : (𝓝[Icc (x₀ - δ) x₀ ∩ Iio x₀] x₀).NeBot := by
    have heq : 𝓝[Icc (x₀ - δ) x₀ ∩ Iio x₀] x₀ = 𝓝[<] x₀ := by
      rw [inter_comm]
      exact nhdsWithin_inter_of_mem' (Icc_mem_nhdsLT (show x₀ - δ < x₀ by linarith))
    rw [heq]; infer_instance
  have hbv_left : BoundedVariationOn f (Icc (x₀ - δ) x₀) := by
    have hinter_ic : Icc (x₀ - δ) x₀ ∩ Iic x₀ = Icc (x₀ - δ) x₀ :=
      inter_eq_left.mpr Icc_subset_Iic_self
    have hinter_io : Icc (x₀ - δ) x₀ ∩ Iio x₀ = Ico (x₀ - δ) x₀ := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]; grind
    have hself_io : Ico (x₀ - δ) x₀ = Ico (x₀ - δ) x₀ ∩ Iio x₀ :=
      (inter_eq_left.mpr Ico_subset_Iio_self).symm
    have hlim' : Tendsto f (𝓝[Icc (x₀ - δ) x₀ ∩ Iio x₀] x₀) (𝓝 l1) := by
      rwa [hinter_io, hself_io]
    have hvar := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist
      hnhds_left (right_mem_Icc.mpr (by linarith)) hlim'
    rw [hinter_ic, hinter_io] at hvar
    rw [BoundedVariationOn, hvar]
    exact ENNReal.add_ne_top.mpr ⟨hbv_Ico, edist_ne_top _ _⟩
  -- Right half-open interval `(x₀, x₀ + δ]`
  have hlip_right : LipschitzOnWith C f (Ioc x₀ (x₀ + δ)) := by
    refine (convex_Ioc x₀ (x₀ + δ)).lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
      (fun x hx ↦ hdiff_right x ⟨hx.1, by linarith [hx.2]⟩) fun x hx ↦ ?_
    exact NNReal.coe_le_coe.mp (hu₂_sub ⟨hx.1, by linarith [hx.2]⟩).le
  have hbv_Ioc : BoundedVariationOn f (Ioc x₀ (x₀ + δ)) := by
    have hle : eVariationOn f (Ioc x₀ (x₀ + δ)) ≤ C * eVariationOn id (Ioc x₀ (x₀ + δ)) := by
      simpa only [Function.comp_id] using hlip_right.comp_eVariationOn_le (mapsTo_id _)
    have hid : eVariationOn id (Ioc x₀ (x₀ + δ)) ≤ ENNReal.ofReal δ := by
      calc
        eVariationOn id (Ioc x₀ (x₀ + δ)) ≤ eVariationOn id (Icc x₀ (x₀ + δ)) :=
          eVariationOn.mono id Ioc_subset_Icc_self
        _ = ENNReal.ofReal δ := by simp
    have hbound_right : eVariationOn f (Ioc x₀ (x₀ + δ)) ≤ C * ENNReal.ofReal δ :=
      hle.trans (by gcongr)
    exact ne_top_of_le_ne_top (by finiteness) hbound_right
  obtain ⟨l2, hl_right⟩ := hbv_Ioc.exists_tendsto_right x₀
  have hnhds_right : (𝓝[Icc x₀ (x₀ + δ) ∩ Ioi x₀] x₀).NeBot := by
    have heq : 𝓝[Icc x₀ (x₀ + δ) ∩ Ioi x₀] x₀ = 𝓝[>] x₀ := by
      rw [inter_comm]
      exact nhdsWithin_inter_of_mem' (Icc_mem_nhdsGT (show x₀ < x₀ + δ by linarith))
    rw [heq]; infer_instance
  have hbv_right : BoundedVariationOn f (Icc x₀ (x₀ + δ)) := by
    have hinter_ci : Icc x₀ (x₀ + δ) ∩ Ici x₀ = Icc x₀ (x₀ + δ) :=
      inter_eq_left.mpr Icc_subset_Ici_self
    have hinter_oi : Icc x₀ (x₀ + δ) ∩ Ioi x₀ = Ioc x₀ (x₀ + δ) := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]; grind
    have hself_oi : Ioc x₀ (x₀ + δ) = Ioc x₀ (x₀ + δ) ∩ Ioi x₀ :=
      (inter_eq_left.mpr Ioc_subset_Ioi_self).symm
    have hlim' : Tendsto f (𝓝[Icc x₀ (x₀ + δ) ∩ Ioi x₀] x₀) (𝓝 l2) := by
      rwa [hinter_oi, hself_oi]
    have hvar := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist
      hnhds_right (left_mem_Icc.mpr (by linarith)) hlim'
    rw [hinter_ci, hinter_oi] at hvar
    rw [BoundedVariationOn, hvar]
    exact ENNReal.add_ne_top.mpr ⟨hbv_Ioc, edist_ne_top _ _⟩
  refine ⟨δ, ⟨hδ_pos, hδ_lt_r⟩, ?_⟩
  rw [BoundedVariationOn, ← eVariationOn_Icc_add_Icc f (b := x₀) (by linarith) (by linarith)]
  exact ENNReal.add_ne_top.mpr ⟨hbv_left, hbv_right⟩

end Regularity

end BoundedVariationOn

/-! ### 4. Bonnet–Dirichlet Oscillatory Integral Bound -/

namespace MeasureTheory

private lemma sin_mul_div_eq_mul_sinc (ω : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Real.sin (ω * t) / t = ω * Real.sinc (ω * t) := by
  by_cases hω : ω = 0
  · simp [hω]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hω ht)]
    field_simp [hω, ht]

private lemma abs_integral_mul_sinc_le (ω a b : ℝ) :
    |∫ t in a..b, ω * Real.sinc (ω * t)| ≤ Real.pi + 4 := by
  by_cases hω : ω = 0
  · simp only [hω, zero_mul, intervalIntegral.integral_zero, abs_zero]; positivity
  · have hcomp := intervalIntegral.integral_comp_mul_left (a := a) (b := b) Real.sinc hω
    simp only [smul_eq_mul] at hcomp
    have heq : ∫ t in a..b, ω * Real.sinc (ω * t) = ∫ u in (ω * a)..(ω * b), Real.sinc u := by
      rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]
    have hsi : ∫ u in (ω * a)..(ω * b), Real.sinc u =
        Real.sineIntegral (ω * b) - Real.sineIntegral (ω * a) := by
      rw [Real.sineIntegral_def, Real.sineIntegral_def]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (ω * a))
        (Real.continuous_sinc.intervalIntegrable (μ := volume) (ω * a) (ω * b))
      linarith
    rw [heq, hsi]
    calc
      |Real.sineIntegral (ω * b) - Real.sineIntegral (ω * a)|
          ≤ |Real.sineIntegral (ω * b)| + |Real.sineIntegral (ω * a)| := abs_sub _ _
      _ ≤ (Real.pi / 2 + 2) + (Real.pi / 2 + 2) :=
            add_le_add (Real.abs_sineIntegral_le _) (Real.abs_sineIntegral_le _)
      _ = Real.pi + 4 := by ring

private lemma sum_tail_sub_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : ℕ → ℝ) (v : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range N, (B j - B (j + 1)) • v j =
      B 0 • v 0 - B N • v N + ∑ j ∈ Finset.range N, B (j + 1) • (v (j + 1) - v j) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, sub_smul, smul_sub]; abel

/-- For any real normed space `E`, `0 < η`, `ω : ℝ`, and `g : ℝ → E` of bounded variation on
`[0, η]`, `t ↦ (Real.sin (ω * t) / t) • g t` is interval-integrable on `0..η`. -/
theorem intervalIntegrable_sin_mul_div_smul_of_boundedVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ} (hη : 0 < η) {g : ℝ → E} (hbv : BoundedVariationOn g (Icc 0 η)) (ω : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sin (ω * t) / t) • g t) volume 0 η := by
  have hk_cont : Continuous (fun t : ℝ ↦ ω * Real.sinc (ω * t)) :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hg_int : IntervalIntegrable g volume 0 η :=
    hbv.intervalIntegrable (by rw [uIcc_of_le hη.le])
  refine (hg_int.continuousOn_smul hk_cont.continuousOn).congr fun t ht ↦ ?_
  rw [uIoc_of_le hη.le] at ht
  rw [sin_mul_div_eq_mul_sinc ω ht.1.ne']

/-- **Bonnet–Dirichlet oscillatory integral bound** (Banach-space-valued form): for any real
Banach space `E`, `0 < η`, `ω : ℝ`, and `g : ℝ → E` of bounded variation on `[0, η]`, the norm of
`∫ t in 0..η, (Real.sin (ω * t) / t) • g t` is at most
`(π + 4) * (‖g 0‖ + (eVariationOn g (Icc 0 η)).toReal)`. -/
theorem norm_integral_sin_mul_div_smul_le_of_boundedVariationOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η : ℝ} (hη : 0 < η) {g : ℝ → E} (hbv : BoundedVariationOn g (Icc 0 η)) (ω : ℝ) :
    ‖∫ t in (0 : ℝ)..η, (Real.sin (ω * t) / t) • g t‖ ≤
      (Real.pi + 4) * (‖g 0‖ + (eVariationOn g (Icc 0 η)).toReal) := by
  set k : ℝ → ℝ := fun t ↦ ω * Real.sinc (ω * t)
  have hk_cont : Continuous k :=
    continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hk_abs (t : ℝ) : |k t| ≤ |ω| := by
    dsimp only [k]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sinc_le_one _)
  have hcongr : ∫ t in (0 : ℝ)..η, (Real.sin (ω * t) / t) • g t = ∫ t in (0 : ℝ)..η, k t • g t :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hη.le] at ht
      dsimp only [k]
      rw [sin_mul_div_eq_mul_sinc ω ht.1.ne'])
  rw [hcongr]
  set V : ℝ := (eVariationOn g (Icc 0 η)).toReal
  set M₀ : ℝ := (Real.pi + 4) * (‖g 0‖ + V)
  set B : ℝ → ℝ := fun x ↦ ∫ t in x..η, k t
  have hB_eta : B η = 0 := by simp [B]
  have hB_le (x : ℝ) : |B x| ≤ Real.pi + 4 := abs_integral_mul_sinc_le ω x η
  have hstep (m : ℕ) :
      ‖∫ t in (0 : ℝ)..η, k t • g t‖ ≤ M₀ + η * |ω| * V / ((m : ℝ) + 1) := by
    set N : ℕ := m + 1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.succ_pos m
    set Δ : ℝ := η / N
    have hΔ_nonneg : 0 ≤ Δ := div_nonneg hη.le hN_pos.le
    set u : ℕ → ℝ := fun j ↦ (j : ℝ) * Δ
    have hu0 : u 0 = 0 := by simp [u]
    have huN : u N = η := by simp only [u, Δ]; rw [mul_div_cancel₀ _ hN_pos.ne']
    have hu_mono : Monotone u := fun i j hij ↦ by dsimp only [u]; gcongr
    have hu_sub (j : ℕ) (hj : j < N) : Icc (u j) (u (j + 1)) ⊆ Icc 0 η := fun t ht ↦
      ⟨hu0 ▸ (hu_mono (Nat.zero_le j)).trans ht.1,
       huN ▸ ht.2.trans (hu_mono (Nat.succ_le_of_lt hj))⟩
    have hint_kg (j : ℕ) (hj : j < N) :
        IntervalIntegrable (fun t ↦ k t • g t) volume (u j) (u (j + 1)) := by
      have hsub_u : uIcc (u j) (u (j + 1)) ⊆ Icc 0 η := by
        rw [uIcc_of_le (hu_mono (Nat.le_succ j))]; exact hu_sub j hj
      exact (hbv.intervalIntegrable hsub_u).continuousOn_smul hk_cont.continuousOn
    have hB_sub (j : ℕ) : ∫ t in u j..u (j + 1), k t = B (u j) - B (u (j + 1)) := by
      dsimp only [B]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hk_cont.intervalIntegrable (μ := volume) (u j) (u (j + 1)))
        (hk_cont.intervalIntegrable (μ := volume) (u (j + 1)) η)
      linarith
    have hsplit_j (j : ℕ) (hj : j < N) :
        ∫ t in u j..u (j + 1), k t • g t =
          (B (u j) - B (u (j + 1))) • g (u j) +
            ∫ t in u j..u (j + 1), k t • (g t - g (u j)) := by
      have hconst : IntervalIntegrable (fun t ↦ k t • g (u j)) volume (u j) (u (j + 1)) :=
        (hk_cont.smul continuous_const).intervalIntegrable _ _
      have hrem : IntervalIntegrable (fun t ↦ k t • (g t - g (u j))) volume (u j) (u (j + 1)) := by
        simpa only [smul_sub] using (hint_kg j hj).sub hconst
      rw [show (fun t ↦ k t • g t) = fun t ↦ k t • g (u j) + k t • (g t - g (u j)) by
            ext t; rw [← smul_add, add_sub_cancel],
          intervalIntegral.integral_add hconst hrem, intervalIntegral.integral_smul_const, hB_sub]
    have hsum_split : ∫ t in (0 : ℝ)..η, k t • g t =
        (B 0 • g 0 + ∑ j ∈ Finset.range N, B (u (j + 1)) • (g (u (j + 1)) - g (u j))) +
          ∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), k t • (g t - g (u j)) := by
      have hadj : ∫ t in (0 : ℝ)..η, k t • g t =
          ∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), k t • g t := by
        rw [← hu0, ← huN]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ hint_kg j hj).symm
      rw [hadj, Finset.sum_congr rfl fun j hj ↦ hsplit_j j (Finset.mem_range.mp hj),
        Finset.sum_add_distrib, sum_tail_sub_smul_eq (fun j ↦ B (u j)) (fun j ↦ g (u j)) N,
        hu0, huN, hB_eta, zero_smul, sub_zero]
    have hvar_sum :
        ∑ j ∈ Finset.range N, (eVariationOn g (Icc (u j) (u (j + 1)))).toReal = V := by
      rw [← ENNReal.toReal_sum fun j hj ↦ hbv.mono (hu_sub j (Finset.mem_range.mp hj)),
        eVariationOn.sum' g hu_mono, hu0, huN]
    have hnorm_first :
        ‖B 0 • g 0 + ∑ j ∈ Finset.range N, B (u (j + 1)) • (g (u (j + 1)) - g (u j))‖ ≤ M₀ := by
      calc
        ‖B 0 • g 0 + ∑ j ∈ Finset.range N, B (u (j + 1)) • (g (u (j + 1)) - g (u j))‖
            ≤ ‖B 0 • g 0‖ +
                ∑ j ∈ Finset.range N, ‖B (u (j + 1)) • (g (u (j + 1)) - g (u j))‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ (Real.pi + 4) * ‖g 0‖ +
              ∑ j ∈ Finset.range N,
                (Real.pi + 4) * (eVariationOn g (Icc (u j) (u (j + 1)))).toReal := by
              refine add_le_add ?_ (Finset.sum_le_sum fun j hj ↦ ?_)
              · rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hB_le 0) (norm_nonneg _)
              · have hle_j : u j ≤ u (j + 1) := hu_mono (Nat.le_succ j)
                rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
                exact mul_le_mul (hB_le _)
                  ((hbv.mono (hu_sub j (Finset.mem_range.mp hj))).dist_le
                    (right_mem_Icc.mpr hle_j) (left_mem_Icc.mpr hle_j))
                  dist_nonneg (by positivity)
        _ = M₀ := by rw [← Finset.mul_sum, hvar_sum, ← mul_add]
    have hnorm_rem :
        ‖∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), k t • (g t - g (u j))‖ ≤
          η * |ω| * V / ((m : ℝ) + 1) := by
      calc
        ‖∑ j ∈ Finset.range N, ∫ t in u j..u (j + 1), k t • (g t - g (u j))‖
            ≤ ∑ j ∈ Finset.range N, ‖∫ t in u j..u (j + 1), k t • (g t - g (u j))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N,
              (|ω| * (eVariationOn g (Icc (u j) (u (j + 1)))).toReal) * |u (j + 1) - u j| := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hle_j : u j ≤ u (j + 1) := hu_mono (Nat.le_succ j)
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
              rw [uIoc_of_le hle_j] at ht
              rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
              exact mul_le_mul (hk_abs t)
                ((hbv.mono (hu_sub j (Finset.mem_range.mp hj))).dist_le
                  (Ioc_subset_Icc_self ht) (left_mem_Icc.mpr hle_j))
                dist_nonneg (abs_nonneg ω)
        _ = η * |ω| * V / ((m : ℝ) + 1) := by
              have hlen (j : ℕ) : |u (j + 1) - u j| = Δ := by
                rw [show u (j + 1) - u j = Δ by simp only [u, Nat.cast_add, Nat.cast_one]; ring,
                  abs_of_nonneg hΔ_nonneg]
              have hN_eq : (N : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
              simp_rw [hlen, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hvar_sum]
              simp only [Δ, hN_eq]; ring
    rw [hsum_split]
    exact (norm_add_le _ _).trans (add_le_add hnorm_first hnorm_rem)
  have htend : Tendsto (fun m : ℕ ↦ M₀ + η * |ω| * V / ((m : ℝ) + 1)) atTop (𝓝 M₀) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- Specialization of `norm_integral_sin_mul_div_smul_le_of_boundedVariationOn` when `g 0 = 0`. -/
theorem norm_integral_sin_mul_div_smul_le_of_boundedVariationOn_of_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η : ℝ} (hη : 0 < η) {g : ℝ → E} (hbv : BoundedVariationOn g (Icc 0 η))
    (hg0 : g 0 = 0) (ω : ℝ) :
    ‖∫ t in (0 : ℝ)..η, (Real.sin (ω * t) / t) • g t‖ ≤
      (Real.pi + 4) * (eVariationOn g (Icc 0 η)).toReal := by
  simpa [hg0] using norm_integral_sin_mul_div_smul_le_of_boundedVariationOn hη hbv ω

/-- **Bonnet–Dirichlet oscillatory integral bound** (real scalar form): for `0 < η`, `ω : ℝ`, and
`g : ℝ → ℝ` of bounded variation on `[0, η]`, `|∫ t in 0..η, g t * (Real.sin (ω * t) / t)|` is
bounded by `(π + 4) * (|g 0| + (eVariationOn g (Icc 0 η)).toReal)`. -/
theorem abs_integral_mul_sin_div_le_of_boundedVariationOn
    {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hbv : BoundedVariationOn g (Icc 0 η)) (ω : ℝ) :
    |∫ t in (0 : ℝ)..η, g t * (Real.sin (ω * t) / t)| ≤
      (Real.pi + 4) * (|g 0| + (eVariationOn g (Icc 0 η)).toReal) := by
  simpa only [smul_eq_mul, mul_comm (Real.sin (ω * _) / _), Real.norm_eq_abs] using
    norm_integral_sin_mul_div_smul_le_of_boundedVariationOn hη hbv ω

/-- Specialization of `abs_integral_mul_sin_div_le_of_boundedVariationOn` when `g 0 = 0`. -/
theorem abs_integral_mul_sin_div_le_of_boundedVariationOn_of_zero
    {η : ℝ} (hη : 0 < η) {g : ℝ → ℝ} (hbv : BoundedVariationOn g (Icc 0 η))
    (hg0 : g 0 = 0) (ω : ℝ) :
    |∫ t in (0 : ℝ)..η, g t * (Real.sin (ω * t) / t)| ≤
      (Real.pi + 4) * (eVariationOn g (Icc 0 η)).toReal := by
  simpa [hg0] using abs_integral_mul_sin_div_le_of_boundedVariationOn hη hbv ω

end MeasureTheory
