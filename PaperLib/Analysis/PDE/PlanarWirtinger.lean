/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar Wirtinger Integration by Parts and Drift-Diffusion Complex Gradients

This module establishes planar Wirtinger integration-by-parts identities on unit disks and
half-disks, the Vekua-type complex-gradient identity for `C²` solutions of the constant-drift
planar elliptic equation `(1 / 2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0`, and affine-rescaling identities
for Haar `L¹` norms and planar drift-diffusion operators.

## Main results

* `PaperLib.Analysis.PDE.wirtinger_ibp_halfBall`: Wirtinger integration by parts on a planar
  half-ball `{z : ℂ | a < z.im}` with boundary term on `z.im = a`.
* `PaperLib.Analysis.PDE.wirtinger_ibp_ball`: Wirtinger integration by parts on the planar unit
  disk.
* `PaperLib.Analysis.PDE.complexGrad_wirtinger_of_driftPDE`: Vekua-type complex-gradient identity
  for rotated complex gradients of `C²` drift-diffusion solutions.
* `PaperLib.Analysis.PDE.integrableOn_affine_rescale`: affine-rescaling `L¹` bound for additive
  Haar measures.
* `PaperLib.Analysis.PDE.affine_rescale_driftPDE`: affine-rescaling invariance of the constant-drift
  planar elliptic equation.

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

namespace PaperLib.Analysis.PDE

public section

/-- Wirtinger integration by parts on a planar half-ball `{z : ℂ | a < z.im}` for a `C¹`
compactly supported test function `ψ` supported in `ball 0 1` and `f ∈ C¹(ball 0 1 ∩ {Im z ≥ a})`.
-/
theorem wirtinger_ibp_halfBall (a : ℝ) (ha1 : a ≤ 1) (c : ℂ) {ψ f : ℂ → ℂ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ ball (0 : ℂ) 1)
    (hf_c1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1 ∩ {z : ℂ | a ≤ z.im})) :
    ∫ z in {z : ℂ | a < z.im}, (fderiv ℝ ψ z 1 + c * fderiv ℝ ψ z Complex.I) * f z =
      -(∫ z in {z : ℂ | a < z.im}, ψ z * (fderiv ℝ f z 1 + c * fderiv ℝ f z Complex.I)) -
        c * ∫ x : ℝ, ψ ((x : ℂ) + (a : ℂ) * Complex.I) * f ((x : ℂ) + (a : ℂ) * Complex.I) := by
  let K : Set ℂ := tsupport ψ; let S : Set ℂ := {z : ℂ | a ≤ z.im}
  let Hpos : Set ℂ := ball (0 : ℂ) 1 ∩ S
  have hK_box : ∀ x y : ℝ, (1 ≤ |x| ∨ 1 ≤ |y|) →
      (x : ℂ) + (y : ℂ) * Complex.I ∉ K := fun x y hxy h ↦ by
    have hlt : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ < 1 := by
      simpa [mem_ball, dist_zero_right] using hψ_sub h
    have hre : |x| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    have him : |y| ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
    rcases hxy with hx | hy <;> linarith
  have hψ0 : ∀ z ∉ K, ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hfψ0 : ∀ z ∉ K, fderiv ℝ ψ z = 0 := fun z hz ↦
    (Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hz] with u hu; exact hψ0 u hu)).trans
      (hasFDerivAt_const (0 : ℂ) z).fderiv
  have hUD : UniqueDiffOn ℝ Hpos := by
    have hconv : Convex ℝ S := fun x hx y hy c₁ c₂ hc₁ hc₂ _ ↦ by
      change a ≤ (c₁ • x + c₂ • y).im; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [show a ≤ x.im from hx, show a ≤ y.im from hy]
    have hint : (interior S).Nonempty := ⟨((a + 1 : ℝ) : ℂ) * Complex.I,
      interior_maximal (fun z hz ↦ show a ≤ z.im from le_of_lt hz)
        (isOpen_lt continuous_const Complex.continuous_im) (by simp)⟩
    simpa [Hpos, inter_comm] using (uniqueDiffOn_convex hconv hint).inter isOpen_ball
  have hcont_S : ∀ (g : ℂ → ℂ), ContinuousOn g Hpos → (∀ z ∉ K, g z = 0) →
      ContinuousOn g S ∧ IntegrableOn g {z : ℂ | a < z.im} volume := fun g hg hg0 ↦ by
    have hcs : ContinuousOn g S := fun z hz ↦ by
      by_cases hzb : z ∈ ball (0 : ℂ) 1
      · exact (hg z ⟨hzb, hz⟩).mono_of_mem_nhdsWithin (by
          have h := inter_mem_nhdsWithin S (isOpen_ball.mem_nhds hzb)
          rwa [inter_comm] at h)
      · exact (continuousAt_const.congr (Filter.EventuallyEq.symm (by
          filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds (fun h ↦ hzb (hψ_sub h))] with u hu
          exact hg0 u hu))).continuousWithinAt
    have hKpos : IsCompact (K ∩ S) :=
      hψ_cpt.inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hint_K : IntegrableOn g (K ∩ S) volume :=
      (hcs.mono inter_subset_right).integrableOn_compact hKpos
    have hS_i : IntegrableOn g S volume := by
      rw [← integrable_indicator_iff
        (isClosed_le continuous_const Complex.continuous_im).measurableSet]
      rw [← integrable_indicator_iff hKpos.measurableSet] at hint_K
      refine hint_K.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hzs : z ∈ S
      · by_cases hzK : z ∈ K
        · simp [S, hzs, hzK]
        · simp [S, hzs, hzK, hg0 z hzK]
      · simp [S, hzs]
    exact ⟨hcs, hS_i.mono_set fun z hz ↦ show a ≤ z.im from le_of_lt hz⟩
  have hF_ci : ∀ w : ℂ, ContinuousOn (fun z ↦ fderiv ℝ ψ z w * f z) S ∧
      IntegrableOn (fun z ↦ fderiv ℝ ψ z w * f z) {z : ℂ | a < z.im} volume := fun w ↦
    hcont_S _ (((hψ_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul
      hf_c1.continuousOn) fun z hz ↦ by simp [hfψ0 z hz]
  have hG_ci : ∀ w : ℂ, ContinuousOn (fun z ↦ ψ z * fderivWithin ℝ f Hpos z w) S ∧
      IntegrableOn (fun z ↦ ψ z * fderivWithin ℝ f Hpos z w) {z : ℂ | a < z.im} volume := fun w ↦
    hcont_S _ (hψ_c1.continuous.continuousOn.mul
      ((hf_c1.continuousOn_fderivWithin hUD le_rfl).clm_apply continuousOn_const))
      fun z hz ↦ by simp [hψ0 z hz]
  have hopen_pp : IsOpen (ball (0 : ℂ) 1 ∩ {z : ℂ | a < z.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hderiv_seg : ∀ (γ : ℝ → ℂ) (vC : ℂ) (t : ℝ), Continuous γ → HasDerivAt γ vC t →
      a < (γ t).im → HasDerivAt (fun s ↦ ψ (γ s) * f (γ s))
        (fderiv ℝ ψ (γ t) vC * f (γ t) + ψ (γ t) * fderivWithin ℝ f Hpos (γ t) vC) t := by
    intro γ vC t hγc hγd him
    by_cases hzb : γ t ∈ ball (0 : ℂ) 1
    · have hmem : Hpos ∈ 𝓝 (γ t) :=
        Filter.mem_of_superset (hopen_pp.mem_nhds ⟨hzb, him⟩)
          fun u ⟨hu1, hu2⟩ ↦ ⟨hu1, show a ≤ u.im from le_of_lt hu2⟩
      have hf_at : HasFDerivAt f (fderivWithin ℝ f Hpos (γ t)) (γ t) := by
        rw [fderivWithin_of_mem_nhds hmem]
        exact ((hf_c1.differentiableOn one_ne_zero _ ⟨hzb, him.le⟩).differentiableAt
          hmem).hasFDerivAt
      exact ((hψ_c1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγd).mul
        (hf_at.comp_hasDerivAt t hγd)
    · have hzK : γ t ∈ Kᶜ := fun hm ↦ hzb (hψ_sub hm)
      have h0 : (0 : ℂ) = fderiv ℝ ψ (γ t) vC * f (γ t) +
          ψ (γ t) * fderivWithin ℝ f Hpos (γ t) vC := by simp [hψ0 _ hzK, hfψ0 _ hzK]
      exact h0 ▸ (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [(hψ_cpt.isClosed.isOpen_compl.preimage hγc).mem_nhds hzK] with s hs
        rw [hψ0 _ hs, zero_mul])
  have hmp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hemb := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hsymm : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := fun p ↦ Complex.equivRealProd_symm_apply p
  have hpre_pos : Complex.measurableEquivRealProd.symm ⁻¹' {z : ℂ | a < z.im} =
      (univ : Set ℝ) ×ˢ Ioi a := by ext ⟨x, y⟩; simp
  have hsum_x : ∫ z in {z : ℂ | a < z.im},
      (fderiv ℝ ψ z 1 * f z + ψ z * fderivWithin ℝ f Hpos z 1) = 0 := by
    rw [← hmp.setIntegral_preimage_emb hemb _ {z : ℂ | a < z.im}, hpre_pos, Measure.volume_eq_prod,
      ← Measure.prod_restrict, integral_prod_symm _
      (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre_pos]
          exact (hmp.integrableOn_comp_preimage hemb).mpr ((hF_ci 1).2.add (hG_ci 1).2)),
      Measure.restrict_univ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : a < y) ↦ ?_
    simp only [hsymm]; let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * Complex.I
    have hγc : Continuous γ := Complex.continuous_ofReal.add continuous_const
    rw [show ∫ x : ℝ, (fderiv ℝ ψ (γ x) 1 * f (γ x) + ψ (γ x) * fderivWithin ℝ f Hpos (γ x) 1) =
        ∫ x in (-1 : ℝ)..1,
          (fderiv ℝ ψ (γ x) 1 * f (γ x) + ψ (γ x) * fderivWithin ℝ f Hpos (γ x) 1) by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot := hK_box x y (Or.inl (by
          by_contra hlt; rw [not_le, abs_lt] at hlt; exact hx ⟨hlt.1, hlt.2.le⟩))
        simp [γ, hψ0 _ hnot, hfψ0 _ hnot]).symm]
    have hd : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun s ↦ ψ (γ s) * f (γ s))
        (fderiv ℝ ψ (γ x) 1 * f (γ x) + ψ (γ x) * fderivWithin ℝ f Hpos (γ x) 1) x := fun x _ ↦
      hderiv_seg γ 1 x hγc
        (by simpa [γ] using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I))
        (by simpa [γ] using hy)
    have hc := ((hF_ci 1).1.comp_continuous hγc fun x ↦ show a ≤ (γ x).im by simp [γ, hy.le]).add
      ((hG_ci 1).1.comp_continuous hγc fun x ↦ show a ≤ (γ x).im by simp [γ, hy.le])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
      hψ0 _ (hK_box 1 y (Or.inl (by norm_num))), hψ0 _ (hK_box (-1) y (Or.inl (by norm_num)))]; ring
  have hsum_y : ∫ z in {z : ℂ | a < z.im},
      (fderiv ℝ ψ z Complex.I * f z + ψ z * fderivWithin ℝ f Hpos z Complex.I) =
      -∫ x : ℝ, ψ ((x : ℂ) + (a : ℂ) * Complex.I) * f ((x : ℂ) + (a : ℂ) * Complex.I) := by
    rw [← hmp.setIntegral_preimage_emb hemb _ {z : ℂ | a < z.im}, hpre_pos, Measure.volume_eq_prod,
      setIntegral_prod _ (by rw [← Measure.volume_eq_prod, ← hpre_pos]
                             exact (hmp.integrableOn_comp_preimage hemb).mpr
                               ((hF_ci Complex.I).2.add (hG_ci Complex.I).2)),
      Measure.restrict_univ]
    have hinner : ∀ x : ℝ, ∫ y in Ioi a,
        (fderiv ℝ ψ ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I * f ((x : ℂ) + (y : ℂ) * Complex.I) +
          ψ ((x : ℂ) + (y : ℂ) * Complex.I) *
            fderivWithin ℝ f Hpos ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) =
        -(ψ ((x : ℂ) + (a : ℂ) * Complex.I) * f ((x : ℂ) + (a : ℂ) * Complex.I)) := fun x ↦ by
      let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * Complex.I
      have hγc : Continuous γ :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have heq_sub := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        (s := Ioc a 1) (t := Ioi a)
        (f := fun y : ℝ ↦ fderiv ℝ ψ (γ y) Complex.I * f (γ y) +
          ψ (γ y) * fderivWithin ℝ f Hpos (γ y) Complex.I)
        measurableSet_Ioi.nullMeasurableSet (fun _ hy ↦ hy.1)
        (Filter.Eventually.of_forall fun y hy ↦ by
          have hy1 : 1 < y := by by_contra hle; push Not at hle; exact hy.2 ⟨hy.1, hle⟩
          have hnot := hK_box x y
            (Or.inr (by rw [abs_of_pos (lt_trans zero_lt_one hy1)]; exact hy1.le))
          simp [γ, hψ0 _ hnot, hfψ0 _ hnot])
      rw [heq_sub, ← intervalIntegral.integral_of_le ha1]
      have hψf := (hcont_S (fun z ↦ ψ z * f z)
        (hψ_c1.continuous.continuousOn.mul hf_c1.continuousOn)
        fun z hz ↦ by simp [hψ0 z hz]).1
      have hmaps_y : MapsTo γ (Icc a 1) S := fun y hy ↦ show a ≤ (γ y).im by simp [γ, hy.1]
      have hd : ∀ y ∈ Ioo a 1, HasDerivAt (fun s ↦ ψ (γ s) * f (γ s))
          (fderiv ℝ ψ (γ y) Complex.I * f (γ y) + ψ (γ y) * fderivWithin ℝ f Hpos (γ y) Complex.I)
          y := fun y hy ↦ hderiv_seg γ Complex.I y hγc
        (by simpa [γ] using
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ))
        (by simpa [γ] using hy.1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha1
        (by simpa [Function.comp_def, γ] using hψf.comp hγc.continuousOn hmaps_y) hd
        ((((hF_ci Complex.I).1.comp hγc.continuousOn hmaps_y).add
          ((hG_ci Complex.I).1.comp hγc.continuousOn hmaps_y)).intervalIntegrable_of_Icc ha1),
        hψ0 _ (hK_box x 1 (Or.inr (by norm_num)))]; simp [γ]
    simp_rw [hsymm, hinner]; rw [integral_neg]
  rw [integral_add (hF_ci 1).2 (hG_ci 1).2] at hsum_x
  rw [integral_add (hF_ci Complex.I).2 (hG_ci Complex.I).2] at hsum_y
  have hG_eq : ∫ z in {z : ℂ | a < z.im}, ψ z * (fderiv ℝ f z 1 + c * fderiv ℝ f z Complex.I) =
      (∫ z in {z : ℂ | a < z.im}, ψ z * fderivWithin ℝ f Hpos z 1) +
        c * ∫ z in {z : ℂ | a < z.im}, ψ z * fderivWithin ℝ f Hpos z Complex.I := by
    rw [← integral_const_mul, ← integral_add (hG_ci 1).2 ((hG_ci Complex.I).2.const_mul c)]
    refine setIntegral_congr_fun (isOpen_lt continuous_const Complex.continuous_im).measurableSet
      fun z hz ↦ ?_
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · have hmem : Hpos ∈ 𝓝 z := Filter.mem_of_superset (hopen_pp.mem_nhds ⟨hzb, hz⟩)
        fun u ⟨hu1, hu2⟩ ↦ ⟨hu1, show a ≤ u.im from le_of_lt hu2⟩
      rw [fderivWithin_of_mem_nhds hmem]; ring
    · simp [hψ0 z (fun h ↦ hzb (hψ_sub h))]
  rw [show (fun z : ℂ ↦ (fderiv ℝ ψ z 1 + c * fderiv ℝ ψ z Complex.I) * f z) =
        fun z ↦ fderiv ℝ ψ z 1 * f z + c * (fderiv ℝ ψ z Complex.I * f z) by ext z; ring,
    integral_add (hF_ci 1).2 ((hF_ci Complex.I).2.const_mul c), integral_const_mul, hG_eq]
  linear_combination hsum_x + c * hsum_y

/-- Wirtinger integration by parts on the planar unit disk for `ψ ∈ C¹_c(ball 0 1)` and
`f ∈ C¹(ball 0 1)`. -/
theorem wirtinger_ibp_ball {ψ f : ℂ → ℂ} (c : ℂ) (hψ_c1 : ContDiff ℝ 1 ψ)
    (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ ball (0 : ℂ) 1)
    (hf_c1 : ContDiffOn ℝ 1 f (ball (0 : ℂ) 1)) :
    ∫ z : ℂ, (fderiv ℝ ψ z 1 + c * fderiv ℝ ψ z Complex.I) * f z =
      -∫ z : ℂ, ψ z * (fderiv ℝ f z 1 + c * fderiv ℝ f z Complex.I) := by
  have hnotK : ∀ z : ℂ, z.im ≤ -1 → z ∉ tsupport ψ := fun z hz hm ↦ by
    have hlt : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hψ_sub hm
    have h1 : 1 ≤ |z.im| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith [Complex.abs_im_le_norm z]
  have hψ0 : ∀ z ∉ tsupport ψ, ψ z = 0 := fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
  have hfψ0 : ∀ z ∉ tsupport ψ, fderiv ℝ ψ z = 0 := fun z hz ↦
    (Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hψ_cpt.isClosed.isOpen_compl.mem_nhds hz] with u hu; exact hψ0 u hu)).trans
      (hasFDerivAt_const (0 : ℂ) z).fderiv
  have h := wirtinger_ibp_halfBall (-1) (by norm_num) c hψ_c1 hψ_cpt hψ_sub
    (hf_c1.mono inter_subset_left)
  have hfull : ∀ (G : ℂ → ℂ), (∀ z ∉ tsupport ψ, G z = 0) →
      ∫ z in {z : ℂ | -1 < z.im}, G z = ∫ z : ℂ, G z := fun G hG0 ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hG0 z (hnotK z (not_lt.mp hz))
  have hbd : ∫ x : ℝ, ψ ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
      f ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) = 0 :=
    integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.zero_apply]; rw [hψ0 _ (hnotK _ (by simp)), zero_mul])
  rw [hfull _ (fun z hz ↦ by simp [hfψ0 z hz]), hfull _ (fun z hz ↦ by simp [hψ0 z hz]),
    hbd, mul_zero, sub_zero] at h
  exact h

/-- Vekua-type complex-gradient identity for a `C²` solution `v` of the planar drift-diffusion
equation `(1 / 2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` on an open set `U ⊆ ℝ²` rotated by a unit complex
phase `u` (`‖u‖ = 1`). -/
theorem complexGrad_wirtinger_of_driftPDE {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 2 v U) {mu1 mu2 : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    {x y : ℝ} (hxy : (x, y) ∈ U)
    (hpde : (1 / 2 : ℝ) * (deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x +
        deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y) -
      mu1 * deriv (fun r ↦ v (r, y)) x + mu2 * deriv (fun r ↦ v (x, r)) y = 0) :
    let g : ℂ → ℂ := fun z ↦
      ((fderiv ℝ v (z.re, z.im) (1, 0) : ℝ) : ℂ) -
        ((fderiv ℝ v (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I
    let lam : ℂ := (mu1 : ℂ) - (mu2 : ℂ) * Complex.I
    fderiv ℝ (fun z : ℂ ↦ u * g z) ((x : ℂ) + (y : ℂ) * Complex.I) 1 +
      Complex.I * fderiv ℝ (fun z : ℂ ↦ u * g z) ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I =
      lam * (u * g ((x : ℂ) + (y : ℂ) * Complex.I)) +
        (starRingEnd ℂ lam * u ^ 2) * starRingEnd ℂ (u * g ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  intro g lam; set p : ℝ × ℝ := (x, y); set z₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hv_at : ContDiffAt ℝ 2 v p := hv.contDiffAt (hU.mem_nhds hxy)
  have hfv_diff : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv_at.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hmixed : fderiv ℝ (fderiv ℝ v) p (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ v) p (1, 0) (0, 1) :=
    (hv_at.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq (0, 1) (1, 0)
  have hdx_eq : ∀ q ∈ U, deriv (fun r ↦ v (r, q.2)) q.1 = fderiv ℝ v q (1, 0) := fun q hq ↦
    (((hv.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hdy_eq : ∀ q ∈ U, deriv (fun r ↦ v (q.1, r)) q.2 = fderiv ℝ v q (0, 1) := fun q hq ↦
    (((hv.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  have hev_fd : ∀ w : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ v q w)
      ((fderiv ℝ (fderiv ℝ v) p).flip w) p := fun w ↦ by
    simpa using hfv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have hdxx : deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x =
      fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) := by
    have hloc : (fun s : ℝ ↦ deriv (fun r ↦ v (r, y)) s) =ᶠ[𝓝 x]
        fun s : ℝ ↦ fderiv ℝ v (s, y) (1, 0) := by
      filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxy]
        with s hs; exact hdx_eq (s, y) hs
    rw [hloc.deriv_eq]
    simpa [Function.comp_def] using
      (((hev_fd (1, 0)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv)
  have hdyy : deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y =
      fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) := by
    have hloc : (fun s : ℝ ↦ deriv (fun r ↦ v (x, r)) s) =ᶠ[𝓝 y]
        fun s : ℝ ↦ fderiv ℝ v (x, s) (0, 1) := by
      filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxy]
        with s hs; exact hdy_eq (x, s) hs
    rw [hloc.deriv_eq]
    simpa [Function.comp_def] using
      (((hev_fd (0, 1)).comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv)
  have hz₀p : Complex.equivRealProdCLM z₀ = p := by simp [z₀, p, Complex.equivRealProdCLM_apply]
  have hcomp_fd : ∀ w : ℝ × ℝ, HasFDerivAt (fun z : ℂ ↦ (fderiv ℝ v (z.re, z.im) w : ℂ))
      (Complex.ofRealCLM.comp (((fderiv ℝ (fderiv ℝ v) p).flip w).comp
        Complex.equivRealProdCLM.toContinuousLinearMap)) z₀ := fun w ↦ by
    have hev' : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ v q w)
        ((fderiv ℝ (fderiv ℝ v) p).flip w) (Complex.equivRealProdCLM z₀) := hz₀p.symm ▸ hev_fd w
    simpa [Function.comp_def, Complex.equivRealProdCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp z₀ (hev'.comp z₀ Complex.equivRealProdCLM.hasFDerivAt)
  have hu_fd : HasFDerivAt (fun z : ℂ ↦ u * g z) _ z₀ :=
    ((hcomp_fd (1, 0)).sub ((hcomp_fd (0, 1)).mul_const Complex.I)).const_mul u
  have h1 : fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ 1 =
      u * ((fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) : ℂ) -
        (fderiv ℝ (fderiv ℝ v) p (1, 0) (0, 1) : ℂ) * Complex.I) := by
    rw [hu_fd.fderiv]; simp [Complex.equivRealProdCLM_apply, Complex.ofRealCLM_apply, mul_comm]
  have hI : fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ Complex.I =
      u * ((fderiv ℝ (fderiv ℝ v) p (0, 1) (1, 0) : ℂ) -
        (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ) * Complex.I) := by
    rw [hu_fd.fderiv]; simp [Complex.equivRealProdCLM_apply, Complex.ofRealCLM_apply, mul_comm]
  rw [hdx_eq p hxy, hdy_eq p hxy, hdxx, hdyy] at hpde
  have hpdeC : ((fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) : ℂ) +
      (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ)) =
      2 * ((mu1 : ℂ) * (fderiv ℝ v p (1, 0) : ℂ) - (mu2 : ℂ) * (fderiv ℝ v p (0, 1) : ℂ)) := by
    exact_mod_cast (by linarith : fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) =
      2 * (mu1 * fderiv ℝ v p (1, 0) - mu2 * fderiv ℝ v p (0, 1)))
  have huc : u ^ 2 * starRingEnd ℂ u = u := by
    have hu_conj : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hu]; norm_num
    calc u ^ 2 * starRingEnd ℂ u = u * (u * starRingEnd ℂ u) := by ring
      _ = u := by rw [hu_conj, mul_one]
  have hgz₀ : g z₀ = (fderiv ℝ v p (1, 0) : ℂ) - (fderiv ℝ v p (0, 1) : ℂ) * Complex.I := by
    simp [g, z₀, p]
  have hlhs : fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ 1 +
      Complex.I * fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ Complex.I =
      u * ((fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) : ℂ) +
        (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ)) := by
    rw [h1, hI, hmixed]
    linear_combination -u * (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ) * Complex.I_sq
  rw [hlhs, hpdeC, map_mul, show starRingEnd ℂ lam = (mu1 : ℂ) + (mu2 : ℂ) * Complex.I by
    simp [lam, sub_eq_add_neg], show starRingEnd ℂ (g z₀) =
    (fderiv ℝ v p (1, 0) : ℂ) + (fderiv ℝ v p (0, 1) : ℂ) * Complex.I by
    rw [hgz₀]; simp [sub_eq_add_neg], hgz₀]
  simp only [lam]
  linear_combination -2 * u * (mu2 : ℂ) * (fderiv ℝ v p (0, 1) : ℂ) * Complex.I_sq -
    (((mu1 : ℂ) + (mu2 : ℂ) * Complex.I) *
      ((fderiv ℝ v p (1, 0) : ℂ) + (fderiv ℝ v p (0, 1) : ℂ) * Complex.I)) * huc

/-- Affine-rescaling `L¹` integrability and norm bound for an additive Haar measure on a
finite-dimensional real normed space. -/
theorem integrableOn_affine_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

/-- Affine-rescaling invariance of the constant-drift planar elliptic equation
`(1 / 2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0`: rescaling by `ρ` multiplies the drift by `ρ`. -/
theorem affine_rescale_driftPDE {v : ℝ × ℝ → ℝ} {x₀ y₀ ρ mu1 mu2 ξ η : ℝ}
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

end

end PaperLib.Analysis.PDE
