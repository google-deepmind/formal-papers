module

public import PaperLib.Analysis.EllipticPDE.BoundaryLocal

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Local Boundary Gradient Interpolation via Odd Reflection

This module establishes the local boundary `W^{2,p}` gradient interpolation inequality near any
boundary point `x₀ ∈ frontier Ω` of a `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`):

* `TauCeti.PDE.exists_local_boundary_grad_interp`: flattening the boundary via a `C^{1,1}` chart,
  multiplying by a smooth cutoff, extending by zero to `normalHalfSpace 0`, applying odd
  reflection to obtain a global `W^{2,p}(ℝⁿ)` function, and invoking global `W^{2,p}`
  interpolation yields an open neighborhood `W ∋ x₀` and constants `A₁, A₂, A₃ ≥ 0` such that
  every `u ∈ W^{2,p}(Ω)` with `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)` and every `ε > 0` satisfy
  `‖∇u‖_{Lᵖ(Ω ∩ W)} ≤ ε (A₁ ‖D²u‖ + A₂ ‖∇u‖ + A₃ ‖u‖) + (A₃ / ε) ‖u‖`.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Gradient ContDiff Topology

namespace TauCeti.PDE

/-! ### Odd-reflection norm bound and flat-boundary cutoff interpolation -/

section FlatBoundaryInterp

/-- Norm bound `‖T‖ ≤ 2 ‖g‖` when `T ∈ Lᵖ(⊤)` is a.e. an odd-reflection combination of `g` on
`normalHalfSpace 0`. -/
private lemma norm_le_two_mul_of_ae_normalReflection {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : Lp G p ((volume : Measure (WithLp 2 (ℝ × E))).restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))))
    (g : Lp G p ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) 0)))
    (S : G → G) (hS : ∀ v, ‖S v‖ ≤ ‖v‖)
    (hT : (T : WithLp 2 (ℝ × E) → G) =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator g x -
        S ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator g
          (normalReflection E 0 x))) :
    ‖T‖ ≤ 2 * ‖g‖ := by
  let H : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hHm : MeasurableSet H := (normalHalfSpace (E := E) 0).isOpen.measurableSet
  let h₁ : WithLp 2 (ℝ × E) → G := H.indicator g
  have hh₁_mem : MemLp h₁ p volume :=
    (memLp_indicator_iff_restrict hHm.nullMeasurableSet).2 (Lp.memLp g)
  have hh₁_norm : eLpNorm h₁ p volume = eLpNorm g p (volume.restrict H) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hHm.nullMeasurableSet
  have hmp : MeasurePreserving (normalReflection E 0) (volume : Measure (WithLp 2 (ℝ × E)))
      volume := measurePreserving_normalReflection 0
  let f₁ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ‖h₁ x‖
  let f₂ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ‖h₁ (normalReflection E 0 x)‖
  have hf₁_norm : eLpNorm f₁ p volume = eLpNorm h₁ p volume :=
    eLpNorm_norm h₁ hh₁_mem.aestronglyMeasurable
  have hf₂_norm : eLpNorm f₂ p volume = eLpNorm h₁ p volume := by
    have hcomp := eLpNorm_comp_measurePreserving (p := p) (f := normalReflection E 0) (g := f₁)
      hh₁_mem.aestronglyMeasurable.norm hmp
    exact hcomp.trans hf₁_norm
  have hμ_eq : (volume : Measure (WithLp 2 (ℝ × E))).restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hT_meas : AEStronglyMeasurable (T : WithLp 2 (ℝ × E) → G) volume :=
    (Lp.aestronglyMeasurable T).mono_measure hμ_eq.ge
  have hbound : eLpNorm T p volume ≤ 2 * eLpNorm g p (volume.restrict H) := by
    calc eLpNorm T p volume
        ≤ eLpNorm (f₁ + f₂) p volume := by
          refine eLpNorm_mono_ae hT_meas ?_
          filter_upwards [hT] with x hx
          rw [hx, Pi.add_apply]
          have hnn : 0 ≤ f₁ x + f₂ x := add_nonneg (norm_nonneg _) (norm_nonneg _)
          rw [Real.norm_of_nonneg hnn]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (hS _))
      _ ≤ eLpNorm f₁ p volume + eLpNorm f₂ p volume := eLpNorm_add_le Fact.out
      _ = 2 * eLpNorm g p (volume.restrict H) := by
          rw [hf₁_norm, hf₂_norm, hh₁_norm, two_mul]
  have hT_eq : eLpNorm (T : WithLp 2 (ℝ × E) → G) p
      (volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _)) = eLpNorm T p volume :=
    congrArg (fun μ ↦ eLpNorm (T : WithLp 2 (ℝ × E) → G) p μ) hμ_eq
  rw [Lp.norm_def, Lp.norm_def, hT_eq]
  have hfin : (2 : ℝ≥0∞) * eLpNorm g p (volume.restrict H) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Lp.eLpNorm_ne_top g)
  have hreal := ENNReal.toReal_mono hfin hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  exact hreal

/-- On `H_z ∩ ball z₀ (r / 2)` where `ζ ≡ 1`, `∇v₂` agrees a.e. with the gradient of the odd
reflection `W_full`. -/
private lemma halfSpace_cutoff_grad_eq_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {H_z : Opens (WithLp 2 (ℝ × E))} (hHz_sub : H_z ≤ normalHalfSpace (E := E) 0)
    {z₀ : WithLp 2 (ℝ × E)} {r : ℝ} {ζ : WithLp 2 (ℝ × E) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_one : EqOn ζ 1 (closedBall z₀ (r / 2)))
    (v₂ w : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H_z p 2)
    (hw_val : (Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict H_z] fun z ↦ ζ z * Wkp.value 2 v₂ z)
    (W_H : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p 2)
    (hWH_val : (Wkp.value 2 W_H : _ → ℝ) =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      (H_z : Set (WithLp 2 (ℝ × E))).indicator (Wkp.value 2 w))
    (W_full : Wkp (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p 2)
    (hWf_val : (Wkp.value 2 W_full : _ → ℝ) =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (Wkp.value 2 W_H) x -
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (Wkp.value 2 W_H)
          (normalReflection E 0 x)) :
    lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)) p
        (volume.restrict ((H_z : Set _) ∩ ball z₀ (r / 2))) ≤
      ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W_full)‖ := by
  have hWf_res : Wkp.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 2 W_full = W_H := by
    refine Wkp.restrictL_eq_of_value_ae_eq le_top 2 ?_
    filter_upwards [ae_restrict_of_ae hWf_val,
      ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet] with z hz hzm
    have hnot : normalReflection E 0 z ∉ (normalHalfSpace (E := E) 0 : Set _) := by
      rw [coe_normalHalfSpace] at hzm ⊢
      simp only [mem_ofPred_eq, normalReflection_apply]
      change 0 < z.fst at hzm
      intro ha; change 0 < 2 * 0 - z.fst at ha; linarith
    rw [hz, indicator_of_mem hzm, indicator_of_notMem hnot, sub_zero]
  have hWH_res : Wkp.restrictL hHz_sub 2 W_H = w := by
    refine Wkp.restrictL_eq_of_value_ae_eq hHz_sub 2 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hHz_sub hWH_val,
      ae_restrict_mem H_z.isOpen.measurableSet] with z hz hzm
    rw [hz, indicator_of_mem hzm]
  have hgrad_eq1 : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W_H) : _ → _) =ᵐ[
      volume.restrict (normalHalfSpace (E := E) 0 : Set _)]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W_full) := by
    have h := Wkp.iteratedGradient_restrictL_ae (le_top : normalHalfSpace (E := E) 0 ≤ ⊤) 0
      (Wkp.lowerOrder 1 W_full)
    rw [← Wkp.lowerOrder_restrictL le_top 1 W_full, hWf_res] at h
    exact h
  have hgrad_eq2 : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : _ → _) =ᵐ[
      volume.restrict (H_z : Set _)]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W_H) := by
    have h := Wkp.iteratedGradient_restrictL_ae hHz_sub 0 (Wkp.lowerOrder 1 W_H)
    rw [← Wkp.lowerOrder_restrictL hHz_sub 1 W_H, hWH_res] at h
    exact h
  have hgrad_eq3 : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : _ → _) =ᵐ[
      volume.restrict (H_z : Set _)]
      fun z ↦ ζ z • Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂) z +
        Wkp.value 2 v₂ z • ∇ ζ z := by
    simpa only [Wkp.value_succ] using Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul
      (u := Wkp.lowerOrder 1 v₂) (w := Wkp.lowerOrder 1 w) hζ_cd
      (by simpa only [Wkp.value_succ] using hw_val)
  let S_ball : Set (WithLp 2 (ℝ × E)) := (H_z : Set _) ∩ ball z₀ (r / 2)
  have hgrad_ball : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂) : _ → _) =ᵐ[
      volume.restrict S_ball]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W_full) := by
    filter_upwards [ae_restrict_mem (H_z.isOpen.inter isOpen_ball).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad_eq3,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hgrad_eq2,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hHz_sub) hgrad_eq1]
      with z hz h3 h2 h1
    have hev : ζ =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz.2) fun y hy ↦
        hζ_one (ball_subset_closedBall hy)
    have hζ1 : ζ z = 1 := hζ_one (ball_subset_closedBall hz.2)
    have hg0 : ∇ ζ z = 0 := by rw [hev.gradient_eq, gradient_fun_const]
    rw [← h1, ← h2, h3, hζ1, hg0, one_smul, smul_zero, add_zero]
  refine lpNorm_le_norm_of_ae_eq_of_le ?_ hgrad_ball
  rw [Opens.coe_top, Measure.restrict_univ]
  exact Measure.restrict_le_self

/-- Value and Hessian `Lᵖ` bounds for the odd reflection `W_full` in terms of `v₂`. -/
private lemma halfSpace_cutoff_odd_refl_norms {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {H_z : Opens (WithLp 2 (ℝ × E))} {M₁ M₂ : ℝ} {ζ : WithLp 2 (ℝ × E) → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_abs : ∀ z, |ζ z| ≤ 1)
    (hζ_g : ∀ z, ‖∇ ζ z‖ ≤ M₁) (hζ_h : ∀ z, ‖fderiv ℝ (∇ ζ) z‖ ≤ M₂)
    (v₂ w : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H_z p 2)
    (hw_val : (Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict H_z] fun z ↦ ζ z * Wkp.value 2 v₂ z)
    (W_H : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) p 2)
    (hWH_val : (Wkp.value 2 W_H : _ → ℝ) =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      (H_z : Set (WithLp 2 (ℝ × E))).indicator (Wkp.value 2 w))
    (hWH_D2 : (Wkp.iteratedGradient 1 W_H : _ → _) =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      (H_z : Set (WithLp 2 (ℝ × E))).indicator (Wkp.iteratedGradient 1 w))
    (W_full : Wkp (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p 2)
    (hWf_val : (Wkp.value 2 W_full : _ → ℝ) =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (Wkp.value 2 W_H) x -
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (Wkp.value 2 W_H)
          (normalReflection E 0 x))
    (hWf_D2 : (Wkp.iteratedGradient 1 W_full : _ → _) =ᵐ[volume] fun x ↦
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (Wkp.iteratedGradient 1 W_H)
          x -
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
          ((normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator
            (Wkp.iteratedGradient 1 W_H) (normalReflection E 0 x)) ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) :
    ‖Wkp.value 2 W_full‖ ≤ 2 * ‖Wkp.value 2 v₂‖ ∧
    ‖Wkp.iteratedGradient 1 W_full‖ ≤
      2 * (‖Wkp.iteratedGradient 1 v₂‖ +
        (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)‖ + M₂ * ‖Wkp.value 2 v₂‖)) := by
  have hWf_val_norm : ‖Wkp.value 2 W_full‖ ≤ 2 * ‖Wkp.value 2 W_H‖ :=
    norm_le_two_mul_of_ae_normalReflection (E := E) (G := ℝ) (Wkp.value 2 W_full) (Wkp.value 2 W_H)
      id (fun _ ↦ le_rfl) hWf_val
  have hWf_D2_norm : ‖Wkp.iteratedGradient 1 W_full‖ ≤ 2 * ‖Wkp.iteratedGradient 1 W_H‖ := by
    let R : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) := normalLinearReflection E
    have hR : ‖R‖ ≤ 1 := norm_linearIsometryEquiv_toCLM_le (normalLinearReflection E)
    refine norm_le_two_mul_of_ae_normalReflection (E := E)
      (G := WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) (Wkp.iteratedGradient 1 W_full)
      (Wkp.iteratedGradient 1 W_H) (fun M ↦ R ∘L M ∘L R) (fun M ↦ ?_) hWf_D2
    calc ‖R ∘L M ∘L R‖ ≤ ‖R‖ * (‖M‖ * ‖R‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖M‖ * 1) := by gcongr
      _ = ‖M‖ := by ring
  have hWH_val_norm : ‖Wkp.value 2 W_H‖ ≤ ‖Wkp.value 2 w‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hWH_val]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict H_z.isOpen.measurableSet.nullMeasurableSet]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hWH_D2_norm : ‖Wkp.iteratedGradient 1 W_H‖ ≤ ‖Wkp.iteratedGradient 1 w‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hWH_D2]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict H_z.isOpen.measurableSet.nullMeasurableSet]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hw_val_norm : ‖Wkp.value 2 w‖ ≤ ‖Wkp.value 2 v₂‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hw_val] with z hz
    rw [hz, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζ_abs z)
  have hw_D2_norm := Wkp.norm_iteratedGradient_one_le_of_value_ae_eq_mul hζ_cd hζ_abs hζ_g hζ_h
    hw_val
  exact ⟨hWf_val_norm.trans
      (mul_le_mul_of_nonneg_left (hWH_val_norm.trans hw_val_norm) zero_le_two),
    hWf_D2_norm.trans (mul_le_mul_of_nonneg_left (hWH_D2_norm.trans hw_D2_norm) zero_le_two)⟩

/-- Flat-boundary cutoff gradient interpolation on `H_z ⊆ normalHalfSpace 0`, obtained by extending
`ζ v₂` by zero to `normalHalfSpace 0`, applying odd reflection to `ℝⁿ`, and invoking global
`W^{2,p}(ℝⁿ)` interpolation. -/
private lemma halfSpace_cutoff_grad_interp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {H_z V_z : Opens (WithLp 2 (ℝ × E))}
    (hHz_sub : H_z ≤ normalHalfSpace (E := E) 0)
    (hHz_eq : (H_z : Set (WithLp 2 (ℝ × E))) ∩ (V_z : Set _) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) ∩ (V_z : Set _))
    {z₀ : WithLp 2 (ℝ × E)} {r M₁ M₂ : ℝ} (_hr : 0 < r)
    {ζ : WithLp 2 (ℝ × E) → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_range : range ζ ⊆ Icc 0 1) (hζ_one : EqOn ζ 1 (closedBall z₀ (r / 2)))
    (hζ_Vz : tsupport ζ ⊆ (V_z : Set _)) (hζ_g : ∀ z, ‖∇ ζ z‖ ≤ M₁)
    (hζ_h : ∀ z, ‖fderiv ℝ (∇ ζ) z‖ ≤ M₂)
    (v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) H_z p 2)
    (hv₂_w1p0 : ∃ w₁ : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) H_z p,
      W1p.value (w₁ : W1p volume H_z p) =ᵐ[volume.restrict (H_z : Set _)]
        fun z ↦ ζ z * Wkp.value 2 v₂ z)
    {ε : ℝ} (hε : 0 < ε) :
    lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)) p
        (volume.restrict ((H_z : Set _) ∩ ball z₀ (r / 2))) ≤
      (2 * ε) * (‖Wkp.iteratedGradient 1 v₂‖ +
        (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)‖ + M₂ * ‖Wkp.value 2 v₂‖)) +
      (2 * (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / ε) * ‖Wkp.value 2 v₂‖ := by
  have hζ_abs : ∀ z, |ζ z| ≤ 1 := fun z ↦ by
    have hr := hζ_range (mem_range_self z)
    rw [abs_of_nonneg hr.1]; exact hr.2
  rcases Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hζ_cd hζ_cpt v₂ with ⟨w, hw_val⟩
  have hw_zero_off : ∀ᵐ z ∂volume.restrict (H_z : Set _),
      z ∉ tsupport ζ → Wkp.value 2 w z = 0 := by
    filter_upwards [hw_val] with z hz hzs
    rw [hz, image_eq_zero_of_notMem_tsupport hzs, zero_mul]
  have hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume H_z p := by
    rcases hv₂_w1p0 with ⟨w₁, hw₁⟩
    have hfo : Wkp.firstOrder 1 w = (w₁ : W1p volume H_z p) := by
      refine W1p.ext_value (Lp.ext ?_)
      rw [Wkp.value_firstOrder]
      exact hw_val.trans hw₁.symm
    exact hfo ▸ w₁.property
  have hHK : (normalHalfSpace (E := E) 0 : Set _) ∩ tsupport ζ ⊆ (H_z : Set _) :=
    fun z hz ↦ (hHz_eq.symm ▸ ⟨hz.1, hζ_Vz hz.2⟩ : z ∈ (H_z : Set _) ∩ (V_z : Set _)).1
  rcases Wkp.exists_value_ae_eq_indicator_of_isClosed (V := normalHalfSpace 0)
      (isClosed_tsupport ζ) hHK 2 w hw_zero_off with ⟨W_H, hWH_val⟩
  have hWH_D2 := Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (isClosed_tsupport ζ) hHK 1
    hw_zero_off hWH_val
  have hWH0 : Wkp.firstOrder 1 W_H ∈ w1p0Submodule volume (normalHalfSpace 0) p := by
    refine W1p.mem_w1p0Submodule_of_inter_eq_of_isCompact hHz_eq hζ_cpt hζ_Vz hw0 ?_ ?_
    · simpa only [Wkp.value_firstOrder] using hw_zero_off
    · simpa only [Wkp.value_firstOrder] using hWH_val
  rcases Wkp.exists_value_ae_eq_sub_comp_normalReflection W_H hWH0 with ⟨W_full, hWf_val, hWf_D2⟩
  have hLHS := halfSpace_cutoff_grad_eq_ball hHz_sub hζ_cd hζ_one v₂ w hw_val W_H hWH_val W_full
    hWf_val
  rcases halfSpace_cutoff_odd_refl_norms hζ_cd hζ_abs hζ_g hζ_h v₂ w hw_val W_H hWH_val hWH_D2
      W_full hWf_val hWf_D2 with ⟨hval_bd, hD2_bd⟩
  have hinterp := Wkp.norm_iteratedGradient_lowerOrder_le hp_top W_full hε
  calc lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)) p
        (volume.restrict ((H_z : Set _) ∩ ball z₀ (r / 2)))
      ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W_full)‖ := hLHS
    _ ≤ ε * ‖Wkp.iteratedGradient 1 W_full‖ +
          (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / ε * ‖Wkp.value 2 W_full‖ := hinterp
    _ ≤ ε * (2 * (‖Wkp.iteratedGradient 1 v₂‖ +
          (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)‖ + M₂ * ‖Wkp.value 2 v₂‖))) +
        (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / ε * (2 * ‖Wkp.value 2 v₂‖) := by gcongr
    _ = (2 * ε) * (‖Wkp.iteratedGradient 1 v₂‖ +
          (2 * M₁ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)‖ + M₂ * ‖Wkp.value 2 v₂‖)) +
        (2 * (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) ^ 2 / ε) * ‖Wkp.value 2 v₂‖ := by ring

end FlatBoundaryInterp

/-! ### Local boundary gradient interpolation on `C^{1,1}` domains -/

section LocalGradInterp

/-- `Lᵖ(H_z)` Hessian norm bound for the flattened pullback `v₂` in terms of `‖D²u‖` and `‖∇u‖`. -/
private lemma flat_pullback_hessian_norm_bound {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {K : ℝ≥0} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c)
    (hΨmaps : MapsTo Ψ V₀ U₀) (hright : RightInvOn Ψ Φ V₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΨL : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Ψ y‖ ≤ L)
    (hΨdet : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), c ≤ |(fderiv ℝ Ψ y).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega p 2)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H_V p 2)
    (hv_hess : ∀ᵐ y ∂volume.restrict (H_V : Set _),
      ‖Wkp.iteratedGradient 1 v y -
        (fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y‖ ≤
          ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
            ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖)
    (v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) H_z p 2)
    (hv₂_hess : Wkp.iteratedGradient 1 v₂ =ᵐ[volume.restrict H_z] fun z ↦
      ((splitFirstIsometry m).symm : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ∘L
        Wkp.iteratedGradient 1 v (splitFirstIsometry m z) ∘L
        (splitFirstIsometry m : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 1)))) :
    ‖Wkp.iteratedGradient 1 v₂‖ ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * L ^ 2 * ‖Wkp.iteratedGradient 1 u‖ +
      ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by
  let e := splitFirstIsometry m
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  have hmp_e : MeasurePreserving e (volume.restrict (H_z : Set _))
      (volume.restrict (H_V : Set _)) := by
    rw [hH_z]
    exact e.measurePreserving.restrict_preimage H_V.isOpen.measurableSet
  have hHV_V₀ : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ (V₀ : Set _) :=
    fun y hy ↦ (hH_V ▸ hy).2
  have hΨ_maps_HV : MapsTo Ψ (H_V : Set _) (Omega : Set _) := by
    intro y hy
    rw [hH_V] at hy
    exact (hflat _ (hΨmaps hy.2)).2 (by rw [hright hy.2]; exact hy.1)
  have hΨ_inj : InjOn Ψ (H_V : Set _) := hright.injOn.mono hHV_V₀
  have hΨ_diff : DifferentiableOn ℝ Ψ V₀ := hΨcd.differentiableOn one_ne_zero
  have hΨ_det_HV : ∀ y ∈ (H_V : Set _), c ≤ |(fderiv ℝ Ψ y).det| :=
    fun y hy ↦ hΨdet y (hHV_V₀ hy)
  obtain ⟨hgu_mem_Hz, hgu_lp_Hz⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV
    hΨ_inj hΨ_diff hΨ_det_HV (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u))
  obtain ⟨hD2u_mem_Hz, hD2u_lp_Hz⟩ := memLp_and_lpNorm_comp_psi_e_le hH_z hc hHV_V₀ hΨ_maps_HV
    hΨ_inj hΨ_diff hΨ_det_HV (Wkp.iteratedGradient 1 u)
  have hpt : ∀ᵐ z ∂volume.restrict (H_z : Set _),
      ‖Wkp.iteratedGradient 1 v₂ z‖ ≤
        L ^ 2 * ‖Wkp.iteratedGradient 1 u (Ψ (e z))‖ +
        ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))‖ := by
    filter_upwards [ae_restrict_mem H_z.isOpen.measurableSet, hv₂_hess,
      hmp_e.quasiMeasurePreserving.ae hv_hess] with z hz hD2 hrem
    have hez_V₀ : e z ∈ (V₀ : Set _) := hHV_V₀ (by rwa [hH_z] at hz)
    have hv2_eq_v : ‖Wkp.iteratedGradient 1 v₂ z‖ = ‖Wkp.iteratedGradient 1 v (e z)‖ := by
      rw [hD2, opNorm_conj_linearIsometryEquiv]
    let P_z := (fderiv ℝ Ψ (e z)).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ (e z)) ∘L
      fderiv ℝ Ψ (e z)
    have hPz : ‖P_z‖ ≤ L ^ 2 * ‖Wkp.iteratedGradient 1 u (Ψ (e z))‖ := by
      have hΨn : ‖fderiv ℝ Ψ (e z)‖ ≤ L := hΨL _ hez_V₀
      have hΨan : ‖(fderiv ℝ Ψ (e z)).adjoint‖ ≤ L := by rwa [LinearIsometryEquiv.norm_map]
      have hL0 : 0 ≤ L := hL.le
      calc ‖P_z‖
          ≤ ‖(fderiv ℝ Ψ (e z)).adjoint‖ *
              (‖Wkp.iteratedGradient 1 u (Ψ (e z))‖ * ‖fderiv ℝ Ψ (e z)‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ L * (‖Wkp.iteratedGradient 1 u (Ψ (e z))‖ * L) := by gcongr
        _ = L ^ 2 * ‖Wkp.iteratedGradient 1 u (Ψ (e z))‖ := by ring
    have hv_tri : ‖Wkp.iteratedGradient 1 v (e z)‖ ≤
        ‖P_z‖ + ‖Wkp.iteratedGradient 1 v (e z) - P_z‖ := by
      have := norm_add_le P_z (Wkp.iteratedGradient 1 v (e z) - P_z)
      rwa [add_sub_cancel] at this
    rw [hv2_eq_v]
    exact hv_tri.trans (add_le_add hPz hrem)
  have htri := Lp.norm_le_add_of_ae_norm_le
    (f := Wkp.iteratedGradient 1 v₂) (g := hD2u_mem_Hz.toLp _) (h := hgu_mem_Hz.toLp _)
    (a := L ^ 2) (b := ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ)) (sq_nonneg L)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) K.coe_nonneg)
    (by
      filter_upwards [hD2u_mem_Hz.coeFn_toLp, hgu_mem_Hz.coeFn_toLp, hpt] with z h1 h2 h4
      rw [h1, h2]; exact h4)
  rw [Lp.norm_toLp, toReal_eLpNorm, Lp.norm_toLp, toReal_eLpNorm] at htri
  calc ‖Wkp.iteratedGradient 1 v₂‖
      ≤ L ^ 2 * lpNorm (fun z ↦ Wkp.iteratedGradient 1 u (Ψ (e z))) p
          (volume.restrict (H_z : Set _)) +
        ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          lpNorm (fun z ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ (e z))) p
            (volume.restrict (H_z : Set _)) := htri
    _ ≤ L ^ 2 * (J * ‖Wkp.iteratedGradient 1 u‖) +
        ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          (J * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) := by gcongr
    _ = J * L ^ 2 * ‖Wkp.iteratedGradient 1 u‖ +
        J * ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ) *
          ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ := by ring

/-- Pullback of the local `Lᵖ(Ω ∩ W)` gradient norm to the flattened ball `H_z ∩ B_{r/2}(z₀)`. -/
private lemma local_grad_interp_pullback_bound {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _))
    (hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) =
      (splitFirstIsometry m) ⁻¹' (H_V : Set _))
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {L c : ℝ}
    (hL : 0 < L) (hc : 0 < c)
    (hΦmaps : MapsTo Φ U₀ V₀) (hleft : LeftInvOn Ψ Φ U₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΦL : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Φ x‖ ≤ L)
    (hΦdet : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))), c ≤ |(fderiv ℝ Φ x).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↔ 0 < Φ x 0)
    {z₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} {r : ℝ}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Omega p 2)
    (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) H_V p 2)
    (hv_grad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) =ᵐ[volume.restrict H_V] fun y ↦
      (fderiv ℝ Ψ y).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)))
    (v₂ : Wkp (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) H_z p 2)
    (hv₂_grad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂) =ᵐ[volume.restrict H_z] fun z ↦
      (splitFirstIsometry m).symm
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (splitFirstIsometry m z))) :
    lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
        (volume.restrict ((Omega : Set _) ∩
          ((U₀ : Set _) ∩ Φ ⁻¹' ((splitFirstIsometry m).symm ⁻¹' ball z₀ (r / 2))))) ≤
      L * (((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal *
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)) p
          (volume.restrict ((H_z : Set _) ∩ ball z₀ (r / 2)))) := by
  let e := splitFirstIsometry m
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  let W : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (U₀ : Set _) ∩ Φ ⁻¹' (e.symm ⁻¹' ball z₀ (r / 2))
  have hWo : IsOpen W :=
    hΦcd.continuousOn.isOpen_inter_preimage U₀.isOpen (isOpen_ball.preimage e.symm.continuous)
  let ΩW : Set (EuclideanSpace ℝ (Fin (m + 1))) := (Omega : Set _) ∩ W
  have hΩW_meas : MeasurableSet ΩW := (Omega.isOpen.inter hWo).measurableSet
  have hΩW_U₀ : ΩW ⊆ (U₀ : Set _) := fun x hx ↦ hx.2.1
  have hΦ_maps_ΩW : MapsTo Φ ΩW (H_V : Set _) := fun x hx ↦ by
    rw [hH_V]; exact ⟨(hflat x hx.2.1).1 hx.1, hΦmaps hx.2.1⟩
  have hΦ_inj : InjOn Φ ΩW := hleft.injOn.mono hΩW_U₀
  have hΦ_diff : DifferentiableOn ℝ Φ U₀ := hΦcd.differentiableOn one_ne_zero
  have hΦ_det_ΩW : ∀ x ∈ ΩW, c ≤ |(fderiv ℝ Φ x).det| := fun x hx ↦ hΦdet x (hΩW_U₀ hx)
  let HV_ball : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (H_V : Set _) ∩ e.symm ⁻¹' ball z₀ (r / 2)
  have hΦ_maps_ball : MapsTo Φ ΩW HV_ball := fun x hx ↦ ⟨hΦ_maps_ΩW hx, hx.2.2⟩
  have hgv_mem_ball : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)) p
      (volume.restrict HV_ball) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hgv_Φ_mem : MemLp (fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)) p
      (volume.restrict ΩW) :=
    (hgv_mem_ball.mono_measure
      (Measure.restrict_mono hΦ_maps_ball.image_subset le_rfl)).comp_restrict_of_le_abs_det
      U₀.isOpen hΦ_diff hΦ_inj hΩW_U₀ hΩW_meas hc hΦ_det_ΩW
  have hgrad_u_le_v : lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
      (volume.restrict ΩW) ≤
      L * lpNorm (fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)) p
        (volume.restrict ΩW) := by
    have hgv_x := ae_comp_of_le_abs_det U₀.isOpen hΦ_diff hΦ_inj hΩW_U₀ hΩW_meas hc hΦ_det_ΩW
      hΦ_maps_ΩW hv_grad
    refine lpNorm_le_mul_lpNorm_of_ae_le_mul
      ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      hgv_Φ_mem ?_
    filter_upwards [ae_restrict_mem hΩW_meas, hgv_x] with x hx hgv
    have hxU : x ∈ (U₀ : Set _) := hx.2.1
    rw [hleft hxU] at hgv
    have hDcomp : fderiv ℝ Ψ (Φ x) ∘L fderiv ℝ Φ x = ContinuousLinearMap.id ℝ _ :=
      fderiv_comp_fderiv_of_leftInvOn U₀.isOpen V₀.isOpen hΦcd hΨcd hΦmaps hleft hxU
    have hadj_comp : (fderiv ℝ Φ x).adjoint ∘L (fderiv ℝ Ψ (Φ x)).adjoint =
        ContinuousLinearMap.id ℝ _ := by
      rw [← ContinuousLinearMap.adjoint_comp, hDcomp, ContinuousLinearMap.adjoint_id]
    have hgu_eq : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x =
        (fderiv ℝ Φ x).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)) := by
      rw [hgv]
      simpa using (congrArg (fun T : _ →L[ℝ] _ ↦
        T (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)) hadj_comp).symm
    rw [hgu_eq]
    calc ‖(fderiv ℝ Φ x).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x))‖
        ≤ ‖(fderiv ℝ Φ x).adjoint‖ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ Φ x‖ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ L * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)‖ :=
          mul_le_mul_of_nonneg_right (hΦL x hxU) (norm_nonneg _)
  have hgv_Φ_le_v₂ : lpNorm (fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) (Φ x)) p
      (volume.restrict ΩW) ≤
      J * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v₂)) p
        (volume.restrict ((H_z : Set _) ∩ ball z₀ (r / 2))) := by
    have h1 := lpNorm_comp_restrict_le_of_mapsTo (p := p) U₀.isOpen hΦ_diff hΦ_inj hΩW_U₀
      hΩW_meas hc hΦ_det_ΩW hΦ_maps_ball hgv_mem_ball
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hJ0)
    let Hz_ball : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
      (H_z : Set _) ∩ ball z₀ (r / 2)
    have hHz_ball_pre : Hz_ball = e ⁻¹' HV_ball := by ext z; simp [Hz_ball, HV_ball, hH_z, e]
    have hmp_ball : MeasurePreserving e (volume.restrict Hz_ball) (volume.restrict HV_ball) := by
      rw [hHz_ball_pre]
      exact e.measurePreserving.restrict_preimage
        (H_V.isOpen.inter (isOpen_ball.preimage e.symm.continuous)).measurableSet
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      ← eLpNorm_comp_measurePreserving (f := e) (g := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v))
        hgv_mem_ball.aestronglyMeasurable hmp_ball]
    refine ENNReal.toReal_mono
      (((Lp.memLp _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).eLpNorm_ne_top)
      (eLpNorm_mono_ae (hgv_mem_ball.aestronglyMeasurable.comp_measurePreserving hmp_ball) ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hv₂_grad] with z hz
    rw [hz, e.symm.norm_map]
    exact le_rfl
  exact hgrad_u_le_v.trans (mul_le_mul_of_nonneg_left hgv_Φ_le_v₂ hL.le)

/-- Pure real algebraic combination for local boundary gradient interpolation. -/
private lemma local_grad_interp_combine_real
    {gu_W gv2_ball D2v2 gv2 v2 D2u gu u L J K₃ M₁ M₂ N ε : ℝ}
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hε : 0 < ε)
    (hu : 0 ≤ u)
    (hpull : gu_W ≤ L * (J * gv2_ball))
    (hflat : gv2_ball ≤ (2 * ε) * (D2v2 + (2 * M₁ * gv2 + M₂ * v2)) + (2 * N ^ 2 / ε) * v2)
    (hD2 : D2v2 ≤ J * L ^ 2 * D2u + J * K₃ * gu)
    (hgv2 : gv2 ≤ J * L * gu) (hv2 : v2 ≤ J * u) :
    gu_W ≤ ε * ((2 * L * J * (J * L ^ 2)) * D2u +
        (2 * L * J * (J * K₃ + 2 * M₁ * (J * L))) * gu +
        max (2 * L * J * (M₂ * J)) (L * J * (2 * N ^ 2 * J)) * u) +
      (max (2 * L * J * (M₂ * J)) (L * J * (2 * N ^ 2 * J)) / ε) * u := by
  let A₃ := max (2 * L * J * (M₂ * J)) (L * J * (2 * N ^ 2 * J))
  have hA₃_1 : 2 * L * J * (M₂ * J) ≤ A₃ := le_max_left _ _
  have hA₃_2 : L * J * (2 * N ^ 2 * J) ≤ A₃ := le_max_right _ _
  calc gu_W ≤ L * (J * gv2_ball) := hpull
    _ ≤ L * (J * ((2 * ε) * (D2v2 + (2 * M₁ * gv2 + M₂ * v2)) + (2 * N ^ 2 / ε) * v2)) := by
        gcongr
    _ ≤ L * (J * ((2 * ε) * ((J * L ^ 2 * D2u + J * K₃ * gu) +
          (2 * M₁ * (J * L * gu) + M₂ * (J * u))) +
        (2 * N ^ 2 / ε) * (J * u))) := by gcongr
    _ = ε * ((2 * L * J * (J * L ^ 2)) * D2u +
          (2 * L * J * (J * K₃ + 2 * M₁ * (J * L))) * gu +
          (2 * L * J * (M₂ * J)) * u) +
        ((L * J * (2 * N ^ 2 * J)) / ε) * u := by ring
    _ ≤ ε * ((2 * L * J * (J * L ^ 2)) * D2u +
          (2 * L * J * (J * K₃ + 2 * M₁ * (J * L))) * gu +
          A₃ * u) +
        (A₃ / ε) * u := by gcongr

/-- **Local boundary gradient interpolation inequality.** Near every boundary point
`x₀ ∈ frontier Ω` of a `C^{1,1}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`), there exist an open neighborhood
`W ∋ x₀` and constants `A₁, A₂, A₃ ≥ 0` (independent of `u` and `ε`) such that for every
`u ∈ W^{2,p}(Ω)` with `Wkp.firstOrder 1 u ∈ W^{1,p}_0(Ω)` and every `ε > 0`,
`‖∇u‖_{Lᵖ(Ω ∩ W)} ≤ ε (A₁ ‖D²u‖ + A₂ ‖∇u‖ + A₃ ‖u‖) + (A₃ / ε) ‖u‖`. -/
theorem exists_local_boundary_grad_interp
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (A₁ A₂ A₃ : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2),
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
        ∀ {ε : ℝ}, 0 < ε →
        lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
            (volume.restrict ((Omega : Set _) ∩ W)) ≤
          ε * (A₁ * ‖Wkp.iteratedGradient 1 u‖ +
            A₂ * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖ +
            A₃ * ‖Wkp.value 2 u‖) +
          (A₃ / ε) * ‖Wkp.value 2 u‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨U₀, V₀, Φ, Ψ, K, L, c, hx₀U, hΦx₀V, hL, hc, hΦmaps, hΨmaps, hleft, hright,
    hΦcd, hΨcd, hΦlip, hΨlip, hΦL, hΨL, hΦdet, hΨdet, hflat⟩ :=
    exists_c11_chart_bounds hn hΩ hx₀
  let e := splitFirstIsometry m
  let z₀ := e.symm (Φ x₀)
  let H_V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨{y | 0 < y 0} ∩ (V₀ : Set _),
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter V₀.isOpen⟩
  have hH_V : (H_V : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {y : EuclideanSpace ℝ (Fin (m + 1)) | 0 < y 0} ∩ (V₀ : Set _) := rfl
  let V_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨e ⁻¹' (V₀ : Set _), V₀.isOpen.preimage e.continuous⟩
  have hV_z : (V_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) = e ⁻¹' (V₀ : Set _) := rfl
  let H_z : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨e ⁻¹' (H_V : Set _), H_V.isOpen.preimage e.continuous⟩
  have hH_z : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) = e ⁻¹' (H_V : Set _) := rfl
  have hHz_sub : H_z ≤ normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 := by
    intro z hz
    have hez : e z ∈ (H_V : Set _) := by
      have hz' : z ∈ (H_z : Set _) := hz
      rwa [hH_z] at hz'
    rw [hH_V] at hez
    change z ∈ (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 : Set _)
    rw [coe_normalHalfSpace, mem_ofPred_eq]
    simpa [e, splitFirstIsometry_apply_zero] using hez.1
  have hHz_eq : (H_z : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩ (V_z : Set _) =
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin m)) 0 :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))) ∩ (V_z : Set _) := by
    ext z
    simp only [mem_inter_iff, hH_z, hV_z, mem_preimage, hH_V, mem_ofPred_eq,
      coe_normalHalfSpace]
    rw [splitFirstIsometry_apply_zero]
    tauto
  have hz₀_Vz : z₀ ∈ (V_z : Set _) := by
    rw [hV_z, mem_preimage, e.apply_symm_apply]; exact hΦx₀V
  obtain ⟨r_V, hr_V, hball_V⟩ := Metric.isOpen_iff.1 V_z.isOpen z₀ hz₀_Vz
  let r := r_V / 2
  have hr : 0 < r := half_pos hr_V
  have hcb_Vz : closedBall z₀ r ⊆ (V_z : Set _) :=
    (closedBall_subset_ball (half_lt_self hr_V)).trans hball_V
  obtain ⟨c_cut, hc_cut, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
  obtain ⟨ζ, hζ_cd, hζ_range, hζ_one, hζ_ts, hζ_g, hζ_h⟩ :=
    hcut z₀ (half_pos hr).le (half_lt_self hr)
  have hζ_cpt : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ r)
      ((subset_tsupport ζ).trans hζ_ts)
  have hζ_Vz : tsupport ζ ⊆ (V_z : Set _) := hζ_ts.trans hcb_Vz
  let M₁ := c_cut / (r - r / 2)
  let M₂ := c_cut / (r - r / 2) ^ 2
  have hM₁0 : 0 ≤ M₁ := div_nonneg hc_cut (by linarith)
  have hM₂0 : 0 ≤ M₂ := div_nonneg hc_cut (sq_nonneg _)
  let W : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    (U₀ : Set _) ∩ Φ ⁻¹' (e.symm ⁻¹' ball z₀ (r / 2))
  have hWo : IsOpen W :=
    hΦcd.continuousOn.isOpen_inter_preimage U₀.isOpen (isOpen_ball.preimage e.symm.continuous)
  have hx₀W : x₀ ∈ W := ⟨hx₀U, by
    rw [mem_preimage, mem_preimage]
    exact mem_ball_self (half_pos hr)⟩
  let J := ((ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal).toReal
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  let K₃ : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3 * (K : ℝ)
  have hK₃0 : 0 ≤ K₃ := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) K.coe_nonneg
  let N : ℝ := (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ)
  let A₁ := 2 * L * J * (J * L ^ 2)
  let A₂ := 2 * L * J * (J * K₃ + 2 * M₁ * (J * L))
  let A₃ := max (2 * L * J * (M₂ * J)) (L * J * (2 * N ^ 2 * J))
  have hA₁0 : 0 ≤ A₁ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL.le) hJ0)
    (mul_nonneg hJ0 (sq_nonneg L))
  have hA₂0 : 0 ≤ A₂ := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL.le) hJ0)
    (add_nonneg (mul_nonneg hJ0 hK₃0)
      (mul_nonneg (mul_nonneg zero_le_two hM₁0) (mul_nonneg hJ0 hL.le)))
  have hA₃0 : 0 ≤ A₃ := le_max_of_le_left
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL.le) hJ0) (mul_nonneg hM₂0 hJ0))
  refine ⟨W, A₁, A₂, A₃, hWo, hx₀W, hA₁0, hA₂0, hA₃0, fun u hu0 {ε} hε ↦ ?_⟩
  rcases exists_wkp_two_c11_pullback (Nat.succ_pos m) hp_top hH_V hc hΨmaps hright hΨcd hΨlip hΨL
      hΨdet hflat u with
    ⟨v, hv_val, hv_grad, hv_hess⟩
  rcases exists_wkp_two_comp_linearIsometryEquiv (splitFirstIsometry m) hH_z v with
    ⟨v₂, _, hv₂_val, hv₂_grad, hv₂_hess⟩
  have hv₂_w1p0 := flat_pullback_cutoff_w1p0 hp_top hH_V hH_z hV_z hc hΦmaps hΨmaps hright hΦcd
    hΨcd hΨL hΨdet hflat hζ_cd hζ_cpt hζ_Vz hu0 hv_val hv₂_val
  rcases flat_pullback_norm_bounds hH_V hH_z hL hc hΨmaps hright hΨcd hΨL hΨdet hflat hv_val
      hv_grad hv₂_val hv₂_grad with
    ⟨hv₂_norm, hgrad_v₂_norm⟩
  have hflat_int := halfSpace_cutoff_grad_interp hp_top hHz_sub hHz_eq hr hζ_cd hζ_cpt hζ_range
    hζ_one hζ_Vz hζ_g hζ_h v₂ hv₂_w1p0 hε
  have hD2_v₂_norm := flat_pullback_hessian_norm_bound hH_V hH_z hL hc hΨmaps hright hΨcd hΨL
    hΨdet hflat u v hv_hess v₂ hv₂_hess
  rw [mul_assoc J (((m + 1 : ℕ) : ℝ) ^ 3) (K : ℝ)] at hD2_v₂_norm
  have hpull := local_grad_interp_pullback_bound hH_V hH_z hL hc hΦmaps hleft hΦcd hΨcd hΦL hΦdet
    hflat (z₀ := z₀) (r := r) u v hv_grad v₂ hv₂_grad
  exact local_grad_interp_combine_real hL.le hJ0 hM₁0 hM₂0 hε (norm_nonneg _)
    hpull hflat_int hD2_v₂_norm hgrad_v₂_norm hv₂_norm

end LocalGradInterp

end TauCeti.PDE
