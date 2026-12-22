module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# ACL Weak Derivatives and `L^p` Beurling Operator Bounds

This module supplies the foundational ACL-to-Sobolev and `L^p` Beurling operator estimates used to
prove `Complex.stoilow_beltrami_conjugacy`:

1. **ACL maps have weak derivatives** (`Complex.hasWeakFDerivOn_of_isACLOn_sb`,
   `Complex.hasWeakConjWirtingerDerivOn_of_isACLOn`, `Complex.memWkpLoc_two_of_isACLOn`,
   `Complex.IsKQuasiregularOn.hasWeakFDerivOn`): on any open set `U ⊆ ℂ`, a continuous ACL map with
   locally square-integrable Fréchet derivative and a.e. `ℝ`-differentiability admits `fderiv ℝ f`
   as its weak Fréchet derivative on `U`.
2. **Riesz–Thorin interpolation and translation invariance for the Beurling operator**
   (`Complex.exists_beurlingLp_mul_lt_one_sb`, `Complex.beurlingLp_ae_eq_beurlingL2`,
   `Complex.beurlingL2_translateLp`, `Complex.beurlingLp_translateLp`): interpolating
   `‖B‖_{L²} ≤ 1` and `‖B‖_{L⁴} ≤ C₄` yields an exponent `2 < p < 4` with `k * ‖B‖_{L^p} < 1` for
   every `0 ≤ k < 1`, and `beurlingLp` commutes with `L^p` translations.
-/

public section

noncomputable section

namespace Complex

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal NNReal Real Topology
  Convolution FourierTransform SchwartzMap

/-! ### Section 1: ACL maps have weak derivatives -/

section ACLWeakDeriv

private def openRect (a b c d : ℝ) : Opens ℂ :=
  ⟨{z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d},
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)⟩

private lemma locallyIntegrableOn_fderiv_of_sq {f : ℂ → ℂ} {U : Set ℂ}
    (hgrad : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) U volume) :
    LocallyIntegrableOn (fderiv ℝ f) U volume := by
  have h1 : LocallyIntegrableOn (fun z : ℂ ↦ (1 : ℝ) + ‖fderiv ℝ f z‖ ^ 2) U volume :=
    (locallyIntegrableOn_const (1 : ℝ)).add hgrad
  refine h1.mono (measurable_fderiv ℝ f).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖fderiv ℝ f z‖ - 1), norm_nonneg (fderiv ℝ f z)]

private lemma lineDeriv_eq_zero_of_notMem_tsupport {g : ℂ → ℝ} {z v : ℂ}
    (hz : z ∉ tsupport g) : lineDeriv ℝ g z v = 0 := by
  have hev : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hz
  exact (((hasFDerivAt_const (0 : ℝ) z).hasLineDerivAt v).congr_of_eventuallyEq hev).lineDeriv

private lemma hasWeakLineDerivOn_one_rect {f : ℂ → ℂ} {U : Opens ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hrect : closedComplexRect a b c d ⊆ (U : Set ℂ))
    (hcont : ContinuousOn f U) (hacl : IsACLOn U f)
    (hgrad : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) U volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z) :
    TauCeti.HasWeakLineDerivOn volume (openRect a b c d) f (fun z ↦ fderiv ℝ f z 1) 1 := by
  have hsub : (openRect a b c d : Set ℂ) ⊆ (U : Set ℂ) := fun z hz ↦
    hrect ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hf_loc : LocallyIntegrableOn f (openRect a b c d : Set ℂ) volume :=
    (hcont.mono hsub).locallyIntegrableOn (openRect a b c d).isOpen.measurableSet
  have hD_loc : LocallyIntegrableOn (fderiv ℝ f) (openRect a b c d : Set ℂ) volume :=
    (locallyIntegrableOn_fderiv_of_sq hgrad).mono_set hsub
  have hD1_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ f z 1) (openRect a b c d : Set ℂ) volume :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).locallyIntegrableOn_comp hD_loc
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hf_loc, hD1_loc, fun φ ↦ ?_⟩
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hsymm_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * I := fun p ↦ by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  have hintL : Integrable (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hf_loc φ 1
  have hintR : Integrable (fun z : ℂ ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z 1) volume :=
    φ.integrable_smul hD1_loc
  have hintL_prod : Integrable (fun p : ℝ × ℝ ↦
      lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
        f ((p.1 : ℂ) + (p.2 : ℂ) * I)) (volume.prod volume) := by
    simpa [Function.comp_def, hsymm_eq] using hmp.integrable_comp_of_integrable hintL
  have hintR_prod : Integrable (fun p : ℝ × ℝ ↦
      (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
        fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) 1) (volume.prod volume) := by
    simpa [Function.comp_def, hsymm_eq] using hmp.integrable_comp_of_integrable hintR
  rw [← hmp.integral_comp' (g := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • f z),
    ← hmp.integral_comp' (g := fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z 1)]
  simp_rw [hsymm_eq]
  rw [integral_prod_symm _ hintL_prod, integral_prod_symm _ hintR_prod, ← integral_neg]
  have hacl_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc c d),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b :=
    (hacl a b c d hab.le hcd.le hrect).1
  have hdiff_all : ∀ᵐ z : ℂ ∂volume, z ∈ (U : Set ℂ) → DifferentiableAt ℝ f z :=
    (ae_restrict_iff' U.isOpen.measurableSet).1 hdiff
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ (U : Set ℂ) →
        DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    simpa [hsymm_eq] using hmp.quasiMeasurePreserving.ae hdiff_all
  have hdiff_y : ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
      ((x : ℂ) + (y : ℂ) * I) ∈ (U : Set ℂ) →
        DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod)
  have hacl_all : ∀ᵐ y : ℝ ∂volume, y ∈ Icc c d →
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a b :=
    (ae_restrict_iff' measurableSet_Icc).1 hacl_y
  refine integral_congr_ae ?_
  filter_upwards [hacl_all, hdiff_y] with y hy_ac hy_diff
  by_cases hy : y ∈ Icc c d
  · have hmap : ContDiff ℝ ∞ (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
      Complex.ofRealCLM.contDiff.add contDiff_const
    have hφy_smooth : ContDiff ℝ ∞ (fun x : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) :=
      φ.contDiff.comp hmap
    have hφy_supp : tsupport (fun x : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) ⊆ Ioo a b := by
      refine (tsupport_comp_subset_preimage (φ : ℂ → ℝ) hmap.continuous).trans ?_
      intro x hx
      simpa using (φ.tsupport_subset hx).1
    have hφy_cpt : HasCompactSupport (fun x : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
        ((subset_tsupport _).trans (hφy_supp.trans Ioo_subset_Icc_self))
    let ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ) := ⟨_, hφy_smooth, hφy_cpt, hφy_supp⟩
    have hweak := (hy_ac hy).hasWeakLineDerivOn
    have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hline : ∀ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 =
        lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 := fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
      have h2 : HasDerivAt (ψ : ℝ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1) x :=
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h1
      have h4 := (φ.contDiff.differentiable (by simp)
        ((x : ℂ) + (y : ℂ) * I)).hasFDerivAt.hasLineDerivAt (1 : ℂ)
      simp [(h2.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv, h4.lineDeriv]
    have hderiv_ae : ∀ᵐ x : ℝ ∂volume,
        (ψ : ℝ → ℝ) x • deriv (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I)) x =
          (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1 := by
      filter_upwards [hy_diff] with x hx
      by_cases hxm : x ∈ Ioo a b
      · have hzU : (x : ℂ) + (y : ℂ) * I ∈ (U : Set ℂ) :=
          hrect ⟨⟨by simpa using hxm.1.le, by simpa using hxm.2.le⟩,
            ⟨by simpa using hy.1, by simpa using hy.2⟩⟩
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
          simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I)
        have h2 : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) + (y : ℂ) * I))
            (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1) x :=
          (hx hzU).hasFDerivAt.comp_hasDerivAt x h1
        rw [h2.deriv]
        rfl
      · have hnot : (x : ℂ) + (y : ℂ) * I ∉ tsupport (φ : ℂ → ℝ) := fun hmem ↦
          hxm (by simpa using (φ.tsupport_subset hmem).1)
        have hφ0 : (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 :=
          image_eq_zero_of_notMem_tsupport hnot
        simp [ψ, hφ0]
    have hL_eq : ∫ x : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • f ((x : ℂ) + (y : ℂ) * I) =
        ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
          f ((x : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hline x])
    rw [← hL_eq, hibp, integral_congr_ae hderiv_ae]
  · have hnot : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ∉ tsupport (φ : ℂ → ℝ) := fun x hx ↦
      hy (by have h := (φ.tsupport_subset hx).2; simpa using Ioo_subset_Icc_self h)
    have hL0 : ∀ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 = 0 := fun x ↦
      lineDeriv_eq_zero_of_notMem_tsupport (hnot x)
    have hR0 : ∀ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (hnot x)
    simp [hL0, hR0]

private lemma hasWeakLineDerivOn_I_rect {f : ℂ → ℂ} {U : Opens ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hrect : closedComplexRect a b c d ⊆ (U : Set ℂ))
    (hcont : ContinuousOn f U) (hacl : IsACLOn U f)
    (hgrad : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) U volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z) :
    TauCeti.HasWeakLineDerivOn volume (openRect a b c d) f (fun z ↦ fderiv ℝ f z I) I := by
  have hsub : (openRect a b c d : Set ℂ) ⊆ (U : Set ℂ) := fun z hz ↦
    hrect ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hf_loc : LocallyIntegrableOn f (openRect a b c d : Set ℂ) volume :=
    (hcont.mono hsub).locallyIntegrableOn (openRect a b c d).isOpen.measurableSet
  have hD_loc : LocallyIntegrableOn (fderiv ℝ f) (openRect a b c d : Set ℂ) volume :=
    (locallyIntegrableOn_fderiv_of_sq hgrad).mono_set hsub
  have hDI_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ f z I) (openRect a b c d : Set ℂ) volume :=
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).locallyIntegrableOn_comp hD_loc
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hf_loc, hDI_loc, fun φ ↦ ?_⟩
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
      (volume.prod volume) volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hsymm_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * I := fun p ↦ by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  have hintL : Integrable (fun z : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • f z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hf_loc φ I
  have hintR : Integrable (fun z : ℂ ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z I) volume :=
    φ.integrable_smul hDI_loc
  have hintL_prod : Integrable (fun p : ℝ × ℝ ↦
      lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
        f ((p.1 : ℂ) + (p.2 : ℂ) * I)) (volume.prod volume) := by
    simpa [Function.comp_def, hsymm_eq] using hmp.integrable_comp_of_integrable hintL
  have hintR_prod : Integrable (fun p : ℝ × ℝ ↦
      (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
        fderiv ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) I) (volume.prod volume) := by
    simpa [Function.comp_def, hsymm_eq] using hmp.integrable_comp_of_integrable hintR
  rw [← hmp.integral_comp' (g := fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • f z),
    ← hmp.integral_comp' (g := fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ f z I)]
  simp_rw [hsymm_eq]
  rw [integral_prod _ hintL_prod, integral_prod _ hintR_prod, ← integral_neg]
  have hacl_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a b),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) c d :=
    (hacl a b c d hab.le hcd.le hrect).2
  have hdiff_all : ∀ᵐ z : ℂ ∂volume, z ∈ (U : Set ℂ) → DifferentiableAt ℝ f z :=
    (ae_restrict_iff' U.isOpen.measurableSet).1 hdiff
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ (U : Set ℂ) →
        DifferentiableAt ℝ f ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    simpa [hsymm_eq] using hmp.quasiMeasurePreserving.ae hdiff_all
  have hdiff_x : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume,
      ((x : ℂ) + (y : ℂ) * I) ∈ (U : Set ℂ) →
        DifferentiableAt ℝ f ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod hdiff_prod
  have hacl_all : ∀ᵐ x : ℝ ∂volume, x ∈ Icc a b →
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) c d :=
    (ae_restrict_iff' measurableSet_Icc).1 hacl_x
  refine integral_congr_ae ?_
  filter_upwards [hacl_all, hdiff_x] with x hx_ac hx_diff
  by_cases hx : x ∈ Icc a b
  · have hmap : ContDiff ℝ ∞ (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    have hφx_smooth : ContDiff ℝ ∞ (fun y : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) :=
      φ.contDiff.comp hmap
    have hφx_supp : tsupport (fun y : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) ⊆ Ioo c d := by
      refine (tsupport_comp_subset_preimage (φ : ℂ → ℝ) hmap.continuous).trans ?_
      intro y hy
      simpa using (φ.tsupport_subset hy).2
    have hφx_cpt : HasCompactSupport (fun y : ℝ ↦ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := c) (b := d))
        ((subset_tsupport _).trans (hφx_supp.trans Ioo_subset_Icc_self))
    let ψ : 𝓓(⟨Ioo c d, isOpen_Ioo⟩, ℝ) := ⟨_, hφx_smooth, hφx_cpt, hφx_supp⟩
    have hweak := (hx_ac hx).hasWeakLineDerivOn
    have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hline : ∀ y : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 =
        lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I := fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
      have h2 : HasDerivAt (ψ : ℝ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I) y :=
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y h1
      have h4 := (φ.contDiff.differentiable (by simp)
        ((x : ℂ) + (y : ℂ) * I)).hasFDerivAt.hasLineDerivAt Complex.I
      simp [(h2.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv, h4.lineDeriv]
    have hderiv_ae : ∀ᵐ y : ℝ ∂volume,
        (ψ : ℝ → ℝ) y • deriv (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I)) y =
          (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I := by
      filter_upwards [hx_diff] with y hy
      by_cases hym : y ∈ Ioo c d
      · have hzU : (x : ℂ) + (y : ℂ) * I ∈ (U : Set ℂ) :=
          hrect ⟨⟨by simpa using hx.1, by simpa using hx.2⟩,
            ⟨by simpa using hym.1.le, by simpa using hym.2.le⟩⟩
        have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
          simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
        have h2 : HasDerivAt (fun t : ℝ ↦ f ((x : ℂ) + (t : ℂ) * I))
            (fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I) y :=
          (hy hzU).hasFDerivAt.comp_hasDerivAt y h1
        rw [h2.deriv]
        rfl
      · have hnot : (x : ℂ) + (y : ℂ) * I ∉ tsupport (φ : ℂ → ℝ) := fun hmem ↦
          hym (by simpa using (φ.tsupport_subset hmem).2)
        have hφ0 : (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 :=
          image_eq_zero_of_notMem_tsupport hnot
        simp [ψ, hφ0]
    have hL_eq : ∫ y : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) y 1 • f ((x : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
          f ((x : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hline y])
    rw [← hL_eq, hibp, integral_congr_ae hderiv_ae]
  · have hnot : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ∉ tsupport (φ : ℂ → ℝ) := fun y hy ↦
      hx (by have h := (φ.tsupport_subset hy).1; simpa using Ioo_subset_Icc_self h)
    have hL0 : ∀ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I = 0 := fun y ↦
      lineDeriv_eq_zero_of_notMem_tsupport (hnot y)
    have hR0 : ∀ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun y ↦
      image_eq_zero_of_notMem_tsupport (hnot y)
    simp [hL0, hR0]

private lemma exists_closedComplexRect_subset {U : Opens ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, closedComplexRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r) ⊆ (U : Set ℂ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 U.isOpen z₀ hz₀
  refine ⟨ε / 3, by linarith, fun z hz ↦ hball ?_⟩
  rw [mem_ball, dist_eq_norm]
  have hre : |z.re - z₀.re| ≤ ε / 3 := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have him : |z.im - z₀.im| ≤ ε / 3 := abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hle : ‖z - z₀‖ ≤ |z.re - z₀.re| + |z.im - z₀.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - z₀)
    simpa [Complex.sub_re, Complex.sub_im] using h
  linarith

/-- On any open set `U ⊆ ℂ`, a continuous ACL map with locally square-integrable Fréchet
derivative and a.e. `ℝ`-differentiability has `fderiv ℝ f` as its weak Fréchet derivative on `U`. -/
theorem hasWeakFDerivOn_of_isACLOn_sb {U : Opens ℂ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f U) (hacl : IsACLOn U f)
    (hgrad : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) U volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z) :
    TauCeti.HasWeakFDerivOn volume U f (fderiv ℝ f) := by
  have hf_loc : LocallyIntegrableOn f U volume :=
    hcont.locallyIntegrableOn U.isOpen.measurableSet
  refine Complex.basisOneI.hasWeakFDerivOn_of_forall hf_loc fun i ↦ ?_
  fin_cases i
  · change TauCeti.HasWeakLineDerivOn volume U f
      (fun x ↦ fderiv ℝ f x (Complex.basisOneI 0)) (Complex.basisOneI 0)
    have hb0 : Complex.basisOneI 0 = 1 := by simp [Complex.basisOneI]
    rw [hb0]
    refine TauCeti.hasWeakLineDerivOn_iff_locally.2 fun z₀ hz₀ ↦ ?_
    obtain ⟨r, hr, hrect⟩ := exists_closedComplexRect_subset hz₀
    refine ⟨openRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      hasWeakLineDerivOn_one_rect (by linarith) (by linarith) hrect hcont hacl hgrad hdiff⟩
  · change TauCeti.HasWeakLineDerivOn volume U f
      (fun x ↦ fderiv ℝ f x (Complex.basisOneI 1)) (Complex.basisOneI 1)
    have hb1 : Complex.basisOneI 1 = I := by simp [Complex.basisOneI]
    rw [hb1]
    refine TauCeti.hasWeakLineDerivOn_iff_locally.2 fun z₀ hz₀ ↦ ?_
    obtain ⟨r, hr, hrect⟩ := exists_closedComplexRect_subset hz₀
    refine ⟨openRect (z₀.re - r) (z₀.re + r) (z₀.im - r) (z₀.im + r),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      hasWeakLineDerivOn_I_rect (by linarith) (by linarith) hrect hcont hacl hgrad hdiff⟩

/-- Every continuous ACL map on an open set `U ⊆ ℂ` with locally `L²` derivative and a.e.
`ℝ`-differentiability has `planarWirtingerDerivBar f` as its weak conjugate Wirtinger derivative
on `U`. -/
theorem hasWeakConjWirtingerDerivOn_of_isACLOn {U : Opens ℂ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f U) (hacl : IsACLOn U f)
    (hgrad : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) U volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z) :
    TauCeti.HasWeakConjWirtingerDerivOn volume U f (planarWirtingerDerivBar f) := by
  have h := (hasWeakFDerivOn_of_isACLOn_sb hcont hacl hgrad hdiff).hasWeakConjWirtingerDerivOn
  have heq : (fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z I)) =
      planarWirtingerDerivBar f := by
    funext z
    simp [planarWirtingerDerivBar_apply, TauCeti.conjWirtingerDeriv_apply]
  rwa [heq] at h

/-- Every continuous ACL map on an open set `U ⊆ ℂ` with locally `L²` derivative and a.e.
`ℝ`-differentiability lies in `W^{1,2}_loc(U)`. -/
theorem memWkpLoc_two_of_isACLOn {U : Opens ℂ} {f : ℂ → ℂ}
    (hcont : ContinuousOn f U) (hacl : IsACLOn U f)
    (hgrad : LocallyIntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) U volume)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℝ f z) :
    TauCeti.MemWkpLoc 2 U 1 f := by
  rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
  have hf_loc : TauCeti.MemLpLoc 2 U f :=
    TauCeti.memLpLoc_iff.2 fun K hKU hK ↦
      (hcont.mono hKU).memLp_restrict_of_subset_isCompact hK hK.measurableSet subset_rfl 2
  have hD_loc : TauCeti.MemLpLoc 2 U (fderiv ℝ f) := by
    rw [TauCeti.memLpLoc_iff]
    intro K hKU hK
    have hsq : IntegrableOn (fun z ↦ ‖fderiv ℝ f z‖ ^ 2) K volume :=
      hgrad.integrableOn_compact_subset hKU hK
    exact (memLp_two_iff_integrable_sq_norm
      (measurable_fderiv ℝ f).aestronglyMeasurable).2 hsq
  exact ⟨hf_loc, fderiv ℝ f, hasWeakFDerivOn_of_isACLOn_sb hcont hacl hgrad hdiff,
    TauCeti.memWkpLoc_zero_iff.2 hD_loc⟩

/-- Every `K`-quasiregular map on an open set `U ⊆ ℂ` has `fderiv ℝ f` as its weak Fréchet
derivative on `U`. -/
theorem IsKQuasiregularOn.hasWeakFDerivOn {K : ℝ} {f : ℂ → ℂ} {U : Opens ℂ}
    (hf : IsKQuasiregularOn K f U) :
    TauCeti.HasWeakFDerivOn volume U f (fderiv ℝ f) := by
  rcases hf with ⟨_, hcont, hacl, hgrad, hdiff, _, _⟩
  exact hasWeakFDerivOn_of_isACLOn_sb hcont hacl hgrad hdiff

end ACLWeakDeriv

/-! ### Section 2: Riesz–Thorin interpolation and translation invariance for Beurling -/

section BeurlingLpBounds

private theorem exists_linearMap_beurlingL2 :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
        U s = (TauCeti.beurlingL2 ℂ (hs.toLp s) : ℂ →ₘ[volume] ℂ) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) :=
    { toFun := fun s ↦ (TauCeti.beurlingL2 ℂ (s.property.toLp s) : ℂ →ₘ[volume] ℂ)
      map_add' := fun a b ↦ by
        have h : TauCeti.beurlingL2 ℂ ((a + b).property.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            TauCeti.beurlingL2 ℂ (a.property.toLp a) +
              TauCeti.beurlingL2 ℂ (b.property.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 (volume : Measure ℂ) ↦ (u : ℂ →ₘ[volume] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : TauCeti.beurlingL2 ℂ ((c • a).property.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • TauCeti.beurlingL2 ℂ (a.property.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 (volume : Measure ℂ) ↦ (u : ℂ →ₘ[volume] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

private lemma simpleFunc_memLp_two_of_memLp_four {s : SimpleFunc ℂ ℂ}
    (hs4 : MemLp s 4 volume) : MemLp s 2 volume := by
  by_cases hS : (s.range.erase 0).Nonempty
  · set δ : ℝ := (s.range.erase 0).inf' hS (fun c ↦ ‖c‖)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hS).2 fun c hc ↦
      norm_pos_iff.2 (Finset.mem_erase.1 hc).1
    have hs4' : MemLp s (4 : ℕ) volume := by simpa using hs4
    have h4 : Integrable (fun z ↦ ‖s z‖ ^ 4) volume :=
      hs4'.integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun z ↦ ‖s z‖ ^ 2) volume := by
      refine (h4.const_mul (δ⁻¹ ^ 2)).mono'
        (s.aestronglyMeasurable.norm.pow 2) (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hsz : s z = 0
      · simp [hsz]
      · have hle : δ ≤ ‖s z‖ := Finset.inf'_le (f := fun c ↦ ‖c‖)
          (Finset.mem_erase.2 ⟨hsz, s.mem_range_self z⟩)
        have h1 : 1 ≤ δ⁻¹ * ‖s z‖ := by
          rw [inv_mul_eq_div, one_le_div hδ]
          exact hle
        calc ‖s z‖ ^ 2 = 1 ^ 2 * ‖s z‖ ^ 2 := by ring
          _ ≤ (δ⁻¹ * ‖s z‖) ^ 2 * ‖s z‖ ^ 2 := by gcongr
          _ = δ⁻¹ ^ 2 * ‖s z‖ ^ 4 := by ring
    exact (memLp_two_iff_integrable_sq_norm s.aestronglyMeasurable).2 h2
  · have hzero : (s : ℂ → ℂ) = 0 := by
      funext z
      by_contra hsz
      exact hS ⟨s z, Finset.mem_erase.2 ⟨hsz, s.mem_range_self z⟩⟩
    rw [hzero]
    exact MemLp.zero

/-- Riesz–Thorin interpolation between `L²` (`M₀ = 1`) and `L⁴` (`M₁ ≥ 1`) for `TauCeti.beurlingLp`:
for every `θ ∈ (0, 1)` and `p⁻¹ = (1 - θ)/2 + θ/4`, `‖beurlingLp p‖ ≤ M₁ ^ θ`. -/
theorem exists_beurlingLp_mul_lt_one_sb {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (hp1 : 1 < p) (hp_top : p ≠ ⊤),
      2 < p ∧ p < 4 ∧ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1 := by
  obtain ⟨C₄, hC₄⟩ := TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) (p := 4)
    (by norm_num) ENNReal.ofNat_ne_top
  set M₁ : ℝ≥0 := max C₄ 1
  have hM₁_pos : (0 : ℝ) < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁_ne : M₁ ≠ 0 := by exact_mod_cast hM₁_pos.ne'
  have h4 : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M₁ * eLpNorm u 4 volume := fun u ↦
    (hC₄ u).trans (by gcongr; exact le_max_left _ _)
  have h2 : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 2 volume ≤ (1 : ℝ≥0) * eLpNorm u 2 volume := fun u ↦
    ContinuousLinearMap.eLpNorm_apply_le_of_norm_le (TauCeti.beurlingL2 ℂ)
      TauCeti.norm_beurlingL2_le u
  -- Pick `θ ∈ (0, 1)` small enough that `k * (M₁ : ℝ) ^ θ < 1`.
  have hlim : Tendsto (fun θ : ℝ ↦ k * (M₁ : ℝ) ^ θ) (𝓝 0) (𝓝 (k * 1)) := by
    have hpow : Tendsto (fun θ : ℝ ↦ (M₁ : ℝ) ^ θ) (𝓝 0) (𝓝 ((M₁ : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hM₁_pos.ne').tendsto
    simpa [Real.rpow_zero] using hpow.const_mul k
  have hlt1 : k * 1 < 1 := by linarith
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), k * (M₁ : ℝ) ^ θ < 1 ∧ θ < 1 :=
    ((hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt1)).and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨θ, ⟨hθ_lt, hθ_lt1⟩, hθ_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hθ0 : 0 < θ := hθ_mem
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ0, hθ_lt1⟩
  set a : ℝ := (1 - θ) / 2 + θ / 4
  have ha_lo : (1 : ℝ) / 4 < a := by dsimp [a]; linarith
  have ha_hi : a < 1 / 2 := by dsimp [a]; linarith
  have ha_pos : 0 < a := by linarith
  set p : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hp_inv : p⁻¹ = ENNReal.ofReal a := inv_inv _
  have hp_inv_eq : p⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    rw [hp_inv]
    have h2' : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    have h4' : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h2', h4', ← ENNReal.ofReal_mul (sub_nonneg.2 hθ_lt1.le), ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
  have hp_gt2 : 2 < p := by
    rw [← ENNReal.inv_lt_inv, hp_inv]
    have : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    rw [this]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ha_hi
  have hp_lt4 : p < 4 := by
    rw [← ENNReal.inv_lt_inv, hp_inv]
    have : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [this]
    exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).2 ha_lo
  have hp1 : 1 < p := lt_trans (by norm_num) hp_gt2
  have hp_top : p ≠ ⊤ := ne_top_of_lt (hp_lt4.trans ENNReal.ofNat_lt_top)
  have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  -- Interpolate `beurlingL2` on simple functions, then extend to all `L² ∩ L^p` functions.
  obtain ⟨U, hU⟩ := exists_linearMap_beurlingL2
  have hsimple : ∀ (g : SimpleFunc ℂ ℂ) (hg : MemLp g 2 volume),
      eLpNorm (TauCeti.beurlingL2 ℂ (hg.toLp g)) p volume ≤
        ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume := by
    intro g hg
    have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U) (μ := volume)
      (ν := volume) (p₀ := 2) (p₁ := 4) (q₀ := 2) (q₁ := 4) (p := p) (q := p)
      one_le_two (by norm_num) hθ hp_inv_eq hp_inv_eq hp_top (M₀ := 1) (M₁ := M₁)
      (fun s ↦ ?_) (fun s ↦ ?_) g
    · rw [hU g hg, NNReal.one_rpow, one_mul] at key
      exact key
    · by_cases hs : MemLp s 2 volume
      · rw [hU s hs]
        exact (h2 (hs.toLp s)).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
      · have htop : eLpNorm s 2 volume = ⊤ := by
          by_contra hne
          exact hs ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_top_iff_ne_top.2 hne))
        rw [htop, ENNReal.mul_top (by simp)]
        exact le_top
    · by_cases hs : MemLp s 2 volume
      · rw [hU s hs]
        exact (h4 (hs.toLp s)).trans_eq (by rw [eLpNorm_congr_ae hs.coeFn_toLp])
      · have htop : eLpNorm s 4 volume = ⊤ := by
          by_contra hne
          exact hs (simpleFunc_memLp_two_of_memLp_four
            ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_top_iff_ne_top.2 hne)))
        rw [htop, ENNReal.mul_top (by exact_mod_cast hM₁_ne)]
        exact le_top
  have hLp : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) p volume ≤
        ((M₁ ^ θ : ℝ≥0) : ℝ≥0∞) * eLpNorm u p volume :=
    Continuous.eLpNorm_apply_le_of_forall_simpleFunc (TauCeti.beurlingL2 ℂ).continuous
      ENNReal.ofNat_ne_top hsimple
  have hnorm : ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ ≤ (M₁ ^ θ : ℝ≥0) :=
    TauCeti.norm_beurlingLp_le hp1 hp_top hLp
  refine ⟨p, hfact, hp1, hp_top, hp_gt2, hp_lt4, ?_⟩
  calc k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖
      ≤ k * ((M₁ ^ θ : ℝ≥0) : ℝ) := mul_le_mul_of_nonneg_left hnorm hk0
    _ = k * (M₁ : ℝ) ^ θ := by rw [NNReal.coe_rpow]
    _ < 1 := hθ_lt

/-- On `L² ∩ L^p`, the `L^p` Beurling operator agrees almost everywhere with the `L²` Beurling
operator. -/
theorem beurlingLp_ae_eq_beurlingL2 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {f : ℂ → ℂ} (hf2 : MemLp f 2 volume) (hfp : MemLp f p volume) :
    (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hfp.toLp f) : ℂ → ℂ) =ᵐ[volume]
      TauCeti.beurlingL2 ℂ (hf2.toLp f) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) hp1 hp_top
  have hC' : ∀ g : Lp ℂ 2 (volume : Measure ℂ), MemLp g p volume →
      eLpNorm (TauCeti.beurlingL2 ℂ g) p volume ≤ C * eLpNorm g p volume :=
    fun g _ ↦ hC g
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set T₂ : Lp ℂ 2 (volume : Measure ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℂ) :=
    (TauCeti.beurlingL2 ℂ).restrictScalars ℝ
  set Tp : Lp ℂ p (volume : Measure ℂ) →L[ℝ] Lp ℂ p (volume : Measure ℂ) :=
    (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).restrictScalars ℝ
  have hT_eq : Tp = LinearMap.strongTypeExtension T₂.toLinearMap C hC' := by
    have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℂ)) :=
      SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) hp_top
    apply ContinuousLinearMap.ext
    intro x
    exact congrFun (hd.equalizer Tp.continuous
      (LinearMap.strongTypeExtension T₂.toLinearMap C hC').continuous (funext fun u ↦ by
        apply Lp.ext
        have h1 : (Tp (u.toLp p volume) : ℂ → ℂ) =ᵐ[volume]
            TauCeti.beurlingL2 ℂ (u.toLp 2 volume) := TauCeti.beurlingLp_toLp hp1 hp_top u
        have h2 := LinearMap.strongTypeExtension_apply_of_memLp T₂.toLinearMap C hC' hp_top
          (u.toLp 2 volume)
          ((u.memLp p hp0 volume).ae_eq (u.coeFn_toLp (p := 2) (by norm_num) volume).symm)
        have hto : ((u.memLp p hp0 volume).ae_eq
            (u.coeFn_toLp (p := 2) (by norm_num) volume).symm).toLp
            (u.toLp 2 volume) = u.toLp p volume := by
          apply Lp.ext
          exact (MemLp.coeFn_toLp _).trans
            ((u.coeFn_toLp (p := 2) (by norm_num) volume).trans
              (u.coeFn_toLp (p := p) hp0 volume).symm)
        rw [hto] at h2
        exact h1.trans h2.symm)) x
  have hfp' : MemLp (hf2.toLp f : ℂ → ℂ) p volume := hfp.ae_eq hf2.coeFn_toLp.symm
  have hto : hfp'.toLp (hf2.toLp f : ℂ → ℂ) = hfp.toLp f :=
    Lp.ext (hfp'.coeFn_toLp.trans (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm))
  have key := LinearMap.strongTypeExtension_apply_of_memLp T₂.toLinearMap C hC' hp_top
    (hf2.toLp f) hfp'
  rw [← hT_eq, hto] at key
  exact key

/-- The `L²` Beurling operator commutes with translations. -/
theorem beurlingL2_translateLp (h : ℂ) (f : Lp ℂ 2 (volume : Measure ℂ)) :
    TauCeti.beurlingL2 ℂ (volume.translateLp 2 h f) =
      volume.translateLp 2 h (TauCeti.beurlingL2 ℂ f) := by
  let phase : ℂ → ℂ := fun ξ ↦ (Real.fourierChar (inner ℝ h ξ) : ℂ)
  have hphase_meas : Measurable phase := by
    have hc : Continuous phase :=
      continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id))
    exact hc.measurable
  have hphase_mem : MemLp phase ∞ volume :=
    memLp_top_of_bound hphase_meas.aestronglyMeasurable 1 (ae_of_all _ fun ξ ↦ by
      simp [phase])
  set m : Lp ℂ ∞ (volume : Measure ℂ) := hphase_mem.toLp phase
  -- First show `𝓕 (translateLp 2 h f) = m • 𝓕 f` for all `f ∈ L²` via Schwartz density.
  have hfourier_tr : ∀ g : Lp ℂ 2 (volume : Measure ℂ),
      𝓕 (volume.translateLp 2 h g) = (m • 𝓕 g : Lp ℂ 2 (volume : Measure ℂ)) := by
    have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℂ)) :=
      SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) ENNReal.ofNat_ne_top
    have hc1 : Continuous fun g : Lp ℂ 2 (volume : Measure ℂ) ↦
        𝓕 (volume.translateLp 2 h g) :=
      (MeasureTheory.Lp.fourierTransformₗᵢ ℂ ℂ).continuous.comp (volume.translateLp 2 h).continuous
    have hc2 : Continuous fun g : Lp ℂ 2 (volume : Measure ℂ) ↦
        (m • 𝓕 g : Lp ℂ 2 (volume : Measure ℂ)) := by
      have hsm : Continuous fun v : Lp ℂ 2 (volume : Measure ℂ) ↦
          (m • v : Lp ℂ 2 (volume : Measure ℂ)) := by
        have heq : (fun v : Lp ℂ 2 (volume : Measure ℂ) ↦
            (m • v : Lp ℂ 2 (volume : Measure ℂ))) =
            ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 m) := by
          funext v
          apply Lp.ext
          filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2) m v,
            (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) m v]
            with ξ h1 h2
          simp [h1, h2]
        rw [heq]
        exact ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
          volume ∞ 2 2 m).continuous
      exact hsm.comp (MeasureTheory.Lp.fourierTransformₗᵢ ℂ ℂ).continuous
    intro g
    refine congrFun (hd.equalizer hc1 hc2 (funext fun u ↦ ?_)) g
    have hu_int : Integrable (u : ℂ → ℂ) volume := u.integrable
    have huh_int : Integrable (fun z ↦ u (z + h)) volume := hu_int.comp_add_right h
    have huh_L2 : MemLp (fun z ↦ u (z + h)) 2 volume :=
      (u.memLp 2 (by norm_num) volume).comp_measurePreserving (measurePreserving_add_right volume h)
    have htr_eq : volume.translateLp 2 h (u.toLp 2 volume) = huh_L2.toLp (fun z ↦ u (z + h)) := by
      apply Lp.ext
      filter_upwards [Measure.coeFn_translateLp h (u.toLp 2 volume),
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
          (u.coeFn_toLp (p := 2) (by norm_num) volume),
        huh_L2.coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, Function.comp_apply, hz2, hz3]
    change 𝓕 (volume.translateLp 2 h (u.toLp 2 volume)) =
      (m • 𝓕 (u.toLp 2 volume) : Lp ℂ 2 (volume : Measure ℂ))
    apply Lp.ext
    rw [htr_eq]
    have hF1 : ⇑(𝓕 (huh_L2.toLp (fun z ↦ u (z + h))) : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume]
        𝓕 (fun z ↦ u (z + h)) :=
      huh_int.coeFn_fourier_toLp huh_L2
    have hF2 : ⇑(𝓕 (u.toLp 2 volume) : Lp ℂ 2 (volume : Measure ℂ)) =ᵐ[volume] 𝓕 (u : ℂ → ℂ) := by
      rw [u.toLp_of_ne_zero (by norm_num)]
      exact hu_int.coeFn_fourier_toLp (u.memLp 2 (by norm_num) volume)
    have hshift : 𝓕 (fun z : ℂ ↦ u (z + h)) = fun ξ ↦ phase ξ * 𝓕 (u : ℂ → ℂ) ξ := by
      ext ξ
      have hvec := congrFun
        (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℂ)
          (u : ℂ → ℂ) h) ξ
      have hcomm : inner ℝ ξ h = inner ℝ h ξ := real_inner_comm h ξ
      change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ)
          (fun z ↦ u (z + h)) ξ =
        phase ξ * VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℂ) (u : ℂ → ℂ) ξ
      simpa [Function.comp_def, phase, hcomm, Circle.smul_def, smul_eq_mul] using hvec
    filter_upwards [hF1, MeasureTheory.Lp.coeFn_lpSMul (r := 2) m (𝓕 (u.toLp 2 volume)),
      hphase_mem.coeFn_toLp, hF2] with ξ h1 h2 h3 h4
    rw [h1, hshift, h2, Pi.smul_apply', h3, h4, smul_eq_mul]
  apply (MeasureTheory.Lp.fourierTransformₗᵢ ℂ ℂ).injective
  change 𝓕 (TauCeti.beurlingL2 ℂ (volume.translateLp 2 h f)) =
    𝓕 (volume.translateLp 2 h (TauCeti.beurlingL2 ℂ f))
  rw [TauCeti.fourier_beurlingL2, hfourier_tr, hfourier_tr, TauCeti.fourier_beurlingL2]
  apply Lp.ext
  filter_upwards [
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) TauCeti.beurlingSymbolLinf
      (m • 𝓕 f : Lp ℂ 2 (volume : Measure ℂ)),
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) m (𝓕 f),
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) m
      (TauCeti.beurlingSymbolLinf • 𝓕 f : Lp ℂ 2 (volume : Measure ℂ)),
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) TauCeti.beurlingSymbolLinf (𝓕 f)] with ξ h1 h2 h3 h4
  simp only [Pi.smul_apply', smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

/-- For `1 < p < ∞`, the `L^p` Beurling operator commutes with translations. -/
theorem beurlingLp_translateLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (h : ℂ) (f : Lp ℂ p (volume : Measure ℂ)) :
    TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (volume.translateLp p h f) =
      volume.translateLp p h (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top f) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℂ)) :=
    SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) hp_top
  have hc1 : Continuous fun g : Lp ℂ p (volume : Measure ℂ) ↦
      TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (volume.translateLp p h g) :=
    (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).continuous.comp (volume.translateLp p h).continuous
  have hc2 : Continuous fun g : Lp ℂ p (volume : Measure ℂ) ↦
      volume.translateLp p h (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top g) :=
    (volume.translateLp p h).continuous.comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top).continuous
  refine congrFun (hd.equalizer hc1 hc2 (funext fun u ↦ ?_)) f
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have huh2 : MemLp (fun z ↦ u (z + h)) 2 volume :=
    (u.memLp 2 (by norm_num) volume).comp_measurePreserving (measurePreserving_add_right volume h)
  have huhp : MemLp (fun z ↦ u (z + h)) p volume :=
    (u.memLp p hp0 volume).comp_measurePreserving (measurePreserving_add_right volume h)
  have htrp : volume.translateLp p h (u.toLp p volume) = huhp.toLp (fun z ↦ u (z + h)) := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_translateLp h (u.toLp p volume),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        (u.coeFn_toLp (p := p) hp0 volume),
      huhp.coeFn_toLp] with z h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3]
  have htr2 : volume.translateLp 2 h (u.toLp 2 volume) = huh2.toLp (fun z ↦ u (z + h)) := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_translateLp h (u.toLp 2 volume),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        (u.coeFn_toLp (p := 2) (by norm_num) volume),
      huh2.coeFn_toLp] with z h1 h2 h3
    rw [h1, Function.comp_apply, h2, h3]
  apply Lp.ext
  have hL : (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (volume.translateLp p h (u.toLp p volume)) :
      ℂ → ℂ) =ᵐ[volume] TauCeti.beurlingL2 ℂ (volume.translateLp 2 h (u.toLp 2 volume)) := by
    rw [htrp, htr2]
    exact beurlingLp_ae_eq_beurlingL2 hp1 hp_top huh2 huhp
  have hR : (volume.translateLp p h (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (u.toLp p volume)) :
      ℂ → ℂ) =ᵐ[volume] volume.translateLp 2 h (TauCeti.beurlingL2 ℂ (u.toLp 2 volume)) := by
    filter_upwards [
      Measure.coeFn_translateLp h (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (u.toLp p volume)),
      Measure.coeFn_translateLp h (TauCeti.beurlingL2 ℂ (u.toLp 2 volume)),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        (TauCeti.beurlingLp_toLp hp1 hp_top u)] with z h1 h2 h3
    rw [h1, h2, Function.comp_apply, Function.comp_apply, h3]
  rw [beurlingL2_translateLp] at hL
  exact hL.trans hR.symm

end BeurlingLpBounds

end Complex

