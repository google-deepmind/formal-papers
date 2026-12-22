module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Weak Derivatives of `ACL²` Maps and the Pullback `W^{1,2}` Divergence Identity

This module establishes the Sobolev-space core of `PSL₂(ℂ)` Möbius rigidity:

1. **`ACL²` implies `TauCeti.HasWeakFDerivOn`** (`hasWeakFDerivOn_of_acl`), via Fubini and
   1D integration by parts (`AbsolutelyContinuousOnInterval.hasWeakLineDerivOn`).
2. **Pullback `W^{1,2}` null-Lagrangian / divergence identity**
   (`setIntegral_nullLagrangian_eq_zero`): for `f, ψ ∈ W^{1,2}_loc(U)` with `ψ` compactly
   supported in `U`, `∫_U (Df 1 * Dψ I - Df I * Dψ 1) = 0`, proved by `C^∞` mollification and
   `L² × L² → L¹` convergence.
3. **Pointwise Wirtinger pullback cancellation** (`wirtinger_pullback_cancellation`) for two
   solutions of the same Beltrami equation.
-/

namespace Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ComplexConjugate Topology ENNReal ContDiff Convolution Distributions

section WeakDerivAndDivergence

/-- A locally `L²` gradient field `fderiv ℝ u` belongs to `L²(K)` on every compact `K ⊆ Ω`. -/
public lemma memLp_two_fderiv_of_locallyIntegrableOn_sq {Ω : Set ℂ} {u : ℂ → ℂ}
    (hgrad : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Ω volume)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    MemLp (fderiv ℝ u) 2 (volume.restrict K) := by
  have hint : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) K volume :=
    hgrad.integrableOn_compact_subset hKΩ hK
  exact (memLp_two_iff_integrable_sq_norm
    (measurable_fderiv ℝ u).aestronglyMeasurable).mpr hint

/-- A continuous function on `Ω` belongs to `L²(K)` on every compact `K ⊆ Ω`. -/
public lemma memLp_two_of_continuousOn {Ω : Set ℂ} {u : ℂ → ℂ}
    (hu : ContinuousOn u Ω) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    MemLp u 2 (volume.restrict K) := by
  have hK_fin : volume K < ⊤ := hK.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK_fin.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hu.mono hKΩ)
  exact MemLp.of_bound ((hu.mono hKΩ).aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))

/-- A locally `L²` gradient field `fderiv ℝ u` is locally integrable on an open set `Ω`. -/
private lemma locallyIntegrableOn_fderiv_of_sq {Ω : Opens ℂ} {u : ℂ → ℂ}
    (hgrad : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Ω volume) :
    LocallyIntegrableOn (fderiv ℝ u) Ω volume := by
  rw [locallyIntegrableOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hmem := memLp_two_fderiv_of_locallyIntegrableOn_sq hgrad hWc hWΩ
  have hW_fin : volume (closure (W : Set ℂ)) < ⊤ := hWc.measure_lt_top
  let _ : IsFiniteMeasure (volume.restrict (closure (W : Set ℂ))) :=
    isFiniteMeasure_restrict.mpr hW_fin.ne
  have hint : IntegrableOn (fderiv ℝ u) (closure (W : Set ℂ)) volume :=
    (hmem.mono_exponent one_le_two).integrable le_rfl
  exact (hint.mono_set subset_closure).locallyIntegrableOn

/-- Horizontal test-function slice `x ↦ φ (x + y * I)` as a 1D test function on `Ioo a₁ b₁`. -/
private noncomputable def testFunctionSliceX {a₁ b₁ a₂ b₂ : ℝ}
    (φ : 𝓓(⟨Ioo a₁ b₁ ×ℂ Ioo a₂ b₂, isOpen_Ioo.reProdIm isOpen_Ioo⟩, ℝ)) (y : ℝ) :
    𝓓(⟨Ioo a₁ b₁, isOpen_Ioo⟩, ℝ) := by
  let ι : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
  have hι_cont : Continuous ι := Complex.continuous_ofReal.add continuous_const
  have hι_cd : ContDiff ℝ ∞ ι := Complex.ofRealCLM.contDiff.add contDiff_const
  refine ⟨fun x ↦ (φ : ℂ → ℝ) (ι x), φ.contDiff.comp hι_cd, ?_, ?_⟩
  · have hclosed : IsClosed (ι ⁻¹' tsupport (φ : ℂ → ℝ)) :=
      (isClosed_tsupport _).preimage hι_cont
    have hbdd : Bornology.IsBounded (ι ⁻¹' tsupport (φ : ℂ → ℝ)) := by
      obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨R, fun x hx ↦ ?_⟩
      have h1 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ R := by simpa using hR hx
      have hre : |x| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
      simpa [Metric.mem_closedBall, Real.dist_eq] using hre.trans h1
    exact (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset_preimage (φ : ℂ → ℝ) hι_cont)
  · intro x hx
    have hmem := φ.tsupport_subset (tsupport_comp_subset_preimage (φ : ℂ → ℝ) hι_cont hx)
    simpa [ι, Complex.mem_reProdIm] using hmem.1

/-- Vertical test-function slice `y ↦ φ (x + y * I)` as a 1D test function on `Ioo a₂ b₂`. -/
private noncomputable def testFunctionSliceY {a₁ b₁ a₂ b₂ : ℝ}
    (φ : 𝓓(⟨Ioo a₁ b₁ ×ℂ Ioo a₂ b₂, isOpen_Ioo.reProdIm isOpen_Ioo⟩, ℝ)) (x : ℝ) :
    𝓓(⟨Ioo a₂ b₂, isOpen_Ioo⟩, ℝ) := by
  let ι : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
  have hι_cont : Continuous ι :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hι_cd : ContDiff ℝ ∞ ι :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine ⟨fun y ↦ (φ : ℂ → ℝ) (ι y), φ.contDiff.comp hι_cd, ?_, ?_⟩
  · have hclosed : IsClosed (ι ⁻¹' tsupport (φ : ℂ → ℝ)) :=
      (isClosed_tsupport _).preimage hι_cont
    have hbdd : Bornology.IsBounded (ι ⁻¹' tsupport (φ : ℂ → ℝ)) := by
      obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨R, fun y hy ↦ ?_⟩
      have h1 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ R := by simpa using hR hy
      have him : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
      simpa [Metric.mem_closedBall, Real.dist_eq] using him.trans h1
    exact (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_comp_subset_preimage (φ : ℂ → ℝ) hι_cont)
  · intro y hy
    have hmem := φ.tsupport_subset (tsupport_comp_subset_preimage (φ : ℂ → ℝ) hι_cont hy)
    simpa [ι, Complex.mem_reProdIm] using hmem.2

/-- A continuous `ACL²` map on an open set `Ω ⊆ ℂ` that is `ℝ`-differentiable a.e. has
`fderiv ℝ u` as its weak Fréchet derivative on `Ω`. -/
public theorem hasWeakFDerivOn_of_acl {Ω : Opens ℂ} {u : ℂ → ℂ}
    (hu_cont : ContinuousOn u Ω) (hu_acl : IsACLOn Ω u)
    (hu_grad : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Ω volume)
    (hu_diff : ∀ᵐ z : ℂ ∂volume.restrict (Ω : Set ℂ), DifferentiableAt ℝ u z) :
    TauCeti.HasWeakFDerivOn volume Ω u (fderiv ℝ u) := by
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu_cont.locallyIntegrableOn Ω.isOpen.measurableSet
  have hDu_loc : LocallyIntegrableOn (fderiv ℝ u) Ω volume :=
    locallyIntegrableOn_fderiv_of_sq hu_grad
  refine Complex.basisOneI.hasWeakFDerivOn_of_forall hu_loc fun i ↦ ?_
  rw [TauCeti.hasWeakLineDerivOn_iff_locally]
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp Ω.isOpen z₀ hz₀
  let δ : ℝ := r / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let a₁ := z₀.re - δ
  let b₁ := z₀.re + δ
  let a₂ := z₀.im - δ
  let b₂ := z₀.im + δ
  have ha₁b₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
  have ha₂b₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
  have hsq_sub : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω := by
    intro z hz
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : |(z - z₀).re| ≤ δ := by
      rw [sub_re, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]
    have him : |(z - z₀).im| ≤ δ := by
      rw [sub_im, abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
    have hnorm : ‖z - z₀‖ ≤ |(z - z₀).re| + |(z - z₀).im| := by
      calc ‖z - z₀‖ = ‖(((z - z₀).re : ℂ) + ((z - z₀).im : ℂ) * I)‖ := by rw [Complex.re_add_im]
        _ ≤ ‖((z - z₀).re : ℂ)‖ + ‖((z - z₀).im : ℂ) * I‖ := norm_add_le _ _
        _ = |(z - z₀).re| + |(z - z₀).im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hδ_lt : 2 * δ < r := by dsimp [δ]; linarith
    linarith
  let R : Opens ℂ := ⟨Ioo a₁ b₁ ×ℂ Ioo a₂ b₂, isOpen_Ioo.reProdIm isOpen_Ioo⟩
  have hR_sub_sq : (R : Set ℂ) ⊆ closedComplexRect a₁ b₁ a₂ b₂ := fun z hz ↦
    ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hR_sub : (R : Set ℂ) ⊆ Ω := hR_sub_sq.trans hsq_sub
  have hz₀_R : z₀ ∈ R := ⟨⟨by dsimp [a₁]; linarith, by dsimp [b₁]; linarith⟩,
    ⟨by dsimp [a₂]; linarith, by dsimp [b₂]; linarith⟩⟩
  refine ⟨R, hz₀_R, ?_⟩
  obtain ⟨hacl_h, hacl_v⟩ := hu_acl a₁ b₁ a₂ b₂ ha₁b₁ ha₂b₂ hsq_sub
  have hmp := Complex.measurePreserving_measurableEquivRealProd_reProdIm
    (s := Ioo a₁ b₁) (t := Ioo a₂ b₂) measurableSet_Ioo measurableSet_Ioo
  have hdiff_R : ∀ᵐ z ∂volume.restrict (R : Set ℂ), DifferentiableAt ℝ u z :=
    ae_restrict_of_ae_restrict_of_subset hR_sub hu_diff
  have hdiff_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo a₁ b₁)).prod
      (volume.restrict (Ioo a₂ b₂))),
      DifferentiableAt ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    have h1 : ∀ᵐ z ∂volume.restrict (R : Set ℂ),
        DifferentiableAt ℝ u ((z.re : ℂ) + (z.im : ℂ) * I) := by
      filter_upwards [hdiff_R] with z hz; rwa [Complex.re_add_im]
    exact hmp.symm.quasiMeasurePreserving.ae h1
  have hu_loc_R : LocallyIntegrableOn u R volume := hu_loc.mono_set hR_sub
  have hDu_loc_R : LocallyIntegrableOn (fderiv ℝ u) R volume := hDu_loc.mono_set hR_sub
  fin_cases i
  · -- Horizontal direction `v = 1`
    simp only [Fin.zero_eta, Complex.coe_basisOneI, Matrix.cons_val_zero]
    have hDu1_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z 1) R volume :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).locallyIntegrableOn_comp hDu_loc_R
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc_R, hDu1_loc, ?_⟩
    intro φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := R) φ 1,
      ← TauCeti.setIntegral_smul_eq_integral_smul (Ω := R) φ]
    have hintL : IntegrableOn (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) (R : Set ℂ) volume :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc_R φ 1).integrableOn
    have hintR : IntegrableOn (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z 1) (R : Set ℂ) volume :=
      (φ.integrable_smul hDu1_loc).integrableOn
    have hintL_prod : Integrable
        (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
          u ((p.1 : ℂ) + (p.2 : ℂ) * I))
        ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
      refine (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp ?_
      have heq : ((fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 •
          u ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∘ Complex.measurableEquivRealProd) =
          fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z := by
        ext z; simp [Complex.re_add_im]
      rw [heq]; exact hintL
    have hintR_prod : Integrable
        (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) 1)
        ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
      refine (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp ?_
      have heq : ((fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) 1) ∘ Complex.measurableEquivRealProd) =
          fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z 1 := by
        ext z; simp [Complex.re_add_im]
      rw [heq]; exact hintR
    have hL_fub : ∫ z in (R : Set ℂ), lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z ∂volume =
        ∫ y in Ioo a₂ b₂, ∫ x in Ioo a₁ b₁,
          lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
            u ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
      rw [← MeasureTheory.integral_prod_symm _ hintL_prod,
        ← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
      congr 1; ext z; simp [Complex.re_add_im]
    have hR_fub : ∫ z in (R : Set ℂ), (φ : ℂ → ℝ) z • fderiv ℝ u z 1 ∂volume =
        ∫ y in Ioo a₂ b₂, ∫ x in Ioo a₁ b₁,
          (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
            fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 ∂volume ∂volume := by
      rw [← MeasureTheory.integral_prod_symm _ hintR_prod,
        ← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
      congr 1; ext z; simp [Complex.re_add_im]
    rw [hL_fub, hR_fub, ← integral_neg]
    refine integral_congr_ae ?_
    have hdiff_y : ∀ᵐ (y : ℝ) ∂volume.restrict (Ioo a₂ b₂),
        ∀ᵐ (x : ℝ) ∂volume.restrict (Ioo a₁ b₁),
          DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_prod)
    have hac_y : ∀ᵐ (y : ℝ) ∂volume.restrict (Ioo a₂ b₂),
        AbsolutelyContinuousOnInterval (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) a₁ b₁ :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hacl_h
    filter_upwards [hac_y, hdiff_y] with y hy_ac hy_diff
    let ψy := testFunctionSliceX φ y
    have hweak := hy_ac.hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul ψy
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψy 1,
      ← TauCeti.setIntegral_smul_eq_integral_smul ψy] at hweak
    have hline : ∀ x : ℝ, lineDeriv ℝ (ψy : ℝ → ℝ) x 1 =
        lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 := fun x ↦ by
      have hι : HasFDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) Complex.ofRealCLM x := by
        simpa using Complex.ofRealCLM.hasFDerivAt.add_const ((y : ℂ) * I)
      have hφ_at : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I))
          ((x : ℂ) + (y : ℂ) * I) := (φ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hcomp := (hφ_at.comp x hι).hasLineDerivAt (1 : ℝ)
      have hφ_line := (hφ_at.hasLineDerivAt (1 : ℂ)).lineDeriv
      have heq : lineDeriv ℝ (ψy : ℝ → ℝ) x 1 =
          lineDeriv ℝ ((φ : ℂ → ℝ) ∘ fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) x 1 := rfl
      rw [heq, hcomp.lineDeriv, hφ_line]
      simp
    have hderiv_ae : ∀ᵐ (x : ℝ) ∂volume.restrict (Ioo a₁ b₁),
        (ψy : ℝ → ℝ) x • deriv (fun s : ℝ ↦ u ((s : ℂ) + (y : ℂ) * I)) x =
        (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 := by
      filter_upwards [hy_diff] with x hdx
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have hcomp_deriv : deriv (fun s : ℝ ↦ u ((s : ℂ) + (y : ℂ) * I)) x =
          fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 :=
        (hdx.hasFDerivAt.comp_hasDerivAt x hlin).deriv
      rw [hcomp_deriv]
      rfl
    have hL_eq : ∫ x in Ioo a₁ b₁, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        u ((x : ℂ) + (y : ℂ) * I) ∂volume =
        ∫ x in Ioo a₁ b₁, lineDeriv ℝ (ψy : ℝ → ℝ) x 1 • u ((x : ℂ) + (y : ℂ) * I) ∂volume := by
      congr 1; ext x; rw [hline x]
    change ∫ x in Ioo a₁ b₁, lineDeriv ℝ (ψy : ℝ → ℝ) x 1 • u ((x : ℂ) + (y : ℂ) * I) ∂volume =
      -∫ x in Ioo a₁ b₁, (ψy : ℝ → ℝ) x •
        deriv (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) x ∂volume at hweak
    rw [hL_eq, hweak, neg_inj]
    exact integral_congr_ae hderiv_ae
  · -- Vertical direction `v = I`
    simp only [Fin.mk_one, Complex.coe_basisOneI, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hDuI_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z I) R volume :=
      (ContinuousLinearMap.apply ℝ ℂ I).locallyIntegrableOn_comp hDu_loc_R
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc_R, hDuI_loc, ?_⟩
    intro φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := R) φ I,
      ← TauCeti.setIntegral_smul_eq_integral_smul (Ω := R) φ]
    have hintL : IntegrableOn (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) (R : Set ℂ) volume :=
      (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc_R φ I).integrableOn
    have hintR : IntegrableOn (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z I) (R : Set ℂ) volume :=
      (φ.integrable_smul hDuI_loc).integrableOn
    have hintL_prod : Integrable
        (fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
          u ((p.1 : ℂ) + (p.2 : ℂ) * I))
        ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
      refine (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp ?_
      have heq : ((fun p : ℝ × ℝ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I •
          u ((p.1 : ℂ) + (p.2 : ℂ) * I)) ∘ Complex.measurableEquivRealProd) =
          fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • u z := by
        ext z; simp [Complex.re_add_im]
      rw [heq]; exact hintL
    have hintR_prod : Integrable
        (fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I)
        ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
      refine (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mp ?_
      have heq : ((fun p : ℝ × ℝ ↦ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) •
          fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I) ∘ Complex.measurableEquivRealProd) =
          fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z I := by
        ext z; simp [Complex.re_add_im]
      rw [heq]; exact hintR
    have hL_fub : ∫ z in (R : Set ℂ), lineDeriv ℝ (φ : ℂ → ℝ) z I • u z ∂volume =
        ∫ x in Ioo a₁ b₁, ∫ y in Ioo a₂ b₂,
          lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
            u ((x : ℂ) + (y : ℂ) * I) ∂volume ∂volume := by
      rw [← MeasureTheory.integral_prod _ hintL_prod,
        ← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
      congr 1; ext z; simp [Complex.re_add_im]
    have hR_fub : ∫ z in (R : Set ℂ), (φ : ℂ → ℝ) z • fderiv ℝ u z I ∂volume =
        ∫ x in Ioo a₁ b₁, ∫ y in Ioo a₂ b₂,
          (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
            fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I ∂volume ∂volume := by
      rw [← MeasureTheory.integral_prod _ hintR_prod,
        ← hmp.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
      congr 1; ext z; simp [Complex.re_add_im]
    rw [hL_fub, hR_fub, ← integral_neg]
    refine integral_congr_ae ?_
    have hdiff_x : ∀ᵐ (x : ℝ) ∂volume.restrict (Ioo a₁ b₁),
        ∀ᵐ (y : ℝ) ∂volume.restrict (Ioo a₂ b₂),
          DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) :=
      Measure.ae_ae_of_ae_prod hdiff_prod
    have hac_x : ∀ᵐ (x : ℝ) ∂volume.restrict (Ioo a₁ b₁),
        AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) a₂ b₂ :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hacl_v
    filter_upwards [hac_x, hdiff_x] with x hx_ac hx_diff
    let ψx := testFunctionSliceY φ x
    have hweak := hx_ac.hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul ψx
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψx 1,
      ← TauCeti.setIntegral_smul_eq_integral_smul ψx] at hweak
    have hline : ∀ y : ℝ, lineDeriv ℝ (ψx : ℝ → ℝ) y 1 =
        lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I := fun y ↦ by
      have hι : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
      have hφ_at : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I))
          ((x : ℂ) + (y : ℂ) * I) := (φ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hcomp := (hφ_at.comp_hasDerivAt y hι).hasFDerivAt.hasLineDerivAt (1 : ℝ)
      have hφ_line := (hφ_at.hasLineDerivAt I).lineDeriv
      have heq : lineDeriv ℝ (ψx : ℝ → ℝ) y 1 =
          lineDeriv ℝ ((φ : ℂ → ℝ) ∘ fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) y 1 := rfl
      rw [heq, hcomp.lineDeriv, hφ_line]
      simp
    have hderiv_ae : ∀ᵐ (y : ℝ) ∂volume.restrict (Ioo a₂ b₂),
        (ψx : ℝ → ℝ) y • deriv (fun s : ℝ ↦ u ((x : ℂ) + (s : ℂ) * I)) y =
        (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I := by
      filter_upwards [hx_diff] with y hdy
      have hlin : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
      have hcomp_deriv : deriv (fun s : ℝ ↦ u ((x : ℂ) + (s : ℂ) * I)) y =
          fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I :=
        (hdy.hasFDerivAt.comp_hasDerivAt y hlin).deriv
      rw [hcomp_deriv]
      rfl
    have hL_eq : ∫ y in Ioo a₂ b₂, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        u ((x : ℂ) + (y : ℂ) * I) ∂volume =
        ∫ y in Ioo a₂ b₂, lineDeriv ℝ (ψx : ℝ → ℝ) y 1 • u ((x : ℂ) + (y : ℂ) * I) ∂volume := by
      congr 1; ext y; rw [hline y]
    change ∫ y in Ioo a₂ b₂, lineDeriv ℝ (ψx : ℝ → ℝ) y 1 • u ((x : ℂ) + (y : ℂ) * I) ∂volume =
      -∫ y in Ioo a₂ b₂, (ψx : ℝ → ℝ) y •
        deriv (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) y ∂volume at hweak
    rw [hL_eq, hweak, neg_inj]
    exact integral_congr_ae hderiv_ae

/-- Directional derivative of a smooth compactly supported `ℂ → ℂ` map is integrable. -/
private lemma integrable_lineDeriv_complex {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (v : ℂ) :
    Integrable (fun z ↦ lineDeriv ℝ F z v) volume := by
  have hcont : Continuous (fun z ↦ lineDeriv ℝ F z v) := by
    have heq : (fun z ↦ lineDeriv ℝ F z v) = fun z ↦ fderiv ℝ F z v :=
      funext fun z ↦ ((hF.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v).lineDeriv
    rw [heq]
    exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have htsupp : tsupport (fun z ↦ lineDeriv ℝ F z v) ⊆ tsupport F :=
    closure_minimal (fun z hz ↦ by
      by_contra hnot
      exact hz (TauCeti.lineDeriv_of_notMem_tsupport hnot v)) (isClosed_tsupport F)
  exact hcont.integrable_of_hasCompactSupport
    (hFc.of_isClosed_subset (isClosed_tsupport _) htsupp)

/-- The integral of any directional derivative of a smooth compactly supported `ℂ → ℂ` map
vanishes over `ℂ`. -/
private lemma integral_lineDeriv_complex_eq_zero {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (v : ℂ) :
    ∫ z, lineDeriv ℝ F z v ∂volume = 0 := by
  let Fre : 𝓓((⊤ : Opens ℂ), ℝ) :=
    ⟨fun z ↦ (F z).re, Complex.reCLM.contDiff.comp hF,
      hFc.comp_left Complex.zero_re, subset_univ _⟩
  let Fim : 𝓓((⊤ : Opens ℂ), ℝ) :=
    ⟨fun z ↦ (F z).im, Complex.imCLM.contDiff.comp hF,
      hFc.comp_left Complex.zero_im, subset_univ _⟩
  have hline_re (z : ℂ) : lineDeriv ℝ (Fre : ℂ → ℝ) z v = (lineDeriv ℝ F z v).re := by
    have hd := (hF.differentiable (by simp) z).hasFDerivAt
    have h1 := (Complex.reCLM.hasFDerivAt.comp z hd).hasLineDerivAt v
    have h2 := hd.hasLineDerivAt v
    change lineDeriv ℝ (Complex.reCLM ∘ F) z v = _
    simpa [h2.lineDeriv] using h1.lineDeriv
  have hline_im (z : ℂ) : lineDeriv ℝ (Fim : ℂ → ℝ) z v = (lineDeriv ℝ F z v).im := by
    have hd := (hF.differentiable (by simp) z).hasFDerivAt
    have h1 := (Complex.imCLM.hasFDerivAt.comp z hd).hasLineDerivAt v
    have h2 := hd.hasLineDerivAt v
    change lineDeriv ℝ (Complex.imCLM ∘ F) z v = _
    simpa [h2.lineDeriv] using h1.lineDeriv
  have hint : Integrable (fun z ↦ lineDeriv ℝ F z v) volume :=
    integrable_lineDeriv_complex hF hFc v
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    simpa [hline_re] using TestFunction.integral_lineDeriv_eq_zero (μ := volume) Fre (by simp) v
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simpa [hline_im] using TestFunction.integral_lineDeriv_eq_zero (μ := volume) Fim (by simp) v

/-- Smooth null-Lagrangian / divergence identity: for `C^∞` maps `f, ψ : ℂ → ℂ` with
`HasCompactSupport ψ`, `∫ (∂_x f * ∂_y ψ - ∂_y f * ∂_x ψ) = 0`. -/
private lemma integral_nullLagrangian_smooth {f ψ : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, (fderiv ℝ f z 1 * fderiv ℝ ψ z I - fderiv ℝ f z I * fderiv ℝ ψ z 1) ∂volume = 0 := by
  let α : ℂ → ℂ := fun z ↦ f z * fderiv ℝ ψ z I
  let β : ℂ → ℂ := fun z ↦ f z * fderiv ℝ ψ z 1
  have hψ1 : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ ψ z 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hψ.fderiv_right (by simp))
  have hψI : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ ψ z I) :=
    (ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp (hψ.fderiv_right (by simp))
  have hα_cd : ContDiff ℝ ∞ α := hf.mul hψI
  have hβ_cd : ContDiff ℝ ∞ β := hf.mul hψ1
  have hα_cpt : HasCompactSupport α :=
    (hψc.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℂ I)) |>.mul_left
  have hβ_cpt : HasCompactSupport β :=
    (hψc.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ))) |>.mul_left
  have hpt : ∀ z : ℂ,
      fderiv ℝ f z 1 * fderiv ℝ ψ z I - fderiv ℝ f z I * fderiv ℝ ψ z 1 =
      lineDeriv ℝ α z 1 - lineDeriv ℝ β z I := by
    intro z
    have hfd := (hf.differentiable (by simp) z).hasFDerivAt
    have hψId := (hψI.differentiable (by simp) z).hasFDerivAt
    have hψ1d := (hψ1.differentiable (by simp) z).hasFDerivAt
    have hα_line : lineDeriv ℝ α z 1 =
        fderiv ℝ f z 1 * fderiv ℝ ψ z I + f z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w I) z 1 := by
      have h := (hfd.mul hψId).hasLineDerivAt (1 : ℂ)
      change lineDeriv ℝ (f * fun w ↦ fderiv ℝ ψ w I) z 1 = _
      rw [h.lineDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hβ_line : lineDeriv ℝ β z I =
        fderiv ℝ f z I * fderiv ℝ ψ z 1 + f z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w 1) z I := by
      have h := (hfd.mul hψ1d).hasLineDerivAt I
      change lineDeriv ℝ (f * fun w ↦ fderiv ℝ ψ w 1) z I = _
      rw [h.lineDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hsymm : fderiv ℝ (fun w ↦ fderiv ℝ ψ w I) z 1 =
        fderiv ℝ (fun w ↦ fderiv ℝ ψ w 1) z I := by
      have hDψ_cd : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
      have hDψ := (hDψ_cd.differentiable (by simp) z).hasFDerivAt
      have h1 : fderiv ℝ (fun w ↦ fderiv ℝ ψ w I) z 1 = fderiv ℝ (fderiv ℝ ψ) z 1 I := by
        have h : fderiv ℝ (fun w ↦ fderiv ℝ ψ w I) z =
            (ContinuousLinearMap.apply ℝ ℂ I).comp (fderiv ℝ (fderiv ℝ ψ) z) :=
          ((ContinuousLinearMap.apply ℝ ℂ I).hasFDerivAt.comp z hDψ).fderiv
        simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) h
      have h2 : fderiv ℝ (fun w ↦ fderiv ℝ ψ w 1) z I = fderiv ℝ (fderiv ℝ ψ) z I 1 := by
        have h : fderiv ℝ (fun w ↦ fderiv ℝ ψ w 1) z =
            (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ ψ) z) :=
          ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).hasFDerivAt.comp z hDψ).fderiv
        simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) h
      rw [h1, h2]
      exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq 1 I
    rw [hα_line, hβ_line, hsymm]
    ring
  simp_rw [hpt]
  rw [integral_sub (integrable_lineDeriv_complex hα_cd hα_cpt 1)
      (integrable_lineDeriv_complex hβ_cd hβ_cpt I),
    integral_lineDeriv_complex_eq_zero hα_cd hα_cpt 1,
    integral_lineDeriv_complex_eq_zero hβ_cd hβ_cpt I, sub_self]

/-- Continuous bilinear determinant pairing `(L, M) ↦ L 1 * M I - L I * M 1`. -/
private noncomputable def detBilin : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun L ↦
        { toFun := fun M ↦ L 1 * M I - L I * M 1
          map_add' := fun M₁ M₂ ↦ by simp only [add_apply]; ring
          map_smul' := fun c M ↦ by
            simp only [smul_apply, RingHom.id_apply, Complex.real_smul]
            ring }
      map_add' := fun L₁ L₂ ↦ by
        ext M; simp only [LinearMap.coe_mk, AddHom.coe_mk, add_apply,
          LinearMap.add_apply]; ring
      map_smul' := fun c L ↦ by
        ext M; simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
          LinearMap.smul_apply, RingHom.id_apply, Complex.real_smul]; ring }
    2 fun L M ↦ by
      dsimp
      have h1 : ‖L 1 * M I‖ ≤ ‖L‖ * ‖M‖ := by
        calc ‖L 1 * M I‖ = ‖L 1‖ * ‖M I‖ := norm_mul _ _
          _ ≤ (‖L‖ * ‖(1 : ℂ)‖) * (‖M‖ * ‖I‖) :=
              mul_le_mul (L.le_opNorm 1) (M.le_opNorm I) (norm_nonneg _) (by positivity)
          _ = ‖L‖ * ‖M‖ := by simp
      have h2 : ‖L I * M 1‖ ≤ ‖L‖ * ‖M‖ := by
        calc ‖L I * M 1‖ = ‖L I‖ * ‖M 1‖ := norm_mul _ _
          _ ≤ (‖L‖ * ‖I‖) * (‖M‖ * ‖(1 : ℂ)‖) :=
              mul_le_mul (L.le_opNorm I) (M.le_opNorm 1) (norm_nonneg _) (by positivity)
          _ = ‖L‖ * ‖M‖ := by simp
      calc ‖L 1 * M I - L I * M 1‖ ≤ ‖L 1 * M I‖ + ‖L I * M 1‖ := norm_sub_le _ _
        _ ≤ ‖L‖ * ‖M‖ + ‖L‖ * ‖M‖ := add_le_add h1 h2
        _ = 2 * ‖L‖ * ‖M‖ := by ring

private lemma detBilin_apply (L M : ℂ →L[ℝ] ℂ) :
    detBilin L M = L 1 * M I - L I * M 1 := rfl

/-- **Pullback `W^{1,2}` divergence / null-Lagrangian identity**: if `f, ψ ∈ W^{1,2}_loc(U)` and
`ψ` has compact support in `U`, then `∫_U (Df 1 * Dψ I - Df I * Dψ 1) = 0`. -/
public theorem setIntegral_nullLagrangian_eq_zero {U : Opens ℂ}
    {f ψ : ℂ → ℂ} {Df Dψ : ℂ → ℂ →L[ℝ] ℂ}
    (hf : TauCeti.HasWeakFDerivOn volume U f Df)
    (hψ : TauCeti.HasWeakFDerivOn volume U ψ Dψ)
    (hf2 : ∀ K, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    (hDf2 : ∀ K, IsCompact K → K ⊆ U → MemLp Df 2 (volume.restrict K))
    (hψ2 : ∀ K, IsCompact K → K ⊆ U → MemLp ψ 2 (volume.restrict K))
    (hDψ2 : ∀ K, IsCompact K → K ⊆ U → MemLp Dψ 2 (volume.restrict K))
    (hψc : HasCompactSupport ψ) (hψsupp : tsupport ψ ⊆ U) :
    ∫ z in (U : Set ℂ), (Df z 1 * Dψ z I - Df z I * Dψ z 1) ∂volume = 0 := by
  obtain ⟨W₀, hW₀_open, hψ_W₀, hW₀_U, hW₀_cpt⟩ :=
    exists_open_between_and_isCompact_closure hψc U.isOpen hψsupp
  let W : Opens ℂ := ⟨W₀, hW₀_open⟩
  have hW_sub_U : (W : Set ℂ) ⊆ U := subset_closure.trans hW₀_U
  -- Off `tsupport ψ`, `Dψ = 0` a.e. in `U`, so the integral over `U` equals the integral over `W`.
  have hDψ_zero_off : ∀ᵐ z ∂volume.restrict ((U : Set ℂ) \ tsupport ψ), Dψ z = 0 := by
    let Voff : Opens ℂ := ⟨(U : Set ℂ) \ tsupport ψ, U.isOpen.sdiff (isClosed_tsupport ψ)⟩
    have hψ_off : ψ =ᵐ[volume.restrict (Voff : Set ℂ)] (0 : ℂ → ℂ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' Voff.isOpen.measurableSet]
      exact Eventually.of_forall fun z hz ↦ image_eq_zero_of_notMem_tsupport hz.2
    have hweak_off : TauCeti.HasWeakFDerivOn volume Voff (0 : ℂ → ℂ) Dψ :=
      (hψ.mono sdiff_subset).congr_ae hψ_off
    exact hweak_off.ae_eq TauCeti.hasWeakFDerivOn_zero
  have hDψ_zero_UW : ∀ᵐ z ∂volume.restrict ((U : Set ℂ) \ (W : Set ℂ)), Dψ z = 0 :=
    ae_restrict_of_ae_restrict_of_subset (sdiff_subset_sdiff_right hψ_W₀) hDψ_zero_off
  have hint_lim : IntegrableOn (fun z ↦ detBilin (Df z) (Dψ z)) (W : Set ℂ) volume := by
    have h1 : MemLp Df 2 (volume.restrict (W : Set ℂ)) :=
      (hDf2 (closure W₀) hW₀_cpt hW₀_U).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    have h2 : MemLp Dψ 2 (volume.restrict (W : Set ℂ)) :=
      (hDψ2 (closure W₀) hW₀_cpt hW₀_U).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    exact memLp_one_iff_integrable.mp (detBilin.memLp_of_bilin 1 h1 h2)
  have hint_eq_W : ∫ z in (U : Set ℂ), (Df z 1 * Dψ z I - Df z I * Dψ z 1) ∂volume =
      ∫ z in (W : Set ℂ), detBilin (Df z) (Dψ z) ∂volume := by
    have hsplit : (U : Set ℂ) = (W : Set ℂ) ∪ ((U : Set ℂ) \ (W : Set ℂ)) :=
      (union_sdiff_cancel hW_sub_U).symm
    have hdisj : Disjoint (W : Set ℂ) ((U : Set ℂ) \ (W : Set ℂ)) := disjoint_sdiff_self_right
    have hzero_set : ∫ z in (U : Set ℂ) \ (W : Set ℂ),
        (Df z 1 * Dψ z I - Df z I * Dψ z 1) ∂volume = 0 := by
      rw [← integral_zero (G := ℂ) (μ := volume.restrict ((U : Set ℂ) \ (W : Set ℂ)))]
      refine integral_congr_ae ?_
      filter_upwards [hDψ_zero_UW] with z hz
      simp [hz]
    have hint_diff : IntegrableOn (fun z ↦ Df z 1 * Dψ z I - Df z I * Dψ z 1)
        ((U : Set ℂ) \ (W : Set ℂ)) volume := by
      refine (integrable_zero ℂ ℂ _).congr ?_
      filter_upwards [hDψ_zero_UW] with z hz
      simp [hz]
    have hint_lim' : IntegrableOn (fun z ↦ Df z 1 * Dψ z I - Df z I * Dψ z 1)
        (W : Set ℂ) volume := by
      simpa only [detBilin_apply] using hint_lim
    rw [hsplit, setIntegral_union hdisj (U.isOpen.measurableSet.diff W.isOpen.measurableSet)
      hint_lim' hint_diff, hzero_set, add_zero]
    simp only [detBilin_apply]
  rw [hint_eq_W]
  -- Choose thickening radii `η` and `δ`.
  obtain ⟨η, hη, hηW⟩ := hψc.exists_cthickening_subset_open W.isOpen hψ_W₀
  obtain ⟨δ, hδ, hδU⟩ := hW₀_cpt.exists_cthickening_subset_open U.isOpen hW₀_U
  let Ω' : Opens ℂ := ⟨thickening δ (closure W₀), isOpen_thickening⟩
  have hK_cpt : IsCompact (cthickening δ (closure W₀)) := hW₀_cpt.cthickening
  have hΩ'_K : (Ω' : Set ℂ) ⊆ cthickening δ (closure W₀) := thickening_subset_cthickening δ _
  have hΩ'_U : (Ω' : Set ℂ) ⊆ U := hΩ'_K.trans hδU
  have hW_Ω' : (W : Set ℂ) ⊆ Ω' := subset_closure.trans (self_subset_thickening hδ _)
  let F_ext : ℂ → ℂ := (Ω' : Set ℂ).indicator f
  let DF_ext : ℂ → ℂ →L[ℝ] ℂ := (Ω' : Set ℂ).indicator Df
  let DΨ_ext : ℂ → ℂ →L[ℝ] ℂ := (Ω' : Set ℂ).indicator Dψ
  have hΩ'_m : NullMeasurableSet (Ω' : Set ℂ) volume := Ω'.isOpen.measurableSet.nullMeasurableSet
  have hle_K : volume.restrict (Ω' : Set ℂ) ≤ volume.restrict (cthickening δ (closure W₀)) :=
    Measure.restrict_mono hΩ'_K le_rfl
  have hF_L2 : MemLp F_ext 2 volume :=
    (memLp_indicator_iff_restrict hΩ'_m).mpr ((hf2 _ hK_cpt hδU).mono_measure hle_K)
  have hDF_L2 : MemLp DF_ext 2 volume :=
    (memLp_indicator_iff_restrict hΩ'_m).mpr ((hDf2 _ hK_cpt hδU).mono_measure hle_K)
  have hΨ_eq : (Ω' : Set ℂ).indicator ψ = ψ := by
    ext z
    by_cases hz : z ∈ (Ω' : Set ℂ)
    · exact indicator_of_mem hz ψ
    · rw [indicator_of_notMem hz ψ]
      exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hW_Ω' (hψ_W₀ hmem))).symm
  have hΨ_L2 : MemLp ψ 2 volume := by
    rw [← hΨ_eq]
    exact (memLp_indicator_iff_restrict hΩ'_m).mpr ((hψ2 _ hK_cpt hδU).mono_measure hle_K)
  have hDΨ_L2 : MemLp DΨ_ext 2 volume :=
    (memLp_indicator_iff_restrict hΩ'_m).mpr ((hDψ2 _ hK_cpt hδU).mono_measure hle_K)
  have hF_loc : LocallyIntegrable F_ext volume := hF_L2.locallyIntegrable one_le_two
  have hDF_loc : LocallyIntegrable DF_ext volume := hDF_L2.locallyIntegrable one_le_two
  have hΨ_loc : LocallyIntegrable ψ volume := hΨ_L2.locallyIntegrable one_le_two
  have hDΨ_loc : LocallyIntegrable DΨ_ext volume := hDΨ_L2.locallyIntegrable one_le_two
  -- Shrinking mollifiers with radius `< min η δ / 2`.
  let r₀ : ℝ := min η δ / 2
  have hr₀_pos : 0 < r₀ := half_pos (lt_min hη hδ)
  let b : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking hr₀_pos
  have hb_tendsto : Tendsto (fun n ↦ (b n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hr₀_pos
  have hb_lt_δ : ∀ n, (b n).rOut < δ := fun n ↦ by
    simp only [b, ContDiffBump.rOut_shrinking]
    have h1 : r₀ / ((n : ℝ) + 1) ≤ r₀ :=
      div_le_self hr₀_pos.le (by linarith [n.cast_nonneg' (α := ℝ)])
    exact h1.trans_lt (by dsimp [r₀]; linarith [min_le_right η δ])
  have hb_lt_η : ∀ n, (b n).rOut < η := fun n ↦ by
    simp only [b, ContDiffBump.rOut_shrinking]
    have h1 : r₀ / ((n : ℝ) + 1) ≤ r₀ :=
      div_le_self hr₀_pos.le (by linarith [n.cast_nonneg' (α := ℝ)])
    exact h1.trans_lt (by dsimp [r₀]; linarith [min_le_left η δ])
  let ρ : ℕ → ℂ → ℝ := fun n ↦ (b n).normed volume
  let fn : ℕ → ℂ → ℂ := fun n ↦ ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F_ext
  let ψn : ℕ → ℂ → ℂ := fun n ↦ ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ
  let Dfn : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n ↦ ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] DF_ext
  let Dψn : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun n ↦ ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] DΨ_ext
  have hzero_n : ∀ n : ℕ, ∫ z in (W : Set ℂ), detBilin (Dfn n z) (Dψn n z) ∂volume = 0 := by
    intro n
    have hfn_cd : ContDiff ℝ ∞ (fn n) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed hF_loc
    have hψn_cd : ContDiff ℝ ∞ (ψn n) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed hΨ_loc
    have hψn_tsupp : tsupport (ψn n) ⊆ cthickening η (tsupport ψ) := by
      have hsub : Function.support (ψn n) ⊆ cthickening η (tsupport ψ) := by
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ :=
          Set.mem_add.mp (MeasureTheory.support_convolution_subset _ hz)
        have hx_le : ‖x‖ ≤ (b n).rOut := by
          have := subset_tsupport _ hx
          rw [(b n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at this
          exact this
        refine mem_cthickening_of_dist_le (x + y) y η _ (subset_tsupport _ hy) ?_
        rw [dist_eq_norm, add_sub_cancel_right]
        exact hx_le.trans (hb_lt_η n).le
      exact closure_minimal hsub isClosed_cthickening
    have hψn_cpt : HasCompactSupport (ψn n) :=
      hψc.cthickening.of_isClosed_subset (isClosed_tsupport _) hψn_tsupp
    have hψn_W : tsupport (ψn n) ⊆ W := hψn_tsupp.trans hηW
    have hsupp_in_Ω' : ∀ z ∈ (W : Set ℂ), ∀ y ∈ tsupport (ρ n), z - y ∈ Ω' := by
      intro z hz y hy
      rw [(b n).tsupport_normed_eq, mem_closedBall, dist_zero_right] at hy
      exact mem_thickening_iff.mpr ⟨z, subset_closure hz, by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans_lt (hb_lt_δ n)⟩
    have hf_deriv : ∀ z ∈ (W : Set ℂ), fderiv ℝ (fn n) z = Dfn n z := fun z hz ↦ by
      have h := (hf.mono hΩ'_U).indicator.fderiv_convolution_right hF_loc hDF_loc (ρ n)
        (b n).contDiff_normed (b n).hasCompactSupport_normed z (hsupp_in_Ω' z hz)
      simpa only [fn, Dfn, convolution_flip] using h
    have hψ_deriv : ∀ z ∈ (W : Set ℂ), fderiv ℝ (ψn n) z = Dψn n z := fun z hz ↦ by
      have h := (hψ.mono hΩ'_U).indicator.fderiv_convolution_right (hΨ_eq.symm ▸ hΨ_loc) hDΨ_loc
        (ρ n) (b n).contDiff_normed (b n).hasCompactSupport_normed z (hsupp_in_Ω' z hz)
      simpa only [ψn, Dψn, hΨ_eq, convolution_flip] using h
    have hvanish_off_W : ∀ z ∉ (W : Set ℂ),
        fderiv ℝ (fn n) z 1 * fderiv ℝ (ψn n) z I -
          fderiv ℝ (fn n) z I * fderiv ℝ (ψn n) z 1 = 0 := by
      intro z hz
      have hnot : z ∉ tsupport (ψn n) := fun h ↦ hz (hψn_W h)
      have h0 : fderiv ℝ (ψn n) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)
      simp [h0]
    have hset_eq : ∫ z in (W : Set ℂ), detBilin (Dfn n z) (Dψn n z) ∂volume =
        ∫ z, (fderiv ℝ (fn n) z 1 * fderiv ℝ (ψn n) z I -
          fderiv ℝ (fn n) z I * fderiv ℝ (ψn n) z 1) ∂volume := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish_off_W]
      refine setIntegral_congr_fun W.isOpen.measurableSet fun z hz ↦ ?_
      rw [← hf_deriv z hz, ← hψ_deriv z hz]
      rfl
    rw [hset_eq]
    exact integral_nullLagrangian_smooth hfn_cd hψn_cd hψn_cpt
  -- Pass to the `n → ∞` limit in `L¹(W)`.
  have hW_fin : volume (W : Set ℂ) < ⊤ :=
    (measure_mono subset_closure).trans_lt hW₀_cpt.measure_lt_top
  have hDF_tend := TauCeti.tendsto_normedBumpLp (mu := volume) ENNReal.ofNat_ne_top hb_tendsto
    (hDF_L2.toLp DF_ext)
  have hDΨ_tend := TauCeti.tendsto_normedBumpLp (mu := volume) ENNReal.ofNat_ne_top hb_tendsto
    (hDΨ_L2.toLp DΨ_ext)
  have hDF_ae (n : ℕ) :=
    TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (b n) hDF_L2
  have hDΨ_ae (n : ℕ) :=
    TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (b n) hDΨ_L2
  have hDF_W := hDF_L2.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hW_Ω'
  have hDΨ_W := hDΨ_L2.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hW_Ω'
  have hL1_tend := TauCeti.tendsto_setLIntegral_enorm_bilin_sub (r := 1) detBilin hW_fin
    hDF_tend hDΨ_tend hDF_ae hDF_W hDΨ_ae hDΨ_W
  have hint_n (n : ℕ) :
      IntegrableOn (fun z ↦ detBilin (Dfn n z) (Dψn n z)) (W : Set ℂ) volume := by
    have h1 : MemLp (Dfn n) 2 (volume.restrict (W : Set ℂ)) :=
      ((Lp.memLp (TauCeti.normedBumpLp ENNReal.ofNat_ne_top (b n) volume
        (hDF_L2.toLp DF_ext))).ae_eq (hDF_ae n)).restrict (W : Set ℂ)
    have h2 : MemLp (Dψn n) 2 (volume.restrict (W : Set ℂ)) :=
      ((Lp.memLp (TauCeti.normedBumpLp ENNReal.ofNat_ne_top (b n) volume
        (hDΨ_L2.toLp DΨ_ext))).ae_eq (hDΨ_ae n)).restrict (W : Set ℂ)
    exact memLp_one_iff_integrable.mp (detBilin.memLp_of_bilin 1 h1 h2)
  have hnorm_tend : Tendsto (fun n ↦ ‖∫ z in (W : Set ℂ), detBilin (Dfn n z) (Dψn n z) ∂volume -
      ∫ z in (W : Set ℂ), detBilin (Df z) (Dψ z) ∂volume‖) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun n ↦ (∫⁻ z in (W : Set ℂ),
        ‖detBilin (Dfn n z) (Dψn n z) - detBilin (Df z) (Dψ z)‖ₑ ∂volume).toReal) atTop (𝓝 0) := by
      simpa [Dfn, Dψn, ρ, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1_tend
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htoReal
    rw [← integral_sub (hint_n n) hint_lim]
    calc ‖∫ z in (W : Set ℂ), (detBilin (Dfn n z) (Dψn n z) - detBilin (Df z) (Dψ z)) ∂volume‖
        ≤ ∫ z in (W : Set ℂ), ‖detBilin (Dfn n z) (Dψn n z) - detBilin (Df z) (Dψ z)‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ = (∫⁻ z in (W : Set ℂ),
            ‖detBilin (Dfn n z) (Dψn n z) - detBilin (Df z) (Dψ z)‖ₑ ∂volume).toReal :=
          integral_norm_eq_lintegral_eNorm
            (f := fun z ↦ detBilin (Dfn n z) (Dψn n z) - detBilin (Df z) (Dψ z))
            ((hint_n n).sub hint_lim).aestronglyMeasurable
  have hconst_tend : Tendsto (fun _ : ℕ ↦ ‖∫ z in (W : Set ℂ), detBilin (Df z) (Dψ z) ∂volume‖)
      atTop (𝓝 0) := by
    refine hnorm_tend.congr fun n ↦ ?_
    rw [hzero_n n, zero_sub, norm_neg]
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst_tend)

/-- Pointwise Wirtinger cancellation identity for two `ℝ`-differentiable maps `f, g` sharing the
same Beltrami coefficient `μ` and a smooth test function `φℂ`. -/
public lemma wirtinger_pullback_cancellation {f g φℂ : ℂ → ℂ} {z μz : ℂ}
    (hfb : planarWirtingerDerivBar f z = μz * planarWirtingerDeriv f z)
    (hgb : planarWirtingerDerivBar g z = μz * planarWirtingerDeriv g z) :
    let Dψ : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ).precompL ℂ (fderiv ℝ g z) (φℂ (f z)) +
        (ContinuousLinearMap.mul ℝ ℂ).precompR ℂ (g z)
          ((fderiv ℝ φℂ (f z)).comp (fderiv ℝ f z))
    (I / 2) * (fderiv ℝ f z 1 * Dψ I - fderiv ℝ f z I * Dψ 1) =
      (complexJacobian f z : ℂ) * planarWirtingerDerivBar φℂ (f z) * g z := by
  intro Dψ
  set pf := planarWirtingerDeriv f z
  set qf := planarWirtingerDerivBar f z
  set pg := planarWirtingerDeriv g z
  set qg := planarWirtingerDerivBar g z
  set pφ := planarWirtingerDeriv φℂ (f z)
  set qφ := planarWirtingerDerivBar φℂ (f z)
  have hf1 : fderiv ℝ f z 1 = pf + qf := by
    simpa [pf, qf] using fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z 1
  have hfI : fderiv ℝ f z I = pf * I - qf * I := by
    have h := fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f z I
    simp only [Complex.conj_I, mul_neg] at h
    simpa [pf, qf, sub_eq_add_neg] using h
  have hg1 : fderiv ℝ g z 1 = pg + qg := by
    simpa [pg, qg] using fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar g z 1
  have hgI : fderiv ℝ g z I = pg * I - qg * I := by
    have h := fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar g z I
    simp only [Complex.conj_I, mul_neg] at h
    simpa [pg, qg, sub_eq_add_neg] using h
  have hcomp1 : fderiv ℝ φℂ (f z) (fderiv ℝ f z 1) =
      pφ * (pf + qf) + qφ * (conj pf + conj qf) := by
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hf1, map_add]
  have hcompI : fderiv ℝ φℂ (f z) (fderiv ℝ f z I) =
      pφ * (pf * I - qf * I) + qφ * (-conj pf * I + conj qf * I) := by
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hfI, map_sub,
      map_mul, map_mul, Complex.conj_I]
    ring
  have hDψ1 : Dψ 1 = (pg + qg) * φℂ (f z) + g z * (pφ * (pf + qf) + qφ * (conj pf + conj qf)) := by
    simp only [Dψ, add_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hg1, hcomp1]
  have hDψI : Dψ I = (pg * I - qg * I) * φℂ (f z) +
      g z * (pφ * (pf * I - qf * I) + qφ * (-conj pf * I + conj qf * I)) := by
    simp only [Dψ, add_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hgI, hcompI]
  have hJ : (complexJacobian f z : ℂ) = pf * conj pf - qf * conj qf := by
    rw [complexJacobian_apply, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.mul_conj', Complex.mul_conj']
  rw [hf1, hfI, hDψ1, hDψI, hJ, hfb, hgb]
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

end WeakDerivAndDivergence

end Complex
