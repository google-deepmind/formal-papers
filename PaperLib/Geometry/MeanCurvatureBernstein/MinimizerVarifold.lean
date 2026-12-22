module

public import PaperLib.Analysis.Sobolev.Hardy.Radial
public import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity
public import PaperLib.Geometry.MeanCurvatureBernstein.PerimeterCompactness
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.BoundedVariation.Perimeter
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Stationary Varifolds and Diffeomorphism Variations of Perimeter Minimizers

This module bridges local perimeter minimizers (`TauCeti.IsPerimeterMinimizerOn`) with Allard's
stationary varifold theory (`MeasureTheory.IsStationaryVarifoldOn`) and monotonicity:

1. **Piola identity and universal diffeomorphism perimeter bound**: for any global `C²`
   diffeomorphism `Φ : E → E` with positive Jacobian determinant and continuous inverse `Ψ`, the
   pullback `ψ(x) = det(DΦ x) • (DΦ x)⁻¹ (φ (Φ x))` satisfies
   `div ψ(x) = det(DΦ x) (div φ)(Φ x)`, yielding the exact cofactor Gauss–Green identity and
   perimeter bound `P(Φ '' s; U) ≤ ∫_{∂*s ∩ U} ‖cof(DΦ x) ν_s(x)‖`.
2. **Perimeter varifold and stationarity**: associating to `s` the `(m-1)`-varifold
   `TauCeti.perimeterVarifold Ω s` pushed forward along `x ↦ (x, tangentProj (ν_s x))`, every
   perimeter minimizer yields a stationary varifold on `Ω`, hence monotone ball perimeter ratios
   and finite density limits at every point.
-/

@[expose] public section

open MeasureTheory Metric Filter Function Set TopologicalSpace Module
open scoped ENNReal NNReal Topology ContDiff Distributions symmDiff Pointwise RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### Part 1: Piola Identity and Universal Diffeomorphism Perimeter Bound -/

section DiffeomorphismBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continuous linear map taking a bounded endomorphism of a real inner product space to its
adjoint. -/
private noncomputable def adjointCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) where
  toFun := ContinuousLinearMap.adjoint
  map_add' := map_add _
  map_smul' c A := by simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- An endomorphism of a finite-dimensional real inner product space with nonzero determinant is a
unit in the normed ring `E →L[ℝ] E`. -/
private lemma isUnit_of_det_ne_zero {L : E →L[ℝ] E} (hdet : L.det ≠ 0) : IsUnit L := by
  obtain ⟨u, hu⟩ :=
    (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet)
  let eL : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap L.toLinearMap (↑u⁻¹ : E →ₗ[ℝ] E)
    (by rw [← hu]; exact u.mul_inv) (by rw [← hu]; exact u.inv_mul)
  let e : E ≃L[ℝ] E := eL.toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = L := by ext v; rfl
  refine ⟨⟨L, (e.symm : E →L[ℝ] E), ?_, ?_⟩, rfl⟩
  · ext v; change L (e.symm v) = v; rw [← he]; exact e.apply_symm_apply v
  · ext v; change e.symm (L v) = v; rw [← he]; exact e.symm_apply_apply v

/-- Left/right cancellation of `L` with `Ring.inverse L` when `L.det ≠ 0`. -/
private lemma apply_ringInverse_apply {L : E →L[ℝ] E} (hdet : L.det ≠ 0) (v : E) :
    L (Ring.inverse L v) = v := by
  obtain ⟨u, rfl⟩ := isUnit_of_det_ne_zero hdet
  have hmul : (u : E →L[ℝ] E) * Ring.inverse (u : E →L[ℝ] E) = 1 := by
    rw [Ring.inverse_unit, Units.mul_inv]
  exact congrArg (fun T : E →L[ℝ] E ↦ T v) hmul

/-- Smoothness of `x ↦ Ring.inverse (fderiv ℝ Φ x)` for a `C²` map with nonvanishing
Jacobian. -/
private lemma contDiff_ringInverse_fderiv {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ)
    (hdet : ∀ x, (fderiv ℝ Φ x).det ≠ 0) :
    ContDiff ℝ 1 (fun x ↦ Ring.inverse (fderiv ℝ Φ x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨u, hu⟩ := isUnit_of_det_ne_zero (hdet x)
  have hinv : ContDiffAt ℝ 1 (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (fderiv ℝ Φ x) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  have hfd : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  exact hinv.comp x hfd.contDiffAt

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `x ↦ (fderiv ℝ Φ x).det` for a `C²` map. -/
private lemma contDiff_det_fderiv {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 1 (fun x ↦ (fderiv ℝ Φ x).det) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  exact ContinuousLinearMap.contDiff_det.comp hfd

/-- Derivative of `t ↦ (1 + t • A).det` at `0` is `trace A`. -/
private lemma hasDerivAt_det_one_add_smul_clm (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ E + t • A).det)
      (LinearMap.trace ℝ E A.toLinearMap) 0 := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b A.toLinearMap
  have heq : (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ E + t • A).det) =
      fun t : ℝ ↦ (1 + t • M).det := by
    funext t
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    simp [M, map_add, map_smul]
  rw [heq, LinearMap.trace_eq_matrix_trace ℝ b]
  exact Matrix.hasDerivAt_det_one_add_smul M

/-- Derivative of `t ↦ Ring.inverse (1 + t • A)` at `0` is `-A`. -/
private lemma hasDerivAt_ringInverse_one_add_smul_clm (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ ↦ Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)) (-A) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : E →L[ℝ] E) + t • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add (1 : E →L[ℝ] E)
  have h2 :=
    (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)).comp_hasDerivAt_of_eq 0 h1
      (by simp)
  simpa [ContinuousLinearMap.one_def, ContinuousLinearMap.mul_def, Function.comp_def,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using h2

/-- Global diffeomorphism existence for `x ↦ x + t • X x` when `|t| * M ≤ 1/2`. -/
theorem exists_diffeo_id_add_smul {X : E → E} (hX : ContDiff ℝ 2 X) {M : ℝ}
    (hDX : ∀ x, ‖fderiv ℝ X x‖ ≤ M) {t : ℝ} (ht : |t| * M ≤ 1 / 2) :
    let Φ : E → E := fun x ↦ x + t • X x
    ∃ Ψ : E → E, LeftInverse Ψ Φ ∧ RightInverse Ψ Φ ∧ Continuous Ψ ∧
      (∀ x, 0 < (fderiv ℝ Φ x).det) ∧ (∀ x, ‖fderiv ℝ (t • X) x‖ ≤ 1 / 2) := by
  intro Φ
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by norm_num)
  have hbound : ∀ x, ‖fderiv ℝ (t • X) x‖ ≤ 1 / 2 := fun x ↦ by
    rw [fderiv_const_smul (hX1.differentiable one_ne_zero x), norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hDX x) (abs_nonneg t)).trans ht
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) (t • X) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      (fun x ↦ (hX1.differentiable one_ne_zero x).const_smul t) (fun x ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hbound x
  have hcontr (z : E) : ContractingWith (1 / 2 : ℝ≥0) (fun y ↦ z - t • X y) := by
    refine ⟨by norm_num, ?_⟩
    intro x y
    simpa [eDist_eq_eNorm_sub, sub_sub_sub_cancel_left, eNorm_sub_rev] using hlip x y
  let Ψ : E → E := fun z ↦ (hcontr z).fixedPoint (fun y ↦ z - t • X y)
  have hΨ_fix (z : E) : z - t • X (Ψ z) = Ψ z := (hcontr z).fixedPoint_isFixedPt
  have hright : RightInverse Ψ Φ := fun z ↦ by
    change Ψ z + t • X (Ψ z) = z
    have h := hΨ_fix z
    calc Ψ z + t • X (Ψ z) = (z - t • X (Ψ z)) + t • X (Ψ z) := by nth_rw 1 [← h]
      _ = z := sub_add_cancel z _
  have hleft : LeftInverse Ψ Φ := fun x ↦ by
    have hfp : IsFixedPt (fun y ↦ Φ x - t • X y) x := by
      change (x + t • X x) - t • X x = x; abel
    exact ((hcontr (Φ x)).fixedPoint_unique hfp).symm
  have hΨ_lip : LipschitzWith 2 Ψ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    have hsub : z₁ - z₂ = (Ψ z₁ - Ψ z₂) + (t • X (Ψ z₁) - t • X (Ψ z₂)) := by
      have h1 : Ψ z₁ + t • X (Ψ z₁) = z₁ := hright z₁
      have h2 : Ψ z₂ + t • X (Ψ z₂) = z₂ := hright z₂
      calc z₁ - z₂
          = (Ψ z₁ + t • X (Ψ z₁)) - (Ψ z₂ + t • X (Ψ z₂)) := by rw [h1, h2]
        _ = (Ψ z₁ - Ψ z₂) + (t • X (Ψ z₁) - t • X (Ψ z₂)) := by abel
    have hXdiff : ‖t • X (Ψ z₁) - t • X (Ψ z₂)‖ ≤ (1 / 2 : ℝ) * ‖Ψ z₁ - Ψ z₂‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul (Ψ z₁) (Ψ z₂)
    have htri : ‖Ψ z₁ - Ψ z₂‖ - ‖t • X (Ψ z₁) - t • X (Ψ z₂)‖ ≤ ‖z₁ - z₂‖ := by
      have h1 : ‖Ψ z₁ - Ψ z₂‖ - ‖-(t • X (Ψ z₁) - t • X (Ψ z₂))‖ ≤
          ‖(Ψ z₁ - Ψ z₂) - -(t • X (Ψ z₁) - t • X (Ψ z₂))‖ :=
        norm_sub_norm_le _ _
      have h2 : (Ψ z₁ - Ψ z₂) - -(t • X (Ψ z₁) - t • X (Ψ z₂)) = z₁ - z₂ := by
        rw [sub_neg_eq_add, hsub]
      rw [norm_neg, h2] at h1
      exact h1
    rw [dist_eq_norm, dist_eq_norm]
    norm_cast
    linarith
  have hdet_pos : ∀ x, 0 < (fderiv ℝ Φ x).det := fun x ↦ by
    let g : ℝ → ℝ := fun s ↦ (ContinuousLinearMap.id ℝ E + (s * t) • fderiv ℝ X x).det
    have hg_cont : Continuous g := by
      refine (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp ?_
      exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hg0 : g 0 = 1 := by simp [g, ContinuousLinearMap.det]
    have hg_ne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : g s ≠ 0 := by
      intro h0
      have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h0
      obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      rw [LinearMap.mem_ker] at hv_ker
      change v + (s * t) • fderiv ℝ X x v = 0 at hv_ker
      have hv_eq : v = -((s * t) • fderiv ℝ X x v) := eq_neg_of_add_eq_zero_left hv_ker
      have hnorm : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
        calc ‖v‖ = ‖(s * t) • fderiv ℝ X x v‖ := by nth_rw 1 [hv_eq]; rw [norm_neg]
          _ = |s| * |t| * ‖fderiv ℝ X x v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul]
          _ ≤ 1 * |t| * (‖fderiv ℝ X x‖ * ‖v‖) := by
              have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
              gcongr
              exact ContinuousLinearMap.le_opNorm _ _
          _ = (|t| * ‖fderiv ℝ X x‖) * ‖v‖ := by ring
          _ ≤ (1 / 2) * ‖v‖ := by
              gcongr
              exact (mul_le_mul_of_nonneg_left (hDX x) (abs_nonneg t)).trans ht
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      linarith
    have hg1 : 0 < g 1 := by
      by_contra hle
      push Not at hle
      have hmem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨hle, hg0.symm ▸ zero_le_one⟩
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn hmem
      exact hg_ne s hs hgs
    have hfd_Φ : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x := by
      have h1 := (hasFDerivAt_id x).add
        ((hX1.differentiable one_ne_zero x).hasFDerivAt.const_smul t)
      exact h1.fderiv
    simpa [g, hfd_Φ] using hg1
  exact ⟨Ψ, hleft, hright, hΨ_lip.continuous, hdet_pos, hbound⟩

/-- Integration by parts for a `C¹` scalar function `f` and a `C¹` compactly supported vector
field `W`. -/
theorem integral_mul_trace_fderiv_eq_neg [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    {W : E → E} (hf : ContDiff ℝ 1 f) (hW : ContDiff ℝ 1 W) (hcW : HasCompactSupport W) :
    ∫ x, f x * LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
      -∫ x, fderiv ℝ f x (W x) := by
  have h0 := integral_trace_fderiv_eq_zero (mu := volume) (hf.smul hW) hcW.smul_left
  have hpt (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ f y • W y) x : E →ₗ[ℝ] E) =
        f x * LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) + fderiv ℝ f x (W x) :=
    trace_fderiv_smul (hf.differentiable one_ne_zero x) (hW.differentiable one_ne_zero x)
  have htr : Continuous (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have hint1 : Integrable
      (fun x ↦ f x * LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E)) volume :=
    (hf.continuous.mul
      (htr.comp (hW.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hcW.isCompact fun x hx ↦ by
          by_contra hxW
          have hW0 : W =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxW
          exact hx (by simp [hW0.fderiv_eq]))
  have hint2 : Integrable (fun x ↦ fderiv ℝ f x (W x)) volume :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply hW.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcW.isCompact fun x hx ↦ by
        by_contra hxW
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxW]))
  have hsum : ∫ x, (f x * LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) +
      fderiv ℝ f x (W x)) = 0 := by
    rw [← h0]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hpt x).symm)
  rw [integral_add hint1 hint2] at hsum
  linarith

variable [MeasurableSpace E] [BorelSpace E]

/-- **Piola identity** (4-line variational proof): for any global `C²` bijection `Φ : E → E`
with continuous inverse `Ψ` and positive Jacobian determinant `det (DΦ x) > 0`, and any `C¹_c`
vector field `φ : E → E`, the Piola pullback `ψ x = det (DΦ x) • (DΦ x)⁻¹ (φ (Φ x))` is
`C¹_c` and satisfies `div ψ x = det (DΦ x) * (div φ) (Φ x)` everywhere. -/
theorem piola_identity {Φ Ψ : E → E} (hleft : LeftInverse Ψ Φ) (hright : RightInverse Ψ Φ)
    (hΦ : ContDiff ℝ 2 Φ) (hΨ : Continuous Ψ) (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det)
    {φ : E → E} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    let ψ : E → E :=
      fun x ↦ (fderiv ℝ Φ x).det • Ring.inverse (fderiv ℝ Φ x) (φ (Φ x))
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ψ '' tsupport φ ∧
      ∀ x, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) =
        (fderiv ℝ Φ x).det * LinearMap.trace ℝ E (fderiv ℝ φ (Φ x) : E →ₗ[ℝ] E) := by
  intro ψ
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hdet_ne : ∀ x, (fderiv ℝ Φ x).det ≠ 0 := fun x ↦ (hdet x).ne'
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (contDiff_det_fderiv hΦ).smul ((contDiff_ringInverse_fderiv hΦ hdet_ne).clm_apply
      (hφ.comp hΦ1))
  have hsupp_sub : support ψ ⊆ Ψ '' tsupport φ := fun x hx ↦
    ⟨Φ x, subset_closure fun h0 ↦ hx (by simp [ψ, h0]), hleft x⟩
  have hK_cpt : IsCompact (Ψ '' tsupport φ) := hcφ.isCompact.image hΨ
  have hψ_tsupp : tsupport ψ ⊆ Ψ '' tsupport φ := closure_minimal hsupp_sub hK_cpt.isClosed
  have hψ_hc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub
  refine ⟨hψ_cd, hψ_hc, hψ_tsupp, ?_⟩
  let D : E → ℝ := fun x ↦
    LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) -
      (fderiv ℝ Φ x).det * LinearMap.trace ℝ E (fderiv ℝ φ (Φ x) : E →ₗ[ℝ] E)
  have htr_cont :
      Continuous (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have hD_cont : Continuous D :=
    (htr_cont.comp (hψ_cd.continuous_fderiv one_ne_zero)).sub
      ((contDiff_det_fderiv hΦ).continuous.mul
        ((htr_cont.comp (hφ.continuous_fderiv one_ne_zero)).comp hΦ1.continuous))
  have hD_zero : ∀ y, ((fderiv ℝ Φ (Ψ y)).det)⁻¹ * D (Ψ y) = 0 := by
    let F : E → ℝ := fun y ↦ ((fderiv ℝ Φ (Ψ y)).det)⁻¹ * D (Ψ y)
    have hF_cont : Continuous F :=
      (((contDiff_det_fderiv hΦ).continuous.comp hΨ).inv₀ fun y ↦ hdet_ne (Ψ y)).mul
        (hD_cont.comp hΨ)
    have hae : ∀ᵐ y ∂volume, F y = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_cont.locallyIntegrable
        fun g hg _hgc ↦ ?_
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
      have hcov (H : E → ℝ) : ∫ y, H y = ∫ x, (fderiv ℝ Φ x).det * H (Φ x) := by
        have h1 := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) (s := univ)
          (f := Φ) (f' := fderiv ℝ Φ) MeasurableSet.univ
          (fun x _ ↦ (hΦ1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
          hleft.injective.injOn H
        rw [image_univ_of_surjective hright.surjective, Measure.restrict_univ] at h1
        rw [h1]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp [smul_eq_mul, abs_of_pos (hdet x)])
      have hcov_F : ∫ y, g y • F y = ∫ x, g (Φ x) * D x := by
        rw [hcov (fun y ↦ g y • F y)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [F, hleft x, smul_eq_mul]
        field_simp [hdet_ne x]
      rw [hcov_F]
      have hLHS : ∫ x, g (Φ x) * LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) =
          -∫ x, (fderiv ℝ Φ x).det * fderiv ℝ g (Φ x) (φ (Φ x)) := by
        change ∫ x, (g ∘ Φ) x * LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) = _
        rw [integral_mul_trace_fderiv_eq_neg (hg1.comp hΦ1) hψ_cd hψ_hc]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [fderiv_comp x (hg1.differentiable one_ne_zero (Φ x))
          (hΦ1.differentiable one_ne_zero x)]
        simp only [ψ, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
          apply_ringInverse_apply (hdet_ne x)]
      have hint_A : Integrable
          (fun x ↦ g (Φ x) * LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E)) volume :=
        ((hg1.continuous.comp hΦ1.continuous).mul
          (htr_cont.comp (hψ_cd.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hψ_hc.isCompact fun x hx ↦ by
              by_contra hxψ
              have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxψ
              exact hx (by simp [h0.fderiv_eq]))
      have hint_B : Integrable (fun x ↦ g (Φ x) * ((fderiv ℝ Φ x).det *
          LinearMap.trace ℝ E (fderiv ℝ φ (Φ x) : E →ₗ[ℝ] E))) volume :=
        ((hg1.continuous.comp hΦ1.continuous).mul ((contDiff_det_fderiv hΦ).continuous.mul
          ((htr_cont.comp (hφ.continuous_fderiv one_ne_zero)).comp
            hΦ1.continuous))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hK_cpt fun x hx ↦ by
              by_contra hxK
              have h0 : φ =ᶠ[𝓝 (Φ x)] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
                hxK ⟨Φ x, h, hleft x⟩
              exact hx (by simp [h0.fderiv_eq]))
      have hsub : (fun x ↦ g (Φ x) * D x) = fun x ↦
          g (Φ x) * LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) -
          g (Φ x) * ((fderiv ℝ Φ x).det *
            LinearMap.trace ℝ E (fderiv ℝ φ (Φ x) : E →ₗ[ℝ] E)) := by
        ext x; simp only [D]; ring
      have hB_eq : ∫ x, g (Φ x) * ((fderiv ℝ Φ x).det *
            LinearMap.trace ℝ E (fderiv ℝ φ (Φ x) : E →ₗ[ℝ] E)) =
          ∫ y, g y * LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) := by
        rw [hcov (fun y ↦ g y * LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E))]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hsub, integral_sub hint_A hint_B, hLHS,
        ← hcov (fun y ↦ fderiv ℝ g y (φ y)), hB_eq,
        integral_mul_trace_fderiv_eq_neg hg1 hφ hcφ, sub_self]
    exact fun y ↦ congrFun ((hF_cont.ae_eq_iff_eq volume continuous_const).mp hae) y
  intro x
  have hx := hD_zero (Φ x)
  rw [hleft x] at hx
  rcases mul_eq_zero.mp hx with hinv | hDx
  · exact absurd (inv_eq_zero.mp hinv) (hdet_ne x)
  · exact sub_eq_zero.mp hDx

/-- A global `C¹` injection preserves null sets. -/
theorem volume_image_eq_zero_of_volume_eq_zero {Φ : E → E} (hΦ : ContDiff ℝ 1 Φ)
    (hinj : Injective Φ) {N : Set E} (hN : volume N = 0) : volume (Φ '' N) = 0 := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null (image_mono hNM) ?_
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hMm
    (fun x _ ↦ (hΦ.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) hinj.injOn
    (fun _ ↦ (1 : ℝ≥0∞))
  simpa [setLIntegral_measure_zero M _ hM0] using h1

/-- A global `C¹` bijection with continuous inverse preserves null-measurability. -/
theorem nullMeasurableSet_image_of_diffeo {Φ Ψ : E → E} (hleft : LeftInverse Ψ Φ)
    (hright : RightInverse Ψ Φ) (hΦ : ContDiff ℝ 1 Φ) (hΨ : Continuous Ψ) {s : Set E}
    (hs : NullMeasurableSet s volume) : NullMeasurableSet (Φ '' s) volume := by
  let h : E ≃ₜ E := ⟨⟨Φ, Ψ, hleft, hright⟩, hΦ.continuous, hΨ⟩
  obtain ⟨t, htm, hst⟩ := hs
  refine ⟨Φ '' t, h.measurableEmbedding.measurableSet_image.mpr htm, ?_⟩
  have hdiff : (Φ '' s) ∆ (Φ '' t) = Φ '' (s ∆ t) := by
    ext y
    constructor
    · rintro (⟨⟨x, hxs, rfl⟩, hnt⟩ | ⟨⟨x, hxt, rfl⟩, hns⟩)
      · exact ⟨x, Or.inl ⟨hxs, fun h ↦ hnt ⟨x, h, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hxt, fun h ↦ hns ⟨x, h, rfl⟩⟩, rfl⟩
    · rintro ⟨x, (⟨hxs, hnt⟩ | ⟨hxt, hns⟩), rfl⟩
      · exact Or.inl ⟨⟨x, hxs, rfl⟩, fun ⟨x', hx', heq⟩ ↦
          hnt (hleft.injective heq ▸ hx')⟩
      · exact Or.inr ⟨⟨x, hxt, rfl⟩, fun ⟨x', hx', heq⟩ ↦
          hns (hleft.injective heq ▸ hx')⟩
  have hnull : volume (s ∆ t) = 0 := measure_symmDiff_eq_zero_iff.mpr hst
  have hnull2 : volume ((Φ '' s) ∆ (Φ '' t)) = 0 := by
    rw [hdiff]; exact volume_image_eq_zero_of_volume_eq_zero hΦ hleft.injective hnull
  exact measure_symmDiff_eq_zero_iff.mp hnull2

end DiffeomorphismBound

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exact cofactor Gauss–Green identity under a global `C²` diffeomorphism**: for any set `s`
of locally finite perimeter in `Ω` and any `C¹` compactly supported vector field `φ` with
`Ψ '' tsupport φ ⊆ Ω`,
`∫ y in Φ '' s, div φ y = ∫ x in ∂*(s; Ω), ⟪φ (Φ x), cof(DΦ x) ν_s(x)⟫`. -/
theorem HasLocallyFinitePerimeterOn.integral_trace_fderiv_image_eq {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) {Φ Ψ : E → E} (hleft : LeftInverse Ψ Φ)
    (hright : RightInverse Ψ Φ) (hΦ : ContDiff ℝ 2 Φ) (hΨ : Continuous Ψ)
    (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det) {φ : E → E} (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hsupp : Ψ '' tsupport φ ⊆ Ω) :
    ∫ y in Φ '' s, LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) =
      ∫ x in reducedBoundary volume Ω s,
        ⟪φ (Φ x), (fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)⟫
          ∂μHE[finrank ℝ E - 1] := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  obtain ⟨hψ_cd, hψ_hc, hψ_tsupp, hpiola⟩ :=
    piola_identity hleft hright hΦ hΨ hdet hφ hcφ
  set ψ : E → E := fun x ↦ (fderiv ℝ Φ x).det • Ring.inverse (fderiv ℝ Φ x) (φ (Φ x))
  have hgg := hs.integral_trace_fderiv_eq_integral_inner_outerNormal hψ_cd hψ_hc
    (hψ_tsupp.trans hsupp)
  obtain ⟨s₀, hs₀_meas, hs₀_ae⟩ := hs.nullMeasurableSet_inter
  have hΦ_s₀ : (Φ '' (s ∩ (Ω : Set E))) =ᵐ[volume] Φ '' s₀ := by
    have hdiff :
        (Φ '' (s ∩ (Ω : Set E))) ∆ (Φ '' s₀) = Φ '' ((s ∩ (Ω : Set E)) ∆ s₀) := by
      ext y
      constructor
      · rintro (⟨⟨x, hx, rfl⟩, hnt⟩ | ⟨⟨x, hx, rfl⟩, hns⟩)
        · exact ⟨x, Or.inl ⟨hx, fun h ↦ hnt ⟨x, h, rfl⟩⟩, rfl⟩
        · exact ⟨x, Or.inr ⟨hx, fun h ↦ hns ⟨x, h, rfl⟩⟩, rfl⟩
      · rintro ⟨x, (⟨hx, hnt⟩ | ⟨hx, hns⟩), rfl⟩
        · exact Or.inl ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ ↦
            hnt (hleft.injective heq ▸ hx')⟩
        · exact Or.inr ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ ↦
            hns (hleft.injective heq ▸ hx')⟩
    have h0 : volume ((s ∩ (Ω : Set E)) ∆ s₀) = 0 :=
      measure_symmDiff_eq_zero_iff.mpr hs₀_ae
    have h0' : volume ((Φ '' (s ∩ (Ω : Set E))) ∆ (Φ '' s₀)) = 0 := by
      rw [hdiff]; exact volume_image_eq_zero_of_volume_eq_zero hΦ1 hleft.injective h0
    exact measure_symmDiff_eq_zero_iff.mp h0'
  have hΦ_eq_Ω : ∫ y in Φ '' s, LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) =
      ∫ y in Φ '' (s ∩ (Ω : Set E)),
        LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) := by
    have hΦ_Ω_open : IsOpen (Φ '' (Ω : Set E)) := by
      have heq : Φ '' (Ω : Set E) = Ψ ⁻¹' (Ω : Set E) := by
        ext y
        exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ by simpa [hleft x] using hx,
          fun hy ↦ ⟨Ψ y, hy, hright y⟩⟩
      rw [heq]; exact Ω.isOpen.preimage hΨ
    have hsub_ΦΩ : tsupport φ ⊆ Φ '' (Ω : Set E) := fun y hy ↦
      ⟨Ψ y, hsupp ⟨y, hy, rfl⟩, hright y⟩
    have hoff (y : E) (hy : y ∉ Φ '' (Ω : Set E)) :
        LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) = 0 := by
      have h0 : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hy (hsub_ΦΩ h)
      simp [h0.fderiv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Φ '' s)) hoff,
      Measure.restrict_restrict hΦ_Ω_open.measurableSet]
    congr 2; ext y
    exact ⟨fun ⟨⟨x, hxΩ, hy⟩, ⟨x', hx's, heq⟩⟩ ↦
        ⟨x, ⟨hleft.injective (heq.trans hy.symm) ▸ hx's, hxΩ⟩, hy⟩,
      fun ⟨x, ⟨hxs, hxΩ⟩, hy⟩ ↦ ⟨⟨x, hxΩ, hy⟩, ⟨x, hxs, hy⟩⟩⟩
  have hcov : ∫ y in Φ '' s₀, LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) =
      ∫ x in s₀, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul (μ := volume) hs₀_meas
      (fun x _ ↦ (hΦ1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      hleft.injective.injOn]
    refine setIntegral_congr_fun hs₀_meas fun x _ ↦ ?_
    simp only [smul_eq_mul, abs_of_pos (hdet x), hpiola x]
  have hs_eq : ∫ x in s₀, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) =
      ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) := by
    rw [← setIntegral_congr_set hs₀_ae]
    have hoff (x : E) (hx : x ∉ (Ω : Set E)) :
        LinearMap.trace ℝ E (fderiv ℝ ψ x : E →ₗ[ℝ] E) = 0 := by
      have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
        hx ((hψ_tsupp.trans hsupp) h)
      simp [h0.fderiv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict s) hoff,
      Measure.restrict_restrict Ω.isOpen.measurableSet, inter_comm]
  rw [hΦ_eq_Ω, setIntegral_congr_set hΦ_s₀, hcov, hs_eq, hgg]
  refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x _ ↦ ?_
  simp only [ψ, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- **Universal diffeomorphism perimeter bound**: if `Φ` is a global `C²` diffeomorphism with
positive Jacobian determinant and continuous inverse `Ψ`, equal to the identity outside a compact
subset `K ⊆ U ≤ Ω`, and `s` has locally finite perimeter in `Ω`, then
`P(Φ '' s; U) ≤ ∫⁻ x in ∂*(s; Ω) ∩ U, ‖cof(DΦ x) ν_s(x)‖ₑ`. -/
theorem HasLocallyFinitePerimeterOn.perimeter_image_le_lintegral_cofactor {Ω U : Opens E}
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {Φ Ψ : E → E}
    (hleft : LeftInverse Ψ Φ) (hright : RightInverse Ψ Φ) (hΦ : ContDiff ℝ 2 Φ)
    (hΨ : Continuous Ψ) (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det) {K : Set E}
    (hKU : K ⊆ U) (hUΩ : U ≤ Ω) (hΦ_id : ∀ x ∉ K, Φ x = x) :
    perimeter volume U (Φ '' s) ≤
      ∫⁻ x in reducedBoundary volume Ω s ∩ (U : Set E),
        ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)‖ₑ
          ∂μHE[finrank ℝ E - 1] := by
  have hΨ_U : ∀ y ∈ (U : Set E), Ψ y ∈ (U : Set E) := fun y hy ↦ by
    by_cases hK' : Ψ y ∈ K
    · exact hKU hK'
    · have hfix : Φ (Ψ y) = Ψ y := hΦ_id (Ψ y) hK'
      rw [hright y] at hfix
      exact hfix ▸ hy
  have hΦ_U_iff (x : E) : Φ x ∈ (U : Set E) ↔ x ∈ (U : Set E) := by
    constructor
    · intro hx; simpa [hleft x] using hΨ_U (Φ x) hx
    · intro hx
      by_cases hxK : x ∈ K
      · by_cases hΦK : Φ x ∈ K
        · exact hKU hΦK
        · have h1 : Φ (Φ x) = Φ x := hΦ_id (Φ x) hΦK
          exact absurd ((hleft.injective h1).symm ▸ hxK) hΦK
      · rwa [hΦ_id x hxK]
  rw [perimeter_def, totalVariationOn_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hφ_cd : ContDiff ℝ 1 (φ : E → E) := φ.contDiff.of_le (by simp)
  have hΨ_supp : Ψ '' tsupport (φ : E → E) ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩; exact hUΩ (hΨ_U y (φ.tsupport_subset hy))
  have hΦ_s_meas : NullMeasurableSet ((Φ '' s) ∩ (U : Set E)) volume := by
    have hΦ_U : (Φ '' s) ∩ (U : Set E) = Φ '' (s ∩ (U : Set E)) := by
      ext y
      exact ⟨fun ⟨⟨x, hxs, hy⟩, hyU⟩ ↦
          ⟨x, ⟨hxs, (hΦ_U_iff x).mp (hy ▸ hyU)⟩, hy⟩,
        fun ⟨x, ⟨hxs, hxU⟩, hy⟩ ↦ ⟨⟨x, hxs, hy⟩, hy ▸ (hΦ_U_iff x).mpr hxU⟩⟩
    have hsU_meas : NullMeasurableSet (s ∩ (U : Set E)) volume := by
      have heq : s ∩ (U : Set E) = (s ∩ (Ω : Set E)) ∩ (U : Set E) := by
        ext x
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hUΩ h2⟩, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact hs.nullMeasurableSet_inter.inter U.isOpen.measurableSet.nullMeasurableSet
    rw [hΦ_U]
    exact nullMeasurableSet_image_of_diffeo hleft hright (hΦ.of_le (by norm_num)) hΨ hsU_meas
  have hdiv_eq : ∫ y, TestFunction.divergenceCLM φ y * (Φ '' s).indicator 1 y =
      ∫ y in Φ '' s, LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) y : E →ₗ[ℝ] E) := by
    have hoff (y : E) (hy : y ∉ (U : Set E)) :
        LinearMap.trace ℝ E (fderiv ℝ (φ : E → E) y : E →ₗ[ℝ] E) = 0 := by
      have h0 : (φ : E → E) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦
        hy (φ.tsupport_subset h)
      simp [h0.fderiv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Φ '' s)) hoff,
      Measure.restrict_restrict U.isOpen.measurableSet, inter_comm,
      ← integral_indicator₀ hΦ_s_meas]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change TestFunction.divergenceCLM φ y * (Φ '' s).indicator 1 y = _
    rw [TestFunction.divergenceCLM_apply]
    by_cases hyU : y ∈ (U : Set E)
    · by_cases hys : y ∈ Φ '' s <;> simp [hyU, hys]
    · simp [hyU, hoff y hyU]
  have hoff_R (x : E) (hxU : x ∉ (U : Set E)) :
      ⟪φ (Φ x), (fderiv ℝ Φ x).det •
        (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)⟫ = 0 := by
    have hΦx : Φ x ∉ (U : Set E) := mt (hΦ_U_iff x).mp hxU
    have hφ0 : φ (Φ x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hΦx (φ.tsupport_subset h)
    simp [hφ0]
  rw [hdiv_eq, hs.integral_trace_fderiv_image_eq hleft hright hΦ hΨ hdet hφ_cd
    φ.hasCompactSupport hΨ_supp,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) hoff_R,
    Measure.restrict_restrict U.isOpen.measurableSet, inter_comm]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono'
      (measurableSet_reducedBoundary_measurability.inter U.isOpen.measurableSet) fun x _ ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖⟪φ (Φ x), (fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)⟫‖
      ≤ ‖φ (Φ x)‖ * ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 * ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)‖ :=
        mul_le_mul_of_nonneg_right (hφ (Φ x)) (norm_nonneg _)
    _ = _ := one_mul _

end

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section DiffeomorphismBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **First-and-second variation master inequality for perimeter minimizers**: if `s` is a
perimeter minimizer on `Ω` and `Φ` is a global `C²` diffeomorphism with positive Jacobian
determinant and continuous inverse `Ψ`, equal to the identity off a compact `K ⊆ Ω`, then
`0 ≤ ∫ x in ∂*(s; Ω) ∩ K, (‖det(DΦ x) • ((DΦ x)⁻¹)† ν_s(x)‖ - 1)`. -/
theorem IsPerimeterMinimizerOn.zero_le_integral_cofactor_sub_one {Ω : Opens E} {s : Set E}
    (hs : IsPerimeterMinimizerOn Ω s) {Φ Ψ : E → E} (hleft : LeftInverse Ψ Φ)
    (hright : RightInverse Ψ Φ) (hΦ : ContDiff ℝ 2 Φ) (hΨ : Continuous Ψ)
    (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hΦ_id : ∀ x ∉ K, Φ x = x) :
    0 ≤ ∫ x in reducedBoundary volume Ω s ∩ K,
      (‖(fderiv ℝ Φ x).det •
        (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)‖ - 1)
        ∂μHE[finrank ℝ E - 1] := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hdet_ne : ∀ x, (fderiv ℝ Φ x).det ≠ 0 := fun x ↦ (hdet x).ne'
  obtain ⟨U_set, hU_open, hKU, hUΩ, hU_cpt⟩ :=
    exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  let U : Opens E := ⟨U_set, hU_open⟩
  have hU_le : U ≤ Ω := subset_closure.trans hUΩ
  have hmeas_Φs : NullMeasurableSet (Φ '' (s ∩ (Ω : Set E))) volume :=
    nullMeasurableSet_image_of_diffeo hleft hright hΦ1 hΨ hs.1.nullMeasurableSet_inter
  have hmin_U : perimeter volume U s ≤ perimeter volume U (Φ '' s) := by
    have hdiff0 : volume ((s ∆ (Φ '' (s ∩ (Ω : Set E)))) ∩ ((Ω : Set E) \ K)) = 0 := by
      have heq : (s ∆ (Φ '' (s ∩ (Ω : Set E)))) ∩ ((Ω : Set E) \ K) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_symmDiff, Set.mem_sdiff, mem_empty_iff_false, iff_false]
        rintro ⟨hsym, hxΩ, hxK⟩
        have hfix : Φ x = x := hΦ_id x hxK
        have hΨfix : Ψ x = x := calc Ψ x = Ψ (Φ x) := by rw [hfix]
          _ = x := hleft x
        rcases hsym with ⟨hxs, hnt⟩ | ⟨⟨y, hy, hyx⟩, hns⟩
        · exact hnt ⟨x, ⟨hxs, hxΩ⟩, hfix⟩
        · have hy_eq : y = x := by rw [← hleft y, hyx, hΨfix]
          exact hns (hy_eq ▸ hy.1)
      rw [heq, measure_empty]
    have h1 := hs.2 (Φ '' (s ∩ (Ω : Set E))) K hmeas_Φs hK hKΩ hdiff0 U hKU hU_le
    refine h1.trans_eq (perimeter_congr_of_inter_eq ?_)
    ext y; simp only [mem_inter_iff]
    refine ⟨fun ⟨⟨x, ⟨hxs, _⟩, hy⟩, hyU⟩ ↦ ⟨⟨x, hxs, hy⟩, hyU⟩,
      fun ⟨⟨x, hxs, hy⟩, hyU⟩ ↦ ⟨⟨x, ⟨hxs, ?_⟩, hy⟩, hyU⟩⟩
    by_cases hxK : x ∈ K
    · exact hKΩ hxK
    · rw [← hy, hΦ_id x hxK] at hyU; exact hU_le hyU
  have hbound := hmin_U.trans (hs.1.perimeter_image_le_lintegral_cofactor hleft hright hΦ hΨ hdet
    hKU hU_le hΦ_id)
  set f : E → ℝ := fun x ↦
    ‖(fderiv ℝ Φ x).det •
      (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormalBorel volume Ω s x)‖
  have hf_off_K (x : E) (hxK : x ∉ K) (hxR : x ∈ reducedBoundary volume Ω s) : f x = 1 := by
    have hΦ_loc : Φ =ᶠ[𝓝 x] id := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact hΦ_id y hy
    have hfd : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E := by
      rw [hΦ_loc.fderiv_eq, fderiv_id]
    have hinv1 : Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
      change Ring.inverse (1 : E →L[ℝ] E) = 1; exact Ring.inverse_one (E →L[ℝ] E)
    have hdet1 : (ContinuousLinearMap.id ℝ E).det = 1 := by simp [ContinuousLinearMap.det]
    simp only [f, hfd, hdet1, hinv1, one_smul, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, outerNormalBorel_of_mem hxR, norm_outerNormal hxR]
  have hRU_fin :
      μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩ (U : Set E)) < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ subset_closure))
      (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s hU_cpt hUΩ)
  have h1_cont : Continuous
      (fun x ↦ (fderiv ℝ Φ x).det • (Ring.inverse (fderiv ℝ Φ x)).adjoint) :=
    (contDiff_det_fderiv hΦ).continuous.smul
      (ContinuousLinearMap.adjoint.continuous.comp
        (contDiff_ringInverse_fderiv hΦ hdet_ne).continuous)
  have hf_meas : Measurable f :=
    ((continuous_fst.clm_apply continuous_snd).measurable.comp
      (h1_cont.measurable.prodMk measurable_outerNormalBorel)).norm
  obtain ⟨C, hC⟩ := hU_cpt.exists_bound_of_continuousOn h1_cont.continuousOn
  have hRU_int : IntegrableOn f (reducedBoundary volume Ω s ∩ (U : Set E))
      μHE[finrank ℝ E - 1] := by
    refine Integrable.mono' (integrableOn_const hRU_fin.ne (C := max C 0))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem
      (measurableSet_reducedBoundary_measurability.inter U.isOpen.measurableSet)]
      with x ⟨hxR, hxU⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc f x ≤ ‖(fderiv ℝ Φ x).det • (Ring.inverse (fderiv ℝ Φ x)).adjoint‖ *
            ‖outerNormalBorel volume Ω s x‖ := by
          simpa [f, smul_apply] using
            ((fderiv ℝ Φ x).det • (Ring.inverse (fderiv ℝ Φ x)).adjoint).le_opNorm
              (outerNormalBorel volume Ω s x)
      _ ≤ max C 0 * 1 := by
          rw [outerNormalBorel_of_mem hxR, norm_outerNormal hxR]
          exact mul_le_mul_of_nonneg_right ((hC x (subset_closure hxU)).trans (le_max_left _ _))
            zero_le_one
      _ = max C 0 := mul_one _
  have h1_int : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (reducedBoundary volume Ω s ∩ (U : Set E))
      μHE[finrank ℝ E - 1] := integrableOn_const hRU_fin.ne
  have hP_U_eq : perimeter volume U s =
      μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩ (U : Set E)) := by
    have hmap := congrArg (fun ν : Measure E ↦ ν (U : Set E))
      (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
    rw [Measure.map_apply measurable_subtypeVal U.isOpen.measurableSet,
      Measure.restrict_apply U.isOpen.measurableSet, inter_comm] at hmap
    rw [perimeter_def,
      ← variationMeasure_preimage_coe hs.1.locallyIntegrableOn
        (fun _ hL hLΩ ↦ hs.1.exists_opens_totalVariationOn_ne_top hL hLΩ) hU_le,
      hmap]
  have hlin_f : ∫⁻ x in reducedBoundary volume Ω s ∩ (U : Set E),
        ‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)‖ₑ
          ∂μHE[finrank ℝ E - 1] =
      ENNReal.ofReal (∫ x in reducedBoundary volume Ω s ∩ (U : Set E),
        f x ∂μHE[finrank ℝ E - 1]) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRU_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    refine setLIntegral_congr_fun
      (measurableSet_reducedBoundary_measurability.inter U.isOpen.measurableSet)
      fun x hx ↦ ?_
    simp only [f, outerNormalBorel_of_mem hx.1, ofReal_norm]
  have hlin_1 : perimeter volume U s =
      ENNReal.ofReal (∫ _x in reducedBoundary volume Ω s ∩ (U : Set E),
        (1 : ℝ) ∂μHE[finrank ℝ E - 1]) := by
    rw [hP_U_eq, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      ENNReal.ofReal_toReal hRU_fin.ne]
  rw [hlin_1, hlin_f] at hbound
  have hle_real :
      ∫ _x in reducedBoundary volume Ω s ∩ (U : Set E), (1 : ℝ) ∂μHE[finrank ℝ E - 1] ≤
      ∫ x in reducedBoundary volume Ω s ∩ (U : Set E), f x ∂μHE[finrank ℝ E - 1] :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hbound
  have hsub_nonneg :
      0 ≤ ∫ x in reducedBoundary volume Ω s ∩ (U : Set E),
        (f x - 1) ∂μHE[finrank ℝ E - 1] := by
    rw [integral_sub hRU_int h1_int]; linarith
  have hU_to_K :
      ∫ x in reducedBoundary volume Ω s ∩ (U : Set E), (f x - 1) ∂μHE[finrank ℝ E - 1] =
      ∫ x in reducedBoundary volume Ω s ∩ K,
        (‖(fderiv ℝ Φ x).det •
          (Ring.inverse (fderiv ℝ Φ x)).adjoint (outerNormal volume Ω s x)‖ - 1)
          ∂μHE[finrank ℝ E - 1] := by
    have hsub_K : reducedBoundary volume Ω s ∩ K ⊆
        reducedBoundary volume Ω s ∩ (U : Set E) :=
      inter_subset_inter_right _ hKU
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μHE[finrank ℝ E - 1])
      (measurableSet_reducedBoundary_measurability.inter U.isOpen.measurableSet) hsub_K
      (fun x hx ↦ by simp [hf_off_K x (fun h ↦ hx.2 ⟨hx.1.1, h⟩) hx.1.1])]
    exact setIntegral_congr_fun
      (measurableSet_reducedBoundary_measurability.inter hK.isClosed.measurableSet)
      fun x hx ↦ by simp only [f, outerNormalBorel_of_mem hx.1]
  linarith

end DiffeomorphismBound

/-! ### Part 2: Perimeter Varifold and Stationarity -/

section PerimeterVarifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection `I - v ⊗ v` onto the hyperplane orthogonal to a unit vector `v`. -/
noncomputable def tangentProj (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ v).smulRight v

theorem tangentProj_def (v : E) :
    tangentProj v = ContinuousLinearMap.id ℝ E - (innerSL ℝ v).smulRight v := rfl

@[simp, grind =] theorem tangentProj_apply (v w : E) :
    tangentProj v w = w - ⟪v, w⟫ • v := rfl

@[simp, grind =] theorem tangentProj_orthCompl (v : E) :
    (tangentProj v).orthCompl = (innerSL ℝ v).smulRight v := by
  ext w; simp [ContinuousLinearMap.orthCompl_apply, tangentProj_apply]

/-- Continuity of `v ↦ tangentProj v`. -/
@[continuity, fun_prop]
theorem continuous_tangentProj : Continuous (tangentProj : E → E →L[ℝ] E) := by
  have h1 : Continuous (fun v : E ↦ (innerSL ℝ v : E →L[ℝ] ℝ)) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous
  have h2 : Continuous (fun p : (E →L[ℝ] ℝ) × E ↦ p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂
  exact continuous_const.sub (h2.comp (h1.prodMk continuous_id))

/-- For a unit vector `v`, `‖(tangentProj v).orthCompl w‖ = |⟪v, w⟫|`. -/
theorem norm_tangentProj_orthCompl {v : E} (hv : ‖v‖ = 1) (w : E) :
    ‖(tangentProj v).orthCompl w‖ = |⟪v, w⟫| := by
  rw [tangentProj_orthCompl, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    norm_smul, Real.norm_eq_abs, hv, mul_one]

variable [FiniteDimensional ℝ E]

/-- For a unit vector `v` in a nontrivial space `E`, `tangentProj v` belongs to the
`(finrank ℝ E - 1)`-dimensional projection Grassmannian. -/
theorem tangentProj_mem_projectionGrassmannian {v : E} (hv : ‖v‖ = 1)
    (hdim : 1 ≤ finrank ℝ E) :
    tangentProj v ∈ projectionGrassmannian E (finrank ℝ E - 1) := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hrank1_sa : IsSelfAdjoint ((innerSL ℝ v).smulRight v) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm v x, real_inner_comm y v]; ring
  have hrank1_idem : IsIdempotentElem ((innerSL ℝ v).smulRight v) := by
    ext w
    change ⟪v, ⟪v, w⟫ • v⟫ • v = ⟪v, w⟫ • v
    rw [real_inner_smul_right, hvv, mul_one]
  have hrank1_tr : LinearMap.trace ℝ E ((innerSL ℝ v).smulRight v : E →ₗ[ℝ] E) = 1 := by
    change LinearMap.trace ℝ E ((innerSL ℝ v).toLinearMap.smulRight v) = 1
    rw [LinearMap.trace_smulRight]; exact hvv
  rw [mem_projectionGrassmannian_iff]
  refine ⟨(IsSelfAdjoint.one _).sub hrank1_sa, hrank1_idem.one_sub, ?_⟩
  rw [tangentProj_def, ContinuousLinearMap.toLinearMap_sub, map_sub,
    ContinuousLinearMap.coe_id, LinearMap.trace_id, hrank1_tr, Nat.cast_sub hdim,
    Nat.cast_one]

/-- Tangential divergence of `X` along `tangentProj v` equals `div X - ⟪DX(v), v⟫`. -/
theorem tangentialDivergence_tangentProj (v : E) (X : E → E) (x : E) :
    tangentialDivergence (tangentProj v) X x =
      LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) - ⟪fderiv ℝ X x v, v⟫ := by
  rw [tangentialDivergence_def, tangentProj_def, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.toLinearMap_sub, map_sub]
  congr 1
  have hcomp : (((innerSL ℝ v).smulRight v).comp (fderiv ℝ X x)).toLinearMap =
      ((innerSL ℝ v).comp (fderiv ℝ X x)).toLinearMap.smulRight v := by
    ext w; simp
  rw [hcomp, LinearMap.trace_smulRight]
  simp [real_inner_comm]

variable [MeasurableSpace E] [BorelSpace E]

/-- The `(finrank ℝ E - 1)`-varifold associated to a set `s` on an open domain `Ω`, obtained by
pushing forward `μHE[m-1] ⌊ ∂*(s; Ω)` along
`x ↦ (x, tangentProj (outerNormalBorel volume Ω s x))`. -/
noncomputable def perimeterVarifold (Ω : Opens E) (s : Set E) :
    Measure (E × (E →L[ℝ] E)) :=
  Measure.map (fun x : E ↦ (x, tangentProj (outerNormalBorel volume Ω s x)))
    (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s))

theorem perimeterVarifold_def (Ω : Opens E) (s : Set E) :
    perimeterVarifold Ω s =
      Measure.map (fun x : E ↦ (x, tangentProj (outerNormalBorel volume Ω s x)))
        (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) := rfl

/-- `perimeterVarifold Ω s` is a `(finrank ℝ E - 1)`-varifold on `Ω` whenever
`1 ≤ finrank ℝ E`. -/
theorem isVarifoldOn_perimeterVarifold (hdim : 1 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    IsVarifoldOn (finrank ℝ E - 1) (Ω : Set E) (perimeterVarifold Ω s) := by
  have hg : Measurable (fun x : E ↦ (x, tangentProj (outerNormalBorel volume Ω s x))) :=
    measurable_id.prodMk (continuous_tangentProj.measurable.comp measurable_outerNormalBorel)
  refine ⟨Ω.isOpen, ?_, fun K hK hKΩ ↦ ?_⟩
  · rw [perimeterVarifold_def, Measure.map_apply hg
      (Ω.isOpen.measurableSet.prod measurableSet_projectionGrassmannian).compl,
      Measure.restrict_apply' measurableSet_reducedBoundary_measurability]
    refine measure_mono_null (fun x ⟨hx_compl, hxR⟩ ↦ False.elim ?_)
      (measure_empty (μ := μHE[finrank ℝ E - 1]))
    exact hx_compl ⟨reducedBoundary_subset hxR, by
      dsimp only
      rw [outerNormalBorel_of_mem hxR]
      exact tangentProj_mem_projectionGrassmannian (norm_outerNormal hxR) hdim⟩
  · rw [perimeterVarifold_def, Measure.map_apply hg
      (hK.isClosed.measurableSet.prod measurableSet_projectionGrassmannian),
      Measure.restrict_apply' measurableSet_reducedBoundary_measurability]
    refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_)
      (euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s hK hKΩ)
    exact ⟨hx.2, hx.1.1⟩

/-- Spatial weight measure of `perimeterVarifold Ω s` equals `μHE[m-1] ⌊ ∂*(s; Ω)`. -/
theorem varifoldWeight_perimeterVarifold (hdim : 1 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    varifoldWeight (finrank ℝ E - 1) (perimeterVarifold Ω s) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s) := by
  have hg : Measurable (fun x : E ↦ (x, tangentProj (outerNormalBorel volume Ω s x))) :=
    measurable_id.prodMk (continuous_tangentProj.measurable.comp measurable_outerNormalBorel)
  rw [(isVarifoldOn_perimeterVarifold hdim Ω s).varifoldWeight_eq_map_fst, perimeterVarifold_def,
    Measure.map_map measurable_fst hg]
  simp [Function.comp_def]

/-- On every open `U ≤ Ω`, the spatial weight of `perimeterVarifold Ω s` equals
`perimeter volume U s`. -/
theorem varifoldWeight_perimeterVarifold_open (hdim : 1 ≤ finrank ℝ E) {Ω U : Opens E}
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) (hUΩ : U ≤ Ω) :
    varifoldWeight (finrank ℝ E - 1) (perimeterVarifold Ω s) (U : Set E) =
      perimeter volume U s := by
  rw [varifoldWeight_perimeterVarifold hdim Ω s, Measure.restrict_apply U.isOpen.measurableSet]
  have hmap := congrArg (fun ν : Measure E ↦ ν (U : Set E))
    (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
  rw [Measure.map_apply measurable_subtypeVal U.isOpen.measurableSet,
    Measure.restrict_apply U.isOpen.measurableSet] at hmap
  rw [← hmap, perimeter_def,
    variationMeasure_preimage_coe hs.locallyIntegrableOn
      (fun _ hL hLΩ ↦ hs.exists_opens_totalVariationOn_ne_top hL hLΩ) hUΩ]

/-- First variation of `perimeterVarifold Ω s` along a `C¹` vector field `X`. -/
theorem varifoldFirstVariation_perimeterVarifold {Ω : Opens E} {s : Set E} {X : E → E}
    (hX : ContDiff ℝ 1 X) :
    varifoldFirstVariation (perimeterVarifold Ω s) X =
      ∫ x in reducedBoundary volume Ω s,
        tangentialDivergence (tangentProj (outerNormal volume Ω s x)) X x
          ∂μHE[finrank ℝ E - 1] := by
  have hg : Measurable (fun x : E ↦ (x, tangentProj (outerNormalBorel volume Ω s x))) :=
    measurable_id.prodMk (continuous_tangentProj.measurable.comp measurable_outerNormalBorel)
  rw [varifoldFirstVariation_def, perimeterVarifold_def,
    integral_map hg.aemeasurable (continuous_tangentialDivergence hX).aestronglyMeasurable]
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ by
    simp only [outerNormalBorel_of_mem hx]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise first derivative of the cofactor norm
`t ↦ ‖det(I + t A) • ((I + t A)⁻¹)† v‖` at `0`. -/
private lemma hasDerivAt_norm_cofactor_one_add_smul (A : E →L[ℝ] E) {v : E} (hv : ‖v‖ = 1) :
    HasDerivAt (fun t : ℝ ↦ ‖(ContinuousLinearMap.id ℝ E + t • A).det •
        (Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)).adjoint v‖)
      (LinearMap.trace ℝ E A.toLinearMap - ⟪A v, v⟫) 0 := by
  have hdet := hasDerivAt_det_one_add_smul_clm A
  have hinv := hasDerivAt_ringInverse_one_add_smul_clm A
  let L_adj : (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℝ E v).comp adjointCLM
  have hadj : HasDerivAt (fun t : ℝ ↦
      (Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)).adjoint v) (-A.adjoint v) 0 := by
    have h1 := L_adj.hasFDerivAt.comp_hasDerivAt 0 hinv
    simpa [L_adj, adjointCLM, Function.comp_def, map_neg] using h1
  have hvec : HasDerivAt
      (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ E + t • A).det •
        (Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)).adjoint v)
      ((ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det • (-A.adjoint v) +
        (LinearMap.trace ℝ E A.toLinearMap) •
          (Ring.inverse (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A)).adjoint v) 0 :=
    hdet.smul hadj
  have hinv1 : Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
    change Ring.inverse (1 : E →L[ℝ] E) = 1; exact Ring.inverse_one (E →L[ℝ] E)
  have hdet0 : (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det = 1 := by
    simp [ContinuousLinearMap.det]
  have hinv0 : (Ring.inverse (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A)).adjoint v = v := by
    simp [hinv1, ContinuousLinearMap.adjoint_id]
  have hval0 : (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det •
      (Ring.inverse (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A)).adjoint v = v := by
    rw [hdet0, hinv0, one_smul]
  have hsq := hvec.norm_sq
  have hnorm0_sq : ‖(ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det •
      (Ring.inverse (ContinuousLinearMap.id ℝ E + (0 : ℝ) • A)).adjoint v‖ ^ 2 = 1 := by
    rw [hval0, hv, one_pow]
  have hsqrt := (Real.hasDerivAt_sqrt (by rw [hnorm0_sq]; exact one_ne_zero)).comp 0 hsq
  have hfn_eq : (Real.sqrt ∘ fun t : ℝ ↦ ‖(ContinuousLinearMap.id ℝ E + t • A).det •
      (Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)).adjoint v‖ ^ 2) =
      fun t : ℝ ↦ ‖(ContinuousLinearMap.id ℝ E + t • A).det •
        (Ring.inverse (ContinuousLinearMap.id ℝ E + t • A)).adjoint v‖ := by
    funext t; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfn_eq] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [hnorm0_sq, Real.sqrt_one, hval0, hdet0, hinv0, one_smul, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
    inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm v (A v)]
  ring

/-- Stationarity of `perimeterVarifold Ω s` against smooth compactly supported fields `X`. -/
private lemma varifoldFirstVariation_perimeterVarifold_eq_zero_of_contDiff_infty {Ω : Opens E}
    {s : Set E} (hs : IsPerimeterMinimizerOn Ω s) {X : E → E} (hX : ContDiff ℝ ∞ X)
    (hcX : HasCompactSupport X) (hXΩ : tsupport X ⊆ Ω) :
    varifoldFirstVariation (perimeterVarifold Ω s) X = 0 := by
  have hX1 : ContDiff ℝ 1 X := hX.of_le (by simp)
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by simp)
  let K : Set E := tsupport X
  have hK : IsCompact K := hcX.isCompact
  obtain ⟨M₀, hM₀⟩ :=
    hK.exists_bound_of_continuousOn (hX1.continuous_fderiv one_ne_zero).continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hM1 : M + 1 ≠ 0 := by linarith
  have hDX_le : ∀ x, ‖fderiv ℝ X x‖ ≤ M := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hM₀ x hx).trans (le_max_left _ _)
    · have h0 : X =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      simp [h0.fderiv_eq, hM]
  let ε : ℝ := (4 * (M + 1))⁻¹
  have hε : 0 < ε := by positivity
  -- Define the smooth cofactor family `T(t, x) = det(I + t DX x) • ((I + t DX x)⁻¹)†`.
  let T : ℝ × E → (E →L[ℝ] E) := fun p ↦
    (ContinuousLinearMap.id ℝ E + p.1 • fderiv ℝ X p.2).det •
      (Ring.inverse (ContinuousLinearMap.id ℝ E + p.1 • fderiv ℝ X p.2)).adjoint
  have hdet_ne_p : ∀ p ∈ closedBall (0 : ℝ) ε ×ˢ K,
      (ContinuousLinearMap.id ℝ E + p.1 • fderiv ℝ X p.2).det ≠ 0 := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have htM : |t| * M ≤ 1 / 2 := by
      have ht_le : |t| ≤ ε := by simpa [mem_closedBall, dist_zero_right] using ht
      calc |t| * M ≤ ε * (M + 1) := by nlinarith [hM, hε]
        _ = 1 / 4 := by simp only [ε]; field_simp [hM1]
        _ ≤ 1 / 2 := by norm_num
    obtain ⟨_, _, _, _, hdet, _⟩ := exists_diffeo_id_add_smul hX2 hDX_le htM
    have hfd : fderiv ℝ (fun y ↦ y + t • X y) x =
        ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x :=
      ((hasFDerivAt_id x).add ((hX1.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
    exact (hfd ▸ hdet x).ne'
  have hT_cd : ∀ p ∈ closedBall (0 : ℝ) ε ×ˢ K, ContDiffAt ℝ 1 T p := by
    rintro ⟨t, x⟩ hp
    let Amap : ℝ × E → (E →L[ℝ] E) := fun q ↦
      ContinuousLinearMap.id ℝ E + q.1 • fderiv ℝ X q.2
    have hA_cd : ContDiff ℝ 1 Amap :=
      contDiff_const.add (contDiff_fst.smul ((hX2.fderiv_right (by norm_num)).comp contDiff_snd))
    have hdet_cd : ContDiffAt ℝ 1 (fun q ↦ (Amap q).det) (t, x) :=
      (ContinuousLinearMap.contDiff_det.comp hA_cd).contDiffAt
    obtain ⟨u, hu⟩ := isUnit_of_det_ne_zero (hdet_ne_p (t, x) hp)
    have hinv1 : ContDiffAt ℝ 1 Ring.inverse (Amap (t, x)) := by
      change ContDiffAt ℝ 1 Ring.inverse
        (ContinuousLinearMap.id ℝ E + (t, x).1 • fderiv ℝ X (t, x).2)
      rw [← hu]; exact contDiffAt_ringInverse ℝ u
    have hinv_cd : ContDiffAt ℝ 1 (fun q ↦ Ring.inverse (Amap q)) (t, x) :=
      hinv1.comp (t, x) hA_cd.contDiffAt
    have hadj_cd : ContDiffAt ℝ 1 (fun q ↦ (Ring.inverse (Amap q)).adjoint) (t, x) := by
      change ContDiffAt ℝ 1 (adjointCLM ∘ fun q ↦ Ring.inverse (Amap q)) (t, x)
      exact adjointCLM.contDiff.contDiffAt.comp (t, x) hinv_cd
    exact hdet_cd.smul hadj_cd
  -- Uniform Lipschitz bound `‖T(t, x) - T(0, x)‖ ≤ C |t|` for `|t| ≤ ε`, `x ∈ K`.
  have hT_open : ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (-ε) ε, ∀ x ∈ K, ‖T (t, x) - T (0, x)‖ ≤ C * |t| := by
    -- Bound the `t`-derivative on the compact product `[-ε, ε] × K`.
    have hcont_dt : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ T p (1, 0))
        (closedBall (0 : ℝ) ε ×ˢ K) := by
      have hopen : ∃ U : Set (ℝ × E), IsOpen U ∧ closedBall (0 : ℝ) ε ×ˢ K ⊆ U ∧
          ContDiffOn ℝ 1 T U := by
        choose r hr_pos hr_cd using fun p : (closedBall (0 : ℝ) ε ×ˢ K) ↦
          Metric.eventually_nhds_iff.mp ((hT_cd p.val p.property).eventually (by simp))
        refine ⟨⋃ p : (closedBall (0 : ℝ) ε ×ˢ K), ball p.val (r p),
          isOpen_iUnion fun _ ↦ isOpen_ball,
          fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr_pos ⟨p, hp⟩)⟩, ?_⟩
        intro q hq
        obtain ⟨p, hpq⟩ := mem_iUnion.mp hq
        exact (hr_cd p hpq).contDiffWithinAt
      obtain ⟨U, hU_open, hsub_U, hTU⟩ := hopen
      have hfd_cont : ContinuousOn (fderiv ℝ T) U :=
        hTU.continuousOn_fderiv_of_isOpen hU_open le_rfl
      exact (hfd_cont.mono hsub_U).clm_apply continuousOn_const
    obtain ⟨C₀, hC₀⟩ :=
      ((isCompact_closedBall (0 : ℝ) ε).prod hK).exists_bound_of_continuousOn hcont_dt
    refine ⟨max C₀ 0, le_max_right _ _, fun t ht x hx ↦ ?_⟩
    have hdiff_s : ∀ s ∈ Icc (-ε) ε,
        HasDerivAt (fun r : ℝ ↦ T (r, x)) (fderiv ℝ T (s, x) (1, 0)) s := fun s hs_I ↦ by
      have hs_cb : (s, x) ∈ closedBall (0 : ℝ) ε ×ˢ K :=
        ⟨by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact abs_le.mpr hs_I, hx⟩
      have h1 := ((hT_cd (s, x) hs_cb).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact h1.comp_hasDerivAt s h2
    have hbound_s : ∀ s ∈ Icc (-ε) ε,
        ‖fderiv ℝ T (s, x) (1, 0)‖ ≤ max C₀ 0 := fun s hs_I ↦ by
      have hs_cb : (s, x) ∈ closedBall (0 : ℝ) ε ×ˢ K :=
        ⟨by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact abs_le.mpr hs_I, hx⟩
      exact (hC₀ (s, x) hs_cb).trans (le_max_left _ _)
    have h0_mem : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
    have hlip := (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs_I ↦ (hdiff_s s hs_I).hasDerivWithinAt) hbound_s h0_mem ht
    simpa [Real.norm_eq_abs] using hlip
  obtain ⟨C, _hC_nonneg, hT_lip⟩ := hT_open
  -- Let `R_K = ∂*(s; Ω) ∩ K` and `F(t) = ∫_{R_K} (‖T(t, x) ν_s x‖ - 1)`.
  let R_K : Set E := reducedBoundary volume Ω s ∩ K
  have hRK_meas : MeasurableSet R_K :=
    measurableSet_reducedBoundary_measurability.inter hK.isClosed.measurableSet
  have hRK_fin : μHE[finrank ℝ E - 1] R_K < (∞ : ℝ≥0∞) :=
    euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s hK hXΩ
  let q : ℝ → E → ℝ := fun t x ↦ (‖T (t, x) (outerNormalBorel volume Ω s x)‖ - 1) / t
  have hF_nonneg (t : ℝ) (ht : |t| ≤ ε) :
      0 ≤ ∫ x in R_K,
        (‖T (t, x) (outerNormalBorel volume Ω s x)‖ - 1) ∂μHE[finrank ℝ E - 1] := by
    have htM : |t| * M ≤ 1 / 2 := by
      calc |t| * M ≤ ε * (M + 1) := by nlinarith [hM, hε]
        _ = 1 / 4 := by simp only [ε]; field_simp [hM1]
        _ ≤ 1 / 2 := by norm_num
    obtain ⟨Ψ, hleft, hright, hΨ_cont, hdet, _⟩ := exists_diffeo_id_add_smul hX2 hDX_le htM
    have hΦ_cd : ContDiff ℝ 2 (fun x ↦ x + t • X x) :=
      contDiff_id.add (contDiff_const.smul hX2)
    have hΦ_id : ∀ x ∉ K, x + t • X x = x := fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]
    have h0 := hs.zero_le_integral_cofactor_sub_one hleft hright hΦ_cd hΨ_cont hdet hK hXΩ hΦ_id
    refine h0.trans_eq (setIntegral_congr_fun hRK_meas fun x hx ↦ ?_)
    have hfd : fderiv ℝ (fun y ↦ y + t • X y) x =
        ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x :=
      ((hasFDerivAt_id x).add ((hX1.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
    simp only [T, hfd, outerNormalBorel_of_mem hx.1, smul_apply]
  have hlim : Tendsto (fun t : ℝ ↦ ∫ x in R_K, q t x ∂μHE[finrank ℝ E - 1]) (𝓝[≠] 0)
      (𝓝 (∫ x in R_K, tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x
        ∂μHE[finrank ℝ E - 1])) := by
    have hmeas_q : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        AEStronglyMeasurable (q t) (μHE[finrank ℝ E - 1].restrict R_K) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)] with t ht
      have ht_cb : t ∈ closedBall (0 : ℝ) ε := by
        rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have hT_cont_x : ContinuousOn (fun x : E ↦ T (t, x)) K := fun x hx ↦
        ((hT_cd (t, x) ⟨ht_cb, hx⟩).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      have hmeas_T : AEStronglyMeasurable (fun x : E ↦ T (t, x))
          (μHE[finrank ℝ E - 1].restrict R_K) :=
        (hT_cont_x.mono inter_subset_right).aestronglyMeasurable hRK_meas
      have hmeas_app : AEStronglyMeasurable
          (fun x : E ↦ T (t, x) (outerNormalBorel volume Ω s x))
          (μHE[finrank ℝ E - 1].restrict R_K) :=
        (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hmeas_T.prodMk measurable_outerNormalBorel.aestronglyMeasurable)
      exact (continuous_id.div_const t).comp_aestronglyMeasurable
        (hmeas_app.norm.sub aestronglyMeasurable_const)
    have hbound_q : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict R_K), ‖q t x‖ ≤ C := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)] with t ht0 ht
      filter_upwards [ae_restrict_mem hRK_meas] with x hx
      have hν1 : ‖outerNormalBorel volume Ω s x‖ = 1 := by
        rw [outerNormalBorel_of_mem hx.1]; exact norm_outerNormal hx.1
      have hT0 : T (0, x) (outerNormalBorel volume Ω s x) = outerNormalBorel volume Ω s x := by
        have hinv1 :
            Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
          change Ring.inverse (1 : E →L[ℝ] E) = 1; exact Ring.inverse_one (E →L[ℝ] E)
        simp [T, ContinuousLinearMap.det, hinv1, ContinuousLinearMap.adjoint_id]
      have hnum : |‖T (t, x) (outerNormalBorel volume Ω s x)‖ - 1| ≤ C * |t| := by
        calc |‖T (t, x) (outerNormalBorel volume Ω s x)‖ - 1|
            = |‖T (t, x) (outerNormalBorel volume Ω s x)‖ -
                ‖T (0, x) (outerNormalBorel volume Ω s x)‖| := by rw [hT0, hν1]
          _ ≤ ‖(T (t, x) - T (0, x)) (outerNormalBorel volume Ω s x)‖ := by
              simpa [sub_apply] using
                abs_norm_sub_norm_le (T (t, x) (outerNormalBorel volume Ω s x))
                  (T (0, x) (outerNormalBorel volume Ω s x))
          _ ≤ ‖T (t, x) - T (0, x)‖ * ‖outerNormalBorel volume Ω s x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * |t| := by
              rw [hν1, mul_one]; exact hT_lip t ⟨ht.1.le, ht.2.le⟩ x hx.2
      rw [Real.norm_eq_abs, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr ht0)).mpr hnum
    have hpt_q : ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict R_K),
        Tendsto (fun t ↦ q t x) (𝓝[≠] 0)
          (𝓝 (tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x)) := by
      filter_upwards [ae_restrict_mem hRK_meas] with x hx
      have hν1 : ‖outerNormalBorel volume Ω s x‖ = 1 := by
        rw [outerNormalBorel_of_mem hx.1]; exact norm_outerNormal hx.1
      have hd := hasDerivAt_norm_cofactor_one_add_smul (fderiv ℝ X x) hν1
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hslope :
          slope (fun t ↦ ‖(ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x).det •
            (Ring.inverse (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x)).adjoint
              (outerNormalBorel volume Ω s x)‖) 0 = fun t ↦ q t x := by
        funext t
        have hinv1 :
            Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E := by
          change Ring.inverse (1 : E →L[ℝ] E) = 1; exact Ring.inverse_one (E →L[ℝ] E)
        simp [slope_def_field, q, T, ContinuousLinearMap.det, hinv1,
          ContinuousLinearMap.adjoint_id, hν1]
      rw [hslope, ← tangentialDivergence_tangentProj] at hd
      exact hd
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) hmeas_q hbound_q
      (integrableOn_const hRK_fin.ne) hpt_q
  have hval_nonneg : 0 ≤ ∫ x in R_K,
      tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x
        ∂μHE[finrank ℝ E - 1] := by
    have hlim_pos := hlim.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht ↦ ne_of_gt ht)
    refine ge_of_tendsto hlim_pos ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have hdiv : ∫ x in R_K, q t x ∂μHE[finrank ℝ E - 1] =
        (∫ x in R_K, (‖T (t, x) (outerNormalBorel volume Ω s x)‖ - 1)
          ∂μHE[finrank ℝ E - 1]) / t :=
      integral_div t _
    rw [hdiv]
    exact div_nonneg (hF_nonneg t (by rw [abs_of_pos ht.1]; exact ht.2.le)) ht.1.le
  have hval_nonpos : ∫ x in R_K,
      tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x
        ∂μHE[finrank ℝ E - 1] ≤ 0 := by
    have hlim_neg := hlim.mono_left (nhdsWithin_mono (0 : ℝ) (s := Iio 0) fun _ ht ↦ ne_of_lt ht)
    refine le_of_tendsto hlim_neg ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)] with t ht
    have hdiv : ∫ x in R_K, q t x ∂μHE[finrank ℝ E - 1] =
        (∫ x in R_K, (‖T (t, x) (outerNormalBorel volume Ω s x)‖ - 1)
          ∂μHE[finrank ℝ E - 1]) / t :=
      integral_div t _
    rw [hdiv]
    exact div_nonpos_of_nonneg_of_nonpos
      (hF_nonneg t (by rw [abs_of_neg ht.2]; linarith [ht.1])) ht.2.le
  have hRK_eq_0 : ∫ x in R_K,
      tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x
        ∂μHE[finrank ℝ E - 1] = 0 := le_antisymm hval_nonpos hval_nonneg
  rw [varifoldFirstVariation_perimeterVarifold hX1]
  have hcongr : ∫ x in reducedBoundary volume Ω s,
      tangentialDivergence (tangentProj (outerNormal volume Ω s x)) X x
        ∂μHE[finrank ℝ E - 1] =
      ∫ x in R_K,
        tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x
          ∂μHE[finrank ℝ E - 1] := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μHE[finrank ℝ E - 1])
      measurableSet_reducedBoundary_measurability inter_subset_left fun x hx ↦ by
        have hxK : x ∉ K := fun h ↦ hx.2 ⟨hx.1, h⟩
        have h0 : X =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
        simp [tangentialDivergence_def, h0.fderiv_eq]]
    exact setIntegral_congr_fun hRK_meas fun x hx ↦ by simp [outerNormalBorel_of_mem hx.1]
  rw [hcongr, hRK_eq_0]

/-- **Every perimeter minimizer yields a stationary `(finrank ℝ E - 1)`-varifold on `Ω`.** -/
theorem IsPerimeterMinimizerOn.isStationaryVarifoldOn_perimeterVarifold (hdim : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : IsPerimeterMinimizerOn Ω s) :
    IsStationaryVarifoldOn (finrank ℝ E - 1) (Ω : Set E) (perimeterVarifold Ω s) := by
  refine ⟨isVarifoldOn_perimeterVarifold hdim Ω s, fun X hX ↦ ?_⟩
  obtain ⟨g, K, hK, hKΩ, hg, hunif⟩ :=
    hX.1.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hX.2.1 Ω.isOpen hX.2.2
  have h0 (k : ℕ) : varifoldFirstVariation (perimeterVarifold Ω s) (g k) = 0 :=
    varifoldFirstVariation_perimeterVarifold_eq_zero_of_contDiff_infty hs (hg k).1
      (HasCompactSupport.of_support_subset_isCompact hK (subset_closure.trans (hg k).2))
      ((hg k).2.trans hKΩ)
  -- Pass from smooth approximants `g k` to `X` using uniform `C¹` convergence on `K`.
  have htr : Continuous (fun A : E →L[ℝ] E ↦ LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have htr_norm : ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ A : E →L[ℝ] E, |LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)| ≤ C_tr * ‖A‖ := by
    let L : (E →L[ℝ] E) →L[ℝ] ℝ :=
      { (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ) with cont := htr }
    exact ⟨‖L‖, norm_nonneg L, fun A ↦ by
      change |L A| ≤ ‖L‖ * ‖A‖
      simpa [Real.norm_eq_abs] using L.le_opNorm A⟩
  obtain ⟨C_tr, hCtr, htr_le⟩ := htr_norm
  have hunif1 : TendstoUniformly (fun k ↦ fderiv ℝ (g k)) (fderiv ℝ X) atTop := by
    have h1 := hunif 1 le_rfl
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with k hk x
    have heq := (continuousMultilinearCurryFin1 ℝ E E).symm.isometry.dist_eq (fderiv ℝ X x)
      (fderiv ℝ (g k) x)
    have h_it : ∀ F : E → E, iteratedFDeriv ℝ 1 F x =
        (continuousMultilinearCurryFin1 ℝ E E).symm (fderiv ℝ F x) := fun F ↦ by
      ext m; simp [iteratedFDeriv_one_apply]
    rw [← heq, ← h_it X, ← h_it (g k)]
    exact hk x
  let L : Set E := K ∪ tsupport X
  have hL : IsCompact L := hK.union hX.2.1.isCompact
  have hLΩ : L ⊆ Ω := union_subset hKΩ hX.2.2
  let R_L : Set E := reducedBoundary volume Ω s ∩ L
  have hRL_meas : MeasurableSet R_L :=
    measurableSet_reducedBoundary_measurability.inter hL.isClosed.measurableSet
  have hRL_fin : μHE[finrank ℝ E - 1] R_L < (∞ : ℝ≥0∞) :=
    euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s hL hLΩ
  have hdiff_tendsto :
      Tendsto (fun k ↦ varifoldFirstVariation (perimeterVarifold Ω s) (g k)) atTop
        (𝓝 (varifoldFirstVariation (perimeterVarifold Ω s) X)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let μR := (μHE[finrank ℝ E - 1] R_L).toReal
    have hμR : 0 ≤ μR := ENNReal.toReal_nonneg
    let δ : ℝ := ε / ((C_tr + 1) * (μR + 1))
    have hδ : 0 < δ := by positivity
    rw [Metric.tendstoUniformly_iff] at hunif1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif1 δ hδ)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hgk1 : ContDiff ℝ 1 (g k) := (hg k).1.of_le (by simp)
    rw [varifoldFirstVariation_perimeterVarifold hgk1,
      varifoldFirstVariation_perimeterVarifold hX.1]
    have hred (Y : E → E) (hY_supp : tsupport Y ⊆ L) :
        ∫ x in reducedBoundary volume Ω s,
          tangentialDivergence (tangentProj (outerNormal volume Ω s x)) Y x
            ∂μHE[finrank ℝ E - 1] =
        ∫ x in R_L, tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) Y x
          ∂μHE[finrank ℝ E - 1] := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μHE[finrank ℝ E - 1])
        measurableSet_reducedBoundary_measurability inter_subset_left fun x hx ↦ by
          have hxL : x ∉ L := fun h ↦ hx.2 ⟨hx.1, h⟩
          have h0 : Y =ᶠ[𝓝 x] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxL (hY_supp h)
          simp [tangentialDivergence_def, h0.fderiv_eq]]
      exact setIntegral_congr_fun hRL_meas fun x hx ↦ by simp [outerNormalBorel_of_mem hx.1]
    rw [hred (g k) ((hg k).2.trans subset_union_left), hred X subset_union_right,
      Real.dist_eq]
    have hmap_meas : Measurable (fun x : E ↦ (x, tangentProj (outerNormalBorel volume Ω s x))) :=
      measurable_id.prodMk (continuous_tangentProj.measurable.comp measurable_outerNormalBorel)
    have hint_k : IntegrableOn
        (fun x ↦ tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) (g k) x)
        R_L μHE[finrank ℝ E - 1] := by
      have hvar := isVarifoldOn_perimeterVarifold hdim Ω s
      have hgk_c1 : IsC1CompactlySupportedOn (Ω : Set E) (g k) :=
        ⟨hgk1, HasCompactSupport.of_support_subset_isCompact hK (subset_closure.trans (hg k).2),
          (hg k).2.trans hKΩ⟩
      have hi := hvar.integrable_tangentialDivergence hgk_c1
      rw [perimeterVarifold_def, integrable_map_measure
        (continuous_tangentialDivergence hgk1).aestronglyMeasurable hmap_meas.aemeasurable] at hi
      exact IntegrableOn.mono_set hi inter_subset_left
    have hint_X : IntegrableOn
        (fun x ↦ tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x)
        R_L μHE[finrank ℝ E - 1] := by
      have hvar := isVarifoldOn_perimeterVarifold hdim Ω s
      have hi := hvar.integrable_tangentialDivergence hX
      rw [perimeterVarifold_def, integrable_map_measure
        (continuous_tangentialDivergence hX.1).aestronglyMeasurable hmap_meas.aemeasurable] at hi
      exact IntegrableOn.mono_set hi inter_subset_left
    rw [← integral_sub hint_k hint_X]
    calc |∫ x in R_L,
            (tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) (g k) x -
              tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x)
            ∂μHE[finrank ℝ E - 1]|
        ≤ ∫ x in R_L,
            ‖tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) (g k) x -
              tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x‖
            ∂μHE[finrank ℝ E - 1] := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in R_L, ((C_tr + 1) * δ) ∂μHE[finrank ℝ E - 1] := by
          refine setIntegral_mono_on (hint_k.sub hint_X).norm (integrableOn_const hRL_fin.ne)
            hRL_meas fun x hx ↦ ?_
          have hν1 : ‖outerNormalBorel volume Ω s x‖ = 1 := by
            rw [outerNormalBorel_of_mem hx.1]; exact norm_outerNormal hx.1
          have hP1 : ‖tangentProj (outerNormalBorel volume Ω s x)‖ ≤ 1 :=
            norm_le_one_of_mem_projectionGrassmannian
              (tangentProj_mem_projectionGrassmannian hν1 hdim)
          have hsub : tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) (g k) x -
              tangentialDivergence (tangentProj (outerNormalBorel volume Ω s x)) X x =
              LinearMap.trace ℝ E ((tangentProj (outerNormalBorel volume Ω s x)).comp
                (fderiv ℝ (g k) x - fderiv ℝ X x)).toLinearMap := by
            simp only [tangentialDivergence_def, ContinuousLinearMap.comp_sub,
              ContinuousLinearMap.toLinearMap_sub, map_sub]
          rw [Real.norm_eq_abs, hsub]
          calc |LinearMap.trace ℝ E ((tangentProj (outerNormalBorel volume Ω s x)).comp
                  (fderiv ℝ (g k) x - fderiv ℝ X x)).toLinearMap|
              ≤ C_tr * ‖(tangentProj (outerNormalBorel volume Ω s x)).comp
                  (fderiv ℝ (g k) x - fderiv ℝ X x)‖ := htr_le _
            _ ≤ C_tr * (‖tangentProj (outerNormalBorel volume Ω s x)‖ *
                  ‖fderiv ℝ (g k) x - fderiv ℝ X x‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hCtr
            _ ≤ C_tr * (1 * δ) := by
                have hdk : ‖fderiv ℝ (g k) x - fderiv ℝ X x‖ ≤ δ := by
                  rw [← dist_eq_norm, dist_comm]; exact (hN k hk x).le
                gcongr
            _ ≤ (C_tr + 1) * δ := by nlinarith [hδ]
      _ = ((C_tr + 1) * δ) * μR := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ < ε := by
          have hlt : μR / (μR + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          calc ((C_tr + 1) * δ) * μR = ε * (μR / (μR + 1)) := by
                simp only [δ]
                field_simp [(by linarith : C_tr + 1 ≠ 0), (by linarith : μR + 1 ≠ 0)]
            _ < ε * 1 := mul_lt_mul_of_pos_left hlt hε
            _ = ε := mul_one ε
  exact tendsto_nhds_unique hdiff_tendsto (by simp [h0])

/-- Exact identification of `varifoldVolumeRatio` for `perimeterVarifold Ω s` with the ball
perimeter ratio `P(s; ball x₀ r) / (ω_{m-1} r^{m-1})`. -/
theorem varifoldVolumeRatio_perimeterVarifold (hdim : 1 ≤ finrank ℝ E) {Ω : Opens E}
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {x₀ : E} {r : ℝ}
    (hBΩ : ball x₀ r ⊆ Ω) :
    varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold Ω s) x₀ r =
      perimeter volume ⟨ball x₀ r, isOpen_ball⟩ s /
        (volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) *
          ENNReal.ofReal (r ^ (finrank ℝ E - 1))) := by
  rw [varifoldVolumeRatio_def]
  exact congrArg (· / _)
    (varifoldWeight_perimeterVarifold_open hdim hs (U := ⟨ball x₀ r, isOpen_ball⟩) hBΩ)

/-- **Monotonicity formula for perimeter minimizers**:
`r ↦ P(s; ball x₀ r) / (ω_{m-1} r^{m-1})` is monotone nondecreasing on `Ioo 0 R` whenever
`closedBall x₀ R ⊆ Ω`. -/
theorem IsPerimeterMinimizerOn.monotoneOn_varifoldVolumeRatio_perimeterVarifold
    (hdim : 1 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E} (hs : IsPerimeterMinimizerOn Ω s)
    {x₀ : E} {R : ℝ} (hsub : closedBall x₀ R ⊆ Ω) :
    MonotoneOn (varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold Ω s) x₀) (Ioo 0 R) :=
  (hs.isStationaryVarifoldOn_perimeterVarifold hdim).monotoneOn_varifoldVolumeRatio hsub

end PerimeterVarifold

end TauCeti
