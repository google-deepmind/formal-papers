module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanMeanCurvature

import PaperLib.Geometry.Euclidean.HypersurfaceRigidity.EuclideanChartJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Almgren's Mean-Curvature Isoperimetric Principle via the Gauss Map

Proves Almgren's mean-curvature isoperimetric principle (Almgren 1985/1986; Kleiner 1992) entirely
under standard Lean axioms: for `1 ≤ n` and any `C^2` bounded open set `Ω ⊆ ℝ^{n+1}` with outward
unit normal `ν` and unnormalized mean curvature `H ≤ n` on `∂Ω`, one has
`unitBallPerimeter n ≤ euclideanPerimeter n Ω`, with equality if and only if `Ω = Metric.ball c 1`
for some `c ∈ ℝ^{n+1}`.

## Main declarations

* `PaperLib.HypersurfaceRigidity.almgren_isoperimetric_core`:
  Almgren's mean-curvature isoperimetric inequality and unit-ball equality characterization under
  standard Lean axioms.

*:
.

## References

* F. J. Almgren, Jr., *Optimal isoperimetric inequalities*,
  Bull. Amer. Math. Soc. (N.S.) 13 (1985), 123–126.
  DOI: `10.1090/s0273-0979-1985-15393-5`.
* B. Kleiner, *An isoperimetric comparison theorem*,
  Invent. Math. 108 (1992), 37–47.
  DOI: `10.1007/bf02100598`.
-/

public section

namespace PaperLib.HypersurfaceRigidity

open Filter Function _root_.HypersurfaceRigidity MeasureTheory Metric Module Set
open scoped ContDiff ENNReal NNReal Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Area Inequality for Lipschitz Maps and Ambient Shape-Operator Determinant -/

section AreaAndShapeDet

private lemma euclideanHausdorffMeasure_image_le_lintegral_normDet_of_lipschitz {n : ℕ}
    {f : Euc[n] → Euc[n + 1]} {K : ℝ≥0} (hf : LipschitzWith K f)
    {s : Set Euc[n]} (hs : MeasurableSet s) :
    μHE[n] (f '' s) ≤ ∫⁻ y in s, ENNReal.ofReal (fderiv ℝ f y).normDet := by
  let h : Euc[n + 1] → ℝ≥0∞ := fun z ↦ ∑' _y : ↥(s ∩ f ⁻¹' {z}), (1 : ℝ≥0∞)
  have h_aem : AEMeasurable h μHE[n] := by
    have h1 := hf.aemeasurable_tsum_fiber (g := fun _ : Euc[n] ↦ (1 : ℝ≥0∞))
      hs.nullMeasurableSet measurable_const
    simpa [h, finrank_euclideanSpace_fin] using h1
  have hsub : f '' s ⊆ {z : Euc[n + 1] | (1 : ℝ≥0∞) ≤ h z} := by
    rintro z ⟨y, hy, rfl⟩
    change (1 : ℝ≥0∞) ≤ ∑' _x : ↥(s ∩ f ⁻¹' {f y}), (1 : ℝ≥0∞)
    rw [ENNReal.tsum_set_one]
    have hne : (s ∩ f ⁻¹' {f y}).Nonempty := ⟨y, hy, rfl⟩
    exact_mod_cast Set.one_le_encard_iff_nonempty.mpr hne
  calc μHE[n] (f '' s)
      ≤ μHE[n] {z : Euc[n + 1] | (1 : ℝ≥0∞) ≤ h z} := measure_mono hsub
    _ = 1 * μHE[n] {z : Euc[n + 1] | (1 : ℝ≥0∞) ≤ h z} := (one_mul _).symm
    _ ≤ ∫⁻ z, h z ∂μHE[n] := mul_meas_ge_le_lintegral₀ h_aem 1
    _ = ∫⁻ y in s, ENNReal.ofReal (fderiv ℝ f y).normDet := by
        have harea := hf.lintegral_normDet_fderiv_eq_lintegral_encard hs.nullMeasurableSet
        rw [finrank_euclideanSpace_fin] at harea
        rw [harea]
        refine lintegral_congr fun z ↦ ?_
        dsimp [h]
        rw [ENNReal.tsum_set_one]

private lemma hasFDerivAt_normalGraphChart {n : ℕ}
    (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])) {g : Euc[n] → ℝ} {y : Euc[n]}
    (hgd : DifferentiableAt ℝ g y) :
    HasFDerivAt (fun w ↦ e.symm (TauCeti.normalGraphEmbedding g w))
      (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ g y).normalGraphL) y :=
  (affineIsometryEquiv_hasFDerivAt e.symm _).comp y hgd.hasFDerivAt.normalGraphEmbedding

private lemma normDet_fderiv_gaussMap_chart {n : ℕ}
    {Ω : Set Euc[n + 1]} {ν N : Euc[n + 1] → Euc[n + 1]}
    (hν : IsOutwardUnitNormal Ω ν)
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    {e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])} {g : Euc[n] → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ 2 g)
    (hmem_fr : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)
    (hnorm_f : ∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
      e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y))
    {y : Euc[n]}
    (hy : y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b) :
    let ψ : Euc[n] → Euc[n + 1] := fun w ↦ e.symm (TauCeti.normalGraphEmbedding g w)
    (fderiv ℝ (N ∘ ψ) y).normDet =
      |ambShapeDet N (fderiv ℝ N) (ψ y)| * Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
  intro ψ
  let x := ψ y
  have hx_fr : x ∈ frontier Ω := (hmem_fr _ hy).mpr (by simp)
  have hν1 : ‖ν x‖ = 1 := (hν x hx_fr).1
  have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
  have hψ_fd := hasFDerivAt_normalGraphChart e hgd
  set Gy := e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fderiv ℝ g y).normalGraphL
  have hcomp_fd : HasFDerivAt (N ∘ ψ) ((fderiv ℝ N x).comp Gy) y :=
    (hN_cd.differentiable one_ne_zero x).hasFDerivAt.comp y hψ_fd
  have hGy_orth : ∀ u : Euc[n], Gy u ∈ (ℝ ∙ ν x)ᗮ := fun u ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      ← e.linearIsometryEquiv.inner_map_map]
    have heGy : e.linearIsometryEquiv (Gy u) = WithLp.toLp 2 (fderiv ℝ g y u, u) := by
      dsimp [Gy]
      rw [e.linearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.normalGraphL_apply,
        normalGraphEmbedding_eq]
    have heν : e.linearIsometryEquiv (ν x) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
      hnorm_f y hy
    rw [heGy, heν, real_inner_smul_right, WithLp.prod_inner_apply]
    have hg_grad : fderiv ℝ g y u = inner ℝ (gradient g y) u := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M u)
        (hasGradientAt_iff_hasFDerivAt.mp hgd.hasGradientAt).fderiv
    simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
    rw [hg_grad, real_inner_comm (gradient g y) u]
    ring
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
  have hN_grad : ∀ w ∈ univ ∩ frontier Ω, N w = gradient (norm : Euc[n + 1] → ℝ) (ν w) :=
    fun w hw ↦ by
      rw [hN_eq w hw.2, gradient_norm_eq_self_of_norm_eq_one (hν w hw.2).1]
  have hmem_W : ∀ v ∈ K, fderiv ℝ N x v ∈ K :=
    fderiv_cahnHoffman_mem_orth isAnisotropicNorm_norm isUniformlyConvexSq_norm hν hx_fr
      isOpen_univ (mem_univ x) hN_cd.contDiffOn hN_grad
  let Wop : K →ₗ[ℝ] K := (fderiv ℝ N x).toLinearMap.restrict hmem_W
  let Ty : Euc[n] →ₗ[ℝ] K := Gy.toLinearMap.codRestrict K hGy_orth
  have hTy_normDet : Ty.normDet = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    dsimp [Ty]
    rw [LinearMap.normDet_codRestrict]
    dsimp [Gy]
    rw [LinearMap.normDet_comp]
    calc _ = 1 * ((fderiv ℝ g y).normalGraphL.toLinearMap).normDet := by
            congr 1
            exact (e.symm.linearIsometryEquiv.toLinearIsometry.comp
              ((fderiv ℝ g y).normalGraphL.toLinearMap.range.subtypeₗᵢ)).normDet_eq_one
      _ = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
            rw [one_mul]
            exact ContinuousLinearMap.normDet_normalGraphL (fderiv ℝ g y)
  have hfin_K : Module.finrank ℝ K = n := by
    have h := (ℝ ∙ ν x).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (fun h0 : ν x = 0 ↦ by simp [h0] at hν1),
      finrank_euclideanSpace_fin] at h
    dsimp only [K]; omega
  have hfin_eq : Module.finrank ℝ Euc[n] = Module.finrank ℝ K := by
    rw [finrank_euclideanSpace_fin, hfin_K]
  have hfactor : ((fderiv ℝ N x).comp Gy).toLinearMap = K.subtype ∘ₗ (Wop ∘ₗ Ty) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hcomp_fd.fderiv]
  change ((fderiv ℝ N x).comp Gy).toLinearMap.normDet = _
  rw [hfactor, LinearMap.normDet_comp]
  have hsub1 : (K.subtype.domRestrict (Wop ∘ₗ Ty).range).normDet = 1 :=
    (K.subtypeₗᵢ.comp (Wop ∘ₗ Ty).range.subtypeₗᵢ).normDet_eq_one
  rw [hsub1, one_mul, LinearMap.normDet_comp_of_finrank_eq Ty Wop hfin_eq,
    LinearMap.normDet_eq_abs_det, hTy_normDet,
    ambShapeDet_eq_det_restrict (hN_eq x hx_fr) hν1 hmem_W]

private lemma lipschitzWith_gaussMap_chart {n : ℕ}
    {N : Euc[n + 1] → Euc[n + 1]} (hN_cd : ContDiff ℝ 1 N) (hN_supp : HasCompactSupport N)
    (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n]))
    {g : Euc[n] → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun y : Euc[n] ↦ N (e.symm (TauCeti.normalGraphEmbedding g y))) := by
  let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
  have hN_fd_supp : HasCompactSupport (fderiv ℝ N) := hN_supp.fderiv ℝ
  obtain ⟨C_N, hC_N⟩ := hN_fd_supp.exists_bound_of_continuous (hN_cd.continuous_fderiv one_ne_zero)
  have hg_fd_supp : HasCompactSupport (fderiv ℝ g) := hg_supp.fderiv ℝ
  obtain ⟨C_g, hC_g⟩ := hg_fd_supp.exists_bound_of_continuous
    (hg_cd.continuous_fderiv (by norm_num))
  let C_N' : ℝ := max C_N 0
  let C_g' : ℝ := max C_g 0
  let M : ℝ := C_N' * (C_g' + 1)
  have hM_nn : 0 ≤ M := mul_nonneg (le_max_right _ _) (by linarith [le_max_right C_g 0])
  refine ⟨(⟨M, hM_nn⟩ : ℝ≥0), ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun y ↦ ?_) (fun y ↦ ?_)
  · have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
    have hψ_fd : DifferentiableAt ℝ ψ y :=
      ((affineIsometryEquiv_hasFDerivAt e.symm _).comp y
        hgd.hasFDerivAt.normalGraphEmbedding).differentiableAt
    exact (hN_cd.differentiable one_ne_zero (ψ y)).comp y hψ_fd
  · have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
    have hψ_fd := hasFDerivAt_normalGraphChart e hgd
    set Gy := e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ g y).normalGraphL
    have hcomp_fd : HasFDerivAt (fun w ↦ N (ψ w)) ((fderiv ℝ N (ψ y)).comp Gy) y :=
      (hN_cd.differentiable one_ne_zero (ψ y)).hasFDerivAt.comp y hψ_fd
    rw [hcomp_fd.fderiv]
    change ‖(fderiv ℝ N (ψ y)).comp Gy‖ ≤ M
    have hGy_norm : ‖Gy‖ ≤ C_g' + 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [le_max_right C_g 0]) fun u ↦ ?_
      have heGy : ‖Gy u‖ = ‖WithLp.toLp 2 (fderiv ℝ g y u, u)‖ := by
        dsimp [Gy]
        simp only [LinearIsometryEquiv.norm_map, ContinuousLinearMap.normalGraphL_apply,
          normalGraphEmbedding_eq]
      rw [heGy]
      have hsq : ‖WithLp.toLp 2 (fderiv ℝ g y u, u)‖ ^ 2 ≤ ((C_g' + 1) * ‖u‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖fderiv ℝ g y u‖ ^ 2 + ‖u‖ ^ 2 ≤ ((C_g' + 1) * ‖u‖) ^ 2
        have hcg_nn : 0 ≤ C_g' := le_max_right _ _
        have h1 : ‖fderiv ℝ g y u‖ ≤ C_g' * ‖u‖ :=
          (ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right ((hC_g y).trans (le_max_left _ _)) (norm_nonneg u))
        have h1sq : ‖fderiv ℝ g y u‖ ^ 2 ≤ (C_g' * ‖u‖) ^ 2 := by
          have hnn_prod : 0 ≤ C_g' * ‖u‖ := mul_nonneg hcg_nn (norm_nonneg u)
          exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ g y u)]) h1
        nlinarith [sq_nonneg ‖u‖, mul_nonneg hcg_nn (sq_nonneg ‖u‖)]
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by linarith [le_max_right C_g 0]) (norm_nonneg u))).mp hsq
    calc ‖(fderiv ℝ N (ψ y)).comp Gy‖
        ≤ ‖fderiv ℝ N (ψ y)‖ * ‖Gy‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_N' * (C_g' + 1) :=
          mul_le_mul ((hC_N (ψ y)).trans (le_max_left _ _)) hGy_norm (norm_nonneg _)
            (le_max_right _ _)

end AreaAndShapeDet

/-! ### 2. Contact Set Surjectivity and Pointwise Weingarten AM–GM Bound -/

section ContactSet

private lemma sphere_subset_image_contactSet {n : ℕ}
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) :
    let Γ : Set Euc[n + 1] := {x ∈ frontier Ω | ∀ y ∈ closure Ω, inner ℝ (y - x) (ν x) ≤ 0}
    Metric.sphere (0 : Euc[n + 1]) 1 ⊆ ν '' Γ := by
  intro Γ u hu
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
  have hcl_compact : IsCompact (closure Ω) := hΩ.2.1.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := hΩ.2.2.1.mono subset_closure
  obtain ⟨x, hx_cl, hx_max⟩ := hcl_compact.exists_isMaxOn (f := fun y : Euc[n + 1] ↦ inner ℝ y u)
    hcl_ne (continuous_id.inner continuous_const).continuousOn
  have hx_not_Ω : x ∉ Ω := by
    intro hxΩ
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ.1 x hxΩ
    let y : Euc[n + 1] := x + (r / 2) • u
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), hu_norm,
        mul_one]
      exact half_lt_self hr
    have hle : inner ℝ y u ≤ inner ℝ x u := hx_max (subset_closure (hr_sub hy_ball))
    dsimp [y] at hle
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one] at hle
    linarith [half_pos hr]
  have hx_fr : x ∈ frontier Ω := ⟨hx_cl, by rwa [hΩ.1.interior_eq]⟩
  rcases hν x hx_fr with ⟨hν1, U, hU, hxU, φ, hφcd, hφΩ, hφfr, hgφ_ne, hν_eq⟩
  have hgφ_pos : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr hgφ_ne
  have hφ_fd : HasFDerivAt φ (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hφcd.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)).hasGradientAt)
  have hhalf : ∀ w : Euc[n + 1], inner ℝ (ν x) w < 0 → inner ℝ u w ≤ 0 := fun w hw ↦ by
    have hgw : inner ℝ (gradient φ x) w < 0 := by
      rw [hν_eq, real_inner_smul_left] at hw
      by_contra hge; push Not at hge
      exact (not_le_of_gt hw) (mul_nonneg (inv_nonneg.mpr hgφ_pos.le) hge)
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • w) w 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x).congr_deriv (one_smul ℝ w)
    have hd_φ : HasDerivAt (fun r : ℝ ↦ φ (x + r • w)) (inner ℝ (gradient φ x) w) 0 := by
      have hfd0 : HasFDerivAt φ
          (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient φ x)) (x + (0 : ℝ) • w) := by
        simpa using hφ_fd
      exact (hfd0.comp_hasDerivAt 0 hlin).congr_deriv InnerProductSpace.toDual_apply_apply
    have ht_φ := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd_φ.hasDerivWithinAt
    have hφx0 : φ (x + (0 : ℝ) • w) = 0 := by simp [(hφfr x hxU).mp hx_fr]
    have hcont_lin : ContinuousAt (fun r : ℝ ↦ x + r • w) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hU_nhds : (fun r : ℝ ↦ x + r • w) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont_lin.preimage_mem_nhds (by simpa using hU.mem_nhds hxU)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        slope (fun r' ↦ φ (x + r' • w)) 0 r < 0 ∧ 0 < r ∧ x + r • w ∈ U := by
      filter_upwards [ht_φ.eventually (gt_mem_nhds hgw), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hU_nhds] with r hr1 hr2 hr3
      exact ⟨hr1, hr2, hr3⟩
    obtain ⟨r, hr_sl, hr_pos, hr_U⟩ := hev.exists
    rw [slope_def_field, hφx0, sub_zero, sub_zero, div_lt_iff₀ hr_pos, zero_mul] at hr_sl
    have hr_Ω : x + r • w ∈ Ω := (hφΩ (x + r • w) hr_U).mpr hr_sl
    have hmax_r : inner ℝ (x + r • w) u ≤ inner ℝ x u := hx_max (subset_closure hr_Ω)
    rw [inner_add_left, real_inner_smul_left] at hmax_r
    have hrmul : r * inner ℝ w u ≤ 0 := by linarith
    have hwu : inner ℝ w u ≤ 0 := nonpos_of_mul_nonpos_right hrmul hr_pos
    rwa [real_inner_comm]
  have hu_eq : u = ν x := unitNormal_eq_of_halfspace_le hν1 hu_norm hhalf
  refine ⟨x, ⟨hx_fr, fun y hy ↦ ?_⟩, hu_eq.symm⟩
  rw [← hu_eq, inner_sub_left]
  have hxy : inner ℝ y u ≤ inner ℝ x u := hx_max hy
  linarith

private lemma weingarten_det_bound_on_contactSet {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hH : HasMeanCurvature Ω ν H) (hH_le : ∀ z ∈ frontier Ω, H z ≤ (n : ℝ))
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ z ∈ frontier Ω, N z = ν z)
    {x : Euc[n + 1]} (hx_fr : x ∈ frontier Ω)
    (hx_supp : ∀ y ∈ closure Ω, inner ℝ (y - x) (ν x) ≤ 0) :
    0 ≤ ambShapeDet N (fderiv ℝ N) x ∧ ambShapeDet N (fderiv ℝ N) x ≤ 1 ∧
      (ambShapeDet N (fderiv ℝ N) x = 1 →
        ∀ v ∈ (ℝ ∙ ν x)ᗮ, fderiv ℝ N x v = v) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hν1 : ‖ν x‖ = 1 := (hH.1 x hx_fr).1
  have hN_grad : ∀ w ∈ univ ∩ frontier Ω, N w = gradient (norm : Euc[n + 1] → ℝ) (ν w) :=
    fun w hw ↦ by
      rw [hN_eq w hw.2, gradient_norm_eq_self_of_norm_eq_one (hH.1 w hw.2).1]
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
  have hmem_W : ∀ v ∈ K, fderiv ℝ N x v ∈ K :=
    fderiv_cahnHoffman_mem_orth isAnisotropicNorm_norm isUniformlyConvexSq_norm hH.1 hx_fr
      isOpen_univ (mem_univ x) hN_cd.contDiffOn hN_grad
  let Wop : K →ₗ[ℝ] K := (fderiv ℝ N x).toLinearMap.restrict hmem_W
  rw [ambShapeDet_eq_det_restrict (hN_eq x hx_fr) hν1 hmem_W]
  -- Take an adapted `C^2` graph chart at `x`.
  obtain ⟨e, g, a, b, hex, heν, ha, hb, hg_cd, -, hg0, hdg0, -, hmem_fr, -, hnorm_f⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hH.1 hx_fr
  have he0 : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
  let U_cyl : Set Euc[n] := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
  have hU_cyl_open : IsOpen U_cyl :=
    (TauCeti.isOpen_normalCylinder a b).preimage (continuous_normalGraphEmbedding hg_cd.continuous)
  have hng0 : TauCeti.normalGraphEmbedding g (0 : Euc[n]) = 0 := by
    rw [normalGraphEmbedding_eq, hg0]; rfl
  have h0_in_U : (0 : Euc[n]) ∈ U_cyl := by
    change TauCeti.normalGraphEmbedding g 0 ∈ TauCeti.normalCylinder a b
    rw [hng0]; exact TauCeti.zero_mem_normalCylinder ha hb
  have hψ0 : ψ 0 = x := by dsimp [ψ]; rw [hng0, he0]
  have heν_val : e.linearIsometryEquiv (ν x) = WithLp.toLp 2 ((-1 : ℝ), (0 : Euc[n])) := by
    have hneg : e.linearIsometryEquiv (-ν x) = WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n])) := heν
    rw [map_neg] at hneg
    exact WithLp.ofLp_injective 2 (by simpa using congrArg WithLp.ofLp (congrArg Neg.neg hneg))
  -- Support inequality implies `0 ≤ g y` on `U_cyl`.
  have hg_nonneg : ∀ y ∈ U_cyl, 0 ≤ g y := fun y hy ↦ by
    have hfr : ψ y ∈ frontier Ω := (hmem_fr _ hy).mpr (by simp)
    have hle := hx_supp (ψ y) (frontier_subset_closure hfr)
    rw [← e.linearIsometryEquiv.inner_map_map] at hle
    have h1 : e.linearIsometryEquiv (ψ y - x) = WithLp.toLp 2 (g y, y) := by
      have hsub := e.map_vsub (ψ y) x
      rw [vsub_eq_sub, vsub_eq_sub, hex, sub_zero] at hsub
      have heψ : e (ψ y) = WithLp.toLp 2 (g y, y) := by
        dsimp [ψ]; rw [e.apply_symm_apply, normalGraphEmbedding_eq]
      rw [heψ] at hsub
      exact hsub
    rw [h1, heν_val, WithLp.prod_inner_apply] at hle
    simp only [RCLike.inner_apply, conj_trivial, inner_zero_right, add_zero] at hle
    linarith
  -- Orthogonal isometry `ι₀ : Euc[n] ≃ₗᵢ[ℝ] K` given by `u ↦ e.symm.linear (0, u)`.
  have hι_mem : ∀ u : Euc[n], e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), u)) ∈ K :=
    fun u ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
        ← e.linearIsometryEquiv.inner_map_map]
      have hsymm : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
      rw [hsymm, e.linearIsometryEquiv.apply_symm_apply, heν_val, WithLp.prod_inner_apply]
      simp
  let ι₀_lin : Euc[n] →ₗᵢ[ℝ] K :=
    { toLinearMap := (e.symm.linearIsometryEquiv.toLinearMap.comp
        ((WithLp.linearEquiv 2 ℝ (ℝ × Euc[n])).symm.toLinearMap.comp
          (LinearMap.inr ℝ ℝ Euc[n]))).codRestrict K hι_mem
      norm_map' := fun u ↦ by
        change ‖e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), u))‖ = ‖u‖
        rw [LinearIsometryEquiv.norm_map]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp }
  have hfin_K : Module.finrank ℝ K = n := by
    have h := (ℝ ∙ ν x).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (fun h0 : ν x = 0 ↦ by simp [h0] at hν1),
      finrank_euclideanSpace_fin] at h
    dsimp only [K]; omega
  have hι₀_bij : Function.Bijective ι₀_lin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_euclideanSpace_fin, hfin_K])).mp ι₀_lin.injective |>
      fun hsurj ↦ ⟨ι₀_lin.injective, hsurj⟩
  let ι₀ : Euc[n] ≃ₗᵢ[ℝ] K :=
    { LinearEquiv.ofBijective ι₀_lin.toLinearMap hι₀_bij with norm_map' := ι₀_lin.norm_map }
  -- Relate `Wop` via `ι₀` to `fderiv ℝ (gradient g) 0`.
  have hgrad_cd : ContDiff ℝ 1 (gradient g) :=
    (InnerProductSpace.toDual ℝ Euc[n]).symm.contDiff.comp (hg_cd.fderiv_right (by norm_num))
  have hgrad0 : gradient g 0 = 0 := by
    rw [gradient, hdg0, map_zero]
  have hW_conj : ∀ u : Euc[n], Wop (ι₀ u) = ι₀ (fderiv ℝ (gradient g) 0 u) := by
    let F_lhs : Euc[n] → WithLp 2 (ℝ × Euc[n]) := fun y ↦ e.linearIsometryEquiv (N (ψ y))
    let F_rhs : Euc[n] → WithLp 2 (ℝ × Euc[n]) := fun y ↦
      -(Real.sqrt (1 + ‖gradient g y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((1 : ℝ), -gradient g y)
    have hagree : F_lhs =ᶠ[𝓝 (0 : Euc[n])] F_rhs := by
      filter_upwards [hU_cyl_open.mem_nhds h0_in_U] with y hy
      have hfr : ψ y ∈ frontier Ω := (hmem_fr _ hy).mpr (by simp)
      dsimp [F_lhs, F_rhs]
      rw [hN_eq (ψ y) hfr]
      have hnorm_eq : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by
        rw [gradient, (InnerProductSpace.toDual ℝ Euc[n]).symm.norm_map]
      rw [hnorm_eq]
      exact hnorm_f y hy
    have hψ_fd0 : HasFDerivAt ψ
        (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ g 0).normalGraphL) 0 :=
      (affineIsometryEquiv_hasFDerivAt e.symm _).comp 0
        ((hg_cd.differentiable (by norm_num) 0).hasFDerivAt.normalGraphEmbedding)
    have hL_fd : HasFDerivAt F_lhs
        (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ N x).comp
            (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (fderiv ℝ g 0).normalGraphL))) 0 := by
      have h1 : HasFDerivAt (fun y ↦ N (ψ y))
          ((fderiv ℝ N x).comp
            (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (fderiv ℝ g 0).normalGraphL)) 0 := by
        have hNd : HasFDerivAt N (fderiv ℝ N x) (ψ 0) := by
          rw [hψ0]; exact (hN_cd.differentiable one_ne_zero x).hasFDerivAt
        exact hNd.comp 0 hψ_fd0
      exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        0 h1
    have hsq_fd : HasFDerivAt (fun y : Euc[n] ↦ 1 + ‖gradient g y‖ ^ 2)
        (0 : Euc[n] →L[ℝ] ℝ) 0 := by
      have hd_g : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) 0) 0 :=
        (hgrad_cd.differentiable one_ne_zero 0).hasFDerivAt
      have hd_sq := (hd_g.norm_sq).const_add (1 : ℝ)
      refine hd_sq.congr_fderiv ?_
      ext u; simp [hgrad0]
    have hsc_fd : HasFDerivAt (fun y : Euc[n] ↦ -(Real.sqrt (1 + ‖gradient g y‖ ^ 2))⁻¹)
        (0 : Euc[n] →L[ℝ] ℝ) 0 := by
      have h1_pos : (0 : ℝ) < 1 + ‖gradient g 0‖ ^ 2 := by positivity
      have hsqrt_d : HasFDerivAt (fun y ↦ Real.sqrt (1 + ‖gradient g y‖ ^ 2))
          (0 : Euc[n] →L[ℝ] ℝ) 0 := by
        have h0 := (Real.hasDerivAt_sqrt h1_pos.ne').comp_hasFDerivAt 0 hsq_fd
        exact h0.congr_fderiv (by ext u; simp)
      have hinv_d := ((hasDerivAt_inv (Real.sqrt_pos.mpr h1_pos).ne').comp_hasFDerivAt 0
        hsqrt_d).neg
      exact hinv_d.congr_fderiv (by ext u; simp)
    let V_vec : Euc[n] → WithLp 2 (ℝ × Euc[n]) := fun y ↦ WithLp.toLp 2 ((1 : ℝ), -gradient g y)
    let L_vec : Euc[n] →L[ℝ] WithLp 2 (ℝ × Euc[n]) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × Euc[n])).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((0 : Euc[n] →L[ℝ] ℝ).prod (-(fderiv ℝ (gradient g) 0)))
    have hV_fd : HasFDerivAt V_vec L_vec 0 := by
      have hd_g : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) 0) 0 :=
        (hgrad_cd.differentiable one_ne_zero 0).hasFDerivAt
      have hpair : HasFDerivAt (fun y : Euc[n] ↦ ((1 : ℝ), -gradient g y))
          ((0 : Euc[n] →L[ℝ] ℝ).prod (-(fderiv ℝ (gradient g) 0))) 0 :=
        (hasFDerivAt_const (1 : ℝ) (0 : Euc[n])).prodMk hd_g.neg
      have hLp_fd :=
        (WithLp.linearEquiv 2 ℝ (ℝ × Euc[n])).symm.toContinuousLinearEquiv.toContinuousLinearMap
          |>.hasFDerivAt (x := ((1 : ℝ), -gradient g 0))
      exact hLp_fd.comp 0 hpair
    have hR_fd : HasFDerivAt F_rhs (-L_vec) 0 := by
      have hsmul := hsc_fd.smul hV_fd
      refine hsmul.congr_fderiv ?_
      ext u
      simp [hgrad0]
    have hfd_eq := (hL_fd.congr_of_eventuallyEq hagree.symm).unique hR_fd
    intro u
    have hu_app := congrArg (fun M : Euc[n] →L[ℝ] WithLp 2 (ℝ × Euc[n]) ↦ M u) hfd_eq
    apply Subtype.ext
    apply e.linearIsometryEquiv.injective
    have hng_u : (fderiv ℝ g 0).normalGraphL u = WithLp.toLp 2 ((0 : ℝ), u) := by
      rw [ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_eq, hdg0, zero_apply]
    have hlhs : e.linearIsometryEquiv (Wop (ι₀ u) : Euc[n + 1]) =
        (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ N x).comp
            (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (fderiv ℝ g 0).normalGraphL))) u := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, hng_u]
      rfl
    have hrhs : e.linearIsometryEquiv (ι₀ (fderiv ℝ (gradient g) 0 u) : Euc[n + 1]) =
        (-L_vec) u := by
      have hsymm : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
      change e.linearIsometryEquiv
          (e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), fderiv ℝ (gradient g) 0 u))) =
        (-L_vec) u
      rw [hsymm, e.linearIsometryEquiv.apply_symm_apply]
      dsimp [L_vec]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp
    rw [hlhs, hrhs]
    exact hu_app
  -- Symmetry of `Wop` from `ContDiffAt.isSymmSndFDerivAt` on `g`.
  have hgrad_sym : ∀ u v : Euc[n],
      inner ℝ (fderiv ℝ (gradient g) 0 u) v = inner ℝ u (fderiv ℝ (gradient g) 0 v) := fun u v ↦ by
    have hsym := (hg_cd.contDiffAt (x := (0 : Euc[n]))).isSymmSndFDerivAt (by norm_num) u v
    have hconv : ∀ a b : Euc[n],
        inner ℝ (fderiv ℝ (gradient g) 0 a) b = fderiv ℝ (fderiv ℝ g) 0 a b := fun a b ↦ by
      have hfd_eq : fderiv ℝ (gradient g) 0 =
          (InnerProductSpace.toDual ℝ Euc[n]).symm.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ g) 0) :=
        ((InnerProductSpace.toDual ℝ Euc[n]).symm.toContinuousLinearMap.hasFDerivAt.comp 0
          ((hg_cd.fderiv_right (by norm_num)).differentiable one_ne_zero 0).hasFDerivAt).fderiv
      rw [hfd_eq, ContinuousLinearMap.comp_apply]
      exact InnerProductSpace.toDual_symm_apply
    rw [hconv u v, real_inner_comm, hconv v u]
    exact hsym
  have hW_sym : Wop.IsSymmetric := fun v w ↦ by
    let u₁ := ι₀.symm v
    let u₂ := ι₀.symm w
    have hv : v = ι₀ u₁ := (ι₀.apply_symm_apply v).symm
    have hw : w = ι₀ u₂ := (ι₀.apply_symm_apply w).symm
    rw [hv, hw, hW_conj u₁, hW_conj u₂, ι₀.inner_map_map, ι₀.inner_map_map]
    exact hgrad_sym u₁ u₂
  -- Positive semidefiniteness of `Wop` from `0 ≤ g y` near `0`.
  have hW_psd : ∀ v : K, 0 ≤ inner ℝ (Wop v) v := fun v ↦ by
    let u := ι₀.symm v
    have hv : v = ι₀ u := (ι₀.apply_symm_apply v).symm
    rw [hv, hW_conj u, ι₀.inner_map_map]
    by_contra hneg
    push Not at hneg
    let h_ray : ℝ → ℝ := fun t ↦ g (t • u)
    let h'_ray : ℝ → ℝ := fun t ↦ inner ℝ (gradient g (t • u)) u
    have hh_deriv : ∀ t : ℝ, HasDerivAt h_ray (h'_ray t) t := fun t ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ s • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      have hg_d : HasFDerivAt g (InnerProductSpace.toDual ℝ Euc[n] (gradient g (t • u))) (t • u) :=
        hasGradientAt_iff_hasFDerivAt.mp
          ((hg_cd.differentiable (by norm_num) (t • u)).hasGradientAt)
      exact (hg_d.comp_hasDerivAt t hl).congr_deriv InnerProductSpace.toDual_apply_apply
    have hh'_deriv : HasDerivAt h'_ray (inner ℝ (fderiv ℝ (gradient g) 0 u) u) 0 := by
      have hl : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      have hgd : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) 0) ((0 : ℝ) • u) := by
        simpa using (hgrad_cd.differentiable one_ne_zero 0).hasFDerivAt
      have h1 := hgd.comp_hasDerivAt 0 hl
      exact (h1.inner ℝ (hasDerivAt_const (0 : ℝ) u)).congr_deriv (by simp)
    have ht_sl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      hh'_deriv.hasDerivWithinAt
    have hcont_ray : ContinuousAt (fun t : ℝ ↦ t • u) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hU_nhds : (fun t : ℝ ↦ t • u) ⁻¹' U_cyl ∈ 𝓝 (0 : ℝ) :=
      hcont_ray.preimage_mem_nhds (by simpa using hU_cyl_open.mem_nhds h0_in_U)
    have hboth : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slope h'_ray 0 t < 0 ∧ t • u ∈ U_cyl :=
      (ht_sl.eventually (gt_mem_nhds hneg)).and (nhdsWithin_le_nhds hU_nhds)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hboth
    have hanti : StrictAntiOn h_ray (Icc 0 (δ / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
        (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        linarith [ht.2]
      have hsl : slope h'_ray 0 t < 0 := (hδ_sub ⟨ht_ball, ht.1⟩).1
      have hh'0 : h'_ray 0 = 0 := by
        change inner ℝ (gradient g ((0 : ℝ) • u)) u = 0
        rw [zero_smul, hgrad0, inner_zero_left]
      rw [slope_def_field, hh'0, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hsl
      rwa [(hh_deriv t).deriv]
    have hlt : h_ray (δ / 2) < h_ray 0 :=
      hanti ⟨le_rfl, (half_pos hδ).le⟩ ⟨(half_pos hδ).le, le_rfl⟩ (half_pos hδ)
    have h0_eq : h_ray 0 = 0 := by simp [h_ray, hg0]
    have hmem_U : (δ / 2) • u ∈ U_cyl :=
      (hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ, half_pos hδ⟩).2
    linarith [hg_nonneg _ hmem_U]
  -- Trace of `Wop` equals `H x`.
  have htrace_W : LinearMap.trace ℝ K Wop = H x := by
    rcases hH.2 x hx_fr with ⟨W, hW_open, hxW, νExt, hνExt_cd, hνExt_ag, hHx_eq⟩
    have hfd_agree : ∀ v ∈ K, fderiv ℝ N x v = fderiv ℝ νExt x v := fun v hv ↦ by
      let u := ι₀.symm ⟨v, hv⟩
      have hv_eq : v = (ι₀ u : Euc[n + 1]) :=
        congrArg Subtype.val (ι₀.apply_symm_apply ⟨v, hv⟩).symm
      have hψ_open : IsOpen (U_cyl ∩ ψ ⁻¹' W) :=
        hU_cyl_open.inter (hW_open.preimage
          (e.symm.continuous.comp (continuous_normalGraphEmbedding hg_cd.continuous)))
      have h0_mem : (0 : Euc[n]) ∈ U_cyl ∩ ψ ⁻¹' W := ⟨h0_in_U, by simpa [hψ0] using hxW⟩
      have hev : (N ∘ ψ) =ᶠ[𝓝 (0 : Euc[n])] (νExt ∘ ψ) := by
        filter_upwards [hψ_open.mem_nhds h0_mem] with y hy
        have hfr : ψ y ∈ frontier Ω := (hmem_fr _ hy.1).mpr (by simp)
        exact (hN_eq (ψ y) hfr).trans (hνExt_ag (ψ y) ⟨hy.2, hfr⟩).symm
      have hψ_fd0 : HasFDerivAt ψ
          (e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (fderiv ℝ g 0).normalGraphL) 0 :=
        (affineIsometryEquiv_hasFDerivAt e.symm _).comp 0
          ((hg_cd.differentiable (by norm_num) 0).hasFDerivAt.normalGraphEmbedding)
      have hN_at : HasFDerivAt N (fderiv ℝ N x) (ψ 0) := by
        rw [hψ0]; exact (hN_cd.differentiable one_ne_zero x).hasFDerivAt
      have hνExt_at : HasFDerivAt νExt (fderiv ℝ νExt x) (ψ 0) := by
        rw [hψ0]
        exact ((hνExt_cd.contDiffAt (hW_open.mem_nhds hxW)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hd1 := hN_at.comp 0 hψ_fd0
      have hd2 := hνExt_at.comp 0 hψ_fd0
      have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      have hu_app := congrArg (fun M : Euc[n] →L[ℝ] Euc[n + 1] ↦ M u) heq
      have hng_u : (fderiv ℝ g 0).normalGraphL u = WithLp.toLp 2 ((0 : ℝ), u) := by
        rw [ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_eq, hdg0, zero_apply]
      rw [hv_eq]
      change (fderiv ℝ N x) (e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), u))) =
        (fderiv ℝ νExt x) (e.symm.linearIsometryEquiv (WithLp.toLp 2 ((0 : ℝ), u)))
      simpa [ContinuousLinearMap.comp_apply, hng_u] using hu_app
    let b := stdOrthonormalBasis ℝ K
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    have hsum_e : ∀ w : Euc[n + 1], ∑ i : Fin (n + 1), inner ℝ w e[i] • e[i] = w := fun w ↦ by
      ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
    have hdecomp : ∀ z : Euc[n + 1],
        z = inner ℝ (ν x) z • ν x + ∑ j, inner ℝ (b j : Euc[n + 1]) z • (b j : Euc[n + 1]) :=
      fun z ↦ by
        let p : K := ⟨z - inner ℝ (ν x) z • ν x, mem_orth_sub_inner_smul hν1 z⟩
        have hrep := congrArg K.subtype (b.sum_repr' p)
        simp only [map_sum, map_smul, Submodule.subtype_apply] at hrep; dsimp [p] at hrep
        have hrep' : (∑ j, inner ℝ (b j : Euc[n + 1]) z • (b j : Euc[n + 1])) =
            z - inner ℝ (ν x) z • ν x := by
          rw [← hrep]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (b j : Euc[n + 1])) ?_
          rw [inner_sub_right, real_inner_smul_right,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).property, mul_zero, sub_zero]
        rw [hrep', add_sub_cancel]
    have hterm : ∀ i : Fin (n + 1),
        inner ℝ (fderiv ℝ νExt x e[i]) e[i] =
          inner ℝ (fderiv ℝ νExt x (inner ℝ (ν x) e[i] • e[i])) (ν x) +
          ∑ j, inner ℝ (fderiv ℝ νExt x (inner ℝ (b j : Euc[n + 1]) e[i] • e[i])) (b j) :=
      fun i ↦ by
        calc inner ℝ (fderiv ℝ νExt x e[i]) e[i]
            = inner ℝ (fderiv ℝ νExt x e[i]) (inner ℝ (ν x) e[i] • ν x +
                ∑ j, inner ℝ (b j : Euc[n + 1]) e[i] • (b j : Euc[n + 1])) := by
                  rw [← hdecomp e[i]]
          _ = _ := by
              rw [inner_add_right, inner_sum, real_inner_smul_right, map_smul,
                real_inner_smul_left]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [real_inner_smul_right, map_smul, real_inner_smul_left]
    have hsum_all : ∑ i : Fin (n + 1), inner ℝ (fderiv ℝ νExt x e[i]) e[i] =
        inner ℝ (fderiv ℝ νExt x (ν x)) (ν x) +
          ∑ j, inner ℝ (fderiv ℝ νExt x (b j)) (b j) := by
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      · rw [← sum_inner, ← map_sum, hsum_e (ν x)]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← sum_inner, ← map_sum, hsum_e (b j)]
    have hcongr_sum : (∑ j, inner ℝ (b j) (Wop (b j))) =
        ∑ j, inner ℝ (fderiv ℝ νExt x (b j)) (b j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm]
        change inner ℝ (fderiv ℝ N x (b j)) (b j) = inner ℝ (fderiv ℝ νExt x (b j)) (b j)
        rw [hfd_agree (b j) (b j).property]
    rw [hcongr_sum, hHx_eq]
    linarith [hsum_all]
  -- Spectral theorem + AM–GM on the `n` nonnegative eigenvalues of `Wop`.
  let ev := hW_sym.eigenvalues hfin_K
  let eb := hW_sym.eigenvectorBasis hfin_K
  have hev_nn : ∀ i : Fin n, 0 ≤ ev i := fun i ↦ by
    have h1 := hW_psd (eb i)
    rw [hW_sym.apply_eigenvectorBasis hfin_K i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow, mul_one] at h1
    exact h1
  have hsum_ev : (∑ i : Fin n, ev i) = H x := by
    rw [← htrace_W, LinearMap.trace_eq_matrix_trace ℝ eb.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
      hW_sym.apply_eigenvectorBasis hfin_K i, real_inner_smul_right,
      real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow, mul_one]
    rfl
  have hdet_ev : Wop.det = ∏ i : Fin n, ev i := by
    rw [← LinearMap.det_toMatrix eb.toBasis]
    have hmat : LinearMap.toMatrix eb.toBasis eb.toBasis Wop = Matrix.diagonal ev := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
        hW_sym.apply_eigenvectorBasis hfin_K j, real_inner_smul_right, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow, mul_one]
        simp [ev]
      · rw [eb.orthonormal.2 hij, mul_zero]
        simp [hij]
    rw [hmat, Matrix.det_diagonal]
  have hdet_nn : 0 ≤ Wop.det := hdet_ev ▸ Finset.prod_nonneg fun i _ ↦ hev_nn i
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ((n : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_nonneg.mpr hn_pos.le
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < ((n : ℝ)⁻¹ : ℝ) :=
    fun _ _ ↦ inv_pos.mpr hn_pos
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((n : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n ↦ (n : ℝ)⁻¹) ev
    hw_nn hw_sum (fun i _ ↦ hev_nn i)
  have harith : (∑ i : Fin n, (n : ℝ)⁻¹ * ev i) = H x / (n : ℝ) := by
    rw [← Finset.mul_sum, hsum_ev, div_eq_inv_mul]
  rw [harith] at hamgm
  have hlhs_pow : (∏ i : Fin n, ev i ^ ((n : ℝ)⁻¹)) ^ n = ∏ i : Fin n, ev i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (ev i ^ ((n : ℝ)⁻¹)) n, ← Real.rpow_mul (hev_nn i),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  have hH_div_le : H x / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hH_le x hx_fr)
  have hH_div_nn : 0 ≤ H x / (n : ℝ) :=
    div_nonneg (hsum_ev ▸ Finset.sum_nonneg fun i _ ↦ hev_nn i) hn_pos.le
  have hdet_le_pow : Wop.det ≤ (H x / (n : ℝ)) ^ n := by
    rw [hdet_ev, ← hlhs_pow]
    exact pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hev_nn i) _) hamgm n
  have hdet_le_one : Wop.det ≤ 1 := hdet_le_pow.trans (pow_le_one₀ hH_div_nn hH_div_le)
  refine ⟨hdet_nn, hdet_le_one, fun hdet_eq ↦ ?_⟩
  change Wop.det = 1 at hdet_eq
  have hH_div_ge : 1 ≤ H x / (n : ℝ) := by
    have hpow_ge : (1 : ℝ) ^ n ≤ (H x / (n : ℝ)) ^ n := by
      rw [one_pow, ← hdet_eq]; exact hdet_le_pow
    exact (pow_le_pow_iff_left₀ zero_le_one hH_div_nn (by omega : n ≠ 0)).mp hpow_ge
  have hH_div_eq : H x / (n : ℝ) = 1 := le_antisymm hH_div_le hH_div_ge
  have hgeom_eq : ∏ i : Fin n, ev i ^ ((n : ℝ)⁻¹) = 1 := by
    have h1 : (∏ i : Fin n, ev i ^ ((n : ℝ)⁻¹)) ^ n = 1 ^ n := by
      rw [hlhs_pow, ← hdet_ev, hdet_eq, one_pow]
    exact (pow_left_inj₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hev_nn i) _)
      zero_le_one (by omega : n ≠ 0)).mp h1
  have hall_ev := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' (s := Finset.univ)
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) ev hw_pos hw_sum (fun i _ ↦ hev_nn i)).mp
      (by rw [hgeom_eq, harith, hH_div_eq])
  have hev_one : ∀ i : Fin n, ev i = 1 := fun i ↦ by
    have hi := hall_ev i (Finset.mem_univ i)
    rwa [harith, hH_div_eq] at hi
  have hW_id : Wop = LinearMap.id := by
    refine LinearMap.ext fun w ↦ eb.repr.injective ?_
    ext i
    rw [hW_sym.eigenvectorBasis_apply_self_apply hfin_K w i]
    change ev i * (eb.repr w).ofLp i = (eb.repr w).ofLp i
    rw [hev_one i, one_mul]
  intro v hv
  have hv_eq := congrArg Subtype.val (LinearMap.congr_fun hW_id ⟨v, hv⟩)
  simpa [Wop] using hv_eq

end ContactSet

/-! ### 3. Almgren Area Squeeze and Unit-Ball Equality Rigidity -/

section AlmgrenRigidity

private lemma frontier_sdiff_closed_eq_empty_of_measure_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω F : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν)
    (hF_closed : IsClosed F) (hzero : μHE[n] (frontier Ω \ F) = 0) :
    frontier Ω ⊆ F := by
  intro x hx_fr
  by_contra hx_notF
  obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, hg0, -, -, hmem_fr, -, -⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hν hx_fr
  let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
  have hψ_cont : Continuous ψ :=
    e.symm.continuous.comp (continuous_normalGraphEmbedding hg_cd.continuous)
  let U_cyl : Set Euc[n] := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
  have hU_cyl_open : IsOpen U_cyl :=
    (TauCeti.isOpen_normalCylinder a b).preimage (continuous_normalGraphEmbedding hg_cd.continuous)
  let W : Set Euc[n] := U_cyl ∩ ψ ⁻¹' Fᶜ
  have hW_open : IsOpen W := hU_cyl_open.inter (hF_closed.isOpen_compl.preimage hψ_cont)
  have h0_W : (0 : Euc[n]) ∈ W := by
    have hng0 : TauCeti.normalGraphEmbedding g (0 : Euc[n]) = 0 := by
      rw [normalGraphEmbedding_eq, hg0]; rfl
    refine ⟨?_, ?_⟩
    · change TauCeti.normalGraphEmbedding g 0 ∈ TauCeti.normalCylinder a b
      rw [hng0]; exact TauCeti.zero_mem_normalCylinder ha hb
    · change ψ 0 ∉ F
      have hψ0 : ψ 0 = x := by dsimp [ψ]; rw [hng0, ← hex, e.symm_apply_apply]
      rwa [hψ0]
  have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨0, h0_W⟩
  have himg_sub : ψ '' W ⊆ frontier Ω \ F := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hmem_fr _ hy.1).mpr (by simp), hy.2⟩
  have hsurf :=
    TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
      hW_open.measurableSet (fun y _ ↦ hg_cd.differentiable (by norm_num) y)
      (fun _ ↦ (1 : ℝ≥0∞))
  rw [finrank_euclideanSpace_fin] at hsurf
  have hmeas_img : μHE[n] (ψ '' W) =
      ∫⁻ y in W, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2)) := by
    have h1 : ψ '' W = e.symm '' (TauCeti.normalGraphEmbedding g '' W) := (image_image _ _ _).symm
    rw [h1, e.symm.isometry.euclideanHausdorffMeasure_image, ← setLIntegral_one]
    simpa only [mul_one] using hsurf
  have hvol_le : volume W ≤ μHE[n] (ψ '' W) := by
    rw [hmeas_img, ← setLIntegral_one]
    refine setLIntegral_mono' hW_open.measurableSet fun y _ ↦ ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖fderiv ℝ g y‖])
  have hle0 : volume W ≤ 0 := hvol_le.trans ((measure_mono himg_sub).trans hzero.le)
  exact (not_le_of_gt hW_pos) hle0

private lemma almgren_package {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hH : HasMeanCurvature Ω ν H) (hH_le : ∀ z ∈ frontier Ω, H z ≤ (n : ℝ))
    (hN_cd : ContDiff ℝ 1 N) (hN_supp : HasCompactSupport N)
    (hN_eq : ∀ z ∈ frontier Ω, N z = ν z)
    {x₁ : Euc[n + 1]} (hx₁ : x₁ ∈ frontier Ω) :
    unitBallPerimeter n ≤ euclideanPerimeter n Ω ∧
      (euclideanPerimeter n Ω = unitBallPerimeter n →
        ∀ v ∈ (ℝ ∙ ν x₁)ᗮ, fderiv ℝ N x₁ v = v) := by
  classical
  let Γ : Set Euc[n + 1] := {x ∈ frontier Ω | ∀ y ∈ closure Ω, inner ℝ (y - x) (ν x) ≤ 0}
  have hΓ_closed : IsClosed Γ := by
    have heq : Γ = frontier Ω ∩ ⋂ y ∈ closure Ω, {x : Euc[n + 1] | inner ℝ (y - x) (N x) ≤ 0} := by
      ext x; simp only [Γ, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ by rw [hN_eq x hx]; exact h y hy⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ by rw [← hN_eq x hx]; exact h y hy⟩⟩
    rw [heq]
    exact isClosed_frontier.inter (isClosed_biInter fun y _ ↦
      isClosed_le ((continuous_const.sub continuous_id).inner hN_cd.continuous) continuous_const)
  have hΓ_sub : Γ ⊆ frontier Ω := fun _ hx ↦ hx.1
  have hsph_sub : Metric.sphere (0 : Euc[n + 1]) 1 ⊆ ν '' Γ :=
    sphere_subset_image_contactSet hΩ hH.1
  -- Finite adapted chart cover with `x₁` at index `0`.
  have hchart_all : ∀ x : frontier Ω,
      ∃ (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])) (g : Euc[n] → ℝ) (a b : ℝ),
        e x.val = 0 ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ g 0 = 0 ∧
        (∀ z ∈ TauCeti.normalCylinder a b,
          e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
        (∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
          e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
            -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y)) := by
    intro x
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, hg_supp, hg0, -, -, hmem_fr, -, hnorm_f⟩ :=
      exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hH.1 x.property
    exact ⟨e, g, a, b, hex, ha, hb, hg_cd, hg_supp, hg0, hmem_fr, hnorm_f⟩
  choose e_ch g_ch a_ch b_ch hex_ch ha_ch hb_ch hg_cd_ch hg_supp_ch hg0_ch hmem_fr_ch hnorm_ch
    using hchart_all
  let cyl_ch : frontier Ω → Set Euc[n + 1] :=
    fun x ↦ (e_ch x).symm '' TauCeti.normalCylinder (a_ch x) (b_ch x)
  have hcyl_open : ∀ x : frontier Ω, IsOpen (cyl_ch x) := fun x ↦
    (e_ch x).symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder _ _)
  have hx_in_cyl : ∀ x : frontier Ω, x.val ∈ cyl_ch x := fun x ↦
    ⟨0, TauCeti.zero_mem_normalCylinder (ha_ch x) (hb_ch x),
      by rw [← hex_ch x, (e_ch x).symm_apply_apply]⟩
  obtain ⟨t_sub, ht_sub⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    cyl_ch hcyl_open (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in_cyl ⟨x, hx⟩⟩)
  let L : List (frontier Ω) := ⟨x₁, hx₁⟩ :: t_sub.toList
  let m : ℕ := t_sub.toList.length
  have hL_len : L.length = m + 1 := rfl
  let pt : Fin (m + 1) → frontier Ω := fun i ↦ L.get (i.cast hL_len.symm)
  have hpt0 : pt 0 = ⟨x₁, hx₁⟩ := rfl
  let e : Fin (m + 1) → Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n]) := fun i ↦ e_ch (pt i)
  let g : Fin (m + 1) → Euc[n] → ℝ := fun i ↦ g_ch (pt i)
  let a : Fin (m + 1) → ℝ := fun i ↦ a_ch (pt i)
  let b : Fin (m + 1) → ℝ := fun i ↦ b_ch (pt i)
  let C : Fin (m + 1) → Set Euc[n + 1] := fun i ↦ cyl_ch (pt i)
  have hC_cov : frontier Ω ⊆ ⋃ i : Fin (m + 1), C i := fun x hx ↦ by
    obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht_sub hx)
    have hp_list : p ∈ t_sub.toList := Finset.mem_toList.mpr hp_mem
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hp_list
    refine mem_iUnion.mpr ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
    have hget : pt ⟨(k : ℕ) + 1, by omega⟩ = p := by dsimp [pt, L]; simpa using hk
    simpa [C, hget] using hxp
  let B : Fin (m + 1) → Set Euc[n + 1] := fun i ↦
    (frontier Ω ∩ C i) \ ⋃ j ∈ Finset.Iio i, C j
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    (isClosed_frontier.measurableSet.inter (hcyl_open (pt i)).measurableSet).diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hcyl_open (pt j)).measurableSet)
  have hB0 : B 0 = frontier Ω ∩ C 0 := by simp [B]
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hlt) hxi.1.2
    · refine disjoint_left.mpr fun x hxi hxj ↦ hxi.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hgt) hxj.1.2
  have hB_union : (⋃ i : Fin (m + 1), B i) = frontier Ω := by
    refine Subset.antisymm (iUnion_subset fun i x hx ↦ hx.1.1) fun x hx ↦ ?_
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hC_cov hx)
    let Sx : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ x ∈ C i)
    have hSx_ne : Sx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi₀⟩⟩
    let imin := Sx.min' hSx_ne
    have himin_in : x ∈ C imin := (Finset.mem_filter.mp (Sx.min'_mem hSx_ne)).2
    refine mem_iUnion.mpr ⟨imin, ⟨hx, himin_in⟩, ?_⟩
    intro hprev
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hprev
    have hj_mem : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    exact (not_le_of_gt (Finset.mem_Iio.mp hj_lt)) (Sx.min'_le j hj_mem)
  let ψ : Fin (m + 1) → Euc[n] → Euc[n + 1] :=
    fun i y ↦ (e i).symm (TauCeti.normalGraphEmbedding (g i) y)
  have hψ_cont : ∀ i, Continuous (ψ i) := fun i ↦
    (e i).symm.continuous.comp (continuous_normalGraphEmbedding (hg_cd_ch (pt i)).continuous)
  let U_cyl : Fin (m + 1) → Set Euc[n] :=
    fun i ↦ TauCeti.normalGraphEmbedding (g i) ⁻¹' TauCeti.normalCylinder (a i) (b i)
  have hU_cyl_open : ∀ i, IsOpen (U_cyl i) := fun i ↦
    (TauCeti.isOpen_normalCylinder _ _).preimage
      (continuous_normalGraphEmbedding (hg_cd_ch (pt i)).continuous)
  let A : Fin (m + 1) → Set Euc[n] := fun i ↦ {y ∈ U_cyl i | ψ i y ∈ B i ∩ Γ}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (hU_cyl_open i).measurableSet.inter
      (((hB_meas i).inter hΓ_closed.measurableSet).preimage (hψ_cont i).measurable)
  have h0_in_U0 : (0 : Euc[n]) ∈ U_cyl 0 := by
    change TauCeti.normalGraphEmbedding (g 0) 0 ∈ TauCeti.normalCylinder (a 0) (b 0)
    have hng0 : TauCeti.normalGraphEmbedding (g 0) 0 = 0 := by
      rw [normalGraphEmbedding_eq]; dsimp [g]; rw [hg0_ch (pt 0)]; rfl
    rw [hng0]
    exact TauCeti.zero_mem_normalCylinder (ha_ch (pt 0)) (hb_ch (pt 0))
  have hψ0_zero : ψ 0 0 = x₁ := by
    dsimp [ψ]
    have hng0 : TauCeti.normalGraphEmbedding (g 0) 0 = 0 := by
      rw [normalGraphEmbedding_eq]; dsimp [g]; rw [hg0_ch (pt 0)]; rfl
    rw [hng0, ← hex_ch (pt 0), (e 0).symm_apply_apply, hpt0]
  have himg_A : ∀ i, TauCeti.normalGraphEmbedding (g i) '' A i = (e i).symm ⁻¹' (B i ∩ Γ) :=
    fun i ↦ by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy.2
      · intro hzBG
        have hzBi : (e i).symm z ∈ B i := hzBG.1
        rcases hzBi.1.2 with ⟨w, hw, hwz⟩
        have hzw : z = w := (e i).symm.injective hwz.symm; subst hzw
        have hfst : (WithLp.ofLp z).1 = g i (WithLp.ofLp z).2 :=
          (hmem_fr_ch (pt i) z hw).mp hzBi.1.1
        have hng : TauCeti.normalGraphEmbedding (g i) z.snd = z := by
          rw [normalGraphEmbedding_eq]
          exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
        refine ⟨z.snd, ⟨?_, ?_⟩, hng⟩
        · rwa [mem_preimage, hng]
        · dsimp [ψ]; rwa [hng]
  have hν_img_eq : ∀ i, ν '' (B i ∩ Γ) = (N ∘ ψ i) '' A i := fun i ↦ by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      have hpre : e i x ∈ (e i).symm ⁻¹' (B i ∩ Γ) := by simpa using hx
      rw [← himg_A i] at hpre
      rcases hpre with ⟨y, hyA, hng⟩
      have hψy : ψ i y = x := by dsimp [ψ]; rw [hng, (e i).symm_apply_apply]
      exact ⟨y, hyA, by simp [Function.comp_apply, hψy, hN_eq x hx.1.1.1]⟩
    · rintro ⟨y, hyA, rfl⟩
      exact ⟨ψ i y, hyA.2, (hN_eq (ψ i y) hyA.2.1.1.1).symm⟩
  -- Area chain on each piece `i`.
  have hpiece_jac : ∀ i : Fin (m + 1),
      μHE[n] (ν '' (B i ∩ Γ)) ≤
        ∫⁻ y in A i,
          ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
            Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) := fun i ↦ by
    rw [hν_img_eq i]
    obtain ⟨K_i, hlip_i⟩ := lipschitzWith_gaussMap_chart hN_cd hN_supp (e i)
      (hg_cd_ch (pt i)) (hg_supp_ch (pt i))
    calc μHE[n] ((N ∘ ψ i) '' A i)
        ≤ ∫⁻ y in A i, ENNReal.ofReal (fderiv ℝ (N ∘ ψ i) y).normDet :=
          euclideanHausdorffMeasure_image_le_lintegral_normDet_of_lipschitz hlip_i (hA_meas i)
      _ = ∫⁻ y in A i, ENNReal.ofReal
            (|ambShapeDet N (fderiv ℝ N) (ψ i y)| * Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) :=
          setLIntegral_congr_fun (hA_meas i) fun y hy ↦ by
            rw [normDet_fderiv_gaussMap_chart hH.1 hN_cd hN_eq
              (hg_cd_ch (pt i)) (hmem_fr_ch (pt i)) (hnorm_ch (pt i)) hy.1]
  have hpiece_le_surf : ∀ i : Fin (m + 1),
      (∫⁻ y in A i,
        ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
          Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))) ≤
        ∫⁻ y in A i, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) := fun i ↦
    setLIntegral_mono' (hA_meas i) fun y hy ↦ by
      have hb := weingarten_det_bound_on_contactSet hn hΩ hH hH_le hN_cd hN_eq hy.2.2.1 hy.2.2.2
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg hb.1]
      nlinarith [Real.sqrt_nonneg (1 + ‖fderiv ℝ (g i) y‖ ^ 2)]
  have hsurf_eq : ∀ i : Fin (m + 1),
      (∫⁻ y in A i, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))) =
        μHE[n] (B i ∩ Γ) := fun i ↦ by
    have hsurf :=
      TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
        (hA_meas i) (fun y _ ↦ (hg_cd_ch (pt i)).differentiable (by norm_num) y)
        (fun _ ↦ (1 : ℝ≥0∞))
    rw [finrank_euclideanSpace_fin, himg_A i, setLIntegral_one] at hsurf
    have hmp := (e i).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
    have hme := (e i).symm.toHomeomorph.measurableEmbedding
    have hpre_eq : μHE[n] ((e i).symm ⁻¹' (B i ∩ Γ)) = μHE[n] (B i ∩ Γ) :=
      hmp.measure_preimage_emb hme _
    simpa only [mul_one, hpre_eq] using hsurf.symm
  have hsum_BG : (∑ i : Fin (m + 1), μHE[n] (B i ∩ Γ)) = μHE[n] Γ := by
    have hdisj_G : Pairwise (Disjoint on fun i ↦ B i ∩ Γ) := fun i j hij ↦
      (hB_disj hij).mono inter_subset_left inter_subset_left
    have hunion_G : (⋃ i : Fin (m + 1), B i ∩ Γ) = Γ := by
      rw [← iUnion_inter, hB_union, inter_eq_right.mpr hΓ_sub]
    have h := measure_iUnion (μ := μHE[n]) hdisj_G fun i ↦
      (hB_meas i).inter hΓ_closed.measurableSet
    rw [tsum_fintype, hunion_G] at h
    exact h.symm
  have hΓ_cov : ν '' Γ ⊆ ⋃ i : Fin (m + 1), ν '' (B i ∩ Γ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hB_union.symm ▸ hx.1)
    exact mem_iUnion.mpr ⟨i, x, ⟨hxi, hx⟩, rfl⟩
  have hchain_all :
      μHE[n] (Metric.sphere (0 : Euc[n + 1]) 1) ≤
        ∑ i : Fin (m + 1),
          ∫⁻ y in A i,
            ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
              Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) ∧
      (∑ i : Fin (m + 1),
        ∫⁻ y in A i,
          ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
            Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))) ≤ μHE[n] Γ ∧
      μHE[n] Γ ≤ μHE[n] (frontier Ω) := by
    refine ⟨?_, ?_, measure_mono hΓ_sub⟩
    · calc μHE[n] (Metric.sphere (0 : Euc[n + 1]) 1)
          ≤ μHE[n] (ν '' Γ) := measure_mono hsph_sub
        _ ≤ μHE[n] (⋃ i : Fin (m + 1), ν '' (B i ∩ Γ)) := measure_mono hΓ_cov
        _ ≤ ∑ i : Fin (m + 1), μHE[n] (ν '' (B i ∩ Γ)) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ i : Fin (m + 1),
              ∫⁻ y in A i,
                ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
                  Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ hpiece_jac i
    · calc ∑ i : Fin (m + 1),
              ∫⁻ y in A i,
                ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
                  Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))
          ≤ ∑ i : Fin (m + 1),
              ∫⁻ y in A i, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ hpiece_le_surf i
        _ = μHE[n] Γ := by simp_rw [hsurf_eq, hsum_BG]
  have hmeas_le : μHE[n] (Metric.sphere (0 : Euc[n + 1]) 1) ≤ μHE[n] (frontier Ω) :=
    hchain_all.1.trans (hchain_all.2.1.trans hchain_all.2.2)
  have hper_le : unitBallPerimeter n ≤ euclideanPerimeter n Ω := by
    rw [unitBallPerimeter_def, euclideanPerimeter_def, euclideanPerimeter_def,
      frontier_ball (0 : Euc[n + 1]) one_ne_zero]
    exact (ENNReal.toReal_le_toReal
      (frontier_ball (0 : Euc[n + 1]) one_ne_zero ▸ measure_frontier_ball_ne_top n 0 one_pos)
      hΩ.measure_frontier_lt_top.ne).mpr hmeas_le
  refine ⟨hper_le, fun hper_eq ↦ ?_⟩
  -- Equality case: first force `Γ = frontier Ω`, then squeeze chart `0` at `y = 0`.
  have hmeas_eq : μHE[n] (Metric.sphere (0 : Euc[n + 1]) 1) = μHE[n] (frontier Ω) := by
    have h1 : (μHE[n] (Metric.sphere (0 : Euc[n + 1]) 1)).toReal =
        (μHE[n] (frontier Ω)).toReal := by
      rw [← frontier_ball (0 : Euc[n + 1]) one_ne_zero, ← euclideanPerimeter_def,
        ← unitBallPerimeter_def, ← euclideanPerimeter_def, hper_eq]
    exact (ENNReal.toReal_eq_toReal_iff'
      (frontier_ball (0 : Euc[n + 1]) one_ne_zero ▸ measure_frontier_ball_ne_top n 0 one_pos)
      hΩ.measure_frontier_lt_top.ne).mp h1
  have hΓ_meas_eq : μHE[n] Γ = μHE[n] (frontier Ω) :=
    le_antisymm hchain_all.2.2 (hmeas_eq ▸ hchain_all.1.trans hchain_all.2.1)
  have hΓ_diff_zero : μHE[n] (frontier Ω \ Γ) = 0 := by
    have hsplit : μHE[n] (frontier Ω) = μHE[n] Γ + μHE[n] (frontier Ω \ Γ) := by
      rw [← measure_union disjoint_sdiff_self_right
        (isClosed_frontier.measurableSet.diff hΓ_closed.measurableSet), union_sdiff_cancel hΓ_sub]
    have hΓ_fin : μHE[n] Γ ≠ ⊤ :=
      (lt_of_le_of_lt hchain_all.2.2 hΩ.measure_frontier_lt_top).ne
    have h1 : μHE[n] Γ + 0 = μHE[n] Γ + μHE[n] (frontier Ω \ Γ) := by
      rw [add_zero]
      exact hΓ_meas_eq.trans hsplit
    exact ((ENNReal.add_right_inj hΓ_fin).mp h1).symm
  have hfr_sub_Γ : frontier Ω ⊆ Γ :=
    frontier_sdiff_closed_eq_empty_of_measure_zero hn hΩ hH.1 hΓ_closed hΓ_diff_zero
  have hA0_eq : A 0 = U_cyl 0 := by
    ext y; simp only [A, mem_sep_iff, hB0, mem_inter_iff, and_iff_left_iff_imp]
    intro hy
    have hfr : ψ 0 y ∈ frontier Ω := (hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl)
    exact ⟨⟨hfr, ⟨_, hy, rfl⟩⟩, hfr_sub_Γ hfr⟩
  -- Squeeze on chart `0`: `∫⁻_{U_cyl 0} |det W| √(1 + ‖∇g₀‖²) = ∫⁻_{U_cyl 0} √(1 + ‖∇g₀‖²)`.
  let f_lo : Euc[n] → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ 0 y)| * Real.sqrt (1 + ‖fderiv ℝ (g 0) y‖ ^ 2))
  let f_hi : Euc[n] → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) y‖ ^ 2))
  have hI0_eq : ∫⁻ y in U_cyl 0, f_lo y = ∫⁻ y in U_cyl 0, f_hi y := by
    let R_lo := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ∫⁻ y in A i,
        ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
          Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))
    let R_hi := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ∫⁻ y in A i, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))
    have hsplit_lo : (∑ i : Fin (m + 1),
        ∫⁻ y in A i,
          ENNReal.ofReal (|ambShapeDet N (fderiv ℝ N) (ψ i y)| *
            Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2))) = (∫⁻ y in U_cyl 0, f_lo y) + R_lo := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), hA0_eq]
    have hsplit_hi : μHE[n] Γ = (∫⁻ y in U_cyl 0, f_hi y) + R_hi := by
      rw [← hsum_BG]
      simp_rw [← hsurf_eq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), hA0_eq]
    have hR_le : R_lo ≤ R_hi := Finset.sum_le_sum fun i _ ↦ hpiece_le_surf i
    have h0_le : ∫⁻ y in U_cyl 0, f_lo y ≤ ∫⁻ y in U_cyl 0, f_hi y := by
      rw [← hA0_eq]; exact hpiece_le_surf 0
    have htot_fin : (∫⁻ y in U_cyl 0, f_hi y) + R_hi < ⊤ :=
      hsplit_hi ▸ lt_of_le_of_lt hchain_all.2.2 hΩ.measure_frontier_lt_top
    have hR_fin : R_hi ≠ ⊤ := (lt_of_le_of_lt le_add_self htot_fin).ne
    have hge_tot : (∫⁻ y in U_cyl 0, f_hi y) + R_hi ≤ (∫⁻ y in U_cyl 0, f_lo y) + R_lo := by
      rw [← hsplit_hi, ← hsplit_lo, hΓ_meas_eq, ← hmeas_eq]
      exact hchain_all.1
    refine le_antisymm h0_le ?_
    exact (ENNReal.add_le_add_iff_right hR_fin).mp (hge_tot.trans (add_le_add le_rfl hR_le))
  have hI0_fin : ∫⁻ y in U_cyl 0, f_hi y ≠ ⊤ := by
    have hle : ∫⁻ y in U_cyl 0, f_hi y ≤ μHE[n] (frontier Ω) := by
      rw [← hA0_eq, hsurf_eq 0]
      exact measure_mono (inter_subset_right.trans hΓ_sub)
    exact (lt_of_le_of_lt hle hΩ.measure_frontier_lt_top).ne
  have hf_le : ∀ y ∈ U_cyl 0, f_lo y ≤ f_hi y := fun y hy ↦ by
    have hfr : ψ 0 y ∈ frontier Ω := (hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl)
    have hΓy := hfr_sub_Γ hfr
    have hb := weingarten_det_bound_on_contactSet hn hΩ hH hH_le hN_cd hN_eq hΓy.1 hΓy.2
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg hb.1]
    nlinarith [Real.sqrt_nonneg (1 + ‖fderiv ℝ (g 0) y‖ ^ 2)]
  have hf0_eq : f_lo 0 = f_hi 0 := by
    refine eq_on_open_of_le_of_setLIntegral_eq (hU_cyl_open 0) hf_le hI0_fin hI0_eq h0_in_U0
      fun hlt ↦ ?_
    let val_lo : Euc[n] → ℝ := fun y ↦
      |ambShapeDet N (fderiv ℝ N) (ψ 0 y)| * Real.sqrt (1 + ‖fderiv ℝ (g 0) y‖ ^ 2)
    let val_hi : Euc[n] → ℝ := fun y ↦ Real.sqrt (1 + ‖fderiv ℝ (g 0) y‖ ^ 2)
    have hdiff_pos : 0 < val_hi 0 - val_lo 0 := by
      have hlt_r : val_lo 0 < val_hi 0 := by
        by_contra hge; push Not at hge
        exact (not_le_of_gt hlt) (ENNReal.ofReal_le_ofReal hge)
      linarith
    have hcont_lo : Continuous val_lo :=
      ((continuous_ambShapeDet hN_cd.continuous (hN_cd.continuous_fderiv one_ne_zero)).comp
        (hψ_cont 0)).abs.mul
        (Real.continuous_sqrt.comp (continuous_const.add
          (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2)))
    have hcont_hi : Continuous val_hi :=
      Real.continuous_sqrt.comp (continuous_const.add
        (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2))
    let ε : ℝ := (val_hi 0 - val_lo 0) / 2
    have hε_pos : 0 < ε := half_pos hdiff_pos
    let V := U_cyl 0 ∩ {y | ε < val_hi y - val_lo y}
    have hV_open : IsOpen V :=
      (hU_cyl_open 0).inter (isOpen_lt continuous_const (hcont_hi.sub hcont_lo))
    refine ⟨V, hV_open, ⟨h0_in_U0, half_lt_self hdiff_pos⟩, inter_subset_left,
      ENNReal.ofReal ε, (ENNReal.ofReal_pos.mpr hε_pos).ne', fun y hy ↦ ?_⟩
    have hlo_nn : 0 ≤ val_lo y := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hgap : ε < val_hi y - val_lo y := hy.2
    dsimp [f_lo, f_hi]
    rw [← ENNReal.ofReal_add hlo_nn hε_pos.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp [val_lo, val_hi] at hgap ⊢; linarith)
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hf0_eq
  have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ (g 0) 0‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs_eq : |ambShapeDet N (fderiv ℝ N) x₁| = 1 := by
    rw [hψ0_zero] at hreal_eq
    have h1 : |ambShapeDet N (fderiv ℝ N) x₁| * Real.sqrt (1 + ‖fderiv ℝ (g 0) 0‖ ^ 2) =
        1 * Real.sqrt (1 + ‖fderiv ℝ (g 0) 0‖ ^ 2) := by linarith
    exact mul_right_cancel₀ hsq_pos.ne' h1
  have hb₁ := weingarten_det_bound_on_contactSet hn hΩ hH hH_le hN_cd hN_eq hx₁ (hfr_sub_Γ hx₁).2
  rw [abs_of_nonneg hb₁.1] at habs_eq
  exact hb₁.2.2 habs_eq

private lemma exists_open_inter_unitSphere_subset {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν)
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ z ∈ frontier Ω, N z = ν z)
    (humb : ∀ z ∈ frontier Ω, ∀ v ∈ (ℝ ∙ ν z)ᗮ, fderiv ℝ N z v = v)
    {c x : Euc[n + 1]} (hx_fr : x ∈ frontier Ω) (hx_c : x - N x = c) :
    ∃ U : Set Euc[n + 1], IsOpen U ∧ x ∈ U ∧
      U ∩ Metric.sphere c 1 ⊆ {z ∈ frontier Ω | z - N z = c} := by
  obtain ⟨e, g, a, b, hex, heν, ha, hb, hg_cd, -, hg0, -, -, hmem_fr, -, hnorm_f⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hν hx_fr
  have he0 : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  have he_symm_e1 : e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) = -ν x := by
    have hsymm_l : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    rw [hsymm_l, LinearIsometryEquiv.symm_apply_eq]
    exact heν.symm
  let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
  let U_cyl : Set Euc[n] := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
  have hU_cyl_open : IsOpen U_cyl :=
    (TauCeti.isOpen_normalCylinder a b).preimage (continuous_normalGraphEmbedding hg_cd.continuous)
  have hng0 : TauCeti.normalGraphEmbedding g (0 : Euc[n]) = 0 := by
    rw [normalGraphEmbedding_eq, hg0]; rfl
  have h0_in_U : (0 : Euc[n]) ∈ U_cyl := by
    change TauCeti.normalGraphEmbedding g 0 ∈ TauCeti.normalCylinder a b
    rw [hng0]; exact TauCeti.zero_mem_normalCylinder ha hb
  have hψ0 : ψ 0 = x := by dsimp [ψ]; rw [hng0, he0]
  obtain ⟨b₀, hb₀, hb₀_sub⟩ := Metric.isOpen_iff.mp hU_cyl_open 0 h0_in_U
  let C_map : Euc[n] → Euc[n + 1] := fun y ↦ ψ y - N (ψ y)
  have hC_fd : ∀ y ∈ Metric.ball (0 : Euc[n]) b₀,
      HasFDerivAt C_map (0 : Euc[n] →L[ℝ] Euc[n + 1]) y := fun y hy ↦ by
    have hy_cyl : y ∈ U_cyl := hb₀_sub hy
    have hy_fr : ψ y ∈ frontier Ω := (hmem_fr _ hy_cyl).mpr (by simp)
    have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
    have hψ_fd := hasFDerivAt_normalGraphChart e hgd
    set Gy := e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ g y).normalGraphL
    have hGy_orth : ∀ u : Euc[n], Gy u ∈ (ℝ ∙ ν (ψ y))ᗮ := fun u ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
        ← e.linearIsometryEquiv.inner_map_map]
      have heGy : e.linearIsometryEquiv (Gy u) = WithLp.toLp 2 (fderiv ℝ g y u, u) := by
        dsimp [Gy]
        rw [e.linearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.normalGraphL_apply,
          normalGraphEmbedding_eq]
      have heν_y : e.linearIsometryEquiv (ν (ψ y)) =
          -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
        hnorm_f y hy_cyl
      rw [heGy, heν_y, real_inner_smul_right, WithLp.prod_inner_apply]
      have hg_grad : fderiv ℝ g y u = inner ℝ (gradient g y) u := by
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M u)
          (hasGradientAt_iff_hasFDerivAt.mp hgd.hasGradientAt).fderiv
      simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
      rw [hg_grad, real_inner_comm (gradient g y) u]
      ring
    have h1 := hψ_fd.sub ((hN_cd.differentiable one_ne_zero (ψ y)).hasFDerivAt.comp y hψ_fd)
    refine h1.congr_fderiv ?_
    ext u
    simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply]
    rw [humb (ψ y) hy_fr (Gy u) (hGy_orth u), sub_self]
  have hC_const : ∀ y ∈ Metric.ball (0 : Euc[n]) b₀, C_map y = c := fun y hy ↦ by
    have heq := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : Euc[n]) b₀).isPreconnected
      (fun w hw ↦ (hC_fd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hC_fd w hw).fderiv) hy (mem_ball_self hb₀)
    rw [heq]; dsimp [C_map]; rw [hψ0, hx_c]
  let q_sq : WithLp 2 (ℝ × Euc[n]) → ℝ := fun z ↦ ‖e.symm z - c‖ ^ 2
  have hq_cd : ContDiff ℝ 2 q_sq :=
    ((affineIsometryEquiv_contDiff e.symm).sub (contDiff_const (c := c))).norm_sq ℝ
  have hd1_cont : Continuous (fun z ↦ fderiv ℝ q_sq z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n])))) :=
    (hq_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hd1_zero : fderiv ℝ q_sq 0 (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) < 0 := by
    have hfd : HasFDerivAt q_sq
        ((2 • innerSL ℝ (e.symm 0 - c)).comp
          e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      ((affineIsometryEquiv_hasFDerivAt e.symm 0).sub_const c).norm_sq
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      nsmul_eq_mul]
    rw [he0, he_symm_e1, show x - c = ν x by rw [← hN_eq x hx_fr, ← hx_c]; abel,
      inner_neg_right, real_inner_self_eq_norm_sq, (hν x hx_fr).1, one_pow]
    norm_num
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hd1_cont (continuous_const (y := (0 : ℝ)))) 0 hd1_zero
  let a₁ : ℝ := min a (r₂ / 2)
  have ha₁ : 0 < a₁ := lt_min ha (half_pos hr₂)
  obtain ⟨r₃, hr₃, hr₃_g⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hg_cd.continuous.abs (continuous_const (y := a₁))) (0 : Euc[n]) (by simp [hg0, ha₁])
  let b₁ : ℝ := min b (min b₀ (min (r₂ / 2) r₃))
  have hb₁ : 0 < b₁ := lt_min hb (lt_min hb₀ (lt_min (half_pos hr₂) hr₃))
  have hcyl1_ball : TauCeti.normalCylinder a₁ b₁ ⊆ Metric.ball (0 : WithLp 2 (ℝ × Euc[n])) r₂ := by
    intro z hz
    rw [TauCeti.mem_normalCylinder] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₂.le,
      WithLp.prod_norm_sq_eq_of_L2]
    have h1 : |z.fst| < r₂ / 2 := (abs_lt.mpr ⟨hz.1, hz.2.1⟩).trans_le (min_le_right _ _)
    have h2 : ‖z.snd‖ < r₂ / 2 :=
      hz.2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1sq : ‖z.fst‖ ^ 2 < (r₂ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have h2sq : ‖z.snd‖ ^ 2 < (r₂ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z.snd]) h2
    linarith [sq_pos_of_pos hr₂]
  refine ⟨e.symm '' TauCeti.normalCylinder a₁ b₁,
    e.symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder a₁ b₁),
    ⟨0, TauCeti.zero_mem_normalCylinder ha₁ hb₁, he0⟩, ?_⟩
  rintro _ ⟨⟨z, hz_cyl, rfl⟩, hz_sph⟩
  have hz_norm : ‖e.symm z - c‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph
  let y := z.snd
  have hz_c := TauCeti.mem_normalCylinder.mp hz_cyl
  have hy_b₀ : y ∈ Metric.ball (0 : Euc[n]) b₀ := mem_ball_zero_iff.mpr
    (hz_c.2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hy_r₃ : y ∈ Metric.ball (0 : Euc[n]) r₃ := mem_ball_zero_iff.mpr
    (hz_c.2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hgy_Ioo : g y ∈ Ioo (-a₁) a₁ := abs_lt.mp (hr₃_g hy_r₃)
  have hzf_Ioo : z.fst ∈ Ioo (-a₁) a₁ := ⟨hz_c.1, hz_c.2.1⟩
  have hanti : StrictAntiOn (fun s : ℝ ↦ q_sq (WithLp.toLp 2 (s, y))) (Ioo (-a₁) a₁) := by
    have hmem1 : ∀ s ∈ Ioo (-a₁) a₁, WithLp.toLp 2 (s, y) ∈ TauCeti.normalCylinder a₁ b₁ :=
      fun s hs ↦ TauCeti.mem_normalCylinder.mpr ⟨hs.1, hs.2, hz_c.2.2⟩
    have hd : ∀ s ∈ Ioo (-a₁) a₁, HasDerivAt (fun r ↦ q_sq (WithLp.toLp 2 (r, y)))
        (fderiv ℝ q_sq (WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, 0))) s := fun s _ ↦
      TauCeti.hasDerivAt_comp_toLp_fst (hq_cd.differentiable (by norm_num) _)
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hs
    rw [(hd s hs).deriv]
    exact hr₂_sub (hcyl1_ball (hmem1 s hs))
  have hy_fr : ψ y ∈ frontier Ω := (hmem_fr _ (hb₀_sub hy_b₀)).mpr (by simp)
  have hy_c : ψ y - N (ψ y) = c := hC_const y hy_b₀
  have hq_gy : q_sq (WithLp.toLp 2 (g y, y)) = 1 := by
    have hng_eq : e.symm (WithLp.toLp 2 (g y, y)) = ψ y := by
      dsimp [ψ]; rw [normalGraphEmbedding_eq]
    dsimp [q_sq]
    rw [hng_eq, show ψ y - c = N (ψ y) by rw [← hy_c]; abel, hN_eq (ψ y) hy_fr,
      (hν (ψ y) hy_fr).1, one_pow]
  have hq_z : q_sq (WithLp.toLp 2 (z.fst, y)) = 1 := by
    have hz_eq : WithLp.toLp 2 (z.fst, y) = z := rfl
    rw [hz_eq]; dsimp [q_sq]; rw [hz_norm, one_pow]
  have hfst_eq : z.fst = g y := hanti.injOn hzf_Ioo hgy_Ioo (hq_z.trans hq_gy.symm)
  have hz_ng : e.symm z = ψ y := by
    dsimp [ψ]; rw [normalGraphEmbedding_eq]
    congr 1
    exact WithLp.ofLp_injective 2 (Prod.ext hfst_eq rfl)
  rw [hz_ng]
  exact ⟨hy_fr, hy_c⟩

end AlmgrenRigidity

/-! ### 4. Main Theorem: Almgren's Mean-Curvature Isoperimetric Principle -/

/-- **Almgren's Mean-Curvature Isoperimetric Principle** (Almgren 1985, *Bull. Amer. Math. Soc.*
13, 123–126; Kleiner 1992, *Invent. Math.* 108, 37–47): for `1 ≤ n` and any `C^2` bounded open set
`Ω ⊆ ℝ^{n+1}` with outward unit normal `ν` and unnormalized mean curvature `H ≤ n` on `∂Ω`,
`unitBallPerimeter n ≤ euclideanPerimeter n Ω`, with equality if and only if `Ω = Metric.ball c 1`
for some `c ∈ ℝ^{n+1}`. -/
theorem almgren_isoperimetric_core {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} {ν : Euc[n + 1] → Euc[n + 1]} {H : Euc[n + 1] → ℝ}
    (hΩ : IsC2BoundedOpen n Ω) (hH : HasMeanCurvature Ω ν H)
    (hH_le : ∀ x ∈ frontier Ω, H x ≤ (n : ℝ)) :
    unitBallPerimeter n ≤ euclideanPerimeter n Ω ∧
      (euclideanPerimeter n Ω = unitBallPerimeter n ↔
        ∃ c : Euc[n + 1], Ω = Metric.ball c 1) := by
  have hMC := hasAnisotropicMeanCurvature_norm_of_hasMeanCurvature hH
  obtain ⟨x₀, hx₀, -⟩ :=
    exists_pos_anisotropicMeanCurvature hn isAnisotropicNorm_norm isUniformlyConvexSq_norm hΩ hMC
  obtain ⟨N, hN_cd, hN_supp, hN_eq⟩ := exists_global_c1_outwardNormal hΩ hH.1
  have hineq := (almgren_package hn hΩ hH hH_le hN_cd hN_supp hN_eq hx₀).1
  refine ⟨hineq, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have humb : ∀ z ∈ frontier Ω, ∀ v ∈ (ℝ ∙ ν z)ᗮ, fderiv ℝ N z v = v :=
      fun z hz ↦ (almgren_package hn hΩ hH hH_le hN_cd hN_supp hN_eq hz).2 heq
    let c : Euc[n + 1] := x₀ - N x₀
    let S_c : Set Euc[n + 1] := {x ∈ frontier Ω | x - N x = c}
    have hx₀_S : x₀ ∈ S_c := ⟨hx₀, rfl⟩
    have hS_closed : IsClosed S_c :=
      isClosed_frontier.inter
        (isClosed_eq (continuous_id.sub hN_cd.continuous) (continuous_const (y := c)))
    have hS_sub_sph : S_c ⊆ Metric.sphere c 1 := fun x ⟨hx_fr, hx_c⟩ ↦ by
      rw [Metric.mem_sphere, dist_eq_norm, show x - c = N x by rw [← hx_c]; abel,
        hN_eq x hx_fr, (hH.1 x hx_fr).1]
    let V_open : Set Euc[n + 1] := {y | ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ Metric.sphere c 1 ⊆ S_c}
    have hV_isOpen : IsOpen V_open :=
      isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hU, hyU, hsub⟩ ↦
        ⟨U, fun _ hzU ↦ ⟨U, hU, hzU, hsub⟩, hU, hyU⟩
    have hS_sub_V : S_c ⊆ V_open := fun x ⟨hx_fr, hx_c⟩ ↦
      exists_open_inter_unitSphere_subset hn hΩ hH.1 hN_cd hN_eq humb hx_fr hx_c
    have hrank : 1 < Module.rank ℝ Euc[n + 1] := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 1)
    have hsph_sub_S : Metric.sphere c 1 ⊆ S_c := fun y hy ↦ by
      by_contra hy_not
      have hcov : Metric.sphere c 1 ⊆ V_open ∪ S_cᶜ := fun z _ ↦
        (em (z ∈ S_c)).elim (fun hzS ↦ Or.inl (hS_sub_V hzS)) Or.inr
      obtain ⟨z, hz_sph, hz_V, hz_notS⟩ :=
        (isPreconnected_sphere hrank c 1) V_open S_cᶜ
          hV_isOpen hS_closed.isOpen_compl
          hcov ⟨x₀, hS_sub_sph hx₀_S, hS_sub_V hx₀_S⟩ ⟨y, hy, hy_not⟩
      rcases hz_V with ⟨U, -, hzU, hsub⟩
      exact hz_notS (hsub ⟨hzU, hz_sph⟩)
    have hsph_sub_fr : Metric.sphere c 1 ⊆ frontier Ω := fun y hy ↦ (hsph_sub_S hy).1
    have hsph_meas : μHE[n] (Metric.sphere c 1) = μHE[n] (frontier Ω) := by
      have h1 : (μHE[n] (Metric.sphere c 1)).toReal = (μHE[n] (frontier Ω)).toReal := by
        rw [← frontier_ball c one_ne_zero, ← euclideanPerimeter_def, euclideanPerimeter_ball_eq n c
          one_pos, one_pow, one_mul, ← euclideanPerimeter_def, heq]
      exact (ENNReal.toReal_eq_toReal_iff'
        (frontier_ball c one_ne_zero ▸ measure_frontier_ball_ne_top n c one_pos)
        hΩ.measure_frontier_lt_top.ne).mp h1
    have hdiff_zero : μHE[n] (frontier Ω \ Metric.sphere c 1) = 0 := by
      have hsplit : μHE[n] (frontier Ω) =
          μHE[n] (Metric.sphere c 1) + μHE[n] (frontier Ω \ Metric.sphere c 1) := by
        rw [← measure_union disjoint_sdiff_self_right
          (isClosed_frontier.measurableSet.diff isClosed_sphere.measurableSet),
          union_sdiff_cancel hsph_sub_fr]
      have hfin : μHE[n] (Metric.sphere c 1) ≠ ⊤ :=
        frontier_ball c one_ne_zero ▸ measure_frontier_ball_ne_top n c one_pos
      have h1 : μHE[n] (Metric.sphere c 1) + 0 =
          μHE[n] (Metric.sphere c 1) + μHE[n] (frontier Ω \ Metric.sphere c 1) := by
        rw [add_zero]; exact hsph_meas.trans hsplit
      exact ((ENNReal.add_right_inj hfin).mp h1).symm
    have hfr_eq : frontier Ω = Metric.sphere c 1 :=
      Subset.antisymm
        (frontier_sdiff_closed_eq_empty_of_measure_zero hn hΩ hH.1 isClosed_sphere hdiff_zero)
        hsph_sub_fr
    -- Since `Ω` is open, bounded, nonempty with `frontier Ω = sphere c 1`, `Ω = ball c 1`.
    have hΩ_sub_ball : Ω ⊆ Metric.ball c 1 := by
      intro z hzΩ
      by_contra hz_not
      have hge : (1 : ℝ) ≤ ‖z - c‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hz_not
      have hgt : (1 : ℝ) < ‖z - c‖ := lt_of_le_of_ne hge fun h1 ↦ by
        have hz_fr : z ∈ frontier Ω := by
          rw [hfr_eq, Metric.mem_sphere, dist_eq_norm]; exact h1.symm
        exact hz_fr.2 (hΩ.1.interior_eq.symm ▸ hzΩ)
      let ray : Set Euc[n + 1] := (fun t : ℝ ↦ c + t • (z - c)) '' Ici (1 : ℝ)
      have hray_conn : IsPreconnected ray :=
        (convex_Ici (1 : ℝ)).isPreconnected.image _
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hray_disj : Disjoint ray (frontier Ω) := by
        refine disjoint_left.mpr ?_
        rintro _ ⟨t, ht, rfl⟩ hw_fr
        have ht1 : (1 : ℝ) ≤ t := ht
        rw [hfr_eq, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one ht1)] at hw_fr
        have h1_lt : 1 < t * ‖z - c‖ := by nlinarith
        linarith
      have hray_sub : ray ⊆ Ω :=
        subset_of_isPreconnected_disjoint_frontier hΩ.1 hray_conn
          ⟨z, ⟨1, le_rfl, by simp⟩, hzΩ⟩ hray_disj
      obtain ⟨R, hR⟩ := hΩ.2.1.subset_closedBall c
      let t_big : ℝ := max 1 ((max R 0 + 1) / ‖z - c‖)
      have hnorm_pos : 0 < ‖z - c‖ := by linarith
      have ht_mem : c + t_big • (z - c) ∈ Ω := hray_sub ⟨t_big, le_max_left _ _, rfl⟩
      have hle_R : ‖(c + t_big • (z - c)) - c‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht_mem
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hle_R
      have hge_big : (max R 0 + 1) / ‖z - c‖ ≤ t_big := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hge_big hnorm_pos.le
      rw [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
      linarith [le_max_left R 0]
    have hball_sub_Ω : Metric.ball c 1 ⊆ Ω := by
      obtain ⟨z₀, hz₀⟩ := hΩ.2.2.1
      refine subset_of_isPreconnected_disjoint_frontier hΩ.1 (convex_ball c 1).isPreconnected
        ⟨z₀, hΩ_sub_ball hz₀, hz₀⟩ (disjoint_left.mpr fun w hwB hwfr ↦ ?_)
      rw [hfr_eq, Metric.mem_sphere, dist_eq_norm] at hwfr
      rw [Metric.mem_ball, dist_eq_norm] at hwB
      linarith
    exact ⟨c, Subset.antisymm hΩ_sub_ball hball_sub_Ω⟩
  · rintro ⟨c, rfl⟩
    rw [euclideanPerimeter_ball_eq n c one_pos, one_pow, one_mul]

end PaperLib.HypersurfaceRigidity
