module

public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Analysis.InnerProductSpace.Trace.Free

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Probabilistic Isotropy, Isotropic Constant Lower Bound, and Log-Concave Measures

Coordinate-free, (under standard Lean axioms) theory of probabilistic isotropic position
(`Convex.IsProbIsotropic`),
universal lower bounds on the isotropic constant $L_K$, squared Hilbert--Schmidt norms
(`LinearMap.hsNormSq`), uniform convex-body measures (`Convex.uniformBodyMeasure`), and log-concave
probability measures (`MeasureTheory.IsLogConcaveMeasure`) with Borell's exponential tail decay and
finiteness of all polynomial moments on finite-dimensional real inner product spaces $E$.

## Main declarations

- `Convex.IsProbIsotropic`, `Convex.isProbIsotropic_iff_forall_inner_sq`,
  `Convex.IsProbIsotropic.image_linearIsometryEquiv`, `Convex.isProbIsotropic_neg_iff`,
  `Convex.isProbIsotropic_smul_inv_isotropicConstant_of_isIsotropic`,
  `Convex.isIsotropic_smul_isotropicConstant_of_isProbIsotropic`,
  `Convex.exists_affineEquiv_isProbIsotropic`,
  `Convex.exists_affineEquiv_isProbIsotropic_of_convex`,
  `Convex.zero_mem_interior_of_barycenter_eq_zero`,
  `Convex.inv_four_sqrt_pi_exp_le_isotropicConstant`, `Convex.exists_pos_le_isotropicConstant`.
- `Convex.uniformBodyMeasure`, `Convex.isProbabilityMeasure_uniformBodyMeasure`,
  `Convex.integral_uniformBodyMeasure_eq`, `Convex.isLogConcaveMeasure_uniformBodyMeasure`.
- `LinearMap.hsNormSq`, `LinearMap.hsNormSq_eq_sum_sq_basis`, `LinearMap.hsNormSq_nonneg`,
  `LinearMap.hsNormSq_adjoint`, `LinearMap.hsNormSq_eq_zero_iff`,
  `LinearMap.hsNormSq_of_isSymmetric`.
- `MeasureTheory.IsLogConcaveMeasure`,
  `MeasureTheory.IsLogConcaveMeasure.exists_exp_decay_density`,
  `MeasureTheory.IsLogConcaveMeasure.integrable_norm_pow`,
  `MeasureTheory.IsLogConcaveMeasure.memLp_id_nat`,
  `MeasureTheory.IsLogConcaveMeasure.integrable_id`,
  `MeasureTheory.IsLogConcaveMeasure.map_affine`,
  `MeasureTheory.IsLogConcaveMeasure.map_linearEquiv`,
  `MeasureTheory.IsLogConcaveMeasure.map_add_left`, `MeasureTheory.isLogConcaveMeasure_uniform`,
  `MeasureTheory.isLogConcaveMeasure_stdGaussian`,
  `MeasureTheory.isLogConcaveMeasure_multivariateGaussian`,
  `MeasureTheory.not_isLogConcaveMeasure_dirac`.
- Witnesses: `Convex.isProbIsotropic_Icc_neg_sqrt_three_sqrt_three`,
  `Convex.not_isProbIsotropic_Icc_zero_one`, `Convex.not_isProbIsotropic_Icc_neg_one_one`.

## References

* Jinshuo Dong, Weijie J. Su, Linjun Zhang, *A Central Limit Theorem for Differentially Private
  Query Answering*, arXiv:2103.08721 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MatrixOrder NNReal Pointwise RealInnerProductSpace

/-! ### 1. Probabilistic Isotropy, Interior Barycenter, and Isotropic Constant Lower Bound -/

namespace Convex

section ProbIsotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma det_adjoint_self (f : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose]
  simp

private lemma volume_real_smul_of_pos {r : ℝ} (hr : 0 < r) (K : Set E) :
    volume.real (r • K) = r ^ Module.finrank ℝ E * volume.real K := by
  rw [Measure.real, Measure.real, Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

private lemma integrableOn_norm_sq_smul {r : ℝ} (hr : r ≠ 0) {K : Set E}
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (r • K) := by
  let S : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hr
  have hS : (S : E → E) '' K = r • K := by ext; simp [S, mem_smul_set]
  rw [← hS]
  let e : E ≃ᵐ E := S.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det S.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' S).ne_zero
  have hc0 : ENNReal.ofReal |(LinearMap.det S.toLinearMap)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))).ne'
  have hvol_smul : Measure.map e (volume.restrict K) =
      ENNReal.ofReal |(LinearMap.det S.toLinearMap)⁻¹| • volume.restrict ((S : E → E) '' K) := by
    ext s hs
    rw [e.map_apply, Measure.restrict_apply (e.measurable hs), smul_apply,
      Measure.restrict_apply hs,
      show e ⁻¹' s ∩ K = e ⁻¹' (s ∩ (S : E → E) '' K) by ext x; simp [e],
      ← e.map_apply, show (e : E → E) = S.toLinearMap from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) hdet]
    simp
  have him := e.measurableEmbedding.integrable_map_iff (μ := volume.restrict K)
    (g := fun x : E ↦ ‖x‖ ^ 2)
  rw [hvol_smul, integrable_smul_measure hc0 ENNReal.ofReal_ne_top] at him
  rw [IntegrableOn, him]
  refine (hsq.const_mul (|r| ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
  simp [e, S, norm_smul, mul_pow]

/-- A subset $K \subseteq E$ is in **probabilistic isotropic position** if $0 < |K| < \infty$,
$b(K) = 0$, and $\mathrm{Cov}(K) = \mathrm{id}$. -/
def IsProbIsotropic (K : Set E) : Prop :=
  0 < volume.real K ∧ volume K ≠ ⊤ ∧ barycenter K = 0 ∧ covarianceOp K = LinearMap.id

/-- Definitional unfolding of `Convex.IsProbIsotropic`. -/
theorem isProbIsotropic_def (K : Set E) : IsProbIsotropic K =
    (0 < volume.real K ∧ volume K ≠ ⊤ ∧ barycenter K = 0 ∧ covarianceOp K = LinearMap.id) := rfl

@[simp, grind =]
theorem isProbIsotropic_iff {K : Set E} : IsProbIsotropic K ↔
    0 < volume.real K ∧ volume K ≠ ⊤ ∧ barycenter K = 0 ∧ covarianceOp K = LinearMap.id := Iff.rfl

/-- Directional second-moment characterization of `Convex.IsProbIsotropic`:
$K$ is probabilistically isotropic iff $0 < |K| < \infty$, $b(K) = 0$, and
$|K|^{-1} \int_K \langle x, \theta\rangle^2\,dx = \|\theta\|^2$ for all $\theta \in E$. -/
theorem isProbIsotropic_iff_forall_inner_sq {K : Set E}
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) :
    IsProbIsotropic K ↔ 0 < volume.real K ∧ volume K ≠ ⊤ ∧ barycenter K = 0 ∧
      ∀ θ : E, (volume.real K)⁻¹ * ∫ x in K, ⟪x, θ⟫ ^ 2 = ‖θ‖ ^ 2 := by
  refine ⟨fun ⟨hvol, hfin, hbar, hcov⟩ ↦ ⟨hvol, hfin, hbar, fun θ ↦ ?_⟩,
    fun ⟨hvol, hfin, hbar, hsec⟩ ↦ ⟨hvol, hfin, hbar, ?_⟩⟩
  · have h := congrArg (⟪· θ, θ⟫) hcov
    rw [inner_covarianceOp_self hfin hsq, hbar, LinearMap.id_apply,
      real_inner_self_eq_norm_sq] at h
    simpa only [sub_zero] using h
  · rw [← one_smul ℝ (LinearMap.id : E →ₗ[ℝ] E), covarianceOp_eq_smul_id_iff hfin hsq 1]
    intro θ hθ; rw [hbar]; simpa [hθ] using hsec θ

/-- Orthogonal transformations preserve `Convex.IsProbIsotropic`. -/
theorem IsProbIsotropic.image_linearIsometryEquiv {K : Set E} (hK : IsProbIsotropic K)
    (e : E ≃ₗᵢ[ℝ] E) : IsProbIsotropic (e '' K) := by
  obtain ⟨hvol, hfin, hbar, hcov⟩ := hK
  have hdet : |LinearMap.det e.toLinearEquiv.toLinearMap| = 1 := by
    have h1 := LinearMap.det_comp (LinearMap.adjoint e.toLinearEquiv.toLinearMap)
      e.toLinearEquiv.toLinearMap
    rw [show LinearMap.adjoint e.toLinearEquiv.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap =
      LinearMap.id by ext u; apply ext_inner_right ℝ; intro v; rw [LinearMap.comp_apply,
        LinearMap.adjoint_inner_left]; exact e.inner_map_map u v,
      LinearMap.det_id, det_adjoint_self] at h1
    nlinarith [sq_abs (LinearMap.det e.toLinearEquiv.toLinearMap),
      abs_nonneg (LinearMap.det e.toLinearEquiv.toLinearMap)]
  have hvol_eq : volume (e '' K) = volume K := by
    rw [show (e : E → E) '' K = (e.toLinearEquiv.toLinearMap : E → E) '' K from rfl,
      Measure.addHaar_image_linearMap volume e.toLinearEquiv.toLinearMap K,
      hdet, ENNReal.ofReal_one, one_mul]
  refine ⟨by simpa [Measure.real, hvol_eq] using hvol, by rwa [hvol_eq],
    by simpa [hbar] using barycenter_image_linearEquiv e.toLinearEquiv K, ?_⟩
  rw [show (e : E → E) '' K = (e.toLinearEquiv : E → E) '' K from rfl,
    covarianceOp_image_linearEquiv, hcov, LinearMap.id_comp]
  ext u; apply ext_inner_right ℝ; intro v
  have hadj : LinearMap.adjoint e.toLinearEquiv.toLinearMap u = e.symm u := by
    apply ext_inner_left ℝ; intro w
    rw [LinearMap.adjoint_inner_right, LinearEquiv.coe_toLinearMap]
    exact e.inner_map_eq_flip w u
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
    show (e.toLinearEquiv : E → E) = e from rfl, hadj, e.apply_symm_apply]

/-- Central reflection preserves `Convex.IsProbIsotropic`. -/
theorem isProbIsotropic_neg_iff (K : Set E) : IsProbIsotropic (-K) ↔ IsProbIsotropic K := by
  have himg (S : Set E) : ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) : E → E) '' S = -S := by
    ext; simp
  refine ⟨fun h ↦ ?_, fun h ↦ himg K ▸ h.image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)⟩
  have h1 := h.image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
  rwa [himg, neg_neg] at h1

theorem IsProbIsotropic.neg {K : Set E} (hK : IsProbIsotropic K) : IsProbIsotropic (-K) :=
  (isProbIsotropic_neg_iff K).mpr hK

/-- **Bridge from volume-isotropy to probabilistic isotropy**: if `K` is volume-isotropic in
positive dimension with finite volume and `L²`-integrability, then `L_K⁻¹ • K` is probabilistically
isotropic with volume `(L_K ^ finrank ℝ E)⁻¹`. -/
theorem isProbIsotropic_smul_inv_isotropicConstant_of_isIsotropic {K : Set E}
    (hn : 0 < Module.finrank ℝ E) (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hK : IsIsotropic K) :
    IsProbIsotropic ((isotropicConstant K)⁻¹ • K) ∧
      volume.real ((isotropicConstant K)⁻¹ • K) =
        ((isotropicConstant K) ^ Module.finrank ℝ E)⁻¹ := by
  have hL_pos := hK.isotropicConstant_pos hn hfin hsq
  obtain ⟨hvol, hbar, L, hL, hcov⟩ := (isIsotropic_iff_covarianceOp hfin hsq).mp hK
  have h3 := (covarianceOp_eq_smul_id_iff hfin hsq (L ^ 2)).mp hcov
  have hL_eq : isotropicConstant K = L := IsIsotropic.isotropicConstant_eq hn hfin hsq hvol hbar hL
    fun θ hθ ↦ by simpa [hvol, hbar] using h3 θ hθ
  have hcov' : covarianceOp K = (isotropicConstant K ^ 2) • LinearMap.id := by rw [hL_eq, hcov]
  have hvol_smul : volume.real ((isotropicConstant K)⁻¹ • K) =
      ((isotropicConstant K) ^ Module.finrank ℝ E)⁻¹ := by
    rw [volume_real_smul_of_pos (inv_pos.mpr hL_pos), hvol, mul_one, inv_pow]
  refine ⟨⟨hvol_smul ▸ inv_pos.mpr (pow_pos hL_pos _), ?_, ?_, ?_⟩, hvol_smul⟩
  · rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hL_pos.le)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  · rw [barycenter_smul (inv_ne_zero hL_pos.ne'), hbar, smul_zero]
  · rw [covarianceOp_smul (inv_ne_zero hL_pos.ne'), hcov', smul_smul, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hL_pos.ne'), one_smul]

/-- **Bridge from probabilistic isotropy to volume-isotropy**: if `K` is probabilistically
isotropic in positive dimension with `L²`-integrability, then
`volume.real K = ((isotropicConstant K) ^ finrank ℝ E)⁻¹` and `L_K • K` is volume-isotropic. -/
theorem isIsotropic_smul_isotropicConstant_of_isProbIsotropic {K : Set E}
    (hn : 0 < Module.finrank ℝ E) (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K)
    (hK : IsProbIsotropic K) :
    volume.real K = ((isotropicConstant K) ^ Module.finrank ℝ E)⁻¹ ∧
      IsIsotropic (isotropicConstant K • K) := by
  obtain ⟨hvol, hfin, hbar, hcov⟩ := hK
  have hL_inv : isotropicConstant K = (volume.real K) ^ (-(Module.finrank ℝ E : ℝ)⁻¹) := by
    rw [isotropicConstant_def, hcov, LinearMap.det_id, Real.one_rpow, one_div, one_div,
      Real.rpow_neg hvol.le]
  have hL_pos : 0 < isotropicConstant K := hL_inv ▸ Real.rpow_pos_of_pos hvol _
  have hL_pow : (isotropicConstant K) ^ Module.finrank ℝ E = (volume.real K)⁻¹ := by
    rw [hL_inv, ← Real.rpow_natCast, ← Real.rpow_mul hvol.le,
      show -(Module.finrank ℝ E : ℝ)⁻¹ * (Module.finrank ℝ E : ℝ) = -1 by
        field_simp [Nat.cast_ne_zero.mpr hn.ne'], Real.rpow_neg_one]
  have hfin' : volume (isotropicConstant K • K) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume hL_pos.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  refine ⟨by rw [hL_pow, inv_inv],
    (isIsotropic_iff_covarianceOp hfin' (integrableOn_norm_sq_smul hL_pos.ne' hsq)).mpr
      ⟨by rw [volume_real_smul_of_pos hL_pos, hL_pow, inv_mul_cancel₀ hvol.ne'],
       by rw [barycenter_smul hL_pos.ne', hbar, smul_zero],
       isotropicConstant K, hL_pos, by rw [covarianceOp_smul hL_pos.ne', hcov]⟩⟩

/-- Bounded-set version of `Convex.isIsotropic_smul_isotropicConstant_of_isProbIsotropic`. -/
theorem isIsotropic_smul_isotropicConstant_of_isProbIsotropic_of_isBounded {K : Set E}
    (hn : 0 < Module.finrank ℝ E) (hKb : Bornology.IsBounded K) (hK : IsProbIsotropic K) :
    volume.real K = ((isotropicConstant K) ^ Module.finrank ℝ E)⁻¹ ∧
      IsIsotropic (isotropicConstant K • K) := by
  obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : E)
  exact isIsotropic_smul_isotropicConstant_of_isProbIsotropic hn
    (((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) R)).mono_set hR) hK

/-- **Existence of probabilistic isotropic position**: for every bounded set `K ⊆ E` with nonempty
interior in positive dimension, there exists `T : E ≃ₗ[ℝ] E` such that
`T '' ((-barycenter K) +ᵥ K)` is probabilistically isotropic. -/
theorem exists_affineEquiv_isProbIsotropic {K : Set E} (hn : 0 < Module.finrank ℝ E)
    (hK : Bornology.IsBounded K) (hint : (interior K).Nonempty) :
    ∃ T : E ≃ₗ[ℝ] E, IsProbIsotropic (T '' ((-barycenter K) +ᵥ K)) := by
  obtain ⟨T₀, hT₀⟩ := exists_affineEquiv_isIsotropic hn hK hint
  obtain ⟨R₀, hR₀⟩ := (hK.vadd (-barycenter K)).subset_closedBall (0 : E)
  have hK' : Bornology.IsBounded (T₀ '' ((-barycenter K) +ᵥ K)) :=
    ((isCompact_closedBall (0 : E) R₀).image
      T₀.toContinuousLinearEquiv.continuous).isBounded.subset (image_mono hR₀)
  obtain ⟨R, hR⟩ := hK'.subset_closedBall (0 : E)
  have hcb := isCompact_closedBall (0 : E) R
  have hfin' : volume (T₀ '' ((-barycenter K) +ᵥ K)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hR) hcb.measure_lt_top).ne
  have hsq' : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (T₀ '' ((-barycenter K) +ᵥ K)) :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hcb).mono_set hR
  have hL_pos := hT₀.isotropicConstant_pos hn hfin' hsq'
  let S : E ≃ₗ[ℝ] E :=
    LinearEquiv.smulOfNeZero ℝ E (isotropicConstant (T₀ '' ((-barycenter K) +ᵥ K)))⁻¹
      (inv_ne_zero hL_pos.ne')
  refine ⟨T₀.trans S, ?_⟩
  have himg : ((T₀.trans S : E ≃ₗ[ℝ] E) : E → E) '' ((-barycenter K) +ᵥ K) =
      (isotropicConstant (T₀ '' ((-barycenter K) +ᵥ K)))⁻¹ • (T₀ '' ((-barycenter K) +ᵥ K)) := by
    ext y; simp [S, mem_smul_set, mem_image]
  rw [himg]
  exact (isProbIsotropic_smul_inv_isotropicConstant_of_isIsotropic hn hfin' hsq' hT₀).1

/-- Affine-equivalence form of `Convex.exists_affineEquiv_isProbIsotropic` for convex bodies. -/
theorem exists_affineEquiv_isProbIsotropic_of_convex {K : Set E} (hn : 0 < Module.finrank ℝ E)
    (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) (hvol : 0 < volume.real K) :
    ∃ e : E ≃ᵃ[ℝ] E, IsProbIsotropic (e '' K) := by
  have hpos : (0 : ℝ≥0∞) < volume K := (ENNReal.toReal_pos_iff.mp hvol).1
  have hint := (hKc.addHaar_pos_iff_interior_nonempty (μ := (volume : Measure E))).mp hpos
  obtain ⟨T, hT⟩ := exists_affineEquiv_isProbIsotropic hn hKb hint
  refine ⟨(AffineEquiv.constVAdd ℝ E (-barycenter K)).trans T.toAffineEquiv, ?_⟩
  have hsub : (((AffineEquiv.constVAdd ℝ E (-barycenter K)).trans T.toAffineEquiv : E ≃ᵃ[ℝ] E) :
      E → E) '' K = T '' ((-barycenter K) +ᵥ K) := by
    ext y; simp [mem_image, mem_vadd_set, vadd_eq_add]
  rwa [hsub]

/-- **Interior-origin containment for centered convex bodies**: if $K \subseteq E$ is compact,
convex, has nonempty interior, and satisfies $b(K) = 0$, then $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_of_barycenter_eq_zero {K : Set E} (hKc : Convex ℝ K)
    (hKcomp : IsCompact K) (hint : (interior K).Nonempty) (hbar : barycenter K = 0) :
    (0 : E) ∈ interior K := by
  by_contra h0
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hKc.interior isOpen_interior h0
  have hf_pos : ∀ y ∈ interior K, 0 < f y := fun y hy ↦ by simpa using hf y hy
  have hnull : volume (K \ interior K) = 0 :=
    measure_mono_null (show K \ interior K ⊆ frontier K from fun _ hx ↦ ⟨subset_closure hx.1, hx.2⟩)
      (hKc.addHaar_frontier volume)
  have hvol_pos : 0 < volume.real K := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)).ne'
    hKcomp.measure_lt_top.ne
  have hf_int : IntegrableOn (fun x : E ↦ f x) K :=
    f.continuous.continuousOn.integrableOn_compact hKcomp
  have hf_zero : ∫ x in K, f x = 0 := by
    have h1 := congrArg f hbar
    have hid : IntegrableOn (fun x : E ↦ x) K :=
      continuous_id.continuousOn.integrableOn_compact hKcomp
    rw [barycenter_def, map_smul, map_zero, smul_eq_mul, mul_eq_zero, inv_eq_zero,
      (f.integral_comp_comm hid).symm] at h1
    exact h1.resolve_left hvol_pos.ne'
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter (isOpen_lt continuous_const
    f.continuous)) x₀ ⟨hx₀, half_lt_self (hf_pos x₀ hx₀)⟩
  have hsub : Metric.ball x₀ r ⊆ K := fun y hy ↦ interior_subset (hball hy).1
  have hbv : 0 < volume.real (Metric.ball x₀ r) := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hr⟩).ne'
    Metric.isBounded_ball.measure_lt_top.ne
  have hge_ball : (f x₀ / 2) * volume.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, f x := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (hf_int.mono_set hsub) measurableSet_ball fun y hy ↦ (hball hy).2.le
  have hnonneg_ae : ∀ᵐ x ∂(volume.restrict K), 0 ≤ f x := by
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull),
      ae_restrict_mem hKcomp.isClosed.measurableSet] with x h1 h2
    exact (hf_pos x (by by_contra hni; exact h1 ⟨h2, hni⟩)).le
  have hmono := setIntegral_mono_set hf_int hnonneg_ae (Eventually.of_forall hsub)
  linarith [mul_pos (half_pos (hf_pos x₀ hx₀)) hbv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma closedBall_zero_eq_smul {r : ℝ} (hr : 0 < r) :
    Metric.closedBall (0 : E) r = r • Metric.closedBall (0 : E) 1 := by
  ext x; simp only [Metric.mem_closedBall, dist_zero_right, mem_smul_set]
  exact ⟨fun hx ↦ ⟨r⁻¹ • x, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]; linarith,
    by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩,
    fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith⟩

private lemma unitBall_volume_le_gaussian (hn : 0 < Module.finrank ℝ E) :
    volume.real (Metric.closedBall (0 : E) 1) ≤
      (2 * Real.pi * Real.exp 1 / Module.finrank ℝ E) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hn
  have hmeas : (stdGaussian E) (Metric.closedBall 0 (Real.sqrt d)) ≤ 1 := by
    simpa using measure_mono (μ := stdGaussian E) (subset_univ (Metric.closedBall 0 (Real.sqrt d)))
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    withDensity_apply _ Metric.isClosed_closedBall.measurableSet] at hmeas
  set c₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2)
  have hlow : ENNReal.ofReal c₀ * volume (Metric.closedBall (0 : E) (Real.sqrt d)) ≤ 1 := by
    calc ENNReal.ofReal c₀ * volume (Metric.closedBall (0 : E) (Real.sqrt d))
        = ∫⁻ _ in Metric.closedBall (0 : E) (Real.sqrt d), ENNReal.ofReal c₀ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Metric.closedBall (0 : E) (Real.sqrt d),
            ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
          refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
          have hx' : ‖x‖ ≤ Real.sqrt d := by simpa [Metric.mem_closedBall] using hx
          have hnx : ‖x‖ ^ 2 ≤ d :=
            (pow_le_pow_left₀ (norm_nonneg _) hx' 2).trans_eq (Real.sq_sqrt hd_pos.le)
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg (by positivity) _))
      _ ≤ 1 := hmeas
  have hreal : c₀ * (Real.sqrt d ^ d * volume.real (Metric.closedBall (0 : E) 1)) ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one,
      ← Measure.real, closedBall_zero_eq_smul (Real.sqrt_pos.mpr hd_pos),
      volume_real_smul_of_pos (Real.sqrt_pos.mpr hd_pos)] at h1
    exact h1
  have hfac : c₀ * Real.sqrt d ^ d = ((2 * Real.pi * Real.exp 1 / d) ^ ((d : ℝ) / 2))⁻¹ := by
    have hsd : Real.sqrt d ^ d = (d : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; ring_nf
    have hexp : Real.exp (-(d : ℝ) / 2) = (Real.exp 1) ^ (-(d : ℝ) / 2) := by
      rw [← Real.exp_mul, one_mul]
    rw [show c₀ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) / 2) from rfl,
      hsd, hexp, ← Real.mul_rpow (by positivity) (Real.exp_pos 1).le,
      Real.div_rpow (by positivity) hd_pos.le, inv_div,
      show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      mul_comm, ← div_eq_mul_inv]
  rw [← mul_assoc, hfac, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _), mul_one] at hreal
  exact hreal

/-- **Explicit universal lower bound on the isotropic constant**: for every compact set
$K \subseteq E$ with nonempty interior in positive dimension (in particular every convex body),
$L_K \ge (4 \sqrt{\pi e})^{-1}$. -/
theorem inv_four_sqrt_pi_exp_le_isotropicConstant {K : Set E} (hn : 0 < Module.finrank ℝ E)
    (hKcomp : IsCompact K) (hint : (interior K).Nonempty) :
    (4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ ≤ isotropicConstant K := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hn
  obtain ⟨T, hT⟩ := exists_affineEquiv_isIsotropic hn hKcomp.isBounded hint
  set K' : Set E := T '' ((-barycenter K) +ᵥ K)
  have hL_eq : isotropicConstant K' = isotropicConstant K := by
    rw [isotropicConstant_image_linearEquiv, isotropicConstant_vadd]
  have hK'comp : IsCompact K' := (hKcomp.vadd _).image T.toContinuousLinearEquiv.continuous
  have hK'm : MeasurableSet K' := hK'comp.isClosed.measurableSet
  have hK'fin : volume K' ≠ ⊤ := hK'comp.measure_lt_top.ne
  have hK'sq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K' :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK'comp
  have hmoment : ∫ x in K', ‖x‖ ^ 2 = (d : ℝ) * (isotropicConstant K') ^ 2 := by
    let b := stdOrthonormalBasis ℝ E
    calc ∫ x in K', ‖x‖ ^ 2 = ∫ x in K', ∑ i : Fin d, ⟪x, b i⟫ ^ 2 := by
          congr 1; ext x; simpa [real_inner_comm] using (b.sum_sq_inner_right x).symm
      _ = ∑ i : Fin d, ∫ x in K', ⟪x, b i⟫ ^ 2 := integral_finsetSum _ fun i _ ↦
          ((continuous_id.inner continuous_const).pow 2).continuousOn.integrableOn_compact hK'comp
      _ = ∑ _i : Fin d, (isotropicConstant K') ^ 2 := Finset.sum_congr rfl fun i _ ↦
          hT.setIntegral_inner_sq_eq_isotropicConstant_sq hn hK'fin hK'sq (b.orthonormal.1 i)
      _ = (d : ℝ) * (isotropicConstant K') ^ 2 := by simp
  set B₁ : Set E := Metric.closedBall 0 1
  have hB₁_pos : 0 < volume.real B₁ := ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  set R : ℝ := (volume.real B₁) ^ (-(1 : ℝ) / d)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hB₁_pos _
  set B : Set E := Metric.closedBall 0 R
  have hBcomp : IsCompact B := isCompact_closedBall (0 : E) R
  have hBsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) B :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hBcomp
  have hvolB : volume.real B = 1 := by
    rw [show B = Metric.closedBall 0 R from rfl, closedBall_zero_eq_smul hR_pos,
      volume_real_smul_of_pos hR_pos, ← Real.rpow_natCast R,
      show R = (volume.real B₁) ^ (-(1 : ℝ) / d) from rfl, ← Real.rpow_mul hB₁_pos.le,
      show -(1 : ℝ) / d * d = -1 by field_simp [hd_pos.ne'], Real.rpow_neg_one,
      inv_mul_cancel₀ hB₁_pos.ne']
  have hRsq : d / (2 * Real.pi * Real.exp 1) ≤ R ^ 2 := by
    have h1 := Real.rpow_le_rpow hB₁_pos.le (unitBall_volume_le_gaussian (E := E) hn)
      (by positivity : (0 : ℝ) ≤ 2 / d)
    rw [← Real.rpow_mul (by positivity),
      show ((d : ℝ) / 2) * (2 / d) = 1 by field_simp [hd_pos.ne'], Real.rpow_one] at h1
    have hR2 : R ^ 2 = ((volume.real B₁) ^ (2 / (d : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast R 2, show R = (volume.real B₁) ^ (-(1 : ℝ) / d) from rfl,
        ← Real.rpow_mul hB₁_pos.le, show -(1 : ℝ) / d * ((2 : ℕ) : ℝ) = -(2 / (d : ℝ)) by
          push_cast; ring, Real.rpow_neg hB₁_pos.le]
    rw [hR2, le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hB₁_pos _), inv_div]; exact h1
  have hbathtub : ∫ x in B, ‖x‖ ^ 2 ≤ ∫ x in K', ‖x‖ ^ 2 := by
    let g : E → ℝ := fun x ↦ ‖x‖ ^ 2 - R ^ 2
    have hgB : IntegrableOn g B := hBsq.sub (integrableOn_const hBcomp.measure_lt_top.ne)
    have hgK' : IntegrableOn g K' := hK'sq.sub (integrableOn_const hK'fin)
    have hsplitB : ∫ x in B, g x = (∫ x in B ∩ K', g x) + ∫ x in B \ K', g x := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (Metric.isClosed_closedBall.measurableSet.diff hK'm)
        (hgB.mono_set inter_subset_left) (hgB.mono_set sdiff_subset), inter_union_sdiff]
    have hsplitK' : ∫ x in K', g x = (∫ x in K' ∩ B, g x) + ∫ x in K' \ B, g x := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hK'm.diff Metric.isClosed_closedBall.measurableSet)
        (hgK'.mono_set inter_subset_left) (hgK'.mono_set sdiff_subset), inter_union_sdiff]
    have hle0 : ∫ x in B \ K', g x ≤ 0 := setIntegral_nonpos
      (Metric.isClosed_closedBall.measurableSet.diff hK'm) fun x hx ↦ sub_nonpos.mpr
        (pow_le_pow_left₀ (norm_nonneg _) (by simpa [B, Metric.mem_closedBall] using hx.1) 2)
    have hge0 : 0 ≤ ∫ x in K' \ B, g x := setIntegral_nonneg
      (hK'm.diff Metric.isClosed_closedBall.measurableSet) fun x hx ↦ sub_nonneg.mpr
        (pow_le_pow_left₀ hR_pos.le (by simpa [B, Metric.mem_closedBall] using hx.2 : R < ‖x‖).le 2)
    have hsubB : ∫ x in B, g x = (∫ x in B, ‖x‖ ^ 2) - R ^ 2 := by
      rw [integral_sub hBsq (integrableOn_const hBcomp.measure_lt_top.ne),
        setIntegral_const, smul_eq_mul, hvolB, one_mul]
    have hsubK' : ∫ x in K', g x = (∫ x in K', ‖x‖ ^ 2) - R ^ 2 := by
      rw [integral_sub hK'sq (integrableOn_const hK'fin), setIntegral_const, smul_eq_mul, hT.1,
        one_mul]
    rw [inter_comm K' B] at hsplitK'; linarith
  have hshell : R ^ 2 / 8 ≤ ∫ x in B, ‖x‖ ^ 2 := by
    set S := B \ Metric.closedBall 0 (R / 2)
    have hSm : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.diff
      Metric.isClosed_closedBall.measurableSet
    have hSfin : volume S ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono sdiff_subset) hBcomp.measure_lt_top).ne
    have hvolS : 1 / 2 ≤ volume.real S := by
      have hunion := measureReal_union (μ := (volume : Measure E)) disjoint_sdiff_self_right hSm
        (isCompact_closedBall (0 : E) (R / 2)).measure_lt_top.ne hSfin
      rw [union_sdiff_cancel (Metric.closedBall_subset_closedBall (by linarith)), hvolB] at hunion
      have hhalf : volume.real (Metric.closedBall (0 : E) (R / 2)) = (2 : ℝ)⁻¹ ^ d := by
        rw [closedBall_zero_eq_smul (half_pos hR_pos), volume_real_smul_of_pos (half_pos hR_pos),
          div_eq_mul_inv, mul_pow, mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ d), ← mul_assoc,
          ← volume_real_smul_of_pos hR_pos, ← closedBall_zero_eq_smul hR_pos,
          show Metric.closedBall (0 : E) R = B from rfl, hvolB, one_mul]
      have hpow_le : (2 : ℝ)⁻¹ ^ d ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hn
      linarith
    have hge : (R / 2) ^ 2 * volume.real S ≤ ∫ x in S, ‖x‖ ^ 2 := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const hSfin) (hBsq.mono_set sdiff_subset) hSm
        fun x hx ↦ pow_le_pow_left₀ (half_pos hR_pos).le
          (by simpa [Metric.mem_closedBall] using hx.2 : R / 2 < ‖x‖).le 2
    have hmono := setIntegral_mono_set hBsq (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (show S ⊆ B from sdiff_subset))
    nlinarith [sq_nonneg R]
  have hsq_bound : ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹) ^ 2 ≤ (isotropicConstant K) ^ 2 := by
    have h1 : (d : ℝ) / (16 * Real.pi * Real.exp 1) ≤ (d : ℝ) * (isotropicConstant K) ^ 2 := by
      rw [← hL_eq, ← hmoment, show (d : ℝ) / (16 * Real.pi * Real.exp 1) =
        (d / (2 * Real.pi * Real.exp 1)) / 8 by ring]; linarith
    have h2 : 1 / (16 * Real.pi * Real.exp 1) ≤ (isotropicConstant K) ^ 2 :=
      (mul_le_mul_iff_right₀ hd_pos).mp (by rwa [← mul_div_assoc, mul_one])
    have h3 : ((4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹) ^ 2 = 1 / (16 * Real.pi * Real.exp 1) := by
      rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity), one_div]; ring
    linarith
  nlinarith [isotropicConstant_nonneg K,
    show (0 : ℝ) < (4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹ by positivity]

/-- **Universal lower bound on the isotropic constant**: there exists a dimension-free constant
$c_0 > 0$ such that $c_0 \le L_K$ for every compact body $K \subseteq E$ with nonempty interior in
any positive-dimensional real inner product space $E$. -/
theorem exists_pos_le_isotropicConstant :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      0 < Module.finrank ℝ E → ∀ {K : Set E}, IsCompact K → (interior K).Nonempty →
        c₀ ≤ isotropicConstant K :=
  ⟨(4 * Real.sqrt (Real.pi * Real.exp 1))⁻¹, by positivity,
    fun {_} _ _ _ _ _ hn {_} hKc hint ↦ inv_four_sqrt_pi_exp_le_isotropicConstant hn hKc hint⟩

/-- Positive witness: $[-\sqrt{3}, \sqrt{3}] \subset \mathbb{R}$ is probabilistically isotropic. -/
theorem isProbIsotropic_Icc_neg_sqrt_three_sqrt_three :
    IsProbIsotropic (Icc (-Real.sqrt 3) (Real.sqrt 3)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : -Real.sqrt 3 < Real.sqrt 3 := by linarith
  refine ⟨by rw [Real.volume_real_Icc_of_le hlt.le]; linarith,
    isCompact_Icc.measure_lt_top.ne,
    by rw [barycenter_Icc hlt]; ring,
    by rw [covarianceOp_Icc hlt,
      show (Real.sqrt 3 - -Real.sqrt 3) ^ 2 / 12 = 1 by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith, one_smul]⟩

/-- Negative witness: $[0, 1] \subset \mathbb{R}$ is not probabilistically isotropic. -/
theorem not_isProbIsotropic_Icc_zero_one : ¬ IsProbIsotropic (Icc (0 : ℝ) 1) := by
  intro h; have hb := h.2.2.1; rw [barycenter_Icc (zero_lt_one' ℝ)] at hb; norm_num at hb

/-- Negative witness: $[-1, 1] \subset \mathbb{R}$ is not probabilistically isotropic. -/
theorem not_isProbIsotropic_Icc_neg_one_one : ¬ IsProbIsotropic (Icc (-1 : ℝ) 1) := by
  intro h; have hc := congrArg (fun f : ℝ →ₗ[ℝ] ℝ ↦ f 1) h.2.2.2
  rw [covarianceOp_Icc (by norm_num : (-1 : ℝ) < 1)] at hc; norm_num at hc

end ProbIsotropic

/-! ### 2. Uniform Measure on a Convex Body -/

section UniformBodyMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **uniform probability measure** $\mu_K = |K|^{-1} \mathrm{vol}|_K$ on $K \subseteq E$. -/
def uniformBodyMeasure (K : Set E) : Measure E := (volume K)⁻¹ • volume.restrict K

/-- Definitional unfolding of `Convex.uniformBodyMeasure`. -/
theorem uniformBodyMeasure_def (K : Set E) :
    uniformBodyMeasure K = (volume K)⁻¹ • volume.restrict K := rfl

/-- `Convex.uniformBodyMeasure K` is a probability measure whenever $0 < |K| < \infty$. -/
theorem isProbabilityMeasure_uniformBodyMeasure {K : Set E}
    (hvol0 : volume K ≠ 0) (hvolTop : volume K ≠ ⊤) :
    IsProbabilityMeasure (uniformBodyMeasure K) :=
  ⟨by rw [uniformBodyMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hvol0 hvolTop]⟩

/-- Integration against `Convex.uniformBodyMeasure K` equals normalized set integration. -/
theorem integral_uniformBodyMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (g : E → F) :
    ∫ x, g x ∂(uniformBodyMeasure K) = (volume.real K)⁻¹ • ∫ x in K, g x := by
  rw [uniformBodyMeasure_def, integral_smul_measure, ENNReal.toReal_inv, Measure.real]

end UniformBodyMeasure
end Convex

/-! ### 3. Hilbert--Schmidt Norm for Linear Endomorphisms -/

namespace LinearMap
section HilbertSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **squared Hilbert--Schmidt norm** $\|A\|_{\mathrm{HS}}^2 = \mathrm{tr}(A^* A)$. -/
def hsNormSq (A : E →ₗ[ℝ] E) : ℝ := LinearMap.trace ℝ E (LinearMap.adjoint A ∘ₗ A)

/-- Definitional unfolding of `LinearMap.hsNormSq`. -/
theorem hsNormSq_def (A : E →ₗ[ℝ] E) :
    A.hsNormSq = LinearMap.trace ℝ E (LinearMap.adjoint A ∘ₗ A) := rfl

/-- Orthonormal basis expansion $\|A\|_{\mathrm{HS}}^2 = \sum_i \|A b_i\|^2$. -/
theorem hsNormSq_eq_sum_sq_basis {ι : Type*} [Fintype ι] (A : E →ₗ[ℝ] E)
    (b : OrthonormalBasis ι ℝ E) : A.hsNormSq = ∑ i, ‖A (b i)‖ ^ 2 :=
  A.trace_adjoint_comp_self_eq_sum_norm_apply_sq b

/-- The squared Hilbert--Schmidt norm is nonnegative. -/
theorem hsNormSq_nonneg (A : E →ₗ[ℝ] E) : 0 ≤ A.hsNormSq := by
  rw [A.hsNormSq_eq_sum_sq_basis (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem hsNormSq_zero : (0 : E →ₗ[ℝ] E).hsNormSq = 0 := by simp [hsNormSq_def]

@[simp, grind =] theorem hsNormSq_id :
    (LinearMap.id : E →ₗ[ℝ] E).hsNormSq = Module.finrank ℝ E := by simp [hsNormSq_def]

@[simp, grind =] theorem hsNormSq_smul (c : ℝ) (A : E →ₗ[ℝ] E) :
    (c • A).hsNormSq = c ^ 2 * A.hsNormSq := by
  rw [hsNormSq_def, hsNormSq_def, map_smulₛₗ, starRingEnd_apply, star_trivial, smul_comp,
    comp_smul, smul_smul, ← sq, map_smul, smul_eq_mul]

@[simp, grind =] theorem hsNormSq_adjoint (A : E →ₗ[ℝ] E) :
    (LinearMap.adjoint A).hsNormSq = A.hsNormSq := by
  rw [hsNormSq_def, hsNormSq_def, LinearMap.adjoint_adjoint, LinearMap.trace_comp_comm']

@[simp, grind =] theorem hsNormSq_eq_zero_iff (A : E →ₗ[ℝ] E) : A.hsNormSq = 0 ↔ A = 0 := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨fun h ↦ b.toBasis.ext fun i ↦ ?_, fun h ↦ h ▸ hsNormSq_zero⟩
  rw [A.hsNormSq_eq_sum_sq_basis b,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  simpa using h i (Finset.mem_univ i)

/-- For a symmetric endomorphism $A$, $\|A\|_{\mathrm{HS}}^2 = \mathrm{tr}(A^2)$. -/
theorem hsNormSq_of_isSymmetric {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) :
    A.hsNormSq = LinearMap.trace ℝ E (A ∘ₗ A) := by rw [hsNormSq_def, hA.adjoint_eq]

end HilbertSchmidt
end LinearMap

/-! ### 4. Log-Concave Probability Measures and Borell Exponential Tail Decay -/

namespace MeasureTheory

section LogConcaveMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measure $\mu$ on a finite-dimensional real inner product space $E$ is a **log-concave
probability measure** if it is a probability measure admitting a measurable log-concave density
$f \colon E \to [0, \infty]$ with respect to Lebesgue measure. -/
def IsLogConcaveMeasure (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ f : E → ℝ≥0∞, Measurable f ∧ TauCeti.LogConcave f ∧ μ = volume.withDensity f

/-- Definitional unfolding of `MeasureTheory.IsLogConcaveMeasure`. -/
theorem isLogConcaveMeasure_def (μ : Measure E) :
    IsLogConcaveMeasure μ ↔
      IsProbabilityMeasure μ ∧
        ∃ f : E → ℝ≥0∞, Measurable f ∧ TauCeti.LogConcave f ∧ μ = volume.withDensity f := Iff.rfl

theorem IsLogConcaveMeasure.isProbabilityMeasure {μ : Measure E} (hμ : IsLogConcaveMeasure μ) :
    IsProbabilityMeasure μ := hμ.1

private lemma exists_pos_level_ball {f : E → ℝ≥0∞} (hflc : TauCeti.LogConcave f)
    (h1 : ∫⁻ x, f x = 1) :
    ∃ (x₀ : E) (r c : ℝ), 0 < r ∧ 0 < c ∧
      Metric.closedBall x₀ r ⊆ {x | ENNReal.ofReal c ≤ f x} := by
  have hpos : ∃ n : ℕ, 0 < volume {x | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) ≤ f x} := by
    by_contra hall; push Not at hall
    have hnull : volume {x | 0 < f x} = 0 := by
      refine measure_mono_null (fun x hx ↦ mem_iUnion.mpr ?_)
        (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n))
      rcases eq_or_ne (f x) ⊤ with htop | hne
      · exact ⟨0, by simp [htop]⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos (pos_iff_ne_zero.mp hx) hne)
        refine ⟨n, ?_⟩
        change ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ≤ f x
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hn.le)
    have hae : f =ᵐ[volume] 0 :=
      (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun x hx ↦ by simpa [pos_iff_ne_zero] using hx
    exact one_ne_zero (h1.symm.trans (by rw [lintegral_congr_ae hae]; simp))
  obtain ⟨n, hn⟩ := hpos
  obtain ⟨x₀, hx₀⟩ :=
    ((hflc.convex_ge _).addHaar_pos_iff_interior_nonempty (μ := (volume : Measure E))).mp hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  exact ⟨x₀, ε / 2, ((n : ℝ) + 1)⁻¹, half_pos hε, by positivity,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)⟩

private lemma cone_density_le {f : E → ℝ≥0∞} (hflc : TauCeti.LogConcave f)
    {x₀ x : E} {r c t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hball : Metric.closedBall x₀ r ⊆ {y | ENNReal.ofReal c ≤ f y})
    {U : Set E} (hU : (fun y : E ↦ (1 - t) • y + t • x) '' Metric.closedBall x₀ r ⊆ U) :
    ENNReal.ofReal c ^ (1 - t) * f x ^ t *
      (ENNReal.ofReal ((1 - t) ^ Module.finrank ℝ E) * volume (Metric.closedBall x₀ r)) ≤
      (volume.withDensity f) U := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  set K : Set E := (fun y : E ↦ (1 - t) • y + t • x) '' Metric.closedBall x₀ r
  have hKm : MeasurableSet K :=
    ((isCompact_closedBall x₀ r).image (by fun_prop)).isClosed.measurableSet
  have hvolK : volume K =
      ENNReal.ofReal ((1 - t) ^ Module.finrank ℝ E) * volume (Metric.closedBall x₀ r) := by
    have hK_eq : K = (t • x) +ᵥ ((1 - t) • Metric.closedBall x₀ r) := by
      ext z; simp only [K, mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
      exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨(1 - t) • y, ⟨y, hy, rfl⟩, by rw [add_comm]; exact hz⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, by rw [add_comm]; exact hz⟩⟩
    rw [hK_eq, measure_vadd, Measure.addHaar_smul, abs_of_pos (pow_pos h1t _)]
  have hpt : ∀ z ∈ K, ENNReal.ofReal c ^ (1 - t) * f x ^ t ≤ f z := by
    rintro z ⟨y, hy, rfl⟩
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (hball hy) h1t.le) le_rfl).trans
      (hflc.rpow_mul_rpow_le (x := y) (y := x) h1t.le ht0.le (by ring))
  calc ENNReal.ofReal c ^ (1 - t) * f x ^ t *
        (ENNReal.ofReal ((1 - t) ^ Module.finrank ℝ E) * volume (Metric.closedBall x₀ r))
      = ∫⁻ _ in K, (ENNReal.ofReal c ^ (1 - t) * f x ^ t) := by rw [setLIntegral_const, hvolK]
    _ ≤ ∫⁻ z in K, f z := setLIntegral_mono' hKm hpt
    _ = (volume.withDensity f) K := (withDensity_apply f hKm).symm
    _ ≤ (volume.withDensity f) U := measure_mono hU

/-- **Borell's exponential tail decay for log-concave densities**: every log-concave probability
density $f \colon E \to [0, \infty]$ satisfies $f(x) \le A \exp(-B \|x - x_0\|)$ for some
$x_0 \in E$ and $A, B > 0$. -/
theorem IsLogConcaveMeasure.exists_exp_decay_density {μ : Measure E} {f : E → ℝ≥0∞}
    (hprob : IsProbabilityMeasure μ) (hflc : TauCeti.LogConcave f)
    (hμf : μ = volume.withDensity f) :
    ∃ (x₀ : E) (A B : ℝ), 0 < A ∧ 0 < B ∧
      ∀ x : E, f x ≤ ENNReal.ofReal (A * Real.exp (-B * ‖x - x₀‖)) := by
  have h1 : ∫⁻ x, f x = 1 := by
    have hu := hprob.measure_univ
    rwa [hμf, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at hu
  obtain ⟨x₀, r, c, hr, hc, hball⟩ := exists_pos_level_ball hflc h1
  set V₀ : ℝ≥0∞ := volume (Metric.closedBall x₀ r)
  have hV₀_pos : 0 < V₀ := (Metric.isOpen_ball.measure_pos volume
    ⟨x₀, Metric.mem_ball_self hr⟩).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hV₀_top : V₀ ≠ ⊤ := (isCompact_closedBall x₀ r).measure_lt_top.ne
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d) * V₀
  have hα_pos : 0 < α := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hV₀_pos.ne'
  have hα_top : α ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₀_top
  have hglobal : ∀ x : E, f x ≤ ENNReal.ofReal (1 / (c * α.toReal ^ 2)) := fun x ↦ by
    have hcone := cone_density_le hflc (x := x) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      hball (U := univ) (subset_univ _)
    rw [← hμf, hprob.measure_univ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div] at hcone
    have hle1 : f x ^ (2⁻¹ : ℝ) ≤ (ENNReal.ofReal c ^ (2⁻¹ : ℝ) * α)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le]; simpa [mul_assoc, mul_left_comm, mul_comm, α, d] using hcone
    have hsq := ENNReal.rpow_le_rpow hle1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.inv_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ← ENNReal.ofReal_toReal hα_top, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (by norm_num), Real.rpow_two, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_inv_of_pos (mul_pos hc (sq_pos_of_pos (ENNReal.toReal_pos hα_pos.ne'
        hα_top)))] at hsq
    simpa [one_div] using hsq
  set ε₀ : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * ENNReal.ofReal c * α
  have hε₀_pos : 0 < ε₀ := ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (by norm_num)).ne' (ENNReal.ofReal_pos.mpr hc).ne').ne' hα_pos.ne'
  have htend : Tendsto (fun k : ℕ ↦ μ (Metric.closedBall x₀ (k : ℝ))ᶜ) atTop (𝓝 0) := by
    have hInter : ⋂ k : ℕ, (Metric.closedBall x₀ (k : ℝ))ᶜ = ∅ := by
      ext y; simp only [mem_iInter, mem_compl_iff, Metric.mem_closedBall, not_le,
        mem_empty_iff_false, iff_false, not_forall, not_lt]; exact exists_nat_ge (dist y x₀)
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun k : ℕ ↦ (Metric.closedBall x₀ (k : ℝ))ᶜ)
      (fun k ↦ Metric.isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
      (fun _ _ hij ↦ compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr
        hij))) ⟨0, measure_ne_top μ _⟩
    simpa [hInter, Function.comp_def] using ht
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε₀_pos)).exists
  set R : ℝ := max (4 * r) (2 * (k : ℝ))
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htail : μ (Metric.closedBall x₀ (R / 2))ᶜ ≤ ε₀ := (measure_mono (compl_subset_compl.mpr
    (Metric.closedBall_subset_closedBall (by linarith [le_max_right (4 * r) (2 * (k : ℝ))])))).trans
    hk.le
  set B : ℝ := Real.log 2 / R
  have hB : 0 < B := div_pos (Real.log_pos one_lt_two) hR_pos
  have htail_bound : ∀ x : E, 2 * R ≤ ‖x - x₀‖ →
      f x ≤ ENNReal.ofReal (c * Real.exp (-B * ‖x - x₀‖)) := fun x hx ↦ by
    have hxn : 0 < ‖x - x₀‖ := by linarith
    set t : ℝ := R / ‖x - x₀‖
    have ht0 : 0 < t := div_pos hR_pos hxn
    have ht_half : t ≤ 1 / 2 := (div_le_iff₀ hxn).mpr (by linarith)
    have hU : (fun y : E ↦ (1 - t) • y + t • x) '' Metric.closedBall x₀ r ⊆
        (Metric.closedBall x₀ (R / 2))ᶜ := by
      rintro z ⟨y, hy, rfl⟩
      rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
      have hdecomp : (1 - t) • y + t • x - x₀ = (1 - t) • (y - x₀) + t • (x - x₀) := by module
      have h1 : ‖t • (x - x₀)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]; exact div_mul_cancel₀ R hxn.ne'
      have h2 : ‖(1 - t) • (y - x₀)‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have hyr : ‖y - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        nlinarith [norm_nonneg (y - x₀)]
      have htri := norm_sub_norm_le (t • (x - x₀)) (-((1 - t) • (y - x₀)))
      rw [sub_neg_eq_add, add_comm, norm_neg, ← hdecomp, h1] at htri
      linarith [le_max_left (4 * r) (2 * (k : ℝ))]
    have hcone : ENNReal.ofReal c ^ (1 - t) * f x ^ t *
        (ENNReal.ofReal ((1 - t) ^ d) * V₀) ≤ ε₀ :=
      (cone_density_le hflc (x := x) ht0 (by linarith) hball hU).trans (hμf ▸ htail)
    have hstep1 : ENNReal.ofReal c ^ (1 - t) * f x ^ t * α ≤ ε₀ :=
      (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) (by linarith : (2 : ℝ)⁻¹ ≤ 1 - t) d)) le_rfl)).trans
        hcone
    have hstep2 : ENNReal.ofReal c ^ (1 - t) * f x ^ t ≤
        ENNReal.ofReal c ^ (1 - t) * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal c ^ t) := by
      have h' : ENNReal.ofReal c ^ (1 - t) * f x ^ t ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal c :=
        (ENNReal.mul_le_mul_iff_left hα_pos.ne' hα_top).mp hstep1
      refine h'.trans_eq ?_
      rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) ht0.le, sub_add_cancel,
        ENNReal.rpow_one]
    have hstep3 := (ENNReal.mul_le_mul_iff_right
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)).mp hstep2
    have hstep4 := ENNReal.rpow_le_rpow hstep3 (inv_nonneg.mpr ht0.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ ht0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr ht0.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ ht0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (inv_nonneg.mpr ht0.le),
      ← ENNReal.ofReal_mul (by positivity)] at hstep4
    refine hstep4.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [mul_comm, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    congr 2; simp only [B, t, inv_div]; ring
  set M : ℝ := 1 / (c * α.toReal ^ 2)
  set A : ℝ := max c (M * Real.exp (B * (2 * R)))
  refine ⟨x₀, A, B, lt_of_lt_of_le hc (le_max_left _ _), hB, fun x ↦ ?_⟩
  by_cases hx : 2 * R ≤ ‖x - x₀‖
  · exact (htail_bound x hx).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)))
  · push Not at hx
    refine (hglobal x).trans (ENNReal.ofReal_le_ofReal ?_)
    calc M = M * Real.exp (B * (2 * R)) * Real.exp (-B * (2 * R)) := by
          rw [mul_assoc, ← Real.exp_add, show B * (2 * R) + -B * (2 * R) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ A * Real.exp (-B * ‖x - x₀‖) := mul_le_mul (le_max_right _ _)
          (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)
          (lt_of_lt_of_le hc (le_max_left _ _)).le

/-- Every polynomial moment of the norm is integrable under a log-concave probability measure. -/
theorem IsLogConcaveMeasure.integrable_norm_pow {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    (p : ℕ) : Integrable (fun x : E ↦ ‖x‖ ^ p) μ := by
  obtain ⟨hprob, f, hf, hflc, hμf⟩ := hμ
  obtain ⟨x₀, A, B, _, hB, hbound⟩ := IsLogConcaveMeasure.exists_exp_decay_density hprob hflc hμf
  rw [hμf, integrable_withDensity_iff_integrable_smul₀' hf.aemeasurable
    (ae_of_all _ fun x ↦ (hbound x).trans_lt ENNReal.ofReal_lt_top)]
  set C₀ : ℝ := A * (2 ^ p * (‖x₀‖ ^ p + (p.factorial : ℝ) / (B / 2) ^ p))
  have hdom : Integrable (fun x : E ↦ C₀ * Real.exp (-(B / 2 * ‖x - x₀‖))) volume :=
    ((TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) (half_pos hB)).comp_sub_right
      x₀).const_mul C₀
  refine hdom.mono' (hf.ennreal_toReal.aestronglyMeasurable.smul
    (continuous_norm.pow p).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) p)]
  have hf_le : (f x).toReal ≤ A * Real.exp (-B * ‖x - x₀‖) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound x)
  have hnorm_le : ‖x‖ ^ p ≤ 2 ^ p * (‖x₀‖ ^ p + ‖x - x₀‖ ^ p) := by
    have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by simpa [add_comm] using norm_le_norm_sub_add x x₀
    have hmax : ‖x‖ ≤ 2 * max ‖x₀‖ ‖x - x₀‖ := by
      linarith [le_max_left ‖x₀‖ ‖x - x₀‖, le_max_right ‖x₀‖ ‖x - x₀‖]
    calc ‖x‖ ^ p ≤ (2 * max ‖x₀‖ ‖x - x₀‖) ^ p := pow_le_pow_left₀ (norm_nonneg _) hmax p
      _ = 2 ^ p * (max ‖x₀‖ ‖x - x₀‖) ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (‖x₀‖ ^ p + ‖x - x₀‖ ^ p) := mul_le_mul_of_nonneg_left (by
        rcases le_total ‖x₀‖ ‖x - x₀‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg x₀) p]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (x - x₀)) p]) (by positivity)
  have hexp_pow : ‖x - x₀‖ ^ p * Real.exp (-(B / 2 * ‖x - x₀‖)) ≤
      (p.factorial : ℝ) / (B / 2) ^ p := by
    have h1 := Real.pow_div_factorial_le_exp (B / 2 * ‖x - x₀‖) (by positivity) p
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))] at h1
    rw [le_div_iff₀ (pow_pos (half_pos hB) p), Real.exp_neg, ← div_eq_mul_inv,
      div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hexp_split : Real.exp (-B * ‖x - x₀‖) =
      Real.exp (-(B / 2 * ‖x - x₀‖)) * Real.exp (-(B / 2 * ‖x - x₀‖)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_le1 : Real.exp (-(B / 2 * ‖x - x₀‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (x - x₀)])
  calc (f x).toReal * ‖x‖ ^ p
      ≤ A * Real.exp (-B * ‖x - x₀‖) * (2 ^ p * (‖x₀‖ ^ p + ‖x - x₀‖ ^ p)) :=
        mul_le_mul hf_le hnorm_le (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = A * 2 ^ p * (‖x₀‖ ^ p * Real.exp (-(B / 2 * ‖x - x₀‖)) +
          ‖x - x₀‖ ^ p * Real.exp (-(B / 2 * ‖x - x₀‖))) *
          Real.exp (-(B / 2 * ‖x - x₀‖)) := by rw [hexp_split]; ring
    _ ≤ C₀ * Real.exp (-(B / 2 * ‖x - x₀‖)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        rw [show C₀ = A * 2 ^ p * (‖x₀‖ ^ p + (p.factorial : ℝ) / (B / 2) ^ p) by
          simp only [C₀]; ring]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hexp_le1) hexp_pow) (by positivity)

/-- Every log-concave probability measure has finite $L^p$ moment of the identity for all
$p \in \mathbb{N}$. -/
theorem IsLogConcaveMeasure.memLp_id_nat {μ : Measure E} (hμ : IsLogConcaveMeasure μ) (p : ℕ) :
    MemLp (id : E → E) p μ := by
  have := hμ.isProbabilityMeasure
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using memLp_zero_iff.mpr ⟨aestronglyMeasurable_id, measure_lt_top μ _⟩
  · rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (Nat.cast_ne_zero.mpr hp)
      (ENNReal.natCast_ne_top p)]
    simpa [ENNReal.toReal_natCast, Real.rpow_natCast] using hμ.integrable_norm_pow p

/-- The identity is integrable under every log-concave probability measure. -/
theorem IsLogConcaveMeasure.integrable_id {μ : Measure E} (hμ : IsLogConcaveMeasure μ) :
    Integrable (id : E → E) μ := by
  have := hμ.isProbabilityMeasure
  exact (show MemLp (id : E → E) 1 μ by simpa using hμ.memLp_id_nat 1).integrable le_rfl

/-- Pushforward of a log-concave probability measure by an invertible affine map is log-concave. -/
theorem IsLogConcaveMeasure.map_affine {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    (T : E ≃L[ℝ] E) (c : E) : IsLogConcaveMeasure (μ.map (fun x ↦ c + T x)) := by
  obtain ⟨hprob, f, hf, hflc, hμf⟩ := hμ
  have hmeas : Measurable (fun x : E ↦ c + T x) := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob, ?_⟩
  let r : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (T : E →ₗ[ℝ] E))⁻¹|
  refine ⟨fun y ↦ r * f (T.symm (y - c)), by fun_prop, ?_, ?_⟩
  · refine (TauCeti.logConcave_const r).mul (TauCeti.logConcave_def.mpr fun x y a b ha hb hab ↦ ?_)
    have haff : T.symm (a • x + b • y - c) = a • T.symm (x - c) + b • T.symm (y - c) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [haff]; exact hflc.rpow_mul_rpow_le ha hb hab
  · rw [hμf, Measure.map_affine_withDensity volume T c f]

/-- Pushforward of a log-concave probability measure by a linear equivalence is log-concave. -/
theorem IsLogConcaveMeasure.map_linearEquiv {μ : Measure E} (hμ : IsLogConcaveMeasure μ)
    (T : E ≃ₗ[ℝ] E) : IsLogConcaveMeasure (μ.map T) := by
  simpa using hμ.map_affine T.toContinuousLinearEquiv 0

/-- Translation preserves log-concave probability measures. -/
theorem IsLogConcaveMeasure.map_add_left {μ : Measure E} (hμ : IsLogConcaveMeasure μ) (c : E) :
    IsLogConcaveMeasure (μ.map (fun x ↦ c + x)) := by
  simpa using hμ.map_affine (ContinuousLinearEquiv.refl ℝ E) c

/-- The normalized uniform measure `(volume K)⁻¹ • volume.restrict K` on any convex set `K ⊆ E`
with `0 < volume K` and `volume K ≠ ⊤` is a log-concave probability measure. -/
theorem isLogConcaveMeasure_uniform {K : Set E} (hKc : Convex ℝ K)
    (hvol0 : 0 < volume K) (hvolTop : volume K ≠ ⊤) :
    IsLogConcaveMeasure ((volume K)⁻¹ • volume.restrict K) := by
  have hprob : IsProbabilityMeasure ((volume K)⁻¹ • volume.restrict K) :=
    ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol0.ne' hvolTop]⟩
  have hnull : NullMeasurableSet K volume := hKc.nullMeasurableSet volume
  have hdiff_null : volume (closure K \ K) = 0 :=
    measure_mono_null (show closure K \ K ⊆ frontier K from
      fun _ hx ↦ ⟨hx.1, fun hi ↦ hx.2 (interior_subset hi)⟩) (hKc.addHaar_frontier volume)
  have hae : ((closure K).indicator fun _ ↦ (volume K)⁻¹) =ᵐ[volume]
      K.indicator fun _ ↦ (volume K)⁻¹ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdiff_null] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK, subset_closure hxK]
    · simp [hxK, show x ∉ closure K from fun hc ↦ hx ⟨hc, hxK⟩]
  have hdens : (volume K)⁻¹ • volume.restrict K =
      volume.withDensity ((closure K).indicator fun _ ↦ (volume K)⁻¹) := by
    rw [withDensity_congr_ae hae]
    ext s hs
    rw [smul_apply, Measure.restrict_apply hs, smul_eq_mul, withDensity_apply _ hs,
      ← lintegral_indicator hs]
    have hind : s.indicator (K.indicator fun _ : E ↦ (volume K)⁻¹) =
        (s ∩ K).indicator fun _ : E ↦ (volume K)⁻¹ := by
      ext x; by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ K <;> simp [h1, h2]
    rw [hind, lintegral_indicator_const₀ (hs.nullMeasurableSet.inter hnull), mul_comm]
  exact ⟨hprob, (closure K).indicator fun _ ↦ (volume K)⁻¹,
    measurable_const.indicator isClosed_closure.measurableSet,
    hKc.closure.logConcave_indicator _, hdens⟩

/-- The uniform measure `Convex.uniformBodyMeasure K` on a compact convex body with nonempty
interior is log-concave. -/
theorem _root_.Convex.isLogConcaveMeasure_uniformBodyMeasure {K : Set E} (hKc : Convex ℝ K)
    (hKcomp : IsCompact K) (hKint : (interior K).Nonempty) :
    IsLogConcaveMeasure (Convex.uniformBodyMeasure K) :=
  isLogConcaveMeasure_uniform hKc
    ((isOpen_interior.measure_pos volume hKint).trans_le (measure_mono interior_subset))
    hKcomp.measure_lt_top.ne

/-- Negative witness: on a nontrivial space, a Dirac point mass is not a log-concave probability
measure. -/
theorem not_isLogConcaveMeasure_dirac [Nontrivial E] (x₀ : E) :
    ¬ IsLogConcaveMeasure (Measure.dirac x₀) := by
  rintro ⟨_, f, _, _, hμ⟩
  have h1 : (Measure.dirac x₀) {x₀} = 1 := by simp
  rw [hμ, withDensity_apply f (measurableSet_singleton x₀),
    Measure.restrict_eq_zero.mpr (measure_singleton x₀), lintegral_zero_measure] at h1
  exact zero_ne_one h1

end LogConcaveMeasure

/-- Positive witness: `stdGaussian E` is a log-concave probability measure. -/
theorem isLogConcaveMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsLogConcaveMeasure (stdGaussian E) := by
  refine ⟨inferInstance, fun x ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2)),
    by fun_prop, ?_, TauCeti.Probability.stdGaussian_eq_withDensity_norm E⟩
  have h1 : (fun x : E ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2))) =
      (fun _ : E ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))) *
      (fun x : E ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
    ext x; rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 3; ring
  rw [h1]
  exact (TauCeti.logConcave_const _).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

/-- Every nondegenerate multivariate Gaussian measure (with positive-definite covariance) is
log-concave. -/
theorem isLogConcaveMeasure_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsLogConcaveMeasure (multivariateGaussian m S) := by
  have hdetR : (CFC.sqrt S).det ≠ 0 := by
    rw [show (CFC.sqrt S).det = Real.sqrt S.det by simpa using hS.posSemidef.det_sqrt]
    exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) =
      fun x ↦ m + Matrix.toEuclideanCLE (CFC.sqrt S) hdetR x :=
    funext fun x ↦ by rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLE_apply]
  rw [multivariateGaussian, hfun]
  exact (isLogConcaveMeasure_stdGaussian _).map_affine (Matrix.toEuclideanCLE (CFC.sqrt S) hdetR) m

end MeasureTheory
