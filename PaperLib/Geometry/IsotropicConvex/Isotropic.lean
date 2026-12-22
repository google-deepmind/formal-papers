module

public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Barycenters, Covariance Operators, Isotropic Position, and Regular Simplices

Coordinate-free, choice-free theory of barycenters, covariance operators, isotropic constants $L_K$,
isotropic position, regular simplices, and the (under standard Lean axioms) statement of Bourgain's
slicing conjecture
on finite-dimensional real inner product spaces $E$.

## Main declarations

- **Barycenter**: `Convex.barycenter`, `Convex.barycenter_vadd`,
  `Convex.barycenter_image_linearEquiv`, `Convex.barycenter_eq_zero_of_neg_eq`.
- **Covariance operator**: `Convex.covarianceOp`, `Convex.covarianceOp_isSymmetric`,
  `Convex.inner_covarianceOp_self_nonneg`, `Convex.covarianceOp_det_nonneg`,
  `Convex.inner_covarianceOp_self_pos`, `Convex.covarianceOp_det_pos`, `Convex.covarianceOp_vadd`,
  `Convex.covarianceOp_image_linearEquiv`, `Convex.covarianceOp_eq_smul_id_iff`.
- **Isotropic constant & position**: `Convex.isotropicConstant`, `Convex.isotropicConstant_vadd`,
  `Convex.isotropicConstant_image_linearEquiv`, `Convex.isotropicConstant_image_affineEquiv`,
  `Convex.isotropicConstant_sq_of_forall_inner_sq_eq`, `Convex.IsIsotropic`,
  `Convex.isIsotropic_iff_covarianceOp`, `Convex.IsIsotropic.isotropicConstant_eq`,
  `Convex.exists_affineEquiv_isIsotropic`, `Convex.isLinearIsometry_of_isIsotropic_image`.
- **Simplices**: `Convex.barycenter_closedSimplex`, `Convex.covarianceOp_closedSimplex`,
  `Convex.IsRegularSimplex`, `Convex.isIsotropic_iff_isRegularSimplex_of_isSimplex`,
  `Convex.isRegularSimplex_of_isSimplex_of_isIsotropic`, `Convex.isIsotropic_of_isRegularSimplex`,
  `Convex.exists_isRegularSimplex_and_isIsotropic`.
- **Bourgain's slicing conjecture** ((under standard Lean axioms) `Prop`):
  `Convex.BourgainSlicingConjecture`,
  `Convex.SymmetricBourgainSlicingConjecture`, `Convex.bourgainSlicingConjecture_iff_isIsotropic`,
  `Convex.symmetricBourgainSlicingConjecture_of_bourgainSlicingConjecture`.
- **Witnesses**: `Convex.barycenter_Icc`, `Convex.covarianceOp_Icc`, `Convex.isotropicConstant_Icc`,
  `Convex.isIsotropic_Icc_neg_half_half`, `Convex.isRegularSimplex_Icc`,
  `Convex.not_isIsotropic_Icc_zero_one`, `Convex.not_isIsotropic_Icc_neg_one_one`,
  `Convex.not_isRegularSimplex_empty`, `Convex.not_isRegularSimplex_fullSimplex_two`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

section Helpers

private lemma det_adjoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose]; simp

private lemma map_restrict_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (K : Set α) :
    Measure.map e (μ.restrict K) = (Measure.map e μ).restrict (e '' K) := by
  ext s hs
  rw [e.map_apply, Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs,
    show e ⁻¹' s ∩ K = e ⁻¹' (s ∩ e '' K) by ext; simp, ← e.map_apply]

private lemma det_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E ≃ₗ[ℝ] E) : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable abbrev toMeasEquiv (T : E ≃ₗ[ℝ] E) : E ≃ᵐ E :=
  T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma map_restrict_vadd (a : E) (K : Set E) :
    Measure.map (fun x : E ↦ a + x) (volume.restrict K) = volume.restrict (a +ᵥ K) := by
  have h1 : (fun x : E ↦ a + x) = (Homeomorph.addLeft a).toMeasurableEquiv := rfl
  rw [h1, map_restrict_image]
  change (Measure.map (fun x : E ↦ a + x) volume).restrict (a +ᵥ K) = volume.restrict (a +ᵥ K)
  rw [(measurePreserving_add_left volume a).map_eq]

private lemma setIntegral_vadd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) (K : Set E) (f : E → F) : ∫ x in a +ᵥ K, f x = ∫ x in K, f (a + x) := by
  rw [← map_restrict_vadd a K]
  exact (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding.integral_map f

private lemma integrableOn_vadd_iff {F : Type*} [NormedAddCommGroup F]
    (a : E) (K : Set E) (f : E → F) :
    IntegrableOn f (a +ᵥ K) ↔ IntegrableOn (fun x ↦ f (a + x)) K := by
  rw [IntegrableOn, ← map_restrict_vadd a K]
  exact (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding.integrable_map_iff

private lemma volume_real_vadd (a : E) (K : Set E) : volume.real (a +ᵥ K) = volume.real K := by
  simp [Measure.real]

private lemma map_restrict_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    Measure.map T (volume.restrict K) =
      ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • volume.restrict (T '' K) := by
  rw [show (T : E → E) = toMeasEquiv T from rfl, map_restrict_image,
    show (toMeasEquiv T : E → E) = T.toLinearMap from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E)) (det_ne_zero T),
    Measure.restrict_smul]

private lemma setIntegral_image_linearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃ₗ[ℝ] E) (K : Set E) (f : E → F) :
    ∫ x in T '' K, f x = |LinearMap.det T.toLinearMap| • ∫ x in K, f (T x) := by
  have h1 := (toMeasEquiv T).measurableEmbedding.integral_map (μ := volume.restrict K) f
  rw [show (toMeasEquiv T : E → E) = T from rfl, map_restrict_linearEquiv, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h1
  simpa [smul_smul, mul_inv_cancel₀ (abs_pos.mpr (det_ne_zero T)).ne'] using
    congrArg (|LinearMap.det T.toLinearMap| • ·) h1

private lemma integrableOn_image_linearEquiv_iff {F : Type*} [NormedAddCommGroup F]
    (T : E ≃ₗ[ℝ] E) (K : Set E) (f : E → F) :
    IntegrableOn f (T '' K) ↔ IntegrableOn (fun x ↦ f (T x)) K := by
  have hc0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (det_ne_zero T)))).ne'
  have h1 := (toMeasEquiv T).measurableEmbedding.integrable_map_iff (μ := volume.restrict K)
    (g := f)
  rwa [show (toMeasEquiv T : E → E) = T from rfl, map_restrict_linearEquiv,
    integrable_smul_measure hc0 ENNReal.ofReal_ne_top] at h1

private lemma volume_real_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    volume.real (T '' K) = |LinearMap.det T.toLinearMap| * volume.real K := by
  rw [Measure.real, Measure.real,
    show volume (T '' K) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume K from
      Measure.addHaar_image_linearMap volume T.toLinearMap K,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma volume_image_linearEquiv_ne_top_iff (T : E ≃ₗ[ℝ] E) (K : Set E) :
    volume (T '' K) ≠ ⊤ ↔ volume K ≠ ⊤ := by
  rw [show volume (T '' K) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume K from
      Measure.addHaar_image_linearMap volume T.toLinearMap K]
  have hp := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (det_ne_zero T))).ne'
  exact ⟨fun h hK ↦ h (by rw [hK, ENNReal.mul_top hp]), ENNReal.mul_ne_top ENNReal.ofReal_ne_top⟩

private lemma integrableOn_id_of_norm_sq {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) : IntegrableOn (fun x : E ↦ x) K :=
  Integrable.mono' ((integrableOn_const (C := (1 : ℝ)) hfin).add hsq)
    continuous_id.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      change ‖x‖ ≤ (1 : ℝ) + ‖x‖ ^ 2; nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x])

private lemma integrableOn_rankOne_of_norm_sq {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (c u : E) :
    IntegrableOn (fun x : E ↦ ⟪x - c, u⟫ • (x - c)) K := by
  refine Integrable.mono' (((hsq.const_mul 2).add (integrableOn_const (C := 2 * ‖c‖ ^ 2) hfin))
      |>.const_mul ‖u‖) (((continuous_id.sub continuous_const).inner continuous_const).smul
      (continuous_id.sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (x - c) u) (norm_nonneg (x - c))
  have := norm_sub_le x c
  have h2 : ‖x - c‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖c‖), norm_nonneg (x - c), norm_nonneg x, norm_nonneg c]
  exact (by linarith : |⟪x - c, u⟫| * ‖x - c‖ ≤ ‖u‖ * ‖x - c‖ ^ 2).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg u))

private lemma integrableOn_norm_sq_of_isBounded {K : Set E} (hK : Bornology.IsBounded K) :
    volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E); have hcb := isCompact_closedBall (0 : E) R
  exact ⟨(lt_of_le_of_lt (measure_mono hR) hcb.measure_lt_top).ne,
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact hcb).mono_set hR⟩

private lemma integrableOn_norm_sq_vadd_of {K : Set E} (hfin : volume K ≠ ⊤) (a : E)
    (h : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (a +ᵥ K) := by
  rw [integrableOn_vadd_iff]
  refine Integrable.mono' ((integrableOn_const (C := 2 * ‖a‖ ^ 2) hfin).add (h.const_mul 2))
    ((continuous_const.add continuous_id).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; change ‖a + x‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖x‖ ^ 2
  have := norm_add_le a x
  nlinarith [sq_nonneg (‖a‖ - ‖x‖), norm_nonneg (a + x), norm_nonneg a, norm_nonneg x]

private lemma integrableOn_norm_sq_vadd_iff {K : Set E} (hfin : volume K ≠ ⊤) (a : E) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (a +ᵥ K) ↔ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K :=
  ⟨fun h ↦ by simpa [vadd_vadd] using integrableOn_norm_sq_vadd_of (by simpa using hfin) (-a) h,
    integrableOn_norm_sq_vadd_of hfin a⟩

private lemma integrableOn_norm_sq_image_of (T : E ≃ₗ[ℝ] E) {K : Set E}
    (h : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (T '' K) := by
  rw [integrableOn_image_linearEquiv_iff]; let TL : E ≃L[ℝ] E := T.toContinuousLinearEquiv
  refine Integrable.mono' (h.const_mul (‖(TL : E →L[ℝ] E)‖ ^ 2))
    (TL.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖T x‖ ≤ ‖(TL : E →L[ℝ] E)‖ * ‖x‖ := TL.toContinuousLinearMap.le_opNorm x
  nlinarith [norm_nonneg x, norm_nonneg (T x), norm_nonneg (TL : E →L[ℝ] E)]

private lemma integrableOn_norm_sq_image_linearEquiv_iff (T : E ≃ₗ[ℝ] E) (K : Set E) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (T '' K) ↔ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K :=
  ⟨fun h ↦ by simpa [Set.image_image] using integrableOn_norm_sq_image_of T.symm h,
    integrableOn_norm_sq_image_of T⟩

private lemma volume_real_pos_of_nonempty_interior {K : Set E} (hfin : volume K ≠ ⊤)
    (hint : (interior K).Nonempty) : 0 < volume.real K :=
  ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos volume hint)
    (measure_mono interior_subset)).ne' hfin

end Helpers

/-! ### 1. Barycenter -/

section Barycenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **barycenter** (centroid) of `K ⊆ E`: `(volume.real K)⁻¹ • ∫ x in K, x`. -/
noncomputable def barycenter (K : Set E) : E := (volume.real K)⁻¹ • ∫ x in K, x

/-- Definitional unfolding lemma for `Convex.barycenter`. -/
theorem barycenter_def (K : Set E) : barycenter K = (volume.real K)⁻¹ • ∫ x in K, x := rfl

/-- The barycenter of the empty set is `0`. -/
@[simp, grind =] theorem barycenter_empty : barycenter (∅ : Set E) = 0 := by simp [barycenter]

/-- Translation equivariance of `Convex.barycenter`. -/
theorem barycenter_vadd {K : Set E} (hvol : 0 < volume.real K)
    (hint : IntegrableOn (fun x : E ↦ x) K) (a : E) : barycenter (a +ᵥ K) = a + barycenter K := by
  have hfin : volume K ≠ ⊤ := fun ht ↦ by simp [Measure.real, ht] at hvol
  rw [barycenter, barycenter, volume_real_vadd, setIntegral_vadd,
    integral_add (integrableOn_const hfin) hint, setIntegral_const, smul_add, smul_smul,
    inv_mul_cancel₀ hvol.ne', one_smul]

/-- Translation equivariance of `Convex.barycenter` for bounded sets with nonempty interior. -/
theorem barycenter_vadd_of_isBounded {K : Set E} (hK : Bornology.IsBounded K)
    (hint : (interior K).Nonempty) (a : E) : barycenter (a +ᵥ K) = a + barycenter K :=
  let ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isBounded hK
  barycenter_vadd (volume_real_pos_of_nonempty_interior hfin hint)
    (integrableOn_id_of_norm_sq hfin hsq) a

/-- Translation equivariance of `Convex.barycenter` for compact sets with nonempty interior. -/
theorem barycenter_vadd_of_isCompact {K : Set E} (hK : IsCompact K)
    (hint : (interior K).Nonempty) (a : E) : barycenter (a +ᵥ K) = a + barycenter K :=
  barycenter_vadd_of_isBounded hK.isBounded hint a

/-- Translating `K` by `-barycenter K` places its barycenter at the origin. -/
theorem barycenter_vadd_neg_barycenter {K : Set E} (hvol : 0 < volume.real K)
    (hint : IntegrableOn (fun x : E ↦ x) K) : barycenter ((-barycenter K) +ᵥ K) = 0 := by
  rw [barycenter_vadd hvol hint, neg_add_cancel]

/-- Unconditional linear equivariance of `Convex.barycenter` under any `T : E ≃ₗ[ℝ] E`. -/
theorem barycenter_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    barycenter (T '' K) = T (barycenter K) := by
  rw [barycenter, barycenter, volume_real_image_linearEquiv, setIntegral_image_linearEquiv,
    show ∫ x in K, T x = T (∫ x in K, x) by
      by_cases hi : IntegrableOn (fun x : E ↦ x) K
      · exact T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
      · have hTi : ¬ IntegrableOn (fun x : E ↦ T x) K := fun hT ↦ hi <| by
          simpa [IntegrableOn] using
            T.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hT
        rw [integral_undef hTi, integral_undef hi, map_zero],
    mul_inv, smul_smul, map_smul]; congr 1
  field_simp [(abs_pos.mpr (det_ne_zero T)).ne']

/-- Nonzero scaling equivariance of `Convex.barycenter`. -/
theorem barycenter_smul {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    barycenter (r • K) = r • barycenter K := by
  simpa [show (LinearEquiv.smulOfNeZero ℝ E r hr : E → E) '' K = r • K by ext; simp [mem_smul_set]]
    using barycenter_image_linearEquiv (LinearEquiv.smulOfNeZero ℝ E r hr) K

/-- Reflection equivariance of `Convex.barycenter`. -/
@[simp] theorem barycenter_neg (K : Set E) : barycenter (-K) = -barycenter K := by
  simpa using barycenter_smul (r := (-1 : ℝ)) (by norm_num) K

/-- Every centrally symmetric set (`-K = K`) has barycenter `0`. -/
theorem barycenter_eq_zero_of_neg_eq {K : Set E} (hsym : -K = K) : barycenter K = 0 := by
  have h : -barycenter K = barycenter K := by rw [← barycenter_neg, hsym]
  exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _ :
    (2 : ℝ) • barycenter K = 0)).resolve_left (by norm_num)

end Barycenter

/-! ### 2. Covariance operator -/

section CovarianceOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **covariance operator** of $K \subseteq E$:
$u \mapsto |K|^{-1} \int_K \langle x - b(K), u\rangle (x - b(K))\,dx$ when $|K| < \infty$ and
$x \mapsto \|x\|^2$ is integrable on $K$, and `0` otherwise so linearity holds unconditionally. -/
noncomputable def covarianceOp (K : Set E) : E →ₗ[ℝ] E := by
  classical
  exact if h : volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K then
    { toFun := fun u ↦ (volume.real K)⁻¹ • ∫ x in K, ⟪x - barycenter K, u⟫ • (x - barycenter K)
      map_add' := fun u v ↦ by
        simp_rw [inner_add_right, add_smul]
        rw [integral_add (integrableOn_rankOne_of_norm_sq h.1 h.2 (barycenter K) u)
          (integrableOn_rankOne_of_norm_sq h.1 h.2 (barycenter K) v), smul_add]
      map_smul' := fun r u ↦ by
        simp_rw [inner_smul_right, mul_smul]; rw [integral_smul, RingHom.id_apply, smul_comm] }
  else 0

/-- Evaluation formula for `Convex.covarianceOp` under finite volume and $L^2$ integrability. -/
theorem covarianceOp_apply {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (u : E) : covarianceOp K u =
      (volume.real K)⁻¹ • ∫ x in K, ⟪x - barycenter K, u⟫ • (x - barycenter K) := by
  classical
  simp [covarianceOp, hfin, hsq]

private lemma covarianceOp_eq_zero_of_not {K : Set E}
    (h : ¬ (volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K)) : covarianceOp K = 0 := by
  classical
  simp [covarianceOp, h]

/-- Evaluation formula for `Convex.covarianceOp` on any bounded set `K`. -/
theorem covarianceOp_apply_of_isBounded {K : Set E} (hK : Bornology.IsBounded K) (u : E) :
    covarianceOp K u = (volume.real K)⁻¹ • ∫ x in K, ⟪x - barycenter K, u⟫ • (x - barycenter K) :=
  let ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isBounded hK; covarianceOp_apply hfin hsq u

/-- Evaluation formula for `Convex.covarianceOp` on any compact set `K`. -/
theorem covarianceOp_apply_of_isCompact {K : Set E} (hK : IsCompact K) (u : E) :
    covarianceOp K u = (volume.real K)⁻¹ • ∫ x in K, ⟪x - barycenter K, u⟫ • (x - barycenter K) :=
  covarianceOp_apply_of_isBounded hK.isBounded u

/-- The covariance operator of the empty set is `0`. -/
@[simp, grind =] theorem covarianceOp_empty : covarianceOp (∅ : Set E) = 0 := by
  ext u; rw [covarianceOp_apply_of_isBounded Bornology.isBounded_empty]; simp

/-- Bilinear pairing formula for `Convex.covarianceOp`. -/
theorem inner_covarianceOp_apply {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (u v : E) : ⟪covarianceOp K u, v⟫ =
      (volume.real K)⁻¹ * ∫ x in K, ⟪x - barycenter K, u⟫ * ⟪x - barycenter K, v⟫ := by
  rw [covarianceOp_apply hfin hsq, inner_smul_left]; simp only [conj_trivial]; congr 1
  have hcomm := (InnerProductSpace.toDual ℝ E v).integral_comp_comm
    (integrableOn_rankOne_of_norm_sq hfin hsq (barycenter K) u)
  rw [real_inner_comm, show ⟪v, ∫ x in K, ⟪x - barycenter K, u⟫ • (x - barycenter K)⟫ =
    ∫ x in K, ⟪v, ⟪x - barycenter K, u⟫ • (x - barycenter K)⟫ from hcomm.symm]
  congr 1; ext x; rw [inner_smul_right, real_inner_comm v]

/-- Diagonal pairing formula for `Convex.covarianceOp`. -/
theorem inner_covarianceOp_self {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (u : E) :
    ⟪covarianceOp K u, u⟫ = (volume.real K)⁻¹ * ∫ x in K, ⟪x - barycenter K, u⟫ ^ 2 := by
  simpa [sq] using inner_covarianceOp_apply hfin hsq u u

/-- The covariance operator is unconditionally symmetric. -/
theorem covarianceOp_isSymmetric (K : Set E) : (covarianceOp K).IsSymmetric := fun u v ↦ by
  by_cases h : volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K
  · rw [inner_covarianceOp_apply h.1 h.2 u v, real_inner_comm,
      inner_covarianceOp_apply h.1 h.2 v u]; congr 1; congr 1; ext; ring
  · simp [covarianceOp_eq_zero_of_not h]

/-- The covariance operator is unconditionally positive semidefinite. -/
theorem inner_covarianceOp_self_nonneg (K : Set E) (u : E) : 0 ≤ ⟪covarianceOp K u, u⟫ := by
  by_cases h : volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K
  · rw [inner_covarianceOp_self h.1 h.2]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ sq_nonneg _))
  · simp [covarianceOp_eq_zero_of_not h]

private lemma eigenvalue_eq_inner (K : Set E) (i : Fin (Module.finrank ℝ E)) :
    (covarianceOp_isSymmetric K).eigenvalues rfl i =
      ⟪covarianceOp K ((covarianceOp_isSymmetric K).eigenvectorBasis rfl i),
        (covarianceOp_isSymmetric K).eigenvectorBasis rfl i⟫ := by
  have hsym := covarianceOp_isSymmetric K
  rw [hsym.apply_eigenvectorBasis rfl i, inner_smul_left, real_inner_self_eq_norm_sq,
    (hsym.eigenvectorBasis rfl).orthonormal.1 i]; simp

private lemma det_covarianceOp_eq_prod_inner (K : Set E) :
    LinearMap.det (covarianceOp K) = ∏ i : Fin (Module.finrank ℝ E),
      ⟪covarianceOp K ((covarianceOp_isSymmetric K).eigenvectorBasis rfl i),
        (covarianceOp_isSymmetric K).eigenvectorBasis rfl i⟫ := by
  have hsym := covarianceOp_isSymmetric K
  rw [← LinearMap.det_toMatrix (hsym.eigenvectorBasis rfl).toBasis,
    hsym.toMatrix_eigenvectorBasis rfl, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ eigenvalue_eq_inner K i

/-- The determinant of `Convex.covarianceOp` is unconditionally nonnegative. -/
theorem covarianceOp_det_nonneg (K : Set E) : 0 ≤ LinearMap.det (covarianceOp K) := by
  rw [det_covarianceOp_eq_prod_inner]
  exact Finset.prod_nonneg fun _ _ ↦ inner_covarianceOp_self_nonneg K _

/-- Strict positivity of `u ↦ ⟪covarianceOp K u, u⟫` on nonzero vectors when `K` has finite
volume, square-norm integrability, and nonempty interior. -/
theorem inner_covarianceOp_self_pos {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hint : (interior K).Nonempty)
    {u : E} (hu : u ≠ 0) : 0 < ⟪covarianceOp K u, u⟫ := by
  rw [inner_covarianceOp_self hfin hsq]
  refine mul_pos (inv_pos.mpr (volume_real_pos_of_nonempty_interior hfin hint)) ?_
  obtain ⟨x₀, hx₀⟩ := hint; obtain ⟨r, hr, hsub₀⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨z, hzb, hzp⟩ : ∃ z ∈ Metric.ball x₀ r, 0 < ⟪z - barycenter K, u⟫ ^ 2 := by
    by_cases h0 : ⟪x₀ - barycenter K, u⟫ = 0
    · let w : E := (r / 2 / ‖u‖) • u
      refine ⟨x₀ + w, ?_, sq_pos_of_ne_zero ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]; field_simp [hun.ne']; linarith
      · rw [show x₀ + w - barycenter K = (x₀ - barycenter K) + w by abel, inner_add_left, h0,
          zero_add, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]; positivity
    · exact ⟨x₀, Metric.mem_ball_self hr, sq_pos_of_ne_zero h0⟩
  have hc : Continuous (fun x : E ↦ ⟪x - barycenter K, u⟫ ^ 2) :=
    ((continuous_id.sub continuous_const).inner continuous_const).pow 2
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hzb)
      ((isOpen_lt continuous_const hc).mem_nhds (by linarith : ⟪z - barycenter K, u⟫ ^ 2 / 2 < _))
  have hsub : Metric.ball z δ ⊆ K := fun _ hy ↦ interior_subset (hsub₀ (hδs hy).1)
  have hf : IntegrableOn (fun x : E ↦ ⟪x - barycenter K, u⟫ ^ 2) K :=
    ((InnerProductSpace.toDual ℝ E u).integrable_comp
      (integrableOn_rankOne_of_norm_sq hfin hsq (barycenter K) u)).congr (ae_of_all _ fun x ↦ by
        change ⟪u, ⟪x - barycenter K, u⟫ • (x - barycenter K)⟫ = ⟪x - barycenter K, u⟫ ^ 2
        rw [inner_smul_right, real_inner_comm u, sq])
  have hbf : volume (Metric.ball z δ) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hbv : 0 < volume.real (Metric.ball z δ) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨z, Metric.mem_ball_self hδ⟩).ne' hbf
  refine lt_of_lt_of_le (mul_pos (half_pos hzp) hbv) <| le_trans ?_
    (setIntegral_mono_set hf (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ fun _ hx ↦ hsub hx))
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const hbf) (hf.mono_set hsub) measurableSet_ball
    fun _ hy ↦ (hδs hy).2.le

/-- Strict positivity of `LinearMap.det (covarianceOp K)` under nonempty interior. -/
theorem covarianceOp_det_pos {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hint : (interior K).Nonempty) :
    0 < LinearMap.det (covarianceOp K) := by
  rw [det_covarianceOp_eq_prod_inner]
  refine Finset.prod_pos fun i _ ↦ inner_covarianceOp_self_pos hfin hsq hint fun h0 ↦ ?_
  have h1 := ((covarianceOp_isSymmetric K).eigenvectorBasis rfl).orthonormal.1 i
  rw [h0, norm_zero] at h1; exact zero_ne_one h1

/-- Unconditional translation invariance of `Convex.covarianceOp`. -/
theorem covarianceOp_vadd (a : E) (K : Set E) : covarianceOp (a +ᵥ K) = covarianceOp K := by
  by_cases h : volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K
  · have h' : volume (a +ᵥ K) ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (a +ᵥ K) :=
      ⟨by simpa using h.1, (integrableOn_norm_sq_vadd_iff h.1 a).mpr h.2⟩
    ext u; rw [covarianceOp_apply h'.1 h'.2, covarianceOp_apply h.1 h.2, volume_real_vadd]
    by_cases hv : volume.real K = 0; · simp [hv]
    · rw [setIntegral_vadd, barycenter_vadd (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv))
        (integrableOn_id_of_norm_sq h.1 h.2) a]; congr 1; congr 1; ext; simp
  · exact (covarianceOp_eq_zero_of_not fun ⟨h1, h2⟩ ↦
      have h1' : volume K ≠ ⊤ := by simpa using h1
      h ⟨h1', (integrableOn_norm_sq_vadd_iff h1' a).mp h2⟩).trans
      (covarianceOp_eq_zero_of_not h).symm

/-- Linear equivariance: `covarianceOp (T '' K) = T ∘ₗ covarianceOp K ∘ₗ T.adjoint`. -/
theorem covarianceOp_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    covarianceOp (T '' K) =
      T.toLinearMap ∘ₗ covarianceOp K ∘ₗ LinearMap.adjoint T.toLinearMap := by
  by_cases h : volume K ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K
  · have h' : volume (T '' K) ≠ ⊤ ∧ IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) (T '' K) :=
      ⟨(volume_image_linearEquiv_ne_top_iff T K).mpr h.1,
        (integrableOn_norm_sq_image_linearEquiv_iff T K).mpr h.2⟩
    ext u; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [covarianceOp_apply h'.1 h'.2, covarianceOp_apply h.1 h.2,
      volume_real_image_linearEquiv, setIntegral_image_linearEquiv, barycenter_image_linearEquiv]
    simp_rw [show ∀ x, ⟪T x - T (barycenter K), u⟫ • (T x - T (barycenter K)) =
      T.toContinuousLinearEquiv.toContinuousLinearMap
        (⟪x - barycenter K, LinearMap.adjoint T.toLinearMap u⟫ • (x - barycenter K)) from
      fun x ↦ by rw [← map_sub, LinearMap.adjoint_inner_right T.toLinearMap, map_smul]; rfl]
    rw [T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
        (integrableOn_rankOne_of_norm_sq h.1 h.2 _ _), mul_inv, smul_smul]; change
      (|LinearMap.det T.toLinearMap|⁻¹ * (volume.real K)⁻¹ * |LinearMap.det T.toLinearMap|) •
        T _ = T ((volume.real K)⁻¹ • _)
    rw [map_smul]; congr 1
    field_simp [(abs_pos.mpr (det_ne_zero T)).ne']
  · rw [covarianceOp_eq_zero_of_not h, covarianceOp_eq_zero_of_not fun ⟨h1, h2⟩ ↦
      h ⟨(volume_image_linearEquiv_ne_top_iff T K).mp h1,
        (integrableOn_norm_sq_image_linearEquiv_iff T K).mp h2⟩]; simp

/-- Nonzero scaling equivariance of `Convex.covarianceOp`. -/
theorem covarianceOp_smul {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    covarianceOp (r • K) = (r ^ 2) • covarianceOp K := by
  let S : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hr
  have hadj : LinearMap.adjoint S.toLinearMap = S.toLinearMap := by
    ext u; apply ext_inner_left ℝ; intro v; rw [LinearMap.adjoint_inner_right]
    simp [S, inner_smul_left, inner_smul_right]
  rw [← show (S : E → E) '' K = r • K by ext; simp [S, mem_smul_set],
    covarianceOp_image_linearEquiv, hadj]; ext; simp [S, smul_smul, sq]

/-- Polarization characterization: `covarianceOp K = c • LinearMap.id` if and only if the
normalized directional second moment equals `c` along every unit vector `θ`. -/
theorem covarianceOp_eq_smul_id_iff {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (c : ℝ) : covarianceOp K = c • LinearMap.id ↔
      ∀ θ : E, ‖θ‖ = 1 → (volume.real K)⁻¹ * ∫ x in K, ⟪x - barycenter K, θ⟫ ^ 2 = c := by
  refine ⟨fun h θ hθ ↦ by rw [← inner_covarianceOp_self hfin hsq, h, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_left, real_inner_self_eq_norm_sq, hθ]; simp, fun h ↦ ?_⟩
  have hd (x : E) : ⟪covarianceOp K x, x⟫ = c * ‖x‖ ^ 2 := by
    by_cases hx : x = 0; · simp [hx]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx; let θ : E := ‖x‖⁻¹ • x
      have hθ : ‖θ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      conv_lhs => rw [show x = ‖x‖ • θ by simp [θ, smul_smul, mul_inv_cancel₀ hn.ne']]
      rw [map_smul, inner_smul_left, inner_smul_right, inner_covarianceOp_self hfin hsq, h θ hθ]
      simp only [conj_trivial]; ring
  ext u; apply ext_inner_right ℝ; intro v
  have h1 := hd (u + v); have h2 := hd u; have h3 := hd v
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    show ⟪covarianceOp K v, u⟫ = ⟪covarianceOp K u, v⟫ from by
      rw [real_inner_comm, ← covarianceOp_isSymmetric K u v], norm_add_sq_real] at h1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, conj_trivial]; linarith

end CovarianceOp

/-! ### 3. Isotropic constant and isotropic position -/

section IsotropicPosition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **isotropic constant** $L_K = (\det \mathrm{Cov}(K))^{1/(2n)} / |K|^{1/n}$
($n = \dim_{\mathbb{R}} E$), manifestly affine-invariant and choice-free. -/
noncomputable def isotropicConstant (K : Set E) : ℝ :=
  (LinearMap.det (covarianceOp K)) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) /
    (volume.real K) ^ (1 / (Module.finrank ℝ E : ℝ))

/-- Definitional unfolding lemma for `Convex.isotropicConstant`. -/
theorem isotropicConstant_def (K : Set E) : isotropicConstant K =
    (LinearMap.det (covarianceOp K)) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) /
      (volume.real K) ^ (1 / (Module.finrank ℝ E : ℝ)) := rfl

/-- The isotropic constant is unconditionally nonnegative. -/
theorem isotropicConstant_nonneg (K : Set E) : 0 ≤ isotropicConstant K :=
  div_nonneg (Real.rpow_nonneg (covarianceOp_det_nonneg K) _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)

/-- `Convex.isotropicConstant` is strictly positive for any bounded set with nonempty interior. -/
theorem isotropicConstant_pos_of_isBounded {K : Set E} (hK : Bornology.IsBounded K)
    (hint : (interior K).Nonempty) : 0 < isotropicConstant K :=
  let ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isBounded hK
  div_pos (Real.rpow_pos_of_pos (covarianceOp_det_pos hfin hsq hint) _)
    (Real.rpow_pos_of_pos (volume_real_pos_of_nonempty_interior hfin hint) _)

/-- Unconditional translation invariance of `Convex.isotropicConstant`. -/
@[simp] theorem isotropicConstant_vadd (a : E) (K : Set E) :
    isotropicConstant (a +ᵥ K) = isotropicConstant K := by
  rw [isotropicConstant, isotropicConstant, covarianceOp_vadd, volume_real_vadd]

/-- Unconditional linear-equivalence invariance of `Convex.isotropicConstant`. -/
theorem isotropicConstant_image_linearEquiv (T : E ≃ₗ[ℝ] E) (K : Set E) :
    isotropicConstant (T '' K) = isotropicConstant K := by
  by_cases hn : Module.finrank ℝ E = 0; · simp [isotropicConstant, hn]
  · have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hd : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr (det_ne_zero T)
    have hv : 0 ≤ volume.real K := ENNReal.toReal_nonneg
    rw [isotropicConstant, isotropicConstant, covarianceOp_image_linearEquiv,
      volume_real_image_linearEquiv, LinearMap.det_comp, LinearMap.det_comp, det_adjoint_eq,
      show LinearMap.det T.toLinearMap * (LinearMap.det (covarianceOp K) *
        LinearMap.det T.toLinearMap) = |LinearMap.det T.toLinearMap| ^ 2 *
          LinearMap.det (covarianceOp K) by rw [sq_abs]; ring,
      Real.mul_rpow (sq_nonneg _) (covarianceOp_det_nonneg K),
      ← Real.rpow_natCast |LinearMap.det T.toLinearMap| 2, ← Real.rpow_mul hd.le,
      Real.mul_rpow hd.le hv, show ((2 : ℕ) : ℝ) * (1 / (2 * (Module.finrank ℝ E : ℝ))) =
        1 / (Module.finrank ℝ E : ℝ) by push_cast; field_simp [hn_pos.ne']]
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hd _).ne'

/-- Unconditional affine-equivalence invariance of `Convex.isotropicConstant`. -/
theorem isotropicConstant_image_affineEquiv (e : E ≃ᵃ[ℝ] E) (K : Set E) :
    isotropicConstant (e '' K) = isotropicConstant K := by
  have heq (x : E) : e x = e 0 + e.linear x := by simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x
  rw [show (e : E → E) '' K = e 0 +ᵥ (e.linear '' K) by
      ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩, (heq x).symm.trans h⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, (heq x).trans h⟩⟩,
    isotropicConstant_vadd, isotropicConstant_image_linearEquiv]

/-- Nonzero scaling invariance of `Convex.isotropicConstant`. -/
theorem isotropicConstant_smul {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    isotropicConstant (r • K) = isotropicConstant K := by
  simpa [show (LinearEquiv.smulOfNeZero ℝ E r hr : E → E) '' K = r • K by ext; simp [mem_smul_set]]
    using isotropicConstant_image_linearEquiv (LinearEquiv.smulOfNeZero ℝ E r hr) K

/-- Covariance operator formula for a centered set with constant directional second moment `c`. -/
theorem covarianceOp_eq_of_forall_inner_sq_eq {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hbar : barycenter K = 0)
    {c : ℝ} (hc : ∀ θ : E, ‖θ‖ = 1 → ∫ x in K, ⟪x, θ⟫ ^ 2 = c) :
    covarianceOp K = ((volume.real K)⁻¹ * c) • LinearMap.id :=
  (covarianceOp_eq_smul_id_iff hfin hsq _).mpr fun θ hθ ↦ by simp [hbar, hc θ hθ]

/-- Squared isotropic-constant identity for a centered body with constant directional second moment
`c ≥ 0`: `(isotropicConstant K) ^ 2 = c / (volume.real K) ^ (1 + 2 / finrank ℝ E)`. -/
theorem isotropicConstant_sq_of_forall_inner_sq_eq {K : Set E}
    (hn : 0 < Module.finrank ℝ E) (hvol : 0 < volume.real K)
    (hfin : volume K ≠ ⊤) (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K)
    (hbar : barycenter K = 0) {c : ℝ} (hc_nn : 0 ≤ c)
    (hc : ∀ θ : E, ‖θ‖ = 1 → ∫ x in K, ⟪x, θ⟫ ^ 2 = c) :
    (isotropicConstant K) ^ 2 = c / (volume.real K) ^ (1 + 2 / (Module.finrank ℝ E : ℝ)) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
  have hnn : 0 ≤ (volume.real K)⁻¹ * c := mul_nonneg (inv_nonneg.mpr hvol.le) hc_nn
  rw [isotropicConstant, covarianceOp_eq_of_forall_inner_sq_eq hfin hsq hbar hc, LinearMap.det_smul,
    LinearMap.det_id, mul_one, div_pow, ← Real.rpow_natCast ((volume.real K)⁻¹ * c),
    ← Real.rpow_mul hnn, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hnn,
    ← Real.rpow_natCast ((volume.real K) ^ _), ← Real.rpow_mul hvol.le,
    show (Module.finrank ℝ E : ℝ) * (1 / (2 * (Module.finrank ℝ E : ℝ))) * ((2 : ℕ) : ℝ) = 1 by
      push_cast; field_simp [hn_pos.ne'],
    show (1 / (Module.finrank ℝ E : ℝ)) * ((2 : ℕ) : ℝ) = 2 / (Module.finrank ℝ E : ℝ) by
      push_cast; ring, Real.rpow_one, Real.rpow_add hvol, Real.rpow_one]
  field_simp [hvol.ne', (Real.rpow_pos_of_pos hvol _).ne']

/-- A subset $K \subseteq E$ is **isotropic** if $|K| = 1$, $b(K) = 0$, and there exists $L > 0$
such that $\int_K \langle x, \theta\rangle^2\,dx = L^2$ for every unit vector $\theta \in E$. -/
def IsIsotropic (K : Set E) : Prop :=
  volume.real K = 1 ∧ barycenter K = 0 ∧
    ∃ L : ℝ, 0 < L ∧ ∀ θ : E, ‖θ‖ = 1 → ∫ x in K, ⟪x, θ⟫ ^ 2 = L ^ 2

/-- Definitional unfolding equality for `Convex.IsIsotropic`. -/
theorem isIsotropic_def (K : Set E) : IsIsotropic K = (volume.real K = 1 ∧ barycenter K = 0 ∧
    ∃ L : ℝ, 0 < L ∧ ∀ θ : E, ‖θ‖ = 1 → ∫ x in K, ⟪x, θ⟫ ^ 2 = L ^ 2) := rfl

/-- Definitional equivalence for `Convex.IsIsotropic`. -/
@[simp, grind =] theorem isIsotropic_iff {K : Set E} : IsIsotropic K ↔ volume.real K = 1 ∧
    barycenter K = 0 ∧ ∃ L : ℝ, 0 < L ∧ ∀ θ : E, ‖θ‖ = 1 → ∫ x in K, ⟪x, θ⟫ ^ 2 = L ^ 2 := Iff.rfl

/-- Covariance-operator characterization of `Convex.IsIsotropic`. -/
theorem isIsotropic_iff_covarianceOp {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) :
    IsIsotropic K ↔ volume.real K = 1 ∧ barycenter K = 0 ∧
      ∃ L : ℝ, 0 < L ∧ covarianceOp K = (L ^ 2) • LinearMap.id :=
  ⟨fun ⟨hvol, hbar, L, hL, hint⟩ ↦ ⟨hvol, hbar, L, hL,
      (covarianceOp_eq_smul_id_iff hfin hsq _).mpr fun θ hθ ↦ by simp [hvol, hbar, hint θ hθ]⟩,
    fun ⟨hvol, hbar, L, hL, hcov⟩ ↦ ⟨hvol, hbar, L, hL, fun θ hθ ↦ by
      simpa [hvol, hbar] using (covarianceOp_eq_smul_id_iff hfin hsq (L ^ 2)).mp hcov θ hθ⟩⟩

/-- Covariance-operator characterization of `Convex.IsIsotropic` for compact sets. -/
theorem isIsotropic_iff_covarianceOp_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsIsotropic K ↔ volume.real K = 1 ∧ barycenter K = 0 ∧
      ∃ L : ℝ, 0 < L ∧ covarianceOp K = (L ^ 2) • LinearMap.id :=
  let ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isBounded hK.isBounded
  isIsotropic_iff_covarianceOp hfin hsq

/-- For an isotropic set `K` in positive dimension with witness `L > 0`,
`isotropicConstant K = L`. -/
theorem IsIsotropic.isotropicConstant_eq {K : Set E} (hn : 0 < Module.finrank ℝ E)
    (hfin : volume K ≠ ⊤) (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K)
    (hvol : volume.real K = 1) (hbar : barycenter K = 0)
    {L : ℝ} (hL : 0 < L) (h : ∀ θ : E, ‖θ‖ = 1 → ∫ x in K, ⟪x, θ⟫ ^ 2 = L ^ 2) :
    isotropicConstant K = L := by
  have hsq_eq := isotropicConstant_sq_of_forall_inner_sq_eq hn (by linarith) hfin hsq hbar
    (sq_nonneg L) h
  rw [hvol, Real.one_rpow, div_one] at hsq_eq
  nlinarith [isotropicConstant_nonneg K, sq_nonneg (isotropicConstant K - L)]

/-- Along every unit vector `θ`, the directional second moment of an isotropic set is `L_K^2`. -/
theorem IsIsotropic.setIntegral_inner_sq_eq_isotropicConstant_sq {K : Set E}
    (hn : 0 < Module.finrank ℝ E) (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hK : IsIsotropic K)
    {θ : E} (hθ : ‖θ‖ = 1) : ∫ x in K, ⟪x, θ⟫ ^ 2 = (isotropicConstant K) ^ 2 := by
  obtain ⟨hvol, hbar, L, hL, hint⟩ := hK
  rw [IsIsotropic.isotropicConstant_eq hn hfin hsq hvol hbar hL hint, hint θ hθ]

/-- The isotropic constant of an isotropic set in positive dimension is strictly positive. -/
theorem IsIsotropic.isotropicConstant_pos {K : Set E} (hn : 0 < Module.finrank ℝ E)
    (hfin : volume K ≠ ⊤) (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hK : IsIsotropic K) :
    0 < isotropicConstant K := by
  obtain ⟨hvol, hbar, L, hL, hint⟩ := hK
  rwa [IsIsotropic.isotropicConstant_eq hn hfin hsq hvol hbar hL hint]

/-- Linear isometry equivalences preserve `Convex.IsIsotropic`. -/
theorem IsIsotropic.image_linearIsometryEquiv {K : Set E} (hK : IsIsotropic K)
    (e : E ≃ₗᵢ[ℝ] E) : IsIsotropic (e '' K) := by
  obtain ⟨hvol, hbar, L, hL, hint⟩ := hK
  have hdet : |LinearMap.det e.toLinearEquiv.toLinearMap| = 1 := by
    have h1 := LinearMap.det_comp (LinearMap.adjoint e.toLinearEquiv.toLinearMap)
      e.toLinearEquiv.toLinearMap
    rw [show LinearMap.adjoint e.toLinearEquiv.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap =
      LinearMap.id by ext u; apply ext_inner_right ℝ; intro v; rw [LinearMap.comp_apply,
        LinearMap.adjoint_inner_left]; exact e.inner_map_map u v,
      LinearMap.det_id, det_adjoint_eq] at h1
    nlinarith [sq_abs (LinearMap.det e.toLinearEquiv.toLinearMap),
      abs_nonneg (LinearMap.det e.toLinearEquiv.toLinearMap)]
  refine ⟨by simpa [hdet, hvol] using volume_real_image_linearEquiv e.toLinearEquiv K,
    by simpa [hbar] using barycenter_image_linearEquiv e.toLinearEquiv K, L, hL, fun θ hθ ↦ ?_⟩
  rw [show (e : E → E) '' K = (e.toLinearEquiv : E → E) '' K from rfl,
    setIntegral_image_linearEquiv e.toLinearEquiv K, hdet, one_smul,
    show (∫ x in K, ⟪e.toLinearEquiv x, θ⟫ ^ 2) = ∫ x in K, ⟪x, e.symm θ⟫ ^ 2 by
      congr 1; ext x; rw [show e.toLinearEquiv x = e x from rfl,
        ← e.inner_map_map x (e.symm θ), e.apply_symm_apply]]
  exact hint (e.symm θ) (by simpa using hθ)

/-- Negation preserves `Convex.IsIsotropic`. -/
theorem IsIsotropic.neg {K : Set E} (hK : IsIsotropic K) : IsIsotropic (-K) := by
  rw [← show ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) : E → E) '' K = -K by ext; simp]
  exact hK.image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)

/-- **Existence of isotropic position**: for every bounded subset `K` of a positive-dimensional
real inner product space with nonempty interior, there exists `T : E ≃ₗ[ℝ] E` such that
`T '' ((-barycenter K) +ᵥ K)` is isotropic. -/
theorem exists_affineEquiv_isIsotropic {K : Set E} (hn : 0 < Module.finrank ℝ E)
    (hK : Bornology.IsBounded K) (hint : (interior K).Nonempty) :
    ∃ T : E ≃ₗ[ℝ] E, IsIsotropic (T '' ((-barycenter K) +ᵥ K)) := by
  obtain ⟨hfin, hsq⟩ := integrableOn_norm_sq_of_isBounded hK
  have hvol_pos := volume_real_pos_of_nonempty_interior hfin hint
  let K₀ : Set E := (-barycenter K) +ᵥ K; have hsym := covarianceOp_isSymmetric K
  let b := hsym.eigenvectorBasis rfl; let lam := hsym.eigenvalues rfl
  have hlam_pos (i : Fin (Module.finrank ℝ E)) : 0 < lam i := by
    rw [show lam i = ⟪covarianceOp K (b i), b i⟫ from eigenvalue_eq_inner K i]
    refine inner_covarianceOp_self_pos hfin hsq hint fun h0 ↦ ?_
    have h1 := b.orthonormal.1 i; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  let c : ℝ := isotropicConstant K; have hc_pos := isotropicConstant_pos_of_isBounded hK hint
  let sc (i : Fin (Module.finrank ℝ E)) : ℝ := c / Real.sqrt (lam i)
  have hsc (i) : 0 < sc i := div_pos hc_pos (Real.sqrt_pos.mpr (hlam_pos i))
  let T : E ≃ₗ[ℝ] E := b.toBasis.equiv
    (b.toBasis.unitsSMul fun i ↦ Units.mk0 (sc i) (hsc i).ne') (Equiv.refl _)
  have hTb (i) : T (b i) = sc i • b i := by
    change (b.toBasis.equiv (b.toBasis.unitsSMul fun j ↦ Units.mk0 (sc j) (hsc j).ne')
      (Equiv.refl _)) (b.toBasis i) = _
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
    simp [Units.smul_def]
  have hTadj : LinearMap.adjoint T.toLinearMap = T.toLinearMap := by
    apply b.toBasis.ext; intro i; apply ext_inner_left ℝ; intro v
    rw [LinearMap.adjoint_inner_right, ← b.sum_repr' v, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis, hTb,
      inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hij : j = i; · subst hij; ring
    · simp [b.orthonormal.2 hij]
  have hdetT : LinearMap.det T.toLinearMap = (volume.real K)⁻¹ := by
    have hdetA : LinearMap.det (covarianceOp K) = ∏ i, lam i := by
      rw [← LinearMap.det_toMatrix b.toBasis, hsym.toMatrix_eigenvectorBasis rfl,
        Matrix.det_diagonal]; simp [lam]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap = Matrix.diagonal sc := by
      ext i j; rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap,
        OrthonormalBasis.coe_toBasis, hTb j, map_smul, Matrix.diagonal_apply, smul_apply,
        smul_eq_mul, show b j = b.toBasis j from rfl, b.toBasis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij]
    have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
    have hdet_pos := covarianceOp_det_pos hfin hsq hint
    rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.sqrt_prod _ fun i _ ↦ (hlam_pos i).le, ← hdetA,
      show c ^ Module.finrank ℝ E = Real.sqrt (LinearMap.det (covarianceOp K)) / volume.real K by
        rw [show c = isotropicConstant K from rfl, isotropicConstant, div_pow,
          ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdet_pos.le,
          ← Real.rpow_natCast ((volume.real K) ^ _), ← Real.rpow_mul hvol_pos.le,
          show 1 / (2 * (Module.finrank ℝ E : ℝ)) * (Module.finrank ℝ E : ℝ) = 1 / 2 by
            field_simp [hn_pos.ne'], show 1 / (Module.finrank ℝ E : ℝ) *
            (Module.finrank ℝ E : ℝ) = 1 by field_simp [hn_pos.ne'],
          Real.rpow_one, Real.sqrt_eq_rpow],
      div_div_cancel_left₀ (Real.sqrt_pos.mpr hdet_pos).ne']
  refine ⟨T, (isIsotropic_iff_covarianceOp
    ((volume_image_linearEquiv_ne_top_iff T K₀).mpr (by simpa [K₀] using hfin))
    ((integrableOn_norm_sq_image_linearEquiv_iff T K₀).mpr
      ((integrableOn_norm_sq_vadd_iff hfin (-barycenter K)).mpr hsq))).mpr
    ⟨by rw [volume_real_image_linearEquiv, hdetT, volume_real_vadd,
        abs_of_pos (inv_pos.mpr hvol_pos), inv_mul_cancel₀ hvol_pos.ne'],
      by rw [barycenter_image_linearEquiv,
        barycenter_vadd_neg_barycenter hvol_pos (integrableOn_id_of_norm_sq hfin hsq), map_zero],
      c, hc_pos, ?_⟩⟩
  rw [covarianceOp_image_linearEquiv, covarianceOp_vadd, hTadj]; apply b.toBasis.ext; intro i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    LinearMap.id_apply, OrthonormalBasis.coe_toBasis]
  rw [hTb i, map_smul, hsym.apply_eigenvectorBasis rfl i, map_smul, map_smul, hTb i,
    smul_smul, smul_smul]; congr 1
  change sc i * lam i * sc i = c ^ 2; dsimp [sc]
  field_simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne']; rw [Real.sq_sqrt (hlam_pos i).le]

/-- **Uniqueness of isotropic position up to orthogonal transformations**: if both `K` and
`a +ᵥ (T '' K)` are isotropic for `T : E ≃ₗ[ℝ] E`, then `a = 0` and `∀ x, ‖T x‖ = ‖x‖`. -/
theorem isLinearIsometry_of_isIsotropic_image {K : Set E} (hfin : volume K ≠ ⊤)
    (hsq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) K) (hK : IsIsotropic K)
    {a : E} {T : E ≃ₗ[ℝ] E} (hKT : IsIsotropic (a +ᵥ (T '' K))) :
    a = 0 ∧ ∀ x : E, ‖T x‖ = ‖x‖ := by
  by_cases hn : Module.finrank ℝ E = 0
  · have := Module.finrank_zero_iff.mp hn
    exact ⟨Subsingleton.elim a 0, fun x ↦ by rw [Subsingleton.elim (T x) x]⟩
  · have hn_pos := Nat.pos_of_ne_zero hn
    have hTK_fin := (volume_image_linearEquiv_ne_top_iff T K).mpr hfin
    have hTK_sq := (integrableOn_norm_sq_image_linearEquiv_iff T K).mpr hsq
    have ha_fin : volume (a +ᵥ (T '' K)) ≠ ⊤ := by simpa using hTK_fin
    have ha_sq := (integrableOn_norm_sq_vadd_iff hTK_fin a).mpr hTK_sq
    obtain ⟨hvol, hbar, L₁, hL₁, hint₁⟩ := hK; obtain ⟨hvol₂, hbar₂, L₂, hL₂, hint₂⟩ := hKT
    have hcov₁ := (isIsotropic_iff_covarianceOp hfin hsq).mp ⟨hvol, hbar, L₁, hL₁, hint₁⟩
    have hcov₂ := (covarianceOp_eq_smul_id_iff ha_fin ha_sq (L₂ ^ 2)).mpr fun θ hθ ↦ by
      simp [hvol₂, hbar₂, hint₂ θ hθ]
    have hcov₁' := (covarianceOp_eq_smul_id_iff hfin hsq (L₁ ^ 2)).mpr fun θ hθ ↦ by
      simp [hvol, hbar, hint₁ θ hθ]
    have hL_eq : L₁ = L₂ := by
      have h2 := IsIsotropic.isotropicConstant_eq hn_pos ha_fin ha_sq hvol₂ hbar₂ hL₂ hint₂
      rw [isotropicConstant_vadd, isotropicConstant_image_linearEquiv] at h2
      exact (IsIsotropic.isotropicConstant_eq hn_pos hfin hsq hvol hbar hL₁ hint₁).symm.trans h2
    have hTT : T.toLinearMap ∘ₗ LinearMap.adjoint T.toLinearMap = LinearMap.id :=
      smul_right_injective (E →ₗ[ℝ] E) (sq_pos_of_pos hL₁).ne' <| by
        dsimp only; rw [hL_eq, ← hcov₂, covarianceOp_vadd, covarianceOp_image_linearEquiv, hcov₁',
          ← hL_eq]; ext; simp
    have hTadj : LinearMap.adjoint T.toLinearMap = T.symm.toLinearMap := by
      ext u; apply T.injective; simpa using LinearMap.congr_fun hTT u
    refine ⟨?_, fun x ↦ ?_⟩
    · have hv := barycenter_vadd (by rw [← volume_real_vadd a, hvol₂]; exact one_pos)
        (integrableOn_id_of_norm_sq hTK_fin hTK_sq) a
      rw [hbar₂, barycenter_image_linearEquiv, hbar, map_zero, add_zero] at hv; exact hv.symm
    · have hsq_n : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change ⟪T.toLinearMap x, T.toLinearMap x⟫ = ⟪x, x⟫
        rw [← LinearMap.adjoint_inner_left, hTadj]; simp
      nlinarith [norm_nonneg (T x), norm_nonneg x]

end IsotropicPosition

/-! ### 4. Simplex moments and regular simplices -/

section SimplexMoments

open Affine.Simplex (coordBarycentric coordBarycentric_zero coordBarycentric_succ
  sum_coordBarycentric)
open TauCeti (fullSimplex simplexMapAmbient coordinateSimplex mem_coordinateSimplex
  isClosed_coordinateSimplex)

private lemma coordBarycentric_simplexMapAmbient {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) :
    coordBarycentric (simplexMapAmbient σ x) i = coordBarycentric x (σ.symm i) := by
  have hs (j : Fin n) : simplexMapAmbient σ x j = coordBarycentric x (σ.symm j.succ) := by
    rw [TauCeti.simplexMapAmbient_apply_of_injective σ.injective x (σ.apply_symm_apply j.succ)]
    cases σ.symm j.succ using Fin.cases <;> simp
  cases i using Fin.cases with
  | succ j => rw [coordBarycentric_succ, hs j]
  | zero =>
      rw [coordBarycentric_zero]; simp_rw [hs]
      have h : ∑ k : Fin (n + 1), coordBarycentric x (σ.symm k) = 1 := by
        rw [Equiv.sum_comp σ.symm (coordBarycentric x), sum_coordBarycentric]
      rw [Fin.sum_univ_succ] at h; linarith

private lemma setIntegral_fullSimplex_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in fullSimplex n, g (simplexMapAmbient σ x) = ∫ x in fullSimplex n, g x :=
  (simplexMapAmbient σ).setIntegral_comp_of_image_eq volume
    (TauCeti.isCompact_fullSimplex n).measure_lt_top.ne (TauCeti.image_simplexMapAmbient_perm σ) g

private lemma continuous_coordBarycentric (n : ℕ) (a : Fin (n + 1)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ coordBarycentric x a) := by
  cases a using Fin.cases with
  | zero =>
      exact continuous_const.sub (continuous_finsetSum _ fun _ _ ↦ PiLp.continuous_apply 2 _ _)
  | succ j => exact PiLp.continuous_apply 2 _ j

private lemma setIntegral_fullSimplex_pow :
    ∀ (p m : ℕ), ∫ x in fullSimplex p, coordBarycentric x 0 ^ m =
      (m.factorial : ℝ) / ((p + m).factorial : ℝ)
  | 0, m => by
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
        rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq,
          Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ,
          Set.preimage_univ, Measure.volume_pi_eq_dirac 0]; simp
      rw [show fullSimplex 0 = Set.univ by ext x; simp]
      simp [Measure.real, hvol, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  | p + 1, m => by
      have hswap : ∫ x in fullSimplex (p + 1), coordBarycentric x 0 ^ m =
          ∫ x in fullSimplex (p + 1), x 0 ^ m := by
        have h := setIntegral_fullSimplex_perm (Equiv.swap (0 : Fin (p + 2)) (Fin.succ 0))
          (fun x ↦ coordBarycentric x 0 ^ m)
        simp_rw [coordBarycentric_simplexMapAmbient, Equiv.symm_swap,
          Equiv.swap_apply_left, coordBarycentric_succ] at h; exact h.symm
      have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (p + 1)) ↦ x 0 ^ m)
          (fullSimplex (p + 1)) := ((PiLp.continuous_apply 2 _ (0 : Fin (p + 1))).pow m
          |>.continuousOn).integrableOn_compact (TauCeti.isCompact_fullSimplex (p + 1))
      rw [hswap, TauCeti.setIntegral_fullSimplex_eq_iterated hint (0 : Fin (p + 1)),
        setIntegral_congr_fun (isClosed_coordinateSimplex _).measurableSet fun y hy ↦ by
          have hL : 0 ≤ 1 - ∑ k, y k := sub_nonneg.2 ((mem_coordinateSimplex _ _).1 hy).2
          rw [show (fun t : ℝ ↦ (WithLp.toLp 2
              ((0 : Fin (p + 1)).insertNth (α := fun _ ↦ ℝ) t y) 0) ^ m) = fun t ↦ t ^ m by
              ext; simp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
            integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero],
        integral_div, show ∫ y in coordinateSimplex (Fin p), (1 - ∑ k, y k) ^ (m + 1) =
          ∫ x in fullSimplex p, coordBarycentric x 0 ^ (m + 1) by
          simp_rw [coordBarycentric_zero]
          rw [← show WithLp.ofLp ⁻¹' coordinateSimplex (Fin p) = fullSimplex p by ext; simp]
          exact ((PiLp.volume_preserving_ofLp (Fin p)).setIntegral_preimage_emb
            (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm.measurableEmbedding _ _).symm,
        setIntegral_fullSimplex_pow p (m + 1), show p + (m + 1) = p + 1 + m by omega,
        Nat.factorial_succ m]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1 + m)),
        show (m : ℝ) + 1 ≠ 0 by positivity]

private lemma volume_real_fullSimplex (n : ℕ) :
    volume.real (fullSimplex n) = 1 / (n.factorial : ℝ) := by
  simpa using setIntegral_fullSimplex_pow n 0

private lemma setIntegral_coordBarycentric_pow (n m : ℕ) (a : Fin (n + 1)) :
    ∫ x in fullSimplex n, coordBarycentric x a ^ m =
      (m.factorial : ℝ) / ((n + m).factorial : ℝ) := by
  have h := setIntegral_fullSimplex_perm (Equiv.swap (0 : Fin (n + 1)) a)
    (fun x ↦ coordBarycentric x 0 ^ m)
  simp_rw [coordBarycentric_simplexMapAmbient, Equiv.symm_swap, Equiv.swap_apply_left] at h
  exact h.trans (setIntegral_fullSimplex_pow n m)

private lemma avg_coordBarycentric (n : ℕ) (a : Fin (n + 1)) :
    (volume.real (fullSimplex n))⁻¹ * ∫ x in fullSimplex n, coordBarycentric x a =
      1 / (n + 1 : ℝ) := by
  have h := setIntegral_coordBarycentric_pow n 1 a
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h, volume_real_fullSimplex, Nat.factorial_succ]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), show (n : ℝ) + 1 ≠ 0 by positivity]

private lemma avg_coordBarycentric_mul (n : ℕ) (a b : Fin (n + 1)) :
    (volume.real (fullSimplex n))⁻¹ *
      ∫ x in fullSimplex n, coordBarycentric x a * coordBarycentric x b =
      (if a = b then (2 : ℝ) else 1) / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
  have hfac2 (c : ℝ) : (volume.real (fullSimplex n))⁻¹ * (c / ((n + 2).factorial : ℝ)) =
      c / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
    rw [volume_real_fullSimplex, Nat.factorial_succ, Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, ← sq, setIntegral_coordBarycentric_pow n 2 a]
    norm_num [Nat.factorial_two]; exact hfac2 2
  · simp only [hab, ↓reduceIte]
    have hsum : ∑ c : Fin (n + 1), ∫ x in fullSimplex n,
        coordBarycentric x a * coordBarycentric x c = 1 / ((n + 1).factorial : ℝ) := by
      have hint (c : Fin (n + 1)) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          coordBarycentric x a * coordBarycentric x c) (fullSimplex n) :=
        ((continuous_coordBarycentric n a).mul (continuous_coordBarycentric n c)).continuousOn
          |>.integrableOn_compact (TauCeti.isCompact_fullSimplex n)
      rw [← integral_finsetSum _ fun c _ ↦ hint c]
      simp_rw [← Finset.mul_sum, sum_coordBarycentric, mul_one]
      simpa using setIntegral_coordBarycentric_pow n 1 a
    have hsplit : ∑ c : Fin (n + 1), ∫ x in fullSimplex n,
        coordBarycentric x a * coordBarycentric x c = 2 / ((n + 2).factorial : ℝ) +
          (n : ℝ) * ∫ x in fullSimplex n, coordBarycentric x a * coordBarycentric x b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        show ∫ x in fullSimplex n, coordBarycentric x a * coordBarycentric x a =
          2 / ((n + 2).factorial : ℝ) by
          simp_rw [← sq]; simpa [Nat.factorial_two] using setIntegral_coordBarycentric_pow n 2 a,
        Finset.sum_congr rfl fun c hc ↦ by
          have h := setIntegral_fullSimplex_perm (Equiv.swap b c)
            (fun x ↦ coordBarycentric x a * coordBarycentric x b)
          simp_rw [coordBarycentric_simplexMapAmbient] at h
          simpa [Equiv.swap_apply_of_ne_of_ne hab (Finset.ne_of_mem_erase hc).symm] using h,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [show ∫ x in fullSimplex n, coordBarycentric x a * coordBarycentric x b =
        1 / ((n + 2).factorial : ℝ) from
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr fun h0 ↦ hab (Fin.ext (by omega)))
        ((by linarith : (n : ℝ) * _ =
          1 / ((n + 1).factorial : ℝ) - 2 / ((n + 2).factorial : ℝ)).trans (by
            rw [show (n + 2).factorial = (n + 2) * (n + 1).factorial from Nat.factorial_succ _]
            push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)),
              show (n : ℝ) + 2 ≠ 0 by positivity]; ring)), hfac2 1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma simplex_avg_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) (f : E → F) :
    (volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, f x =
      (volume.real (fullSimplex (Module.finrank ℝ E)))⁻¹ •
        ∫ y in fullSimplex (Module.finrank ℝ E), f (∑ i, coordBarycentric y i • s.points i) := by
  let n := Module.finrank ℝ E; let b := stdOrthonormalBasis ℝ E
  let ψ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := b.repr.symm.toLinearEquiv
  let Φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E := LinearEquiv.ofBijective s.coordLinear
    ⟨s.coordLinear_injective, LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq <|
      (LinearMap.finrank_range_of_inj s.coordLinear_injective).trans (by simp)⟩
  let M : E ≃ₗ[ℝ] E := ψ.symm.trans Φ
  let eψ : EuclideanSpace ℝ (Fin n) ≃ᵐ E := b.repr.symm.toHomeomorph.toMeasurableEquiv
  have heψ : (eψ : EuclideanSpace ℝ (Fin n) → E) = ψ := rfl
  have hψ_mp : MeasurePreserving eψ volume volume := b.measurePreserving_repr_symm
  have hclosed : s.closedSimplex = s.points 0 +ᵥ (M '' (ψ '' fullSimplex n)) := by
    rw [← s.image_coordMap_fullSimplex]; ext z; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    refine ⟨fun ⟨y, hy, hz⟩ ↦ ⟨Φ y, ⟨ψ y, ⟨y, hy, rfl⟩, by simp [M]⟩,
      (s.coordMap_eq_add_coordLinear y).symm.trans hz⟩, fun h ↦ ?_⟩
    rcases h with ⟨_, ⟨w, ⟨y, hy, hwy⟩, hMw⟩, hz⟩; refine ⟨y, hy, ?_⟩
    rw [s.coordMap_eq_add_coordLinear y, show s.coordLinear y = Φ y from rfl]
    rw [← hwy, show M (ψ y) = Φ y by simp [M]] at hMw; rwa [← hMw] at hz
  rw [hclosed, volume_real_vadd, volume_real_image_linearEquiv,
    show volume.real (ψ '' fullSimplex n) = volume.real (fullSimplex n) by
      rw [Measure.real, Measure.real, ← hψ_mp.measure_preimage_equiv (ψ '' fullSimplex n),
        show eψ ⁻¹' (ψ '' fullSimplex n) = fullSimplex n by
          ext; simp [heψ, ψ.injective.mem_set_image]],
    setIntegral_vadd, setIntegral_image_linearEquiv,
    show ∫ w in ψ '' fullSimplex n, f (s.points 0 + M w) =
      ∫ y in fullSimplex n, f (s.points 0 + Φ y) by
      rw [← show Measure.map eψ (volume.restrict (fullSimplex n)) =
          volume.restrict (ψ '' fullSimplex n) by rw [map_restrict_image, hψ_mp.map_eq, heψ],
        eψ.measurableEmbedding.integral_map]; congr 1; ext; simp [heψ, M],
    mul_inv, smul_smul, show |LinearMap.det M.toLinearMap|⁻¹ * (volume.real (fullSimplex n))⁻¹ *
      |LinearMap.det M.toLinearMap| = (volume.real (fullSimplex n))⁻¹ by
      field_simp [(abs_pos.mpr (det_ne_zero M)).ne']]
  congr 1; congr 1; ext y
  rw [show s.points 0 + Φ y = s.coordMap y from (s.coordMap_eq_add_coordLinear y).symm,
    s.coordMap_eq_sum_coordBarycentric]

/-- Exact barycenter formula for a full-dimensional simplex `s`: arithmetic mean of its vertices. -/
theorem barycenter_closedSimplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    barycenter s.closedSimplex = ((Module.finrank ℝ E + 1 : ℝ)⁻¹) • ∑ i, s.points i := by
  let n := Module.finrank ℝ E
  rw [barycenter, show (∫ x in s.closedSimplex, x) = ∫ x in s.closedSimplex, id x from rfl,
    simplex_avg_eq s id]; simp only [id_eq]
  have hint (i : Fin (n + 1)) : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      coordBarycentric y i • s.points i) (fullSimplex n) :=
    ((continuous_coordBarycentric n i).smul continuous_const).continuousOn.integrableOn_compact
      (TauCeti.isCompact_fullSimplex n)
  rw [integral_finsetSum _ fun i _ ↦ hint i, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_smul_const, smul_smul, avg_coordBarycentric n i, one_div]

/-- Exact covariance operator formula for any full-dimensional simplex `s`. -/
theorem covarianceOp_closedSimplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) (u : E) :
    covarianceOp s.closedSimplex u =
      (((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ))⁻¹) •
        ∑ i, ⟪s.points i - barycenter s.closedSimplex, u⟫ •
          (s.points i - barycenter s.closedSimplex) := by
  let n := Module.finrank ℝ E; let c := barycenter s.closedSimplex
  let v : Fin (n + 1) → E := fun i ↦ s.points i - c
  have hv_sum : ∑ i, v i = 0 := by
    simp only [v, c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      barycenter_closedSimplex s]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl,
      mul_inv_cancel₀ (by positivity), one_smul, sub_self]
  rw [covarianceOp_apply_of_isCompact s.isCompact_closedSimplex,
    simplex_avg_eq s (fun x ↦ ⟪x - c, u⟫ • (x - c))]
  have hcont (a b : Fin (n + 1)) : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      (coordBarycentric y a * coordBarycentric y b) • (⟪v a, u⟫ • v b)) (fullSimplex n) :=
    (((continuous_coordBarycentric n a).mul (continuous_coordBarycentric n b)).smul
      continuous_const).continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex n)
  rw [show (∫ y in fullSimplex n, ⟪(∑ i, coordBarycentric y i • s.points i) - c, u⟫ •
      ((∑ i, coordBarycentric y i • s.points i) - c)) =
      ∫ y in fullSimplex n, ∑ a, ∑ b, (coordBarycentric y a * coordBarycentric y b) •
        (⟪v a, u⟫ • v b) by
      congr 1; ext y
      rw [show (∑ i, coordBarycentric y i • s.points i) - c = ∑ i, coordBarycentric y i • v i by
          conv_lhs => rw [← one_smul ℝ c, ← sum_coordBarycentric y, Finset.sum_smul]
          rw [← Finset.sum_sub_distrib]; simp_rw [← smul_sub, v],
        sum_inner, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [inner_smul_left, conj_trivial, smul_smul, smul_smul]; congr 1; ring,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hcont a b, Finset.smul_sum,
    show ∑ a : Fin (n + 1), (volume.real (fullSimplex n))⁻¹ •
        ∫ y in fullSimplex n, ∑ b, (coordBarycentric y a * coordBarycentric y b) •
          (⟪v a, u⟫ • v b) =
        ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹) •
          (⟪v a, u⟫ • v b + if a = b then ⟪v a, u⟫ • v b else 0) by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ hcont a b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_smul_const, smul_smul, avg_coordBarycentric_mul n a b]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        rw [div_eq_inv_mul, ← smul_smul, ← two_smul ℝ (⟪v a, u⟫ • v a)]
      · simp only [hab, ↓reduceIte, add_zero, one_div]]
  simp_rw [← Finset.smul_sum]; congr 1
  simp_rw [Finset.sum_add_distrib, ← Finset.smul_sum, hv_sum, smul_zero,
    Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [v, c]

end SimplexMoments

section RegularSimplex

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset $K \subseteq E$ is a (full-dimensional) **regular simplex** if $K = \Delta(s)$ is the
closed simplex hull of an $n$-simplex $s$ ($n = \dim_{\mathbb{R}} E$) with equal positive pairwise
vertex distances. -/
def IsRegularSimplex (K : Set E) : Prop :=
  ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), ∃ d : ℝ, 0 < d ∧ K = s.closedSimplex ∧
    ∀ i j, i ≠ j → dist (s.points i) (s.points j) = d

/-- Definitional unfolding equality for `Convex.IsRegularSimplex`. -/
theorem isRegularSimplex_def (K : Set E) :
    IsRegularSimplex K = (∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), ∃ d : ℝ,
      0 < d ∧ K = s.closedSimplex ∧ ∀ i j, i ≠ j → dist (s.points i) (s.points j) = d) := rfl

/-- Definitional equivalence for `Convex.IsRegularSimplex`. -/
@[simp, grind =] theorem isRegularSimplex_iff {K : Set E} :
    IsRegularSimplex K ↔ ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), ∃ d : ℝ,
      0 < d ∧ K = s.closedSimplex ∧ ∀ i j, i ≠ j → dist (s.points i) (s.points j) = d := Iff.rfl

/-- Every regular simplex is a simplex. -/
theorem IsRegularSimplex.isSimplex [FiniteDimensional ℝ E] {K : Set E} (hK : IsRegularSimplex K) :
    IsSimplex K :=
  let ⟨s, _, _, h, _⟩ := hK; ⟨inferInstance, s, h⟩

private lemma IsRegularSimplex.image_affineEquiv_of_dist {K : Set E} (hK : IsRegularSimplex K)
    (e : E ≃ᵃ[ℝ] E) {c : ℝ} (hc : 0 < c) (hd_e : ∀ x y, dist (e x) (e y) = c * dist x y) :
    IsRegularSimplex (e '' K) := by
  obtain ⟨s, d, hd, rfl, hdist⟩ := hK
  refine ⟨⟨fun i ↦ e (s.points i), s.independent.map' e.toAffineMap e.injective⟩, c * d,
    mul_pos hc hd, ?_, fun i j hij ↦ by rw [hd_e, hdist i j hij]⟩
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
    show (e : E → E) '' _ = e.toAffineMap '' _ from rfl, e.toAffineMap.image_convexHull,
    ← Set.range_comp]; rfl

/-- Translation preserves `Convex.IsRegularSimplex`. -/
theorem IsRegularSimplex.vadd {K : Set E} (hK : IsRegularSimplex K) (v : E) :
    IsRegularSimplex (v +ᵥ K) :=
  hK.image_affineEquiv_of_dist (AffineEquiv.constVAdd ℝ E v) one_pos fun _ _ ↦ by
    simp [dist_eq_norm]

/-- Nonzero scaling preserves `Convex.IsRegularSimplex`. -/
theorem IsRegularSimplex.smul_of_ne_zero {K : Set E} (hK : IsRegularSimplex K) {r : ℝ}
    (hr : r ≠ 0) : IsRegularSimplex (r • K) := by
  let e : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E r hr).toAffineEquiv
  rw [← show (e : E → E) '' K = r • K by ext y; simp [e, mem_smul_set]]
  exact hK.image_affineEquiv_of_dist e (abs_pos.mpr hr) fun _ _ ↦ by
    simp [e, dist_eq_norm, ← smul_sub, norm_smul]

/-- Positive scaling preserves `Convex.IsRegularSimplex`. -/
theorem IsRegularSimplex.smul_of_pos {K : Set E} (hK : IsRegularSimplex K) {r : ℝ} (hr : 0 < r) :
    IsRegularSimplex (r • K) := hK.smul_of_ne_zero hr.ne'

/-- Negation preserves `Convex.IsRegularSimplex`. -/
theorem IsRegularSimplex.neg {K : Set E} (hK : IsRegularSimplex K) : IsRegularSimplex (-K) := by
  simpa using hK.smul_of_ne_zero (r := (-1 : ℝ)) (by norm_num)

/-- Linear isometry equivalences preserve `Convex.IsRegularSimplex`. -/
theorem IsRegularSimplex.image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Set E} (hK : IsRegularSimplex K) (e : E ≃ₗᵢ[ℝ] F) :
    IsRegularSimplex (e '' K) := by
  obtain ⟨s, d, hd, rfl, hdist⟩ := hK
  have hr : Module.finrank ℝ F + 1 = Module.finrank ℝ E + 1 :=
    congrArg (· + 1) e.toLinearEquiv.finrank_eq.symm
  refine ⟨⟨fun i ↦ e (s.points (Fin.cast hr i)),
    (s.independent.map' e.toLinearEquiv.toAffineEquiv.toAffineMap e.injective).comp_embedding
      (finCongr hr).toEmbedding⟩, d, hd, ?_, fun i j hij ↦ by
    rw [e.isometry.dist_eq]; exact hdist _ _ fun h ↦ hij (Fin.cast_injective hr h)⟩
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
    show Set.range (fun i : Fin (Module.finrank ℝ F + 1) ↦ e (s.points (Fin.cast hr i))) =
      (e.toLinearEquiv.toAffineEquiv.toAffineMap : E → F) '' Set.range s.points by
      ext y; simp only [mem_range, mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, ⟨_, rfl⟩, hi⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨Fin.cast hr.symm j, by simpa using hj⟩⟩,
    ← e.toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull]; rfl

end Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma regular_of_isotropic_simplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E))
    (hbar : barycenter s.closedSimplex = 0) (hbar_sum : ∑ i, s.points i = 0)
    {L : ℝ} (hL : 0 < L) (hcov : covarianceOp s.closedSimplex = (L ^ 2) • LinearMap.id) :
    IsRegularSimplex s.closedSimplex := by
  let n := Module.finrank ℝ E; let r : ℝ := (n + 1 : ℝ) * (n + 2 : ℝ) * L ^ 2
  have hframe (θ : E) : ∑ k : Fin (n + 1), ⟪s.points k, θ⟫ • s.points k = r • θ := by
    have h1 := LinearMap.congr_fun hcov θ
    rw [covarianceOp_closedSimplex s θ, hbar] at h1
    simp only [sub_zero, LinearMap.smul_apply, LinearMap.id_apply] at h1
    have h2 := congrArg (((n + 1 : ℝ) * (n + 2 : ℝ)) • ·) h1
    change (((n + 1 : ℝ) * (n + 2 : ℝ)) • (((n + 1 : ℝ) * (n + 2 : ℝ))⁻¹ •
      ∑ k, ⟪s.points k, θ⟫ • s.points k)) = (((n + 1 : ℝ) * (n + 2 : ℝ)) • (L ^ 2 • θ)) at h2
    rwa [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, smul_smul] at h2
  have hgram (k j : Fin (n + 1)) :
      ⟪s.points k, s.points j⟫ = (if k = j then r else 0) - r / (n + 1 : ℝ) := by
    let α : Fin (n + 1) → ℝ := fun i ↦ ⟪s.points i, s.points j⟫ - if i = j then r else 0
    have hα : ∑ i, α i • s.points i = 0 := by
      simp only [α, sub_smul]; rw [Finset.sum_sub_distrib, hframe (s.points j),
        Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij]) (by simp)]; simp
    let μ : ℝ := ((n + 1 : ℝ)⁻¹) * ∑ i, α i; let β : Fin (n + 1) → ℝ := fun l ↦ α l - μ
    have hβ0 : ∑ l, β l = 0 := by
      simp only [β, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, μ]; push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
    have hμ (i) : α i = μ := sub_eq_zero.mp <| s.independent Finset.univ β hβ0 (by
      rw [Finset.univ.weightedVSub_eq_linear_combination hβ0]
      simp only [β, sub_smul, Finset.sum_sub_distrib, hα, ← Finset.smul_sum]
      rw [hbar_sum, smul_zero, sub_self]) i (Finset.mem_univ i)
    have hμ_val : μ = -r / (n + 1 : ℝ) := by
      have h1 : ∑ i : Fin (n + 1), α i = -r := by
        simp only [α, Finset.sum_sub_distrib, ← sum_inner]
        rw [hbar_sum, inner_zero_left, zero_sub]; simp
      have h2 : ∑ i : Fin (n + 1), α i = ((n : ℝ) + 1) * μ := by
        simp_rw [hμ]; simp [Finset.sum_const, nsmul_eq_mul]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; linarith
    have hk : ⟪s.points k, s.points j⟫ - (if k = j then r else 0) = -(r / (n + 1 : ℝ)) := by
      rw [← neg_div]; exact (hμ k).trans hμ_val
    linarith
  refine ⟨s, Real.sqrt (2 * r), Real.sqrt_pos.mpr (by positivity), rfl, fun i j hij ↦ ?_⟩
  rw [← Real.sqrt_sq dist_nonneg, show dist (s.points i) (s.points j) ^ 2 = 2 * r by
    rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hgram i i, hgram j j, hgram i j]; simp [hij]; ring]

private lemma cov_of_regular_simplex (s : Affine.Simplex ℝ E (Module.finrank ℝ E))
    (hbar : barycenter s.closedSimplex = 0) (hbar_sum : ∑ i, s.points i = 0)
    (hreg : IsRegularSimplex s.closedSimplex) :
    ∃ L : ℝ, 0 < L ∧ covarianceOp s.closedSimplex = (L ^ 2) • LinearMap.id := by
  let n := Module.finrank ℝ E; obtain ⟨s', d, hd, heq_s, hdist'⟩ := hreg
  have hrange : Set.range s'.points = Set.range s.points := by
    rw [← extremePoints_closedSimplex s', ← extremePoints_closedSimplex s, ← heq_s]
  have hdist (i j : Fin (n + 1)) (hij : i ≠ j) : dist (s.points i) (s.points j) = d := by
    obtain ⟨i', hi'⟩ := hrange.symm ▸ mem_range_self i
    obtain ⟨j', hj'⟩ := hrange.symm ▸ mem_range_self j
    rw [← hi', ← hj']
    exact hdist' i' j' fun h ↦ hij (s.independent.injective (by rw [← hi', ← hj', h]))
  let S : ℝ := ∑ j : Fin (n + 1), ‖s.points j‖ ^ 2
  have hrow (i : Fin (n + 1)) : (n : ℝ) * d ^ 2 = ((n : ℝ) + 1) * ‖s.points i‖ ^ 2 + S := by
    have h1 : ∑ j : Fin (n + 1), dist (s.points i) (s.points j) ^ 2 = (n : ℝ) * d ^ 2 := by
      simp_rw [show ∀ j, dist (s.points i) (s.points j) ^ 2 = if j = i then 0 else d ^ 2 from
        fun j ↦ by by_cases hji : j = i; · subst hji; simp
                   · simp [hji, hdist i j (Ne.symm hji)],
        Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
      rw [show (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ j = i).card = n by
        simp [Finset.filter_ne'], nsmul_eq_mul]
    rw [show ∑ j : Fin (n + 1), dist (s.points i) (s.points j) ^ 2 =
        ((n : ℝ) + 1) * ‖s.points i‖ ^ 2 + S by
      simp_rw [dist_eq_norm, norm_sub_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hbar_sum, inner_zero_right]
      push_cast; simp [S]] at h1; exact h1.symm
  have hS : S = (n : ℝ) * d ^ 2 / 2 := by
    have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hrow i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at htot; push_cast at htot; nlinarith [htot]
  have hnorm_sq (i : Fin (n + 1)) : ‖s.points i‖ ^ 2 = (n : ℝ) * d ^ 2 / (2 * ((n : ℝ) + 1)) := by
    have hr := hrow i; rw [hS] at hr
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity] at hr ⊢; linarith
  let r : ℝ := d ^ 2 / 2
  have hgram (k j : Fin (n + 1)) :
      ⟪s.points k, s.points j⟫ = (if k = j then r else 0) - r / ((n : ℝ) + 1) := by
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    by_cases hkj : k = j
    · subst hkj; rw [real_inner_self_eq_norm_sq, hnorm_sq k]; simp only [↓reduceIte, r]
      field_simp [hpos]; ring
    · have hd2 : ‖s.points k - s.points j‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, hdist k j hkj]
      rw [norm_sub_sq_real, hnorm_sq k, hnorm_sq j] at hd2; simp only [hkj, ↓reduceIte, r]
      field_simp [hpos] at hd2 ⊢; linarith
  let L : ℝ := Real.sqrt (r / ((n + 1 : ℝ) * (n + 2 : ℝ)))
  refine ⟨L, Real.sqrt_pos.mpr (by positivity), ?_⟩
  have hspan : Submodule.span ℝ (Set.range s.points) = ⊤ := by
    have ha : affineSpan ℝ (Set.range s.points) = ⊤ := by
      rw [← affineSpan_convexHull (Set.range s.points), ← Affine.Simplex.closedSimplex_def]
      exact (show IsSimplex s.closedSimplex from ⟨inferInstance, s, rfl⟩).affineSpan_eq_top
    rw [eq_top_iff]; intro x _
    have hsub : vectorSpan ℝ (Set.range s.points) ≤ Submodule.span ℝ (Set.range s.points) := by
      rw [vectorSpan_def]; exact Submodule.span_le.mpr fun _ ⟨_, ha, _, hb, h⟩ ↦
        h ▸ Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
    simpa using hsub (by rw [← direction_affineSpan, ha]; simp :
      x -ᵥ (0 : E) ∈ vectorSpan ℝ (Set.range s.points))
  have hagree (j : Fin (n + 1)) :
      covarianceOp s.closedSimplex (s.points j) = (L ^ 2) • s.points j := by
    rw [covarianceOp_closedSimplex s (s.points j), hbar]; simp_rw [sub_zero, hgram _ j, sub_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hbar_sum, smul_zero, sub_zero,
      Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij]) (by simp)]
    simp only [↓reduceIte, smul_smul, L,
      Real.sq_sqrt (by positivity : 0 ≤ r / ((n + 1 : ℝ) * (n + 2 : ℝ)))]; congr 1; ring
  ext x
  refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ by simpa using hagree j) (by simp)
    (fun _ _ _ _ hy hz ↦ by simp [hy, hz]) (fun _ _ _ hy ↦ by simp [hy])
    (hspan ▸ Submodule.mem_top : x ∈ Submodule.span ℝ (Set.range s.points))

/-- **Equivalence of isotropy and regularity for centered unit-volume simplices**: a centered
unit-volume simplex is isotropic if and only if it is regular. -/
theorem isIsotropic_iff_isRegularSimplex_of_isSimplex {K : Set E}
    (hK : IsSimplex K) (hvol : volume.real K = 1) (hbar : barycenter K = 0) :
    IsIsotropic K ↔ IsRegularSimplex K := by
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hK
  have hbar_sum : ∑ i, s.points i = 0 := by
    have hb := barycenter_closedSimplex s; rw [hbar] at hb
    exact (smul_eq_zero.mp hb.symm).resolve_left (inv_ne_zero (by positivity))
  rw [isIsotropic_iff_covarianceOp_of_isCompact s.isCompact_closedSimplex]
  exact ⟨fun ⟨_, _, _, hL, hcov⟩ ↦ regular_of_isotropic_simplex s hbar hbar_sum hL hcov,
    fun hreg ↦ ⟨hvol, hbar, cov_of_regular_simplex s hbar hbar_sum hreg⟩⟩

/-- Every isotropic simplex is a regular simplex. -/
theorem isRegularSimplex_of_isSimplex_of_isIsotropic {K : Set E}
    (hK : IsSimplex K) (hiso : IsIsotropic K) : IsRegularSimplex K :=
  (isIsotropic_iff_isRegularSimplex_of_isSimplex hK hiso.1 hiso.2.1).mp hiso

/-- Every centered unit-volume regular simplex is isotropic. -/
theorem isIsotropic_of_isRegularSimplex {K : Set E}
    (hK : IsRegularSimplex K) (hvol : volume.real K = 1) (hbar : barycenter K = 0) :
    IsIsotropic K :=
  (isIsotropic_iff_isRegularSimplex_of_isSimplex hK.isSimplex hvol hbar).mpr hK

/-- In every positive dimension `n`, there exists an isotropic regular simplex in `ℝⁿ`. -/
theorem exists_isRegularSimplex_and_isIsotropic (n : ℕ) (hn : 0 < n) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsRegularSimplex K ∧ IsIsotropic K := by
  have hS : IsSimplex (TauCeti.fullSimplex n) :=
    Affine.Simplex.stdEuclideanSimplex_closedSimplex n ▸ isSimplex_stdEuclideanSimplex n
  obtain ⟨T, hT⟩ := exists_affineEquiv_isIsotropic (by simpa [finrank_euclideanSpace_fin] using hn)
    hS.isCompact.isBounded hS.nonempty_interior
  exact ⟨_, isRegularSimplex_of_isSimplex_of_isIsotropic
    ((isSimplex_image_linearEquiv T _).mpr (hS.vadd _)) hT, hT⟩

end RegularSimplex

/-! ### 5. Bourgain's slicing conjecture -/

section BourgainSlicing

/-- **Bourgain's slicing conjecture**: there exists $C > 0$, independent of dimension $n \ge 1$,
such that $L_K \le C$ for every compact convex body $K \subseteq \mathbb{R}^n$ with nonempty
interior ((under standard Lean axioms) `Prop`). -/
def BourgainSlicingConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty → isotropicConstant K ≤ C

/-- Definitional unfolding equality for `Convex.BourgainSlicingConjecture`. -/
theorem bourgainSlicingConjecture_def : BourgainSlicingConjecture =
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty → isotropicConstant K ≤ C) := rfl

/-- Definitional equivalence for `Convex.BourgainSlicingConjecture`. -/
@[simp, grind =] theorem bourgainSlicingConjecture_iff : BourgainSlicingConjecture ↔
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty → isotropicConstant K ≤ C := Iff.rfl

/-- **Symmetric Bourgain slicing conjecture**: restriction of Bourgain's slicing conjecture to
centrally symmetric convex bodies $K \subseteq \mathbb{R}^n$ ((under standard Lean axioms) `Prop`).
-/
def SymmetricBourgainSlicingConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCenteredSymmetricConvexBody K → isotropicConstant K ≤ C

/-- Definitional unfolding equality for `Convex.SymmetricBourgainSlicingConjecture`. -/
theorem symmetricBourgainSlicingConjecture_def : SymmetricBourgainSlicingConjecture =
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCenteredSymmetricConvexBody K → isotropicConstant K ≤ C) := rfl

/-- Definitional equivalence for `Convex.SymmetricBourgainSlicingConjecture`. -/
@[simp, grind =] theorem symmetricBourgainSlicingConjecture_iff :
    SymmetricBourgainSlicingConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsCenteredSymmetricConvexBody K → isotropicConstant K ≤ C := Iff.rfl

/-- Bourgain's slicing conjecture is equivalent to the uniform bound over isotropic bodies. -/
theorem bourgainSlicingConjecture_iff_isIsotropic :
    BourgainSlicingConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
        Convex ℝ K → IsCompact K → (interior K).Nonempty → IsIsotropic K →
          isotropicConstant K ≤ C := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n hn K hc hk hi _ ↦ h n hn K hc hk hi⟩,
    fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n hn K hconv hcmp hint ↦ ?_⟩⟩
  obtain ⟨T, hT⟩ := exists_affineEquiv_isIsotropic (by simpa [finrank_euclideanSpace_fin] using hn)
    hcmp.isBounded hint
  have hint' : (interior (T '' ((-barycenter K) +ᵥ K))).Nonempty := by
    rw [show (T : _ → _) '' _ = T.toContinuousLinearEquiv.toHomeomorph '' _ from rfl,
      ← T.toContinuousLinearEquiv.toHomeomorph.image_interior, interior_vadd]
    exact hint.vadd_set.image _
  simpa [isotropicConstant_image_linearEquiv, isotropicConstant_vadd] using
    h n hn _ ((hconv.vadd (-barycenter K)).linear_image T.toLinearMap)
      ((hcmp.vadd _).image T.toContinuousLinearEquiv.continuous) hint' hT

/-- The general Bourgain slicing conjecture implies its centrally symmetric restriction. -/
theorem symmetricBourgainSlicingConjecture_of_bourgainSlicingConjecture
    (h : BourgainSlicingConjecture) : SymmetricBourgainSlicingConjecture :=
  let ⟨C, hC, hB⟩ := h
  ⟨C, hC, fun n hn K hK ↦ hB n hn K hK.convex
    (Metric.isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded) ⟨0, hK.zero_mem_interior⟩⟩

end BourgainSlicing

/-! ### 6. Concrete witnesses and negative witnesses -/

section ConcreteWitnesses

private lemma closedSimplex_Icc {a b : ℝ} (hab : a < b) :
    ∃ s : Affine.Simplex ℝ ℝ (Module.finrank ℝ ℝ),
      Icc a b = s.closedSimplex ∧ s.points ⟨0, by simp⟩ = a ∧ s.points ⟨1, by simp⟩ = b := by
  have hr : Module.finrank ℝ ℝ + 1 = 1 + 1 := congrArg (· + 1) (Module.finrank_self ℝ)
  let p0 : Fin (1 + 1) → ℝ := fun i ↦ if i.val = 0 then a else b
  have hp0 : AffineIndependent ℝ p0 := (affineIndependent_iff_linearIndependent_sub_zero p0).mpr <|
    by rw [show (fun i : Fin 1 ↦ p0 i.succ - p0 0) = fun _ ↦ b - a by ext; simp [p0]]
       exact linearIndependent_unique_iff.mpr (sub_ne_zero.mpr hab.ne')
  refine ⟨⟨p0 ∘ Fin.cast hr, hp0.comp_embedding (finCongr hr).toEmbedding⟩, ?_, by simp [p0],
    by simp [p0]⟩
  rw [Affine.Simplex.closedSimplex_def, show Set.range (p0 ∘ Fin.cast hr) = {a, b} by
    ext x; simp only [Function.comp_apply, p0, mem_range, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ by split_ifs at h <;> simp [← h], fun h ↦ h.elim
      (fun ha ↦ ⟨Fin.cast hr.symm 0, by simp [ha]⟩) (fun hb ↦ ⟨Fin.cast hr.symm 1, by simp [hb]⟩)⟩,
    convexHull_pair, segment_eq_Icc hab.le]

private lemma sum_Icc_points {a b : ℝ} (s : Affine.Simplex ℝ ℝ (Module.finrank ℝ ℝ))
    (h0 : s.points ⟨0, by simp⟩ = a) (h1 : s.points ⟨1, by simp⟩ = b) (f : ℝ → ℝ) :
    ∑ i, f (s.points i) = f a + f b := by
  let e : Fin 2 ≃ Fin (Module.finrank ℝ ℝ + 1) := finCongr (by simp)
  rw [← e.sum_comp, Fin.sum_univ_two, show e 0 = ⟨0, by simp⟩ from by ext; simp [e],
    show e 1 = ⟨1, by simp⟩ from by ext; simp [e], h0, h1]

/-- The barycenter of a nontrivial closed interval `[a, b] ⊂ ℝ` is its midpoint `(a + b) / 2`. -/
theorem barycenter_Icc {a b : ℝ} (hab : a < b) : barycenter (Icc a b) = (a + b) / 2 := by
  obtain ⟨s, hs, h0, h1⟩ := closedSimplex_Icc hab
  rw [hs, barycenter_closedSimplex, sum_Icc_points s h0 h1 (fun x ↦ x), Module.finrank_self]
  norm_num; ring

/-- The covariance operator of `[a, b] ⊂ ℝ` is `((b - a) ^ 2 / 12) • LinearMap.id`. -/
theorem covarianceOp_Icc {a b : ℝ} (hab : a < b) :
    covarianceOp (Icc a b) = ((b - a) ^ 2 / 12) • LinearMap.id := by
  obtain ⟨s, hs, h0, h1⟩ := closedSimplex_Icc hab; apply LinearMap.ext; intro u
  rw [hs, covarianceOp_closedSimplex s u, ← hs, barycenter_Icc hab,
    sum_Icc_points s h0 h1 (fun x ↦ ⟪x - (a + b) / 2, u⟫ • (x - (a + b) / 2)), Module.finrank_self]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]; ring

/-- Every nontrivial closed interval `[a, b] ⊂ ℝ` has isotropic constant `1 / √12`. -/
theorem isotropicConstant_Icc {a b : ℝ} (hab : a < b) :
    isotropicConstant (Icc a b) = 1 / Real.sqrt 12 := by
  rw [isotropicConstant, covarianceOp_Icc hab, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self, Real.volume_real_Icc_of_le hab.le]
  simp only [Nat.cast_one, mul_one, div_one, pow_one, Real.rpow_one]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hab.le)]
  field_simp [(sub_pos.mpr hab).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 12)).ne']

/-- Squared isotropic constant of a nontrivial closed interval `[a, b] ⊂ ℝ`. -/
theorem isotropicConstant_Icc_sq {a b : ℝ} (hab : a < b) :
    (isotropicConstant (Icc a b)) ^ 2 = 1 / 12 := by
  rw [isotropicConstant_Icc hab, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- Every nontrivial closed interval `[a, b] ⊂ ℝ` is a regular 1-simplex. -/
theorem isRegularSimplex_Icc {a b : ℝ} (hab : a < b) : IsRegularSimplex (Icc a b) := by
  obtain ⟨s, hs, h0, h1⟩ := closedSimplex_Icc hab
  refine ⟨s, b - a, sub_pos.mpr hab, hs, fun i j hij ↦ ?_⟩
  have := Module.finrank_self ℝ
  rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi <;>
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
  · exact (hij (Fin.ext (by omega))).elim
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, show j = ⟨1, by omega⟩ from Fin.ext hj, h0, h1,
      Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
  · rw [show i = ⟨1, by omega⟩ from Fin.ext hi, show j = ⟨0, by omega⟩ from Fin.ext hj, h0, h1,
      Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]
  · exact (hij (Fin.ext (by omega))).elim

/-- Positive witness: `[-1/2, 1/2] ⊂ ℝ` is isotropic (with `L = 1 / √12`). -/
theorem isIsotropic_Icc_neg_half_half : IsIsotropic (Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hab : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  rw [isIsotropic_iff_covarianceOp_of_isCompact isCompact_Icc]
  exact ⟨by rw [Real.volume_real_Icc_of_le hab.le]; norm_num, by rw [barycenter_Icc hab]; norm_num,
    1 / Real.sqrt 12, by positivity,
    by rw [covarianceOp_Icc hab, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- Negative witness: `[0, 1] ⊂ ℝ` is not isotropic (barycenter is `1/2 ≠ 0`). -/
theorem not_isIsotropic_Icc_zero_one : ¬ IsIsotropic (Icc (0 : ℝ) 1) := fun h ↦ by
  have hb := h.2.1; rw [barycenter_Icc (zero_lt_one' ℝ)] at hb; norm_num at hb

/-- Negative witness: `[-1, 1] ⊂ ℝ` is not isotropic (`volume.real = 2 ≠ 1`). -/
theorem not_isIsotropic_Icc_neg_one_one : ¬ IsIsotropic (Icc (-1 : ℝ) 1) := fun h ↦ by
  have hv := h.1; rw [Real.volume_real_Icc_of_le (by norm_num)] at hv; norm_num at hv

/-- Negative witness: the empty set is not a regular simplex. -/
theorem not_isRegularSimplex_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ IsRegularSimplex (∅ : Set E) :=
  fun ⟨s, _, _, h, _⟩ ↦ let ⟨_, hx⟩ := h ▸ s.closedSimplex_nonempty; hx

/-- Negative witness: `TauCeti.fullSimplex 2` is not a regular simplex (edges `1, 1, √2`). -/
theorem not_isRegularSimplex_fullSimplex_two : ¬ IsRegularSimplex (TauCeti.fullSimplex 2) := by
  rintro ⟨s, d, _, hs, hdist⟩
  have hext : Set.range s.points = Set.range (Affine.Simplex.stdEuclideanSimplex 2).points := by
    rw [← extremePoints_closedSimplex s, ← hs, ← Affine.Simplex.stdEuclideanSimplex_closedSimplex 2,
      extremePoints_closedSimplex]
  obtain ⟨i₀, hi₀⟩ := hext ▸ mem_range_self (0 : Fin 3)
  obtain ⟨i₁, hi₁⟩ := hext ▸ mem_range_self (Fin.succ 0 : Fin 3)
  obtain ⟨i₂, hi₂⟩ := hext ▸ mem_range_self (Fin.succ 1 : Fin 3)
  rw [Affine.Simplex.stdEuclideanSimplex_points_zero 2] at hi₀
  rw [Affine.Simplex.stdEuclideanSimplex_points_succ 2 0] at hi₁
  rw [Affine.Simplex.stdEuclideanSimplex_points_succ 2 1] at hi₂
  have hd1 : d = 1 := by
    simpa [hi₀, hi₁, dist_zero_left, PiLp.norm_single] using (hdist i₀ i₁ fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (hi₀.symm.trans ((congrArg s.points h).trans hi₁))).symm
  have hne12 : i₁ ≠ i₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (hi₁.symm.trans ((congrArg s.points h).trans hi₂))
    simp at h0
  have hsq : d ^ 2 = ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      EuclideanSpace.single 1 1‖ ^ 2 := by
    rw [← hdist i₁ i₂ hne12, hi₁, hi₂, dist_eq_norm]
  rw [hd1, norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single,
    EuclideanSpace.inner_single_left] at hsq; norm_num at hsq

end ConcreteWitnesses

end Convex
