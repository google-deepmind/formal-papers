module

public import PaperLib.InformationTheory.Entropy.Euclidean
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Centered and Isotropic Log-Concave Probability Densities

Coordinate-free theory of centered, isotropic, and log-concave Lebesgue probability densities on
finite-dimensional real inner product spaces `E`, including interior support regularity,
Grünbaum's halfspace mass lower bound (`exp (-1)`), and supporting halfspaces bounded above by
the origin value.

## Main declarations

- **Density predicates and API**: `MeasureTheory.IsCenteredDensity`,
  `MeasureTheory.IsIsotropicDensity`, `MeasureTheory.IsLogConcaveDensity`,
  `MeasureTheory.IsIsotropicDensity.integral_norm_sq_mul_eq_finrank`,
  `MeasureTheory.IsIsotropicDensity.densitySecondMoment_eq_finrank`,
  `MeasureTheory.isIsotropicDensity_iff_euclidean`,
  `MeasureTheory.isLogConcaveDensity_iff_concaveOn_log`, `comp_linearIsometryEquiv`.
- **Interior support regularity**:
  `MeasureTheory.IsLogConcaveDensity.zero_mem_interior_support_of_isCentered`,
  `MeasureTheory.IsLogConcaveDensity.pos_at_zero_of_isCentered`,
  `MeasureTheory.IsLogConcaveDensity.continuousOn_interior_support`,
  `MeasureTheory.IsLogConcaveDensity.measurable_indicator_interior_support`,
  `MeasureTheory.IsLogConcaveDensity.logConcave_indicator_interior_support`,
  `MeasureTheory.IsLogConcaveDensity.indicator_interior_support_ae_eq`.
- **Grünbaum's inequality & halfspace separation**:
  `MeasureTheory.grunbaum_centered_logConcave`, `MeasureTheory.grunbaum_centered_logConcave_zero`,
  `MeasureTheory.grunbaum_centered_logConcave_lt`,
  `MeasureTheory.IsCenteredDensity.exists_halfspace_le_origin`,
  `MeasureTheory.IsIsotropicDensity.exists_halfspace_le_origin`, and positive/negative witnesses.

## References

* Alexander Barvinok, Mark Rudelson, *A quick estimate for the volume of a polyhedron*,
  arXiv:2112.06322 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section Densities

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- `φ : E → ℝ` is a **centered probability density**: unit-mass density with zero mean vector. -/
def IsCenteredDensity (φ : E → ℝ) : Prop :=
  InformationTheory.IsProbabilityDensity φ ∧ Integrable (fun x : E ↦ φ x • x) volume ∧
    InformationTheory.densityFirstMoment φ = 0

theorem isCenteredDensity_def (φ : E → ℝ) : IsCenteredDensity φ ↔
    InformationTheory.IsProbabilityDensity φ ∧ Integrable (fun x : E ↦ φ x • x) volume ∧
      InformationTheory.densityFirstMoment φ = 0 := Iff.rfl

@[simp, grind =] theorem isCenteredDensity_iff {φ : E → ℝ} : IsCenteredDensity φ ↔
    InformationTheory.IsProbabilityDensity φ ∧ Integrable (fun x : E ↦ φ x • x) volume ∧
      InformationTheory.densityFirstMoment φ = 0 := Iff.rfl

namespace IsCenteredDensity
/-- Extract `InformationTheory.IsProbabilityDensity` from `IsCenteredDensity`. -/
theorem isProbabilityDensity {φ : E → ℝ} (hφ : IsCenteredDensity φ) :
    InformationTheory.IsProbabilityDensity φ := hφ.1

/-- Extract `Integrable (fun x ↦ φ x • x)` from `IsCenteredDensity`. -/
theorem integrable_smul {φ : E → ℝ} (hφ : IsCenteredDensity φ) :
    Integrable (fun x : E ↦ φ x • x) volume := hφ.2.1

/-- Extract `densityFirstMoment φ = 0` from `IsCenteredDensity`. -/
theorem densityFirstMoment_eq_zero {φ : E → ℝ} (hφ : IsCenteredDensity φ) :
    InformationTheory.densityFirstMoment φ = 0 := hφ.2.2

/-- Every linear directional first moment `∫ x, ⟪v, x⟫ * φ x` vanishes for a centered density. -/
theorem integral_inner_mul_eq_zero {φ : E → ℝ} (hφ : IsCenteredDensity φ) (v : E) :
    ∫ x : E, ⟪v, x⟫ * φ x = 0 := by
  have h1 : (∫ x : E, (InnerProductSpace.toDual ℝ E v) (φ x • x)) = 0 := by
    rw [(InnerProductSpace.toDual ℝ E v).integral_comp_comm hφ.2.1,
      ← InformationTheory.densityFirstMoment_def, hφ.2.2, map_zero]
  exact (integral_congr_ae (ae_of_all _ fun x ↦ by
    change ⟪v, x⟫ * φ x = ⟪v, φ x • x⟫; rw [inner_smul_right, mul_comm])).trans h1

/-- A centered density has integrable directional linear moment `x ↦ ⟪v, x⟫ * φ x`. -/
theorem integrable_inner_mul {φ : E → ℝ} (hφ : IsCenteredDensity φ) (v : E) :
    Integrable (fun x : E ↦ ⟪v, x⟫ * φ x) volume :=
  ((InnerProductSpace.toDual ℝ E v).integrable_comp hφ.2.1).congr
    (ae_of_all _ fun x ↦ by change ⟪v, φ x • x⟫ = ⟪v, x⟫ * φ x; rw [inner_smul_right, mul_comm])
end IsCenteredDensity

/-- Almost-everywhere invariance of `IsCenteredDensity` when pointwise nonnegativity holds. -/
theorem isCenteredDensity_congr_ae {φ ψ : E → ℝ} (hφ : IsCenteredDensity φ)
    (hnn : ∀ x, 0 ≤ ψ x) (hae : φ =ᵐ[volume] ψ) : IsCenteredDensity ψ := by
  refine ⟨⟨hnn, hφ.1.integrable.congr hae, (integral_congr_ae hae).symm.trans hφ.1.integral_eq_one⟩,
    hφ.2.1.congr (hae.mono fun x hx ↦ by dsimp only; rw [hx]), ?_⟩
  rw [InformationTheory.densityFirstMoment_def, show (∫ x : E, ψ x • x) = ∫ x : E, φ x • x from
      integral_congr_ae (hae.symm.mono fun x hx ↦ by dsimp only; rw [hx]),
    ← InformationTheory.densityFirstMoment_def, hφ.2.2]

/-- `φ : E → ℝ` is an **isotropic probability density**: centered with identity covariance form. -/
def IsIsotropicDensity (φ : E → ℝ) : Prop :=
  IsCenteredDensity φ ∧ ∀ u v : E,
    Integrable (fun x : E ↦ ⟪x, u⟫ * ⟪x, v⟫ * φ x) volume ∧ ∫ x : E, ⟪x, u⟫ * ⟪x, v⟫ * φ x = ⟪u, v⟫

theorem isIsotropicDensity_def (φ : E → ℝ) : IsIsotropicDensity φ ↔ IsCenteredDensity φ ∧
    ∀ u v : E, Integrable (fun x : E ↦ ⟪x, u⟫ * ⟪x, v⟫ * φ x) volume ∧
      ∫ x : E, ⟪x, u⟫ * ⟪x, v⟫ * φ x = ⟪u, v⟫ := Iff.rfl

@[simp, grind =] theorem isIsotropicDensity_iff {φ : E → ℝ} : IsIsotropicDensity φ ↔
    IsCenteredDensity φ ∧ ∀ u v : E, Integrable (fun x : E ↦ ⟪x, u⟫ * ⟪x, v⟫ * φ x) volume ∧
      ∫ x : E, ⟪x, u⟫ * ⟪x, v⟫ * φ x = ⟪u, v⟫ := Iff.rfl

namespace IsIsotropicDensity
/-- Extract `IsCenteredDensity` from `IsIsotropicDensity`. -/
theorem isCenteredDensity {φ : E → ℝ} (hφ : IsIsotropicDensity φ) : IsCenteredDensity φ := hφ.1

/-- Extract `InformationTheory.IsProbabilityDensity` from `IsIsotropicDensity`. -/
theorem isProbabilityDensity {φ : E → ℝ} (hφ : IsIsotropicDensity φ) :
    InformationTheory.IsProbabilityDensity φ := hφ.1.1

/-- Directional second-moment identity `∫ x, ⟪x, u⟫ ^ 2 * φ x = ‖u‖ ^ 2`. -/
theorem integral_inner_sq_mul {φ : E → ℝ} (hφ : IsIsotropicDensity φ) (u : E) :
    ∫ x : E, ⟪x, u⟫ ^ 2 * φ x = ‖u‖ ^ 2 := by
  simpa only [sq, real_inner_self_eq_norm_sq] using (hφ.2 u u).2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_sq_mul_eq_sum_inner (φ : E → ℝ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) : (fun x : E ↦ ‖x‖ ^ 2 * φ x) =
      fun x ↦ ∑ i : Fin (Module.finrank ℝ E), ⟪x, b i⟫ * ⟪x, b i⟫ * φ x := by
  ext x; rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) x, mul_assoc]

/-- Every isotropic density has integrable `‖x‖ ^ 2 * φ x`. -/
theorem integrable_norm_sq_mul {φ : E → ℝ} (hφ : IsIsotropicDensity φ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * φ x) volume := by
  let b := stdOrthonormalBasis ℝ E; rw [norm_sq_mul_eq_sum_inner φ b]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hφ.2 (b i) (b i)).1

/-- Every isotropic density has finite second moment (`InformationTheory.HasFiniteSecondMoment`). -/
theorem hasFiniteSecondMoment {φ : E → ℝ} (hφ : IsIsotropicDensity φ) :
    InformationTheory.HasFiniteSecondMoment φ := ⟨hφ.1.1, hφ.integrable_norm_sq_mul⟩

/-- The second moment `∫ x, ‖x‖ ^ 2 * φ x` of an isotropic density equals `Module.finrank ℝ E`. -/
theorem integral_norm_sq_mul_eq_finrank {φ : E → ℝ} (hφ : IsIsotropicDensity φ) :
    ∫ x : E, ‖x‖ ^ 2 * φ x = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [norm_sq_mul_eq_sum_inner φ b, integral_finsetSum Finset.univ fun i _ ↦ (hφ.2 (b i) (b i)).1]
  simp_rw [(hφ.2 _ _).2, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- `InformationTheory.densitySecondMoment φ = Module.finrank ℝ E` for an isotropic density. -/
theorem densitySecondMoment_eq_finrank {φ : E → ℝ} (hφ : IsIsotropicDensity φ) :
    InformationTheory.densitySecondMoment φ = Module.finrank ℝ E :=
  hφ.integral_norm_sq_mul_eq_finrank
end IsIsotropicDensity

/-- `φ : E → ℝ` is a **log-concave probability density** (`TauCeti.LogConcave (ofReal ∘ φ)`). -/
def IsLogConcaveDensity (φ : E → ℝ) : Prop :=
  InformationTheory.IsProbabilityDensity φ ∧ TauCeti.LogConcave (fun x : E ↦ ENNReal.ofReal (φ x))

theorem isLogConcaveDensity_def (φ : E → ℝ) : IsLogConcaveDensity φ ↔
    InformationTheory.IsProbabilityDensity φ ∧
      TauCeti.LogConcave (fun x : E ↦ ENNReal.ofReal (φ x)) := Iff.rfl

@[simp, grind =] theorem isLogConcaveDensity_iff {φ : E → ℝ} : IsLogConcaveDensity φ ↔
    InformationTheory.IsProbabilityDensity φ ∧
      TauCeti.LogConcave (fun x : E ↦ ENNReal.ofReal (φ x)) := Iff.rfl

namespace IsLogConcaveDensity
/-- Extract `InformationTheory.IsProbabilityDensity` from `IsLogConcaveDensity`. -/
theorem isProbabilityDensity {φ : E → ℝ} (hφ : IsLogConcaveDensity φ) :
    InformationTheory.IsProbabilityDensity φ := hφ.1

/-- Extract `TauCeti.LogConcave` from `IsLogConcaveDensity`. -/
theorem logConcave {φ : E → ℝ} (hφ : IsLogConcaveDensity φ) :
    TauCeti.LogConcave (fun x : E ↦ ENNReal.ofReal (φ x)) := hφ.2

/-- The algebraic support `Function.support φ` of a log-concave density is convex. -/
theorem convex_support {φ : E → ℝ} (hφ : IsLogConcaveDensity φ) :
    Convex ℝ (Function.support φ) := by
  have hsupp : Function.support (fun x : E ↦ ENNReal.ofReal (φ x)) = Function.support φ := by
    ext x; simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hφ.1.nonneg x) (Ne.symm h)⟩
  exact hsupp ▸ hφ.2.convex_support
end IsLogConcaveDensity

/-- Log-concave density characterization via convexity of `support φ` and concavity of `log ∘ φ`. -/
theorem isLogConcaveDensity_iff_concaveOn_log {φ : E → ℝ} :
    IsLogConcaveDensity φ ↔ InformationTheory.IsProbabilityDensity φ ∧
      Convex ℝ (Function.support φ) ∧ ConcaveOn ℝ (Function.support φ) (Real.log ∘ φ) := by
  refine ⟨fun hφ ↦ ⟨hφ.1, hφ.convex_support, hφ.convex_support, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun ⟨hprob, hsupp, hconc⟩ ↦ ⟨hprob, TauCeti.logConcave_def.mpr fun x y a b ha hb hab ↦ ?_⟩⟩
  · have hfx : 0 < φ x := lt_of_le_of_ne (hφ.1.nonneg x) (Ne.symm (Function.mem_support.mp hx))
    have hfy : 0 < φ y := lt_of_le_of_ne (hφ.1.nonneg y) (Ne.symm (Function.mem_support.mp hy))
    have hlc := hφ.2.rpow_mul_rpow_le (x := x) (y := y) ha hb hab
    rw [ENNReal.ofReal_rpow_of_nonneg hfx.le ha, ENNReal.ofReal_rpow_of_nonneg hfy.le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx.le a),
      ENNReal.ofReal_le_ofReal_iff (hφ.1.nonneg _)] at hlc
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hfx a) (Real.rpow_pos_of_pos hfy b)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos hfx a).ne' (Real.rpow_pos_of_pos hfy b).ne',
      Real.log_rpow hfx, Real.log_rpow hfy] at hlog
    simpa only [Function.comp_apply, smul_eq_mul] using hlog
  · rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
    rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
    rcases (hprob.nonneg x).eq_or_lt with hx0 | hfx; · simp [← hx0, ENNReal.zero_rpow_of_pos ha_pos]
    rcases (hprob.nonneg y).eq_or_lt with hy0 | hfy; · simp [← hy0, ENNReal.zero_rpow_of_pos hb_pos]
    have hx_mem : x ∈ Function.support φ := Function.mem_support.mpr hfx.ne'
    have hy_mem : y ∈ Function.support φ := Function.mem_support.mpr hfy.ne'
    have hfxy : 0 < φ (a • x + b • y) := lt_of_le_of_ne (hprob.nonneg _)
      (Ne.symm (Function.mem_support.mp (hsupp hx_mem hy_mem ha hb hab)))
    have hc := hconc.2 hx_mem hy_mem ha hb hab; simp only [Function.comp_apply, smul_eq_mul] at hc
    rw [← Real.log_rpow hfx, ← Real.log_rpow hfy,
      ← Real.log_mul (Real.rpow_pos_of_pos hfx a).ne' (Real.rpow_pos_of_pos hfy b).ne',
      Real.log_le_log_iff
        (mul_pos (Real.rpow_pos_of_pos hfx a) (Real.rpow_pos_of_pos hfy b)) hfxy] at hc
    rw [ENNReal.ofReal_rpow_of_nonneg hfx.le ha, ENNReal.ofReal_rpow_of_nonneg hfy.le hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hfx.le a)]
    exact ENNReal.ofReal_le_ofReal hc

private lemma isProbabilityDensity_comp_linearIsometryEquiv {φ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ) (e : F ≃ₗᵢ[ℝ] E) :
    InformationTheory.IsProbabilityDensity (φ ∘ e) :=
  ⟨fun y ↦ hφ.nonneg (e y),
    (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hφ.integrable,
    (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding φ).trans
      hφ.integral_eq_one⟩

/-- Precomposing a centered density with a linear isometry equivalence preserves centeredness. -/
theorem IsCenteredDensity.comp_linearIsometryEquiv {φ : E → ℝ} (hφ : IsCenteredDensity φ)
    (e : F ≃ₗᵢ[ℝ] E) : IsCenteredDensity (φ ∘ e) := by
  have he := e.measurePreserving
  have h1 := (he.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr hφ.2.1
  have hsmul : (fun y : F ↦ (φ ∘ e) y • y) = fun y ↦ e.symm (φ (e y) • e y) := funext fun y ↦ by
    simp only [Function.comp_apply, map_smul, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨isProbabilityDensity_comp_linearIsometryEquiv hφ.1 e,
    hsmul ▸ e.symm.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h1, ?_⟩
  have hcomm : (∫ y : F, e.symm (φ (e y) • e y)) = e.symm (∫ y : F, φ (e y) • e y) := by
    simpa using e.symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm h1
  rw [InformationTheory.densityFirstMoment_def, hsmul, hcomm,
    he.integral_comp e.toHomeomorph.measurableEmbedding (fun x : E ↦ φ x • x),
    ← InformationTheory.densityFirstMoment_def, hφ.2.2, map_zero]

/-- Linear isometry equivalences preserve `IsCenteredDensity`. -/
theorem isCenteredDensity_comp_linearIsometryEquiv_iff {φ : E → ℝ} (e : F ≃ₗᵢ[ℝ] E) :
    IsCenteredDensity (φ ∘ e) ↔ IsCenteredDensity φ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_linearIsometryEquiv e.symm,
    fun h ↦ h.comp_linearIsometryEquiv e⟩

/-- Precomposing an isotropic density with a linear isometry equivalence preserves isotropy. -/
theorem IsIsotropicDensity.comp_linearIsometryEquiv {φ : E → ℝ} (hφ : IsIsotropicDensity φ)
    (e : F ≃ₗᵢ[ℝ] E) : IsIsotropicDensity (φ ∘ e) := by
  refine ⟨hφ.1.comp_linearIsometryEquiv e, fun u v ↦ ?_⟩
  have heq : (fun y : F ↦ ⟪y, u⟫ * ⟪y, v⟫ * (φ ∘ e) y) =
      fun y ↦ ⟪e y, e u⟫ * ⟪e y, e v⟫ * φ (e y) :=
    funext fun y ↦ by simp only [Function.comp_apply, LinearIsometryEquiv.inner_map_map]
  refine ⟨heq ▸ (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mpr
    ((hφ.2 (e u) (e v)).1), ?_⟩
  rw [heq, e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x : E ↦ ⟪x, e u⟫ * ⟪x, e v⟫ * φ x), (hφ.2 (e u) (e v)).2,
    LinearIsometryEquiv.inner_map_map]

/-- Linear isometry equivalences preserve `IsIsotropicDensity`. -/
theorem isIsotropicDensity_comp_linearIsometryEquiv_iff {φ : E → ℝ} (e : F ≃ₗᵢ[ℝ] E) :
    IsIsotropicDensity (φ ∘ e) ↔ IsIsotropicDensity φ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_linearIsometryEquiv e.symm,
    fun h ↦ h.comp_linearIsometryEquiv e⟩

/-- Precomposing a log-concave density with a linear isometry equivalence preserves
log-concavity. -/
theorem IsLogConcaveDensity.comp_linearIsometryEquiv {φ : E → ℝ} (hφ : IsLogConcaveDensity φ)
    (e : F ≃ₗᵢ[ℝ] E) : IsLogConcaveDensity (φ ∘ e) :=
  ⟨isProbabilityDensity_comp_linearIsometryEquiv hφ.1 e,
    hφ.2.comp_affineMap e.toLinearEquiv.toLinearMap.toAffineMap⟩

/-- Linear isometry equivalences preserve `IsLogConcaveDensity`. -/
theorem isLogConcaveDensity_comp_linearIsometryEquiv_iff {φ : E → ℝ} (e : F ≃ₗᵢ[ℝ] E) :
    IsLogConcaveDensity (φ ∘ e) ↔ IsLogConcaveDensity φ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_linearIsometryEquiv e.symm,
    fun h ↦ h.comp_linearIsometryEquiv e⟩

/-- Coordinate-basis characterization of isotropic densities on `EuclideanSpace ℝ (Fin m)`. -/
theorem isIsotropicDensity_iff_euclidean {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsIsotropicDensity φ ↔ IsCenteredDensity φ ∧
      ∀ i j : Fin m, Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ x i * x j * φ x) volume ∧
        ∫ x : EuclideanSpace ℝ (Fin m), x i * x j * φ x = if i = j then 1 else 0 := by
  refine ⟨fun hφ ↦ ⟨hφ.1, fun i j ↦ ?_⟩, fun ⟨hcent, hcoord⟩ ↦ ⟨hcent, fun u v ↦ ?_⟩⟩
  · have heq : (fun x : EuclideanSpace ℝ (Fin m) ↦ x i * x j * φ x) = fun x ↦
        ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ * ⟪x, EuclideanSpace.single j (1 : ℝ)⟫ * φ x :=
      funext fun x ↦ by simp [EuclideanSpace.inner_single_right]
    rw [heq]; refine ⟨(hφ.2 _ _).1, ?_⟩
    rw [(hφ.2 _ _).2, EuclideanSpace.inner_single_right]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · have hexp : (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, u⟫ * ⟪x, v⟫ * φ x) =
        fun x ↦ ∑ i : Fin m, ∑ j : Fin m, (u i * v j) * (x i * x j * φ x) := by
      ext x; simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij (i j : Fin m) := (hcoord i j).1.const_mul (u i * v j)
    refine ⟨hexp ▸ integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j, ?_⟩
    rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j, integral_const_mul,
      fun i j ↦ (hcoord i j).2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

end Densities

section InteriorSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsLogConcaveDensity

/-- For any centered log-concave probability density `φ`, `0 ∈ interior (Function.support φ)`. -/
theorem zero_mem_interior_support_of_isCentered {φ : E → ℝ}
    (hcent : IsCenteredDensity φ) (hlc : IsLogConcaveDensity φ) :
    (0 : E) ∈ interior (Function.support φ) := by
  let S : Set E := Function.support φ
  by_cases hne : (interior S).Nonempty
  · by_contra h0
    obtain ⟨f, hf⟩ :=
      geometric_hahn_banach_point_open hlc.convex_support.interior isOpen_interior h0
    rw [map_zero] at hf; let g : E → ℝ := fun x ↦ φ x * f x
    have hg_int : Integrable g volume := (f.toContinuousLinearMap.integrable_comp hcent.2.1).congr
      (ae_of_all _ fun x ↦ by simp [g, smul_eq_mul])
    have hg_zero : ∫ x : E, g x = 0 := by
      have h0' : ∫ x : E, f.toContinuousLinearMap (φ x • x) = 0 := by
        rw [f.toContinuousLinearMap.integral_comp_comm hcent.2.1,
          ← InformationTheory.densityFirstMoment_def, hcent.2.2, map_zero]
      simpa [g, smul_eq_mul] using h0'
    have hae : ∀ᵐ x : E ∂volume, x ∉ frontier S :=
      ae_iff.mpr (by simp_rw [not_not]; exact hlc.convex_support.addHaar_frontier volume)
    have hg_nn : 0 ≤ᵐ[volume] g := hae.mono fun x hx ↦ by
      by_cases hxS : x ∈ S
      · by_cases hxI : x ∈ interior S
        · exact mul_nonneg (hlc.1.nonneg x) (hf x hxI).le
        · exact absurd ⟨subset_closure hxS, hxI⟩ hx
      · simp [g, Function.notMem_support.mp hxS]
    refine (isOpen_interior.measure_pos volume hne).ne' (measure_mono_null (fun x hx ↦ ?_)
      ((integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_zero))
    exact mul_ne_zero (lt_of_le_of_ne (hlc.1.nonneg x)
      (Ne.symm (Function.mem_support.mp (interior_subset hx)))).ne' (hf x hx).ne'
  · have hS_null : volume S = 0 := measure_mono_null (subset_affineSpan ℝ S)
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ S) fun htop ↦
        hne (hlc.convex_support.interior_nonempty_iff_affineSpan_eq_top.mpr htop))
    have hφ_ae0 : φ =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      refine ae_iff.mpr ?_; convert hS_null using 2; ext x; simp [S]
    linarith [hlc.1.integral_eq_one, show ∫ x : E, φ x = 0 by
      rw [integral_congr_ae hφ_ae0, integral_zero]]

/-- A centered log-concave probability density is strictly positive at the origin. -/
theorem pos_at_zero_of_isCentered {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) : 0 < φ 0 :=
  lt_of_le_of_ne (hlc.1.nonneg 0) (Ne.symm (Function.mem_support.mp
    (interior_subset (hlc.zero_mem_interior_support_of_isCentered hcent))))

/-- Any log-concave density `φ` is continuous on `interior (Function.support φ)`. -/
theorem continuousOn_interior_support {φ : E → ℝ} (hlc : IsLogConcaveDensity φ) :
    ContinuousOn φ (interior (Function.support φ)) :=
  (continuousOn_exp.comp (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2.2.continuousOn_interior
    (fun _ _ ↦ Set.mem_univ _)).congr fun x hx ↦
      (Real.exp_log (lt_of_le_of_ne (hlc.1.nonneg x)
        (Ne.symm (Function.mem_support.mp (interior_subset hx))))).symm

/-- `(interior (Function.support φ)).indicator φ` is measurable for any log-concave density `φ`. -/
theorem measurable_indicator_interior_support {φ : E → ℝ} (hlc : IsLogConcaveDensity φ) :
    Measurable ((interior (Function.support φ)).indicator φ) := by
  classical
  rw [show (interior (Function.support φ)).indicator φ =
      (interior (Function.support φ)).piecewise φ 0 from funext fun x ↦ by
    by_cases hx : x ∈ interior (Function.support φ) <;> simp [hx]]
  exact hlc.continuousOn_interior_support.measurable_piecewise continuous_zero.continuousOn
    isOpen_interior.measurableSet

/-- Restricting a log-concave density to `interior (Function.support φ)` preserves
`TauCeti.LogConcave`. -/
theorem logConcave_indicator_interior_support {φ : E → ℝ} (hlc : IsLogConcaveDensity φ) :
    TauCeti.LogConcave
      (fun x : E ↦ ENNReal.ofReal ((interior (Function.support φ)).indicator φ x)) := by
  rw [show (fun x : E ↦ ENNReal.ofReal ((interior (Function.support φ)).indicator φ x)) =
      (fun x ↦ ENNReal.ofReal (φ x)) *
        (interior (Function.support φ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) by
    ext x; by_cases hx : x ∈ interior (Function.support φ) <;> simp [hx]]
  exact hlc.2.mul (hlc.convex_support.interior.logConcave_indicator 1)

/-- `φ` agrees almost everywhere with `(interior (Function.support φ)).indicator φ`. -/
theorem indicator_interior_support_ae_eq {φ : E → ℝ} (hlc : IsLogConcaveDensity φ) :
    (interior (Function.support φ)).indicator φ =ᵐ[volume] φ := by
  have hae : ∀ᵐ x : E ∂volume, x ∉ frontier (Function.support φ) :=
    ae_iff.mpr (by simp_rw [not_not]; exact hlc.convex_support.addHaar_frontier volume)
  filter_upwards [hae] with x hx
  by_cases hxI : x ∈ interior (Function.support φ)
  · simp [hxI]
  · simp [hxI, Function.notMem_support.mp (fun h ↦ hx ⟨subset_closure h, hxI⟩)]

/-- Restricting a log-concave density to `interior (support φ)` yields a log-concave density. -/
theorem indicator_interior_support {φ : E → ℝ} (hlc : IsLogConcaveDensity φ) :
    IsLogConcaveDensity ((interior (Function.support φ)).indicator φ) :=
  ⟨⟨fun x ↦ indicator_nonneg (fun y _ ↦ hlc.1.nonneg y) x,
    hlc.1.integrable.congr hlc.indicator_interior_support_ae_eq.symm,
    (integral_congr_ae hlc.indicator_interior_support_ae_eq).trans hlc.1.integral_eq_one⟩,
    hlc.logConcave_indicator_interior_support⟩

end IsLogConcaveDensity

/-- Restricting a centered log-concave density to `interior (support φ)` preserves centeredness. -/
theorem IsCenteredDensity.indicator_interior_support {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) :
    IsCenteredDensity ((interior (Function.support φ)).indicator φ) :=
  isCenteredDensity_congr_ae hcent (fun x ↦ indicator_nonneg (fun y _ ↦ hlc.1.nonneg y) x)
    hlc.indicator_interior_support_ae_eq.symm

end InteriorSupport

section GrunbaumLogConcave

private lemma integral_Iic_add_Ici {f : ℝ → ℝ} (hf : Integrable f volume) :
    (∫ t in Iic (0 : ℝ), f t) + (∫ t in Ici (0 : ℝ), f t) = ∫ t, f t := by
  rw [integral_Ici_eq_integral_Ioi, ← setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi hf.integrableOn hf.integrableOn, Iic_union_Ioi, setIntegral_univ]

private lemma integrableOn_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t)) (Ioi a) := by
  let d : ℝ := c / 2; have hd : 0 < d := half_pos hc
  refine ((integrableOn_exp_mul_Ioi (by linarith : -d < 0) a).const_mul
      (max d⁻¹ (|a| * Real.exp (-d * a)))).mono'
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-c * t)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show Real.exp (-c * t) = Real.exp (-d * t) * Real.exp (-d * t) by
      rw [← Real.exp_add]; congr 1; simp only [d]; ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases ht0 : 0 ≤ t
  · refine le_trans ?_ (le_max_left _ _); rw [abs_of_nonneg ht0]
    have h2 : t * Real.exp (-d * t) * d ≤ 1 := by
      rw [show t * Real.exp (-d * t) * d = (d * t) * (Real.exp (d * t))⁻¹ by
        rw [show -d * t = -(d * t) by ring, Real.exp_neg]; ring]
      exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (d * t)])
        (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')
    calc t * Real.exp (-d * t) = (t * Real.exp (-d * t) * d) * d⁻¹ := by field_simp [hd.ne']
      _ ≤ 1 * d⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hd.le)
      _ = d⁻¹ := one_mul _
  · push Not at ht0; have hta : a < t := mem_Ioi.mp ht
    have habs : |t| ≤ |a| := by rw [abs_of_neg ht0]; exact (neg_lt_neg hta).le.trans (neg_le_abs a)
    exact le_trans (mul_le_mul habs (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hta.le (by linarith))) (Real.exp_pos _).le (abs_nonneg a))
      (le_max_right _ _)

private lemma integral_Icc_exp_neg_mul {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a ≤ b) :
    ∫ t : ℝ in Icc a b, Real.exp (-c * t) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-c * t) / c
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt F (Real.exp (-c * t)) t := fun t _ ↦ by
    convert ((by simpa using (hasDerivAt_id t).const_mul (-c) :
      HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t).exp.neg).div_const c using 1
    field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).intervalIntegrable a b)]
  simp only [F]; ring

private lemma integral_mul_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ t : ℝ in Ioi a, t * Real.exp (-c * t) = (a / c + 1 / c ^ 2) * Real.exp (-c * a) := by
  let F : ℝ → ℝ := fun t ↦ -(t / c + 1 / c ^ 2) * Real.exp (-c * t)
  have hderiv : ∀ t ∈ Ici a, HasDerivAt F (t * Real.exp (-c * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s / c + 1 / c ^ 2)) (-(1 / c)) t := by
      convert (hasDerivAt_const t (0 : ℝ)).sub
        (((hasDerivAt_id t).div_const c).add_const (1 / c ^ 2)) using 1 <;> [ext s; skip] <;> simp
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id t).const_mul (-c) :
        HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t).exp
    convert hlin.mul hexp using 1; field_simp [hc.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
    have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    rw [show F = fun t : ℝ ↦ -(c⁻¹ * (t * Real.exp (-c * t))) -
        (c ^ 2)⁻¹ * Real.exp (-c * t) by ext t; simp only [F]; ring]
    simpa using ((tendsto_const_nhds (x := -(c⁻¹))).mul ht1).sub
      ((tendsto_const_nhds (x := (c ^ 2)⁻¹)).mul ht0)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_Ioi hc a) htend,
    zero_sub]; simp only [F]; ring

private lemma setIntegral_mul_le_of_eq_integral_of_ae_sign_real {s : Set ℝ}
    {f h : ℝ → ℝ} {c : ℝ} (hf : IntegrableOn f s) (hh : IntegrableOn h s)
    (htf : IntegrableOn (fun t ↦ t * f t) s) (hth : IntegrableOn (fun t ↦ t * h t) s)
    (heq : ∫ t in s, (h t - f t) = 0)
    (hnn : ∀ᵐ t ∂volume.restrict s, 0 ≤ (t - c) * (h t - f t)) :
    ∫ t in s, t * f t ≤ ∫ t in s, t * h t := by
  have hge : 0 ≤ ∫ t in s, (t - c) * (h t - f t) := integral_nonneg_of_ae hnn
  rw [show (fun t ↦ (t - c) * (h t - f t)) = fun t ↦ (t * h t - t * f t) - c * (h t - f t) from
      funext fun t ↦ by ring,
    integral_sub (f := fun t ↦ t * h t - t * f t) (g := fun t ↦ c * (h t - f t))
      (hth.sub htf) ((hh.sub hf).const_mul c),
    integral_sub hth htf, integral_const_mul, heq, mul_zero, sub_zero] at hge; linarith

private lemma grunbaum_1d_half_pos {g : ℝ → ℝ} (hcent : IsCenteredDensity g) :
    0 < ∫ t in Ici (0 : ℝ), g t := by
  have htg_int : Integrable (fun t : ℝ ↦ t * g t) volume := by
    simpa [smul_eq_mul, mul_comm] using hcent.2.1
  have hsplit_g := (integral_Iic_add_Ici hcent.1.integrable).trans hcent.1.integral_eq_one
  have hsplit_tg := (integral_Iic_add_Ici htg_int).trans
    (by simpa using hcent.integral_inner_mul_eq_zero (1 : ℝ))
  refine (setIntegral_nonneg measurableSet_Ici fun t _ ↦ hcent.1.nonneg t).lt_of_ne' fun h0 ↦ ?_
  have hae_pos := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hcent.1.nonneg)
    hcent.1.integrable.integrableOn).mp h0
  have htg_pos0 : ∫ t in Ici (0 : ℝ), t * g t = 0 :=
    integral_eq_zero_of_ae (hae_pos.mono fun t ht ↦ by simp [ht])
  have hneg_zero : ∫ t in Iic (0 : ℝ), (-t) * g t = 0 := by
    rw [show (fun t : ℝ ↦ (-t) * g t) = fun t ↦ -(t * g t) from funext fun t ↦ by ring,
      integral_neg]; linarith
  have hae_neg := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦
      mul_nonneg (by linarith [mem_Iic.mp ht]) (hcent.1.nonneg t))
    (htg_int.neg.congr (ae_of_all _ fun t ↦ by simp [neg_mul])).integrableOn).mp hneg_zero
  have hg_neg0 : ∫ t in Iic (0 : ℝ), g t = 0 := integral_eq_zero_of_ae (by
    filter_upwards [hae_neg, ae_mono Measure.restrict_le_self (ae_iff.mpr (by simp) :
      ∀ᵐ t : ℝ, t ≠ 0)] with t ht ht0
    exact (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr ht0))
  linarith [hsplit_g, h0]

private lemma grunbaum_1d_beta_bounds {g : ℝ → ℝ} (hcent : IsCenteredDensity g) :
    (∫ t in Iic (0 : ℝ), g t) + (∫ t in Ici (0 : ℝ), g t) = 1 ∧
      (∫ t in Iic (0 : ℝ), t * g t) + (∫ t in Ici (0 : ℝ), t * g t) = 0 ∧
      0 < (∫ t in Ici (0 : ℝ), g t) ∧ (∫ t in Ici (0 : ℝ), g t) < 1 := by
  have htg_int : Integrable (fun t : ℝ ↦ t * g t) volume := by
    simpa [smul_eq_mul, mul_comm] using hcent.2.1
  have hsplit_g := (integral_Iic_add_Ici hcent.1.integrable).trans hcent.1.integral_eq_one
  have hsplit_tg := (integral_Iic_add_Ici htg_int).trans
    (by simpa using hcent.integral_inner_mul_eq_zero (1 : ℝ))
  have hpos := grunbaum_1d_half_pos (hcent.comp_linearIsometryEquiv
    (LinearIsometryEquiv.neg ℝ (E := ℝ)))
  have hneg_eq : (∫ t in Ici (0 : ℝ), (g ∘ LinearIsometryEquiv.neg ℝ (E := ℝ)) t) =
      ∫ t in Iic (0 : ℝ), g t := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Iic,
      ← integral_neg_eq_self (fun t ↦ (Iic (0 : ℝ)).indicator g t)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      change (Ici (0 : ℝ)).indicator (fun s ↦ g (-s)) t = (Iic (0 : ℝ)).indicator g (-t)
      by_cases ht : 0 ≤ t <;> simp [ht])
  exact ⟨hsplit_g, hsplit_tg, grunbaum_1d_half_pos hcent, by linarith⟩

private lemma grunbaum_1d_exp_integrals {g0 β c₀ a' : ℝ} (hg0 : 0 < g0) (hβ_pos : 0 < β)
    (hβ_lt : β < 1) (hc₀ : c₀ = g0 / β) (ha' : a' = Real.log β / c₀) :
    let h₀ : ℝ → ℝ := fun t ↦ g0 * Real.exp (-c₀ * t)
    let h : ℝ → ℝ := (Ici a').indicator h₀
    Integrable h volume ∧ Integrable (fun t ↦ t * h t) volume ∧
      ∫ t in Ici (0 : ℝ), h t = β ∧ ∫ t in Iic (0 : ℝ), h t = 1 - β ∧
      ∫ t : ℝ, t * h t = (1 + Real.log β) / c₀ := by
  intro h₀ h
  have hc₀_pos : 0 < c₀ := hc₀ ▸ div_pos hg0 hβ_pos
  have ha'_neg : a' < 0 := ha' ▸ div_neg_of_neg_of_pos (Real.log_neg hβ_pos hβ_lt) hc₀_pos
  refine ⟨by rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
             exact (integrableOn_exp_mul_Ioi (by linarith : -c₀ < 0) a').const_mul g0,
    by rw [show (fun t ↦ t * h t) = (Ici a').indicator (fun t ↦ t * h₀ t) by
             ext t; by_cases ht : t ∈ Ici a' <;> simp [h, ht],
           integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
       exact IntegrableOn.congr_fun ((integrableOn_mul_exp_neg_Ioi hc₀_pos a').const_mul g0)
         (fun t _ ↦ by simp [h₀, mul_left_comm]) measurableSet_Ioi, ?_, ?_, ?_⟩
  · rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      indicator_of_mem (ha'_neg.le.trans (mem_Ioi.mp ht).le) h₀]
    change ∫ t in Ioi (0 : ℝ), g0 * Real.exp (-c₀ * t) = β
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c₀ < 0) 0, neg_div_neg_eq,
      mul_zero, Real.exp_zero, hc₀]; field_simp [hβ_pos.ne', hg0.ne']
  · rw [show ∫ t in Iic (0 : ℝ), h t = ∫ t in Icc a' 0, h₀ t by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ≤ 0 <;> by_cases hta : a' ≤ t <;> simp [h, ht, hta]]
    change ∫ t in Icc a' 0, g0 * Real.exp (-c₀ * t) = 1 - β
    rw [integral_const_mul, integral_Icc_exp_neg_mul hc₀_pos ha'_neg.le, mul_zero, Real.exp_zero,
      show -c₀ * a' = -Real.log β by rw [ha']; field_simp [hc₀_pos.ne'],
      Real.exp_neg, Real.exp_log hβ_pos, hc₀]; field_simp [hβ_pos.ne', hg0.ne']
  · rw [show (fun t ↦ t * h t) = (Ici a').indicator (fun t ↦ t * h₀ t) by
        ext t; by_cases ht : t ∈ Ici a' <;> simp [h, ht],
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      show (∫ t in Ioi a', t * h₀ t) = g0 * ∫ t in Ioi a', t * Real.exp (-c₀ * t) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [h₀]; ring,
      integral_mul_exp_neg_mul_Ioi hc₀_pos a',
      show -c₀ * a' = -Real.log β by rw [ha']; field_simp [hc₀_pos.ne'],
      Real.exp_neg, Real.exp_log hβ_pos, ha', hc₀]; field_simp [hβ_pos.ne', hg0.ne']; ring

private lemma grunbaum_one_dim_logConcave {g : ℝ → ℝ} (hcent : IsCenteredDensity g)
    (hlc : IsLogConcaveDensity g) (hg0 : 0 < g 0) :
    Real.exp (-1) ≤ ∫ t in Ici (0 : ℝ), g t := by
  set β : ℝ := ∫ t in Ici (0 : ℝ), g t with hβ_def
  set α : ℝ := ∫ t in Iic (0 : ℝ), g t with hα_def
  obtain ⟨hsplit_g, hsplit_tg, hβ_pos', hβ_lt'⟩ := grunbaum_1d_beta_bounds hcent
  have hβ_pos : 0 < β := hβ_def ▸ hβ_pos'; have hβ_lt : β < 1 := hβ_def ▸ hβ_lt'
  have htg_int : Integrable (fun t : ℝ ↦ t * g t) volume := by
    simpa [smul_eq_mul, mul_comm] using hcent.2.1
  set c₀ : ℝ := g 0 / β; have hc₀_pos : 0 < c₀ := div_pos hg0 hβ_pos
  set a' : ℝ := Real.log β / c₀
  have ha'_neg : a' < 0 := div_neg_of_neg_of_pos (Real.log_neg hβ_pos hβ_lt) hc₀_pos
  let h₀ : ℝ → ℝ := fun t ↦ g 0 * Real.exp (-c₀ * t); let h : ℝ → ℝ := (Ici a').indicator h₀
  obtain ⟨hh_int, hth_int, hh_pos_int, hh_neg_int_1, hth_tot⟩ :=
    grunbaum_1d_exp_integrals hg0 hβ_pos hβ_lt (rfl : c₀ = g 0 / β) (rfl : a' = Real.log β / c₀)
  have hh_neg_int : ∫ t in Iic (0 : ℝ), h t = α := by linarith
  obtain ⟨hS_conv, hconc⟩ := (isLogConcaveDensity_iff_concaveOn_log.mp hlc).2
  let d : ℝ → ℝ := fun t ↦ Real.log (g t) - (Real.log (g 0) - c₀ * t)
  have hd0 : d 0 = 0 := by simp [d]
  have hlog_h₀ (t : ℝ) : Real.log (h₀ t) = Real.log (g 0) - c₀ * t := by
    dsimp only [h₀]; rw [Real.log_mul hg0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hd_conc : ConcaveOn ℝ (Function.support g) d := ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ by
    have hc := hconc.2 hx hy ha hb hab; simp only [Function.comp_apply, smul_eq_mul, d] at hc ⊢
    have haff : a * (Real.log (g 0) - c₀ * x) + b * (Real.log (g 0) - c₀ * y) =
        Real.log (g 0) - c₀ * (a * x + b * y) := by
      rw [show a * (Real.log (g 0) - c₀ * x) + b * (Real.log (g 0) - c₀ * y) =
        (a + b) * Real.log (g 0) - c₀ * (a * x + b * y) by ring, hab, one_mul]
    linarith⟩
  have h0S : (0 : ℝ) ∈ Function.support g := Function.mem_support.mpr hg0.ne'
  have hle_of_d_nonpos (t : ℝ) (ht : t ∈ Function.support g) (hdt : d t ≤ 0) : g t ≤ h₀ t := by
    have hgt : 0 < g t := lt_of_le_of_ne (hlc.1.nonneg t) (Ne.symm (Function.mem_support.mp ht))
    dsimp only [d] at hdt; rw [← hlog_h₀ t] at hdt
    exact (Real.log_le_log_iff hgt (mul_pos hg0 (Real.exp_pos _))).mp (sub_nonpos.mp hdt)
  have hge_of_d_nonneg (t : ℝ) (ht : t ∈ Function.support g) (hdt : 0 ≤ d t) : h₀ t ≤ g t := by
    have hgt : 0 < g t := lt_of_le_of_ne (hlc.1.nonneg t) (Ne.symm (Function.mem_support.mp ht))
    dsimp only [d] at hdt; rw [← hlog_h₀ t] at hdt
    exact (Real.log_le_log_iff (mul_pos hg0 (Real.exp_pos _)) hgt).mp (sub_nonneg.mp hdt)
  have hinterp {t s : ℝ} (htS : t ∈ Function.support g) (ht_pos : 0 < t) (_ : 0 ≤ d t)
      (hs_pos : 0 < s) (hst : s ≤ t) : s ∈ Function.support g ∧ (s / t) * d t ≤ d s := by
    have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht_pos).mpr hst)
    have hb : 0 ≤ s / t := div_nonneg hs_pos.le ht_pos.le
    have hsS : s ∈ Function.support g := by
      simpa only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ht_pos.ne'] using
        hS_conv h0S htS ha hb (sub_add_cancel 1 (s / t))
    have hc := hd_conc.2 h0S htS ha hb (sub_add_cancel 1 (s / t))
    rw [show (1 - s / t) • (0 : ℝ) + (s / t) • t = s by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [ht_pos.ne'], hd0] at hc
    simp only [smul_eq_mul, mul_zero, zero_add] at hc; exact ⟨hsS, hc⟩
  have hneg_sign (t : ℝ) (ht : t < 0) (s : ℝ) (hs : s ∈ Function.support g) (hs_pos : 0 < s)
      (hds : 0 ≤ d s) : g t ≤ h₀ t := by
    by_cases htS : t ∈ Function.support g
    · have hst : 0 < s - t := by linarith
      have ha : 0 ≤ s / (s - t) := div_nonneg hs_pos.le hst.le
      have hb : 0 ≤ (-t) / (s - t) := div_nonneg (by linarith) hst.le
      have hc := hd_conc.2 htS hs ha hb (by field_simp [hst.ne']; ring)
      rw [show (s / (s - t)) • t + ((-t) / (s - t)) • s = 0 by
        simp only [smul_eq_mul]; field_simp [hst.ne']; ring, hd0] at hc
      simp only [smul_eq_mul] at hc
      exact hle_of_d_nonpos t htS (by nlinarith [div_pos hs_pos hst, mul_nonneg hb hds])
    · rw [Function.notMem_support.mp htS]; exact mul_nonneg hg0.le (Real.exp_pos _).le
  have hmom_neg_le (h_le : ∀ t ∈ Iic (0 : ℝ), g t ≤ h₀ t) :
      ∫ t in Iic (0 : ℝ), t * g t ≤ ∫ t in Iic (0 : ℝ), t * h t := by
    refine setIntegral_mul_le_of_eq_integral_of_ae_sign_real (c := a')
      hcent.1.integrable.integrableOn hh_int.integrableOn htg_int.integrableOn hth_int.integrableOn
      (by rw [integral_sub hh_int.integrableOn hcent.1.integrable.integrableOn, hh_neg_int, hα_def,
        sub_self]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht; dsimp only [h]
    by_cases hta : a' ≤ t
    · rw [indicator_of_mem hta h₀]
      exact mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr (h_le t ht))
    · push Not at hta; rw [indicator_of_notMem (by simpa using hta) h₀, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hta.le)
        (neg_nonpos.mpr (hlc.1.nonneg t))
  have hmom_tot : 0 ≤ ∫ t : ℝ, t * h t := by
    have hs1 := (integral_Iic_add_Ici hth_int).symm
    by_cases hcase : ∀ t ∈ Function.support g ∩ Ioi (0 : ℝ), d t ≤ 0
    · have hle_Ioi (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : g t ≤ h₀ t := by
        by_cases htS : t ∈ Function.support g
        · exact hle_of_d_nonpos t htS (hcase t ⟨htS, ht⟩)
        · rw [Function.notMem_support.mp htS]; exact mul_nonneg hg0.le (Real.exp_pos _).le
      have hae_pos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), h t - g t = 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_
          (hh_int.integrableOn.sub hcent.1.integrable.integrableOn)).mp ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          change 0 ≤ h t - g t
          rw [show h t = h₀ t from
            indicator_of_mem (mem_Ici.mpr (ha'_neg.le.trans (mem_Ioi.mp ht).le)) h₀]
          exact sub_nonneg.mpr (hle_Ioi t ht)
        · simp_rw [Pi.sub_apply]
          rw [integral_sub hh_int.integrableOn hcent.1.integrable.integrableOn,
            ← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi, hh_pos_int, ← hβ_def,
            sub_self]
      have hex_s : ∃ s₀ ∈ Ioi (0 : ℝ), h s₀ - g s₀ = 0 := by
        by_contra hnone; push Not at hnone
        rw [ae_restrict_iff' measurableSet_Ioi] at hae_pos
        exact (by simp [Real.volume_Ioi] : (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ))).ne'
          (measure_mono_null (fun t ht ↦ by
            simp only [mem_Ioi, mem_compl_iff, mem_ofPred_eq, not_imp]; exact ⟨ht, hnone t ht⟩)
            hae_pos)
      obtain ⟨s₀, hs₀, hhs₀⟩ := hex_s
      have hgs₀ : g s₀ = h₀ s₀ := by
        have := indicator_of_mem (mem_Ici.mpr (ha'_neg.le.trans (mem_Ioi.mp hs₀).le)) h₀; linarith
      have hs₀S : s₀ ∈ Function.support g := Function.mem_support.mpr (by rw [hgs₀]; positivity)
      have hds₀ : d s₀ = 0 := by simp [d, hgs₀, hlog_h₀]
      have h1 := hmom_neg_le fun t ht ↦ (mem_Iic.mp ht).eq_or_lt.elim
        (fun h0 ↦ by simp [h0, h₀]) (fun hlt ↦ hneg_sign t hlt s₀ hs₀S (mem_Ioi.mp hs₀) hds₀.ge)
      have h2 : ∫ t in Ici (0 : ℝ), t * g t = ∫ t in Ici (0 : ℝ), t * h t := by
        rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
        exact integral_congr_ae (hae_pos.mono fun t ht ↦ by dsimp only; rw [sub_eq_zero.mp ht])
      linarith
    · push Not at hcase; obtain ⟨t₀, ⟨ht₀S, ht₀_pos⟩, hdt₀⟩ := hcase
      have ht₀p : 0 < t₀ := mem_Ioi.mp ht₀_pos
      let T : Set ℝ := {t ∈ Function.support g ∩ Ioi (0 : ℝ) | 0 ≤ d t}
      have hT_ne : T.Nonempty := ⟨t₀, ⟨ht₀S, ht₀_pos⟩, hdt₀.le⟩
      have hT_bdd : BddAbove T := by
        by_contra hnot
        have hge_all : ∀ s ∈ Ioi (0 : ℝ), h₀ s ≤ g s := fun s hs ↦ by
          have hex : ∃ t ∈ T, s < t := by
            by_contra hall; push Not at hall; exact hnot ⟨s, hall⟩
          obtain ⟨t, htT, hst⟩ := hex
          obtain ⟨hsS, hds⟩ := hinterp htT.1.1 (mem_Ioi.mp htT.1.2) htT.2 (mem_Ioi.mp hs) hst.le
          exact hge_of_d_nonneg s hsS
            ((mul_nonneg (div_nonneg (mem_Ioi.mp hs).le (mem_Ioi.mp htT.1.2).le) htT.2).trans hds)
        have hgap : ∀ s ∈ Icc (t₀ / 2) t₀, 0 < Real.exp (d t₀ / 2) - 1 ∧
            h₀ s * (Real.exp (d t₀ / 2) - 1) ≤ g s - h₀ s := fun s hs ↦ by
          obtain ⟨hsS, hds⟩ := hinterp ht₀S ht₀p hdt₀.le (by linarith [hs.1]) hs.2
          have h12 : (1 / 2 : ℝ) ≤ s / t₀ := (le_div_iff₀ ht₀p).mpr (by linarith [hs.1])
          have hhalf : d t₀ / 2 ≤ d s := by nlinarith
          have hgs : h₀ s * Real.exp (d s) = g s := by
            have hgt := lt_of_le_of_ne (hlc.1.nonneg s) (Ne.symm (Function.mem_support.mp hsS))
            rw [← Real.exp_log hgt, show Real.log (g s) = Real.log (h₀ s) + d s by
                simp only [d, hlog_h₀]; ring, Real.exp_add,
              Real.exp_log (mul_pos hg0 (Real.exp_pos _))]
          refine ⟨sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hdt₀)), ?_⟩
          rw [← hgs]; nlinarith [Real.exp_le_exp.mpr hhalf, mul_pos hg0 (Real.exp_pos (-c₀ * s))]
        have hcont : Continuous h₀ := by fun_prop
        have hIcc_pos : 0 < ∫ s in Icc (t₀ / 2) t₀, (g s - h₀ s) := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae
            (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ show (0 : ℝ) ≤ g s - h₀ s by
              have h0_nn := mul_nonneg hg0.le (Real.exp_pos (-c₀ * s)).le
              nlinarith [(hgap s hs).2, (hgap s hs).1, h0_nn])
            (hcent.1.integrable.integrableOn.sub hcont.continuousOn.integrableOn_Icc)]
          exact (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith) :
            0 < volume (Icc (t₀ / 2) t₀)).trans_le (measure_mono fun s hs ↦
              ⟨ne_of_gt (lt_of_lt_of_le (mul_pos (mul_pos hg0 (Real.exp_pos _)) (hgap s hs).1)
                (hgap s hs).2), hs⟩)
        have hdiff_Ioi : 0 < ∫ s in Ioi (0 : ℝ), (g s - h₀ s) :=
          hIcc_pos.trans_le (setIntegral_mono_set
            (hcent.1.integrable.integrableOn.sub
              ((integrableOn_exp_mul_Ioi (by linarith : -c₀ < 0) 0).const_mul (g 0)))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ sub_nonneg.mpr (hge_all s hs))
            (ae_of_all _ fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1])))
        have hint_h₀ : ∫ s in Ioi (0 : ℝ), h₀ s = β := by
          rw [← hh_pos_int, integral_Ici_eq_integral_Ioi]
          exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
            (indicator_of_mem (mem_Ici.mpr (ha'_neg.le.trans (mem_Ioi.mp hs).le)) h₀).symm
        rw [integral_sub hcent.1.integrable.integrableOn
          ((integrableOn_exp_mul_Ioi (by linarith : -c₀ < 0) 0).const_mul (g 0)),
          ← integral_Ici_eq_integral_Ioi, ← hβ_def, hint_h₀, sub_self] at hdiff_Ioi
        exact lt_irrefl 0 hdiff_Ioi
      set t₁ : ℝ := sSup T
      have hmom_pos : ∫ t in Ici (0 : ℝ), t * g t ≤ ∫ t in Ici (0 : ℝ), t * h t := by
        refine setIntegral_mul_le_of_eq_integral_of_ae_sign_real (c := t₁)
          hcent.1.integrable.integrableOn hh_int.integrableOn htg_int.integrableOn
          hth_int.integrableOn (by
            rw [integral_sub hh_int.integrableOn hcent.1.integrable.integrableOn, hh_pos_int,
              ← hβ_def, sub_self]) ?_
        rw [ae_restrict_iff' measurableSet_Ici]
        filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t : ℝ, t ≠ 0).and
          (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ, t ≠ t₁)] with s ⟨hs0_ne, hst₁_ne⟩ hs0
        have hs_pos : 0 < s := lt_of_le_of_ne (mem_Ici.mp hs0) (Ne.symm hs0_ne)
        dsimp only [h]; rw [indicator_of_mem (mem_Ici.mpr (ha'_neg.le.trans (mem_Ici.mp hs0))) h₀]
        rcases lt_or_gt_of_ne hst₁_ne with hlt | hgt
        · obtain ⟨t, htT, hst⟩ := exists_lt_of_lt_csSup hT_ne hlt
          obtain ⟨hsS, hds⟩ := hinterp htT.1.1 (mem_Ioi.mp htT.1.2) htT.2 hs_pos hst.le
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr
            (hge_of_d_nonneg s hsS ((mul_nonneg (div_nonneg hs_pos.le
              (mem_Ioi.mp htT.1.2).le) htT.2).trans hds)))
        · have hnotT : s ∉ T := fun hm ↦ (not_le_of_gt hgt) (le_csSup hT_bdd hm)
          have hle : g s ≤ h₀ s := by
            by_cases hsS : s ∈ Function.support g
            · exact hle_of_d_nonpos s hsS (le_of_lt (lt_of_not_ge fun hge ↦
                hnotT ⟨⟨hsS, hs_pos⟩, hge⟩))
            · rw [Function.notMem_support.mp hsS]; exact mul_nonneg hg0.le (Real.exp_pos _).le
          exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hle)
      have h1 := hmom_neg_le fun t ht ↦ (mem_Iic.mp ht).eq_or_lt.elim
        (fun h0 ↦ by simp [h0, h₀]) (fun hlt ↦ hneg_sign t hlt t₀ ht₀S ht₀p hdt₀.le)
      linarith
  rw [hth_tot] at hmom_tot
  have h1 := mul_nonneg hmom_tot hc₀_pos.le; rw [div_mul_cancel₀ _ hc₀_pos.ne'] at h1
  rw [← Real.exp_log hβ_pos]; exact Real.exp_le_exp.mpr (by linarith)

section HighDimGrunbaum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma orthogonal_singleton_ne_top {v : E} (hv : v ≠ 0) : (ℝ ∙ v)ᗮ ≠ ⊤ := fun htop ↦
  hv (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    have hv_mem : v ∈ (ℝ ∙ v)ᗮ := htop ▸ Submodule.mem_top
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hv_mem)))

private lemma lintegral_logConcave_ne_top_of_total_one {g_enn : ℝ → ℝ≥0∞}
    (hg_lc : TauCeti.LogConcave g_enn) (hg_tot : ∫⁻ t : ℝ, g_enn t = 1) (t₀ : ℝ) :
    g_enn t₀ ≠ ⊤ := by
  intro htop
  have hex_ne : ∃ t₁ : ℝ, t₁ ≠ t₀ ∧ 0 < g_enn t₁ := by
    by_contra hnone; push Not at hnone
    have hae0 : g_enn =ᵐ[volume] 0 := by
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t : ℝ, t ≠ t₀)] with t ht
      exact nonpos_iff_eq_zero.mp (hnone t ht)
    have h0 : ∫⁻ t : ℝ, g_enn t = 0 := by rw [lintegral_congr_ae hae0]; simp
    exact one_ne_zero (hg_tot ▸ h0)
  obtain ⟨t₁, ht₁_ne, ht₁_pos⟩ := hex_ne; let I : Set ℝ := Ioo (min t₀ t₁) (max t₀ t₁)
  have hI_top : ∀ s ∈ I, g_enn s = ⊤ := fun s hs ↦ by
    let θ : ℝ := (s - t₀) / (t₁ - t₀)
    have hθ : 0 < θ ∧ θ < 1 := by
      dsimp only [I] at hs; rcases lt_or_gt_of_ne ht₁_ne.symm with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hs
        exact ⟨div_pos (sub_pos.mpr hs.1) (sub_pos.mpr hlt),
          (div_lt_one (sub_pos.mpr hlt)).mpr (sub_lt_sub_right hs.2 t₀)⟩
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hs
        exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hs.2) (sub_neg.mpr hlt),
          (div_lt_one_of_neg (sub_neg.mpr hlt)).mpr (by linarith [hs.1])⟩
    have hle := hg_lc.rpow_mul_rpow_le (x := t₀) (y := t₁) (by linarith : 0 ≤ 1 - θ)
      hθ.1.le (sub_add_cancel 1 θ)
    have hrpow_ne0 : (g_enn t₁) ^ θ ≠ 0 := by
      rcases eq_or_ne (g_enn t₁) ⊤ with htop1 | hfin1
      · rw [htop1, ENNReal.top_rpow_of_pos hθ.1]; exact ENNReal.top_ne_zero
      · exact (ENNReal.rpow_pos ht₁_pos hfin1).ne'
    rw [show (1 - θ) • t₀ + θ • t₁ = s by
        simp only [θ, smul_eq_mul]; field_simp [sub_ne_zero.mpr ht₁_ne]; ring,
      htop, ENNReal.top_rpow_of_pos (by linarith : 0 < 1 - θ), ENNReal.top_mul hrpow_ne0] at hle
    exact top_le_iff.mp hle
  have hvol_pos : 0 < volume I := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (min_lt_max.mpr ht₁_ne.symm))
  have heq : ∫⁻ t in I, g_enn t = ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hI_top, setLIntegral_const,
      ENNReal.top_mul hvol_pos.ne']
  exact ENNReal.one_ne_top (hg_tot ▸ top_le_iff.mp (heq ▸ setLIntegral_le_lintegral I g_enn))

private lemma grunbaum_1d_marginal {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) {e : E} (he : ‖e‖ = 1) :
    ∃ g : ℝ → ℝ, IsCenteredDensity g ∧ IsLogConcaveDensity g ∧ 0 < g 0 ∧
      ∫ x in {x : E | 0 ≤ ⟪e, x⟫}, (interior (Function.support φ)).indicator φ x =
        ∫ t in Ici (0 : ℝ), g t := by
  let U : Set E := interior (Function.support φ); let φ₀ : E → ℝ := U.indicator φ
  have hφ₀_cent : IsCenteredDensity φ₀ := hcent.indicator_interior_support hlc
  have hφ₀_lc : IsLogConcaveDensity φ₀ := hlc.indicator_interior_support
  have hφ₀_meas : Measurable φ₀ := hlc.measurable_indicator_interior_support
  have h0U : (0 : E) ∈ U := hlc.zero_mem_interior_support_of_isCentered hcent
  have hφ₀_0 : 0 < φ₀ 0 := by
    simp only [φ₀, indicator_of_mem h0U]; exact hlc.pos_at_zero_of_isCentered hcent
  let Ψ : (ℝ × (ℝ ∙ e)ᗮ) ≃ᵐ E :=
    MeasurableEquiv.prodComm.trans (TauCeti.orthogonalLineEquiv e he).toHomeomorph.toMeasurableEquiv
  have hΨ_apply (p : ℝ × (ℝ ∙ e)ᗮ) : Ψ p = (p.2 : E) + p.1 • e :=
    TauCeti.orthogonalLineEquiv_apply e he p.2 p.1
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
    (TauCeti.measurePreserving_orthogonalLineEquiv e he).comp Measure.measurePreserving_swap
  let g_enn : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y : (ℝ ∙ e)ᗮ, ENNReal.ofReal (φ₀ ((y : E) + t • e))
  have hg_enn_lc : TauCeti.LogConcave g_enn := by
    have hcomp_lc : TauCeti.LogConcave (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ ENNReal.ofReal (φ₀ (Ψ p))) := by
      let L : (ℝ × (ℝ ∙ e)ᗮ) →ₗ[ℝ] E :=
        (TauCeti.orthogonalLineEquiv e he).toLinearEquiv.toLinearMap ∘ₗ
          LinearMap.prod (LinearMap.snd ℝ ℝ (ℝ ∙ e)ᗮ) (LinearMap.fst ℝ ℝ (ℝ ∙ e)ᗮ)
      rw [show (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ ENNReal.ofReal (φ₀ (Ψ p))) =
          (fun x : E ↦ ENNReal.ofReal (φ₀ x)) ∘ L.toAffineMap by
        ext p; change ENNReal.ofReal (φ₀ (Ψ p)) =
          ENNReal.ofReal (φ₀ (TauCeti.orthogonalLineEquiv e he (p.2, p.1)))
        rw [hΨ_apply, TauCeti.orthogonalLineEquiv_apply]]
      exact hφ₀_lc.2.comp_affineMap L.toAffineMap
    simpa only [Function.comp_apply, hΨ_apply] using hcomp_lc.lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume (ℝ ∙ e)ᗮ h0 h1)
      (ENNReal.measurable_ofReal.comp (hφ₀_meas.comp Ψ.measurable))
  have hg_enn_meas : Measurable g_enn :=
    (ENNReal.measurable_ofReal.comp (hφ₀_meas.comp ((continuous_subtypeVal.comp
      continuous_snd).add (continuous_fst.smul continuous_const)).measurable)).lintegral_prod_right'
  have hg_enn_tot : ∫⁻ t : ℝ, g_enn t = 1 := by
    have h1 : (∫⁻ t : ℝ, g_enn t) =
        ∫⁻ p : ℝ × (ℝ ∙ e)ᗮ, ENNReal.ofReal (φ₀ (Ψ p)) ∂(volume.prod volume) :=
      (lintegral_congr fun t ↦ lintegral_congr fun y ↦ by simp [hΨ_apply]).trans
        (lintegral_prod _ (ENNReal.measurable_ofReal.comp
          (hφ₀_meas.comp Ψ.measurable)).aemeasurable).symm
    rw [h1, hΨ_mp.lintegral_comp_emb Ψ.measurableEmbedding (fun x ↦ ENNReal.ofReal (φ₀ x)),
      ← ofReal_integral_eq_lintegral_ofReal hφ₀_cent.1.integrable (ae_of_all _ hφ₀_cent.1.nonneg),
      hφ₀_cent.1.integral_eq_one, ENNReal.ofReal_one]
  have hg_enn_ne_top (t : ℝ) : g_enn t ≠ ⊤ :=
    lintegral_logConcave_ne_top_of_total_one hg_enn_lc hg_enn_tot t
  let g : ℝ → ℝ := fun t ↦ (g_enn t).toReal
  have hg_nn (t : ℝ) : 0 ≤ g t := ENNReal.toReal_nonneg
  have hg_ofReal (t : ℝ) : ENNReal.ofReal (g t) = g_enn t :=
    ENNReal.ofReal_toReal (hg_enn_ne_top t)
  have hg_meas : Measurable g := hg_enn_meas.ennreal_toReal
  have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ t : ℝ, ‖g t‖ₑ = ∫⁻ t : ℝ, g_enn t from
      lintegral_congr fun t ↦ by rw [Real.eNorm_eq_ofReal (hg_nn t), hg_ofReal t], hg_enn_tot]
    exact ENNReal.one_lt_top⟩
  have hg_tot : ∫ t : ℝ, g t = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable]
    simp_rw [hg_ofReal, hg_enn_tot, ENNReal.toReal_one]
  have hg_0 : 0 < g 0 := by
    refine ENNReal.toReal_pos ?_ (hg_enn_ne_top 0)
    have hcont : ContinuousAt φ₀ 0 := (hlc.continuousOn_interior_support.congr fun x hx ↦
      indicator_of_mem hx φ).continuousAt (isOpen_interior.mem_nhds h0U)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (Ici_mem_nhds (half_lt_self hφ₀_0)))
    have hball_pos : 0 < volume (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr_pos⟩
    have hlow : ENNReal.ofReal (φ₀ 0 / 2) * volume (Metric.ball (0 : (ℝ ∙ e)ᗮ) r) ≤ g_enn 0 := by
      rw [← setLIntegral_const]
      exact (setLIntegral_mono' measurableSet_ball fun y hy ↦
        ENNReal.ofReal_le_ofReal (hr_sub (by simpa using hy))).trans (setLIntegral_le_lintegral _ _)
    exact ((pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (half_pos hφ₀_0)).ne'
      hball_pos.ne')).trans_le hlow).ne'
  have hslice_int (t : ℝ) : ∫ y : (ℝ ∙ e)ᗮ, φ₀ ((y : E) + t • e) = g t :=
    integral_eq_lintegral_of_nonneg_ae (f := fun y : (ℝ ∙ e)ᗮ ↦ φ₀ ((y : E) + t • e))
      (ae_of_all _ fun y ↦ indicator_nonneg (fun z _ ↦ hlc.1.nonneg z) _)
      (hφ₀_meas.comp (continuous_subtypeVal.add continuous_const).measurable).aestronglyMeasurable
  have hcomp_eq : (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ p.1 * φ₀ (Ψ p)) = fun p ↦ ⟪e, Ψ p⟫ * φ₀ (Ψ p) :=
    funext fun p ↦ by rw [hΨ_apply, TauCeti.inner_add_smul e he]
  have hcomp_int : Integrable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ p.1 * φ₀ (Ψ p)) (volume.prod volume) :=
    hcomp_eq ▸ (hΨ_mp.integrable_comp_emb Ψ.measurableEmbedding).mpr
      (hφ₀_cent.integrable_inner_mul e)
  have hcomp_zero : ∫ p : ℝ × (ℝ ∙ e)ᗮ, p.1 * φ₀ (Ψ p) ∂(volume.prod volume) = 0 :=
    hcomp_eq ▸ (hΨ_mp.integral_comp Ψ.measurableEmbedding (fun x ↦ ⟪e, x⟫ * φ₀ x)).trans
      (hφ₀_cent.integral_inner_mul_eq_zero e)
  have htg_int : Integrable (fun t : ℝ ↦ t * g t) volume :=
    hcomp_int.integral_prod_left.congr (ae_of_all _ fun t ↦ by
      simp_rw [hΨ_apply, integral_const_mul, hslice_int t])
  have htg_zero : ∫ t : ℝ, t * g t = 0 := by
    have h1 := integral_prod (fun p : ℝ × (ℝ ∙ e)ᗮ ↦ p.1 * φ₀ (Ψ p)) hcomp_int
    simp_rw [hΨ_apply, integral_const_mul, hslice_int] at h1
    simp_rw [hΨ_apply] at hcomp_zero; rw [← h1, hcomp_zero]
  have hmass_eq : ∫ x in {x : E | 0 ≤ ⟪e, x⟫}, φ₀ x = ∫ t in Ici (0 : ℝ), g t := by
    have hmeas_H : MeasurableSet {x : E | 0 ≤ ⟪e, x⟫} :=
      (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet
    have hind_eq : ({x : E | 0 ≤ ⟪e, x⟫}.indicator φ₀ ∘ Ψ) =
        fun p : ℝ × (ℝ ∙ e)ᗮ ↦ (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) p.1 * φ₀ (Ψ p) := by
      ext p; simp only [Function.comp_apply]
      by_cases hp : 0 ≤ p.1
      · simp [hp, show 0 ≤ ⟪e, Ψ p⟫ by rw [hΨ_apply, TauCeti.inner_add_smul e he]; exact hp]
      · simp [hp, show ¬ 0 ≤ ⟪e, Ψ p⟫ by rw [hΨ_apply, TauCeti.inner_add_smul e he]; exact hp]
    have hind_int : Integrable (fun p : ℝ × (ℝ ∙ e)ᗮ ↦
        (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) p.1 * φ₀ (Ψ p)) (volume.prod volume) :=
      hind_eq ▸ (hΨ_mp.integrable_comp_emb Ψ.measurableEmbedding).mpr
        ((integrable_indicator_iff hmeas_H).mpr hφ₀_cent.1.integrable.integrableOn)
    rw [← integral_indicator hmeas_H, ← integral_indicator measurableSet_Ici,
      ← hΨ_mp.integral_comp Ψ.measurableEmbedding]
    change ∫ p : ℝ × (ℝ ∙ e)ᗮ, ({x : E | 0 ≤ ⟪e, x⟫}.indicator φ₀ ∘ Ψ) p ∂(volume.prod volume) = _
    rw [hind_eq, integral_prod _ hind_int]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simp_rw [integral_const_mul, hΨ_apply, hslice_int t]; by_cases ht : 0 ≤ t <;> simp [ht])
  refine ⟨g, ⟨⟨hg_nn, hg_int, hg_tot⟩,
    htg_int.congr (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_comm]), ?_⟩,
    ⟨⟨hg_nn, hg_int, hg_tot⟩, by simpa only [hg_ofReal] using hg_enn_lc⟩, hg_0, hmass_eq⟩
  rw [InformationTheory.densityFirstMoment_def]; simpa [smul_eq_mul, mul_comm] using htg_zero

/-- **Grünbaum's inequality for centered log-concave densities** (zero threshold):
`Real.exp (-1) ≤ ∫ x in {x : E | 0 ≤ ⟪v, x⟫}, φ x` for any `v : E`. -/
theorem grunbaum_centered_logConcave_zero {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) (v : E) :
    Real.exp (-1) ≤ ∫ x in {x : E | 0 ≤ ⟪v, x⟫}, φ x := by
  by_cases hv : v = 0
  · subst hv
    rw [show {x : E | (0 : ℝ) ≤ ⟪(0 : E), x⟫} = Set.univ by ext x; simp, setIntegral_univ,
      hlc.1.integral_eq_one]; exact Real.exp_le_one_iff.mpr (by norm_num)
  · let e : E := ‖v‖⁻¹ • v; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he : ‖e‖ = 1 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    have hset_e : {x : E | 0 ≤ ⟪v, x⟫} = {x : E | 0 ≤ ⟪e, x⟫} := by
      ext x; simp only [e, mem_ofPred_eq, inner_smul_left, conj_trivial]
      exact ⟨fun h ↦ mul_nonneg (inv_nonneg.mpr hv_pos.le) h,
        fun h ↦ nonneg_of_mul_nonneg_right h (inv_pos.mpr hv_pos)⟩
    obtain ⟨g, hg_cent, hg_lc, hg_0, hmass_eq⟩ := grunbaum_1d_marginal hcent hlc he
    rw [hset_e, ← integral_congr_ae (μ := volume.restrict {x : E | 0 ≤ ⟪e, x⟫})
      (ae_restrict_of_ae hlc.indicator_interior_support_ae_eq), hmass_eq]
    exact grunbaum_one_dim_logConcave hg_cent hg_lc hg_0

/-- **Grünbaum's inequality for centered log-concave densities**:
for any `v : E` and `c ≤ 0`, `Real.exp (-1) ≤ ∫ x in {x : E | c ≤ ⟪v, x⟫}, φ x`. -/
theorem grunbaum_centered_logConcave {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) (v : E) {c : ℝ} (hc : c ≤ 0) :
    Real.exp (-1) ≤ ∫ x in {x : E | c ≤ ⟪v, x⟫}, φ x :=
  (grunbaum_centered_logConcave_zero hcent hlc v).trans
    (setIntegral_mono_set hcent.1.integrable.integrableOn (ae_of_all _ hlc.1.nonneg)
      (ae_of_all _ fun _ hx ↦ hc.trans hx))

/-- Strict halfspace version of Grünbaum's inequality for `v ≠ 0`:
`Real.exp (-1) ≤ ∫ x in {x : E | 0 < ⟪v, x⟫}, φ x`. -/
theorem grunbaum_centered_logConcave_lt {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) {v : E} (hv : v ≠ 0) :
    Real.exp (-1) ≤ ∫ x in {x : E | 0 < ⟪v, x⟫}, φ x := by
  refine (grunbaum_centered_logConcave_zero hcent hlc v).trans_eq
    (setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr ⟨?_,
      measure_mono_null (fun x hx ↦ hx.2 (mem_Ioi.mp hx.1).le) measure_empty⟩))
  exact measure_mono_null (fun x hx ↦ by
      change x ∈ (ℝ ∙ v)ᗮ; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact le_antisymm (not_lt.mp hx.2) hx.1)
    (Measure.addHaar_submodule volume (ℝ ∙ v)ᗮ (orthogonal_singleton_ne_top hv))

/-- For any centered log-concave density `φ` in positive dimension, there exists `v ≠ 0` such that
`φ x ≤ φ 0` on the closed halfspace `{x : E | 0 ≤ ⟪v, x⟫}`. -/
theorem IsCenteredDensity.exists_halfspace_le_origin {φ : E → ℝ} (hcent : IsCenteredDensity φ)
    (hlc : IsLogConcaveDensity φ) (hm : 0 < Module.finrank ℝ E) :
    ∃ v : E, v ≠ 0 ∧ ∀ x : E, 0 ≤ ⟪v, x⟫ → φ x ≤ φ 0 := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  let U : Set E := interior (Function.support φ)
  have h0U : (0 : E) ∈ U := hlc.zero_mem_interior_support_of_isCentered hcent
  have hφ0 : 0 < φ 0 := hlc.pos_at_zero_of_isCentered hcent
  let U₀ : Set E := {x ∈ U | φ 0 < φ x}
  have hU₀_open : IsOpen U₀ :=
    hlc.continuousOn_interior_support.isOpen_inter_preimage isOpen_interior isOpen_Ioi
  have hU₀_conv : Convex ℝ U₀ := by
    rw [show U₀ = U ∩ {x : E | ENNReal.ofReal (φ 0) < ENNReal.ofReal (φ x)} by
      ext x; simp only [U₀, mem_inter_iff, mem_ofPred_eq]; exact and_congr_right fun _ ↦
        ⟨fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (hφ0.trans h)).mpr h,
          fun h ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hlc.1.nonneg 0)).mp h⟩]
    exact hlc.convex_support.interior.inter (hlc.2.convex_gt _)
  have hsep : ∃ v : E, v ≠ 0 ∧ ∀ y ∈ U₀, ⟪v, y⟫ < 0 := by
    by_cases hne : U₀.Nonempty
    · obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hU₀_conv hU₀_open
        (fun h : (0 : E) ∈ U₀ ↦ lt_irrefl (φ 0) h.2)
      rw [map_zero] at hf
      have hf_ne0 : f ≠ 0 := fun h0 ↦ by
        obtain ⟨y₀, hy₀⟩ := hne; have := hf y₀ hy₀; simp [h0] at this
      let v : E := -((InnerProductSpace.toDual ℝ E).symm f)
      refine ⟨v, fun h0 ↦ hf_ne0
        ((InnerProductSpace.toDual ℝ E).symm.map_eq_zero_iff.mp (neg_eq_zero.mp h0)), fun y hy ↦ ?_⟩
      simp only [v, inner_neg_left, InnerProductSpace.toDual_symm_apply]; linarith [hf y hy]
    · obtain ⟨v, hv⟩ := exists_ne (0 : E); exact ⟨v, hv, fun y hy ↦ absurd ⟨y, hy⟩ hne⟩
  obtain ⟨v, hv, hvU₀⟩ := hsep; refine ⟨v, hv, fun x hx ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hxS : x ∈ Function.support φ := Function.mem_support.mpr (hφ0.trans hgt).ne'
  let y : E := (1 / 2 : ℝ) • x
  have hyU : y ∈ U := by
    simpa [y] using hlc.convex_support.combo_interior_self_mem_interior h0U hxS
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hy_val : φ 0 < φ y := by
    have hlc_y := hlc.2.rpow_mul_rpow_le (x := 0) (y := x)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • x = y by simp [y],
      ENNReal.ofReal_rpow_of_nonneg hφ0.le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hφ0.trans hgt).le (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hφ0.le _),
      ENNReal.ofReal_le_ofReal_iff (hlc.1.nonneg y)] at hlc_y
    have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hφ0.le hgt (by norm_num : (0 : ℝ) < 1 / 2))
      (Real.rpow_pos_of_pos hφ0 (1 / 2 : ℝ))
    rw [← Real.rpow_add hφ0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h2
    exact h2.trans_le hlc_y
  have hy_in := hvU₀ y ⟨hyU, hy_val⟩
  rw [show y = (1 / 2 : ℝ) • x from rfl, inner_smul_right] at hy_in; linarith

/-- For any isotropic log-concave density `φ` in positive dimension, there exists `v ≠ 0` such that
`φ x ≤ φ 0` on the closed halfspace `{x : E | 0 ≤ ⟪v, x⟫}`. -/
theorem IsIsotropicDensity.exists_halfspace_le_origin {φ : E → ℝ} (hiso : IsIsotropicDensity φ)
    (hlc : IsLogConcaveDensity φ) (hm : 0 < Module.finrank ℝ E) :
    ∃ v : E, v ≠ 0 ∧ ∀ x : E, 0 ≤ ⟪v, x⟫ → φ x ≤ φ 0 :=
  hiso.1.exists_halfspace_le_origin hlc hm

end HighDimGrunbaum

end GrunbaumLogConcave

section Witnesses

private lemma integrable_id_mul_gaussianPDFReal_one :
    Integrable (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t) volume := by
  have habs : Integrable (fun t : ℝ ↦ |t| * gaussianPDFReal 0 1 t) volume :=
    ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) one_ne_zero).mp (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).congr
      (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_comm])
  exact habs.mono' (measurable_id.mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)])

private lemma integral_id_mul_gaussianPDFReal_one :
    ∫ t : ℝ, t * gaussianPDFReal 0 1 t = 0 := by
  have hneg : (∫ t : ℝ, t * gaussianPDFReal 0 1 t) = -(∫ t : ℝ, t * gaussianPDFReal 0 1 t) := by
    conv_lhs => rw [← integral_neg_eq_self (fun t : ℝ ↦ t * gaussianPDFReal 0 1 t)]
    rw [← integral_neg]; congr 1; ext t
    rw [show gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t by simp [gaussianPDFReal_def]]; ring
  linarith

private lemma integrable_sq_mul_gaussianPDFReal_one :
    Integrable (fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t) volume :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) one_ne_zero).mp ((memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)).congr
    (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_sq_mul_gaussianPDFReal_one :
    ∫ t : ℝ, t ^ 2 * gaussianPDFReal 0 1 t = 1 := by
  rw [show (∫ t : ℝ, t ^ 2 * gaussianPDFReal 0 1 t) = ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1; ext t; rw [smul_eq_mul, mul_comm],
    TauCeti.Probability.integral_sq_gaussianReal]; norm_num

private lemma isotropicGaussianPDF_one_eq_prod (m : ℕ) :
    (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin m) → ℝ) ∘
        WithLp.toLp 2 = fun y : Fin m → ℝ ↦ ∏ j : Fin m, gaussianPDFReal 0 1 (y j) := by
  ext y
  simp only [Function.comp_apply, InformationTheory.isotropicGaussianPDF_apply one_pos,
    finrank_euclideanSpace_fin, mul_one, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hterm (j : Fin m) : gaussianPDFReal 0 1 (y j) =
      (2 * π) ^ (-(1 / 2 : ℝ)) * Real.exp (-(y j) ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; dsimp only
    rw [sub_zero, NNReal.coe_one, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    ring_nf
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]; congr 2; ring

/-- Positive witness: `InformationTheory.isotropicGaussianPDF 1` is centered on `E`. -/
theorem isCenteredDensity_isotropicGaussianPDF_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsCenteredDensity (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ) := by
  refine ⟨InformationTheory.isProbabilityDensity_isotropicGaussianPDF one_pos, ?_,
    InformationTheory.densityFirstMoment_isotropicGaussianPDF 1⟩
  refine ((InformationTheory.integrable_isotropicGaussianPDF (E := E) 1).add
    (InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF (E := E) 1)).mono'
    ((InformationTheory.contDiff_isotropicGaussianPDF (E := E) 1
      (k := 0)).continuous.smul continuous_id).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  have hnn := InformationTheory.isotropicGaussianPDF_nonneg (E := E) 1 x
  rw [norm_smul, Real.norm_of_nonneg hnn]; nlinarith [sq_nonneg (‖x‖ - 1), hnn]

/-- Positive witness: `InformationTheory.isotropicGaussianPDF 1` is log-concave on `E`. -/
theorem isLogConcaveDensity_isotropicGaussianPDF_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsLogConcaveDensity (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ) := by
  refine ⟨InformationTheory.isProbabilityDensity_isotropicGaussianPDF one_pos, ?_⟩
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  rw [show (fun x : E ↦ ENNReal.ofReal (InformationTheory.isotropicGaussianPDF (1 : ℝ) x)) =
      (fun _ ↦ c) * (fun x : E ↦ ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) by
    ext x; simp only [Pi.mul_apply, InformationTheory.isotropicGaussianPDF_apply one_pos,
      mul_one, c]
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_comm (2 : ℝ) π, neg_div]; ring_nf]
  exact (TauCeti.logConcave_const c).mul
    (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (by norm_num))

/-- Positive witness on `EuclideanSpace ℝ (Fin m)`: `isotropicGaussianPDF 1` is isotropic. -/
theorem isIsotropicDensity_isotropicGaussianPDF_one_euclidean (m : ℕ) :
    IsIsotropicDensity
      (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin m) → ℝ) := by
  rw [isIsotropicDensity_iff_euclidean]
  refine ⟨isCenteredDensity_isotropicGaussianPDF_one, fun i j ↦ ?_⟩
  let mp := PiLp.volume_preserving_toLp (Fin m)
  let emb := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding
  let g : Fin m → ℝ → ℝ := fun k t ↦
    (if k = i then t else 1) * (if k = j then t else 1) * gaussianPDFReal 0 1 t
  have hcomp : (fun x : EuclideanSpace ℝ (Fin m) ↦
        x i * x j * InformationTheory.isotropicGaussianPDF (1 : ℝ) x) ∘ WithLp.toLp 2 =
      fun y : Fin m → ℝ ↦ ∏ k : Fin m, g k (y k) := by
    ext y; simp only [Function.comp_apply, g]
    have hp := congrFun (isotropicGaussianPDF_one_eq_prod m) y
    simp only [Function.comp_apply] at hp; rw [hp]
    change y i * y j * ∏ k : Fin m, gaussianPDFReal 0 1 (y k) = _
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hg_int (k : Fin m) : Integrable (g k) volume := by
    dsimp only [g]; split_ifs
    · simpa only [sq] using integrable_sq_mul_gaussianPDFReal_one
    · simpa only [mul_one] using integrable_id_mul_gaussianPDFReal_one
    · simpa only [one_mul] using integrable_id_mul_gaussianPDFReal_one
    · simpa only [one_mul] using integrable_gaussianPDFReal 0 1
  refine ⟨(mp.integrable_comp_emb emb).mp (hcomp ▸ Integrable.fintype_prod hg_int), ?_⟩
  rw [← mp.integral_comp emb]
  change ∫ y : Fin m → ℝ, ((fun x : EuclideanSpace ℝ (Fin m) ↦
    x i * x j * InformationTheory.isotropicGaussianPDF 1 x) ∘ WithLp.toLp 2) y = _
  rw [hcomp, integral_fintype_prod_volume_eq_prod]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ t, g k t) (Finset.mem_univ i),
      Finset.prod_eq_one fun k hk ↦ by
        simp only [g, Finset.ne_of_mem_erase hk, ↓reduceIte, one_mul]
        exact integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
    simpa only [g, ↓reduceIte, ← sq] using integral_sq_mul_gaussianPDFReal_one
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∫ t, g k t) (Finset.mem_univ i),
      show ∫ t : ℝ, g i t = 0 by
        simpa only [g, hij, ↓reduceIte, mul_one] using integral_id_mul_gaussianPDFReal_one,
      zero_mul]

/-- Positive witness: `InformationTheory.isotropicGaussianPDF 1` is isotropic on `E`. -/
theorem isIsotropicDensity_isotropicGaussianPDF_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsIsotropicDensity (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  rw [show (InformationTheory.isotropicGaussianPDF (1 : ℝ) : E → ℝ) =
      (InformationTheory.isotropicGaussianPDF (1 : ℝ) :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ∘ b.repr by ext x; simp [b.repr.norm_map]]
  exact (isIsotropicDensity_isotropicGaussianPDF_one_euclidean
    (Module.finrank ℝ E)).comp_linearIsometryEquiv b.repr

private lemma isCenteredDensity_uniform_symm {a : ℝ} (ha : 0 < a) :
    IsCenteredDensity (fun x : ℝ ↦ if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0) := by
  let φ : ℝ → ℝ := fun x ↦ if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0
  have hφ_ind : φ = (Icc (-a) a).indicator (fun _ ↦ (2 * a)⁻¹) :=
    funext fun x ↦ by simp only [φ, Set.indicator_apply]
  change IsCenteredDensity φ
  refine ⟨⟨fun x ↦ by dsimp only [φ]; split_ifs <;> positivity,
    hφ_ind ▸ (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)), ?_⟩, ?_, ?_⟩
  · rw [hφ_ind, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
      show a - -a = 2 * a by ring, mul_inv_cancel₀ (by positivity)]
  · rw [show (fun x : ℝ ↦ φ x • x) = (Icc (-a) a).indicator (fun x ↦ (2 * a)⁻¹ * x) by
        ext x; simp only [φ, Set.indicator_apply, smul_eq_mul]; split_ifs <;> ring,
      integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  · rw [InformationTheory.densityFirstMoment_def]
    have hneg : (∫ x : ℝ, φ x • x) = -(∫ x : ℝ, φ x • x) := by
      conv_lhs => rw [← integral_neg_eq_self (fun x : ℝ ↦ φ x • x)]
      rw [← integral_neg]; congr 1; ext x
      have hsym : φ (-x) = φ x := by
        dsimp only [φ]; have hmem : -x ∈ Icc (-a) a ↔ x ∈ Icc (-a) a := by
          simp only [mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        split_ifs with h1 h2 <;> simp_all
      simp [hsym]
    linarith

private lemma isLogConcaveDensity_uniform_symm {a : ℝ} (ha : 0 < a) :
    IsLogConcaveDensity (fun x : ℝ ↦ if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0) := by
  refine ⟨(isCenteredDensity_uniform_symm ha).1, ?_⟩
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0)) =
      (Icc (-a) a).indicator (fun _ ↦ ENNReal.ofReal ((2 * a)⁻¹)) by
    ext x; simp only [Set.indicator_apply]; split_ifs <;> simp]
  exact (convex_Icc (-a) a).logConcave_indicator _

private lemma integral_sq_uniform_symm {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ x * x * (if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0)) volume ∧
      ∫ x : ℝ, x * x * (if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0) = a ^ 2 / 3 := by
  have hind : (fun x : ℝ ↦ x * x * (if x ∈ Icc (-a) a then (2 * a)⁻¹ else 0)) =
      (Icc (-a) a).indicator (fun x ↦ (2 * a)⁻¹ * x ^ 2) :=
    funext fun x ↦ by simp only [Set.indicator_apply, sq]; split_ifs <;> ring
  refine ⟨hind ▸ (integrable_indicator_iff measurableSet_Icc).mpr
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn.integrableOn_Icc), ?_⟩
  rw [hind, integral_indicator measurableSet_Icc, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_pow, show (-a) ^ (2 + 1) = -(a ^ 3) by ring]; field_simp [ha.ne']; ring

/-- Positive witness on `ℝ`: the uniform density on `[-√3, √3]` is centered. -/
theorem isCenteredDensity_uniform_sqrt_three :
    IsCenteredDensity (fun x : ℝ ↦ if x ∈ Icc (-(√3)) (√3) then (2 * √3)⁻¹ else 0) :=
  isCenteredDensity_uniform_symm (Real.sqrt_pos.mpr (by norm_num))

/-- Positive witness on `ℝ`: the uniform density on `[-√3, √3]` is isotropic. -/
theorem isIsotropicDensity_uniform_sqrt_three :
    IsIsotropicDensity (fun x : ℝ ↦ if x ∈ Icc (-(√3)) (√3) then (2 * √3)⁻¹ else 0) := by
  obtain ⟨hint, heval⟩ := integral_sq_uniform_symm (a := √3) (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨isCenteredDensity_uniform_sqrt_three, fun u v ↦ ?_⟩
  rw [show (fun x : ℝ ↦ ⟪x, u⟫ * ⟪x, v⟫ * (if x ∈ Icc (-(√3)) (√3) then (2 * √3)⁻¹ else 0)) =
      fun x ↦ (u * v) * (x * x * (if x ∈ Icc (-(√3)) (√3) then (2 * √3)⁻¹ else 0)) by
    ext x; simp only [RCLike.inner_apply, conj_trivial]; ring]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, heval, Real.sq_sqrt (by norm_num)]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Positive witness on `ℝ`: the uniform density on `[-√3, √3]` is log-concave. -/
theorem isLogConcaveDensity_uniform_sqrt_three :
    IsLogConcaveDensity (fun x : ℝ ↦ if x ∈ Icc (-(√3)) (√3) then (2 * √3)⁻¹ else 0) :=
  isLogConcaveDensity_uniform_symm (Real.sqrt_pos.mpr (by norm_num))

/-- Negative witness on `ℝ`: the uniform density on `[-1, 1]` is centered and log-concave (so
`grunbaum_centered_logConcave` applies), yet not isotropic (variance `1 / 3 ≠ 1`). -/
theorem not_isIsotropicDensity_uniform_neg_one_one :
    IsCenteredDensity (fun x : ℝ ↦ if x ∈ Icc (-1 : ℝ) 1 then (2 : ℝ)⁻¹ else 0) ∧
      IsLogConcaveDensity (fun x : ℝ ↦ if x ∈ Icc (-1 : ℝ) 1 then (2 : ℝ)⁻¹ else 0) ∧
      ¬ IsIsotropicDensity (fun x : ℝ ↦ if x ∈ Icc (-1 : ℝ) 1 then (2 : ℝ)⁻¹ else 0) := by
  refine ⟨by simpa using isCenteredDensity_uniform_symm one_pos,
    by simpa using isLogConcaveDensity_uniform_symm one_pos, fun hiso ↦ ?_⟩
  have hval := (hiso.2 (1 : ℝ) 1).2
  have hsq : ∫ x : ℝ, ⟪x, (1 : ℝ)⟫ * ⟪x, (1 : ℝ)⟫ *
      (if x ∈ Icc (-1 : ℝ) 1 then (2 : ℝ)⁻¹ else 0) = (1 : ℝ) ^ 2 / 3 := by
    simpa using (integral_sq_uniform_symm one_pos).2
  rw [hsq] at hval; norm_num at hval

/-- Negative witness on `ℝ`: the standard Cauchy density is not log-concave. -/
theorem not_isLogConcaveDensity_cauchy :
    ¬ IsLogConcaveDensity (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) := fun hlc ↦ by
  have h := hlc.2.rpow_mul_rpow_le (x := (1 : ℝ)) (y := (3 : ℝ))
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hsq := mul_le_mul_of_nonneg h h (by positivity) (by positivity)
  rw [← mul_mul_mul_comm, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    show (π * (1 + (1 : ℝ) ^ 2))⁻¹ * (π * (1 + (3 : ℝ) ^ 2))⁻¹ = (20 * π ^ 2)⁻¹ by ring,
    show (π * (1 + (2 : ℝ) ^ 2))⁻¹ * (π * (1 + (2 : ℝ) ^ 2))⁻¹ = (25 * π ^ 2)⁻¹ by ring,
    inv_le_inv₀ (by positivity) (by positivity)] at hsq
  linarith [sq_pos_of_pos Real.pi_pos]

/-- Negative witness on `ℝ`: the standard Cauchy density is not centered (nor isotropic). -/
theorem not_isCenteredDensity_cauchy :
    ¬ IsCenteredDensity (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) ∧
      ¬ IsIsotropicDensity (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) := by
  have hnot_cent : ¬ IsCenteredDensity (fun x : ℝ ↦ (π * (1 + x ^ 2))⁻¹) := fun hcent ↦ by
    have hint_on : IntegrableOn (fun x : ℝ ↦ (2 * π * x)⁻¹) (Ioi (1 : ℝ)) volume := by
      refine hcent.2.1.integrableOn.mono'
        (measurable_inv.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := mem_Ioi.mp hx; have hx_pos : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul,
        show (2 * π * x)⁻¹ = π⁻¹ * (2 * x)⁻¹ by rw [mul_inv, mul_inv]; ring,
        show (π * (1 + x ^ 2))⁻¹ * x = π⁻¹ * (x / (1 + x ^ 2)) by
          rw [mul_inv, div_eq_mul_inv]; ring]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact not_integrableOn_Ioi_inv (IntegrableOn.congr_fun (hint_on.const_mul (2 * π))
      (fun x _ ↦ by field_simp [Real.pi_ne_zero]) measurableSet_Ioi)
  exact ⟨hnot_cent, fun hiso ↦ hnot_cent hiso.1⟩

end Witnesses

end MeasureTheory
