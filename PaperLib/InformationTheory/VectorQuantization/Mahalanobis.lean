module

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.Zador
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.InformationTheory.VectorQuantization.SingularDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Mahalanobis Quantization Scaling and Hypercube Affine Pushforwards

Develops the Mahalanobis seminorm and extended metric induced by a symmetric positive
(semi)definite matrix $S \in \mathbb{R}^{d \times d}$, uniform probability measures on general
closed hypercubes $\prod_{i=1}^d [x_{0,i}, x_{0,i} + L]$ and $[A, B]^d$, finite-$n$ homothety
and translation scaling laws, and the sharp asymptotic Mahalanobis quantization error scaling
$n^{1/d} e_{r,n}(\mathcal{U}([A, B]^d), |\cdot|_S) \to (B - A) Q_r([0,1]^d, \|\cdot\|_2)^{1/r}
\det(S)^{1/(2d)}$ via linear pushforward and Graf–Luschgy's regular Zador theorem.

## Main declarations

- Mahalanobis metric:
  `InformationTheory.mahalanobisSeminorm`, `InformationTheory.mahalanobisSeminorm_apply`,
  `InformationTheory.mahalanobisSeminorm_sq`, `InformationTheory.mahalanobisSeminorm_eq_zero_iff`,
  `InformationTheory.mahalanobisSeminorm_one`, `InformationTheory.mahalanobisDist`,
  `InformationTheory.mahalanobisDist_apply`,
  `InformationTheory.mahalanobisDist_eq_ofReal_sqrt_inner`, `InformationTheory.mahalanobisDist_one`.
- Hypercube uniform measures:
  `InformationTheory.boxUniformMeasure`, `InformationTheory.boxUniformMeasure_zero_one`,
  `InformationTheory.boxUniformMeasure_eq_smul_volume_restrict`,
  `InformationTheory.intervalCube_eq_boxClosed`, `InformationTheory.volume_intervalCube`,
  `InformationTheory.boxUniformMeasure_intervalCube_eq_smul_volume_restrict`.
- Affine and hypercube scaling laws:
  `InformationTheory.optQuantizationDistortion_seminormDist_map_smul_add`,
  `InformationTheory.optQuantizationError_seminormDist_map_smul_add`,
  `InformationTheory.optQuantizationDistortion_mahalanobisDist_boxUniformMeasure`,
  `InformationTheory.optQuantizationError_mahalanobisDist_boxUniformMeasure`,
  `InformationTheory.realOptQuantizationError_mahalanobisDist_boxUniformMeasure`,
  `InformationTheory.realOptQuantizationDistortion_mahalanobisDist_intervalCube`,
  `InformationTheory.realOptQuantizationError_mahalanobisDist_intervalCube`,
  `InformationTheory.sideLengthNormalized_realOptQuantizationError_mahalanobisDist_intervalCube`.
- Asymptotic Mahalanobis scaling:
  `InformationTheory.det_cfcSqrt_eq_sqrt_det`, `InformationTheory.det_cfcSqrt_pos`,
  `InformationTheory.tendsto_optQuantizationDistortion_mahalanobis_unitCube`,
  `InformationTheory.tendsto_optQuantizationError_mahalanobis_unitCube`,
  `InformationTheory.tendsto_realOptQuantizationDistortion_mahalanobis_unitCube`,
  `InformationTheory.tendsto_realOptQuantizationError_mahalanobis_unitCube`,
  `InformationTheory.hypercubeConstant_mahalanobisSeminorm`,
  `InformationTheory.tendsto_realOptQuantizationError_mahalanobis_boxUniformMeasure`,
  `InformationTheory.tendsto_optQuantizationDistortion_mahalanobis_intervalCube`,
  `InformationTheory.tendsto_realOptQuantizationDistortion_mahalanobis_intervalCube`,
  `InformationTheory.tendsto_realOptQuantizationError_mahalanobis_intervalCube`.

## References

- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Section 6.2.
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace InformationTheory

/-! ### 1. Mahalanobis Seminorm and Distance -/

section MahalanobisMetric

/-- The Mahalanobis seminorm `x ↦ ‖(CFC.sqrt S) x‖ = √⟪x, S x⟫` induced by a symmetric
positive-semidefinite real `d × d` matrix `S`. -/
def mahalanobisSeminorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (_hS : S.PosSemidef) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))).comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap

/-- Definitional unfolding of `InformationTheory.mahalanobisSeminorm`. -/
theorem mahalanobisSeminorm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    mahalanobisSeminorm S hS =
      (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap := rfl

/-- Evaluation of `mahalanobisSeminorm` as the Euclidean norm of `CFC.sqrt S` applied to `x`. -/
theorem mahalanobisSeminorm_eq_norm_sqrt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSeminorm S hS x = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ := rfl

private lemma inner_self_toEuclideanCLM_sqrt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x⟫_ℝ =
      ⟪x, S.toEuclideanLin x⟫_ℝ := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]
    rfl
  have h := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S (1 : Matrix (Fin d) (Fin d) ℝ) x
  rw [h1, LinearMap.id_apply, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg] at h
  exact h

/-- Explicit quadratic-form formula `mahalanobisSeminorm S hS x = Real.sqrt ⟪x, S x⟫_ℝ`. -/
@[simp, grind =]
theorem mahalanobisSeminorm_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSeminorm S hS x = Real.sqrt ⟪x, S.toEuclideanLin x⟫_ℝ := by
  rw [mahalanobisSeminorm_eq_norm_sqrt, norm_eq_sqrt_real_inner,
    inner_self_toEuclideanCLM_sqrt S hS x]

/-- Squared Mahalanobis seminorm equals the quadratic form `⟪x, S x⟫_ℝ`. -/
theorem mahalanobisSeminorm_sq {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSeminorm S hS x ^ 2 = ⟪x, S.toEuclideanLin x⟫_ℝ := by
  rw [mahalanobisSeminorm_apply, Real.sq_sqrt]
  rw [← inner_self_toEuclideanCLM_sqrt S hS x]
  exact real_inner_self_nonneg

/-- A positive-definite matrix `S` induces a positive-definite Mahalanobis seminorm. -/
theorem mahalanobisSeminorm_eq_zero_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSeminorm S hS.posSemidef x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hsq : ⟪x, S.toEuclideanLin x⟫_ℝ = 0 := by
    rw [← mahalanobisSeminorm_sq S hS.posSemidef x, hx, sq, mul_zero]
  have hdot : dotProduct (star x.ofLp) (S.mulVec x.ofLp) = 0 := by
    rw [← hsq, PiLp.inner_apply]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  by_contra hne
  have hxne : x.ofLp ≠ 0 := fun h ↦ hne ((WithLp.ofLp_injective 2) h)
  exact (hS.dotProduct_mulVec_pos hxne).ne' hdot

/-- Positivity of `mahalanobisSeminorm` for nonzero vectors when `S` is positive definite. -/
theorem mahalanobisSeminorm_pos_of_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < mahalanobisSeminorm S hS.posSemidef x :=
  lt_of_le_of_ne (apply_nonneg _ x) fun h ↦ hx ((mahalanobisSeminorm_eq_zero_iff hS x).mp h.symm)

/-- For the identity matrix `1`, `mahalanobisSeminorm` reduces to `normSeminorm`. -/
@[simp]
theorem mahalanobisSeminorm_one (d : ℕ) :
    mahalanobisSeminorm (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one =
      normSeminorm ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x
  rw [mahalanobisSeminorm_eq_norm_sqrt, CFC.sqrt_one, map_one, one_apply_eq_self,
    coe_normSeminorm]

/-- Extended Mahalanobis distance `ENNReal.ofReal (mahalanobisSeminorm S hS (ξ - a))` in `ℝ≥0∞`. -/
def mahalanobisDist {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  seminormDist (mahalanobisSeminorm S hS)

/-- Definitional unfolding of `InformationTheory.mahalanobisDist`. -/
theorem mahalanobisDist_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) :
    mahalanobisDist S hS = seminormDist (mahalanobisSeminorm S hS) := rfl

/-- Pointwise evaluation of `InformationTheory.mahalanobisDist`. -/
@[grind =]
theorem mahalanobisDist_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (ξ a : EuclideanSpace ℝ (Fin d)) :
    mahalanobisDist S hS ξ a = ENNReal.ofReal (mahalanobisSeminorm S hS (ξ - a)) := rfl

/-- Explicit quadratic-form expression for `mahalanobisDist`. -/
theorem mahalanobisDist_eq_ofReal_sqrt_inner {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (ξ a : EuclideanSpace ℝ (Fin d)) :
    mahalanobisDist S hS ξ a =
      ENNReal.ofReal (Real.sqrt ⟪ξ - a, S.toEuclideanLin (ξ - a)⟫_ℝ) := by
  rw [mahalanobisDist_apply, mahalanobisSeminorm_apply]

/-- Expressing `mahalanobisDist` as Euclidean `edist` after applying `CFC.sqrt S`. -/
theorem mahalanobisDist_eq_edist_sqrt {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    (ξ a : EuclideanSpace ℝ (Fin d)) :
    mahalanobisDist S hS ξ a =
      edist (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) a) := by
  rw [mahalanobisDist_apply, mahalanobisSeminorm_eq_norm_sqrt, edist_dist, dist_eq_norm, map_sub]

/-- For the identity matrix `1`, `mahalanobisDist` reduces to Euclidean `edist`. -/
@[simp]
theorem mahalanobisDist_one (d : ℕ) :
    mahalanobisDist (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one =
      (edist : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
  rw [mahalanobisDist_def, mahalanobisSeminorm_one, seminormDist_normSeminorm_eq_edist]

end MahalanobisMetric

/-! ### 2. Uniform Probability Measures on Hypercubes -/

section BoxUniformMeasure

/-- Uniform probability measure on `boxClosed x0 L = ∏ i, [x0 i, x0 i + L]`, defined as the
pushforward of `unitCubeMeasure d` along `x ↦ L • x + x0`. -/
def boxUniformMeasure {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (unitCubeMeasure d).map (fun x ↦ L • x + x0)

/-- Definitional unfolding of `InformationTheory.boxUniformMeasure`. -/
theorem boxUniformMeasure_def {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    boxUniformMeasure x0 L = (unitCubeMeasure d).map (fun x ↦ L • x + x0) := rfl

instance instIsProbabilityMeasureBoxUniformMeasure {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d))
    (L : ℝ) : IsProbabilityMeasure (boxUniformMeasure x0 L) := by
  rw [boxUniformMeasure_def]
  infer_instance

/-- `boxUniformMeasure 0 1` equals `unitCubeMeasure d`. -/
@[simp, grind =]
theorem boxUniformMeasure_zero_one (d : ℕ) :
    boxUniformMeasure (0 : EuclideanSpace ℝ (Fin d)) 1 = unitCubeMeasure d := by
  rw [boxUniformMeasure_def]
  simp only [one_smul, add_zero, Measure.map_id']

/-- For `0 < L`, `boxUniformMeasure x0 L` equals the normalized restriction of Lebesgue measure to
`boxClosed x0 L`. -/
theorem boxUniformMeasure_eq_smul_volume_restrict {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) :
    boxUniformMeasure x0 L =
      ENNReal.ofReal ((L ^ d)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (boxClosed x0 L) := by
  let T : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    ((Homeomorph.smul (Units.mk0 L hL.ne')).trans (Homeomorph.addRight x0)).toMeasurableEquiv
  have hT_apply : ∀ x : EuclideanSpace ℝ (Fin d), T x = L • x + x0 := fun _ ↦ rfl
  have hT_img : T '' unitCube d = boxClosed x0 L := by
    ext ξ
    simp only [Set.mem_image, mem_unitCube_iff, mem_boxClosed_iff, Set.mem_Icc]
    refine ⟨fun ⟨u, hu, hEq⟩ i ↦ ?_, fun hξ ↦ ⟨L⁻¹ • (ξ - x0), fun i ↦ ?_, ?_⟩⟩
    · subst hEq
      simp only [hT_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      exact ⟨mul_nonneg (inv_nonneg.mpr hL.le) (by linarith [(hξ i).1]),
        by rw [← div_eq_inv_mul, div_le_one hL]; linarith [(hξ i).2]⟩
    · ext i
      simp only [hT_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, sub_add_cancel]
  have hmap_vol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map T =
      ENNReal.ofReal ((L ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hcomp : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (fun y ↦ y + x0) ∘ (fun u ↦ L • u) := by
      ext u i
      simp [hT_apply]
    rw [hcomp, ← Measure.map_map (measurable_add_const x0) (measurable_const_smul L),
      Measure.map_addHaar_smul volume hL.ne', finrank_euclideanSpace_fin, abs_inv,
      abs_of_nonneg (pow_nonneg hL.le d),
      Measure.map_smul _ (measurable_add_const x0).aemeasurable,
      (measurePreserving_add_right volume x0).map_eq]
  refine Measure.ext fun A hA ↦ ?_
  rw [boxUniformMeasure_def]
  change ((unitCubeMeasure d).map T) A =
    (ENNReal.ofReal ((L ^ d)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (boxClosed x0 L)) A
  rw [Measure.map_apply T.measurable hA, unitCubeMeasure_def,
    Measure.restrict_apply (T.measurable hA)]
  have hpre : (T ⁻¹' A) ∩ unitCube d = T ⁻¹' (A ∩ boxClosed x0 L) := by
    ext u
    simp [← hT_img]
  rw [hpre, ← Measure.map_apply T.measurable (hA.inter (measurableSet_boxClosed x0 L)), hmap_vol]
  simp only [smul_apply, Measure.restrict_apply hA, smul_eq_mul]

/-- The closed interval cube `[A, B]^d` equals `boxClosed (A, ..., A) (B - A)`. -/
theorem intervalCube_eq_boxClosed (d : ℕ) (A B : ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc A B} =
      boxClosed (WithLp.toLp 2 fun _ : Fin d ↦ A) (B - A) := by
  ext x
  change (∀ i, x i ∈ Set.Icc A B) ↔ ∀ i, x i ∈ Set.Icc A (A + (B - A))
  simp [add_sub_cancel]

/-- Lebesgue measure of `[A, B]^d` for `A ≤ B`. -/
theorem volume_intervalCube (d : ℕ) {A B : ℝ} (hAB : A ≤ B) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ i, x i ∈ Set.Icc A B} =
      ENNReal.ofReal ((B - A) ^ d) := by
  rw [intervalCube_eq_boxClosed, volume_boxClosed _ (sub_nonneg.mpr hAB)]

/-- For `A < B`, `boxUniformMeasure` with origin `(A, ..., A)` and side `B - A` equals the
uniform probability measure `((B - A)^d)⁻¹ • volume.restrict [A, B]^d`. -/
theorem boxUniformMeasure_intervalCube_eq_smul_volume_restrict (d : ℕ) {A B : ℝ} (hAB : A < B) :
    boxUniformMeasure (WithLp.toLp 2 fun _ : Fin d ↦ A) (B - A) =
      ENNReal.ofReal (((B - A) ^ d)⁻¹) •
        (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
          {x | ∀ i, x i ∈ Set.Icc A B} := by
  rw [intervalCube_eq_boxClosed]
  exact boxUniformMeasure_eq_smul_volume_restrict _ (sub_pos.mpr hAB)

end BoxUniformMeasure

/-! ### 3. Affine and Hypercube Scaling Laws -/

section QuantizationScaling

/-- Affine scaling law for optimal `r`-th power distortion under `x ↦ c • x + b` with respect to
any real seminorm `N`. -/
theorem optQuantizationDistortion_seminormDist_map_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E) (P : Measure E)
    {c : ℝ} (hc : c ≠ 0) (b : E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion (seminormDist N) (P.map fun x ↦ c • x + b) Set.univ r n =
      ENNReal.ofReal |c| ^ r * optQuantizationDistortion (seminormDist N) P Set.univ r n := by
  let h : E ≃ₜ E := (Homeomorph.smul (Units.mk0 c hc)).trans (Homeomorph.addRight b)
  let e : E ≃ᵐ E := h.toMeasurableEquiv
  have he_img : e '' Set.univ = Set.univ := by simp [Set.image_univ]
  have he_apply : ∀ x : E, e x = c • x + b := fun _ ↦ rfl
  have he_dist : (fun x y : E ↦ seminormDist N (e x) (e y)) =
      fun x y : E ↦ ENNReal.ofReal |c| * seminormDist N x y := by
    ext x y
    rw [seminormDist_apply, seminormDist_apply, he_apply, he_apply,
      add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul, Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg c)]
  have hmap : P.map (fun x ↦ c • x + b) = P.map e := rfl
  rw [hmap, ← he_img, optQuantizationDistortion_map_equiv (seminormDist N) P e Set.univ r n,
    he_dist, he_img]
  exact optQuantizationDistortion_smul_cost (seminormDist N) P Set.univ
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne' ENNReal.ofReal_ne_top hr n

/-- Affine scaling law for optimal `L^r` quantization error under `x ↦ c • x + b` with respect to
any real seminorm `N`. -/
theorem optQuantizationError_seminormDist_map_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E) (P : Measure E)
    {c : ℝ} (hc : c ≠ 0) (b : E) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError (seminormDist N) (P.map fun x ↦ c • x + b) Set.univ r n =
      ENNReal.ofReal |c| * optQuantizationError (seminormDist N) P Set.univ r n := by
  rw [optQuantizationError_def,
    optQuantizationDistortion_seminormDist_map_smul_add N P hc b hr.le n,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), one_div,
    ENNReal.rpow_rpow_inv hr.ne', optQuantizationError_def, one_div]

/-- Real-valued affine scaling law for optimal `r`-th power distortion under `x ↦ c • x + b`
with respect to any real seminorm `N`. -/
theorem realOptQuantizationDistortion_seminormDist_map_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E) (P : Measure E)
    {c : ℝ} (hc : c ≠ 0) (b : E) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    realOptQuantizationDistortion (seminormDist N) (P.map fun x ↦ c • x + b) Set.univ r n =
      |c| ^ r * realOptQuantizationDistortion (seminormDist N) P Set.univ r n := by
  rw [realOptQuantizationDistortion_def,
    optQuantizationDistortion_seminormDist_map_smul_add N P hc b hr n,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg c),
    realOptQuantizationDistortion_def]

/-- Real-valued affine scaling law for optimal `L^r` quantization error under `x ↦ c • x + b`
with respect to any real seminorm `N`. -/
theorem realOptQuantizationError_seminormDist_map_smul_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (N : Seminorm ℝ E) (P : Measure E)
    {c : ℝ} (hc : c ≠ 0) (b : E) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realOptQuantizationError (seminormDist N) (P.map fun x ↦ c • x + b) Set.univ r n =
      |c| * realOptQuantizationError (seminormDist N) P Set.univ r n := by
  rw [realOptQuantizationError_def,
    optQuantizationError_seminormDist_map_smul_add N P hc b hr n,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), realOptQuantizationError_def]

/-- Optimal `r`-th power distortion scaling on `boxUniformMeasure x0 L` (`0 < L`) for any seminorm
`N`. -/
theorem optQuantizationDistortion_seminormDist_boxUniformMeasure {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion (seminormDist N) (boxUniformMeasure x0 L) Set.univ r n =
      ENNReal.ofReal (L ^ r) *
        optQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n := by
  rw [boxUniformMeasure_def,
    optQuantizationDistortion_seminormDist_map_smul_add N (unitCubeMeasure d) hL.ne' x0 hr n,
    abs_of_pos hL, ENNReal.ofReal_rpow_of_nonneg hL.le hr]

/-- Optimal `L^r` error scaling on `boxUniformMeasure x0 L` (`0 < L`) for any seminorm `N`. -/
theorem optQuantizationError_seminormDist_boxUniformMeasure {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError (seminormDist N) (boxUniformMeasure x0 L) Set.univ r n =
      ENNReal.ofReal L *
        optQuantizationError (seminormDist N) (unitCubeMeasure d) Set.univ r n := by
  rw [boxUniformMeasure_def,
    optQuantizationError_seminormDist_map_smul_add N (unitCubeMeasure d) hL.ne' x0 hr n,
    abs_of_pos hL]

/-- Real-valued optimal `r`-th power distortion scaling on `boxUniformMeasure x0 L` (`0 < L`) for
any seminorm `N`. -/
theorem realOptQuantizationDistortion_seminormDist_boxUniformMeasure {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    realOptQuantizationDistortion (seminormDist N) (boxUniformMeasure x0 L) Set.univ r n =
      L ^ r * realOptQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n := by
  rw [boxUniformMeasure_def,
    realOptQuantizationDistortion_seminormDist_map_smul_add N (unitCubeMeasure d) hL.ne' x0 hr n,
    abs_of_pos hL]

/-- Real-valued optimal `L^r` error scaling on `boxUniformMeasure x0 L` (`0 < L`) for any seminorm
`N`. -/
theorem realOptQuantizationError_seminormDist_boxUniformMeasure {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realOptQuantizationError (seminormDist N) (boxUniformMeasure x0 L) Set.univ r n =
      L * realOptQuantizationError (seminormDist N) (unitCubeMeasure d) Set.univ r n := by
  rw [boxUniformMeasure_def,
    realOptQuantizationError_seminormDist_map_smul_add N (unitCubeMeasure d) hL.ne' x0 hr n,
    abs_of_pos hL]

/-- Mahalanobis `r`-th power distortion scaling on `boxUniformMeasure x0 L` (`0 < L`). -/
theorem optQuantizationDistortion_mahalanobisDist_boxUniformMeasure {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion (mahalanobisDist S hS) (boxUniformMeasure x0 L) Set.univ r n =
      ENNReal.ofReal (L ^ r) *
        optQuantizationDistortion (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n :=
  optQuantizationDistortion_seminormDist_boxUniformMeasure (mahalanobisSeminorm S hS) x0 hL hr n

/-- Mahalanobis `L^r` quantization error scaling on `boxUniformMeasure x0 L` (`0 < L`). -/
theorem optQuantizationError_mahalanobisDist_boxUniformMeasure {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError (mahalanobisDist S hS) (boxUniformMeasure x0 L) Set.univ r n =
      ENNReal.ofReal L *
        optQuantizationError (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n :=
  optQuantizationError_seminormDist_boxUniformMeasure (mahalanobisSeminorm S hS) x0 hL hr n

/-- Real-valued Mahalanobis `r`-th power distortion scaling on `boxUniformMeasure x0 L`
(`0 < L`). -/
theorem realOptQuantizationDistortion_mahalanobisDist_boxUniformMeasure {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    realOptQuantizationDistortion (mahalanobisDist S hS) (boxUniformMeasure x0 L) Set.univ r n =
      L ^ r *
        realOptQuantizationDistortion (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n :=
  realOptQuantizationDistortion_seminormDist_boxUniformMeasure (mahalanobisSeminorm S hS)
    x0 hL hr n

/-- Real-valued Mahalanobis `L^r` quantization error scaling on `boxUniformMeasure x0 L`
(`0 < L`). -/
theorem realOptQuantizationError_mahalanobisDist_boxUniformMeasure {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realOptQuantizationError (mahalanobisDist S hS) (boxUniformMeasure x0 L) Set.univ r n =
      L * realOptQuantizationError (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n :=
  realOptQuantizationError_seminormDist_boxUniformMeasure (mahalanobisSeminorm S hS) x0 hL hr n

/-- Mahalanobis `r`-th power distortion scaling on `[A, B]^d` (`A < B`). -/
theorem optQuantizationDistortion_mahalanobisDist_intervalCube {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion (mahalanobisDist S hS)
        (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | ∀ i, x i ∈ Set.Icc A B})
        Set.univ r n =
      ENNReal.ofReal ((B - A) ^ r) *
        optQuantizationDistortion (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact optQuantizationDistortion_mahalanobisDist_boxUniformMeasure S hS _ (sub_pos.mpr hAB) hr n

/-- Mahalanobis `L^r` error scaling on `[A, B]^d` (`A < B`). -/
theorem optQuantizationError_mahalanobisDist_intervalCube {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    optQuantizationError (mahalanobisDist S hS)
        (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | ∀ i, x i ∈ Set.Icc A B})
        Set.univ r n =
      ENNReal.ofReal (B - A) *
        optQuantizationError (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact optQuantizationError_mahalanobisDist_boxUniformMeasure S hS _ (sub_pos.mpr hAB) hr n

/-- Real-valued Mahalanobis `r`-th power distortion scaling on `[A, B]^d` (`A < B`). -/
theorem realOptQuantizationDistortion_mahalanobisDist_intervalCube {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    realOptQuantizationDistortion (mahalanobisDist S hS)
        (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | ∀ i, x i ∈ Set.Icc A B})
        Set.univ r n =
      (B - A) ^ r *
        realOptQuantizationDistortion (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact realOptQuantizationDistortion_mahalanobisDist_boxUniformMeasure S hS _
    (sub_pos.mpr hAB) hr n

/-- Real-valued Mahalanobis `L^r` error scaling on `[A, B]^d` (`A < B`). -/
theorem realOptQuantizationError_mahalanobisDist_intervalCube {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    realOptQuantizationError (mahalanobisDist S hS)
        (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {x | ∀ i, x i ∈ Set.Icc A B})
        Set.univ r n =
      (B - A) *
        realOptQuantizationError (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact realOptQuantizationError_mahalanobisDist_boxUniformMeasure S hS _ (sub_pos.mpr hAB) hr n

/-- Side-length normalization invariance: for `1 ≤ d` and `A < B`,
`λ_d([A, B]^d)^{-1/d} * e_{r,n}(U([A, B]^d), |·|_S)` equals `e_{r,n}(U([0, 1]^d), |·|_S)`. -/
theorem sideLengthNormalized_realOptQuantizationError_mahalanobisDist_intervalCube {d : ℕ}
    (hd : 1 ≤ d) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).real
          {x | ∀ i, x i ∈ Set.Icc A B}) ^ (-(1 : ℝ) / (d : ℝ)) *
        realOptQuantizationError (mahalanobisDist S hS)
          (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
            (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
              {x | ∀ i, x i ∈ Set.Icc A B})
          Set.univ r n =
      realOptQuantizationError (mahalanobisDist S hS) (unitCubeMeasure d) Set.univ r n := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hBA : 0 < B - A := sub_pos.mpr hAB
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      {x | ∀ i, x i ∈ Set.Icc A B} = (B - A) ^ d := by
    rw [measureReal_def, volume_intervalCube d hAB.le,
      ENNReal.toReal_ofReal (pow_nonneg hBA.le d)]
  have hpow : ((B - A) ^ d) ^ (-(1 : ℝ) / (d : ℝ)) = (B - A)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBA.le,
      show (d : ℝ) * (-(1 : ℝ) / (d : ℝ)) = -1 by field_simp [hd_pos.ne'],
      Real.rpow_neg_one]
  rw [hvol, hpow, realOptQuantizationError_mahalanobisDist_intervalCube S hS hAB hr n,
    ← mul_assoc, inv_mul_cancel₀ hBA.ne', one_mul]

end QuantizationScaling

/-! ### 4. Asymptotic Mahalanobis Scaling -/

section AsymptoticMahalanobis

/-- Determinant of the matrix square root `CFC.sqrt S` for positive-definite real `S`. -/
theorem det_cfcSqrt_eq_sqrt_det {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det = Real.sqrt S.det := by
  rw [hS.posSemidef.det_sqrt, RCLike.sqrt_real]

/-- For positive-definite real `S`, `0 < (CFC.sqrt S).det`. -/
theorem det_cfcSqrt_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    0 < (CFC.sqrt S).det := by
  rw [det_cfcSqrt_eq_sqrt_det hS]
  exact Real.sqrt_pos.mpr hS.det_pos

private lemma optQuantizationDistortion_mahalanobisDist_eq_edist_map {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (r : ℝ) (n : ℕ) :
    optQuantizationDistortion (mahalanobisDist S hS.posSemidef) (unitCubeMeasure d) Set.univ r n =
      optQuantizationDistortion edist
        ((unitCubeMeasure d).map ((CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'))
        Set.univ r n := by
  let L_S : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let e_S : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    L_S.toHomeomorph.toMeasurableEquiv
  have he_img : e_S '' Set.univ = Set.univ := by simp [Set.image_univ]
  have hcost : (fun x y : EuclideanSpace ℝ (Fin d) ↦ edist (e_S x) (e_S y)) =
      mahalanobisDist S hS.posSemidef := by
    ext x y
    change edist (L_S x) (L_S y) = _
    rw [mahalanobisDist_eq_edist_sqrt S hS.posSemidef x y]
    simp [L_S]
  have hmap : (unitCubeMeasure d).map L_S = (unitCubeMeasure d).map e_S := rfl
  rw [hmap, ← he_img,
    optQuantizationDistortion_map_equiv edist (unitCubeMeasure d) e_S Set.univ r n,
    he_img, hcost]

private lemma map_toEuclideanCLE_unitCubeMeasure_eq_withDensity {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
    (unitCubeMeasure d).map L_S =
      volume.withDensity
        ((L_S '' unitCube d).indicator fun _ ↦ ENNReal.ofReal (Real.sqrt S.det)⁻¹) := by
  intro L_S
  let K_S : Set (EuclideanSpace ℝ (Fin d)) := L_S '' unitCube d
  have hK_comp : IsCompact K_S := (isCompact_unitCube d).image L_S.continuous
  have hK_meas : MeasurableSet K_S := hK_comp.isClosed.measurableSet
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply L_S.continuous.measurable hA, unitCubeMeasure_def,
    Measure.restrict_apply (L_S.continuous.measurable hA)]
  have hpre : (L_S ⁻¹' A) ∩ unitCube d = L_S ⁻¹' (A ∩ K_S) := by
    ext x
    simp [K_S, L_S.injective.mem_set_image]
  rw [hpre, Measure.addHaar_preimage_continuousLinearEquiv volume L_S (A ∩ K_S)]
  have hinv_comp :
      (L_S.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (L_S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id := by
    ext x
    simp
  have hdet_mul :
      LinearMap.det (L_S.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
        LinearMap.det (L_S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 1 := by
    rw [← LinearMap.det_comp, hinv_comp, LinearMap.det_id]
  have hdet_symm_eq :
      LinearMap.det (L_S.symm : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (Real.sqrt S.det)⁻¹ := by
    have hLdet :
        LinearMap.det (L_S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
          Real.sqrt S.det := by
      rw [Matrix.det_toEuclideanCLE, det_cfcSqrt_eq_sqrt_det hS]
    rw [hLdet] at hdet_mul
    exact eq_inv_of_mul_eq_one_left hdet_mul
  have hdet_symm : |LinearMap.det (L_S.symm :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| = (Real.sqrt S.det)⁻¹ := by
    rw [hdet_symm_eq, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos))]
  rw [hdet_symm, withDensity_apply _ hA, setLIntegral_indicator hK_meas, setLIntegral_const,
    Set.inter_comm K_S A, mul_comm]

private lemma volume_image_toEuclideanCLE_unitCube {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (((CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne') '' unitCube d) =
      ENNReal.ofReal (Real.sqrt S.det) := by
  rw [Measure.addHaar_image_continuousLinearEquiv, Matrix.det_toEuclideanCLE,
    det_cfcSqrt_eq_sqrt_det hS, abs_of_pos (Real.sqrt_pos.mpr hS.det_pos), volume_unitCube, mul_one]

private lemma lintegral_enorm_rpow_map_toEuclideanCLE_lt_top {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    ∫⁻ u, ‖u‖ₑ ^ (r + 1) ∂((unitCubeMeasure d).map
      ((CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne')) < ⊤ := by
  let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let K_S : Set (EuclideanSpace ℝ (Fin d)) := L_S '' unitCube d
  let P_S := (unitCubeMeasure d).map L_S
  have hK_comp : IsCompact K_S := (isCompact_unitCube d).image L_S.continuous
  have hK_meas : MeasurableSet K_S := hK_comp.isClosed.measurableSet
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hP_compl : P_S K_Sᶜ = 0 := by
    change ((unitCubeMeasure d).map L_S) K_Sᶜ = 0
    rw [Measure.map_apply L_S.continuous.measurable hK_meas.compl, unitCubeMeasure_def,
      Measure.restrict_apply (L_S.continuous.measurable hK_meas.compl)]
    have hempty : (L_S ⁻¹' K_Sᶜ) ∩ unitCube d = ∅ := by
      ext x
      simp [K_S]
    rw [hempty, measure_empty]
  have hprob : IsProbabilityMeasure P_S := inferInstance
  have hle : ∀ᵐ u ∂P_S, ‖u‖ₑ ^ (r + 1) ≤ ENNReal.ofReal (R ^ (r + 1)) := by
    filter_upwards [mem_ae_iff.mpr hP_compl] with u hu
    have huR : ‖u‖ ≤ R := by
      have hmem := hR₀ hu
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left _ _)
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖u‖ ^ (r + 1)
      _ ≤ ENNReal.ofReal R ^ (r + 1) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal huR) (by positivity)
      _ = ENNReal.ofReal (R ^ (r + 1)) :=
          ENNReal.ofReal_rpow_of_nonneg hR_nn (by positivity)
  calc ∫⁻ u, ‖u‖ₑ ^ (r + 1) ∂P_S
    _ ≤ ∫⁻ _u, ENNReal.ofReal (R ^ (r + 1)) ∂P_S := lintegral_mono_ae hle
    _ = ENNReal.ofReal (R ^ (r + 1)) := by rw [lintegral_const, hprob.measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma lintegral_rnDeriv_rpow_map_toEuclideanCLE {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    let P_S := (unitCubeMeasure d).map ((CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne')
    ∫⁻ u, (P_S.rnDeriv volume u) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume =
      ENNReal.ofReal (S.det ^ (r / (2 * ((d : ℝ) + r)))) := by
  intro P_S
  let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let K_S : Set (EuclideanSpace ℝ (Fin d)) := L_S '' unitCube d
  have hK_meas : MeasurableSet K_S :=
    ((isCompact_unitCube d).image L_S.continuous).isClosed.measurableSet
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  have hp_pos : 0 < p := by positivity
  have hP_wd := map_toEuclideanCLE_unitCubeMeasure_eq_withDensity hS
  have hrn : P_S.rnDeriv volume =ᵐ[volume]
      K_S.indicator fun _ ↦ ENNReal.ofReal (Real.sqrt S.det)⁻¹ := by
    change ((unitCubeMeasure d).map L_S).rnDeriv volume =ᵐ[volume] _
    rw [hP_wd]
    exact Measure.rnDeriv_withDensity volume (measurable_const.indicator hK_meas)
  have hrn_rpow : (fun u ↦ (P_S.rnDeriv volume u) ^ p) =ᵐ[volume]
      K_S.indicator fun _ ↦ ENNReal.ofReal (((Real.sqrt S.det)⁻¹) ^ p) := by
    filter_upwards [hrn] with u hu
    rw [hu]
    by_cases huK : u ∈ K_S
    · simp only [Set.indicator_of_mem huK]
      exact ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg S.det)) hp_pos.le
    · simp [huK, ENNReal.zero_rpow_of_pos hp_pos]
  rw [lintegral_congr_ae hrn_rpow, lintegral_indicator hK_meas, setLIntegral_const,
    volume_image_toEuclideanCLE_unitCube hS,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg S.det)) p)]
  congr 1
  have hdet : 0 < S.det := hS.det_pos
  have hsqrt : Real.sqrt S.det = S.det ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow S.det
  rw [hsqrt, ← Real.rpow_neg hdet.le, ← Real.rpow_mul hdet.le, ← Real.rpow_add hdet]
  congr 1
  dsimp [p]
  field_simp [(add_pos hd_pos hr).ne']
  ring

private lemma integral_rnDeriv_rpow_map_toEuclideanCLE {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    let P_S := (unitCubeMeasure d).map ((CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne')
    ∫ u, (P_S.rnDeriv volume u).toReal ^ ((d : ℝ) / ((d : ℝ) + r)) =
      S.det ^ (r / (2 * ((d : ℝ) + r))) := by
  intro P_S
  let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let K_S : Set (EuclideanSpace ℝ (Fin d)) := L_S '' unitCube d
  have hK_meas : MeasurableSet K_S :=
    ((isCompact_unitCube d).image L_S.continuous).isClosed.measurableSet
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  have hp_pos : 0 < p := by positivity
  have hP_wd := map_toEuclideanCLE_unitCubeMeasure_eq_withDensity hS
  have hrn : P_S.rnDeriv volume =ᵐ[volume]
      K_S.indicator fun _ ↦ ENNReal.ofReal (Real.sqrt S.det)⁻¹ := by
    change ((unitCubeMeasure d).map L_S).rnDeriv volume =ᵐ[volume] _
    rw [hP_wd]
    exact Measure.rnDeriv_withDensity volume (measurable_const.indicator hK_meas)
  have hrn_real : (fun u ↦ (P_S.rnDeriv volume u).toReal ^ p) =ᵐ[volume]
      K_S.indicator fun _ ↦ ((Real.sqrt S.det)⁻¹) ^ p := by
    filter_upwards [hrn] with u hu
    rw [hu]
    by_cases huK : u ∈ K_S
    · simp [huK, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg S.det))]
    · simp [huK, Real.zero_rpow hp_pos.ne']
  rw [integral_congr_ae hrn_real, integral_indicator hK_meas, setIntegral_const,
    measureReal_def, volume_image_toEuclideanCLE_unitCube hS,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg S.det), smul_eq_mul]
  have hdet : 0 < S.det := hS.det_pos
  have hsqrt : Real.sqrt S.det = S.det ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow S.det
  rw [hsqrt, ← Real.rpow_neg hdet.le, ← Real.rpow_mul hdet.le, ← Real.rpow_add hdet]
  congr 1
  dsimp [p]
  field_simp [(add_pos hd_pos hr).ne']
  ring

/-- Sharp asymptotic Mahalanobis quantization distortion limit on `[0, 1]^d`. -/
theorem tendsto_optQuantizationDistortion_mahalanobis_unitCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
            (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        ENNReal.ofReal (S.det ^ (r / (2 * (d : ℝ)))))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let P_S := (unitCubeMeasure d).map L_S
  have hprob : IsProbabilityMeasure P_S := inferInstance
  have hmom : ∫⁻ u, ‖u‖ₑ ^ (r + 1) ∂P_S < ⊤ :=
    lintegral_enorm_rpow_map_toEuclideanCLE_lt_top hS hr
  have hz := tendsto_optQuantizationDistortion_zador_of_enorm hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h)
    hr zero_lt_one P_S hmom
  have heq : (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
          (unitCubeMeasure d) Set.univ r n) =
      fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))))
          P_S Set.univ r n := by
    ext n
    rw [seminormDist_normSeminorm_eq_edist,
      optQuantizationDistortion_mahalanobisDist_eq_edist_map hS r n]
  have hlim : (∫⁻ u, (P_S.rnDeriv volume u) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
        (((d : ℝ) + r) / (d : ℝ)) =
      ENNReal.ofReal (S.det ^ (r / (2 * (d : ℝ)))) := by
    rw [lintegral_rnDeriv_rpow_map_toEuclideanCLE hd hS hr,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hS.det_pos _),
      ← Real.rpow_mul hS.det_pos.le]
    congr 2
    field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']
  rw [heq, ← hlim]
  exact hz

/-- Sharp asymptotic Mahalanobis `L^r` quantization error limit on `[0, 1]^d` in `ℝ≥0∞`. -/
theorem tendsto_optQuantizationError_mahalanobis_unitCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (mahalanobisDist S hS.posSemidef)
            (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        ENNReal.ofReal (S.det ^ ((1 : ℝ) / (2 * (d : ℝ)))))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hrpow := ((ENNReal.continuous_rpow_const (y := 1 / r)).tendsto _).comp
    (tendsto_optQuantizationDistortion_mahalanobis_unitCube hd hS hr)
  have hlim : (hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        ENNReal.ofReal (S.det ^ (r / (2 * (d : ℝ))))) ^ (1 / r) =
      hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        ENNReal.ofReal (S.det ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hS.det_pos _),
      ← Real.rpow_mul hS.det_pos.le]
    congr 2
    field_simp [hr.ne', hd_pos.ne']
  rw [← hlim]
  refine hrpow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (one_div_nonneg.mpr hr.le),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    ← optQuantizationError_def]

/-- Sharp real-valued asymptotic Mahalanobis distortion limit on `[0, 1]^d`. -/
theorem tendsto_realOptQuantizationDistortion_mahalanobis_unitCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (mahalanobisDist S hS.posSemidef)
            (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S.det ^ (r / (2 * (d : ℝ))))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let L_S := (CFC.sqrt S).toEuclideanCLE (det_cfcSqrt_pos hS).ne'
  let P_S := (unitCubeMeasure d).map L_S
  have hprob : IsProbabilityMeasure P_S := inferInstance
  have hmom : ∫⁻ u, ‖u‖ₑ ^ (r + 1) ∂P_S < ⊤ :=
    lintegral_enorm_rpow_map_toEuclideanCLE_lt_top hS hr
  have hz := tendsto_realOptQuantizationDistortion_zador_of_enorm hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h)
    hr zero_lt_one P_S hmom
  have heq : (fun n : ℕ ↦
      (n : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (mahalanobisDist S hS.posSemidef)
          (unitCubeMeasure d) Set.univ r n) =
      fun n : ℕ ↦ (n : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (seminormDist (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))))
          P_S Set.univ r n := by
    ext n
    rw [realOptQuantizationDistortion_def, realOptQuantizationDistortion_def,
      optQuantizationDistortion_mahalanobisDist_eq_edist_map hS r n,
      seminormDist_normSeminorm_eq_edist]
  have hlim : (∫ u, (P_S.rnDeriv volume u).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
        (((d : ℝ) + r) / (d : ℝ)) =
      S.det ^ (r / (2 * (d : ℝ))) := by
    rw [integral_rnDeriv_rpow_map_toEuclideanCLE hd hS hr, ← Real.rpow_mul hS.det_pos.le]
    congr 1
    field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']
  rw [heq, ← hlim]
  exact hz

/-- Sharp real-valued asymptotic Mahalanobis `L^r` quantization error limit on `[0, 1]^d`. -/
theorem tendsto_realOptQuantizationError_mahalanobis_unitCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (mahalanobisDist S hS.posSemidef)
            (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        S.det ^ ((1 : ℝ) / (2 * (d : ℝ))))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hrpow := ((Continuous.rpow_const continuous_id
    fun _ ↦ Or.inr (one_div_nonneg.mpr hr.le)).tendsto _).comp
    (tendsto_realOptQuantizationDistortion_mahalanobis_unitCube hd hS hr)
  have hQ_nn : 0 ≤ hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r := by
    rw [hypercubeConstant_def]
    exact ENNReal.toReal_nonneg
  have hlim_eq : (hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S.det ^ (r / (2 * (d : ℝ)))) ^ (1 / r) =
      hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        S.det ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
    rw [Real.mul_rpow hQ_nn (Real.rpow_nonneg hS.det_pos.le _),
      ← Real.rpow_mul hS.det_pos.le]
    congr 2
    field_simp [hr.ne', hd_pos.ne']
  rw [← hlim_eq]
  refine hrpow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, id_eq]
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realOptQuantizationDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realOptQuantizationDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← realOptQuantizationError_def]

/-- Exact formula for the hypercube quantization constant of the Mahalanobis norm:
`Q_r([0, 1]^d, |·|_S) = Q_r([0, 1]^d, ‖·‖_2) * det(S)^{r/(2d)}`. -/
theorem hypercubeConstant_mahalanobisSeminorm {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {r : ℝ} (hr : 0 < r) :
    hypercubeConstant d (mahalanobisSeminorm S hS.posSemidef) r =
      hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S.det ^ (r / (2 * (d : ℝ))) :=
  tendsto_nhds_unique
    (tendsto_unitCube_realOptQuantizationDistortion hd (mahalanobisSeminorm S hS.posSemidef) hr)
    (tendsto_realOptQuantizationDistortion_mahalanobis_unitCube hd hS hr)

/-- Sharp asymptotic Mahalanobis distortion limit on `boxUniformMeasure x0 L` (`0 < L`) in
`ℝ≥0∞`. -/
theorem tendsto_optQuantizationDistortion_mahalanobis_boxUniformMeasure {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
            (boxUniformMeasure x0 L) Set.univ r n)
      atTop (𝓝 (ENNReal.ofReal (L ^ r) *
        hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        ENNReal.ofReal (S.det ^ (r / (2 * (d : ℝ)))))) := by
  have htend := ENNReal.Tendsto.const_mul
    (tendsto_optQuantizationDistortion_mahalanobis_unitCube hd hS hr)
    (a := ENNReal.ofReal (L ^ r)) (Or.inr ENNReal.ofReal_ne_top)
  rw [← mul_assoc] at htend
  refine htend.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [optQuantizationDistortion_mahalanobisDist_boxUniformMeasure S hS.posSemidef x0 hL hr.le n]
  ring

/-- Sharp asymptotic Mahalanobis `L^r` error limit on `boxUniformMeasure x0 L` (`0 < L`) in
`ℝ≥0∞`. -/
theorem tendsto_optQuantizationError_mahalanobis_boxUniformMeasure {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (mahalanobisDist S hS.posSemidef)
            (boxUniformMeasure x0 L) Set.univ r n)
      atTop (𝓝 (ENNReal.ofReal L *
        hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        ENNReal.ofReal (S.det ^ ((1 : ℝ) / (2 * (d : ℝ)))))) := by
  have htend := ENNReal.Tendsto.const_mul
    (tendsto_optQuantizationError_mahalanobis_unitCube hd hS hr)
    (a := ENNReal.ofReal L) (Or.inr ENNReal.ofReal_ne_top)
  rw [← mul_assoc] at htend
  refine htend.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [optQuantizationError_mahalanobisDist_boxUniformMeasure S hS.posSemidef x0 hL hr n]
  ring

/-- Sharp real-valued asymptotic Mahalanobis distortion limit on `boxUniformMeasure x0 L`
(`0 < L`). -/
theorem tendsto_realOptQuantizationDistortion_mahalanobis_boxUniformMeasure {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (mahalanobisDist S hS.posSemidef)
            (boxUniformMeasure x0 L) Set.univ r n)
      atTop (𝓝 (L ^ r *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S.det ^ (r / (2 * (d : ℝ))))) := by
  have htend := (tendsto_realOptQuantizationDistortion_mahalanobis_unitCube hd hS hr).const_mul
    (L ^ r)
  rw [← mul_assoc] at htend
  refine htend.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [realOptQuantizationDistortion_mahalanobisDist_boxUniformMeasure S hS.posSemidef x0 hL hr.le n]
  ring

/-- Sharp real-valued asymptotic Mahalanobis `L^r` error limit on `boxUniformMeasure x0 L`
(`0 < L`). -/
theorem tendsto_realOptQuantizationError_mahalanobis_boxUniformMeasure {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (mahalanobisDist S hS.posSemidef)
            (boxUniformMeasure x0 L) Set.univ r n)
      atTop (𝓝 (L *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        S.det ^ ((1 : ℝ) / (2 * (d : ℝ))))) := by
  have htend := (tendsto_realOptQuantizationError_mahalanobis_unitCube hd hS hr).const_mul L
  rw [← mul_assoc] at htend
  refine htend.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [realOptQuantizationError_mahalanobisDist_boxUniformMeasure S hS.posSemidef x0 hL hr n]
  ring

/-- Sharp asymptotic Mahalanobis distortion limit on `[A, B]^d` (`A < B`) in `ℝ≥0∞`. -/
theorem tendsto_optQuantizationDistortion_mahalanobis_intervalCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (mahalanobisDist S hS.posSemidef)
            (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
              (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                {x | ∀ i, x i ∈ Set.Icc A B})
            Set.univ r n)
      atTop (𝓝 (ENNReal.ofReal ((B - A) ^ r) *
        hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        ENNReal.ofReal (S.det ^ (r / (2 * (d : ℝ)))))) := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact tendsto_optQuantizationDistortion_mahalanobis_boxUniformMeasure hd hS _
    (sub_pos.mpr hAB) hr

/-- Sharp real-valued asymptotic Mahalanobis distortion limit on `[A, B]^d` (`A < B`). -/
theorem tendsto_realOptQuantizationDistortion_mahalanobis_intervalCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (mahalanobisDist S hS.posSemidef)
            (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
              (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                {x | ∀ i, x i ∈ Set.Icc A B})
            Set.univ r n)
      atTop (𝓝 ((B - A) ^ r *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        S.det ^ (r / (2 * (d : ℝ))))) := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact tendsto_realOptQuantizationDistortion_mahalanobis_boxUniformMeasure hd hS _
    (sub_pos.mpr hAB) hr

/-- Sharp asymptotic Mahalanobis `L^r` quantization error limit on `[A, B]^d` (`A < B`)
in `ℝ≥0∞`. -/
theorem tendsto_optQuantizationError_mahalanobis_intervalCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (mahalanobisDist S hS.posSemidef)
            (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
              (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                {x | ∀ i, x i ∈ Set.Icc A B})
            Set.univ r n)
      atTop (𝓝 (ENNReal.ofReal (B - A) *
        hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        ENNReal.ofReal (S.det ^ ((1 : ℝ) / (2 * (d : ℝ)))))) := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact tendsto_optQuantizationError_mahalanobis_boxUniformMeasure hd hS _ (sub_pos.mpr hAB) hr

/-- Sharp real-valued asymptotic Mahalanobis `L^r` quantization error limit on `[A, B]^d` (`A < B`)
(`prop:vq-mahalanobis(2)`):
`n^{1/d} e_{r,n}(U([A, B]^d), |·|_S) → (B - A) Q_r^{1/r} det(S)^{1/(2d)}`. -/
theorem tendsto_realOptQuantizationError_mahalanobis_intervalCube {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {A B : ℝ} (hAB : A < B)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (mahalanobisDist S hS.posSemidef)
            (ENNReal.ofReal (((B - A) ^ d)⁻¹) •
              (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
                {x | ∀ i, x i ∈ Set.Icc A B})
            Set.univ r n)
      atTop (𝓝 ((B - A) *
        hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r ^ (1 / r) *
        S.det ^ ((1 : ℝ) / (2 * (d : ℝ))))) := by
  rw [← boxUniformMeasure_intervalCube_eq_smul_volume_restrict d hAB]
  exact tendsto_realOptQuantizationError_mahalanobis_boxUniformMeasure hd hS _ (sub_pos.mpr hAB) hr

end AsymptoticMahalanobis

end InformationTheory

end
