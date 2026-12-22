module

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import PaperLib.Probability.Moments.SubgaussianTail
public import PaperLib.Statistics.HighDimensional.EmpiricalCovarianceConcentration
public import PaperLib.Statistics.HighDimensional.TopEigenvector

import PaperLib.Probability.SpikedSampleCovariance.Concentration
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.BilinearNet

/-!
# Sub-Gaussian Sample Second-Moment Concentration and Two-Cluster Covariance Recovery

This module develops non-asymptotic sample second-moment concentration and centered two-cluster
covariance recovery on top of `PaperLib.Statistics.HighDimensional.TopEigenvector`:

1. **Sub-Gaussian sample second-moment concentration**: defines
   `ProbabilityTheory.sampleSecondMomentExp` (via `ProbabilityTheory.secondMomentMatrix`), bounds
   its Euclidean operator norm by `4 * C * σ ^ 2` (`l2_opNorm_sampleSecondMomentExp_le`), and
   proves explicit Bernstein plus `η = 1 / 4` sphere-net tail and high-probability confidence bounds
   for `TauCeti.sampleSecondMoment - sampleSecondMomentExp`
   (`measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le`,
   `one_sub_le_measureReal_l2_opNorm_sampleSecondMoment_sub_exp`).
2. **Centered two-cluster covariance decomposition and eigenvector recovery**: defines
   `Matrix.centeredSampleCov` (via `ProbabilityTheory.empiricalCovMatrix`), establishes the
   algebraic two-cluster rank-one spike decomposition
   (`Matrix.centeredSampleCov_twoCluster_decomp`), proves high-probability Davis–Kahan top unit
   eigenvector recovery
   (`ProbabilityTheory.twoCluster_centeredSampleCov_topUnitEigenvector_recovery`), and supplies
   a genuinely non-constant `Fin 2` Rademacher witness
   (`ProbabilityTheory.exists_sampleSecondMoment_sub_exp_tail_fin_two`).

## Main declarations

- `ProbabilityTheory.sampleSecondMomentExp`, `ProbabilityTheory.sampleSecondMomentExp_def`,
  `ProbabilityTheory.sampleSecondMomentExp_apply`,
  `ProbabilityTheory.isHermitian_sampleSecondMomentExp`,
  `ProbabilityTheory.posSemidef_sampleSecondMomentExp`,
  `ProbabilityTheory.l2_opNorm_sampleSecondMomentExp_le`,
  `ProbabilityTheory.measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le`,
  `ProbabilityTheory.one_sub_le_measureReal_l2_opNorm_sampleSecondMoment_sub_exp`.
- `Matrix.centeredSampleCov`, `Matrix.centeredSampleCov_def`, `Matrix.centeredSampleCov_apply`,
  `Matrix.centeredSampleCov_eq_sampleSecondMoment`, `Matrix.isHermitian_centeredSampleCov`,
  `Matrix.posSemidef_centeredSampleCov`, `Matrix.centeredSampleCov_twoCluster_decomp`.
- `ProbabilityTheory.twoCluster_centeredSampleCov_topUnitEigenvector_recovery`,
  `ProbabilityTheory.exists_sampleSecondMoment_sub_exp_tail_fin_two`.

## References

* Abhinav Chakraborty, Subha Maity, *The Statistical Cost of Adaptation in Multi-Source Transfer
  Learning*, arXiv:2605.09471 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Sample Second-Moment Expectation and Concentration -/

namespace ProbabilityTheory

section SampleSecondMomentExp

open scoped Matrix.Norms.L2Operator

/-- Expected empirical second-moment matrix `(m : ℝ)⁻¹ • ∑ k, E[X_k X_kᵀ]` of a finite sample
`X : Fin m → Ω → EuclideanSpace ℝ (Fin d)` under `μ`, factored onto
`ProbabilityTheory.secondMomentMatrix`. -/
@[expose]
def sampleSecondMomentExp {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, secondMomentMatrix μ (X k)

/-- Definitional expansion of `ProbabilityTheory.sampleSecondMomentExp`. -/
theorem sampleSecondMomentExp_def {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) :
    sampleSecondMomentExp μ X =
      (m : ℝ)⁻¹ • ∑ k : Fin m, Matrix.of fun i j ↦ ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂μ := by
  ext i j
  simp [sampleSecondMomentExp, secondMomentMatrix_apply, Matrix.sum_apply]

/-- Entrywise evaluation of `ProbabilityTheory.sampleSecondMomentExp`. -/
@[simp, grind =]
theorem sampleSecondMomentExp_apply {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    sampleSecondMomentExp μ X i j =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, (X k ω).ofLp i * (X k ω).ofLp j ∂μ := by
  simp [sampleSecondMomentExp_def, Matrix.sum_apply]

/-- `ProbabilityTheory.sampleSecondMomentExp μ X` is always Hermitian. -/
theorem isHermitian_sampleSecondMomentExp {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    (μ : Measure Ω) (X : Fin m → Ω → EuclideanSpace ℝ (Fin d)) :
    (sampleSecondMomentExp μ X).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, sampleSecondMomentExp_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma inner_toEuclideanLin_sum_avg {m d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin m → Fin d → Fin d → ℝ) (hM : ∀ i j, M i j = (m : ℝ)⁻¹ * ∑ k : Fin m, a k i j)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * u.ofLp j * a k i j := by
  have hip : ⟪u, M.toEuclideanLin u⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * u.ofLp j * M i j := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hip]
  have h1 : ∀ i j, u.ofLp i * u.ofLp j * M i j =
      (m : ℝ)⁻¹ * ∑ k : Fin m, u.ofLp i * u.ofLp j * a k i j := fun i j ↦ by
    rw [hM i j, ← mul_assoc, mul_comm (u.ofLp i * u.ofLp j) (m : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
  simp_rw [h1, ← Finset.mul_sum]; congr 1
  calc ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * u.ofLp j * ∑ k : Fin m, a k i j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m, u.ofLp i * u.ofLp j * a k i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d, u.ofLp i * u.ofLp j * a k i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * u.ofLp j * a k i j :=
          Finset.sum_comm

private lemma inner_sq_eq_double_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * u.ofLp j * (v.ofLp i * v.ofLp j) := by
  have hip : ⟪u, v⟫_ℝ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by simp [PiLp.inner_apply, mul_comm]
  rw [hip, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sampleSecondMomentExp_inner_eq {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {μ : Measure Ω} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hInt : ∀ k i j, Integrable (fun ω ↦ (X k ω).ofLp i * (X k ω).ofLp j) μ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (sampleSecondMomentExp μ X).toEuclideanLin u⟫_ℝ =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂μ := by
  rw [inner_toEuclideanLin_sum_avg _ _ (fun i j ↦ sampleSecondMomentExp_apply μ X i j)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← integral_const_mul,
    ← integral_finsetSum Finset.univ fun j _ ↦ (hInt k _ j).const_mul _,
    ← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hInt k i j).const_mul _]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (inner_sq_eq_double_sum u (X k ω)).symm)

/-- `ProbabilityTheory.sampleSecondMomentExp μ X` is positive semidefinite whenever every pairwise
coordinate product `(X k ·).ofLp i * (X k ·).ofLp j` is `μ`-integrable. -/
theorem posSemidef_sampleSecondMomentExp {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {μ : Measure Ω} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hInt : ∀ k i j, Integrable (fun ω ↦ (X k ω).ofLp i * (X k ω).ofLp j) μ) :
    (sampleSecondMomentExp μ X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sampleSecondMomentExp μ X)
    fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have heq : star x ⬝ᵥ (sampleSecondMomentExp μ X *ᵥ x) =
      ⟪u, (sampleSecondMomentExp μ X).toEuclideanLin u⟫_ℝ := by
    simp only [star_trivial, u, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq, sampleSecondMomentExp_inner_eq hInt u]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

private lemma integrable_coord_mul_of_subg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m d : ℕ} {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ}
    (hsubg : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω⟫_ℝ) C σ μ) :
    ∀ k i j, Integrable (fun ω ↦ (X k ω).ofLp i * (X k ω).ofLp j) μ := fun k i j ↦ by
  have hsq : ∀ l : Fin d, Integrable (fun ω ↦ (X k ω).ofLp l ^ 2) μ := fun l ↦ by
    rw [show (fun ω ↦ (X k ω).ofLp l ^ 2) = fun ω ↦
      ⟪EuclideanSpace.single l (1 : ℝ), X k ω⟫_ℝ ^ 2 by
      ext ω; simp [EuclideanSpace.inner_single_left]]
    exact (hsubg k (EuclideanSpace.single l 1) (by simp)).integrable_sq
  have haesm : ∀ l : Fin d, AEStronglyMeasurable (fun ω ↦ (X k ω).ofLp l) μ := fun l ↦ by
    rw [show (fun ω ↦ (X k ω).ofLp l) = fun ω ↦
      ⟪EuclideanSpace.single l (1 : ℝ), X k ω⟫_ℝ by
      ext ω; simp [EuclideanSpace.inner_single_left]]
    exact (hsubg k (EuclideanSpace.single l 1) (by simp)).aestronglyMeasurable
  refine ((hsq i).add (hsq j)).mono' ((haesm i).mul (haesm j)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|(X k ω).ofLp i| - |(X k ω).ofLp j|),
    sq_abs ((X k ω).ofLp i), sq_abs ((X k ω).ofLp j)]

/-- Second-moment operator-norm bound: if `1 ≤ d`, `1 ≤ m`, and every unit projection
`⟪a, X k ·⟫_ℝ` satisfies `HasCenteredSubgaussianTail _ C σ μ`, then
`‖sampleSecondMomentExp μ X‖ ≤ 4 * C * σ ^ 2`. -/
theorem l2_opNorm_sampleSecondMomentExp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ}
    (hsubg : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω⟫_ℝ) C σ μ) :
    ‖sampleSecondMomentExp μ X‖ ≤ 4 * C * σ ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨u, hu_norm, hu_eq⟩ :=
    (isHermitian_sampleSecondMomentExp μ X).exists_norm_eq_one_abs_inner_toEuclideanLin_eq
  rw [← hu_eq, sampleSecondMomentExp_inner_eq (integrable_coord_mul_of_subg hsubg) u]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le)
    (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))]
  calc (m : ℝ)⁻¹ * ∑ k : Fin m, ∫ ω, ⟪u, X k ω⟫_ℝ ^ 2 ∂μ
      ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (4 * C * σ ^ 2) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ (hsubg k u hu_norm).integral_sq_le)
          (inv_nonneg.mpr hm_pos.le)
    _ = 4 * C * σ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

private lemma sampleSecondMoment_inner_eq {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (TauCeti.sampleSecondMoment (fun k ↦ (x k).ofLp)).toEuclideanLin u⟫_ℝ =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ⟪u, x k⟫_ℝ ^ 2 := by
  rw [inner_toEuclideanLin_sum_avg _ (fun k i j ↦ (x k).ofLp i * (x k).ofLp j) (fun i j ↦ by
    simp [TauCeti.finiteMean_eq_inv_smul_sum])]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ (inner_sq_eq_double_sum u (x k)).symm

private lemma measurable_sampleSecondMoment_sub {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (hmeas : ∀ k, Measurable (X k))
    (E : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun ω ↦ TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) - E) := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.sub_apply, TauCeti.sampleSecondMoment_apply, star_trivial,
    TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
  exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp (hmeas k))).mul
      ((measurable_pi_apply j).comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp (hmeas k))))).sub measurable_const

/-- Explicit Bernstein + $\eta = 1/4$ sphere-net tail bound for the empirical second-moment matrix
`TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp)` around `sampleSecondMomentExp μ X` under
independent directional centered sub-Gaussian tails. -/
theorem measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {C σ t : ℝ} (ht : 0 < t)
    (hindep : iIndepFun X μ)
    (hsubg : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω⟫_ℝ) C σ μ) :
    μ.real {ω | t < ‖TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) -
        sampleSecondMomentExp μ X‖} ≤
      2 * (9 : ℝ) ^ d * Real.exp (-((m : ℝ) * t ^ 2) /
        (16 * (6 * (1 + 2 * C) * σ ^ 2) ^ 2 + 8 * (6 * (1 + 2 * C) * σ ^ 2) * t)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC_pos : 0 < C := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_const
  have hσ_pos : 0 < σ := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_scale
  have hInt := integrable_coord_mul_of_subg hsubg
  set η : ℝ≥0 := 1 / 4
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (η := η) (by norm_num [η])
  rw [show (1 + 2 / (η : ℝ)) = 9 by norm_num [η]] at hN_card
  set K : ℝ := 6 * (1 + 2 * C) * σ ^ 2; have hK_pos : 0 < K := by positivity
  have hK_eq : 3 * (√(1 + 2 * C) * √2 * σ) ^ 2 = K := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt zero_le_two]
    dsimp only [K]; ring
  let Z : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
    TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) - sampleSecondMomentExp μ X
  have hsub : {ω | t < ‖Z ω‖} ⊆ ⋃ u ∈ N, {ω | t / 2 < |⟪u, (Z ω).toEuclideanLin u⟫_ℝ|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hZ_herm : (Z ω).IsHermitian :=
      (TauCeti.isHermitian_sampleSecondMoment _).sub (isHermitian_sampleSecondMomentExp μ X)
    have hnorm := hZ_herm.l2_opNorm_le_of_isCover_sphere (by norm_num [η])
      (div_nonneg ht.le zero_le_two) (hN_sub.trans sphere_subset_closedBall) hN_cov hnot
    rw [show (1 - 2 * (η : ℝ))⁻¹ * (t / 2) = t by norm_num [η]; ring] at hnorm
    linarith [Set.mem_ofPred_eq.mp hω]
  have hterm : ∀ u ∈ N, μ.real {ω | t / 2 < |⟪u, (Z ω).toEuclideanLin u⟫_ℝ|} ≤
      2 * Real.exp (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t)) := fun u hu ↦ by
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hN_sub hu)
    let c_u : Fin m → ℝ := fun k ↦ ∫ ω', ⟪u, X k ω'⟫_ℝ ^ 2 ∂μ
    let Y : Fin m → Ω → ℝ := fun k ω ↦ ⟪u, X k ω⟫_ℝ ^ 2 - c_u k
    have hquad_eq : ∀ ω, ⟪u, (Z ω).toEuclideanLin u⟫_ℝ = (m : ℝ)⁻¹ * ∑ k : Fin m, Y k ω :=
      fun ω ↦ by
        dsimp only [Z, Y, c_u]
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, sampleSecondMoment_inner_eq,
          sampleSecondMomentExp_inner_eq hInt u, ← mul_sub, ← Finset.sum_sub_distrib]
    have hY_mean : ∀ k : Fin m, μ[Y k] = 0 := fun k ↦ by
      change ∫ ω, (⟪u, X k ω⟫_ℝ ^ 2 - c_u k) ∂μ = 0
      rw [integral_sub (hsubg k u hu_norm).integrable_sq (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]
    have hY_indep : iIndepFun Y μ := hindep.comp (fun k v ↦ ⟪u, v⟫_ℝ ^ 2 - c_u k) fun _ ↦
      ((continuous_const.inner continuous_id).pow 2 |>.sub continuous_const).measurable
    have hset_sub : {ω | t / 2 < |⟪u, (Z ω).toEuclideanLin u⟫_ℝ|} ⊆
        {ω | (m : ℝ) * (t / 2) ≤ |∑ k : Fin m, Y k ω|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hquad_eq ω, abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div, lt_div_iff₀ hm_pos,
        mul_comm (t / 2)] at hω; exact hω.le
    refine (measureReal_mono hset_sub).trans
      ((hY_indep.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF (s := Finset.univ)
        hK_pos (fun k _ ↦ hK_eq ▸ (hsubg k u hu_norm).hasSubexponentialMGF_sq.center)
        (fun k _ ↦ hY_mean k) (mul_pos hm_pos (half_pos ht))).trans_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin]; congr 2; field_simp [hm_pos.ne']; ring
  calc μ.real {ω | t < ‖Z ω‖}
      ≤ μ.real (⋃ u ∈ N, {ω | t / 2 < |⟪u, (Z ω).toEuclideanLin u⟫_ℝ|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ N, μ.real {ω | t / 2 < |⟪u, (Z ω).toEuclideanLin u⟫_ℝ|} :=
        measureReal_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, (2 * Real.exp (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t))) :=
        Finset.sum_le_sum hterm
    _ = (N.card : ℝ) * (2 * Real.exp (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (9 : ℝ) ^ d * Real.exp (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t)) := by
        nlinarith [hN_card, Real.exp_pos (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t))]

/-- High-probability (`1 - δ`) confidence form of
`ProbabilityTheory.measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le`. -/
theorem one_sub_le_measureReal_l2_opNorm_sampleSecondMoment_sub_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {C σ δ : ℝ} (hδ : 0 < δ)
    (hindep : iIndepFun X μ) (hmeas : ∀ k, Measurable (X k))
    (hsubg : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω⟫_ℝ) C σ μ) :
    1 - δ ≤ μ.real {ω | ‖TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) -
        sampleSecondMomentExp μ X‖ ≤
      48 * (1 + 2 * C) * σ ^ 2 *
        (Real.sqrt ((d * Real.log 9 + Real.log (2 / δ)) / m) +
          (d * Real.log 9 + Real.log (2 / δ)) / m)} := by
  by_cases hδ1 : δ ≤ 1
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hC_pos : 0 < C := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_const
    have hσ_pos : 0 < σ := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_scale
    set K : ℝ := 6 * (1 + 2 * C) * σ ^ 2; set x : ℝ := d * Real.log 9 + Real.log (2 / δ)
    have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    have hlogδ : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
    have hx_pos : 0 < x := by
      have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have h9 : 0 ≤ (d : ℝ) * Real.log 9 := mul_nonneg hd1 hlog9.le
      dsimp only [x]; linarith
    set t : ℝ := 8 * K * (Real.sqrt (x / m) + x / m); have ht_pos : 0 < t := by positivity
    have ht_eq : t = 48 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt (x / m) + x / m) := by
      dsimp only [t, K]; ring
    have hexp_le : -((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t) ≤ -x := by
      rw [div_le_iff₀ (by positivity), neg_mul, neg_le_neg_iff]
      have hmt2 : (m : ℝ) * t ^ 2 =
          64 * K ^ 2 * x + 128 * K ^ 2 * x * Real.sqrt (x / m) + 64 * K ^ 2 * x ^ 2 / m := by
        dsimp only [t]; rw [mul_pow, add_sq, Real.sq_sqrt (by positivity)]
        field_simp [hm_pos.ne']; ring
      have hrhs : x * (16 * K ^ 2 + 8 * K * t) =
          16 * K ^ 2 * x + 64 * K ^ 2 * x * Real.sqrt (x / m) + 64 * K ^ 2 * x ^ 2 / m := by
        dsimp only [t]; ring
      rw [hmt2, hrhs]
      nlinarith [mul_nonneg (sq_nonneg K) (mul_nonneg hx_pos.le (Real.sqrt_nonneg (x / m))),
        mul_nonneg (sq_nonneg K) hx_pos.le]
    have hprob_le : 2 * (9 : ℝ) ^ d * Real.exp (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t)) ≤
        δ := by
      calc 2 * (9 : ℝ) ^ d * Real.exp (-((m : ℝ) * t ^ 2) / (16 * K ^ 2 + 8 * K * t))
          ≤ 2 * (9 : ℝ) ^ d * Real.exp (-x) := by gcongr
        _ = 2 * Real.exp (d * Real.log 9) * Real.exp (-x) := by
            rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
        _ = 2 * Real.exp (-(Real.log (2 / δ))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [x]; ring
        _ = δ := by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]; field_simp [hδ.ne']
    have hmeas_S : MeasurableSet {ω | ‖TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) -
        sampleSecondMomentExp μ X‖ ≤ t} :=
      measurableSet_le (continuous_norm.measurable.comp (measurable_sampleSecondMoment_sub hmeas _))
        measurable_const
    have hcompl : {ω | ‖TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) -
        sampleSecondMomentExp μ X‖ ≤ t}ᶜ =
        {ω | t < ‖TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) -
          sampleSecondMomentExp μ X‖} := by ext ω; simp
    have hcomp := probReal_compl_eq_one_sub (μ := μ) hmeas_S; rw [hcompl] at hcomp
    have htail := (measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le hd hm ht_pos hindep
      hsubg).trans hprob_le
    rw [← ht_eq]; linarith
  · push Not at hδ1
    linarith [measureReal_nonneg (μ := μ) (s := {ω | ‖TauCeti.sampleSecondMoment
      (fun k ↦ (X k ω).ofLp) - sampleSecondMomentExp μ X‖ ≤ 48 * (1 + 2 * C) * σ ^ 2 *
        (Real.sqrt ((d * Real.log 9 + Real.log (2 / δ)) / m) +
          (d * Real.log 9 + Real.log (2 / δ)) / m)})]

end SampleSecondMomentExp

end ProbabilityTheory

/-! ### 2. Centered Sample Covariance and Two-Cluster Decomposition -/

namespace Matrix

section CenteredSampleCov

open scoped Matrix.Norms.L2Operator

/-- Centered empirical sample covariance matrix `m⁻¹ • ∑ k, (x k - x̄)(x k - x̄)ᵀ` of a finite
sample `x : Fin m → EuclideanSpace ℝ (Fin d)`, factored onto
`ProbabilityTheory.empiricalCovMatrix`. -/
@[expose]
def centeredSampleCov {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ProbabilityTheory.empiricalCovMatrix x

/-- Definitional expansion of `Matrix.centeredSampleCov`. -/
theorem centeredSampleCov_def {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    centeredSampleCov x = (m : ℝ)⁻¹ • ∑ k : Fin m,
      vecMulVec (x k - (m : ℝ)⁻¹ • ∑ l : Fin m, x l).ofLp
        (x k - (m : ℝ)⁻¹ • ∑ l : Fin m, x l).ofLp := rfl

/-- Entrywise evaluation of `Matrix.centeredSampleCov`. -/
@[simp, grind =]
theorem centeredSampleCov_apply {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    centeredSampleCov x i j = (m : ℝ)⁻¹ * ∑ k : Fin m,
      (x k - (m : ℝ)⁻¹ • ∑ l : Fin m, x l).ofLp i *
        (x k - (m : ℝ)⁻¹ • ∑ l : Fin m, x l).ofLp j := by
  simp [centeredSampleCov_def, Matrix.sum_apply, vecMulVec_apply]

/-- Identification of `Matrix.centeredSampleCov` with `TauCeti.sampleSecondMoment` of the
centered sample vectors. -/
theorem centeredSampleCov_eq_sampleSecondMoment {m d : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    centeredSampleCov x =
      TauCeti.sampleSecondMoment (fun k ↦ (x k - (m : ℝ)⁻¹ • ∑ l : Fin m, x l).ofLp) := by
  ext i j; simp [TauCeti.finiteMean_eq_inv_smul_sum]

/-- `Matrix.centeredSampleCov x` is always Hermitian. -/
theorem isHermitian_centeredSampleCov {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    (centeredSampleCov x).IsHermitian :=
  ProbabilityTheory.isHermitian_empiricalCovMatrix x

/-- `Matrix.centeredSampleCov x` is always positive semidefinite. -/
theorem posSemidef_centeredSampleCov {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    (centeredSampleCov x).PosSemidef :=
  ProbabilityTheory.posSemidef_empiricalCovMatrix x

private lemma twoCluster_weights_props {m : ℕ} (G₁ : Finset (Fin m)) (hm₁ : 1 ≤ G₁.card)
    (hm₂ : 1 ≤ m - G₁.card) :
    let m₁ := G₁.card; let m₂ := m - m₁
    let c : Fin m → ℝ := fun k ↦ if k ∈ G₁ then (m₂ : ℝ) / m else -((m₁ : ℝ) / m)
    G₁ᶜ.card = m₂ ∧ (m₁ : ℝ) + m₂ = m ∧ (∑ k : Fin m, c k = 0) ∧
      (∑ k : Fin m, c k ^ 2 = (m₁ : ℝ) * m₂ / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard_c : G₁ᶜ.card = m - G₁.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hsum_nat : (G₁.card : ℝ) + ((m - G₁.card : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.add_sub_cancel' ((Finset.card_le_univ G₁).trans_eq (Fintype.card_fin m))
  refine ⟨hcard_c, hsum_nat, ?_, ?_⟩
  · rw [← Finset.sum_add_sum_compl G₁]
    have h1 : (∑ k ∈ G₁, if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else -((G₁.card : ℝ) / m)) =
        (G₁.card : ℝ) * (((m - G₁.card : ℕ) : ℝ) / m) := by
      have hcongr : (∑ k ∈ G₁, if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else
          -((G₁.card : ℝ) / m)) = ∑ _k ∈ G₁, ((m - G₁.card : ℕ) : ℝ) / m :=
        Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ k ∈ G₁ᶜ, if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else -((G₁.card : ℝ) / m)) =
        ((m - G₁.card : ℕ) : ℝ) * (-((G₁.card : ℝ) / m)) := by
      have hcongr : (∑ k ∈ G₁ᶜ, if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else
          -((G₁.card : ℝ) / m)) = ∑ _k ∈ G₁ᶜ, -((G₁.card : ℝ) / m) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_compl.mp hk]
      rw [hcongr, Finset.sum_const, hcard_c, nsmul_eq_mul]
    rw [h1, h2]; ring
  · rw [← Finset.sum_add_sum_compl G₁]
    have h1 : ∑ k ∈ G₁, (if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else
        -((G₁.card : ℝ) / m)) ^ 2 = (G₁.card : ℝ) * (((m - G₁.card : ℕ) : ℝ) / m) ^ 2 := by
      have hcongr : (∑ k ∈ G₁, (if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else
          -((G₁.card : ℝ) / m)) ^ 2) = ∑ _k ∈ G₁, (((m - G₁.card : ℕ) : ℝ) / m) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ k ∈ G₁ᶜ, (if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else
        -((G₁.card : ℝ) / m)) ^ 2 = ((m - G₁.card : ℕ) : ℝ) * ((G₁.card : ℝ) / m) ^ 2 := by
      have hcongr : (∑ k ∈ G₁ᶜ, (if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else
          -((G₁.card : ℝ) / m)) ^ 2) = ∑ _k ∈ G₁ᶜ, ((G₁.card : ℝ) / m) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_compl.mp hk]
      rw [hcongr, Finset.sum_const, hcard_c, nsmul_eq_mul]
    rw [h1, h2]
    have hnum : (G₁.card : ℝ) * ((m - G₁.card : ℕ) : ℝ) ^ 2 +
        ((m - G₁.card : ℕ) : ℝ) * (G₁.card : ℝ) ^ 2 =
        (G₁.card : ℝ) * ((m - G₁.card : ℕ) : ℝ) * m := by
      calc _ = (G₁.card : ℝ) * ((m - G₁.card : ℕ) : ℝ) *
            ((G₁.card : ℝ) + ((m - G₁.card : ℕ) : ℝ)) := by ring
        _ = (G₁.card : ℝ) * ((m - G₁.card : ℕ) : ℝ) * m := by rw [hsum_nat]
    rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div, hnum]
    field_simp [hm_pos.ne']

/-- Algebraic two-cluster decomposition of `Matrix.centeredSampleCov (fun k ↦ θ k + η k)`: when
`θ` takes value `μ₁` on `G₁` and `μ₂ ≠ μ₁` on `G₁ᶜ`, the centered sample covariance splits into
the rank-one population cluster spike `spikedCovariance 0 (ρ * Δ ^ 2) uStar.ofLp`, the empirical
noise second-moment minus `vecMulVec ηbar.ofLp ηbar.ofLp`, and a symmetric cross term bounded in
operator norm by `2 * Δ * ‖w‖` where `w = m⁻¹ • ∑ k, c k • η k` and `∑ k, c k ^ 2 = m₁ * m₂ / m`.
-/
theorem centeredSampleCov_twoCluster_decomp {m d : ℕ} (G₁ : Finset (Fin m))
    (hm₁ : 1 ≤ G₁.card) (hm₂ : 1 ≤ m - G₁.card)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ : μ₁ ≠ μ₂)
    {θ η : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂) :
    let m₁ := G₁.card; let m₂ := m - m₁; let ρ : ℝ := (m₁ : ℝ) * m₂ / (m : ℝ) ^ 2
    let Δ : ℝ := ‖μ₁ - μ₂‖; let uStar : EuclideanSpace ℝ (Fin d) := Δ⁻¹ • (μ₁ - μ₂)
    let c : Fin m → ℝ := fun k ↦ if k ∈ G₁ then (m₂ : ℝ) / m else -((m₁ : ℝ) / m)
    let ηbar : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • ∑ k : Fin m, η k
    let w : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k
    (∑ k : Fin m, c k ^ 2 = (m₁ : ℝ) * m₂ / m) ∧
      ∃ crossTerm : Matrix (Fin d) (Fin d) ℝ,
        centeredSampleCov (fun k ↦ θ k + η k) =
          spikedCovariance 0 (ρ * Δ ^ 2) uStar.ofLp +
            TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) -
            vecMulVec ηbar.ofLp ηbar.ofLp + crossTerm ∧
        ‖crossTerm‖ ≤ 2 * Δ * ‖w‖ := by
  dsimp only; obtain ⟨hcard_c, hsum_nat, hc_sum, hc_sq⟩ := twoCluster_weights_props G₁ hm₁ hm₂
  refine ⟨hc_sq, ?_⟩
  set m₁ := G₁.card; set m₂ := m - m₁; set ρ : ℝ := (m₁ : ℝ) * m₂ / (m : ℝ) ^ 2
  set Δ : ℝ := ‖μ₁ - μ₂‖; set uStar : EuclideanSpace ℝ (Fin d) := Δ⁻¹ • (μ₁ - μ₂)
  set c : Fin m → ℝ := fun k ↦ if k ∈ G₁ then (m₂ : ℝ) / m else -((m₁ : ℝ) / m)
  set ηbar : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • ∑ k : Fin m, η k
  set w : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : 0 < Δ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ)
  have huStar_norm : ‖uStar‖ = 1 := by
    dsimp only [uStar]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hΔ_pos.le,
      inv_mul_cancel₀ hΔ_pos.ne']
  have hθbar : (m : ℝ)⁻¹ • ∑ k : Fin m, θ k = ((m₁ : ℝ) / m) • μ₁ + ((m₂ : ℝ) / m) • μ₂ := by
    rw [← Finset.sum_add_sum_compl G₁, Finset.sum_congr rfl hθ₁,
      Finset.sum_congr rfl (fun k hk ↦ hθ₂ k (Finset.mem_compl.mp hk)),
      Finset.sum_const, Finset.sum_const, hcard_c, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ G₁.card μ₁, ← Nat.cast_smul_eq_nsmul ℝ m₂ μ₂,
      smul_smul, smul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul]
  have hθ_centered : ∀ k : Fin m, θ k - (m : ℝ)⁻¹ • ∑ l : Fin m, θ l =
      (c k * Δ) • uStar := fun k ↦ by
    have hΔu : Δ • uStar = μ₁ - μ₂ := by
      dsimp only [uStar]; rw [smul_smul, mul_inv_cancel₀ hΔ_pos.ne', one_smul]
    rw [← smul_smul, hΔu, hθbar]
    by_cases hk : k ∈ G₁
    · rw [hθ₁ k hk]; simp only [c, hk, ↓reduceIte]
      have h1 : (1 : ℝ) - (m₁ : ℝ) / m = (m₂ : ℝ) / m := by field_simp [hm_pos.ne']; linarith
      apply WithLp.ofLp_injective 2; ext i
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; linear_combination (μ₁.ofLp i) * h1
    · rw [hθ₂ k hk]; simp only [c, hk, ↓reduceIte]
      have h2 : (1 : ℝ) - (m₂ : ℝ) / m = (m₁ : ℝ) / m := by field_simp [hm_pos.ne']; linarith
      apply WithLp.ofLp_injective 2; ext i
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; linear_combination (μ₂.ofLp i) * h2
  let crossTerm : Matrix (Fin d) (Fin d) ℝ :=
    Δ • (vecMulVec uStar.ofLp w.ofLp + vecMulVec w.ofLp uStar.ofLp)
  refine ⟨crossTerm, ?_, ?_⟩
  · ext i j
    have hy_diff : ∀ k : Fin m,
        ((θ k + η k) - (m : ℝ)⁻¹ • ∑ l : Fin m, (θ l + η l)).ofLp =
          ((c k * Δ) • uStar).ofLp + (η k - ηbar).ofLp := fun k ↦ by
      rw [Finset.sum_add_distrib, smul_add, add_sub_add_comm, hθ_centered k]; rfl
    have hηi : ∑ k : Fin m, (η k).ofLp i = (m : ℝ) * ηbar.ofLp i := by
      simp [ηbar, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne']
    have hηj : ∑ k : Fin m, (η k).ofLp j = (m : ℝ) * ηbar.ofLp j := by
      simp [ηbar, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne']
    have hwi : w.ofLp i = (m : ℝ)⁻¹ * ∑ k : Fin m, c k * (η k).ofLp i := by
      simp [w, Finset.sum_apply]
    have hwj : w.ofLp j = (m : ℝ)⁻¹ * ∑ k : Fin m, c k * (η k).ofLp j := by
      simp [w, Finset.sum_apply]
    simp only [centeredSampleCov_apply, hy_diff, Pi.add_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, spikedCovariance_apply, Fintype.card_fin,
      TauCeti.sampleSecondMoment_apply, star_trivial, TauCeti.finiteMean_eq_inv_smul_sum,
      vecMulVec_apply, crossTerm, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply]
    have hsplit :
        ∑ k : Fin m, (c k * Δ * uStar.ofLp i + ((η k).ofLp i - ηbar.ofLp i)) *
            (c k * Δ * uStar.ofLp j + ((η k).ofLp j - ηbar.ofLp j)) =
          (∑ k : Fin m, c k ^ 2) * (Δ ^ 2 * uStar.ofLp i * uStar.ofLp j) +
          (∑ k : Fin m, (η k).ofLp i * (η k).ofLp j -
            ηbar.ofLp j * ∑ k : Fin m, (η k).ofLp i -
            ηbar.ofLp i * ∑ k : Fin m, (η k).ofLp j +
            (m : ℝ) * (ηbar.ofLp i * ηbar.ofLp j)) +
          Δ * uStar.ofLp i * (∑ k : Fin m, c k * (η k).ofLp j - ηbar.ofLp j * ∑ k : Fin m, c k) +
          Δ * uStar.ofLp j *
            (∑ k : Fin m, c k * (η k).ofLp i - ηbar.ofLp i * ∑ k : Fin m, c k) := by
      have hterm : ∀ k : Fin m,
          (c k * Δ * uStar.ofLp i + ((η k).ofLp i - ηbar.ofLp i)) *
            (c k * Δ * uStar.ofLp j + ((η k).ofLp j - ηbar.ofLp j)) =
          c k ^ 2 * (Δ ^ 2 * uStar.ofLp i * uStar.ofLp j) +
          ((η k).ofLp i * (η k).ofLp j - ηbar.ofLp j * (η k).ofLp i -
            ηbar.ofLp i * (η k).ofLp j + ηbar.ofLp i * ηbar.ofLp j) +
          ((Δ * uStar.ofLp i) * (c k * (η k).ofLp j) - (Δ * uStar.ofLp i * ηbar.ofLp j) * c k) +
          ((Δ * uStar.ofLp j) * (c k * (η k).ofLp i) - (Δ * uStar.ofLp j * ηbar.ofLp i) * c k) :=
        fun k ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsplit, hc_sq, hc_sum, hηi, hηj, hwi, hwj]
    by_cases hij : i = j <;> simp [hij, ρ] <;> field_simp [hm_pos.ne'] <;> ring
  · dsimp only [crossTerm]
    rw [RCLike.real_smul_eq_coe_smul (K := ℝ), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg hΔ_pos.le]
    calc Δ * ‖vecMulVec uStar.ofLp w.ofLp + vecMulVec w.ofLp uStar.ofLp‖
        ≤ Δ * (‖vecMulVec uStar.ofLp w.ofLp‖ + ‖vecMulVec w.ofLp uStar.ofLp‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hΔ_pos.le
      _ = 2 * Δ * ‖w‖ := by simp [huStar_norm]; ring

end CenteredSampleCov

end Matrix

/-! ### 3. Two-Cluster Top Eigenvector Recovery and Non-Vacuity Witness -/

namespace ProbabilityTheory

section TwoClusterRecovery

open scoped Matrix.Norms.L2Operator

private lemma log_nine_lt_three : Real.log 9 < 3 := by
  have h1 : (21 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (9 : ℝ) < Real.exp 3 := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_natCast_mul] at hp; norm_num at hp ⊢; linarith
  exact (Real.log_lt_log (by norm_num) h3).trans_eq (Real.log_exp 3)

private lemma log_three_lt_two : Real.log 3 < 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (3 : ℝ) < Real.exp 2 := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_natCast_mul] at hp; norm_num at hp ⊢; linarith
  exact (Real.log_lt_log (by norm_num) h2).trans_eq (Real.log_exp 2)

private lemma five_pow_exp_neg_five_le {d : ℕ} {δ L : ℝ} (hδ : 0 < δ)
    (hL : d * Real.log 5 + Real.log (3 / δ) ≤ 5 * L) :
    5 ^ d * Real.exp (-(5 * L)) ≤ δ / 3 := by
  calc 5 ^ d * Real.exp (-(5 * L))
      ≤ 5 ^ d * Real.exp (-(d * Real.log 5 + Real.log (3 / δ))) := by gcongr
    _ = Real.exp (d * Real.log 5) * Real.exp (-(d * Real.log 5 + Real.log (3 / δ))) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    _ = Real.exp (-(Real.log (3 / δ))) := by rw [← Real.exp_add]; congr 1; ring
    _ = δ / 3 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ)]; field_simp [hδ.ne']

private lemma isSubgaussianVec_weighted_sum_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m d : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {η : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {C σ : ℝ}
    (hindep : iIndepFun η μ) (hmeas : ∀ k, Measurable (η k))
    (hsubg : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, η k ω⟫_ℝ) C σ μ)
    (c : Fin m → ℝ) {sSq : ℝ} (hsSq : 0 < sSq)
    (hcsum : ∑ k : Fin m, c k ^ 2 = sSq) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k ω‖} ≤
      5 ^ d * Real.exp (-t ^ 2 / (8 * ((m : ℝ)⁻¹ ^ 2 * sSq * (36 * (1 + 2 * C) * σ ^ 2)))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC_pos : 0 < C := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_const
  have hσ_pos : 0 < σ := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_scale
  let v_sg : ℝ≥0 := ⟨36 * (1 + 2 * C) * σ ^ 2, by positivity⟩
  have hv_eq : (⟨18 * (1 + 2 * C) * (2 * σ ^ 2), by positivity⟩ : ℝ≥0) = v_sg := by
    ext; dsimp only [v_sg]; ring
  have hη_subg : ∀ k : Fin m, IsSubgaussianVec (η k) v_sg μ := fun k ↦
    hv_eq ▸ isSubgaussianVec_of_directional_tail (hmeas k).aestronglyMeasurable hC_pos hσ_pos
      fun a ha ↦ ⟨(hsubg k a ha).integral_eq_zero, fun r hr ↦ (hsubg k a ha).measureReal_gt_le hr⟩
  have hZ_indep : iIndepFun (fun k ω ↦ ((m : ℝ)⁻¹ * c k) • η k ω) μ :=
    hindep.comp (fun k v ↦ ((m : ℝ)⁻¹ * c k) • v)
      fun k ↦ (measurable_id.const_smul ((m : ℝ)⁻¹ * c k))
  have hsum_subg := IsSubgaussianVec.sum_of_iIndepFun hZ_indep
    (c := fun k ↦ ‖(m : ℝ)⁻¹ * c k‖₊ ^ 2 * v_sg) (s := Finset.univ)
    fun k _ ↦ (hη_subg k).const_smul ((m : ℝ)⁻¹ * c k)
  have hsum_eq : (fun ω ↦ ∑ k : Fin m, ((m : ℝ)⁻¹ * c k) • η k ω) =
      fun ω ↦ (m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k ω := by
    ext ω; simp only [Finset.smul_sum, smul_smul]
  let c_tot : ℝ≥0 := ⟨(m : ℝ)⁻¹ ^ 2 * sSq * (36 * (1 + 2 * C) * σ ^ 2), by positivity⟩
  have hc_tot : ∑ k : Fin m, ‖(m : ℝ)⁻¹ * c k‖₊ ^ 2 * v_sg = c_tot := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_mul, mul_pow, ← Finset.mul_sum, hcsum]
    rfl
  rw [hc_tot] at hsum_subg
  have htail := hsum_subg.measure_norm_ge_le_five_pow_mul_exp
    (by change (0 : ℝ) < (m : ℝ)⁻¹ ^ 2 * sSq * (36 * (1 + 2 * C) * σ ^ 2); positivity) ht
  change μ.real {ω | t ≤ ‖∑ i, ((m : ℝ)⁻¹ * c i) • η i ω‖} ≤
    5 ^ d * Real.exp (-t ^ 2 / (8 * (c_tot : ℝ))) at htail
  have hset : {ω | t ≤ ‖∑ i, ((m : ℝ)⁻¹ * c i) • η i ω‖} =
      {ω | t ≤ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.smul_sum, smul_smul]
  rwa [hset] at htail

private lemma twoCluster_bounds_helper {m : ℕ} (hm : 1 ≤ m) {c_bal m₁ m₂ ρ C σ L Δ : ℝ}
    (hc_bal : 0 < c_bal) (hbal : c_bal * m ≤ min m₁ m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hρ : ρ = m₁ * m₂ / (m : ℝ) ^ 2)
    (hρ_ge_min : min m₁ m₂ / (2 * m) ≤ ρ)
    (hC : 0 < C) (hσ : 0 < σ) (hL : 0 < L) (hΔ : 0 < Δ)
    (hsep : (384 * C / c_bal + 27000000 * (1 + 2 * C)) * σ ^ 2 *
      (L / min m₁ m₂ + Real.sqrt (m * L) / min m₁ m₂ + 1) ≤ Δ ^ 2)
    {e₁ e₂ e₃ e₄ : ℝ} (he₁ : e₁ ≤ 4 * C * σ ^ 2)
    (he₂ : e₂ ≤ 48 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt (5 * L / m) + 5 * L / m))
    (he₃_le : e₃ ≤ 8 * ((m : ℝ)⁻¹ * (36 * (1 + 2 * C) * σ ^ 2)) * (5 * L))
    (he₄ : 0 ≤ e₄) (he₄_le : e₄ ≤ 8 * ((m : ℝ)⁻¹ * (ρ * (36 * (1 + 2 * C) * σ ^ 2))) * (5 * L)) :
    e₂ + e₁ + e₃ + 2 * Δ * Real.sqrt e₄ ≤ ρ * Δ ^ 2 / 12 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set m_min := min m₁ m₂
  have hm_min_pos : 0 < m_min := lt_min hm₁ hm₂
  have hρ_pos : 0 < ρ := by rw [hρ]; positivity
  have hρ_ge_bal : c_bal / 2 ≤ ρ :=
    (show c_bal / 2 = c_bal * m / (2 * m) by field_simp [hm_pos.ne']).trans_le
      ((div_le_div_of_nonneg_right hbal (by positivity)).trans hρ_ge_min)
  set R : ℝ := L / m_min + Real.sqrt ((m : ℝ) * L) / m_min + 1
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]; linarith [show 0 ≤ L / m_min + Real.sqrt (m * L) / m_min by positivity]
  have hLR : L / m_min ≤ R := by
    dsimp only [R]; linarith [show 0 ≤ Real.sqrt (m * L) / m_min + 1 by positivity]
  have ht1 : e₁ ≤ ρ * Δ ^ 2 / 48 := by
    have ha : 384 * C / c_bal * σ ^ 2 ≤ (384 * C / c_bal + 27000000 * (1 + 2 * C)) * σ ^ 2 := by
      nlinarith [sq_nonneg σ]
    have h1 : 384 * C / c_bal * σ ^ 2 ≤ Δ ^ 2 :=
      ha.trans ((le_mul_of_one_le_right (by positivity) hR_ge1).trans hsep)
    have h2 : 4 * C * σ ^ 2 ≤ (c_bal / 2) * Δ ^ 2 / 48 := by
      rw [show 4 * C * σ ^ 2 = (c_bal / 96) * (384 * C / c_bal * σ ^ 2) by
        field_simp [hc_bal.ne']; ring]
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_bal / 96)]
    exact he₁.trans (h2.trans (by gcongr))
  have ht2 : e₂ ≤ ρ * Δ ^ 2 / 48 := by
    have h5 : Real.sqrt 5 ≤ 5 := by rw [Real.sqrt_le_iff]; norm_num
    have hsub_nn : 0 ≤ 5 * (Real.sqrt (L / m) + L / m) -
        (Real.sqrt 5 * Real.sqrt (L / m) + 5 * (L / m)) := by
      have := Real.sqrt_nonneg (L / m); nlinarith
    have he2' : e₂ ≤ 240 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt (L / m) + L / m) := by
      refine he₂.trans ?_
      rw [show 5 * L / m = 5 * (L / m) by ring, Real.sqrt_mul (by norm_num)]
      have hmul_nn : 0 ≤ 48 * (1 + 2 * C) * σ ^ 2 := by positivity
      calc 48 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt 5 * Real.sqrt (L / m) + 5 * (L / m))
          ≤ 48 * (1 + 2 * C) * σ ^ 2 * (5 * (Real.sqrt (L / m) + L / m)) :=
            mul_le_mul_of_nonneg_left (by linarith) hmul_nn
        _ = 240 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt (L / m) + L / m) := by ring
    have hsq : m * Real.sqrt (L / m) = Real.sqrt (m * L) := by
      have hm_rt : Real.sqrt ((m : ℝ) ^ 2) = m := Real.sqrt_sq hm_pos.le
      calc (m : ℝ) * Real.sqrt (L / m)
          = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (L / m) := by rw [hm_rt]
        _ = Real.sqrt ((m : ℝ) ^ 2 * (L / m)) := (Real.sqrt_mul (sq_nonneg (m : ℝ)) (L / m)).symm
        _ = Real.sqrt (m * L) := by congr 1; field_simp [hm_pos.ne']
    have hsub_le : (2 * m / m_min) * (Real.sqrt (L / m) + L / m) ≤ 2 * R := by
      rw [show (2 * m / m_min) * (Real.sqrt (L / m) + L / m) =
          2 * (L / m_min + Real.sqrt (m * L) / m_min) by
        rw [mul_add, div_mul_eq_mul_div, mul_assoc 2, hsq]
        field_simp [hm_min_pos.ne', hm_pos.ne']; ring]
      dsimp only [R]; linarith
    have hC1 : 23040 * (1 + 2 * C) ≤ 384 * C / c_bal + 27000000 * (1 + 2 * C) := by
      have hc0 : 0 ≤ 384 * C / c_bal := by positivity
      linarith [show 0 ≤ 1 + 2 * C by positivity]
    have h1 : 23040 * (1 + 2 * C) * σ ^ 2 * R ≤ Δ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (sq_nonneg σ))
        (by positivity)).trans hsep
    have h2 : (2 * m / m_min) * (48 * e₂) ≤ Δ ^ 2 := by
      calc (2 * m / m_min) * (48 * e₂)
          ≤ (2 * m / m_min) * (48 * (240 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt (L / m) + L / m))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2' (by norm_num)) (by positivity)
        _ = 11520 * (1 + 2 * C) * σ ^ 2 * ((2 * m / m_min) * (Real.sqrt (L / m) + L / m)) := by ring
        _ ≤ 11520 * (1 + 2 * C) * σ ^ 2 * (2 * R) :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 23040 * (1 + 2 * C) * σ ^ 2 * R := by ring
        _ ≤ Δ ^ 2 := h1
    have h2' : 48 * e₂ ≤ (m_min / (2 * m)) * Δ ^ 2 :=
      ((le_div_iff₀' (by positivity : 0 < 2 * m / m_min)).mpr h2).trans_eq
        (by rw [div_eq_mul_inv, inv_div, mul_comm (Δ ^ 2)])
    linarith [h2'.trans (mul_le_mul_of_nonneg_right hρ_ge_min (sq_nonneg Δ))]
  have ht3 : e₃ ≤ ρ * Δ ^ 2 / 48 := by
    have hC2 : 138240 * (1 + 2 * C) ≤ 384 * C / c_bal + 27000000 * (1 + 2 * C) := by
      have hc0 : 0 ≤ 384 * C / c_bal := by positivity
      linarith [show 0 ≤ 1 + 2 * C by positivity]
    have h1 : 138240 * (1 + 2 * C) * σ ^ 2 * (L / m_min) ≤ Δ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (sq_nonneg σ))
        (by positivity)).trans ((mul_le_mul_of_nonneg_left hLR (by positivity)).trans hsep)
    have h2 : (2 * m / m_min) * (48 * e₃) ≤ Δ ^ 2 := by
      calc (2 * m / m_min) * (48 * e₃)
          ≤ (2 * m / m_min) * (48 * (8 * ((m : ℝ)⁻¹ * (36 * (1 + 2 * C) * σ ^ 2)) * (5 * L))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₃_le (by norm_num))
              (by positivity)
        _ = 138240 * (1 + 2 * C) * σ ^ 2 * (L / m_min) := by
            field_simp [hm_pos.ne', hm_min_pos.ne']; ring
        _ ≤ Δ ^ 2 := h1
    have h2' : 48 * e₃ ≤ (m_min / (2 * m)) * Δ ^ 2 :=
      ((le_div_iff₀' (by positivity : 0 < 2 * m / m_min)).mpr h2).trans_eq
        (by rw [div_eq_mul_inv, inv_div, mul_comm (Δ ^ 2)])
    linarith [h2'.trans (mul_le_mul_of_nonneg_right hρ_ge_min (sq_nonneg Δ))]
  have ht4 : 2 * Δ * Real.sqrt e₄ ≤ ρ * Δ ^ 2 / 48 := by
    have hC3 : 26542080 * (1 + 2 * C) ≤ 384 * C / c_bal + 27000000 * (1 + 2 * C) := by
      have hc0 : 0 ≤ 384 * C / c_bal := by positivity
      linarith [show 0 ≤ 1 + 2 * C by positivity]
    have h1 : 26542080 * (1 + 2 * C) * σ ^ 2 * (L / m_min) ≤ Δ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (sq_nonneg σ))
        (by positivity)).trans ((mul_le_mul_of_nonneg_left hLR (by positivity)).trans hsep)
    have hdiv_le : (m : ℝ)⁻¹ * (L / ρ) ≤ 2 * (L / m_min) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hL.le (by positivity) hρ_ge_min)
        (by positivity)).trans_eq (by field_simp [hm_pos.ne', hm_min_pos.ne'])
    have hK_nn : 0 ≤ 13271040 * (1 + 2 * C) * σ ^ 2 := by positivity
    have hsq : (2 * Δ * Real.sqrt e₄) ^ 2 ≤ (ρ * Δ ^ 2 / 48) ^ 2 := by
      have he4' : (2 * Δ * Real.sqrt e₄) ^ 2 = 4 * Δ ^ 2 * e₄ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt he₄]; ring
      rw [he4']
      calc 4 * Δ ^ 2 * e₄
          ≤ 4 * Δ ^ 2 * (8 * ((m : ℝ)⁻¹ * (ρ * (36 * (1 + 2 * C) * σ ^ 2))) * (5 * L)) :=
            mul_le_mul_of_nonneg_left he₄_le (by positivity)
        _ = (ρ ^ 2 * Δ ^ 2 / 48 ^ 2) *
              (13271040 * (1 + 2 * C) * σ ^ 2 * ((m : ℝ)⁻¹ * (L / ρ))) := by
            field_simp [hm_pos.ne', hρ_pos.ne']; ring
        _ ≤ (ρ ^ 2 * Δ ^ 2 / 48 ^ 2) * (26542080 * (1 + 2 * C) * σ ^ 2 * (L / m_min)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc 13271040 * (1 + 2 * C) * σ ^ 2 * ((m : ℝ)⁻¹ * (L / ρ))
                ≤ 13271040 * (1 + 2 * C) * σ ^ 2 * (2 * (L / m_min)) :=
                  mul_le_mul_of_nonneg_left hdiv_le hK_nn
              _ = 26542080 * (1 + 2 * C) * σ ^ 2 * (L / m_min) := by ring
        _ ≤ (ρ ^ 2 * Δ ^ 2 / 48 ^ 2) * Δ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (ρ * Δ ^ 2 / 48) ^ 2 := by ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  linarith

private lemma twoCluster_recovery_on_good_event {m d : ℕ} (hd : 1 ≤ d)
    (G₁ : Finset (Fin m)) (hm₁ : 1 ≤ G₁.card) (hm₂ : 1 ≤ m - G₁.card)
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ))
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ_ne : μ₁ ≠ μ₂)
    {θ η : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {C σ δ : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : ‖E‖ ≤ 4 * C * σ ^ 2)
    (hsep : (384 * C / c_bal + 27000000 * (1 + 2 * C)) * σ ^ 2 *
        ((d + Real.log (2 / δ)) / min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) +
          Real.sqrt ((m : ℝ) * (d + Real.log (2 / δ))) /
            min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) + 1) ≤ ‖μ₁ - μ₂‖ ^ 2)
    (hS : ‖TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) - E‖ ≤
      48 * (1 + 2 * C) * σ ^ 2 *
        (Real.sqrt ((5 * (d + Real.log (2 / δ))) / m) + (5 * (d + Real.log (2 / δ))) / m))
    (hηbar : ‖(m : ℝ)⁻¹ • ∑ k : Fin m, η k‖ ≤
      Real.sqrt (8 * ((m : ℝ)⁻¹ * (36 * (1 + 2 * C) * σ ^ 2)) * (5 * (d + Real.log (2 / δ)))))
    (hw : ‖(m : ℝ)⁻¹ • ∑ k : Fin m,
        (if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else -((G₁.card : ℝ) / m)) • η k‖ ≤
      Real.sqrt (8 * ((m : ℝ)⁻¹ * ((G₁.card : ℝ) * (m - G₁.card : ℕ) / m ^ 2 *
        (36 * (1 + 2 * C) * σ ^ 2))) * (5 * (d + Real.log (2 / δ))))) :
    min ‖Matrix.topUnitEigenvector d hd (Matrix.centeredSampleCov (fun k ↦ θ k + η k)) -
        ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)‖
      ‖-Matrix.topUnitEigenvector d hd (Matrix.centeredSampleCov (fun k ↦ θ k + η k)) -
        ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)‖ ≤ 1 / 4 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hm : 1 ≤ m := by omega
  have hm_sum : (G₁.card : ℝ) + ((m - G₁.card : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.add_sub_cancel' ((Finset.card_le_univ G₁).trans_eq (Fintype.card_fin m))
  set m₁ : ℝ := (G₁.card : ℝ); set m₂ : ℝ := ((m - G₁.card : ℕ) : ℝ)
  have hm₁_pos : 0 < m₁ := Nat.cast_pos.mpr hm₁
  have hm₂_pos : 0 < m₂ := Nat.cast_pos.mpr hm₂
  set ρ : ℝ := m₁ * m₂ / (m : ℝ) ^ 2; have hρ_pos : 0 < ρ := by positivity
  have hρ_ge_min : min m₁ m₂ / (2 * m) ≤ ρ := by
    have hmax : (m : ℝ) / 2 ≤ max m₁ m₂ := by
      linarith [add_le_add (le_max_left m₁ m₂) (le_max_right m₁ m₂), hm_sum]
    have hm12 : min m₁ m₂ * ((m : ℝ) / 2) ≤ m₁ * m₂ := by
      rw [← min_mul_max m₁ m₂]; exact mul_le_mul_of_nonneg_left hmax (lt_min hm₁_pos hm₂_pos).le
    dsimp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set L : ℝ := d + Real.log (2 / δ)
  have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hL_pos : 0 < L := by have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; dsimp only [L]; linarith
  set Δ : ℝ := ‖μ₁ - μ₂‖; have hΔ_pos : 0 < Δ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ_ne)
  set uStar : EuclideanSpace ℝ (Fin d) := Δ⁻¹ • (μ₁ - μ₂)
  have huStar_norm : ‖uStar‖ = 1 := by
    dsimp only [uStar]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hΔ_pos.le,
      inv_mul_cancel₀ hΔ_pos.ne']
  have huStar_sum : ∑ i : Fin d, ‖uStar.ofLp i‖ ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs, huStar_norm] using (EuclideanSpace.norm_sq_eq uStar).symm
  obtain ⟨-, crossTerm, hdecomp, hcross_norm⟩ :=
    Matrix.centeredSampleCov_twoCluster_decomp G₁ hm₁ hm₂ hμ_ne hθ₁ hθ₂
  set M₀ := Matrix.spikedCovariance 0 (ρ * Δ ^ 2) uStar.ofLp
  set MHat := Matrix.centeredSampleCov (fun k ↦ θ k + η k)
  set ηbar : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • ∑ k : Fin m, η k
  let W : ℝ := ‖(m : ℝ)⁻¹ • ∑ k : Fin m, (if k ∈ G₁ then m₂ / m else -(m₁ / m)) • η k‖
  have hnorm_tot : ‖MHat - M₀‖ ≤
      ‖TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) - E‖ + ‖E‖ + ‖ηbar‖ ^ 2 + 2 * Δ * W := by
    have heq : MHat - M₀ = (TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) - E) + E -
        Matrix.vecMulVec ηbar.ofLp ηbar.ofLp + crossTerm := by
      change Matrix.centeredSampleCov (fun k ↦ θ k + η k) -
        Matrix.spikedCovariance 0 (ρ * Δ ^ 2) uStar.ofLp = _
      have hd' : Matrix.centeredSampleCov (fun k ↦ θ k + η k) =
          Matrix.spikedCovariance 0 (ρ * Δ ^ 2) uStar.ofLp +
            TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) -
            Matrix.vecMulVec ηbar.ofLp ηbar.ofLp + crossTerm := hdecomp
      rw [hd']; abel
    rw [heq]
    have h1 := norm_add_le ((TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) - E) + E -
      Matrix.vecMulVec ηbar.ofLp ηbar.ofLp) crossTerm
    have h2 := norm_sub_le ((TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) - E) + E)
      (Matrix.vecMulVec ηbar.ofLp ηbar.ofLp)
    have h3 := norm_add_le (TauCeti.sampleSecondMoment (fun k ↦ (η k).ofLp) - E) E
    have h4 : ‖Matrix.vecMulVec ηbar.ofLp ηbar.ofLp‖ ≤ ‖ηbar‖ ^ 2 := by
      simp [sq]
    linarith [hcross_norm]
  have hηbar_sq : ‖ηbar‖ ^ 2 ≤ 8 * ((m : ℝ)⁻¹ * (36 * (1 + 2 * C) * σ ^ 2)) * (5 * L) :=
    (pow_le_pow_left₀ (norm_nonneg ηbar) hηbar 2).trans_eq (Real.sq_sqrt (by positivity))
  have hw_sq : W ^ 2 ≤ 8 * ((m : ℝ)⁻¹ * (ρ * (36 * (1 + 2 * C) * σ ^ 2))) * (5 * L) :=
    (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans_eq (Real.sq_sqrt (by positivity))
  have hW_rt : Real.sqrt (W ^ 2) = W := Real.sqrt_sq (norm_nonneg _)
  have hbound := twoCluster_bounds_helper hm hc_bal hbal hm₁_pos hm₂_pos rfl hρ_ge_min hC hσ
    hL_pos hΔ_pos hsep hE hS hηbar_sq (sq_nonneg W) hw_sq
  rw [hW_rt] at hbound
  have hnorm_le : ‖MHat - M₀‖ ≤ ρ * Δ ^ 2 / 12 := hnorm_tot.trans hbound
  have huHat_sum : ∑ i : Fin d, ‖(Matrix.topUnitEigenvector d hd MHat).ofLp i‖ ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs, Matrix.norm_topUnitEigenvector] using
      (EuclideanSpace.norm_sq_eq (Matrix.topUnitEigenvector d hd MHat)).symm
  have hdk := Matrix.min_norm_sub_le_of_top_eigenvector 0 (mul_pos hρ_pos (sq_pos_of_pos hΔ_pos))
    huStar_sum (Matrix.isHermitian_centeredSampleCov _) huHat_sum
    ((Matrix.isHermitian_centeredSampleCov _).mulVec_topUnitEigenvector hd)
  change min ‖Matrix.topUnitEigenvector d hd MHat - uStar‖
      ‖-Matrix.topUnitEigenvector d hd MHat - uStar‖ ≤
      2 * Real.sqrt 2 * ‖MHat - M₀‖ / (ρ * Δ ^ 2) at hdk
  have h2rt : 2 * Real.sqrt 2 ≤ 3 := (sq_le_sq₀ (by positivity) (by norm_num)).mp
    (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)
  calc min ‖Matrix.topUnitEigenvector d hd MHat - uStar‖
        ‖-Matrix.topUnitEigenvector d hd MHat - uStar‖
      ≤ 2 * Real.sqrt 2 * ‖MHat - M₀‖ / (ρ * Δ ^ 2) := hdk
    _ ≤ 3 * (ρ * Δ ^ 2 / 12) / (ρ * Δ ^ 2) := by gcongr
    _ = 1 / 4 := by field_simp [hρ_pos.ne', hΔ_pos.ne']; ring

/-- High-probability top unit eigenvector recovery for centered two-cluster sample covariance:
when `θ` takes distinct values `μ₁` on `G₁` and `μ₂` on `G₁ᶜ` with balance ratio
`c_bal * m ≤ min m₁ m₂`, `η` has independent directional centered sub-Gaussian tails `(C, σ)`,
and `‖μ₁ - μ₂‖² ≥ C_sep * σ² * ((d + log(2/δ)) / m_min + √(m * (d + log(2/δ))) / m_min + 1)`
with `C_sep = 384 * C / c_bal + 27000000 * (1 + 2 * C)`, then with probability at least `1 - δ`
the canonical measurable top unit eigenvector `uHat` of `centeredSampleCov (θ + η)` satisfies
`min ‖uHat - uStar‖ ‖-uHat - uStar‖ ≤ 1 / 4`. -/
theorem twoCluster_centeredSampleCov_topUnitEigenvector_recovery {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m d : ℕ} (hd : 1 ≤ d)
    (G₁ : Finset (Fin m)) (hm₁ : 1 ≤ G₁.card) (hm₂ : 1 ≤ m - G₁.card)
    {c_bal : ℝ} (hc_bal : 0 < c_bal)
    (hbal : c_bal * (m : ℝ) ≤ min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ))
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} (hμ_ne : μ₁ ≠ μ₂)
    {θ : Fin m → EuclideanSpace ℝ (Fin d)}
    (hθ₁ : ∀ k ∈ G₁, θ k = μ₁) (hθ₂ : ∀ k ∉ G₁, θ k = μ₂)
    {η : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hindep : iIndepFun η μ) (hmeas : ∀ k, Measurable (η k))
    {C σ : ℝ} (hsubg : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, η k ω⟫_ℝ) C σ μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : (384 * C / c_bal + 27000000 * (1 + 2 * C)) * σ ^ 2 *
      ((d + Real.log (2 / δ)) / min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) +
        Real.sqrt ((m : ℝ) * (d + Real.log (2 / δ))) /
          min (G₁.card : ℝ) ((m - G₁.card : ℕ) : ℝ) + 1) ≤ ‖μ₁ - μ₂‖ ^ 2) :
    1 - δ ≤ μ.real {ω |
      let uHat := Matrix.topUnitEigenvector d hd
        (Matrix.centeredSampleCov (fun k ↦ θ k + η k ω))
      let uStar := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
      min ‖uHat - uStar‖ ‖-uHat - uStar‖ ≤ 1 / 4} := by
  by_cases hδ1 : δ ≤ 1
  · have hm : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hC_pos : 0 < C := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_const
    have hσ_pos : 0 < σ := (hsubg ⟨0, hm⟩ (EuclideanSpace.single ⟨0, hd⟩ 1) (by simp)).pos_scale
    set L : ℝ := d + Real.log (2 / δ)
    have hlog2 : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
    have hL_pos : 0 < L := by have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; dsimp only [L]; linarith
    set E := sampleSecondMomentExp μ η
    set t₁ : ℝ := 48 * (1 + 2 * C) * σ ^ 2 * (Real.sqrt (5 * L / m) + 5 * L / m)
    set t₃ : ℝ := Real.sqrt (8 * ((m : ℝ)⁻¹ * (36 * (1 + 2 * C) * σ ^ 2)) * (5 * L))
    set c : Fin m → ℝ := fun k ↦
      if k ∈ G₁ then ((m - G₁.card : ℕ) : ℝ) / m else -((G₁.card : ℝ) / m)
    set sSq : ℝ := (G₁.card : ℝ) * (m - G₁.card : ℕ) / m
    have hsSq_pos : 0 < sSq := by
      have h1 : (0 : ℝ) < G₁.card := Nat.cast_pos.mpr hm₁
      have h2 : (0 : ℝ) < (m - G₁.card : ℕ) := Nat.cast_pos.mpr hm₂
      dsimp only [sSq]; positivity
    set t₄ : ℝ := Real.sqrt (8 * ((m : ℝ)⁻¹ ^ 2 * sSq * (36 * (1 + 2 * C) * σ ^ 2)) * (5 * L))
    let B₁ : Set Ω := {ω | t₁ < ‖TauCeti.sampleSecondMoment (fun k ↦ (η k ω).ofLp) - E‖}
    let B₂ : Set Ω := {ω | t₃ ≤ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, η k ω‖}
    let B₃ : Set Ω := {ω | t₄ ≤ ‖(m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k ω‖}
    have hB₁_le : μ.real B₁ ≤ δ / 3 := by
      have hx_le : d * Real.log 9 + Real.log (2 / (δ / 3)) ≤ 5 * L := by
        have h1 : (d : ℝ) * Real.log 9 ≤ 3 * d := by nlinarith [log_nine_lt_three]
        have h2 : Real.log (2 / (δ / 3)) = Real.log 3 + Real.log (2 / δ) := by
          rw [show (2 / (δ / 3) : ℝ) = 3 * (2 / δ) by ring,
            Real.log_mul (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        dsimp only [L]; linarith [log_three_lt_two]
      have hsub1 : B₁ ⊆ {ω | 48 * (1 + 2 * C) * σ ^ 2 *
          (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
            (d * Real.log 9 + Real.log (2 / (δ / 3))) / m) <
          ‖TauCeti.sampleSecondMoment (fun k ↦ (η k ω).ofLp) - E‖} := fun ω hω ↦ by
        refine lt_of_le_of_lt ?_ (Set.mem_ofPred_eq.mp hω); dsimp only [t₁]
        exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right hx_le hm_pos.le))
          (div_le_div_of_nonneg_right hx_le hm_pos.le)) (by positivity)
      have hconf := one_sub_le_measureReal_l2_opNorm_sampleSecondMoment_sub_exp hd hm
        (div_pos hδ (by norm_num : (0 : ℝ) < 3)) hindep hmeas hsubg
      have hmeas_G : MeasurableSet {ω | ‖TauCeti.sampleSecondMoment (fun k ↦ (η k ω).ofLp) - E‖ ≤
          48 * (1 + 2 * C) * σ ^ 2 *
            (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
              (d * Real.log 9 + Real.log (2 / (δ / 3))) / m)} :=
        measurableSet_le
          (continuous_norm.measurable.comp (measurable_sampleSecondMoment_sub hmeas E))
          measurable_const
      have hcomp := probReal_compl_eq_one_sub (μ := μ) hmeas_G
      have hceq : {ω | ‖TauCeti.sampleSecondMoment (fun k ↦ (η k ω).ofLp) - E‖ ≤
          48 * (1 + 2 * C) * σ ^ 2 *
            (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
              (d * Real.log 9 + Real.log (2 / (δ / 3))) / m)}ᶜ =
          {ω | 48 * (1 + 2 * C) * σ ^ 2 *
            (Real.sqrt ((d * Real.log 9 + Real.log (2 / (δ / 3))) / m) +
              (d * Real.log 9 + Real.log (2 / (δ / 3))) / m) <
            ‖TauCeti.sampleSecondMoment (fun k ↦ (η k ω).ofLp) - E‖} := by ext ω; simp
      rw [hceq] at hcomp; exact (measureReal_mono hsub1 (measure_ne_top μ _)).trans (by linarith)
    have hlog5_le : d * Real.log 5 + Real.log (3 / δ) ≤ 5 * L := by
      have h1 : (d : ℝ) * Real.log 5 ≤ 3 * d := by
        nlinarith [(Real.log_lt_log (by norm_num) (by norm_num : (5 : ℝ) < 9)).trans
          log_nine_lt_three]
      have h2 : Real.log (3 / δ) = Real.log (3 / 2) + Real.log (2 / δ) := by
        rw [show (3 / δ : ℝ) = (3 / 2) * (2 / δ) by ring,
          Real.log_mul (by norm_num) (by positivity)]
      have h3 : Real.log (3 / 2 : ℝ) ≤ 2 :=
        (Real.log_le_log (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 3)).trans log_three_lt_two.le
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp only [L]; linarith
    have hB₂_le : μ.real B₂ ≤ δ / 3 := by
      have htail := isSubgaussianVec_weighted_sum_tail hd hm hindep hmeas hsubg (fun _ ↦ 1) hm_pos
        (by simp : ∑ _k : Fin m, (1 : ℝ) ^ 2 = m) (t := t₃) (Real.sqrt_nonneg _)
      have htail' : μ.real B₂ ≤
          5 ^ d * Real.exp (-t₃ ^ 2 / (8 * ((m : ℝ)⁻¹ * (36 * (1 + 2 * C) * σ ^ 2)))) := by
        simpa only [B₂, one_smul, inv_pow, show ((m : ℝ) ^ 2)⁻¹ * (m : ℝ) = (m : ℝ)⁻¹ by
          field_simp [hm_pos.ne']] using htail
      refine htail'.trans ((le_of_eq ?_).trans (five_pow_exp_neg_five_le hδ hlog5_le))
      rw [Real.sq_sqrt (by positivity)]; congr 2; field_simp [hm_pos.ne', hC_pos.ne', hσ_pos.ne']
    have hB₃_le : μ.real B₃ ≤ δ / 3 := by
      have htail := isSubgaussianVec_weighted_sum_tail hd hm hindep hmeas hsubg c hsSq_pos
        (Matrix.twoCluster_weights_props G₁ hm₁ hm₂).2.2.2 (t := t₄) (Real.sqrt_nonneg _)
      refine htail.trans ((le_of_eq ?_).trans (five_pow_exp_neg_five_le hδ hlog5_le))
      rw [Real.sq_sqrt (by positivity)]; congr 2
      field_simp [hm_pos.ne', hsSq_pos.ne', hC_pos.ne', hσ_pos.ne']
    have hgood : (B₁ ∪ B₂ ∪ B₃)ᶜ ⊆ {ω |
        let uHat := Matrix.topUnitEigenvector d hd
          (Matrix.centeredSampleCov (fun k ↦ θ k + η k ω))
        let uStar := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
        min ‖uHat - uStar‖ ‖-uHat - uStar‖ ≤ 1 / 4} := fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
      obtain ⟨⟨h1, h2⟩, h3⟩ := hω
      simp only [B₁, B₂, B₃, Set.mem_ofPred_eq, not_lt, not_le] at h1 h2 h3
      have h3' : ‖(m : ℝ)⁻¹ • ∑ k : Fin m, c k • η k ω‖ ≤
          Real.sqrt (8 * ((m : ℝ)⁻¹ * ((G₁.card : ℝ) * (m - G₁.card : ℕ) / m ^ 2 *
            (36 * (1 + 2 * C) * σ ^ 2))) * (5 * L)) := by
        refine h3.le.trans_eq ?_
        dsimp only [t₄, sSq]; congr 1; field_simp [hm_pos.ne']
      exact twoCluster_recovery_on_good_event hd G₁ hm₁ hm₂ hc_bal hbal hμ_ne hθ₁ hθ₂
        hC_pos hσ_pos hδ hδ1 (l2_opNorm_sampleSecondMomentExp_le hd hm hsubg) hsep h1 h2.le h3'
    have hB_meas : MeasurableSet (B₁ ∪ B₂ ∪ B₃) := by
      have hm1 : MeasurableSet B₁ :=
        measurableSet_lt measurable_const (continuous_norm.measurable.comp
          (measurable_sampleSecondMoment_sub hmeas E))
      have hm2 : MeasurableSet B₂ := measurableSet_le measurable_const
        (continuous_norm.measurable.comp
          ((Finset.measurable_sum Finset.univ fun k _ ↦ hmeas k).const_smul (m : ℝ)⁻¹))
      have hm3 : MeasurableSet B₃ := measurableSet_le measurable_const
        (continuous_norm.measurable.comp
          ((Finset.measurable_sum Finset.univ fun k _ ↦
            (hmeas k).const_smul (c k)).const_smul (m : ℝ)⁻¹))
      exact (hm1.union hm2).union hm3
    have h12 : μ.real (B₁ ∪ B₂) ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le B₁ B₂
    have h123 : μ.real (B₁ ∪ B₂ ∪ B₃) ≤ μ.real (B₁ ∪ B₂) + μ.real B₃ :=
      measureReal_union_le (B₁ ∪ B₂) B₃
    have hprob_bad : μ.real (B₁ ∪ B₂ ∪ B₃) ≤ δ := by linarith
    have hcompl := probReal_compl_eq_one_sub (μ := μ) hB_meas
    have hstep : 1 - δ ≤ μ.real (B₁ ∪ B₂ ∪ B₃)ᶜ := by rw [hcompl]; linarith
    exact hstep.trans (measureReal_mono hgood (measure_ne_top μ _))
  · push Not at hδ1
    linarith [measureReal_nonneg (μ := μ) (s := {ω |
      let uHat := Matrix.topUnitEigenvector d hd
        (Matrix.centeredSampleCov (fun k ↦ θ k + η k ω))
      let uStar := ‖μ₁ - μ₂‖⁻¹ • (μ₁ - μ₂)
      min ‖uHat - uStar‖ ‖-uHat - uStar‖ ≤ 1 / 4})]

/-- Concrete non-vacuity witness on `Fin 2` for
`ProbabilityTheory.measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le` using a genuinely
non-constant product Rademacher distribution on `Fin 2 → Fin 2 → Bool`. -/
theorem exists_sampleSecondMoment_sub_exp_tail_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)) (ω₀ ω₁ : Ω),
      X 0 ω₀ ≠ X 0 ω₁ ∧
      TauCeti.sampleSecondMoment (fun k ↦ (X k ω₀).ofLp) ≠
        TauCeti.sampleSecondMoment (fun k ↦ (X k ω₁).ofLp) ∧
      iIndepFun X μ ∧ (∀ k, Measurable (X k)) ∧
      (∀ k (a : EuclideanSpace ℝ (Fin 2)), ‖a‖ = 1 →
        HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω⟫_ℝ) 1 1 μ) ∧
      ‖sampleSecondMomentExp μ X‖ ≤ 4 * 1 * (1 : ℝ) ^ 2 ∧
      μ.real {ω | 1 < ‖TauCeti.sampleSecondMoment (fun k ↦ (X k ω).ofLp) -
          sampleSecondMomentExp μ X‖} ≤
        2 * (9 : ℝ) ^ 2 * Real.exp (-((2 : ℝ) * 1 ^ 2) /
          (16 * (6 * (1 + 2 * 1) * (1 : ℝ) ^ 2) ^ 2 +
            8 * (6 * (1 + 2 * 1) * (1 : ℝ) ^ 2) * 1)) := by
  let Ω := Fin 2 → Fin 2 → Bool
  let μ₀ : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)
  let μ : Measure Ω := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  let X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ rademacherEuclideanVec (Fin 2) (ω k)
  let ω₀ : Ω := fun _ _ ↦ true
  let ω₁ : Ω := fun k i ↦ decide (k = 0 ∧ i = 0)
  have hX_ne : X 0 ω₀ ≠ X 0 ω₁ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [X, ω₀, ω₁] at h1; norm_num at h1
  have hS_ne : TauCeti.sampleSecondMoment (fun k ↦ (X k ω₀).ofLp) ≠
      TauCeti.sampleSecondMoment (fun k ↦ (X k ω₁).ofLp) := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, Fin.sum_univ_two,
      X, ω₀, ω₁] at h01
  have hindep : iIndepFun X μ :=
    iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := rademacherEuclideanVec (Fin 2))).aemeasurable
  have hmeas : ∀ k, Measurable (X k) := fun k ↦
    (Measurable.of_discrete (f := rademacherEuclideanVec (Fin 2))).comp (measurable_pi_apply k)
  have hsubg : ∀ k (a : EuclideanSpace ℝ (Fin 2)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, X k ω⟫_ℝ) 1 1 μ := fun k a ha ↦ by
    have hbase :=
      (isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_inner_of_norm_le_one ha.le
    have hmap : Measure.map (fun ω : Ω ↦ ω k) μ = μ₀ :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) k).map_eq
    have hm_inner : Measurable (fun b : Fin 2 → Bool ↦ ⟪a, rademacherEuclideanVec (Fin 2) b⟫_ℝ) :=
      Measurable.of_discrete
    have hmgf : HasSubgaussianMGF (fun ω ↦ ⟪a, X k ω⟫_ℝ) 1 μ := by
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · exact ((integrable_map_measure (Real.continuous_exp.measurable.comp
          (measurable_const.mul hm_inner)).aestronglyMeasurable
          (measurable_pi_apply k).aemeasurable).mp (by rw [hmap]; exact hbase.integrable_exp_mul t))
      · change ∫ ω, Real.exp (t * ⟪a, rademacherEuclideanVec (Fin 2) (ω k)⟫_ℝ) ∂μ ≤
            Real.exp (((1 : ℝ≥0) : ℝ) * t ^ 2 / 2)
        have heq : ∫ ω, Real.exp (t * ⟪a, rademacherEuclideanVec (Fin 2) (ω k)⟫_ℝ) ∂μ =
            ∫ b, Real.exp (t * ⟪a, rademacherEuclideanVec (Fin 2) b⟫_ℝ) ∂μ₀ := by
          rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul hm_inner)).aestronglyMeasurable]
        rw [heq]; exact hbase.mgf_le t
    simpa using hmgf.hasCenteredSubgaussianTail zero_lt_one
  exact ⟨Ω, inferInstance, μ, inferInstance, X, ω₀, ω₁, hX_ne, hS_ne, hindep, hmeas, hsubg,
    l2_opNorm_sampleSecondMomentExp_le (by norm_num) (by norm_num) hsubg,
    measureReal_l2_opNorm_sampleSecondMoment_sub_exp_gt_le (by norm_num) (by norm_num)
      zero_lt_one hindep hsubg⟩

end TwoClusterRecovery

end ProbabilityTheory

end
